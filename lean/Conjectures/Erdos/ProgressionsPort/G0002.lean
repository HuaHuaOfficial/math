import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.RectangularGridCharacter
noncomputable section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev Circle := UnitAddCircle

abbrev circleHaar : Measure Circle := AddCircle.haarAddCircle

theorem circleHaar_eq_volume : circleHaar = (volume : Measure Circle) := by
  symm
  simpa [circleHaar] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

def integerDistance (x : Circle) : ℝ := ‖x‖

theorem integerDistance_nonneg (x : Circle) : 0 ≤ integerDistance x := norm_nonneg x

theorem integerDistance_le_half (x : Circle) : integerDistance x ≤ 1 / 2 := by
  simpa [integerDistance] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)

@[simp]
theorem integerDistance_zero : integerDistance (0 : Circle) = 0 := by
  simp [integerDistance]

@[simp]
theorem integerDistance_neg (x : Circle) : integerDistance (-x) = integerDistance x := by
  simp [integerDistance]

@[simp]
theorem integerDistance_coe (x : ℝ) :
    integerDistance (x : Circle) = |x - round x| := by
  simp [integerDistance, UnitAddCircle.norm_eq]

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

@[simp]
theorem character_neg (x : Circle) : character (-x) = star (character x) := by
  unfold character
  rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def,
    _root_.Circle.normSq_coe]
  simp

@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl

@[simp]
theorem character_zsmul (n : ℤ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_zsmul]
  rfl

@[simp]
theorem character_finset_sum {I : Type*} (s : Finset I) (f : I → Circle) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, character_add]

@[simp]
theorem character_fintype_sum {I : Type*} [Fintype I] (f : I → Circle) :
    character (∑ i, f i) = ∏ i, character (f i) := by
  simp

@[simp]
theorem norm_character (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _

theorem character_eq_one_iff (x : Circle) : character x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [character] using h
  · rintro rfl
    exact character_zero

def geometricCharacterSum (N : ℕ) (x : Circle) : ℂ :=
  ∑ n ∈ range N, character (n • x)

theorem geometricCharacterSum_mul (N : ℕ) (x : Circle) :
    geometricCharacterSum N x * (character x - 1) = character (N • x) - 1 := by
  simp only [geometricCharacterSum, character_nsmul]
  exact geom_sum_mul (character x) N

theorem norm_character_sub_one_le_two (x : Circle) : ‖character x - 1‖ ≤ 2 := by
  calc
    ‖character x - 1‖ ≤ ‖character x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

theorem four_mul_integerDistance_le_norm_character_sub_one (x : Circle) :
    4 * integerDistance x ≤ ‖character x - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hyabs : |y| ≤ 1 / 2 := by
    simpa [y] using abs_sub_round r
  have hypi_abs : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h := Real.mul_abs_le_abs_sin hypi_abs
    calc
      2 * |y| = (2 / π) * |π * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ |Real.sin (π * y)| := h
  have hry : (r : Circle) = (y : Circle) := by
    simp [y, sub_eq_add_neg]
  have hcharacter :
      character (y : Circle) = Complex.exp (Complex.I * (2 * π * y : ℝ)) := by
    unfold character
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [integerDistance_coe]
  change 4 * |y| ≤ _
  rw [hry, hcharacter, Complex.norm_exp_I_mul_ofReal_sub_one]
  change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    4 * |y| = 2 * (2 * |y|) := by ring
    _ ≤ 2 * |Real.sin (π * y)| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ = 2 * |Real.sin ((2 * π * y) / 2)| := by ring_nf

theorem two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (N : ℕ) (x : Circle) :
    2 * integerDistance x * ‖geometricCharacterSum N x‖ ≤ 1 := by
  have hprod :
      ‖geometricCharacterSum N x‖ * ‖character x - 1‖ ≤ 2 := by
    rw [← norm_mul, geometricCharacterSum_mul]
    exact norm_character_sub_one_le_two _
  have hden := four_mul_integerDistance_le_norm_character_sub_one x
  have hnorm : 0 ≤ ‖geometricCharacterSum N x‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hden hnorm]

theorem norm_geometricCharacterSum_le (N : ℕ) {x : Circle} (hx : x ≠ 0) :
    ‖geometricCharacterSum N x‖ ≤ (2 * integerDistance x)⁻¹ := by
  have hdist : 0 < integerDistance x := by
    simpa [integerDistance, norm_pos_iff] using hx
  rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one N x

theorem geometricCharacterSum_eq_sum_fin (N : ℕ) (x : Circle) :
    geometricCharacterSum N x = ∑ n : Fin N, character ((n : ℕ) • x) := by
  rw [Finset.sum_fin_eq_sum_range]
  rw [geometricCharacterSum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [Finset.mem_range.mp hn]

end
end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped Real NNReal

noncomputable def characterLipConstant : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩

theorem coe_characterLipConstant : (characterLipConstant : ℝ) = 2 * Real.pi := rfl

theorem character_coe_exp (r : ℝ) :
    character (r : Circle) = Complex.exp (Complex.I * (2 * Real.pi * r : ℝ)) := by
  unfold character
  rw [AddCircle.toCircle, Function.Periodic.lift_coe, _root_.Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem norm_character_sub_one_le (x : Circle) :
    ‖character x - 1‖ ≤ 2 * Real.pi * ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hry : (r : Circle) = (y : Circle) := by simp [y, sub_eq_add_neg]
  change ‖character (r : Circle) - 1‖ ≤ 2 * Real.pi * integerDistance (r : Circle)
  rw [integerDistance_coe]
  change ‖character (r : Circle) - 1‖ ≤ 2 * Real.pi * |y|
  rw [hry, character_coe_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : (2 * Real.pi * y) / 2 = Real.pi * y := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |Real.pi * y| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

theorem character_lipschitz : LipschitzWith characterLipConstant character := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : character (x - y) * character y = character x := by
    rw [← character_add, sub_add_cancel]
  have heq : (character (x - y) - 1) * character y = character x - character y := by
    rw [sub_mul, one_mul, hxy]
  have hnorm : ‖character x - character y‖ = ‖character (x - y) - 1‖ := by
    rw [← heq, norm_mul, norm_character, mul_one]
  rw [dist_eq_norm, hnorm, dist_eq_norm]
  exact norm_character_sub_one_le (x - y)

end Erdos3.CircleFourier

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

noncomputable def cyclicIntegerCharacter (M : ℕ) [NeZero M] (z : ℤ) : AddChar (ZMod M) ℂ where
  toFun r := character (ZMod.toAddCircle (r * (z : ZMod M)))
  map_zero_eq_one' := by simp only [zero_mul, map_zero, character_zero]
  map_add_eq_mul' r s := by
    simp only [add_mul, map_add, character_add]

theorem cyclicIntegerCharacter_intCast (M : ℕ) [NeZero M] (r z : ℤ) :
    cyclicIntegerCharacter M z (r : ZMod M) =
      character (((r : ℝ) * (z : ℝ) / M : ℝ) : CircleFourier.Circle) := by
  change character (ZMod.toAddCircle ((r : ZMod M) * (z : ZMod M))) = _
  rw [← Int.cast_mul, ZMod.toAddCircle_intCast]
  simp only [Int.cast_mul]

theorem cyclicIntegerCharacter_eq_zero_iff (M : ℕ) [NeZero M] (z : ℤ) :
    cyclicIntegerCharacter M z = 0 ↔ (z : ZMod M) = 0 := by
  constructor
  · intro h
    have he := DFunLike.congr_fun h (1 : ZMod M)
    change character (ZMod.toAddCircle ((1 : ZMod M) * (z : ZMod M))) = 1 at he
    rw [one_mul, character_eq_one_iff, ZMod.toAddCircle_eq_zero] at he
    exact he
  · intro h
    apply AddChar.ext
    intro r
    change character (ZMod.toAddCircle (r * (z : ZMod M))) = 1
    simp only [h, mul_zero, map_zero, character_zero]

theorem cyclicIntegerCharacter_sum (M : ℕ) [NeZero M] (z : ℤ) :
    (∑ r : ZMod M, cyclicIntegerCharacter M z r) =
      if (z : ZMod M) = 0 then (M : ℂ) else 0 := by
  classical
  simpa only [cyclicIntegerCharacter_eq_zero_iff, ZMod.card] using
    AddChar.sum_eq_ite (cyclicIntegerCharacter M z)

noncomputable def gridResidueEquiv (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun k := (k.val : ZMod M)
  invFun r := ⟨r.val, ZMod.val_lt r⟩
  left_inv k := by
    apply Fin.ext
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  right_inv r := ZMod.natCast_zmod_val r

noncomputable def integerGridCharacter (M : ℕ) [NeZero M] (k : Fin M) (z : ℤ) : ℂ :=
  cyclicIntegerCharacter M z (gridResidueEquiv M k)

theorem integerGridCharacter_eq (M : ℕ) [NeZero M] (k : Fin M) (z : ℤ) :
    integerGridCharacter M k z =
      character ((((k.val : ℝ) / M) * z : ℝ) : CircleFourier.Circle) := by
  have h := cyclicIntegerCharacter_intCast M (k.val : ℤ) z
  simpa only [integerGridCharacter, gridResidueEquiv, Equiv.coe_fn_mk,
    Int.cast_natCast, div_mul_eq_mul_div] using h

theorem integerGridCharacter_sum (M : ℕ) [NeZero M] (z : ℤ) :
    (∑ k : Fin M, integerGridCharacter M k z) =
      if (z : ZMod M) = 0 then (M : ℂ) else 0 := by
  rw [← cyclicIntegerCharacter_sum M z]
  exact (Equiv.sum_comp (gridResidueEquiv M) (cyclicIntegerCharacter M z))

end Erdos3

end

section

namespace Erdos3

open CircleFourier

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def linearCircleHom (L : E →ₗ[ℝ] ℝ) : E →+ CircleFourier.Circle :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp L.toAddMonoidHom

theorem integral_subgroup_le_linearCircleHom_ker (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) : Γ ≤ (linearCircleHom L).ker := by
  intro x hx
  change (L x : CircleFourier.Circle) = 0
  obtain ⟨n, hn⟩ := hint x hx
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨n, by simp [hn]⟩

noncomputable def quotientLinearPhase (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) : (E ⧸ Γ) →+ CircleFourier.Circle :=
  QuotientAddGroup.lift Γ (linearCircleHom L) (integral_subgroup_le_linearCircleHom_ker Γ L hint)

noncomputable def quotientLinearCharacter (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (x : E ⧸ Γ) : ℂ :=
  character (quotientLinearPhase Γ L hint x)

theorem quotientLinearCharacter_mk (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (x : E) :
    quotientLinearCharacter Γ L hint (QuotientAddGroup.mk' Γ x) =
      character (L x : CircleFourier.Circle) := rfl

theorem quotientLinearCharacter_add (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (x y : E ⧸ Γ) :
    quotientLinearCharacter Γ L hint (x + y) =
      quotientLinearCharacter Γ L hint x * quotientLinearCharacter Γ L hint y := by
  simp only [quotientLinearCharacter, map_add, character_add]

theorem quotientLinearCharacter_norm (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (x : E ⧸ Γ) :
    ‖quotientLinearCharacter Γ L hint x‖ = 1 := norm_character _

theorem quotientLinearCharacter_zero (Γ : AddSubgroup E)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, (0 : E →ₗ[ℝ] ℝ) x = n) (x : E ⧸ Γ) :
    quotientLinearCharacter Γ 0 hint x = 1 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective Γ x
  simp only [quotientLinearCharacter_mk, LinearMap.zero_apply, AddCircle.coe_zero, character_zero]

theorem quotientLinearCharacter_continuous [TopologicalSpace E]
    (Γ : AddSubgroup E) (L : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (hL : Continuous L) :
    Continuous (quotientLinearCharacter Γ L hint) := by
  apply (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  change Continuous (fun x : E => character (L x : CircleFourier.Circle))
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hL)

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators

theorem linear_site_sum {S W : Type*} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (M : (S → W) →ₗ[ℝ] ℝ) (v : S → W) :
    M v = ∑ s, M (Pi.single s (v s)) := by
  have hv : v = ∑ s, Pi.single s (v s) := by
    funext s
    simp [Pi.single_apply]
  exact (congrArg M hv).trans (map_sum M _ _)

theorem character_real_sum {S : Type*} (s : Finset S) (f : S → ℝ) :
    character ((∑ t ∈ s, f t : ℝ) : CircleFourier.Circle) =
      ∏ t ∈ s, character (f t : CircleFourier.Circle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht, AddCircle.coe_add, character_add, Finset.prod_insert ht, ih]

noncomputable def siteFunctionalCharacter {S W : Type*} [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (M : (S → W) →ₗ[ℝ] ℝ) (s : S) (w : W) : ℂ :=
  character (M (Pi.single s w) : CircleFourier.Circle)

theorem siteFunctionalCharacter_norm {S W : Type*} [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (M : (S → W) →ₗ[ℝ] ℝ) (s : S) (w : W) :
    ‖siteFunctionalCharacter M s w‖ = 1 := norm_character _

theorem character_linear_site_sum {S W : Type*} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (M : (S → W) →ₗ[ℝ] ℝ) (v : S → W) :
    character (M v : CircleFourier.Circle) = ∏ s, siteFunctionalCharacter M s (v s) := by
  rw [linear_site_sum M v]
  exact character_real_sum _ _

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators NNReal

theorem abs_linearMap_le_basis_bound {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (e : Basis ι ℝ V) (η : V →ₗ[ℝ] ℝ)
    (A : ℝ≥0) (hη : ∀ i, |η (e i)| ≤ A) (x : V) :
    |η x| ≤ (Fintype.card ι : ℝ) * A * ‖e.equivFun x‖ := by
  have hx : η x = ∑ i, e.repr x i * η (e i) := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hx]
  calc
    _ ≤ ∑ i, |e.repr x i * η (e i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖e.equivFun x‖ * A := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have he : |e.repr x i| ≤ ‖e.equivFun x‖ := by
        simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using (norm_le_pi_norm (e.equivFun x) i)
      exact mul_le_mul he (hη i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem norm_character_real_sub_one_le (r : ℝ) :
    ‖CircleFourier.character (r : CircleFourier.Circle) - 1‖ ≤
      (CircleFourier.characterLipConstant : ℝ) * |r| := by
  apply (CircleFourier.norm_character_sub_one_le _).trans
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using
      (show ‖(r : CircleFourier.Circle)‖ ≤ ‖r‖ from QuotientAddGroup.norm_mk_le_norm))
    (by positivity : 0 ≤ 2 * Real.pi)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem circle_coe_fintype_sum {J : Type*} [Fintype J] (f : J → ℝ) :
    ((∑ j, f j : ℝ) : CircleFourier.Circle) = ∑ j, (f j : CircleFourier.Circle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ

noncomputable def rectangularGridCharacter {J : Type*} [Fintype J]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y : J → ℤ) : ℂ :=
  ∏ j, integerGridCharacter M (k j) (y j)

def integerGridResidue {J : Type*} (M : ℕ) (y : J → ℤ) : J → ZMod M := fun j => (y j : ZMod M)

theorem rectangularGridCharacter_eq {J : Type*} [Fintype J]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y : J → ℤ) :
    rectangularGridCharacter M k y =
      character ((∑ j, (((k j).val : ℝ) / M) * (y j : ℝ) : ℝ) : CircleFourier.Circle) := by
  simp only [rectangularGridCharacter, integerGridCharacter_eq, circle_coe_fintype_sum, character_fintype_sum]

theorem rectangularGridCharacter_norm {J : Type*} [Fintype J]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y : J → ℤ) :
    ‖rectangularGridCharacter M k y‖ = 1 := by
  rw [rectangularGridCharacter_eq, norm_character]

theorem rectangularGridCharacter_add {J : Type*} [Fintype J]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y z : J → ℤ) :
    rectangularGridCharacter M k (y + z) =
      rectangularGridCharacter M k y * rectangularGridCharacter M k z := by
  simp only [rectangularGridCharacter_eq, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib, AddCircle.coe_add, character_add]

theorem rectangularGridCharacter_sub {J : Type*} [Fintype J]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y z : J → ℤ) :
    rectangularGridCharacter M k (y - z) =
      rectangularGridCharacter M k y * star (rectangularGridCharacter M k z) := by
  simp only [rectangularGridCharacter_eq, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [AddCircle.coe_sub, sub_eq_add_neg, character_add, character_neg]

theorem rectangularGridCharacter_fintype_sum {J B : Type*} [Fintype J] [Fintype B]
    (M : ℕ) [NeZero M] (k : J → Fin M) (y : B → J → ℤ) :
    rectangularGridCharacter M k (∑ b, y b) = ∏ b, rectangularGridCharacter M k (y b) := by
  classical
  simp only [rectangularGridCharacter_eq, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [circle_coe_fintype_sum, character_fintype_sum]

theorem rectangularGridCharacter_sum {J : Type*} [Fintype J] [DecidableEq J]
    (M : ℕ) [NeZero M] (y : J → ℤ) :
    (∑ k : J → Fin M, rectangularGridCharacter M k y) =
      if integerGridResidue M y = 0 then (M : ℂ) ^ Fintype.card J else 0 := by
  classical
  change (∑ k : J → Fin M, ∏ j, integerGridCharacter M (k j) (y j)) = _
  rw [← Fintype.prod_sum (fun j (k : Fin M) => integerGridCharacter M k (y j))]
  simp only [integerGridCharacter_sum]
  by_cases hy : integerGridResidue M y = 0
  · have hz j : (y j : ZMod M) = 0 := congrFun hy j
    simp only [hz, ite_true, Finset.prod_const, Finset.card_univ, hy]
  · have hz : ∃ j, (y j : ZMod M) ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    obtain ⟨j, hj⟩ := hz
    rw [ite_eq_right hy]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem rectangularGridCharacter_orthogonality {J : Type*} [Fintype J] [DecidableEq J]
    (M : ℕ) [NeZero M] (y z : J → ℤ) :
    (∑ k : J → Fin M, rectangularGridCharacter M k y * star (rectangularGridCharacter M k z)) =
      if integerGridResidue M y = integerGridResidue M z then
        (M : ℂ) ^ Fintype.card J else 0 := by
  simp only [← rectangularGridCharacter_sub, rectangularGridCharacter_sum]
  have h : integerGridResidue M (y - z) = 0 ↔ integerGridResidue M y = integerGridResidue M z := by
    simp only [funext_iff, integerGridResidue, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, sub_eq_zero]
  simp only [h]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ResidualErrorAllocation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem inv_min_le_of_inv_le {a b M : ℝ} (ha : a⁻¹ ≤ M) (hb : b⁻¹ ≤ M) :
    (min a b)⁻¹ ≤ M := by
  rcases le_total a b with h | h
  · simpa only [min_eq_left h] using ha
  · simpa only [min_eq_right h] using hb

theorem one_add_le_exp_succ {x P : ℝ} (hP : 0 ≤ P) (hx : x ≤ Real.exp P) :
    1+x ≤ Real.exp (P+1) := by
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 2*Real.exp P := by linarith
    _ ≤ Real.exp 1*Real.exp P := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3

end

section

namespace Erdos3.NativeModelingNumerics

theorem mul_exp_le_exp {a b c d : ℝ} (hc : c ≤ Real.exp d) (hab : a + d ≤ b) :
    c * Real.exp a ≤ Real.exp b := by
  calc
    _ ≤ Real.exp d * Real.exp a := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = Real.exp (d + a) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem exp_ratio_le {a b c d u : ℝ} (hc : c ≤ Real.exp d) (hu : a + b + d ≤ u) :
    Real.exp a / (Real.exp (-b) / c) ≤ Real.exp u := by
  have he : Real.exp a / (Real.exp (-b) / c) = c * Real.exp (a + b) := by
    rw [div_div_eq_mul_div]
    calc
      _ = c * (Real.exp a / Real.exp (-b)) := by ring
      _ = _ := by rw [← Real.exp_sub]; congr 2; ring
  rw [he]
  exact mul_exp_le_exp hc hu

theorem exp_threshold_le {a b c d u : ℝ} (hc : 0 < c) (hcd : c ≤ Real.exp d)
    (hu : b + 2 * a + d ≤ u) :
    Real.exp (-u) ≤ (Real.exp (-b) / c) / Real.exp a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (Real.exp_pos a))).mpr
  apply (le_div_iff₀ hc).mpr
  have hsquare : Real.exp a ^ 2 = Real.exp (2 * a) := by
    simpa using (Real.exp_nat_mul a 2).symm
  rw [hsquare, ← Real.exp_add, mul_comm _ c]
  exact mul_exp_le_exp hcd (by linarith)

theorem sequential_thresholds {p q r : ℝ} (hp : 2 ≤ p) (hqp : q ≤ p) :
    Real.exp p / (Real.exp (-(2 * q + 2)) / 4) ≤ Real.exp (8 * p + 8) ∧
    Real.exp (-(8 * p + 8)) ≤
      (Real.exp (-(2 * q + 2)) / 4) / Real.exp (p + 2) ^ 2 ∧
    1 / (Real.exp (-(2 * q + 2)) * Real.exp (-r) / 8) ≤ Real.exp (8 * p + 8 + r) ∧
    Real.exp (-(8 * p + 8 + r)) ≤
      (Real.exp (-(2 * q + 2)) * Real.exp (-r) / 8) / Real.exp p ^ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have he : Real.exp (-(2 * q + 2)) * Real.exp (-r) = Real.exp (-(2 * q + 2 + r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨exp_ratio_le h4 (by linarith), exp_threshold_le (by norm_num) h4 (by linarith), ?_, ?_⟩
  · rw [he]
    simpa only [Real.exp_zero] using
      (exp_ratio_le (a := 0) (b := 2 * q + 2 + r) h8 (by linarith : 0 + (2 * q + 2 + r) + 8 ≤ 8 * p + 8 + r))
  · rw [he]
    exact exp_threshold_le (by norm_num) h8 (by linarith)

theorem coefficient_bound (r : ℝ) : 2 / Real.exp (-r) ≤ Real.exp (r + 2) := by
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  exact mul_exp_le_exp (by linarith [Real.add_one_le_exp (2 : ℝ)]) le_rfl

theorem one_add_mul_exp_bound {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    1 + c * Real.exp a ≤ Real.exp (a + c) := by
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha
  calc
    _ ≤ (1 + c) * Real.exp a := by linarith
    _ ≤ Real.exp c * Real.exp a := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp c]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem first_length_bound {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    1 + 4 * Real.exp p ^ 2 /
      (Real.exp (-r) ^ 2 * (Real.exp (-(2 * q + 2)) / 4) ^ 2) ≤
        Real.exp (2 * p + 2 * r + 4 * q + 4 + 64) := by
  have he : 4 * Real.exp p ^ 2 /
      (Real.exp (-r) ^ 2 * (Real.exp (-(2 * q + 2)) / 4) ^ 2) =
        64 * Real.exp (2 * p + 2 * r + 4 * q + 4) := by
    have hs : 2 * p + 2 * r + 4 * q + 4 = 2 * p + 2 * r + 2 * (2 * q + 2) := by ring
    rw [hs, Real.exp_add, Real.exp_add]
    have ht (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by simpa using Real.exp_nat_mul x 2
    rw [ht, ht, ht, Real.exp_neg, Real.exp_neg]
    field_simp
    ring
  rw [he]
  exact one_add_mul_exp_bound (by positivity) 64

theorem second_length_bound {q r t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 + 4 / (Real.exp (-t) ^ 2 *
      (Real.exp (-(2 * q + 2)) * Real.exp (-r) / 8) ^ 2) ≤
        Real.exp (2 * t + 2 * r + 4 * q + 4 + 256) := by
  have he : 4 / (Real.exp (-t) ^ 2 *
      (Real.exp (-(2 * q + 2)) * Real.exp (-r) / 8) ^ 2) =
        256 * Real.exp (2 * t + 2 * r + 4 * q + 4) := by
    have hs : 2 * t + 2 * r + 4 * q + 4 = 2 * t + 2 * r + 2 * (2 * q + 2) := by ring
    rw [hs, Real.exp_add, Real.exp_add]
    have he (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by simpa using Real.exp_nat_mul x 2
    rw [he, he, he, Real.exp_neg, Real.exp_neg, Real.exp_neg]
    field_simp
    ring
  rw [he]
  exact one_add_mul_exp_bound (by positivity) 256

theorem length_product_bound {p q r t : ℝ} (hp : 2 ≤ p) (hq : 0 ≤ q)
    (hqp : q ≤ p) (hr : 0 ≤ r) (hrt : r ≤ t) :
    (1 + 4 * Real.exp p ^ 2 /
      (Real.exp (-r) ^ 2 * (Real.exp (-(2 * q + 2)) / 4) ^ 2)) *
    (1 + 4 / (Real.exp (-t) ^ 2 *
      (Real.exp (-(2 * q + 2)) * Real.exp (-r) / 8) ^ 2)) ≤
        Real.exp (1000 * (p + t + 2)) := by
  calc
    _ ≤ Real.exp (2 * p + 2 * r + 4 * q + 4 + 64) *
        Real.exp (2 * t + 2 * r + 4 * q + 4 + 256) :=
      mul_le_mul (first_length_bound (by linarith) hq hr)
        (second_length_bound hq hr (hr.trans hrt)) (by positivity) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3.NativeModelingNumerics

end

section

namespace Erdos3

noncomputable def regularizationRadius (L ε : ℝ) : ℝ := min 1 (ε/(2*(1+L)))

theorem regularizationRadius_spec {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    0 < regularizationRadius L ε ∧ regularizationRadius L ε ≤ 1 ∧
      L*regularizationRadius L ε ≤ ε/2 := by
  have hp : 0 < regularizationRadius L ε := by unfold regularizationRadius; positivity
  refine ⟨hp, min_le_left _ _, ?_⟩
  have hs := (le_div_iff₀ (show 0 < 2*(1+L) by positivity)).mp
    (show regularizationRadius L ε ≤ ε/(2*(1+L)) from min_le_right _ _)
  nlinarith

theorem regularizationRadius_inverse_le_exp {L ε P : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hP : 0 ≤ P)
    (hLP : L ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    (regularizationRadius L ε)⁻¹ ≤ Real.exp (2*P+2) := by
  apply inv_min_le_of_inv_le
  · simpa only [inv_one] using Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*P+2)
  · have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (ε/(2*(1+L)))⁻¹ = 2*(1+L)*ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 1*Real.exp (P+1)*Real.exp P := by
        gcongr
        exact one_add_le_exp_succ hP hLP
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem regularizationRadius_log_inverse_le {L ε P : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hP : 0 ≤ P)
    (hLP : L ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    Real.log (regularizationRadius L ε)⁻¹ ≤ 2*P+2 :=
  (Real.log_le_log (inv_pos.mpr (regularizationRadius_spec hL hε).1)
    (regularizationRadius_inverse_le_exp hL hε hP hLP hεP)).trans_eq (Real.log_exp _)

end Erdos3

end

section

namespace Erdos3

noncomputable def twoTermErrorResolution (T A ε : ℝ) : ℝ := 1+T+2*A/ε

noncomputable def twoTermErrorWidth (B ε : ℝ) : ℝ := min 1 (ε/(2*(1+B)))

theorem twoTermErrorChoices_spec {T A B ε : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    0 < twoTermErrorResolution T A ε ∧ T ≤ twoTermErrorResolution T A ε ∧
    0 < twoTermErrorWidth B ε ∧ twoTermErrorWidth B ε ≤ 1 ∧
    A/twoTermErrorResolution T A ε+B*twoTermErrorWidth B ε ≤ ε := by
  let ρ := twoTermErrorResolution T A ε
  let ξ := twoTermErrorWidth B ε
  have hρ : 0 < ρ := by dsimp [ρ, twoTermErrorResolution]; positivity
  have hcut : 2*A/ε ≤ ρ := by
    dsimp [ρ, twoTermErrorResolution]
    linarith
  have hfirst : A/ρ ≤ ε/2 := by
    have hh := (div_le_iff₀ hε).mp hcut
    apply (div_le_iff₀ hρ).mpr
    nlinarith
  have hden : 0 < 2*(1+B) := by positivity
  have hξ : 0 < ξ := lt_min zero_lt_one (div_pos hε hden)
  have hsecond : B*ξ ≤ ε/2 := by
    calc
      _ ≤ B*(ε/(2*(1+B))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
      _ ≤ ε/2 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hden).mpr
        nlinarith
  refine ⟨hρ, ?_, hξ, min_le_left _ _, by linarith⟩
  have hnonneg : 0 ≤ 2*A/ε := by positivity
  dsimp [twoTermErrorResolution]
  linarith

theorem twoTermErrorChoices_log_bounds {T A B ε P : ℝ}
    (hA0 : 0 ≤ A) (_hB0 : 0 ≤ B) (hε : 0 < ε) (hP : 0 ≤ P)
    (hT : T ≤ Real.exp P) (hA : A ≤ Real.exp P) (hB : B ≤ Real.exp P)
    (hi : ε⁻¹ ≤ Real.exp P) :
    twoTermErrorResolution T A ε ≤ Real.exp (2*P+4) ∧
    (twoTermErrorWidth B ε)⁻¹ ≤ Real.exp (2*P+4) := by
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hsq : Real.exp P ≤ (Real.exp P)^2 := by nlinarith
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbound : 4*(Real.exp P)^2 ≤ Real.exp (2*P+4) := by
    calc
      _ ≤ Real.exp 4*(Real.exp P)^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  constructor
  · apply le_trans _ hbound
    unfold twoTermErrorResolution
    rw [div_eq_mul_inv]
    have hm : 2*A*ε⁻¹ ≤ 2*Real.exp P*Real.exp P := by gcongr
    nlinarith
  · unfold twoTermErrorWidth
    apply inv_min_le_of_inv_le
    · simpa only [inv_one] using Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*P+4)
    · apply le_trans _ hbound
      rw [inv_div, div_eq_mul_inv]
      have hm : 2*(1+B)*ε⁻¹ ≤ 2*(1+Real.exp P)*Real.exp P := by gcongr
      nlinarith

end Erdos3

end

section

namespace Erdos3

theorem translated_shift_error_bound {p B n : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hN : Real.exp (B + (8 * p + 8) + 10) ≤ n) :
    Real.exp B * Real.exp (-(B + (8 * p + 8) + 10)) +
      Real.exp (2 * p + 2) * (6 * Real.exp (-(8 * p + 8)) + 3 / n) ≤ Real.exp (-p) := by
  let q := 8 * p + 8
  have hn : 0 < n := (Real.exp_pos _).trans_le hN
  have hqn : Real.exp q ≤ n := (Real.exp_le_exp.mpr (by dsimp [q]; linarith)).trans hN
  have hinv : 1 / n ≤ Real.exp (-q) := by
    apply (div_le_iff₀ hn).mpr
    calc
      1 = Real.exp (-q) * Real.exp q := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hqn (Real.exp_nonneg _)
  have hfirst : Real.exp B * Real.exp (-(B + q + 10)) ≤ Real.exp (-p - 1) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [q]
    linarith
  have hcut : 6 * Real.exp (-q) + 3 / n ≤ 9 * Real.exp (-q) := by
    have hthree : 3 / n ≤ 3 * Real.exp (-q) := by
      calc
        _ = 3 * (1 / n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    linarith
  have hsecond : Real.exp (2 * p + 2) * (6 * Real.exp (-q) + 3 / n) ≤ Real.exp (-p - 1) := by
    calc
      _ ≤ Real.exp (2 * p + 2) * (9 * Real.exp (-q)) :=
        mul_le_mul_of_nonneg_left hcut (Real.exp_nonneg _)
      _ = 9 * Real.exp (2 * p + 2 - q) := by rw [Real.exp_sub, Real.exp_neg]; ring
      _ ≤ _ := NativeModelingNumerics.mul_exp_le_exp (d := 9)
        (by linarith [Real.add_one_le_exp (9 : ℝ)]) (by dsimp [q]; linarith)
  have hlast : 2 * Real.exp (-p - 1) ≤ Real.exp (-p) :=
    NativeModelingNumerics.mul_exp_le_exp (d := 1)
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by linarith)
  change Real.exp B * Real.exp (-(B + q + 10)) +
    Real.exp (2 * p + 2) * (6 * Real.exp (-q) + 3 / n) ≤ Real.exp (-p)
  linarith

end Erdos3

end

section

namespace Erdos3

noncomputable def replacementAccuracy (B epsilon : ℝ) : ℝ := min 1 (epsilon / (1 + B))

theorem replacementAccuracy_spec {B epsilon : ℝ} (hB : 0 ≤ B) (hepsilon : 0 < epsilon) :
    0 < replacementAccuracy B epsilon ∧ replacementAccuracy B epsilon ≤ 1 ∧
      B * replacementAccuracy B epsilon ≤ epsilon := by
  have hden : 0 < 1 + B := by positivity
  refine ⟨lt_min zero_lt_one (div_pos hepsilon hden), min_le_left _ _, ?_⟩
  calc
    _ ≤ B * (epsilon / (1 + B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
    _ ≤ epsilon := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith

theorem replacementAccuracy_cost {B epsilon x : ℝ} (hB : 0 ≤ B) (hepsilon : 0 < epsilon)
    (hx : x ≤ replacementAccuracy B epsilon) : B * x ≤ epsilon :=
  (mul_le_mul_of_nonneg_left hx hB).trans (replacementAccuracy_spec hB hepsilon).2.2

theorem replacementAccuracy_inverse_le_exp {B epsilon P : ℝ}
    (hB0 : 0 ≤ B) (hepsilon : 0 < epsilon) (hP : 0 ≤ P)
    (hB : B ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (replacementAccuracy B epsilon)⁻¹ ≤ Real.exp (2 * P + 2) := by
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  unfold replacementAccuracy
  apply inv_min_le_of_inv_le
  · simpa only [inv_one] using Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2 * P + 2)
  · rw [inv_div, div_eq_mul_inv]
    calc
      (1 + B) * epsilon⁻¹ ≤ (1 + Real.exp P) * Real.exp P :=
        mul_le_mul (by linarith) heps (inv_nonneg.mpr hepsilon.le) (by positivity)
      _ ≤ 2 * (Real.exp P) ^ 2 := by nlinarith
      _ ≤ Real.exp 2 * (Real.exp P) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

noncomputable def replacementScaleThreshold (C delta rho J Q R U : ℝ) : ℝ :=
  1 + 2 * C / delta + 4 * J / rho + 4 / rho + U + R * Q

theorem replacementScaleThreshold_conditions {C delta rho J Q R U L H : ℝ} {N e : ℕ}
    (hC : 0 ≤ C) (hd : 0 < delta) (hr : 0 < rho) (hJ : 0 ≤ J) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hU : 0 ≤ U) (hL : 1 ≤ L) (he : 2 ≤ e)
    (hscale : replacementScaleThreshold C delta rho J Q R U * L ^ e ≤ H)
    (hupper : H ≤ R * N) (hrR : rho * R ≤ 2) :
    0 < H ∧ 2 * C * L ^ 2 / H ≤ delta ∧ 4 ≤ rho * H ∧
      J ≤ rho * H / 4 ∧ Q ≤ N ∧ U ≤ H / L ∧ rho * H ≤ 2 * N := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hn2 : 0 ≤ 2 * C / delta := by positivity
  have hnJ : 0 ≤ 4 * J / rho := by positivity
  have hn4 : 0 ≤ 4 / rho := by positivity
  have hnRQ : 0 ≤ R * Q := by positivity
  have hT1 : 1 ≤ replacementScaleThreshold C delta rho J Q R U := by
    unfold replacementScaleThreshold
    linarith
  have hT0 := zero_le_one.trans hT1
  have hpow : 1 ≤ L ^ e := one_le_pow₀ hL
  have hT : replacementScaleThreshold C delta rho J Q R U ≤ H :=
    (le_mul_of_one_le_right hT0 hpow).trans hscale
  have hH : 0 < H := zero_lt_one.trans_le (hT1.trans hT)
  have hcoef : 2 * C / delta ≤ replacementScaleThreshold C delta rho J Q R U := by
    unfold replacementScaleThreshold
    linarith
  have hpow2 : L ^ 2 ≤ L ^ e := pow_le_pow_right₀ hL he
  have hmesh : (2 * C / delta) * L ^ 2 ≤ H :=
    (mul_le_mul hcoef hpow2 (sq_nonneg L) hT0).trans hscale
  have hfour : 4 / rho ≤ H := by unfold replacementScaleThreshold at hT; linarith
  have hcell : 4 * J / rho ≤ H := by unfold replacementScaleThreshold at hT; linarith
  have hRQ : R * Q ≤ H := by unfold replacementScaleThreshold at hT; linarith
  have hUT : U ≤ replacementScaleThreshold C delta rho J Q R U := by
    unfold replacementScaleThreshold
    linarith
  have hpowL : L ≤ L ^ e := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ e by omega)
  refine ⟨hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hH).mpr
    have hh := mul_le_mul_of_nonneg_left hmesh hd.le
    have hid : delta * ((2 * C / delta) * L ^ 2) = 2 * C * L ^ 2 := by field_simp
    rw [hid] at hh
    nlinarith
  · have hh := (div_le_iff₀ hr).mp hfour
    nlinarith
  · have hh := (div_le_iff₀ hr).mp hcell
    nlinarith
  · nlinarith [hRQ.trans hupper]
  · apply (le_div_iff₀ hLp).mpr
    exact (mul_le_mul hUT hpowL hLp.le hT0).trans hscale
  · have hh := mul_le_mul_of_nonneg_left hupper hr.le
    have hn := mul_le_mul_of_nonneg_right hrR (Nat.cast_nonneg N)
    nlinarith

theorem replacementScaleThreshold_le_exp {C delta rho J Q R U P : ℝ}
    (hC0 : 0 ≤ C) (hd : 0 < delta) (hr : 0 < rho) (hQ0 : 0 ≤ Q)
    (hP : 0 ≤ P)
    (hC : C ≤ Real.exp P) (hdinv : delta⁻¹ ≤ Real.exp P) (hrinv : rho⁻¹ ≤ Real.exp P)
    (hJ : J ≤ Real.exp P) (hQ : Q ≤ Real.exp P) (hR : R ≤ Real.exp P) (hU : U ≤ Real.exp P) :
    replacementScaleThreshold C delta rho J Q R U ≤ Real.exp (2 * P + 16) := by
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have he2 : Real.exp P ≤ (Real.exp P) ^ 2 := by nlinarith
  have hcd : C * delta⁻¹ ≤ (Real.exp P) ^ 2 := by
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hC hdinv (inv_nonneg.mpr hd.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hjr : J * rho⁻¹ ≤ (Real.exp P) ^ 2 := by
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hJ hrinv (inv_nonneg.mpr hr.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hrq : R * Q ≤ (Real.exp P) ^ 2 := by
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hR hQ hQ0 (Real.exp_nonneg _)
      _ = _ := by ring
  have h13 : (13 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  calc
    _ ≤ 13 * (Real.exp P) ^ 2 := by
      unfold replacementScaleThreshold
      simp only [div_eq_mul_inv]
      nlinarith
    _ ≤ Real.exp 16 * (Real.exp P) ^ 2 := mul_le_mul_of_nonneg_right h13 (sq_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

noncomputable def residualPointAccuracy (M S F mesh epsilon : ℝ) : ℝ :=
  min (replacementAccuracy (6 * M * S * F) epsilon) (replacementAccuracy (2 * mesh) 1)

noncomputable def residualGridAccuracy (M S K epsilon : ℝ) : ℝ :=
  replacementAccuracy (6 * M * S * K) epsilon

noncomputable def residualMeanAccuracy (M K V epsilon : ℝ) : ℝ :=
  replacementAccuracy (V ^ 2 * (1 + 3 * M * K)) (min 1 epsilon)

theorem residualPointAccuracy_spec {M S F mesh epsilon : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hF : 0 ≤ F) (hmesh : 0 ≤ mesh) (heps : 0 < epsilon) :
    0 < residualPointAccuracy M S F mesh epsilon ∧ residualPointAccuracy M S F mesh epsilon ≤ 1 ∧
      6 * M * S * F * residualPointAccuracy M S F mesh epsilon ≤ epsilon ∧
      mesh * residualPointAccuracy M S F mesh epsilon ≤ 1 / 2 := by
  have hfirst := replacementAccuracy_spec (by positivity : 0 ≤ 6 * M * S * F) heps
  have hsecond := replacementAccuracy_spec (by positivity : 0 ≤ 2 * mesh) (by norm_num : (0 : ℝ) < 1)
  have hp := replacementAccuracy_cost (by positivity : 0 ≤ 6 * M * S * F) heps (min_le_left _ (replacementAccuracy (2 * mesh) 1))
  have hm := replacementAccuracy_cost (by positivity : 0 ≤ 2 * mesh) (by norm_num : (0 : ℝ) < 1) (min_le_right (replacementAccuracy (6 * M * S * F) epsilon) _)
  exact ⟨lt_min hfirst.1 hsecond.1, (min_le_left _ _).trans hfirst.2.1, hp, by dsimp [residualPointAccuracy]; nlinarith [hm]⟩

theorem residualGridAccuracy_spec {M S K epsilon : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hK : 0 ≤ K) (heps : 0 < epsilon) :
    0 < residualGridAccuracy M S K epsilon ∧ residualGridAccuracy M S K epsilon ≤ 1 ∧
      6 * M * S * K * residualGridAccuracy M S K epsilon ≤ epsilon :=
  replacementAccuracy_spec (by positivity) heps

theorem residualMeanAccuracy_spec {M K V epsilon : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (heps : 0 < epsilon) :
    0 < residualMeanAccuracy M K V epsilon ∧ residualMeanAccuracy M K V epsilon ≤ 1 ∧
      residualMeanAccuracy M K V epsilon * V ^ 2 ≤ 1 ∧
      3 * M * K * residualMeanAccuracy M K V epsilon * V ^ 2 ≤ epsilon := by
  have h := replacementAccuracy_spec (by positivity : 0 ≤ V ^ 2 * (1 + 3 * M * K)) (lt_min zero_lt_one heps)
  change 0 < residualMeanAccuracy M K V epsilon ∧ residualMeanAccuracy M K V epsilon ≤ 1 ∧
    V ^ 2 * (1 + 3 * M * K) * residualMeanAccuracy M K V epsilon ≤ min 1 epsilon at h
  have hmin1 : min (1 : ℝ) epsilon ≤ 1 := min_le_left _ _
  have hmine : min (1 : ℝ) epsilon ≤ epsilon := min_le_right _ _
  have heta : 0 ≤ residualMeanAccuracy M K V epsilon := h.1.le
  have hx : 0 ≤ 3 * M * K * residualMeanAccuracy M K V epsilon * V ^ 2 := by positivity
  have hy : 0 ≤ residualMeanAccuracy M K V epsilon * V ^ 2 := by positivity
  refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> nlinarith [h.2.2]

theorem residual_three_term_budget {M K F T S cap V eta delta rho epsilon : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hF : 0 ≤ F) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hcap : 0 ≤ cap) (hV : cap ≤ V) (heta : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hdelta : 0 ≤ delta) (hrho : 0 ≤ rho)
    (henergy : eta * V ^ 2 ≤ 1)
    (hcancel : 3 * M * K * eta * V ^ 2 ≤ epsilon)
    (hpoint : 6 * M * S * F * delta ≤ epsilon) (hgrid : 6 * M * S * T * rho ≤ epsilon) :
    M * (K * (eta * cap) ^ 2 + (F * delta + T * rho) * S * (1 + eta * cap ^ 2)) ≤ epsilon := by
  have hsq : cap ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hcap hV 2
  have hmean : eta * cap ^ 2 ≤ eta * V ^ 2 := mul_le_mul_of_nonneg_left hsq heta
  have hcancel' : (eta * cap) ^ 2 ≤ eta * V ^ 2 := by
    calc
      _ = eta * (eta * cap ^ 2) := by ring
      _ ≤ 1 * (eta * cap ^ 2) := mul_le_mul_of_nonneg_right heta1 (by positivity)
      _ ≤ _ := by simpa only [one_mul] using hmean
  calc
    _ ≤ M * (K * (eta * V ^ 2) + (F * delta + T * rho) * S * 2) := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply add_le_add (mul_le_mul_of_nonneg_left hcancel' hK)
      apply mul_le_mul_of_nonneg_left (by linarith : 1 + eta * cap ^ 2 ≤ 2)
      positivity
    _ = M * K * eta * V ^ 2 + 2 * M * S * F * delta + 2 * M * S * T * rho := by ring
    _ ≤ epsilon := by nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineSliceC2Difference
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def operatorPrecompose (J : E →L[ℝ] X) :
    (X →L[ℝ] Y) →L[ℝ] (E →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ E X Y).flip J

theorem operatorPrecompose_apply (J : E →L[ℝ] X) (A : X →L[ℝ] Y) :
    operatorPrecompose J A = A.comp J := rfl

theorem operatorPrecompose_norm_le (J : E →L[ℝ] X) :
    ‖operatorPrecompose (Y := Y) J‖ ≤ ‖J‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J)
  intro A
  exact (A.opNorm_comp_le J).trans_eq (mul_comm _ _)

theorem affineSlice_fderiv (F : X → Y) (c : X) (J : E →L[ℝ] X) (x : E)
    (hF : DifferentiableAt ℝ F (c + J x)) :
    fderiv ℝ (fun y => F (c + J y)) x = (fderiv ℝ F (c + J x)).comp J := by
  exact (hF.hasFDerivAt.comp x (J.hasFDerivAt.const_add c)).fderiv

theorem affineSlice_fderiv_norm_le (F : X → Y) (c : X) (J : E →L[ℝ] X) (x : E)
    (hF : DifferentiableAt ℝ F (c + J x)) (hJ : ‖J‖ ≤ 1) {H : ℝ}
    (hH : ‖fderiv ℝ F (c + J x)‖ ≤ H) :
    ‖fderiv ℝ (fun y => F (c + J y)) x‖ ≤ H := by
  rw [affineSlice_fderiv F c J x hF]
  calc
    _ ≤ ‖fderiv ℝ F (c + J x)‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ H * 1 := mul_le_mul hH hJ (norm_nonneg J) ((norm_nonneg _).trans hH)
    _ = H := mul_one H

theorem affineSlice_second_fderiv_norm_le (F : X → Y) (hF : ContDiff ℝ 2 F)
    (c : X) (J : E →L[ℝ] X) (x : E) (hJ : ‖J‖ ≤ 1) {H : ℝ}
    (hH : ‖fderiv ℝ (fderiv ℝ F) (c + J x)‖ ≤ H) :
    ‖fderiv ℝ (fderiv ℝ (fun y => F (c + J y))) x‖ ≤ H := by
  let L : (X →L[ℝ] Y) →L[ℝ] (E →L[ℝ] Y) := operatorPrecompose J
  let g : E → (X →L[ℝ] Y) := fun y => fderiv ℝ F (c + J y)
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hg := ((hD.differentiable one_ne_zero (c + J x)).hasFDerivAt.comp x
    (J.hasFDerivAt.const_add c))
  have hg' : HasFDerivAt g ((fderiv ℝ (fderiv ℝ F) (c + J x)).comp J) x := hg
  have he : fderiv ℝ (fun y => F (c + J y)) = L ∘ g := by
    funext y
    exact affineSlice_fderiv F c J y (hF.differentiable (by norm_num) _)
  rw [he, fderiv_comp x L.differentiableAt hg'.differentiableAt, L.fderiv, hg'.fderiv]
  have hL : ‖L‖ ≤ 1 := (operatorPrecompose_norm_le J).trans hJ
  have hinner : ‖(fderiv ℝ (fderiv ℝ F) (c + J x)).comp J‖ ≤ H := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ F) (c + J x)‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ H * 1 := mul_le_mul hH hJ (norm_nonneg J)
        ((norm_nonneg (fderiv ℝ (fderiv ℝ F) (c + J x))).trans hH)
      _ = H := mul_one H
  calc
    _ ≤ ‖L‖ * ‖(fderiv ℝ (fderiv ℝ F) (c + J x)).comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * H := mul_le_mul hL hinner
      (norm_nonneg ((fderiv ℝ (fderiv ℝ F) (c + J x)).comp J)) zero_le_one
    _ = H := one_mul H

end Erdos3

end

section

namespace Erdos3

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem second_fderiv_sub (F G : X → Y) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : X) :
    fderiv ℝ (fderiv ℝ (fun y => F y - G y)) x =
      fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x := by
  have he : fderiv ℝ (fun y => F y - G y) = fun y => fderiv ℝ F y - fderiv ℝ G y := by
    funext y
    exact fderiv_sub (hF.differentiable (by norm_num) y) (hG.differentiable (by norm_num) y)
  rw [he]
  exact fderiv_sub ((hF.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable one_ne_zero x)
    ((hG.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable one_ne_zero x)

theorem affineSlice_first_difference_bound (F G : X → Y)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (b : X)
    (J : E →L[ℝ] X) (hJ : ‖J‖ ≤ 1) (x : E) {ε : ℝ}
    (herr : ‖fderiv ℝ F (b + J x) - fderiv ℝ G (b + J x)‖ ≤ ε) :
    ‖fderiv ℝ (fun y => F (b + J y)) x - fderiv ℝ (fun y => G (b + J y)) x‖ ≤ ε := by
  rw [affineSlice_fderiv F b J x (hF.differentiable (by norm_num) _),
    affineSlice_fderiv G b J x (hG.differentiable (by norm_num) _), ← ContinuousLinearMap.sub_comp]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)).trans herr

theorem affineSlice_second_difference_bound (F G : X → Y)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (b : X)
    (J : E →L[ℝ] X) (hJ : ‖J‖ ≤ 1) (x : E) {ε : ℝ}
    (herr : ‖fderiv ℝ (fderiv ℝ F) (b + J x) - fderiv ℝ (fderiv ℝ G) (b + J x)‖ ≤ ε) :
    ‖fderiv ℝ (fderiv ℝ (fun y => F (b + J y))) x -
      fderiv ℝ (fderiv ℝ (fun y => G (b + J y))) x‖ ≤ ε := by
  have hs : ‖fderiv ℝ (fderiv ℝ (fun y => F y - G y)) (b + J x)‖ ≤ ε := by
    rw [second_fderiv_sub F G hF hG]
    exact herr
  have ht := affineSlice_second_fderiv_norm_le (fun y => F y - G y) (hF.sub hG) b J x hJ hs
  have hFs : ContDiff ℝ 2 (fun y => F (b + J y)) := hF.comp (contDiff_const.add J.contDiff)
  have hGs : ContDiff ℝ 2 (fun y => G (b + J y)) := hG.comp (contDiff_const.add J.contDiff)
  rw [second_fderiv_sub (fun y => F (b + J y)) (fun y => G (b + J y)) hFs hGs] at ht
  exact ht

theorem affineSlice_c2_difference_bound (F G : X → Y)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (b : X)
    (J : E →L[ℝ] X) (hJ : ‖J‖ ≤ 1) (x : E) {ε : ℝ}
    (herr : ‖F (b + J x) - G (b + J x)‖ ≤ ε ∧
      ‖fderiv ℝ F (b + J x) - fderiv ℝ G (b + J x)‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ F) (b + J x) - fderiv ℝ (fderiv ℝ G) (b + J x)‖ ≤ ε) :
    ‖F (b + J x) - G (b + J x)‖ ≤ ε ∧
      ‖fderiv ℝ (fun y => F (b + J y)) x - fderiv ℝ (fun y => G (b + J y)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => F (b + J y))) x -
        fderiv ℝ (fderiv ℝ (fun y => G (b + J y))) x‖ ≤ ε :=
  ⟨herr.1, affineSlice_first_difference_bound F G hF hG b J hJ x herr.2.1,
    affineSlice_second_difference_bound F G hF hG b J hJ x herr.2.2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateInjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def coordinateInjection {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ∑ i, (ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) (f i)).comp (ContinuousLinearMap.proj i)

theorem coordinateInjection_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) :
    coordinateInjection f x = ∑ i, Pi.single (f i) (x i) := by
  simp only [coordinateInjection, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ContinuousLinearMap.proj_apply]

theorem coordinateInjection_at_image {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) (x : ι → ℝ) (i : ι) :
    coordinateInjection f x (f i) = x i := by
  classical
  simp only [coordinateInjection_apply, Finset.sum_apply, Pi.single_apply]
  simp [hf.eq_iff]

theorem coordinateInjection_off_image {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (j : κ) (hj : ∀ i, f i ≠ j) :
    coordinateInjection f x j = 0 := by
  have hji : ∀ i, j ≠ f i := fun i => (hj i).symm
  simp only [coordinateInjection_apply, Finset.sum_apply, Pi.single_apply, hji, ite_false,
    Finset.sum_const_zero]

theorem coordinateInjection_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) : ‖coordinateInjection f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro j
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [coordinateInjection_at_image f hf]
    exact norm_le_pi_norm x i
  · rw [coordinateInjection_off_image f x j (not_exists.mp hj), norm_zero]
    exact norm_nonneg x

theorem coordinateInjection_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (i : ι) :
    coordinateInjection f (Pi.single i 1) = Pi.single (f i) 1 := by
  rw [coordinateInjection_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteInversePerturbation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_twice_mul_of_inverse_perturbation
    (A B : E →L[ℝ] E) (hA : A.IsInvertible) (K : ℝ≥0)
    (hK : ‖A.inverse‖ ≤ K) (hsmall : (K : ℝ) * ‖B - A‖ ≤ 1 / 2) (v : E) :
    ‖v‖ ≤ 2 * (K : ℝ) * ‖B v‖ := by
  have hid : v = A.inverse (B v) - A.inverse ((B - A) v) := by
    rw [← map_sub]
    simp only [sub_apply, sub_sub_cancel, hA.inverse_apply_self]
  have hmain : ‖A.inverse (B v)‖ ≤ (K : ℝ) * ‖B v‖ :=
    (A.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have herr : ‖A.inverse ((B - A) v)‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    calc
      _ ≤ ‖A.inverse‖ * ‖(B - A) v‖ := A.inverse.le_opNorm _
      _ ≤ (K : ℝ) * (‖B - A‖ * ‖v‖) :=
        mul_le_mul hK ((B - A).le_opNorm _) (norm_nonneg _) K.coe_nonneg
      _ = ((K : ℝ) * ‖B - A‖) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hnorm : ‖v‖ ≤ (K : ℝ) * ‖B v‖ + (1 / 2 : ℝ) * ‖v‖ := by
    calc
      ‖v‖ = ‖A.inverse (B v) - A.inverse ((B - A) v)‖ := congrArg norm hid
      _ ≤ ‖A.inverse (B v)‖ + ‖A.inverse ((B - A) v)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hmain herr
  linarith

theorem inverse_perturbation_bound [FiniteDimensional ℝ E]
    (A B : E →L[ℝ] E) (hA : A.IsInvertible) (K : ℝ≥0)
    (hK : ‖A.inverse‖ ≤ K) (hsmall : (K : ℝ) * ‖B - A‖ ≤ 1 / 2) :
    B.IsInvertible ∧ ‖B.inverse‖ ≤ 2 * (K : ℝ) := by
  have hlower := norm_le_twice_mul_of_inverse_perturbation A B hA K hK hsmall
  have hinj : Function.Injective B := by
    intro x y hxy
    have h := hlower (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hbij : Function.Bijective B :=
    ⟨hinj, LinearMap.surjective_of_injective (f := B.toLinearMap) hinj⟩
  have hB : B.IsInvertible :=
    ⟨(LinearEquiv.ofBijective B.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
  refine ⟨hB, B.inverse.opNorm_le_bound (by positivity) ?_⟩
  intro v
  simpa only [hB.self_apply_inverse] using hlower (B.inverse v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedRestrictionTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem normalizedRestriction_map_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (μ : Measure X) (ν : Measure Y) {c : ℝ≥0∞} (hc : c ≠ 0) (hcfin : c ≠ ⊤)
    (hmap : μ.map e = c • ν) (s : Set X) :
    ((μ s)⁻¹ • μ.restrict s).map e =
      (ν (e '' s))⁻¹ • ν.restrict (e '' s) := by
  have hm : μ s = c * ν (e '' s) := by
    have h := congrArg (fun m : Measure Y => m (e '' s)) hmap
    simpa only [e.map_apply, Set.preimage_image_eq _ e.injective,
      Measure.smul_apply, smul_eq_mul] using h
  have hr : (μ.restrict s).map e = c • ν.restrict (e '' s) := by
    have h := e.restrict_map μ (e '' s)
    rw [hmap, Measure.restrict_smul, Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  rw [Measure.map_smul _ e.measurable.aemeasurable, hr, hm, smul_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hcfin), mul_right_comm,
    ENNReal.inv_mul_cancel hc hcfin, one_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FactoredC2Difference
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem factoredDifference_fderiv (F G R : E → Y) (t : ℝ)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hR : Differentiable ℝ R)
    (he : ∀ x, F x - G x = t • R x) (x : E) :
    fderiv ℝ F x - fderiv ℝ G x = t • fderiv ℝ R x := by
  rw [← fderiv_sub (hF x) (hG x), show F - G = t • R from funext he,
    fderiv_const_smul (hR x)]

theorem factoredDifference_second_fderiv (F G R : E → Y) (t : ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 2 R)
    (he : ∀ x, F x - G x = t • R x) (x : E) :
    fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x = t • fderiv ℝ (fderiv ℝ R) x := by
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hR' : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (by norm_num)
  exact factoredDifference_fderiv _ _ _ t (hF'.differentiable one_ne_zero)
    (hG'.differentiable one_ne_zero) (hR'.differentiable one_ne_zero)
    (factoredDifference_fderiv F G R t (hF.differentiable (by norm_num))
      (hG.differentiable (by norm_num)) (hR.differentiable (by norm_num)) he) x

theorem factoredDifference_c2_bounds (F G R : E → Y) (t : ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 2 R)
    (he : ∀ x, F x - G x = t • R x) (x : E) {B₀ B₁ B₂ : ℝ}
    (h₀ : ‖R x‖ ≤ B₀) (h₁ : ‖fderiv ℝ R x‖ ≤ B₁) (h₂ : ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ B₂) :
    ‖F x - G x‖ ≤ |t| * B₀ ∧ ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ |t| * B₁ ∧
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x‖ ≤ |t| * B₂ := by
  rw [he x, factoredDifference_fderiv F G R t (hF.differentiable (by norm_num))
    (hG.differentiable (by norm_num)) (hR.differentiable (by norm_num)) he x,
    factoredDifference_second_fderiv F G R t hF hG hR he x]
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_smul_le t (R x)).trans (mul_le_mul_of_nonneg_left h₀ (abs_nonneg t))
  · exact (ContinuousLinearMap.opNorm_smul_le t (fderiv ℝ R x)).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg t))
  · exact (ContinuousLinearMap.opNorm_smul_le t (fderiv ℝ (fderiv ℝ R) x)).trans
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg t))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DynkinTrees
noncomputable section
namespace OAI

section

namespace Erdos3

abbrev WordPolynomial (X : Type*) := MonoidAlgebra ℚ (FreeSemigroup X)

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def rightBracket (x : L) : Module.End ℚ L where
  toFun z := ⁅z, x⁆
  map_add' z w := add_lie z w x
  map_smul' c z := smul_lie c z x

@[simp] theorem rightBracket_apply (x z : L) : rightBracket x z = ⁅z, x⁆ := rfl

def rightBracketList (f : X → L) : List X → Module.End ℚ L
  | [] => 1
  | x :: xs => rightBracketList f xs * rightBracket (f x)

@[simp] theorem rightBracketList_nil (f : X → L) : rightBracketList f [] = 1 := rfl
@[simp] theorem rightBracketList_cons (f : X → L) (x : X) (xs : List X) :
    rightBracketList f (x :: xs) = rightBracketList f xs * rightBracket (f x) := rfl

theorem rightBracketList_append (f : X → L) (xs ys : List X) :
    rightBracketList f (xs ++ ys) = rightBracketList f ys * rightBracketList f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, rightBracketList_cons, ih, mul_assoc]

def rightBracketWord (f : X → L) (w : FreeSemigroup X) : Module.End ℚ L :=
  rightBracketList f (w.head :: w.tail)

theorem rightBracketWord_mul (f : X → L) (u v : FreeSemigroup X) :
    rightBracketWord f (u * v) = rightBracketWord f v * rightBracketWord f u := by
  change rightBracketList f ((u.head :: u.tail) ++ (v.head :: v.tail)) = _
  exact rightBracketList_append f _ _

def dynkinWord (f : X → L) (w : FreeSemigroup X) : L :=
  rightBracketList f w.tail (f w.head)

theorem dynkinWord_mul (f : X → L) (u v : FreeSemigroup X) :
    dynkinWord f (u * v) = rightBracketWord f v (dynkinWord f u) := by
  simp only [dynkinWord, FreeSemigroup.tail_mul, FreeSemigroup.head_mul,
    rightBracketList_append, Module.End.mul_apply, rightBracketWord]

noncomputable def wordLinearMap {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeSemigroup X → M) : WordPolynomial X →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] theorem wordLinearMap_single {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeSemigroup X → M) (w : FreeSemigroup X) (r : ℚ) :
    wordLinearMap v (MonoidAlgebra.single w r) = r • v w := by
  simp [wordLinearMap]

noncomputable def dynkinMap (f : X → L) : WordPolynomial X →ₗ[ℚ] L :=
  wordLinearMap (dynkinWord f)

noncomputable def rightAction (f : X → L) : WordPolynomial X →ₗ[ℚ] Module.End ℚ L :=
  wordLinearMap (rightBracketWord f)

@[simp] theorem dynkinMap_single (f : X → L) (w : FreeSemigroup X) (r : ℚ) :
    dynkinMap f (MonoidAlgebra.single w r) = r • dynkinWord f w := wordLinearMap_single _ _ _

@[simp] theorem rightAction_single (f : X → L) (w : FreeSemigroup X) (r : ℚ) :
    rightAction f (MonoidAlgebra.single w r) = r • rightBracketWord f w :=
  wordLinearMap_single _ _ _

theorem rightAction_mul (f : X → L) (p q : WordPolynomial X) :
    rightAction f (p * q) = rightAction f q * rightAction f p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [add_mul, h₁, h₂, mul_add]
  | single u r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂, add_mul]
    | single v t =>
      simp only [MonoidAlgebra.single_mul_single, rightAction_single, rightBracketWord_mul]
      rw [smul_mul_smul, mul_comm r t]

theorem dynkinMap_mul (f : X → L) (p q : WordPolynomial X) :
    dynkinMap f (p * q) = rightAction f q (dynkinMap f p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single u r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂]
    | single v t =>
      simp only [MonoidAlgebra.single_mul_single, dynkinMap_single, rightAction_single,
        dynkinWord_mul, LinearMap.smul_apply, map_smul, smul_smul]

end Erdos3

end

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def lieTreeEval (f : X → L) : FreeMagma X → L
  | .of x => f x
  | .mul u v => ⁅lieTreeEval f u, lieTreeEval f v⁆

noncomputable def commutatorTree : FreeMagma X → WordPolynomial X
  | .of x => MonoidAlgebra.single (FreeSemigroup.of x) 1
  | .mul u v => commutatorTree u * commutatorTree v - commutatorTree v * commutatorTree u

theorem rightBracket_lie (u v : L) :
    rightBracket ⁅u, v⁆ = rightBracket v * rightBracket u - rightBracket u * rightBracket v := by
  ext z
  change ⁅z, ⁅u, v⁆⁆ = ⁅⁅z, u⁆, v⁆ - ⁅⁅z, v⁆, u⁆
  rw [leibniz_lie, ← lie_skew u ⁅z, v⁆, sub_eq_add_neg]

theorem rightAction_commutatorTree (f : X → L) (t : FreeMagma X) :
    rightAction f (commutatorTree t) = rightBracket (lieTreeEval f t) := by
  induction t using FreeMagma.rec with
  | of x =>
    simp [commutatorTree, lieTreeEval, rightBracketWord, FreeSemigroup.of]
  | mul u v hu hv =>
    simp only [commutatorTree, map_sub, rightAction_mul, hu, hv, lieTreeEval, rightBracket_lie]

theorem dynkinMap_commutatorTree (f : X → L) (t : FreeMagma X) :
    dynkinMap f (commutatorTree t) = (t.length : ℚ) • lieTreeEval f t := by
  induction t using FreeMagma.rec with
  | of x => simp [commutatorTree, lieTreeEval, dynkinWord, FreeSemigroup.of]
  | mul u v hu hv =>
    simp only [commutatorTree, map_sub, dynkinMap_mul, rightAction_commutatorTree,
      hu, hv, rightBracket_apply, smul_lie, FreeMagma.length, Nat.cast_add,
      lieTreeEval, add_smul]
    rw [← lie_skew (lieTreeEval f v) (lieTreeEval f u), smul_neg, sub_neg_eq_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TensorContraction
noncomputable section
namespace OAI

section

namespace Erdos3
open TensorProduct
variable {A : Type*} [Ring A] [Algebra ℚ A]

noncomputable def tensorContract (S T : A →ₗ[ℚ] A) : A ⊗[ℚ] A →ₗ[ℚ] A :=
  (LinearMap.mul' ℚ A).comp (TensorProduct.map S T)

@[simp] theorem tensorContract_tmul (S T : A →ₗ[ℚ] A) (a b : A) :
    tensorContract S T (a ⊗ₜ[ℚ] b) = S a * T b := by
  simp [tensorContract]

theorem tensorContract_mul_left (S T : A →ₗ[ℚ] A)
    (hS : ∀ a b, S (a * b) = S b * S a) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S T (t * (a ⊗ₜ[ℚ] 1)) = S a * tensorContract S T t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, mul_add]

theorem tensorContract_id_mul_right (S : A →ₗ[ℚ] A) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S LinearMap.id (t * (1 ⊗ₜ[ℚ] a)) =
      tensorContract S LinearMap.id t * a := by
  induction t using TensorProduct.inductionOn with
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]

theorem tensorContract_derivation_mul_right (S T : A →ₗ[ℚ] A)
    (hT : ∀ a b, T (a * b) = T a * b + a * T b) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S T (t * (1 ⊗ₜ[ℚ] a)) =
      tensorContract S T t * a + tensorContract S LinearMap.id t * T a := by
  induction t using TensorProduct.inductionOn with
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, hT, mul_add, mul_assoc]
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    abel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DynkinProjection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def WordHomogeneous (n : ℕ) (p : WordPolynomial X) : Prop :=
  ∀ w, p.coeff w ≠ 0 → w.length = n

theorem WordHomogeneous.sub {n : ℕ} {p q : WordPolynomial X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous n q) : WordHomogeneous n (p - q) := by
  intro w hw
  by_cases h : p.coeff w = 0
  · apply hq w
    intro he
    apply hw
    change p.coeff w - q.coeff w = 0
    rw [h, he, sub_zero]
  · exact hp w h

theorem WordHomogeneous.mul {n m : ℕ} {p q : WordPolynomial X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous m q) : WordHomogeneous (n + m) (p * q) := by
  classical
  intro w hw
  by_contra hlen
  apply hw
  rw [MonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  have hu' := hp u (Finsupp.mem_support_iff.mp hu)
  have hv' := hq v (Finsupp.mem_support_iff.mp hv)
  have hne : u * v ≠ w := by
    intro he
    apply hlen
    rw [← he, FreeSemigroup.length_mul, hu', hv']
  simp only [hne, ite_false]

theorem commutatorTree_homogeneous (t : FreeMagma X) :
    WordHomogeneous t.length (commutatorTree t) := by
  induction t using FreeMagma.rec with
  | of x =>
    intro w hw
    have he : FreeSemigroup.of x = w := by
      classical
      by_contra hn
      apply hw
      simp [commutatorTree, hn]
    rw [← he]
    rfl
  | mul u v hu hv =>
    apply (hu.mul hv).sub
    simpa only [Nat.add_comm v.length u.length] using hv.mul hu

noncomputable def dynkinProjection (f : X → L) : WordPolynomial X →ₗ[ℚ] L :=
  wordLinearMap (fun w => (w.length : ℚ)⁻¹ • dynkinWord f w)

theorem dynkinProjection_homogeneous (f : X → L) {n : ℕ} {p : WordPolynomial X}
    (hp : WordHomogeneous n p) : dynkinProjection f p = (n : ℚ)⁻¹ • dynkinMap f p := by
  classical
  change p.coeff.sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) =
    (n : ℚ)⁻¹ • p.coeff.sum (fun w r => r • dynkinWord f w)
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [hp w (Finsupp.mem_support_iff.mp hw), smul_comm]

theorem dynkinProjection_commutatorTree (f : X → L) (t : FreeMagma X) :
    dynkinProjection f (commutatorTree t) = lieTreeEval f t := by
  rw [dynkinProjection_homogeneous f (commutatorTree_homogeneous t),
    dynkinMap_commutatorTree, inv_smul_smul₀]
  exact_mod_cast (Nat.ne_zero_of_lt t.length_pos)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrincipalCoefficientSource
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory ProbabilityTheory

theorem finiteProductMarginal_measurePreserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun x : I → X => fun j => x (e j))
      (Measure.pi μ) (Measure.pi (fun j => μ (e j))) := by
  have hind : iIndepFun (fun i (x : I → X) => x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsel := iIndepFun.precomp he hind
  have hm := hsel.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)
  refine ⟨by fun_prop, hm.trans ?_⟩
  congr 1
  funext j
  exact (measurePreserving_eval μ (e j)).map_eq

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem finiteProduct_coordinates_ae {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (P : I → X → Prop)
    (hP : ∀ i, ∀ᵐ x ∂μ i, P i x) : ∀ᵐ x ∂Measure.pi μ, ∀ i, P i (x i) :=
  Filter.eventually_all.mpr (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hP i))

noncomputable def principalCoefficientBudget {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (C : D → ℝ) : ℝ :=
  ∑ d, (Fintype.card (B d) : ℝ) * C d

theorem principalCoefficientBudget_nonneg {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] {C : D → ℝ} (hC : ∀ d, 0 ≤ C d) :
    0 ≤ principalCoefficientBudget B C :=
  Finset.sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _) (hC d))

theorem principalCoefficientBudget_axis_le {D : Type*} [Fintype D]
    {B : D → Type*} [∀ d, Fintype (B d)] (c : ∀ d, B d → ℝ) {C : D → ℝ}
    (hC : ∀ d, 0 ≤ C d) (hc : ∀ d b, |c d b| ≤ C d) (d : D) :
    (∑ b, |c d b|) ≤ principalCoefficientBudget B C := by
  classical
  calc
    _ ≤ ∑ _b : B d, C d := Finset.sum_le_sum (fun b _ => hc d b)
    _ = (Fintype.card (B d) : ℝ) * C d := by simp
    _ ≤ _ := Finset.single_le_sum
      (fun e _ => mul_nonneg (Nat.cast_nonneg (Fintype.card (B e))) (hC e)) (Finset.mem_univ d)

theorem independentPrincipalSource_bounds {D Z : Type*} [Fintype D] [Fintype Z]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (μ : (Σ d, B d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure (Z → ℝ)) [IsProbabilityMeasure ν]
    (c₀ C : D → ℝ) (hC : ∀ d, 0 ≤ C d)
    (hμ : ∀ i, ∀ᵐ u ∂μ i, c₀ i.1 ≤ |u| ∧ |u| ≤ C i.1)
    (hν : ∀ᵐ z ∂ν, ∀ j, |z j| ≤ 1) :
    ∀ᵐ p ∂(Measure.pi μ).prod ν,
      (∀ j, |p.2 j| ≤ 1) ∧ (∀ d b, c₀ d ≤ |p.1 ⟨d, b⟩| ∧ |p.1 ⟨d, b⟩| ≤ C d) ∧
      (∀ d, (∑ b, |p.1 ⟨d, b⟩|) ≤ principalCoefficientBudget B C) := by
  have hpi := finiteProduct_coordinates_ae μ (fun i u => c₀ i.1 ≤ |u| ∧ |u| ≤ C i.1) hμ
  have hl := (measurePreserving_fst (μ := Measure.pi μ) (ν := ν)).quasiMeasurePreserving.ae hpi
  have hr := (measurePreserving_snd (μ := Measure.pi μ) (ν := ν)).quasiMeasurePreserving.ae hν
  filter_upwards [hl, hr] with p hp hq
  refine ⟨hq, (fun d b => hp ⟨d, b⟩), ?_⟩
  exact principalCoefficientBudget_axis_le (fun d b => p.1 ⟨d, b⟩) hC (fun d b => (hp ⟨d, b⟩).2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteArrayMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem finiteArray_uncurry_measurePreserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : I → J → Measure X) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi (fun i => Measure.pi (μ i))) (Measure.pi (fun ij : I × J => μ ij.1 ij.2)) := by
  refine ⟨(MeasurableEquiv.curry I J X).symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry I J X).symm.measurable (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry I J X).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext x
    constructor
    · intro hx i _ j _
      exact hx (i, j) (Set.mem_univ _)
    · intro hx ij _
      exact hx ij.1 (Set.mem_univ _) ij.2 (Set.mem_univ _)
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_prod_type]

def finiteArrayTranspose (I J X : Type*) [MeasurableSpace X] : (I → J → X) ≃ᵐ (J → I → X) :=
  ((MeasurableEquiv.curry I J X).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : J × I => X) (Equiv.prodComm I J))).trans
      (MeasurableEquiv.curry J I X)

theorem finiteArrayTranspose_apply {I J X : Type*} [MeasurableSpace X]
    (x : I → J → X) (j : J) (i : I) : finiteArrayTranspose I J X x j i = x i j := rfl

theorem finiteArrayTranspose_measurePreserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : I → J → Measure X) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (finiteArrayTranspose I J X)
      (Measure.pi (fun i => Measure.pi (μ i))) (Measure.pi (fun j => Measure.pi (fun i => μ i j))) := by
  have h₁ := finiteArray_uncurry_measurePreserving μ
  have h₂ := measurePreserving_piCongrLeft (fun ji : J × I => μ ji.2 ji.1) (Equiv.prodComm I J)
  have h₃ := (finiteArray_uncurry_measurePreserving (fun j i => μ i j)).symm
    (MeasurableEquiv.curry J I X).symm
  exact h₃.comp (h₂.comp h₁)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreePrimitiveCriterion
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

noncomputable instance wordPolynomialLieRing : LieRing (WordPolynomial X) where
  bracket p q := p * q - q * p
  add_lie p q r := by change (p + q) * r - r * (p + q) = _; simp [add_mul, mul_add]; abel
  lie_add p q r := by change p * (q + r) - (q + r) * p = _; simp [add_mul, mul_add]; abel
  lie_self p := by change p * p - p * p = 0; exact sub_self _
  leibniz_lie p q r := by
    change p * (q * r - r * q) - (q * r - r * q) * p =
      (p * q - q * p) * r - r * (p * q - q * p) +
        (q * (p * r - r * p) - (p * r - r * p) * q)
    noncomm_ring

noncomputable instance wordPolynomialLieAlgebra : LieAlgebra ℚ (WordPolynomial X) where
  lie_smul c p q := by
    change p * (c • q) - (c • q) * p = c • (p * q - q * p)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp] theorem wordPolynomial_lie (p q : WordPolynomial X) : ⁅p, q⁆ = p * q - q * p := rfl

noncomputable def freeLieWordExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ WordPolynomial X :=
  FreeLieAlgebra.lift ℚ (fun x => MonoidAlgebra.single (FreeSemigroup.of x) 1)

@[simp] theorem freeLieWordExpansion_of (x : X) :
    freeLieWordExpansion (FreeLieAlgebra.of ℚ x) = MonoidAlgebra.single (FreeSemigroup.of x) 1 :=
  FreeLieAlgebra.lift_of_apply _ _

theorem freeLieWordExpansion_tree (t : FreeMagma X) :
    freeLieWordExpansion (lieTreeEval (FreeLieAlgebra.of ℚ) t) = commutatorTree t := by
  induction t using FreeMagma.rec with
  | of x => exact freeLieWordExpansion_of x
  | mul u v hu hv =>
    change freeLieWordExpansion ⁅lieTreeEval (FreeLieAlgebra.of ℚ) u,
      lieTreeEval (FreeLieAlgebra.of ℚ) v⁆ = _
    rw [LieHom.map_lie, hu, hv]
    rfl

theorem freeLie_mk_single_tree (t : FreeMagma X) :
    (FreeLieAlgebra.mk ℚ (MonoidAlgebra.single t 1) : FreeLieAlgebra ℚ X) =
      lieTreeEval (FreeLieAlgebra.of ℚ) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul u v hu hv =>
    have hs := MonoidAlgebra.single_mul_single u v (1 : ℚ) 1
    simp only [one_mul] at hs
    change FreeLieAlgebra.mk ℚ (MonoidAlgebra.single (u * v) 1) = _
    rw [← hs, map_mul]
    change ⁅(FreeLieAlgebra.mk ℚ (MonoidAlgebra.single u 1) : FreeLieAlgebra ℚ X),
      (FreeLieAlgebra.mk ℚ (MonoidAlgebra.single v 1) : FreeLieAlgebra ℚ X)⁆ = _
    rw [hu, hv]
    rfl

theorem freeLie_linear_induction (P : FreeLieAlgebra ℚ X → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℚ) x, P x → P (r • x))
    (ht : ∀ t : FreeMagma X, P (lieTreeEval (FreeLieAlgebra.of ℚ) t))
    (x : FreeLieAlgebra ℚ X) : P x := by
  refine Quot.inductionOn x ?_
  intro q
  change P (FreeLieAlgebra.mk ℚ q)
  induction q using MonoidAlgebra.induction_linear with
  | zero =>
    change P (0 : FreeLieAlgebra ℚ X)
    exact hz
  | add p q hp hq =>
    change P ((FreeLieAlgebra.mk ℚ p : FreeLieAlgebra ℚ X) +
      (FreeLieAlgebra.mk ℚ q : FreeLieAlgebra ℚ X))
    exact ha _ _ hp hq
  | single t r =>
    have he : MonoidAlgebra.single t r = r • MonoidAlgebra.single t (1 : ℚ) := by simp
    rw [he, map_smul, freeLie_mk_single_tree]
    exact hs r _ (ht t)

theorem dynkinProjection_freeLieWordExpansion (x : FreeLieAlgebra ℚ X) :
    dynkinProjection (FreeLieAlgebra.of ℚ) (freeLieWordExpansion x) = x := by
  apply freeLie_linear_induction (fun x =>
    dynkinProjection (FreeLieAlgebra.of ℚ) (freeLieWordExpansion x) = x)
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro r x hx
    simp only [map_smul, hx]
  · intro t
    rw [freeLieWordExpansion_tree, dynkinProjection_commutatorTree]

theorem freeLieWordExpansion_injective :
    Function.Injective (freeLieWordExpansion (X := X)) :=
  Function.LeftInverse.injective dynkinProjection_freeLieWordExpansion

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}
attribute [local instance] LieRing.ofAssociativeRing

noncomputable def wordPolynomialEmbedding : WordPolynomial X →ₙₐ[ℚ] FreeAlgebra ℚ X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom.toNonUnitalAlgHom).comp
    (MonoidAlgebra.mapDomainNonUnitalAlgHom ℚ ℚ FreeSemigroup.toFreeMonoid)

theorem wordPolynomialEmbedding_injective : Function.Injective (wordPolynomialEmbedding (X := X)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.injective.comp
    (MonoidAlgebra.mapDomain_injective FreeSemigroup.toFreeMonoid_injective)

@[simp] theorem wordPolynomialEmbedding_generator (x : X) :
    wordPolynomialEmbedding (MonoidAlgebra.single (FreeSemigroup.of x) 1) = FreeAlgebra.ι ℚ x := by
  let e : FreeAlgebra ℚ X ≃ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid X) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  change e.symm (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid
    (MonoidAlgebra.single (FreeSemigroup.of x) 1)) = _
  rw [MonoidAlgebra.mapDomain_single, FreeSemigroup.toFreeMonoid_of]
  apply e.injective
  rw [e.apply_symm_apply]
  change MonoidAlgebra.single (FreeMonoid.of x) 1 =
    FreeAlgebra.lift ℚ (fun x => MonoidAlgebra.of ℚ (FreeMonoid X) (FreeMonoid.of x))
      (FreeAlgebra.ι ℚ x)
  rw [FreeAlgebra.lift_ι_apply]
  rfl

noncomputable def wordPolynomialEmbeddingLie : WordPolynomial X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X where
  toFun := wordPolynomialEmbedding
  map_add' := map_add wordPolynomialEmbedding
  map_smul' := map_smul wordPolynomialEmbedding
  map_lie' {p q} := by
    change wordPolynomialEmbedding (p * q - q * p) =
      wordPolynomialEmbedding p * wordPolynomialEmbedding q -
        wordPolynomialEmbedding q * wordPolynomialEmbedding p
    rw [map_sub, map_mul, map_mul]

noncomputable def freeLieAssociativeExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X :=
  FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ)

theorem wordPolynomialEmbedding_comp_freeLie :
    wordPolynomialEmbeddingLie.comp freeLieWordExpansion =
      (freeLieAssociativeExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X) := by
  apply FreeLieAlgebra.hom_ext
  intro x
  change wordPolynomialEmbedding (freeLieWordExpansion (FreeLieAlgebra.of ℚ x)) =
    freeLieAssociativeExpansion (FreeLieAlgebra.of ℚ x)
  rw [freeLieWordExpansion_of, wordPolynomialEmbedding_generator]
  exact (FreeLieAlgebra.lift_of_apply _ _).symm

theorem freeLieAssociativeExpansion_injective :
    Function.Injective (freeLieAssociativeExpansion (X := X)) := by
  rw [← wordPolynomialEmbedding_comp_freeLie]
  exact wordPolynomialEmbedding_injective.comp freeLieWordExpansion_injective

theorem freeLie_eq_of_associative_eq {p q : FreeLieAlgebra ℚ X}
    (h : freeLieAssociativeExpansion p = freeLieAssociativeExpansion q) : p = q :=
  freeLieAssociativeExpansion_injective h

theorem freeLie_universalEnveloping_injective :
    Function.Injective (UniversalEnvelopingAlgebra.ι ℚ (L := FreeLieAlgebra ℚ X)) := by
  intro p q hpq
  apply freeLieAssociativeExpansion_injective
  have h := congrArg (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℚ X) hpq
  change UniversalEnvelopingAlgebra.lift ℚ freeLieAssociativeExpansion
      (UniversalEnvelopingAlgebra.ι ℚ p) =
    UniversalEnvelopingAlgebra.lift ℚ freeLieAssociativeExpansion
      (UniversalEnvelopingAlgebra.ι ℚ q) at h
  simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using h

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}

noncomputable def freeWord : FreeMonoid X →* FreeAlgebra ℚ X :=
  FreeMonoid.lift (FreeAlgebra.ι ℚ)

@[simp] theorem freeWord_of (x : X) : freeWord (FreeMonoid.of x) = FreeAlgebra.ι ℚ x :=
  FreeMonoid.lift_eval_of _ _

theorem freeWord_coeff (w : FreeMonoid X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeWord w) = MonoidAlgebra.single w 1 := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.toMonoidHom.comp freeWord =
      MonoidAlgebra.of ℚ (FreeMonoid X) := by
    apply FreeMonoid.hom_eq
    intro x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  exact DFunLike.congr_fun h w

theorem freeWord_single_symm (w : FreeMonoid X) (r : ℚ) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w r) = r • freeWord w := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  simp only [AlgEquiv.apply_symm_apply, map_smul, freeWord_coeff]
  simp

noncomputable def freeWordLinearMap {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeMonoid X → M) : FreeAlgebra ℚ X →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp
    ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

@[simp] theorem freeWordLinearMap_word {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeMonoid X → M) (w : FreeMonoid X) : freeWordLinearMap v (freeWord w) = v w := by
  simp [freeWordLinearMap, freeWord_coeff]

theorem freeAlgebra_linear_induction (P : FreeAlgebra ℚ X → Prop)
    (hz : P 0) (ha : ∀ p q, P p → P q → P (p + q))
    (hs : ∀ (r : ℚ) p, P p → P (r • p)) (hw : ∀ w, P (freeWord w))
    (p : FreeAlgebra ℚ X) : P p := by
  obtain ⟨q, rfl⟩ := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.surjective p
  induction q using MonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using hz
  | add p q hp hq => simpa only [map_add] using ha _ _ hp hq
  | single w r => rw [freeWord_single_symm]; exact hs r _ (hw w)

theorem freeMonoid_induction_right (P : FreeMonoid X → Prop) (h1 : P 1)
    (hstep : ∀ w x, P w → P (w * FreeMonoid.of x)) (w : FreeMonoid X) : P w := by
  have h : ∀ xs : List X, P (FreeMonoid.ofList xs) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => exact h1
    | append_singleton xs x ih =>
      rw [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
      exact hstep _ _ ih
  exact h w.toList

noncomputable def freeDegree : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  freeWordLinearMap (fun w => (w.length : ℚ) • freeWord w)

@[simp] theorem freeDegree_word (w : FreeMonoid X) :
    freeDegree (freeWord w) = (w.length : ℚ) • freeWord w := freeWordLinearMap_word _ _

@[simp] theorem freeDegree_one : freeDegree (1 : FreeAlgebra ℚ X) = 0 := by
  have h := freeDegree_word (1 : FreeMonoid X)
  simpa [FreeMonoid.length] using h

@[simp] theorem freeDegree_generator (x : X) : freeDegree (FreeAlgebra.ι ℚ x) = FreeAlgebra.ι ℚ x := by
  have h := freeDegree_word (FreeMonoid.of x)
  simpa [FreeMonoid.length] using h

theorem freeDegree_mul (p q : FreeAlgebra ℚ X) :
    freeDegree (p * q) = freeDegree p * q + p * freeDegree q := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDegree (p * q) = freeDegree p * q + p * freeDegree q)
  · simp
  · intro p₁ p₂ h₁ h₂
    simp only [add_mul, map_add, h₁, h₂]
    abel
  · intro r p hp
    simp only [smul_mul_assoc, map_smul, hp, smul_add]
  · intro u
    apply freeAlgebra_linear_induction (fun q =>
      freeDegree (freeWord u * q) = freeDegree (freeWord u) * q + freeWord u * freeDegree q)
    · simp
    · intro q₁ q₂ h₁ h₂
      simp only [mul_add, map_add, h₁, h₂]
      abel
    · intro r q hq
      simp only [mul_smul_comm, map_smul, hq, smul_add]
    · intro v
      rw [← map_mul, freeDegree_word, FreeMonoid.length_mul, Nat.cast_add, add_smul,
        map_mul, freeDegree_word, freeDegree_word, smul_mul_assoc, mul_smul_comm]

end Erdos3

end

section

namespace Erdos3

variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem map_lieTreeEval (φ : L →ₗ⁅ℚ⁆ M) (f : X → L) (t : FreeMagma X) :
    φ (lieTreeEval f t) = lieTreeEval (fun x => φ (f x)) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul u v hu hv => simp only [lieTreeEval, LieHom.map_lie, hu, hv]

theorem lift_lieTreeEval (f : X → L) (t : FreeMagma X) :
    FreeLieAlgebra.lift ℚ f (lieTreeEval (FreeLieAlgebra.of ℚ) t) = lieTreeEval f t := by
  rw [map_lieTreeEval]
  simp only [FreeLieAlgebra.lift_of_apply]

theorem dynkinProjection_lift (f : X → L) (x : FreeLieAlgebra ℚ X) :
    dynkinProjection f (freeLieWordExpansion x) = FreeLieAlgebra.lift ℚ f x := by
  apply freeLie_linear_induction (fun x =>
    dynkinProjection f (freeLieWordExpansion x) = FreeLieAlgebra.lift ℚ f x)
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro r x hx
    simp only [map_smul, hx]
  · intro t
    rw [freeLieWordExpansion_tree, dynkinProjection_commutatorTree, lift_lieTreeEval]

theorem rightBracketList_mem_lowerCentralSeries (f : X → L) (xs : List X)
    {n : ℕ} {z : L} (hz : z ∈ LieModule.lowerCentralSeries ℚ L L n) :
    rightBracketList f xs z ∈ LieModule.lowerCentralSeries ℚ L L (n + xs.length) := by
  induction xs generalizing n z with
  | nil => simpa only [rightBracketList_nil, Module.End.one_apply, List.length_nil, Nat.add_zero] using hz
  | cons x xs ih =>
    have hleft : ⁅f x, z⁆ ∈ LieModule.lowerCentralSeries ℚ L L (n + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hz
    have hright : ⁅z, f x⁆ ∈ LieModule.lowerCentralSeries ℚ L L (n + 1) := by
      rw [← lie_skew z (f x)]
      exact (LieModule.lowerCentralSeries ℚ L L (n + 1)).neg_mem hleft
    have h := ih hright
    simpa only [rightBracketList_cons, Module.End.mul_apply, rightBracket_apply,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h

theorem dynkinWord_mem_lowerCentralSeries (f : X → L) (w : FreeSemigroup X) :
    dynkinWord f w ∈ LieModule.lowerCentralSeries ℚ L L w.tail.length := by
  have h : f w.head ∈ LieModule.lowerCentralSeries ℚ L L 0 := by
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  simpa only [dynkinWord, Nat.zero_add] using rightBracketList_mem_lowerCentralSeries f w.tail h

theorem dynkinWord_eq_zero_of_length_gt (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {w : FreeSemigroup X}
    (hw : s < w.length) : dynkinWord f w = 0 := by
  have hle : s ≤ w.tail.length := by change s < w.tail.length + 1 at hw; omega
  have h := LieModule.antitone_lowerCentralSeries ℚ L L hle
    (dynkinWord_mem_lowerCentralSeries f w)
  simpa only [hnil, LieSubmodule.mem_bot] using h

theorem dynkinProjection_eq_zero_of_low_coeff_zero (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p : WordPolynomial X}
    (hp : ∀ w, w.length ≤ s → p.coeff w = 0) : dynkinProjection f p = 0 := by
  classical
  change p.coeff.sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) = 0
  apply Finset.sum_eq_zero
  intro w hw
  have hgt : s < w.length := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (hp w (Nat.le_of_not_gt hn))
  dsimp only
  rw [dynkinWord_eq_zero_of_length_gt f hnil hgt, smul_zero, smul_zero]

theorem dynkinProjection_eq_of_low_coeff_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : WordPolynomial X}
    (hpq : ∀ w, w.length ≤ s → p.coeff w = q.coeff w) :
    dynkinProjection f p = dynkinProjection f q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply dynkinProjection_eq_zero_of_low_coeff_zero f hnil
  intro w hw
  change p.coeff w - q.coeff w = 0
  rw [hpq w hw, sub_self]

theorem lie_lift_eq_of_low_word_coeff_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (hpq : ∀ w, w.length ≤ s →
      (freeLieWordExpansion p).coeff w = (freeLieWordExpansion q).coeff w) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  rw [← dynkinProjection_lift f p, ← dynkinProjection_lift f q]
  exact dynkinProjection_eq_of_low_coeff_eq f hnil hpq

end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}

noncomputable def freeCoproduct : FreeAlgebra ℚ X →ₐ[ℚ]
    FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X :=
  FreeAlgebra.lift ℚ (fun x => FreeAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ x)

@[simp] theorem freeCoproduct_generator (x : X) :
    freeCoproduct (FreeAlgebra.ι ℚ x) =
      FreeAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ x :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def freeAugmentation : FreeAlgebra ℚ X →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ (fun _ => 0)

@[simp] theorem freeAugmentation_generator (x : X) : freeAugmentation (FreeAlgebra.ι ℚ x) = 0 :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def freeAntipodeOp : FreeAlgebra ℚ X →ₐ[ℚ] (FreeAlgebra ℚ X)ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ (fun x => MulOpposite.op (-FreeAlgebra.ι ℚ x))

noncomputable def freeAntipode : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap.comp freeAntipodeOp.toLinearMap

@[simp] theorem freeAntipode_generator (x : X) : freeAntipode (FreeAlgebra.ι ℚ x) = -FreeAlgebra.ι ℚ x := by
  change MulOpposite.unop (freeAntipodeOp (FreeAlgebra.ι ℚ x)) = _
  rw [freeAntipodeOp, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem freeAntipode_one : freeAntipode (1 : FreeAlgebra ℚ X) = 1 := by
  change MulOpposite.unop (freeAntipodeOp 1) = 1
  rw [map_one, MulOpposite.unop_one]

theorem freeAntipode_mul (p q : FreeAlgebra ℚ X) :
    freeAntipode (p * q) = freeAntipode q * freeAntipode p := by
  change MulOpposite.unop (freeAntipodeOp (p * q)) = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

def FreePrimitive (p : FreeAlgebra ℚ X) : Prop :=
  freeCoproduct p = p ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] p

theorem freePrimitive_generator (x : X) : FreePrimitive (FreeAlgebra.ι ℚ x) :=
  freeCoproduct_generator x

theorem FreePrimitive.add {p q : FreeAlgebra ℚ X} (hp : FreePrimitive p) (hq : FreePrimitive q) :
    FreePrimitive (p + q) := by
  unfold FreePrimitive at hp hq ⊢
  simp only [map_add, hp, hq, add_tmul, tmul_add]
  abel

theorem FreePrimitive.smul {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) (r : ℚ) :
    FreePrimitive (r • p) := by
  unfold FreePrimitive at hp ⊢
  simp only [map_smul, hp, smul_add, smul_tmul', tmul_smul]

theorem FreePrimitive.commutator {p q : FreeAlgebra ℚ X}
    (hp : FreePrimitive p) (hq : FreePrimitive q) : FreePrimitive (p * q - q * p) := by
  unfold FreePrimitive at hp hq ⊢
  simp only [map_sub, map_mul, hp, hq, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
  abel

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}

noncomputable def freeScaleSeries : FreeAlgebra ℚ X →ₐ[ℚ] PowerSeries (FreeAlgebra ℚ X) :=
  FreeAlgebra.lift ℚ (fun x => PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x))

@[simp] theorem freeScaleSeries_generator (x : X) :
    freeScaleSeries (FreeAlgebra.ι ℚ x) = PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x) :=
  FreeAlgebra.lift_ι_apply _ _

theorem freeScaleSeries_word (w : FreeMonoid X) :
    freeScaleSeries (freeWord w) = PowerSeries.monomial w.length (freeWord w) := by
  induction w using freeMonoid_induction_right with
  | h1 => simp [FreeMonoid.length]
  | hstep w x hw =>
    rw [map_mul, map_mul, freeWord_of, hw, freeScaleSeries_generator,
      PowerSeries.monomial_mul_monomial]
    simp only [FreeMonoid.length_mul, FreeMonoid.length_of]

noncomputable def freeHomogeneousPart (n : ℕ) : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  ((PowerSeries.coeff n).restrictScalars ℚ).comp freeScaleSeries.toLinearMap

theorem freeHomogeneousPart_apply (n : ℕ) (p : FreeAlgebra ℚ X) :
    freeHomogeneousPart n p = PowerSeries.coeff n (freeScaleSeries p) := rfl

@[simp] theorem freeHomogeneousPart_word (n : ℕ) (w : FreeMonoid X) :
    freeHomogeneousPart n (freeWord w) = if n = w.length then freeWord w else 0 := by
  rw [freeHomogeneousPart_apply, freeScaleSeries_word, PowerSeries.coeff_monomial]

theorem freeDegree_homogeneousPart (n : ℕ) (p : FreeAlgebra ℚ X) :
    freeDegree (freeHomogeneousPart n p) = (n : ℚ) • freeHomogeneousPart n p := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDegree (freeHomogeneousPart n p) = (n : ℚ) • freeHomogeneousPart n p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq, smul_add]
  · intro r p hp
    simp only [map_smul, hp, smul_comm r (n : ℚ)]
  · intro w
    by_cases h : n = w.length
    · simp [h]
    · simp [h]

theorem freeHomogeneousPart_comp (n m : ℕ) (p : FreeAlgebra ℚ X) :
    freeHomogeneousPart n (freeHomogeneousPart m p) =
      if n = m then freeHomogeneousPart m p else 0 := by
  apply freeAlgebra_linear_induction (fun p =>
    freeHomogeneousPart n (freeHomogeneousPart m p) =
      if n = m then freeHomogeneousPart m p else 0)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
    split_ifs <;> simp
  · intro r p hp
    simp only [map_smul, hp]
    split_ifs <;> simp
  · intro w
    by_cases hm : m = w.length
    · simp [hm]
    · simp [hm]

noncomputable def freeTruncation (s : ℕ) : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  ∑ n ∈ Finset.range (s + 1), freeHomogeneousPart n

theorem freeTruncation_apply (s : ℕ) (p : FreeAlgebra ℚ X) :
    freeTruncation s p = ∑ n ∈ Finset.range (s + 1), freeHomogeneousPart n p := by
  simp [freeTruncation]

@[simp] theorem freeTruncation_word (s : ℕ) (w : FreeMonoid X) :
    freeTruncation s (freeWord w) = if w.length ≤ s then freeWord w else 0 := by
  rw [freeTruncation_apply]
  simp only [freeHomogeneousPart_word]
  simp [Finset.sum_ite_eq']

theorem freeTruncation_idempotent (s : ℕ) (p : FreeAlgebra ℚ X) :
    freeTruncation s (freeTruncation s p) = freeTruncation s p := by
  apply freeAlgebra_linear_induction (fun p =>
    freeTruncation s (freeTruncation s p) = freeTruncation s p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    rw [freeTruncation_word]
    split_ifs with hw <;> simp [hw]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def wordTruncation (s : ℕ) : WordPolynomial X →ₗ[ℚ] WordPolynomial X :=
  wordLinearMap (fun w => if w.length ≤ s then MonoidAlgebra.single w 1 else 0)

@[simp] theorem wordTruncation_single (s : ℕ) (w : FreeSemigroup X) (r : ℚ) :
    wordTruncation s (MonoidAlgebra.single w r) =
      if w.length ≤ s then MonoidAlgebra.single w r else 0 := by
  simp only [wordTruncation, wordLinearMap_single]
  split_ifs <;> simp

theorem wordTruncation_coeff (s : ℕ) (p : WordPolynomial X) (w : FreeSemigroup X) :
    (wordTruncation s p).coeff w = if w.length ≤ s then p.coeff w else 0 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | single u r =>
    rw [wordTruncation_single]
    by_cases he : u = w
    · subst u
      split_ifs <;> simp
    · split_ifs <;> simp [he]

theorem wordTruncation_idempotent (s : ℕ) (p : WordPolynomial X) :
    wordTruncation s (wordTruncation s p) = wordTruncation s p := by
  ext w
  simp only [wordTruncation_coeff]
  split_ifs <;> rfl

theorem wordTruncation_mul (s : ℕ) (p q : WordPolynomial X) :
    wordTruncation s (p * q) = wordTruncation s (wordTruncation s p * wordTruncation s q) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [add_mul, map_add, hp₁, hp₂]
  | single u r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ => simp only [mul_add, map_add, hq₁, hq₂]
    | single v t =>
      by_cases hu : u.length ≤ s
      · by_cases hv : v.length ≤ s
        · simp only [wordTruncation_single, hu, hv, ite_true]
        · have huv : ¬ u.length + v.length ≤ s := by omega
          simp [wordTruncation_single, MonoidAlgebra.single_mul_single, hu, hv, huv]
      · have huv : ¬ u.length + v.length ≤ s := by omega
        simp [wordTruncation_single, MonoidAlgebra.single_mul_single, hu, huv]

theorem wordTruncation_eq_iff (s : ℕ) (p q : WordPolynomial X) :
    wordTruncation s p = wordTruncation s q ↔
      ∀ w, w.length ≤ s → p.coeff w = q.coeff w := by
  constructor
  · intro h w hw
    have he := congrArg (fun p : WordPolynomial X => p.coeff w) h
    simpa only [wordTruncation_coeff, hw, ite_true] using he
  · intro h
    ext w
    simp only [wordTruncation_coeff]
    split_ifs with hw
    · exact h w hw
    · rfl

section Lie
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem dynkinProjection_wordTruncation (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (p : WordPolynomial X) :
    dynkinProjection f (wordTruncation s p) = dynkinProjection f p := by
  apply dynkinProjection_eq_of_low_coeff_eq f hnil
  intro w hw
  simp only [wordTruncation_coeff, hw, ite_true]

theorem lie_lift_eq_of_wordTruncation_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (h : wordTruncation s (freeLieWordExpansion p) = wordTruncation s (freeLieWordExpansion q)) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q :=
  lie_lift_eq_of_low_word_coeff_eq f hnil ((wordTruncation_eq_iff _ _ _).mp h)

end Lie
end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}
attribute [local instance] LieRing.ofAssociativeRing

noncomputable def freeAssociativeLieSubalgebra : LieSubalgebra ℚ (FreeAlgebra ℚ X) :=
  freeLieAssociativeExpansion.range

theorem freeAssociativeLieSubalgebra_generator (x : X) :
    FreeAlgebra.ι ℚ x ∈ freeAssociativeLieSubalgebra := by
  exact ⟨FreeLieAlgebra.of ℚ x, FreeLieAlgebra.lift_of_apply _ _⟩

noncomputable def freeAntipodeConvolution : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (tensorContract freeAntipode LinearMap.id).comp freeCoproduct.toLinearMap

noncomputable def freeDynkinConvolution : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (tensorContract freeAntipode freeDegree).comp freeCoproduct.toLinearMap

@[simp] theorem freeAntipodeConvolution_one :
    freeAntipodeConvolution (1 : FreeAlgebra ℚ X) = 1 := by
  simp [freeAntipodeConvolution, Algebra.TensorProduct.one_def]

@[simp] theorem freeDynkinConvolution_one :
    freeDynkinConvolution (1 : FreeAlgebra ℚ X) = 0 := by
  simp [freeDynkinConvolution, Algebra.TensorProduct.one_def]

theorem freeAntipodeConvolution_mul_generator (p : FreeAlgebra ℚ X) (x : X) :
    freeAntipodeConvolution (p * FreeAlgebra.ι ℚ x) =
      -FreeAlgebra.ι ℚ x * freeAntipodeConvolution p +
        freeAntipodeConvolution p * FreeAlgebra.ι ℚ x := by
  change tensorContract freeAntipode LinearMap.id (freeCoproduct (p * FreeAlgebra.ι ℚ x)) = _
  rw [map_mul, freeCoproduct_generator, mul_add, map_add,
    tensorContract_mul_left _ _ freeAntipode_mul, tensorContract_id_mul_right,
    freeAntipode_generator]
  rfl

theorem freeDynkinConvolution_mul_generator (p : FreeAlgebra ℚ X) (x : X) :
    freeDynkinConvolution (p * FreeAlgebra.ι ℚ x) =
      -FreeAlgebra.ι ℚ x * freeDynkinConvolution p +
        (freeDynkinConvolution p * FreeAlgebra.ι ℚ x +
          freeAntipodeConvolution p * FreeAlgebra.ι ℚ x) := by
  change tensorContract freeAntipode freeDegree (freeCoproduct (p * FreeAlgebra.ι ℚ x)) = _
  rw [map_mul, freeCoproduct_generator, mul_add, map_add,
    tensorContract_mul_left _ _ freeAntipode_mul,
    tensorContract_derivation_mul_right _ _ freeDegree_mul,
    freeAntipode_generator, freeDegree_generator]
  rfl

theorem freeAntipodeConvolution_eq_augmentation (p : FreeAlgebra ℚ X) :
    freeAntipodeConvolution p = freeAugmentation p • 1 := by
  apply freeAlgebra_linear_induction (fun p =>
    freeAntipodeConvolution p = freeAugmentation p • 1)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq, add_smul]
  · intro r p hp
    simp only [map_smul, hp, smul_smul, smul_eq_mul]
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp
    | hstep w x hw =>
      rw [map_mul, freeWord_of, freeAntipodeConvolution_mul_generator, hw]
      simp

theorem freeDynkinConvolution_mem (p : FreeAlgebra ℚ X) :
    freeDynkinConvolution p ∈ freeAssociativeLieSubalgebra := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDynkinConvolution p ∈ freeAssociativeLieSubalgebra)
  · simpa only [map_zero] using freeAssociativeLieSubalgebra.zero_mem
  · intro p q hp hq
    simpa only [map_add] using freeAssociativeLieSubalgebra.add_mem hp hq
  · intro r p hp
    simpa only [map_smul] using freeAssociativeLieSubalgebra.smul_mem r hp
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp [freeAssociativeLieSubalgebra.zero_mem]
    | hstep w x hw =>
      rw [map_mul, freeWord_of, freeDynkinConvolution_mul_generator,
        freeAntipodeConvolution_eq_augmentation]
      have hbr := freeAssociativeLieSubalgebra.lie_mem hw
        (freeAssociativeLieSubalgebra_generator x)
      have hsm := freeAssociativeLieSubalgebra.smul_mem (freeAugmentation (freeWord w))
        (freeAssociativeLieSubalgebra_generator x)
      convert freeAssociativeLieSubalgebra.add_mem hbr hsm using 1
      change -FreeAlgebra.ι ℚ x * freeDynkinConvolution (freeWord w) +
          (freeDynkinConvolution (freeWord w) * FreeAlgebra.ι ℚ x +
            (freeAugmentation (freeWord w) • 1) * FreeAlgebra.ι ℚ x) =
        (freeDynkinConvolution (freeWord w) * FreeAlgebra.ι ℚ x -
          FreeAlgebra.ι ℚ x * freeDynkinConvolution (freeWord w)) +
            freeAugmentation (freeWord w) • FreeAlgebra.ι ℚ x
      rw [smul_mul_assoc, one_mul, neg_mul]
      abel

theorem FreePrimitive.dynkin_eq_degree {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    freeDynkinConvolution p = freeDegree p := by
  change tensorContract freeAntipode freeDegree (freeCoproduct p) = _
  rw [hp, map_add]
  simp

theorem FreePrimitive.mem_of_degree {p : FreeAlgebra ℚ X} (hp : FreePrimitive p)
    {r : ℚ} (hr : r ≠ 0) (hd : freeDegree p = r • p) :
    p ∈ freeAssociativeLieSubalgebra := by
  have hm := freeDynkinConvolution_mem p
  rw [hp.dynkin_eq_degree, hd] at hm
  have h := freeAssociativeLieSubalgebra.smul_mem r⁻¹ hm
  simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using h

end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}
attribute [local instance] LieRing.ofAssociativeRing

theorem freeAugmentation_antipode (p : FreeAlgebra ℚ X) :
    freeAugmentation (freeAntipode p) = freeAugmentation p := by
  apply freeAlgebra_linear_induction (fun p =>
    freeAugmentation (freeAntipode p) = freeAugmentation p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp
    | hstep w x _ => simp [freeAntipode_mul]

theorem FreePrimitive.augmentation_eq_zero {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    freeAugmentation p = 0 := by
  have hc : freeAntipode p + p = freeAugmentation p • 1 := by
    rw [← freeAntipodeConvolution_eq_augmentation]
    change _ = tensorContract freeAntipode LinearMap.id (freeCoproduct p)
    rw [hp, map_add]
    simp
  have h := congrArg freeAugmentation hc
  simp only [map_add, freeAugmentation_antipode, map_smul, map_one, smul_eq_mul, mul_one] at h
  linarith

noncomputable def freeDegreeInverse : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  freeWordLinearMap (fun w => (w.length : ℚ)⁻¹ • freeWord w)

@[simp] theorem freeDegreeInverse_word (w : FreeMonoid X) :
    freeDegreeInverse (freeWord w) = (w.length : ℚ)⁻¹ • freeWord w :=
  freeWordLinearMap_word _ _

theorem freeAugmentation_word_of_ne_one {w : FreeMonoid X} (hw : w ≠ 1) :
    freeAugmentation (freeWord w) = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact (hw rfl).elim
  | of_mul x w _ => simp

theorem freeDegreeInverse_degree (p : FreeAlgebra ℚ X) :
    freeDegreeInverse (freeDegree p) = p - freeAugmentation p • 1 := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDegreeInverse (freeDegree p) = p - freeAugmentation p • 1)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq, add_smul]
    abel
  · intro r p hp
    simp only [map_smul, hp, smul_sub, smul_smul, smul_eq_mul]
  · intro w
    by_cases hw : w = 1
    · subst w
      simp
    · rw [freeDegree_word, map_smul, freeDegreeInverse_word, smul_smul,
        mul_inv_cancel₀ (show (w.length : ℚ) ≠ 0 by
          exact_mod_cast (FreeMonoid.length_eq_zero.not.mpr hw)), one_smul,
        freeAugmentation_word_of_ne_one hw, zero_smul, sub_zero]

theorem freeDegree_lieTree (t : FreeMagma X) :
    freeDegree (lieTreeEval (FreeAlgebra.ι ℚ) t) =
      (t.length : ℚ) • lieTreeEval (FreeAlgebra.ι ℚ) t := by
  induction t using FreeMagma.rec with
  | of x => simp [lieTreeEval]
  | mul u v hu hv =>
    change freeDegree (lieTreeEval (FreeAlgebra.ι ℚ) u * lieTreeEval (FreeAlgebra.ι ℚ) v -
        lieTreeEval (FreeAlgebra.ι ℚ) v * lieTreeEval (FreeAlgebra.ι ℚ) u) = _
    rw [map_sub, freeDegree_mul, freeDegree_mul, hu, hv]
    change _ = ((u.length + v.length : ℕ) : ℚ) •
      (lieTreeEval (FreeAlgebra.ι ℚ) u * lieTreeEval (FreeAlgebra.ι ℚ) v -
        lieTreeEval (FreeAlgebra.ι ℚ) v * lieTreeEval (FreeAlgebra.ι ℚ) u)
    simp only [Nat.cast_add, add_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel

theorem freePrimitive_lieTree (t : FreeMagma X) :
    FreePrimitive (lieTreeEval (FreeAlgebra.ι ℚ) t) := by
  induction t using FreeMagma.rec with
  | of x => exact freePrimitive_generator x
  | mul u v hu hv => exact hu.commutator hv

theorem freeDegreeInverse_lieTree (t : FreeMagma X) :
    freeDegreeInverse (lieTreeEval (FreeAlgebra.ι ℚ) t) =
      (t.length : ℚ)⁻¹ • lieTreeEval (FreeAlgebra.ι ℚ) t := by
  have h := freeDegreeInverse_degree (lieTreeEval (FreeAlgebra.ι ℚ) t)
  rw [freeDegree_lieTree, map_smul, (freePrimitive_lieTree t).augmentation_eq_zero,
    zero_smul, sub_zero] at h
  have hlen : (t.length : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt t.length_pos)
  have hs := congrArg (fun z : FreeAlgebra ℚ X => (t.length : ℚ)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hlen, one_smul] using hs

theorem freeDegreeInverse_mem {p : FreeAlgebra ℚ X} (hp : p ∈ freeAssociativeLieSubalgebra) :
    freeDegreeInverse p ∈ freeAssociativeLieSubalgebra := by
  obtain ⟨l, rfl⟩ := hp
  apply freeLie_linear_induction (fun l =>
    freeDegreeInverse (freeLieAssociativeExpansion l) ∈ freeAssociativeLieSubalgebra)
  · simpa only [map_zero] using freeAssociativeLieSubalgebra.zero_mem
  · intro l m hl hm
    simpa only [map_add] using freeAssociativeLieSubalgebra.add_mem hl hm
  · intro r l hl
    simpa only [map_smul] using freeAssociativeLieSubalgebra.smul_mem r hl
  · intro t
    change freeDegreeInverse (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ)
      (lieTreeEval (FreeLieAlgebra.of ℚ) t)) ∈ _
    rw [lift_lieTreeEval, freeDegreeInverse_lieTree]
    apply freeAssociativeLieSubalgebra.smul_mem
    exact ⟨lieTreeEval (FreeLieAlgebra.of ℚ) t, lift_lieTreeEval _ _⟩

theorem FreePrimitive.mem {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    p ∈ freeAssociativeLieSubalgebra := by
  have hm := freeDegreeInverse_mem (freeDynkinConvolution_mem p)
  rw [hp.dynkin_eq_degree, freeDegreeInverse_degree, hp.augmentation_eq_zero,
    zero_smul, sub_zero] at hm
  exact hm

theorem freePrimitive_of_mem {p : FreeAlgebra ℚ X} (hp : p ∈ freeAssociativeLieSubalgebra) :
    FreePrimitive p := by
  obtain ⟨l, rfl⟩ := hp
  apply freeLie_linear_induction (fun l => FreePrimitive (freeLieAssociativeExpansion l))
  · simp [FreePrimitive]
  · intro l m hl hm
    simpa only [map_add] using hl.add hm
  · intro r l hl
    simpa only [map_smul] using hl.smul r
  · intro t
    change FreePrimitive (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ)
      (lieTreeEval (FreeLieAlgebra.of ℚ) t))
    rw [lift_lieTreeEval]
    exact freePrimitive_lieTree t

theorem freePrimitive_iff_mem (p : FreeAlgebra ℚ X) :
    FreePrimitive p ↔ p ∈ freeAssociativeLieSubalgebra :=
  ⟨FreePrimitive.mem, freePrimitive_of_mem⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TruncatedSeries
noncomputable section
namespace OAI

section

namespace Erdos3
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

def truncatedSeriesCon (A : Type*) [Ring A] (s : ℕ) : RingCon (PowerSeries A) where
  r f g := ∀ n, n ≤ s → PowerSeries.coeff n f = PowerSeries.coeff n g
  iseqv := ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm,
    fun h₁ h₂ n hn => (h₁ n hn).trans (h₂ n hn)⟩
  add' hf hg n hn := by rw [map_add, map_add, hf n hn, hg n hn]
  mul' hf hg n hn := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hf ij.1 (by omega), hg ij.2 (by omega)]

abbrev TruncatedSeries (A : Type*) [Ring A] (s : ℕ) := (truncatedSeriesCon A s).Quotient

noncomputable def truncatedSeriesMk (s : ℕ) : PowerSeries A →ₐ[ℚ] TruncatedSeries A s :=
  (truncatedSeriesCon A s).mkₐ ℚ

theorem truncatedSeriesMk_surjective (s : ℕ) :
    Function.Surjective (truncatedSeriesMk (A := A) s) :=
  (truncatedSeriesCon A s).mkₐ_surjective

theorem truncatedSeriesMk_eq_iff (s : ℕ) (f g : PowerSeries A) :
    truncatedSeriesMk s f = truncatedSeriesMk s g ↔
      ∀ n, n ≤ s → PowerSeries.coeff n f = PowerSeries.coeff n g :=
  (truncatedSeriesCon A s).eq

noncomputable def truncatedSeriesCoeff (s n : ℕ) (hn : n ≤ s) :
    TruncatedSeries A s →ₗ[ℚ] A where
  toFun := Quotient.lift (PowerSeries.coeff n) (fun _ _ h => h n hn)
  map_add' p q := by
    obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
    obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
    exact map_add (PowerSeries.coeff n) f g
  map_smul' r p := by
    obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
    exact PowerSeries.coeff_smul n f r

@[simp] theorem truncatedSeriesCoeff_mk (s n : ℕ) (hn : n ≤ s) (f : PowerSeries A) :
    truncatedSeriesCoeff s n hn (truncatedSeriesMk s f) = PowerSeries.coeff n f := rfl

theorem truncatedSeries_ext {s : ℕ} {p q : TruncatedSeries A s}
    (h : ∀ n (hn : n ≤ s), truncatedSeriesCoeff s n hn p = truncatedSeriesCoeff s n hn q) :
    p = q := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  exact (truncatedSeriesMk_eq_iff s f g).mpr h

noncomputable def seriesConstantCoeff : PowerSeries A →ₐ[ℚ] A :=
  { PowerSeries.constantCoeff with
    commutes' r := by
      change PowerSeries.constantCoeff (PowerSeries.C (algebraMap ℚ A r)) = _
      exact PowerSeries.constantCoeff_C _ }

noncomputable def truncatedSeriesConstantCoeff (s : ℕ) : TruncatedSeries A s →ₐ[ℚ] A :=
  (truncatedSeriesCon A s).liftₐ seriesConstantCoeff (by
    intro f g h
    change PowerSeries.constantCoeff f = PowerSeries.constantCoeff g
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le s))

@[simp] theorem truncatedSeriesConstantCoeff_mk (s : ℕ) (f : PowerSeries A) :
    truncatedSeriesConstantCoeff s (truncatedSeriesMk s f) = PowerSeries.constantCoeff f := rfl

noncomputable def truncatedSeriesMap (s : ℕ) (φ : A →ₐ[ℚ] B) :
    TruncatedSeries A s →ₐ[ℚ] TruncatedSeries B s :=
  (truncatedSeriesCon A s).liftₐ ((truncatedSeriesMk s).comp (PowerSeries.mapAlgHom φ)) (by
    intro f g h
    apply (truncatedSeriesMk_eq_iff s _ _).mpr
    intro n hn
    change φ (PowerSeries.coeff n f) = φ (PowerSeries.coeff n g)
    rw [h n hn])

@[simp] theorem truncatedSeriesMap_mk (s : ℕ) (φ : A →ₐ[ℚ] B) (f : PowerSeries A) :
    truncatedSeriesMap s φ (truncatedSeriesMk s f) =
      truncatedSeriesMk s (PowerSeries.mapAlgHom φ f) := rfl

@[simp] theorem truncatedSeriesCoeff_map (s n : ℕ) (hn : n ≤ s) (φ : A →ₐ[ℚ] B)
    (p : TruncatedSeries A s) :
    truncatedSeriesCoeff s n hn (truncatedSeriesMap s φ p) =
      φ (truncatedSeriesCoeff s n hn p) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  simp [PowerSeries.mapAlgHom_apply]

@[simp] theorem truncatedSeriesConstantCoeff_map (s : ℕ) (φ : A →ₐ[ℚ] B)
    (p : TruncatedSeries A s) :
    truncatedSeriesConstantCoeff s (truncatedSeriesMap s φ p) =
      φ (truncatedSeriesConstantCoeff s p) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  change PowerSeries.constantCoeff (PowerSeries.map φ.toRingHom f) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

noncomputable def truncatedSeriesPositive (s : ℕ) : NonUnitalSubalgebra ℚ (TruncatedSeries A s) where
  carrier := {p | truncatedSeriesConstantCoeff s p = 0}
  zero_mem' := map_zero _
  add_mem' hp hq := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp hq ⊢
    rw [map_add, hp, hq, zero_add]
  smul_mem' r p hp := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp ⊢
    rw [map_smul, hp, smul_zero]
  mul_mem' hp hq := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp hq ⊢
    rw [map_mul, hp, hq, zero_mul]

@[simp] theorem mem_truncatedSeriesPositive {s : ℕ} {p : TruncatedSeries A s} :
    p ∈ truncatedSeriesPositive s ↔ truncatedSeriesConstantCoeff s p = 0 := Iff.rfl

theorem truncatedSeriesPositive_pow {s : ℕ} {p : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesPositive s) : p ^ (s + 1) = 0 := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  change PowerSeries.constantCoeff f = 0 at hp
  rw [← map_pow, ← map_zero (truncatedSeriesMk s)]
  apply (truncatedSeriesMk_eq_iff s _ _).mpr
  intro n hn
  rw [map_zero]
  apply PowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_of_le hn))
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (s + 1) hp)

theorem truncatedSeriesPositive_nilpotent {s : ℕ} {p : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesPositive s) : IsNilpotent p :=
  ⟨s + 1, truncatedSeriesPositive_pow hp⟩

theorem truncatedSeriesMap_positive (s : ℕ) (φ : A →ₐ[ℚ] B)
    {p : TruncatedSeries A s} (hp : p ∈ truncatedSeriesPositive s) :
    truncatedSeriesMap s φ p ∈ truncatedSeriesPositive s := by
  rw [mem_truncatedSeriesPositive, truncatedSeriesConstantCoeff_map,
    mem_truncatedSeriesPositive.mp hp, map_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteSpanRounding
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

def boundedSpanCell (v : ι → V) (c : ℝ) : Set V :=
  (fun t : ι → ℝ => ∑ i, t i • v i) '' Set.univ.pi (fun _ => Set.Icc 0 c)

theorem boundedSpanCell_subset_span (v : ι → V) (c : ℝ) :
    boundedSpanCell v c ⊆ Submodule.span ℝ (Set.range v) := by
  rintro _ ⟨t, _, rfl⟩
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem exists_bounded_span_remainder (v : ι → V) (c : ℝ) (hc : 0 < c)
    (x : V) (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    ∃ r ∈ boundedSpanCell v c, ∃ z : ι → ℤ, x = r + ∑ i, ((z i : ℝ) * c) • v i := by
  classical
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let z : ι → ℤ := fun i => ⌊t i / c⌋
  let u : ι → ℝ := fun i => t i - (z i : ℝ) * c
  refine ⟨∑ i, u i • v i, ⟨u, ?_, rfl⟩, z, ?_⟩
  · intro i _
    exact ⟨Int.sub_floor_div_mul_nonneg (t i) hc, (Int.sub_floor_div_mul_lt (t i) hc).le⟩
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul]
    congr 1
    dsimp [u]
    ring

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem isCompact_boundedSpanCell (v : ι → V) (c : ℝ) : IsCompact (boundedSpanCell v c) := by
  apply (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).image
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SigmaProductMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem sigmaProductMeasure_flatten {D : Type*} [Fintype D] {I : D → Type*}
    [∀ d, Fintype (I d)] {X : (Σ d, I d) → Type*}
    [∀ s, MeasurableSpace (X s)] (μ : ∀ s, Measure (X s)) [∀ s, IsProbabilityMeasure (μ s)] :
    (Measure.pi (fun d => Measure.pi (fun i => μ ⟨d, i⟩))).map
      (fun x (s : Σ d, I d) => x s.1 s.2) = Measure.pi μ := by
  have hm : Measurable (fun (x : ∀ d i, X ⟨d, i⟩) (s : Σ d, I d) => x s.1 s.2) :=
    Measurable.of_eval (fun index =>
      (measurable_pi_apply index.2).comp (measurable_pi_apply index.1))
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

-- OAI.Combinatorics.Progressions.Linear.LieWordProjection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

noncomputable def lieWordSubalgebra : LieSubalgebra ℚ (WordPolynomial X) :=
  LieSubalgebra.lieSpan ℚ (WordPolynomial X)
    (Set.range (fun x : X => MonoidAlgebra.single (FreeSemigroup.of x) (1 : ℚ)))

theorem commutatorTree_mem_lieWordSubalgebra (t : FreeMagma X) :
    commutatorTree t ∈ lieWordSubalgebra := by
  induction t using FreeMagma.rec with
  | of x => exact LieSubalgebra.subset_lieSpan ⟨x, rfl⟩
  | mul u v hu hv => exact lieWordSubalgebra.lie_mem hu hv

theorem freeLieWordExpansion_range :
    (freeLieWordExpansion (X := X)).range = lieWordSubalgebra := by
  apply le_antisymm
  · intro p hp
    obtain ⟨x, rfl⟩ := (LieHom.mem_range _ _).mp hp
    apply freeLie_linear_induction (fun x => freeLieWordExpansion x ∈ lieWordSubalgebra)
    · simpa only [map_zero] using lieWordSubalgebra.zero_mem
    · intro x y hx hy
      rw [map_add]
      exact lieWordSubalgebra.add_mem hx hy
    · intro r x hx
      rw [map_smul]
      exact lieWordSubalgebra.smul_mem r hx
    · intro t
      rw [freeLieWordExpansion_tree]
      exact commutatorTree_mem_lieWordSubalgebra t
  · apply LieSubalgebra.lieSpan_le.mpr
    rintro p ⟨x, rfl⟩
    exact (LieHom.mem_range _ _).mpr ⟨FreeLieAlgebra.of ℚ x, freeLieWordExpansion_of x⟩

noncomputable def lieWordProjection : WordPolynomial X →ₗ[ℚ] WordPolynomial X :=
  freeLieWordExpansion.toLinearMap.comp (dynkinProjection (FreeLieAlgebra.of ℚ))

@[simp] theorem lieWordProjection_apply (p : WordPolynomial X) :
    lieWordProjection p = freeLieWordExpansion (dynkinProjection (FreeLieAlgebra.of ℚ) p) := rfl

theorem lieWordProjection_idempotent (p : WordPolynomial X) :
    lieWordProjection (lieWordProjection p) = lieWordProjection p := by
  simp only [lieWordProjection_apply, dynkinProjection_freeLieWordExpansion]

theorem lieWordProjection_eq_self_iff (p : WordPolynomial X) :
    lieWordProjection p = p ↔ p ∈ lieWordSubalgebra := by
  rw [← freeLieWordExpansion_range]
  constructor
  · intro h
    exact (LieHom.mem_range _ _).mpr ⟨dynkinProjection (FreeLieAlgebra.of ℚ) p, h⟩
  · intro h
    obtain ⟨x, rfl⟩ := (LieHom.mem_range _ _).mp h
    simp only [lieWordProjection_apply, dynkinProjection_freeLieWordExpansion]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalExpLog
noncomputable section
namespace OAI

section

namespace Erdos3

open PowerSeries

theorem formalSeries_eq_of_derivative_eq {f g : PowerSeries ℚ}
    (hd : derivative f = derivative g) (hc : constantCoeff f = constantCoeff g) :
    f = g := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have h := congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) h

theorem formal_log_derivative_mul : derivative (log ℚ) * (1 + X) = (1 : PowerSeries ℚ) := by
  rw [derivative_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_succ_mul_X, coeff_mk, coeff_one, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ite_false, pow_succ]
    simp

theorem formal_log_derivative_subst {f : PowerSeries ℚ} (hf : HasSubst f) :
    (derivative (log ℚ)).subst f * (1 + f) = 1 := by
  have h := congrArg (substAlgHom hf) formal_log_derivative_mul
  simpa only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] using h

theorem formal_log_exp : (log ℚ).subst (exp ℚ - 1) = (X : PowerSeries ℚ) := by
  apply formalSeries_eq_of_derivative_eq
  · rw [derivative_subst HasSubst.exp_sub_one, derivative_X]
    have hd : derivative (exp ℚ - 1) = exp ℚ := by simp [derivative_exp]
    rw [hd]
    have hadd : (1 : PowerSeries ℚ) + (exp ℚ - 1) = exp ℚ := by abel
    simpa only [hadd] using
      formal_log_derivative_subst (f := exp ℚ - 1) HasSubst.exp_sub_one
  · have h := constantCoeff_logOf (f := exp ℚ) constantCoeff_exp
    simpa only [logOf_eq, constantCoeff_X] using h

theorem formal_exp_sub_one_log : (exp ℚ - 1).subst (log ℚ) = (X : PowerSeries ℚ) := by
  apply subst_eq_X_of_subst_eq_X (log ℚ) constantCoeff_log
    (by rw [coeff_one_log]; exact isUnit_one) HasSubst.exp_sub_one
  exact formal_log_exp

theorem formal_exp_log : (exp ℚ).subst (log ℚ) = (1 + X : PowerSeries ℚ) := by
  have h := formal_exp_sub_one_log
  rw [subst_sub HasSubst.log] at h
  have hone : (1 : PowerSeries ℚ).subst (log ℚ) = 1 := by
    rw [← coe_substAlgHom HasSubst.log, map_one]
  rw [hone] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NilpotentBilinearExponential
noncomputable section
namespace OAI

section

namespace Erdos3

open IsNilpotent TensorProduct Module.End

variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup N] [Module R N] [Module ℚ N]
  [AddCommGroup P] [Module R P] [Module ℚ P]

theorem nilpotentExp_bilinear
    (b : M →ₗ[R] N →ₗ[R] P)
    (DM : Module.End R M) (DN : Module.End R N) (DP : Module.End R P)
    (hM : IsNilpotent DM) (hN : IsNilpotent DN) (hP : IsNilpotent DP)
    (hb : ∀ x y, DP (b x y) = b (DM x) y + b x (DN y)) (x : M) (y : N) :
    exp DP (b x y) = b (exp DM x) (exp DN y) := by
  let DL : Module.End R (M ⊗[R] N) := DM.rTensor N
  let DR : Module.End R (M ⊗[R] N) := DN.lTensor M
  have hL : IsNilpotent DL := hM.map (rTensorAlgHom R M N)
  have hR : IsNilpotent DR := hN.map (lTensorAlgHom R N M)
  have hc : Commute DL DR := by ext; simp [DL, DR]
  let m : M ⊗[R] N →ₗ[R] P := TensorProduct.lift b
  have he : exp DP ∘ₗ m = m ∘ₗ exp (DL + DR) := by
    apply Module.End.commute_exp_left_of_commute (hc.isNilpotent_add hL hR) hP
    ext x y
    simp [m, DL, DR, hb]
  have heL : exp DL = (exp DM).rTensor N := (hM.map_exp (rTensorAlgHom R M N)).symm
  have heR : exp DR = (exp DN).lTensor M := (hN.map_exp (lTensorAlgHom R N M)).symm
  have h := LinearMap.congr_fun he (x ⊗ₜ[R] y)
  simpa [m, exp_add_of_commute hc hL hR, heL, heR] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialCongruence
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem integer_polynomial_sub_dvd {σ : Type*} (P : MvPolynomial σ ℤ)
    (x y : σ → ℤ) (m : ℤ) (hxy : ∀ i, m ∣ x i - y i) :
    m ∣ eval x P - eval y P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [eval_add, eval_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [eval_mul, eval_mul, eval_X, eval_X]
    have heq : eval x P * x i - eval y P * y i =
        (eval x P - eval y P) * x i + eval y P * (x i - y i) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right (hxy i) _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTermCount
noncomputable section
namespace OAI

section

namespace Erdos3

theorem polynomial_support_card_le {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) {s : ℕ} (hp : p.totalDegree ≤ s) :
    p.support.card ≤ (s + 1) * (Fintype.card σ + 1) ^ s := by
  classical
  let code : p.support → (Σ n : Fin (s + 1), Fin n.val → σ) := fun m =>
    ⟨⟨m.val.toMultiset.toList.length, by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Nat.lt_succ_of_le ((MvPolynomial.le_totalDegree m.property).trans hp)⟩,
      m.val.toMultiset.toList.get⟩
  have hinj : Function.Injective code := by
    intro m n hmn
    have hl := congrArg (fun z : Σ n : Fin (s + 1), Fin n.val → σ => List.ofFn z.2) hmn
    change List.ofFn m.val.toMultiset.toList.get = List.ofFn n.val.toMultiset.toList.get at hl
    rw [List.ofFn_get, List.ofFn_get] at hl
    have hm := congrArg (fun l : List σ => (l : Multiset σ)) hl
    rw [Multiset.coe_toList, Multiset.coe_toList] at hm
    apply Subtype.ext
    ext x
    have hx := congrArg (fun m : Multiset σ => m.count x) hm
    simpa only [Finsupp.count_toMultiset] using hx
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hcard
  calc
    p.support.card ≤ ∑ n : Fin (s + 1), Fintype.card σ ^ n.val := hcard
    _ ≤ ∑ _n : Fin (s + 1), (Fintype.card σ + 1) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = (s + 1) * (Fintype.card σ + 1) ^ s := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductPMFMap
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def independentProductPMF {D X : Type*} [Fintype D] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : D → PMF X) : PMF (D → X) :=
  (Measure.pi (fun d => (p d).toMeasure)).toPMF

theorem independentProductPMF_apply {D X : Type*} [Fintype D] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : D → PMF X) (x : D → X) :
    independentProductPMF p x = ∏ d, p d (x d) := by
  simp only [independentProductPMF, Measure.toPMF_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl (fun d _ => (p d).toMeasure_apply_singleton (x d) (measurableSet_singleton _))

theorem independentProductPMF_toReal {D X : Type*} [Fintype D] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : D → PMF X) (x : D → X) :
    (independentProductPMF p x).toReal = ∏ d, (p d (x d)).toReal := by
  rw [independentProductPMF_apply, ENNReal.toReal_prod]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def dependentProductPMF {D : Type*} [Fintype D] {X : D → Type*}
    [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)] [∀ d, MeasurableSingletonClass (X d)]
    (p : ∀ d, PMF (X d)) : PMF (∀ d, X d) :=
  (Measure.pi (fun d => (p d).toMeasure)).toPMF

theorem dependentProductPMF_apply {D : Type*} [Fintype D] {X : D → Type*}
    [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)] [∀ d, MeasurableSingletonClass (X d)]
    (p : ∀ d, PMF (X d)) (x : ∀ d, X d) : dependentProductPMF p x = ∏ d, p d (x d) := by
  simp only [dependentProductPMF, Measure.toPMF_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl (fun d _ => (p d).toMeasure_apply_singleton (x d) (measurableSet_singleton _))

theorem dependentProductPMF_scaled {D : Type*} [Fintype D] {X : D → Type*}
    [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)] [∀ d, MeasurableSingletonClass (X d)]
    (p : ∀ d, PMF (X d)) (S : D → ℝ) (x : ∀ d, X d) :
    (∏ d, S d) * (dependentProductPMF p x).toReal = ∏ d, S d * (p d (x d)).toReal := by
  rw [dependentProductPMF_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

theorem dependentProductPMF_map {J : Type*} [Fintype J] {X Y : J → Type*}
    [∀ j, Countable (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
    [∀ j, Countable (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    (p : ∀ j, PMF (X j)) (f : ∀ j, X j → Y j) :
    (dependentProductPMF p).map (fun x j => f j (x j)) =
      dependentProductPMF (fun j => (p j).map (f j)) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  simp only [dependentProductPMF, Measure.toPMF_toMeasure]
  rw [Measure.pi_map_pi (fun j => (measurable_of_countable (f j)).aemeasurable)]
  congr 1
  funext j
  exact PMF.toMeasure_map (f j) (p j) (measurable_of_countable _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeExponents
noncomputable section
namespace OAI

section

namespace Erdos3

def SquarefreeExponent {ι : Type*} (a : ι →₀ ℕ) : Prop := ∀ i, a i ≤ 1

abbrev SquarefreeIndex (ι : Type*) := {a : ι →₀ ℕ // SquarefreeExponent a}

theorem not_squarefreeExponent_add_right {ι : Type*} (a b : ι →₀ ℕ)
    (hb : ¬SquarefreeExponent b) : ¬SquarefreeExponent (a + b) := by
  intro h
  apply hb
  intro i
  have hi : a i + b i ≤ 1 := h i
  omega

theorem squarefreeExponent_add_iff {ι : Type*} (a b : ι →₀ ℕ)
    (ha : SquarefreeExponent a) (hb : SquarefreeExponent b) :
    SquarefreeExponent (a + b) ↔ Disjoint a.support b.support := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi hj
    have hsum : a i + b i ≤ 1 := h i
    have hai := Finsupp.mem_support_iff.mp hi
    have hbi := Finsupp.mem_support_iff.mp hj
    omega
  · intro h i
    have hai := ha i
    have hbi := hb i
    change a i + b i ≤ 1
    by_cases hzero : a i = 0
    · omega
    · have hz : b i = 0 := by
        by_contra hn
        exact h (Finsupp.mem_support_iff.mpr hzero) (Finsupp.mem_support_iff.mpr hn)
      omega

noncomputable def squarefreeIndexEquiv (ι : Type*) [Fintype ι] :
    SquarefreeIndex ι ≃ (ι → Fin 2) where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv _ := Subtype.ext (Finsupp.ext fun _ => rfl)
  right_inv _ := funext fun _ => Fin.ext rfl

noncomputable instance squarefreeIndexFintype (ι : Type*) [Fintype ι] : Fintype (SquarefreeIndex ι) := by
  classical
  exact Fintype.ofEquiv (ι → Fin 2) (squarefreeIndexEquiv ι).symm

theorem card_squarefreeIndex (ι : Type*) [Fintype ι] :
    Fintype.card (SquarefreeIndex ι) = 2 ^ Fintype.card ι := by
  classical
  rw [Fintype.card_congr (squarefreeIndexEquiv ι), Fintype.card_fun, Fintype.card_fin]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RootDifferenceMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def rootDifferenceMatrix {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) : Matrix (Unit ⊕ I) (Unit ⊕ J) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun (_ : Unit) j => root j)) (0 : Matrix I Unit R) D

theorem rootDifferenceMatrix_mulVec {I J R : Type*} [Fintype J] [CommRing R]
    (root : J → R) (D : Matrix I J R) (x : R) (v : J → R) :
    rootDifferenceMatrix root D *ᵥ Sum.elim (fun _ : Unit => x) v =
      Sum.elim (fun _ : Unit => x + ∑ j, root j * v j) (D *ᵥ v) := by
  funext i
  cases i with
  | inl i =>
    cases i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rootDifferenceMatrix, Matrix.fromBlocks]
  | inr i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rootDifferenceMatrix, Matrix.fromBlocks]

theorem rootDifferenceMatrix_det {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (root : I → R) (A : Matrix I I R) : (rootDifferenceMatrix root A).det = A.det := by
  change (Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun (_ : Unit) j => root j))
    (0 : Matrix I Unit R) A).det = A.det
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

theorem rootDifferenceMatrix_submatrix {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I → J) :
    (rootDifferenceMatrix root D).submatrix id (Sum.map id s) =
      rootDifferenceMatrix (fun i => root (s i)) (D.submatrix id s) := by
  ext i j
  cases i <;> cases j <;> rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DeterminantCutoffScale
noncomputable section
namespace OAI

section

namespace Erdos3

theorem nat_monomial_root_le (n C L : ℕ) (hn : 0 < n) (hC : 1 ≤ C) :
    ((C * L ^ n : ℕ) : ℝ) ^ (1 / (n : ℝ)) ≤ (C : ℝ) * L := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : C * L ^ n ≤ (C * L) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (le_self_pow hC hn.ne')
  calc
    _ ≤ (((C * L : ℕ) : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
      exact_mod_cast hpow
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hn', Real.rpow_one, Nat.cast_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DilationPairCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

def scaledPairDifference (q : ℚ) : (L × L) →ₗ[ℚ] L :=
  LinearMap.fst ℚ L L - q • LinearMap.snd ℚ L L

@[simp] theorem scaledPairDifference_apply (q : ℚ) (x : L × L) :
    scaledPairDifference q x = x.1 - q • x.2 := rfl

def scaledPairAssemble (q : ℚ) (u v : L) : L × L := (u + q • v, v)

@[simp] theorem scaledPairDifference_assemble (q : ℚ) (u v : L) :
    scaledPairDifference q (scaledPairAssemble q u v) = u := by
  simp [scaledPairAssemble]

theorem scaledPairAssemble_decompose (q : ℚ) (x : L × L) :
    scaledPairAssemble q (scaledPairDifference q x) x.2 = x := by
  apply Prod.ext <;> simp [scaledPairAssemble]

def scaledPairLayer (P Q : Submodule ℚ L) (q : ℚ) : Submodule ℚ (L × L) where
  carrier := {x | x.1 ∈ P ∧ x.2 ∈ P ∧ scaledPairDifference q x ∈ Q}
  zero_mem' := ⟨P.zero_mem, P.zero_mem, by simp⟩
  add_mem' hx hy := ⟨P.add_mem hx.1 hy.1, P.add_mem hx.2.1 hy.2.1,
    by simpa only [map_add] using Q.add_mem hx.2.2 hy.2.2⟩
  smul_mem' a x hx := ⟨P.smul_mem a hx.1, P.smul_mem a hx.2.1,
    by simpa only [map_smul] using Q.smul_mem a hx.2.2⟩

@[simp] theorem mem_scaledPairLayer (P Q : Submodule ℚ L) (q : ℚ) (x : L × L) :
    x ∈ scaledPairLayer P Q q ↔ x.1 ∈ P ∧ x.2 ∈ P ∧ x.1 - q • x.2 ∈ Q := Iff.rfl

def scaledPairLayerEquiv (P Q : Submodule ℚ L) (hQP : Q ≤ P) (q : ℚ) :
    (Q × P) ≃ₗ[ℚ] scaledPairLayer P Q q where
  toFun x := ⟨scaledPairAssemble q x.1 x.2,
    ⟨P.add_mem (hQP x.1.property) (P.smul_mem q x.2.property), x.2.property,
      by
        rw [scaledPairDifference_assemble]
        exact x.1.property⟩⟩
  invFun x := (⟨scaledPairDifference q x.val, x.property.2.2⟩, ⟨x.val.2, x.property.2.1⟩)
  left_inv x := by
    apply Prod.ext
    · exact Subtype.ext (scaledPairDifference_assemble q (x.1 : L) (x.2 : L))
    · rfl
  right_inv x := Subtype.ext (scaledPairAssemble_decompose q x.val)
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [scaledPairAssemble, Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
      abel
    · rfl
  map_smul' a x := by
    apply Subtype.ext
    apply Prod.ext
    · change a • (x.1 : L) + q • (a • (x.2 : L)) = a • ((x.1 : L) + q • (x.2 : L))
      rw [smul_add, smul_comm q a]
    · rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PointwiseNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem pointwise_normalization_error {M F Z E ε D : ℝ}
    (hZ : 1 / 2 ≤ Z) (herror : |M - F| ≤ E) (hmass : |Z - 1| ≤ ε) (hcap : |F| ≤ D) :
    |M / Z - F| ≤ 2 * E + 2 * D * ε := by
  have hZpos : 0 < Z := by linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans herror
  have hε : 0 ≤ ε := (abs_nonneg _).trans hmass
  have hD : 0 ≤ D := (abs_nonneg _).trans hcap
  have he : M / Z - F = ((M - F) + F * (1 - Z)) / Z := by field_simp; ring
  rw [he, abs_div, abs_of_pos hZpos]
  have hn : |(M - F) + F * (1 - Z)| ≤ E + D * ε := by
    calc
      _ ≤ |M - F| + |F| * |1 - Z| := by simpa only [abs_mul] using abs_add_le (M - F) (F * (1 - Z))
      _ ≤ E + D * ε := add_le_add herror
        (mul_le_mul hcap (by simpa only [abs_sub_comm] using hmass) (abs_nonneg _) hD)
  calc
    _ ≤ (E + D * ε) / Z := div_le_div_of_nonneg_right hn hZpos.le
    _ ≤ 2 * E + 2 * D * ε := (div_le_iff₀ hZpos).mpr (by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * Z - 1) (by positivity : 0 ≤ E + D * ε)])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SquarefreeBlockDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι]

noncomputable def blockDegree (π : ι → σ) (a : ι →₀ ℕ) : σ → ℕ := by
  classical
  exact fun i => ∑ j, if π j = i then a j else 0

theorem blockDegree_apply [DecidableEq σ] (π : ι → σ) (a : ι →₀ ℕ) (i : σ) :
    blockDegree π a i = ∑ j, if π j = i then a j else 0 := by
  classical
  unfold blockDegree
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : π j = i <;> simp only [h, ite_true, ite_false]

@[simp] theorem blockDegree_zero (π : ι → σ) : blockDegree π 0 = 0 := by
  classical
  ext i
  simp only [blockDegree_apply, Finsupp.zero_apply, ite_self, Finset.sum_const_zero, Pi.zero_apply]

theorem blockDegree_add (π : ι → σ) (a b : ι →₀ ℕ) :
    blockDegree π (a + b) = blockDegree π a + blockDegree π b := by
  classical
  ext i
  simp only [blockDegree_apply, Finsupp.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [add_zero]

theorem blockDegree_total [Fintype σ] (π : ι → σ) (a : ι →₀ ℕ) :
    ∑ i, blockDegree π a i = ∑ j, a j := by
  classical
  simp only [blockDegree_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem blockDegree_le_fiber_card [DecidableEq σ] (π : ι → σ)
    (a : SquarefreeIndex ι) (i : σ) :
    blockDegree π a.val i ≤ (Finset.univ.filter fun j => π j = i).card := by
  classical
  rw [blockDegree_apply]
  have hcard : (∑ j : ι, if π j = i then 1 else 0) =
      (Finset.univ.filter fun j => π j = i).card := by simp
  rw [← hcard]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact a.property j
  · exact le_rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSubquotientEquiv
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem one_tmul_mem_real_baseChange_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℚ V) (v : V) : (1 : ℝ) ⊗ₜ[ℚ] v ∈ S.baseChange ℝ ↔ v ∈ S := by
  constructor
  · intro hv
    let : Module.Free ℚ (V ⧸ S) := Module.Free.of_divisionRing ℚ (V ⧸ S)
    have hker : S.baseChange ℝ ≤ LinearMap.ker (S.mkQ.baseChange ℝ) := by
      rw [Submodule.baseChange_eq_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change S.mkQ.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) = 0
      rw [LinearMap.baseChange_tmul]
      have hxq : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
      rw [hxq, TensorProduct.tmul_zero]
    have hz : (1 : ℝ) ⊗ₜ[ℚ] S.mkQ v = 0 := hker hv
    have hinj := Module.Flat.tensorProduct_mk_injective (R := ℚ) (S := ℝ) (M := V ⧸ S)
    have hvq : S.mkQ v = 0 := hinj (by simpa only [TensorProduct.mk_apply, map_zero] using hz)
    exact (Submodule.Quotient.mk_eq_zero S).mp hvq
  · exact Submodule.tmul_mem_baseChange_of_mem 1

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem real_baseChange_iSup {I : Sort*} {L : Type*} [AddCommGroup L] [Module ℚ L]
    (P : I → Submodule ℚ L) :
    (⨆ i, P i).baseChange ℝ = ⨆ i, (P i).baseChange ℝ := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro x ⟨y, hy, rfl⟩
    apply Submodule.iSup_induction P hy
      (motive := fun y => (1 : ℝ) ⊗ₜ[ℚ] y ∈ ⨆ i, (P i).baseChange ℝ)
    · intro i y hy
      exact Submodule.mem_iSup_of_mem i (Submodule.tmul_mem_baseChange_of_mem 1 hy)
    · simp only [TensorProduct.tmul_zero, Submodule.zero_mem]
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  · apply iSup_le
    intro i
    exact Submodule.baseChange_mono ℝ (le_iSup P i)

theorem real_restrictScalars_iSup {I : Sort*} {L : Type*} [AddCommGroup L]
    [Module ℚ L] [Module ℝ L] [IsScalarTower ℚ ℝ L] (P : I → Submodule ℝ L) :
    (⨆ i, P i).restrictScalars ℚ = ⨆ i, (P i).restrictScalars ℚ := by
  apply le_antisymm
  · intro x hx
    change x ∈ ⨆ i, P i at hx
    apply Submodule.iSup_induction P hx
      (motive := fun y => y ∈ ⨆ i, (P i).restrictScalars ℚ)
    · intro i y hy
      exact Submodule.mem_iSup_of_mem i hy
    · exact Submodule.zero_mem _
    · intro y z hy hz
      exact Submodule.add_mem _ hy hz
  · apply iSup_le
    intro i x hx
    exact Submodule.mem_iSup_of_mem i hx

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem realification_subtype_injective (P : Submodule ℚ V) :
    Function.Injective (P.subtype.baseChange ℝ) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) P.subtype
    (fun _ _ h => Subtype.ext h)

noncomputable def realificationSubmoduleEquiv (P : Submodule ℚ V) :
    (ℝ ⊗[ℚ] P) ≃ₗ[ℝ] P.baseChange ℝ :=
  LinearEquiv.ofInjective (P.subtype.baseChange ℝ) (realification_subtype_injective P)

@[simp] theorem realificationSubmoduleEquiv_coe (P : Submodule ℚ V) (x : ℝ ⊗[ℚ] P) :
    (realificationSubmoduleEquiv P x : ℝ ⊗[ℚ] V) = P.subtype.baseChange ℝ x := rfl

@[simp] theorem realificationSubmoduleEquiv_tmul (P : Submodule ℚ V) (r : ℝ) (x : P) :
    (realificationSubmoduleEquiv P (r ⊗ₜ[ℚ] x) : ℝ ⊗[ℚ] V) = r ⊗ₜ[ℚ] (x : V) := rfl

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V W Z : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]

theorem realification_ker (f : V →ₗ[ℚ] W) :
    (LinearMap.ker f).baseChange ℝ = LinearMap.ker (f.baseChange ℝ) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  have h : Function.Exact ((LinearMap.ker f).subtype.baseChange ℝ) (f.baseChange ℝ) :=
    Module.Flat.lTensor_exact ℝ f.exact_subtype_ker_map
  exact (LinearMap.exact_iff.mp h).symm

theorem realification_comap (P : Submodule ℚ W) (f : V →ₗ[ℚ] W) :
    (P.comap f).baseChange ℝ = (P.baseChange ℝ).comap (f.baseChange ℝ) := by
  have he : P.comap f = LinearMap.ker (P.mkQ.comp f) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [he, realification_ker, LinearMap.baseChange_comp, LinearMap.ker_comp,
    ← realification_ker, Submodule.ker_mkQ]

theorem realification_mkQ_eq_zero_iff (P : Submodule ℚ V) (x : ℝ ⊗[ℚ] V) :
    P.mkQ.baseChange ℝ x = 0 ↔ x ∈ P.baseChange ℝ := by
  change x ∈ LinearMap.ker (P.mkQ.baseChange ℝ) ↔ _
  rw [← realification_ker, Submodule.ker_mkQ]

theorem realification_prod (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z) (x : ℝ ⊗[ℚ] V) :
    TensorProduct.prodRight ℚ ℝ ℝ W Z ((f.prod g).baseChange ℝ x) =
      (f.baseChange ℝ x, g.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]; rfl

theorem realification_prod_eq_zero_iff (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z)
    (x : ℝ ⊗[ℚ] V) :
    (f.prod g).baseChange ℝ x = 0 ↔ f.baseChange ℝ x = 0 ∧ g.baseChange ℝ x = 0 := by
  constructor
  · intro h
    have he := congrArg (TensorProduct.prodRight ℚ ℝ ℝ W Z) h
    rw [realification_prod, map_zero] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro h
    apply (TensorProduct.prodRight ℚ ℝ ℝ W Z).injective
    rw [realification_prod, map_zero, h.1, h.2]
    rfl

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (P Q : Submodule ℚ E)

abbrev RealSubquotient :=
  @HasQuotient.Quotient (P.baseChange ℝ) (Submodule ℝ (P.baseChange ℝ))
    (@Submodule.hasQuotient ℝ (P.baseChange ℝ) _ _ _)
    ((Q.baseChange ℝ).comap (P.baseChange ℝ).subtype)

noncomputable def realSubquotientProjection : P.baseChange ℝ →ₗ[ℝ] (ℝ ⊗[ℚ] (P ⧸ Q.comap P.subtype)) :=
  ((Q.comap P.subtype).mkQ.baseChange ℝ).comp (realificationSubmoduleEquiv P).symm.toLinearMap

theorem realSubquotientProjection_surjective : Function.Surjective (realSubquotientProjection P Q) := by
  have hq : Function.Surjective ((Q.comap P.subtype).mkQ.baseChange ℝ) :=
    LinearMap.lTensor_surjective ℝ (Q.comap P.subtype).mkQ_surjective
  exact hq.comp (realificationSubmoduleEquiv P).symm.surjective

theorem realSubquotientProjection_ker :
    LinearMap.ker (realSubquotientProjection P Q) =
      (Q.baseChange ℝ).comap (P.baseChange ℝ).subtype := by
  ext x
  change (Q.comap P.subtype).mkQ.baseChange ℝ ((realificationSubmoduleEquiv P).symm x) = 0 ↔
    x.val ∈ Q.baseChange ℝ
  rw [realification_mkQ_eq_zero_iff, realification_comap]
  change P.subtype.baseChange ℝ ((realificationSubmoduleEquiv P).symm x) ∈ Q.baseChange ℝ ↔ _
  have he := congrArg Subtype.val ((realificationSubmoduleEquiv P).apply_symm_apply x)
  rw [← realificationSubmoduleEquiv_coe, he]

noncomputable def realSubquotientEquiv :
    (ℝ ⊗[ℚ] (P ⧸ Q.comap P.subtype)) ≃ₗ[ℝ]
      RealSubquotient P Q :=
  (realSubquotientProjection P Q).quotKerEquivOfSurjective (realSubquotientProjection_surjective P Q) |>.symm |>.trans
    (Submodule.quotEquivOfEq _ _ (realSubquotientProjection_ker P Q))

theorem realSubquotientEquiv_project (x : ℝ ⊗[ℚ] P) :
    realSubquotientEquiv P Q ((Q.comap P.subtype).mkQ.baseChange ℝ x) =
      ((Q.baseChange ℝ).comap (P.baseChange ℝ).subtype).mkQ (realificationSubmoduleEquiv P x) := by
  have hx : (Q.comap P.subtype).mkQ.baseChange ℝ x =
      realSubquotientProjection P Q (realificationSubmoduleEquiv P x) := by
    simp only [realSubquotientProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [hx]
  dsimp only [realSubquotientEquiv, LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSublevelThresholdBudget
noncomputable section
namespace OAI


namespace Erdos3

noncomputable def polynomialSublevelThreshold (n m : ℕ) (C scale η : ℝ) : ℝ :=
  (2 * (1 + scale) * (1 + 2 * C * (m + 1 : ℝ) / η) ^ n)⁻¹

theorem polynomialSublevelThreshold_pos (n m : ℕ) {C scale η : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) :
    0 < polynomialSublevelThreshold n m C scale η := by
  unfold polynomialSublevelThreshold
  positivity

theorem polynomialSublevelThreshold_le_half (n m : ℕ) {C scale η : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) :
    polynomialSublevelThreshold n m C scale η ≤ 1 / 2 := by
  have hL : 1 ≤ 1 + 2 * C * (m + 1 : ℝ) / η := by
    have hbase : 0 ≤ 2 * C * (m + 1 : ℝ) / η := by positivity
    linarith
  have hpow : 1 ≤ (1 + 2 * C * (m + 1 : ℝ) / η) ^ n := one_le_pow₀ hL
  have hden : 2 ≤ 2 * (1 + scale) * (1 + 2 * C * (m + 1 : ℝ) / η) ^ n := by
    nlinarith
  simpa only [polynomialSublevelThreshold, one_div] using
    one_div_le_one_div_of_le (by norm_num) hden

theorem polynomialSublevelThreshold_root_bound {n m : ℕ} (hn : 0 < n)
    {C scale η : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) :
    (2 * polynomialSublevelThreshold n m C scale η * scale) ^ ((n : ℝ)⁻¹) ≤
      (1 + 2 * C * (m + 1 : ℝ) / η)⁻¹ := by
  let L := 1 + 2 * C * (m + 1 : ℝ) / η
  have hL : 0 < L := by dsimp [L]; positivity
  have hscale : 0 < 1 + scale := by linarith
  have he : 2 * polynomialSublevelThreshold n m C scale η * scale =
      (scale / (1 + scale)) * (L ^ n)⁻¹ := by
    unfold polynomialSublevelThreshold
    dsimp only [L]
    field_simp
  have hfrac : scale / (1 + scale) ≤ 1 := (div_le_one hscale).mpr (by linarith)
  have hsmall : 2 * polynomialSublevelThreshold n m C scale η * scale ≤ (L ^ n)⁻¹ := by
    rw [he]
    exact mul_le_of_le_one_left (by positivity) hfrac
  have hnonneg : 0 ≤ 2 * polynomialSublevelThreshold n m C scale η * scale :=
    mul_nonneg (mul_nonneg (by norm_num) (polynomialSublevelThreshold_pos n m hC hs hη).le) hs
  calc
    _ ≤ ((L ^ n)⁻¹) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow hnonneg hsmall (by positivity)
    _ = L⁻¹ := by
      rw [Real.inv_rpow (pow_nonneg hL.le n), Real.pow_rpow_inv_natCast hL.le hn.ne']

theorem polynomialSublevelThreshold_total_bound {n m : ℕ} (hn : 0 < n)
    {C scale η : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) :
    (m : ℝ) * C * (2 * polynomialSublevelThreshold n m C scale η * scale) ^ ((n : ℝ)⁻¹) ≤
      η / 2 := by
  let L := 1 + 2 * C * (m + 1 : ℝ) / η
  have hL : 0 < L := by dsimp [L]; positivity
  have he : (η / 2) * L = η / 2 + C * (m + 1 : ℝ) := by
    dsimp only [L]
    field_simp
  calc
    _ ≤ (m : ℝ) * C * L⁻¹ := mul_le_mul_of_nonneg_left
      (polynomialSublevelThreshold_root_bound hn hC hs hη) (by positivity)
    _ ≤ η / 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hL).mpr
      rw [he]
      nlinarith

theorem polynomialSublevelThreshold_log_inv (n m : ℕ) {C scale η : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) :
    Real.log (polynomialSublevelThreshold n m C scale η)⁻¹ =
      Real.log 2 + Real.log (1 + scale) +
        (n : ℝ) * Real.log (1 + 2 * C * (m + 1 : ℝ) / η) := by
  have hscale : 0 < 1 + scale := by linarith
  have hL : 0 < 1 + 2 * C * (m + 1 : ℝ) / η := by positivity
  rw [polynomialSublevelThreshold, inv_inv,
    Real.log_mul (mul_pos (by norm_num) hscale).ne' (pow_pos hL n).ne',
    Real.log_mul (by norm_num) hscale.ne', Real.log_pow]


theorem polynomialSublevelThreshold_log_budget (n m : ℕ) {C scale η P : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η) (hP : 0 ≤ P)
    (hCP : C ≤ Real.exp P) (hsP : scale ≤ Real.exp P)
    (hmP : (m + 1 : ℝ) ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    Real.log (polynomialSublevelThreshold n m C scale η)⁻¹ ≤
      (1 + 3 * (n : ℝ)) * P + 2 * Real.log 2 + (n : ℝ) * Real.log 3 := by
  have hE : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hE3 : 1 ≤ Real.exp (3 * P) := Real.one_le_exp_iff.mpr (by positivity)
  have hscale : 1 + scale ≤ 2 * Real.exp P := by linarith
  have hprod : C * (m + 1 : ℝ) * η⁻¹ ≤ Real.exp P * Real.exp P * Real.exp P :=
    mul_le_mul (mul_le_mul hCP hmP (by positivity) (Real.exp_pos P).le) hηP
      (inv_nonneg.mpr hη.le) (by positivity)
  have heq : Real.exp P * Real.exp P * Real.exp P = Real.exp (3 * P) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at hprod
  have hquot : 2 * C * (m + 1 : ℝ) / η ≤ 2 * Real.exp (3 * P) := by
    have ht := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [div_eq_mul_inv, mul_assoc] using ht
  have hinner : 1 + 2 * C * (m + 1 : ℝ) / η ≤ 3 * Real.exp (3 * P) := by linarith
  have hlogs := Real.log_le_log (show 0 < 1 + scale by positivity) hscale
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero P), Real.log_exp] at hlogs
  have hlogL := Real.log_le_log (show 0 < 1 + 2 * C * (m + 1 : ℝ) / η by positivity) hinner
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero (3 * P)), Real.log_exp] at hlogL
  rw [polynomialSublevelThreshold_log_inv n m hC hs hη]
  calc
    _ ≤ Real.log 2 + (Real.log 2 + P) + (n : ℝ) * (Real.log 3 + 3 * P) :=
      add_le_add (add_le_add le_rfl hlogs) (mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg n))
    _ = _ := by ring

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricIntervalDilation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem symmetricInterval_card (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

theorem symmetricInterval_sum_dilation (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f (a * n)) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
  classical
  have hsizeZ : |a| * (H : ℤ) ≤ (N : ℤ) := by exact_mod_cast hsize
  have hinj : Function.Injective (fun n : ℤ => a * n) := fun _ _ h => mul_left_cancel₀ ha h
  have hsub : (Finset.Icc (-(H : ℤ)) (H : ℤ)).image (fun n => a * n) ⊆
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hmabs : |m| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hmabs (abs_nonneg a)).trans hsizeZ
  rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.JointKernelCutoffBudget
noncomputable section
namespace OAI


namespace Erdos3

noncomputable def jointKernelCutoff (n b : ℕ) (K T ε κ : ℝ) : ℕ :=
  ⌈1 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε⌉₊

theorem jointKernelCutoff_bounds (n b : ℕ) {K T ε κ : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) (hκ : 0 < κ) :
    0 < jointKernelCutoff n b K T ε κ ∧
    n ≤ jointKernelCutoff n b K T ε κ ∧
    b ≤ jointKernelCutoff n b K T ε κ ∧
    1 / κ ≤ (jointKernelCutoff n b K T ε κ : ℝ) ∧
    K / κ ≤ (jointKernelCutoff n b K T ε κ : ℝ) ∧
    2 * T / ε ≤ (jointKernelCutoff n b K T ε κ : ℝ) := by
  have h1 : 0 < 1 / κ := one_div_pos.mpr hκ
  have h2 : 0 ≤ K / κ := div_nonneg hK hκ.le
  have h3 : 0 ≤ 2 * T / ε := div_nonneg (by positivity) hε.le
  have hc := Nat.le_ceil (1 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε)
  change 1 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε ≤
    (jointKernelCutoff n b K T ε κ : ℝ) at hc
  rw [add_div] at hc
  have hn : (n : ℝ) ≤ jointKernelCutoff n b K T ε κ := by linarith
  have hb : (b : ℝ) ≤ jointKernelCutoff n b K T ε κ := by linarith
  have hp : (0 : ℝ) < jointKernelCutoff n b K T ε κ := by
    have := Nat.cast_nonneg n (α := ℝ)
    have := Nat.cast_nonneg b (α := ℝ)
    linarith
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hn, by exact_mod_cast hb,
    by linarith, by linarith, by linarith⟩

theorem jointKernelCutoff_le (n b : ℕ) {K T ε κ : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) (hκ : 0 < κ) :
    (jointKernelCutoff n b K T ε κ : ℝ) ≤
      2 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε := by
  unfold jointKernelCutoff
  have h := Nat.ceil_lt_add_one
    (show 0 ≤ 1 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε by positivity)
  linarith


theorem jointKernelCutoff_le_exp (n b : ℕ) {K T ε κ P : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hnP : (n : ℝ) ≤ Real.exp P) (hbP : (b : ℝ) ≤ Real.exp P)
    (hKP : K ≤ Real.exp P) (hTP : T ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) (hκP : κ⁻¹ ≤ Real.exp P) :
    (jointKernelCutoff n b K T ε κ : ℝ) ≤ Real.exp (2 * P + 8) := by
  have hE : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  calc
    _ ≤ 2 + (n : ℝ) + b + (1 + K) / κ + 2 * T / ε := jointKernelCutoff_le n b hK hT hε hκ
    _ ≤ 2 + Real.exp P + Real.exp P + (1 + Real.exp P) * Real.exp P +
        2 * Real.exp P * Real.exp P := by
      simp only [div_eq_mul_inv]
      gcongr
    _ ≤ 8 * (Real.exp P) ^ 2 := by nlinarith [sq_nonneg (Real.exp P - 1)]
    _ ≤ Real.exp 8 * (Real.exp P) ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    _ = Real.exp (2 * P + 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelBudgetEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarKernel_polynomial_envelope {q j N R Q : ℝ}
    (hq : 0 ≤ q) (_hj : 0 ≤ j) (_hN : 0 ≤ N) (hR : 0 ≤ R)
    (hQ : 10 ≤ Q) (hqQ : q + 1 ≤ Q) (hjQ : j ≤ Q) (hNQ : N ≤ Q) (hRQ : R ≤ Q) :
    1 ≤ 16 * Q^3 ∧ q + 1 ≤ 16 * Q^3 ∧ 2 * R + (q + 1) ≤ 16 * Q^3 ∧
    N + q^2 + q ≤ 16 * Q^3 ∧
    j * ((q + 1) * (4 + (q + 1)) + q^2 + 1) ≤ 16 * Q^3 ∧
    j * (q + 1) * (4 + (q + 1) + 2 * R) + R ≤ 16 * Q^3 ∧
    j * ((q + 1) * (4 + (q + 1))) + 3 * N + (q + 1) + q * (8 + (q + 1)) ≤ 16 * Q^3 ∧
    N * (q + 1) ≤ 16 * Q^3 := by
  have hQ0 : 0 ≤ Q := by linarith
  have hqQ' : q ≤ Q := by linarith
  have h4 : (4 : ℝ) ≤ Q := by linarith
  have h8 : (8 : ℝ) ≤ Q := by linarith
  have hQ2 : Q ≤ Q^2 := by nlinarith
  have hQ3 : Q^2 ≤ Q^3 := by nlinarith
  have ha : (q + 1) * (4 + (q + 1)) ≤ 2 * Q^2 := by
    calc
      _ ≤ Q * (Q + Q) := by gcongr
      _ = _ := by ring
  have hu : (q + 1) + q * (8 + (q + 1)) ≤ Q + 2 * Q^2 := by
    calc
      _ ≤ Q + Q * (Q + Q) := by gcongr
      _ = _ := by ring
  have hv : N + q^2 + q ≤ 2 * Q + Q^2 := by
    calc
      _ ≤ Q + Q^2 + Q := by gcongr
      _ = _ := by ring
  have ht : j * ((q + 1) * (4 + (q + 1)) + q^2 + 1) ≤ 4 * Q^3 := by
    calc
      _ ≤ Q * (2 * Q^2 + Q^2 + 1) := by gcongr
      _ ≤ _ := by nlinarith
  have he : j * (q + 1) * (4 + (q + 1) + 2 * R) + R ≤ 4 * Q^3 + Q := by
    calc
      _ ≤ Q * Q * (Q + Q + 2 * Q) + Q := by gcongr
      _ = _ := by ring
  have hc : j * ((q + 1) * (4 + (q + 1))) + 3 * N + (q + 1) + q * (8 + (q + 1)) ≤
      2 * Q^3 + 4 * Q + 2 * Q^2 := by
    calc
      _ = j * ((q + 1) * (4 + (q + 1))) + 3 * N + ((q + 1) + q * (8 + (q + 1))) := by ring
      _ ≤ Q * (2 * Q^2) + 3 * Q + (Q + 2 * Q^2) := by gcongr
      _ = _ := by ring
  have hs : N * (q + 1) ≤ Q^2 := by nlinarith [mul_le_mul hNQ hqQ (by linarith : 0 ≤ q + 1) hQ0]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RightCosetEDistance
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ENNReal

variable {G : Type*} [Group G] [PseudoEMetricSpace G]

noncomputable def rightCosetEDist (Γ : Subgroup G) (x y : G) : ℝ≥0∞ :=
  ⨅ γ : Γ, edist x (y * γ)

theorem rightCosetEDist_le (Γ : Subgroup G) (x y : G) :
    rightCosetEDist Γ x y ≤ edist x y := by
  unfold rightCosetEDist
  exact iInf_le_of_le (1 : Γ) (by simp)

@[simp] theorem rightCosetEDist_self (Γ : Subgroup G) (x : G) : rightCosetEDist Γ x x = 0 :=
  le_antisymm ((rightCosetEDist_le Γ x x).trans_eq (edist_self x)) bot_le

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem rightCosetEDist_comm (Γ : Subgroup G) (x y : G) :
    rightCosetEDist Γ x y = rightCosetEDist Γ y x := by
  have h : ∀ a b : G, rightCosetEDist Γ a b ≤ rightCosetEDist Γ b a := by
    intro a b
    apply le_iInf
    intro γ
    apply (iInf_le (fun δ : Γ => edist a (b * δ)) γ⁻¹).trans_eq
    rw [← edist_mul_right a (b * (γ⁻¹ : Γ)) (γ : G)]
    simp only [Subgroup.coe_inv, inv_mul_cancel_right, edist_comm]
  exact le_antisymm (h x y) (h y x)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem rightCosetEDist_mul_right (Γ : Subgroup G) (x y : G) (δ : Γ) :
    rightCosetEDist Γ x (y * δ) = rightCosetEDist Γ x y := by
  apply le_antisymm
  · apply le_iInf
    intro γ
    apply (iInf_le (fun a : Γ => edist x (y * δ * a)) (δ⁻¹ * γ)).trans_eq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  · apply le_iInf
    intro γ
    apply (iInf_le (fun a : Γ => edist x (y * a)) (δ * γ)).trans_eq
    simp only [Subgroup.coe_mul, mul_assoc]

theorem rightCosetEDist_mul_left (Γ : Subgroup G) (x y : G) (δ : Γ) :
    rightCosetEDist Γ (x * δ) y = rightCosetEDist Γ x y := by
  rw [rightCosetEDist_comm, rightCosetEDist_mul_right, rightCosetEDist_comm]

theorem rightCosetEDist_triangle (Γ : Subgroup G) (x y z : G) :
    rightCosetEDist Γ x z ≤ rightCosetEDist Γ x y + rightCosetEDist Γ y z := by
  apply ENNReal.le_iInf_add_iInf
  intro a b
  apply (iInf_le (fun γ : Γ => edist x (z * γ)) (b * a)).trans
  calc
    edist x (z * ↑(b * a)) ≤ edist x (y * a) + edist (y * a) (z * ↑(b * a)) :=
      edist_triangle _ _ _
    _ = edist x (y * a) + edist y (z * b) := by
      simp only [Subgroup.coe_mul, ← mul_assoc, edist_mul_right]

theorem rightCosetEDist_rel (Γ : Subgroup G) {x x' y y' : G}
    (hx : QuotientGroup.leftRel Γ x x') (hy : QuotientGroup.leftRel Γ y y') :
    rightCosetEDist Γ x y = rightCosetEDist Γ x' y' := by
  let a : Γ := ⟨x⁻¹ * x', QuotientGroup.leftRel_apply.mp hx⟩
  let b : Γ := ⟨y⁻¹ * y', QuotientGroup.leftRel_apply.mp hy⟩
  have ha : x * a = x' := by simp only [a, mul_inv_cancel_left]
  have hb : y * b = y' := by simp only [b, mul_inv_cancel_left]
  rw [← ha, ← hb, rightCosetEDist_mul_left, rightCosetEDist_mul_right]

noncomputable def quotientRightEDist (Γ : Subgroup G) : (G ⧸ Γ) → (G ⧸ Γ) → ℝ≥0∞ :=
  Quotient.lift₂ (rightCosetEDist Γ) (fun _ _ _ _ hx hy => rightCosetEDist_rel Γ hx hy)

@[simp] theorem quotientRightEDist_mk (Γ : Subgroup G) (x y : G) :
    quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) = rightCosetEDist Γ x y := rfl

@[simp] theorem quotientRightEDist_self (Γ : Subgroup G) (x : G ⧸ Γ) :
    quotientRightEDist Γ x x = 0 :=
  Quotient.inductionOn x (rightCosetEDist_self Γ)

theorem quotientRightEDist_comm (Γ : Subgroup G) (x y : G ⧸ Γ) :
    quotientRightEDist Γ x y = quotientRightEDist Γ y x :=
  Quotient.inductionOn₂ x y (rightCosetEDist_comm Γ)

theorem quotientRightEDist_triangle (Γ : Subgroup G) (x y z : G ⧸ Γ) :
    quotientRightEDist Γ x z ≤ quotientRightEDist Γ x y + quotientRightEDist Γ y z :=
  Quotient.inductionOn₃ x y z (rightCosetEDist_triangle Γ)

theorem quotientRightEDist_mk_le (Γ : Subgroup G) (x y : G) :
    quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ edist x y :=
  rightCosetEDist_le Γ x y

omit [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem quotient_mk_mul_mem (Γ : Subgroup G) (x : G) (γ : Γ) :
    (QuotientGroup.mk (x * γ) : G ⧸ Γ) = QuotientGroup.mk x := by
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  simpa only [inv_mul_cancel_left] using γ.property

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BlockSubsetCount
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι σ : Type*} [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def blockSubsetUnion (f : σ → Finset ι) : Finset ι := Finset.univ.biUnion f

omit [DecidableEq σ] in
theorem blockSubsetUnion_subset (f : σ → Finset ι) (S : Finset ι)
    (h : ∀ i, f i ⊆ S) : blockSubsetUnion f ⊆ S := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact h i hi

theorem blockSubsetUnion_filter (π : ι → σ) (f : σ → Finset ι)
    (h : ∀ i, ∀ x ∈ f i, π x = i) (i : σ) :
    (blockSubsetUnion f).filter (fun x => π x = i) = f i := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    have hji : j = i := (h j x hj).symm.trans hxi
    exact hji ▸ hj
  · intro hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩, h i x hx⟩

theorem blockSubsetUnion_filters (π : ι → σ) (S : Finset ι) :
    blockSubsetUnion (fun i => S.filter fun x => π x = i) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  · intro hx
    exact Finset.mem_biUnion.mpr
      ⟨π x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype σ] [DecidableEq ι] [DecidableEq σ]

noncomputable def blockSubsetEquiv (π : ι → σ) (S : Finset ι) (a : σ → ℕ) :
    {T : Finset ι // T ⊆ S ∧ ∀ i, (T.filter fun j => π j = i).card = a i} ≃
      (∀ i, {T : Finset ι // T ∈ (S.filter fun j => π j = i).powersetCard (a i)}) where
  toFun T i := ⟨T.val.filter (fun j => π j = i), Finset.mem_powersetCard.mpr ⟨by
    intro j hj
    exact Finset.mem_filter.mpr
      ⟨T.property.1 (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩,
    T.property.2 i⟩⟩
  invFun f := ⟨blockSubsetUnion (fun i => (f i).val), by
    have hf : ∀ i, (f i).val ⊆ S.filter (fun j => π j = i) :=
      fun i => (Finset.mem_powersetCard.mp (f i).property).1
    refine ⟨blockSubsetUnion_subset _ S (fun i j hj => (Finset.mem_filter.mp (hf i hj)).1), ?_⟩
    intro i
    rw [blockSubsetUnion_filter π _ (fun i j hj => (Finset.mem_filter.mp (hf i hj)).2)]
    exact (Finset.mem_powersetCard.mp (f i).property).2⟩
  left_inv T := Subtype.ext (blockSubsetUnion_filters π T.val)
  right_inv f := by
    funext i
    apply Subtype.ext
    exact blockSubsetUnion_filter π _
      (fun i j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f i).property).1 hj)).2) i

theorem card_blockSubsets [Fintype ι] (π : ι → σ) (S : Finset ι) (a : σ → ℕ) :
    Fintype.card {T : Finset ι // T ⊆ S ∧ ∀ i, (T.filter fun j => π j = i).card = a i} =
      ∏ i, ((S.filter fun j => π j = i).card).choose (a i) := by
  classical
  rw [Fintype.card_congr (blockSubsetEquiv π S a), Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrimitiveExtension
noncomputable section
namespace OAI


namespace Erdos3.BohrLattice.Primitive

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def IsPrimitive (z : ι → ℤ) : Prop :=
  ∃ u : ι → ℤ, ∑ i, u i * z i = 1

theorem IsPrimitive.ne_zero {z : ι → ℤ} (hz : IsPrimitive z) : z ≠ 0 := by
  rintro rfl
  simp [IsPrimitive] at hz

def content (z : ι → ℤ) : ℤ := Finset.univ.gcd z

theorem content_dvd (z : ι → ℤ) (i : ι) : content z ∣ z i := by
  exact Finset.gcd_dvd (Finset.mem_univ i)

theorem content_ne_zero {z : ι → ℤ} (hz : z ≠ 0) : content z ≠ 0 := by
  rw [content, Finset.gcd_ne_zero_iff]
  simpa [funext_iff] using hz

def divideContent (z : ι → ℤ) : ι → ℤ := fun i => z i / content z

theorem content_mul_divideContent (z : ι → ℤ) (i : ι) :
    content z * divideContent z i = z i := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (content_dvd z i)

omit [Fintype ι] in
theorem exists_bezout_finset (s : Finset ι) (z : ι → ℤ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, u i * z i = s.gcd z := by
  classical
  induction s using Finset.induction with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih
      let A : ℤ := Int.gcdA (z a) (s.gcd z)
      let B : ℤ := Int.gcdB (z a) (s.gcd z)
      refine ⟨fun i => if i = a then A else B * u i, ?_⟩
      rw [Finset.sum_insert ha, Finset.gcd_insert]
      simp only [ite_eq_left]
      have hsum :
          (∑ i ∈ s, (if i = a then A else B * u i) * z i) =
            B * s.gcd z := by
        calc
          (∑ i ∈ s, (if i = a then A else B * u i) * z i) =
              ∑ i ∈ s, B * (u i * z i) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [ite_eq_right (by intro hia; subst i; exact ha hi)]
                ring
          _ = B * ∑ i ∈ s, u i * z i := by
                rw [Finset.mul_sum]
          _ = B * s.gcd z := by rw [hu]
      rw [hsum]
      dsimp [A, B]
      rw [mul_comm B, mul_comm (Int.gcdA (z a) (s.gcd z))]
      exact (Int.gcd_eq_gcd_ab (z a) (s.gcd z)).symm

theorem isPrimitive_of_content_eq_one {z : ι → ℤ} (hz : content z = 1) :
    IsPrimitive z := by
  obtain ⟨u, hu⟩ := exists_bezout_finset Finset.univ z
  have hu' : ∑ i, u i * z i = content z := by
    simpa [content] using hu
  exact ⟨u, hu'.trans hz⟩

theorem divideContent_primitive {z : ι → ℤ} (hz : z ≠ 0) :
    IsPrimitive (divideContent z) := by
  apply isPrimitive_of_content_eq_one
  rw [content]
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem divideContent_ne_zero {z : ι → ℤ} (hz : z ≠ 0) :
    divideContent z ≠ 0 := (divideContent_primitive hz).ne_zero

end Erdos3.BohrLattice.Primitive


namespace Erdos3.BohrLattice.PrimitiveExtension

open scoped BigOperators
open Module

noncomputable section

def dotLinear {n : ℕ} (u : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun z := ∑ i, u i * z i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_left_comm]

@[simp] theorem dotLinear_apply {n : ℕ} (u z : Fin n → ℤ) :
    dotLinear u z = ∑ i, u i * z i := rfl

theorem isPrimitive_of_minimal_gauge {n : ℕ} (z : Fin n → ℤ)
    (hz : z ≠ 0) (μ : (Fin n → ℤ) → ℝ)
    (hμpos : ∀ x ≠ 0, 0 < μ x)
    (hμhom : ∀ (c : ℤ), 0 < c → ∀ x, μ (c • x) = (c : ℝ) * μ x)
    (hmin : ∀ x ≠ 0, μ z ≤ μ x) :
    Erdos3.BohrLattice.Primitive.IsPrimitive z := by
  let c : ℤ := Erdos3.BohrLattice.Primitive.content z
  have hc0 : 0 ≤ c := by
    have hn := Finset.normalize_gcd (s := Finset.univ) (f := z)
    have habs : |c| = c := by
      rw [Int.abs_eq_normalize]
      exact hn
    rw [← habs]
    exact abs_nonneg c
  have hcne : c ≠ 0 := Erdos3.BohrLattice.Primitive.content_ne_zero hz
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
  suffices hc : c = 1 by
    apply Erdos3.BohrLattice.Primitive.isPrimitive_of_content_eq_one
    exact hc
  by_contra hc
  have hc2 : (2 : ℤ) ≤ c := by omega
  let z' : Fin n → ℤ := Erdos3.BohrLattice.Primitive.divideContent z
  have hz' : z' ≠ 0 := Erdos3.BohrLattice.Primitive.divideContent_ne_zero hz
  have hz_eq : z = c • z' := by
    funext i
    exact (Erdos3.BohrLattice.Primitive.content_mul_divideContent z i).symm
  have hscale : μ z = (c : ℝ) * μ z' := by
    rw [hz_eq]
    exact hμhom c hcpos z'
  have hle : μ z ≤ μ z' := hmin z' hz'
  have hz'pos : 0 < μ z' := hμpos z' hz'
  have hc2r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  rw [hscale] at hle
  nlinarith

theorem exists_basis_zero_eq_of_isPrimitive {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℤ) (hz : Erdos3.BohrLattice.Primitive.IsPrimitive z) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ), b ⟨0, hn⟩ = z := by
  obtain ⟨u, hu⟩ := hz
  let f : (Fin n → ℤ) →ₗ[ℤ] ℤ := dotLinear u
  have hfz : f z = 1 := by
    simpa [f, dotLinear] using hu
  let K : Submodule ℤ (Fin n → ℤ) := LinearMap.ker f
  let kb := K.basisOfPid (Pi.basisFun ℤ (Fin n))
  let k : ℕ := kb.1
  let bK : Basis (Fin k) ℤ K := kb.2
  have hli : ∀ (c : ℤ), ∀ x ∈ K, c • z + x = 0 → c = 0 := by
    intro c x hx hzero
    have hx0 : f x = 0 := by
      exact (LinearMap.mem_ker.mp hx)
    have h : f (c • z + x) = f 0 := congr_arg f hzero
    rw [map_add, map_smul, hfz, hx0, map_zero] at h
    simpa using h
  have hsp : ∀ x : Fin n → ℤ, ∃ c : ℤ, x + c • z ∈ K := by
    intro x
    refine ⟨-f x, ?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_add, map_smul, hfz]
    simp
  let b' : Basis (Fin (k + 1)) ℤ (Fin n → ℤ) :=
    Basis.mkFinCons z bK hli hsp
  have hb'0 : b' 0 = z := by
    simp [b', Basis.coe_mkFinCons]
  have hkn : k + 1 = n := by
    have hc := Fintype.card_congr (b'.indexEquiv (Pi.basisFun ℤ (Fin n)))
    simpa using hc
  let b : Basis (Fin n) ℤ (Fin n → ℤ) := b'.reindex (finCongr hkn)
  refine ⟨b, ?_⟩
  simp only [b, Basis.reindex_apply]
  have hzero : (finCongr hkn).symm ⟨0, hn⟩ = (0 : Fin (k + 1)) := by
    apply Fin.ext
    rfl
  rw [hzero, hb'0]

def zspanCoordEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) :
    Submodule.span ℤ (Set.range b) ≃ₗ[ℤ] (Fin n → ℤ) :=
  (b.restrictScalars ℤ).repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n))

def zspanBasis {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) :
    Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)) :=
  b.restrictScalars ℤ

@[simp] theorem zspanBasis_apply_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E) (i : Fin n) :
    ((zspanBasis b i : Submodule.span ℤ (Set.range b)) : E) = b i := by
  exact b.restrictScalars_apply ℤ i

@[simp] theorem zspanCoordEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E)
    (x : Submodule.span ℤ (Set.range b)) (i : Fin n) :
    zspanCoordEquiv b x i = (b.restrictScalars ℤ).repr x i := by
  rfl

theorem shortest_zspan_vector_primitive_and_extends
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 0 < n)
    (b : Basis (Fin n) ℝ E)
    (v : Submodule.span ℤ (Set.range b)) (hv : v ≠ 0)
    (μ : Submodule.span ℤ (Set.range b) → ℝ)
    (hμpos : ∀ x ≠ 0, 0 < μ x)
    (hμhom : ∀ (c : ℤ), 0 < c → ∀ x, μ (c • x) = (c : ℝ) * μ x)
    (hmin : ∀ x ≠ 0, μ v ≤ μ x) :
    Erdos3.BohrLattice.Primitive.IsPrimitive (zspanCoordEquiv b v) ∧
      ∃ B : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)),
        B ⟨0, hn⟩ = v := by
  let e := zspanCoordEquiv b
  let z : Fin n → ℤ := e v
  have hz : z ≠ 0 := by
    intro hz0
    apply hv
    apply e.injective
    simpa [z] using hz0
  let ν : (Fin n → ℤ) → ℝ := fun x => μ (e.symm x)
  have hνpos : ∀ x ≠ 0, 0 < ν x := by
    intro x hx
    apply hμpos
    simpa using e.symm.injective.ne hx
  have hνhom : ∀ (c : ℤ), 0 < c → ∀ x, ν (c • x) = (c : ℝ) * ν x := by
    intro c hc x
    dsimp [ν]
    rw [map_smul]
    exact hμhom c hc (e.symm x)
  have hνmin : ∀ x ≠ 0, ν z ≤ ν x := by
    intro x hx
    dsimp [ν, z]
    rw [e.symm_apply_apply]
    apply hmin
    simpa using e.symm.injective.ne hx
  have hzprim : Erdos3.BohrLattice.Primitive.IsPrimitive z :=
    isPrimitive_of_minimal_gauge z hz ν hνpos hνhom hνmin
  refine ⟨hzprim, ?_⟩
  obtain ⟨B, hB⟩ := exists_basis_zero_eq_of_isPrimitive hn z hzprim
  refine ⟨B.map e.symm, ?_⟩
  rw [Basis.map_apply, hB]
  exact e.symm_apply_apply v

end

end Erdos3.BohrLattice.PrimitiveExtension

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RiemannianLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : N, ENorm (TangentSpace J x)]

theorem pathELength_comp_le_of_mfderiv_norm_le {φ : M → N}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ ‖v‖ₑ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    pathELength J (φ ∘ γ) a b ≤ pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_mono
  intro t
  exact (congrArg (fun v : TangentSpace J (φ (γ t)) => ‖v‖ₑ)
    (mfderiv_comp_apply t (hφ.mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiableAt one_ne_zero) 1)).trans_le (hbound (γ t) _)

variable [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  [∀ x : N, ENormSMulClass ℝ (TangentSpace J x)]

theorem riemannianEDist_le_of_mfderiv_norm_le {φ : M → N}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ ‖v‖ₑ)
    (x y : M) : riemannianEDist J (φ x) (φ y) ≤ riemannianEDist I x y := by
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hends : riemannianEDist J (φ x) (φ y) ≤ pathELength J (φ ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength (hφ.comp hγ).contMDiffOn
      (by simp only [Function.comp_apply, hγ0])
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  exact (hends.trans (pathELength_comp_le_of_mfderiv_norm_le hφ hbound hγ 0 1)).trans_lt hlen

end Erdos3

end

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : N, ENorm (TangentSpace J x)]

theorem pathELength_comp_le_mul_of_mfderiv_bound {φ : M → N} {C : ℝ≥0}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ C * ‖v‖ₑ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    pathELength J (φ ∘ γ) a b ≤ C * pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' (C : ℝ≥0∞) _ (by simp)]
  apply lintegral_mono
  intro t
  exact (congrArg (fun v : TangentSpace J (φ (γ t)) => ‖v‖ₑ)
    (mfderiv_comp_apply t (hφ.mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiableAt one_ne_zero) 1)).trans_le (hbound (γ t) _)

variable [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  [∀ x : N, ENormSMulClass ℝ (TangentSpace J x)]

theorem riemannianEDist_le_mul_of_mfderiv_bound {φ : M → N} {C : ℝ≥0}
    (hC : 0 < C) (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ C * ‖v‖ₑ)
    (x y : M) : riemannianEDist J (φ x) (φ y) ≤ C * riemannianEDist I x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C : ℝ≥0∞) ≠ ⊤ := by simp
  apply le_of_forall_gt
  intro r hr
  have hinput : riemannianEDist I x y < r / C := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mpr
    simpa only [mul_comm] using hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hinput zero_lt_one
  have hends : riemannianEDist J (φ x) (φ y) ≤ pathELength J (φ ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength (hφ.comp hγ).contMDiffOn
      (by simp only [Function.comp_apply, hγ0])
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  have hmul : (C : ℝ≥0∞) * pathELength I γ 0 1 < r := by
    simpa only [mul_comm] using
      (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mp hlen
  exact (hends.trans (pathELength_comp_le_mul_of_mfderiv_bound hφ hbound hγ 0 1)).trans_lt hmul

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MultilinearAffineExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem multilinear_affine_expansion {H R M : Type*} [Fintype H] [DecidableEq H] [CommRing R]
    [AddCommGroup M] [Module R M] (F : MultilinearMap (RingHom.id R) (fun _ : H => M) R)
    (b w : H → M) (x : H → R) :
    F (fun i => b i + x i • w i) =
      ∑ S : Finset H, F (S.piecewise w b) * ∏ i ∈ S, x i := by
  have he : (fun i => b i + x i • w i) = (fun i => x i • w i) + b := by
    funext i
    exact add_comm _ _
  rw [he, F.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  have hs : S.piecewise (fun i => x i • w i) b =
      (fun i => (if i ∈ S then x i else 1) • S.piecewise w b i) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
  rw [hs, F.map_smul_univ]
  simp only [RingHom.id_apply, Finset.prod_ite_mem_eq, smul_eq_mul]
  exact mul_comm _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RectangularDetExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem rectangular_det_expansion {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [CommRing R] (A : Matrix I J R) (B : Matrix J I R) :
    (A*B).det = ∑ p : I → J, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id_eq]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelJetAllowances
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def kernelJetInterpolationAllowance (q h : ℕ) (κ : ℝ) : ℝ :=
  (1 + (q : ℝ) * (2 * (q.factorial / κ))) ^ h

def kernelJetEntryAllowance (q h : ℕ) : ℝ := 2 ^ q * ((q : ℝ) + 1) ^ h

noncomputable def kernelJetMinorThreshold (q n j h : ℕ) (κ : ℝ) : ℝ :=
  1 / (((n : ℝ) + 1) ^ h * kernelJetInterpolationAllowance q h κ) ^ j

noncomputable def kernelJetInverseAllowance (q n j h : ℕ) (κ : ℝ) : ℝ :=
  (j : ℝ) * ((j.factorial * (kernelJetEntryAllowance q h) ^ (j - 1)) /
    kernelJetMinorThreshold q n j h κ)

theorem kernelJetInterpolationAllowance_pos (q h : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < kernelJetInterpolationAllowance q h κ := by
  unfold kernelJetInterpolationAllowance
  positivity

theorem kernelJetEntryAllowance_pos (q h : ℕ) : 0 < kernelJetEntryAllowance q h := by
  unfold kernelJetEntryAllowance
  positivity

theorem kernelJetMinorThreshold_pos (q n j h : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < kernelJetMinorThreshold q n j h κ := by
  have := kernelJetInterpolationAllowance_pos q h hκ
  unfold kernelJetMinorThreshold
  positivity

theorem kernelJetInverseAllowance_nonneg (q n j h : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 ≤ kernelJetInverseAllowance q n j h κ := by
  have := kernelJetEntryAllowance_pos q h
  have := kernelJetMinorThreshold_pos q n j h hκ
  unfold kernelJetInverseAllowance
  positivity

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularTagGap
noncomputable section
namespace OAI

section

namespace Erdos3

def modularTagWeight (h : ℕ) : ℕ := 2 ^ h * h.factorial

theorem modularTagWeight_pos (h : ℕ) : 0 < modularTagWeight h :=
  Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)

theorem modularTagWeight_mono : Monotone modularTagWeight := by
  intro i j hij
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hij) (Nat.factorial_le hij)

theorem modularTagWeight_succ (h : ℕ) :
    modularTagWeight (h + 1) = 2 * (h + 1) * modularTagWeight h := by
  simp only [modularTagWeight, pow_succ, Nat.factorial_succ]
  ring

theorem exists_modular_tag_gap {s : ℕ} (hs : 0 < s) (depth : Fin s → ℕ) :
    ∃ h : Fin s,
      (∀ i, depth i ≤ (2 ^ s * s.factorial) * depth h) ∧
      (∀ j : Fin s, h.val < j.val → 2 * (h.val + 1) * depth j < depth h) := by
  let : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let weight (i : Fin s) := depth i * modularTagWeight i.val
  let score (i : Fin s) := weight i * (s + 1) + i.val
  obtain ⟨h, _, hmax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hweight (i : Fin s) : weight i ≤ weight h := by
    have hi := hmax i (Finset.mem_univ i)
    dsimp only [score] at hi
    have hh := h.isLt
    have hs0 : 0 < s + 1 := by omega
    nlinarith
  refine ⟨h, ?_, ?_⟩
  · intro i
    have hi1 : 1 ≤ modularTagWeight i.val := modularTagWeight_pos i.val
    have hhbound : modularTagWeight h.val ≤ modularTagWeight s := modularTagWeight_mono h.isLt.le
    calc
      _ ≤ weight i := by dsimp only [weight]; nlinarith
      _ ≤ weight h := hweight i
      _ ≤ (2 ^ s * s.factorial) * depth h := by
        dsimp only [weight]
        simpa only [modularTagWeight, Nat.mul_comm] using Nat.mul_le_mul_left (depth h) hhbound
  · intro j hj
    by_contra! hbad
    have hwj : 2 * (h.val + 1) * modularTagWeight h.val ≤ modularTagWeight j.val := by
      rw [← modularTagWeight_succ]
      exact modularTagWeight_mono (Nat.succ_le_of_lt hj)
    have hW : weight h ≤ weight j := by
      calc
        _ = depth h * modularTagWeight h.val := rfl
        _ ≤ (2 * (h.val + 1) * depth j) * modularTagWeight h.val :=
          Nat.mul_le_mul_right _ hbad
        _ = depth j * (2 * (h.val + 1) * modularTagWeight h.val) := by ring
        _ ≤ depth j * modularTagWeight j.val := Nat.mul_le_mul_left _ hwj
        _ = weight j := rfl
    have hscore := hmax j (Finset.mem_univ j)
    dsimp only [score] at hscore
    nlinarith

theorem exists_modular_uncharged_depth {s : ℕ} (hs : 0 < s)
    (depth : Fin s → ℕ) (a b e : ℕ)
    (hmax : ∀ i, depth i ≤ a) (hattained : ∃ i, depth i = a)
    (hlarge : 4 * s * (2 ^ s * s.factorial) * (b + e) < a) :
    ∃ (h : Fin s) (k B : ℕ),
      a ≤ (2 ^ s * s.factorial) * depth h ∧
      e ≤ k ∧ (∀ j : Fin s, h.val < j.val → depth j ≤ k) ∧
      2 * (h.val + 1) * k < depth h ∧
      B = depth h - (h.val + 1) * k ∧
      depth h < 2 * B ∧ b < B ∧ B ≤ a - k := by
  classical
  obtain ⟨h, hbound, hgap⟩ := exists_modular_tag_gap hs depth
  obtain ⟨i, hi⟩ := hattained
  have habound : a ≤ (2 ^ s * s.factorial) * depth h := hi ▸ hbound i
  let D := 2 ^ s * s.factorial
  have hD : 0 < D := Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)
  have hsmall : 4 * s * (b + e) < depth h := by
    apply (Nat.mul_lt_mul_left hD).mp
    have hlarge' : D * (4 * s * (b + e)) < a := by
      dsimp only [D]
      nlinarith [hlarge]
    exact hlarge'.trans_le habound
  have hdeg : h.val + 1 ≤ s := Nat.succ_le_of_lt h.isLt
  have he : 2 * (h.val + 1) * e < depth h := by
    calc
      _ ≤ 2 * s * e := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 hdeg)
      _ ≤ 4 * s * (b + e) := by nlinarith
      _ < _ := hsmall
  let Q := insert e ((Finset.univ.filter (fun j : Fin s => h.val < j.val)).image depth)
  have hQ : Q.Nonempty := Finset.insert_nonempty _ _
  let k := Q.max' hQ
  have hek : e ≤ k := Finset.le_max' Q e (Finset.mem_insert_self _ _)
  have hjk (j : Fin s) (hj : h.val < j.val) : depth j ≤ k :=
    Finset.le_max' Q _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
  have hk : 2 * (h.val + 1) * k < depth h := by
    have hkQ : k ∈ Q := Finset.max'_mem Q hQ
    rcases Finset.mem_insert.mp hkQ with hke | hki
    · simpa only [hke] using he
    · obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hki
      simpa only [← hjk] using hgap j (Finset.mem_filter.mp hj).2
  have hk2 : 2 * ((h.val + 1) * k) < depth h := by nlinarith [hk]
  let B := depth h - (h.val + 1) * k
  have hprod : (h.val + 1) * k ≤ depth h := by omega
  have hsum : B + (h.val + 1) * k = depth h := Nat.sub_add_cancel hprod
  have hb : 2 * b < depth h := by
    have h := Nat.mul_le_mul_right (b + e) (show 2 ≤ 4 * s by omega)
    omega
  have hkprod : k ≤ (h.val + 1) * k := by nlinarith
  refine ⟨h, k, B, habound, hek, hjk, hk, rfl, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hh := hmax h
    omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDerivativeSeparation
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem polynomial_eq_zero_of_pderiv_closed
    (S : Set (MvPolynomial σ ℚ))
    (hderiv : ∀ p ∈ S, ∀ i, pderiv i p ∈ S)
    (hconstant : ∀ p ∈ S, p.coeff 0 = 0) : ∀ p ∈ S, p = 0 := by
  classical
  have hcoeff : ∀ α : σ →₀ ℕ, ∀ p ∈ S, p.coeff α = 0 := by
    intro α
    induction α using Finsupp.induction with
    | zero => exact hconstant
    | @single_add i n α hi hn ih =>
      have hsteps : ∀ m : ℕ, ∀ p ∈ S, p.coeff (Finsupp.single i m + α) = 0 := by
        intro m
        induction m with
        | zero => simpa using ih
        | succ m ihm =>
          intro p hp
          have h := ihm (pderiv i p) (hderiv p hp i)
          rw [coeff_pderiv] at h
          have hindex : Finsupp.single i (m + 1) + α =
              (Finsupp.single i m + α) + Finsupp.single i 1 := by
            rw [Finsupp.single_add]
            abel
          rw [hindex]
          apply (mul_eq_zero.mp h).resolve_right
          exact_mod_cast Nat.succ_ne_zero ((Finsupp.single i m + α) i)
      exact hsteps n
  intro p hp
  ext α
  simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hcoeff α p hp

theorem polynomial_submodule_eq_bot_of_pderiv_closed
    (W : Submodule ℚ (MvPolynomial σ ℚ))
    (hderiv : ∀ p ∈ W, ∀ i, pderiv i p ∈ W)
    (hconstant : ∀ p ∈ W, p.coeff 0 = 0) : W = ⊥ := by
  apply le_antisymm
  · intro p hp
    exact (Submodule.mem_bot ℚ).mpr
      (polynomial_eq_zero_of_pderiv_closed W hderiv hconstant p hp)
  · exact bot_le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPrimitive
noncomputable section
namespace OAI

section

namespace Erdos3

open Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

noncomputable def polynomialPrimitive (p : Polynomial A) : Polynomial A :=
  p.sum fun n a => monomial (n + 1) (((n + 1 : ℕ) : ℚ)⁻¹ • a)

@[simp] theorem polynomialPrimitive_derivative (p : Polynomial A) :
    (polynomialPrimitive p).derivative = p := by
  classical
  have hcoef (n : ℕ) (a : A) :
      (((n + 1 : ℕ) : ℚ)⁻¹ • a) * ((n : A) + 1) = a := by
    rw [← Nat.cast_add_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  simp only [polynomialPrimitive, sum_def, derivative_sum, derivative_monomial_succ, hcoef]
  exact sum_monomial_eq p

@[simp] theorem polynomialPrimitive_eval_zero (p : Polynomial A) :
    (polynomialPrimitive p).eval 0 = 0 := by
  classical
  simp only [polynomialPrimitive, sum_def, eval_finsetSum, eval_monomial]
  simp

omit [Algebra ℚ A] in
theorem polynomial_eq_of_derivative_of_eval_zero [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : p.derivative = q.derivative)
    (hzero : p.eval 0 = q.eval 0) : p = q := by
  have hd : (p - q).derivative = 0 := by rw [derivative_sub, hderiv, sub_self]
  let _ : HasUniqueDiv A := IsAddTorsionFree.hasUniqueDiv
  have hconst := eq_C_of_derivative_eq_zero hd
  have hz : (p - q).coeff 0 = 0 := by
    simpa only [← coeff_zero_eq_eval_zero, coeff_sub, sub_eq_zero] using hzero
  rw [hz, map_zero] at hconst
  exact sub_eq_zero.mp hconst

theorem polynomialPrimitive_unique [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : q.derivative = p) (hzero : q.eval 0 = 0) :
    polynomialPrimitive p = q := by
  apply polynomial_eq_of_derivative_of_eval_zero
  · simpa using hderiv.symm
  · simpa using hzero.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedPolynomialPotential
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

noncomputable def weightedPolynomialPotential (w : σ → ℕ) (d : ℕ)
    (P : σ → MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  (d : ℚ)⁻¹ • ∑ i, w i • (X i * P i)

theorem weightedPolynomialPotential_pderiv_formula (w : σ → ℕ) (d : ℕ)
    (P : σ → MvPolynomial σ ℚ) (i : σ) :
    pderiv i (weightedPolynomialPotential w d P) =
      (d : ℚ)⁻¹ • (w i • P i + ∑ j, w j • (X j * pderiv i (P j))) := by
  classical
  have hterm (j : σ) : pderiv i (w j • (X j * P j)) =
      (if j = i then w i • P i else 0) + w j • (X j * pderiv i (P j)) := by
    by_cases hji : j = i
    · subst j
      simp
      ring
    · simp [pderiv_X_of_ne hji, hji]
  rw [weightedPolynomialPotential, (pderiv i).map_smul, map_sum]
  simp only [hterm, Finset.sum_add_distrib]
  simp

theorem weightedPolynomialPotential_pderiv (w : σ → ℕ) {d : ℕ} (hd : 0 < d)
    (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (hclosed : ∀ i j, pderiv i (P j) = pderiv j (P i)) (i : σ) :
    pderiv i (weightedPolynomialPotential w d P) = P i := by
  rw [weightedPolynomialPotential_pderiv_formula]
  simp only [hclosed i]
  rw [(hhom i).sum_weight_X_mul_pderiv, ← add_nsmul, Nat.add_sub_of_le (hweight i)]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_smul]

theorem weightedPolynomialPotential_homogeneous (w : σ → ℕ) (d : ℕ)
    (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i)) :
    (weightedPolynomialPotential w d P).IsWeightedHomogeneous w d := by
  change weightedPolynomialPotential w d P ∈ weightedHomogeneousSubmodule ℚ w d
  apply (weightedHomogeneousSubmodule ℚ w d).smul_mem
  apply (weightedHomogeneousSubmodule ℚ w d).sum_mem
  intro i _
  have hprod : (X i * P i).IsWeightedHomogeneous w d := by
    have h := (isWeightedHomogeneous_X (R := ℚ) w i).mul (hhom i)
    simpa only [Nat.add_sub_of_le (hweight i)] using h
  exact (weightedHomogeneousSubmodule ℚ w d).nsmul_mem hprod (w i)

theorem exists_weighted_polynomial_primitive (w : σ → ℕ) {d : ℕ} (hd : 0 < d)
    (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (hclosed : ∀ i j, pderiv i (P j) = pderiv j (P i)) :
    ∃ V : MvPolynomial σ ℚ, V.IsWeightedHomogeneous w d ∧
      ∀ i, pderiv i V = P i :=
  ⟨weightedPolynomialPotential w d P, weightedPolynomialPotential_homogeneous w d P hweight hhom,
    weightedPolynomialPotential_pderiv w hd P hweight hhom hclosed⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NormalizedRealPolynomialChart
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

noncomputable def normalizedRealPolynomialChart (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) : U ⊕ B → MvPolynomial (U ⊕ B) ℝ :=
  Sum.elim (fun i => C ((H i)⁻¹) * X (Sum.inl i))
    (fun j => X (Sum.inr j) - rename Sum.inl (A j))

@[simp] theorem normalizedRealPolynomialChart_inl (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (i : U) :
    normalizedRealPolynomialChart H A (Sum.inl i) = C ((H i)⁻¹) * X (Sum.inl i) :=
  rfl

@[simp] theorem normalizedRealPolynomialChart_inr (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (j : B) :
    normalizedRealPolynomialChart H A (Sum.inr j) =
      X (Sum.inr j) - rename Sum.inl (A j) :=
  rfl

@[simp] theorem normalizedRealPolynomialChart_eval (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ) (j : U ⊕ B) :
    eval (Sum.elim u b) (normalizedRealPolynomialChart H A j) =
      Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i)) j := by
  cases j <;>
    simp [normalizedRealPolynomialChart, eval_rename, Function.comp_def,
      div_eq_mul_inv, mul_comm]

theorem normalizedRealPolynomialChart_eval_comp (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ) :
    eval (Sum.elim u b) ∘ normalizedRealPolynomialChart H A =
      Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i)) := by
  funext j
  exact normalizedRealPolynomialChart_eval H A u b j

theorem eval_normalizedRealPolynomialChart_substitution (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    eval (Sum.elim u b) (eval₂Hom C (normalizedRealPolynomialChart H A) p) =
      eval (Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i))) p := by
  rw [coe_eval₂Hom, ← eval_assoc, normalizedRealPolynomialChart_eval_comp]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ModularDecayBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem modularTagGap_exponent {s a d B n : ℕ} (hn : n < s)
    (ha : a ≤ (2 ^ s * s.factorial) * d) (hd : d ≤ 2 * B)
    {C : ℝ} (hC : 0 ≤ C) :
    (C / ((2 ^ s * s.factorial : ℕ) : ℝ) / (2 ^ s : ℕ)) * a ≤
      C * B / (2 ^ n : ℕ) := by
  let D := 2 ^ s * s.factorial
  have hD : (0 : ℝ) < D := by dsimp only [D]; positivity
  have hpow : 2 * 2 ^ n ≤ 2 ^ s := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hn)
  have hprod : a * 2 ^ n ≤ D * B * 2 ^ s := by
    calc
      _ ≤ (D * (2 * B)) * 2 ^ n :=
        Nat.mul_le_mul_right _ (ha.trans (Nat.mul_le_mul_left _ hd))
      _ = D * B * (2 * 2 ^ n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hprodR : (a : ℝ) * (2 ^ n : ℕ) ≤ (D : ℝ) * B * (2 ^ s : ℕ) := by
    exact_mod_cast hprod
  have hn0 : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hs0 : (0 : ℝ) < (2 ^ s : ℕ) := by positivity
  change (C / (D : ℝ) / (2 ^ s : ℕ)) * a ≤ _
  rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hD hs0) hn0]
  calc
    _ = C * ((a : ℝ) * (2 ^ n : ℕ)) := by ring
    _ ≤ C * ((D : ℝ) * B * (2 ^ s : ℕ)) := mul_le_mul_of_nonneg_left hprodR hC
    _ = _ := by ring

theorem exists_modular_uncharged_decay_parameters {s : ℕ} (hs : 0 < s)
    (depth : Fin s → ℕ) (a b e : ℕ)
    (hmax : ∀ i, depth i ≤ a) (hattained : ∃ i, depth i = a)
    (hlarge : 4 * s * (2 ^ s * s.factorial) * (b + e) < a)
    (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) :
    ∃ (h : Fin s) (k B : ℕ),
      e ≤ k ∧ (∀ j : Fin s, h.val < j.val → depth j ≤ k) ∧
      B = depth h - (h.val + 1) * k ∧ b < B ∧ B ≤ a - k ∧
      p ^ (-C * B / (2 ^ h.val : ℕ)) ≤
        p ^ (-(C / ((2 ^ s * s.factorial : ℕ) : ℝ) / (2 ^ s : ℕ)) * a) := by
  obtain ⟨h, k, B, ha, he, hj, _, hB, hd, hb, hBa⟩ :=
    exists_modular_uncharged_depth hs depth a b e hmax hattained hlarge
  refine ⟨h, k, B, he, hj, hB, hb, hBa, ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le hp
  have hexp := modularTagGap_exponent h.isLt ha hd.le hC
  simpa only [neg_mul, neg_div] using neg_le_neg hexp

theorem modular_local_decay_budget {p P K charge a x : ℝ}
    (hp : 1 ≤ p) (hP : 0 ≤ P) (hK : 0 ≤ K) (hcharge : 0 ≤ charge)
    (hx : x ≤ 1) (hlarge : K * charge < a → x ≤ p ^ (-P * a)) :
    x ≤ p ^ (P * K * charge) * p ^ (-P * a) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases ha : K * charge < a
  · apply (hlarge ha).trans
    have hfactor : 1 ≤ p ^ (P * K * charge) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hp
        (show (0 : ℝ) ≤ P * K * charge by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor
      (Real.rpow_nonneg hp0.le (-P * a))
  · apply hx.trans
    rw [← Real.rpow_add hp0]
    have hnonneg : 0 ≤ P * K * charge + -P * a := by
      have := mul_le_mul_of_nonneg_left (le_of_not_gt ha) hP
      nlinarith
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hp hnonneg

theorem modular_prod_rpow {ι : Type*} (S : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (P : ℝ) :
    (∏ i ∈ S, v i ^ P) = (∏ i ∈ S, v i) ^ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow
      (hv i (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg (fun j hj => hv j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))]

theorem modular_product_decay_budget {ι : Type*} (S : Finset ι)
    (c q : ι → ℝ) (z : ι → ℂ) (P₁ P : ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ c i ^ P₁ * q i ^ (-P)) :
    ‖∏ i ∈ S, z i‖ ≤ (∏ i ∈ S, c i) ^ P₁ * (∏ i ∈ S, q i) ^ (-P) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i ∈ S, (c i ^ P₁ * q i ^ (-P)) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hz
    _ = _ := by
      rw [Finset.prod_mul_distrib, modular_prod_rpow S c hc, modular_prod_rpow S q hq]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PolynomialCharacterRowPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {I V R S : Type*} [Fintype I] [CommRing R] [CommRing S]

noncomputable def polynomialCharacterRow (row : I → R) (F : I → MvPolynomial V R) :
    MvPolynomial V R := ∑ i, C (row i) * F i

theorem polynomialCharacterRow_totalDegree_le (row : I → R)
    (F : I → MvPolynomial V R) {d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d) :
    (polynomialCharacterRow row F).totalDegree ≤ d := by
  unfold polynomialCharacterRow
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using hF i)

theorem polynomialCharacterRow_eval (row : I → R) (F : I → MvPolynomial V R)
    (x : V → R) :
    eval x (polynomialCharacterRow row F) = ∑ i, row i * eval x (F i) := by
  simp only [polynomialCharacterRow, map_sum, map_mul, eval_C]

theorem polynomialCharacterRow_homogeneousComponent (row : I → R)
    (F : I → MvPolynomial V R) (d : ℕ) :
    homogeneousComponent d (polynomialCharacterRow row F) =
      polynomialCharacterRow row (fun i => homogeneousComponent d (F i)) := by
  simp only [polynomialCharacterRow, map_sum, homogeneousComponent_C_mul]

theorem polynomialCharacterRow_map (φ : R →+* S) (row : I → R)
    (F : I → MvPolynomial V R) :
    map φ (polynomialCharacterRow row F) =
      polynomialCharacterRow (fun i => φ (row i)) (fun i => map φ (F i)) := by
  simp only [polynomialCharacterRow, map_sum, map_mul, map_C]

theorem map_homogeneousComponent (φ : R →+* S) (d : ℕ) (P : MvPolynomial V R) :
    map φ (homogeneousComponent d P) = homogeneousComponent d (map φ P) := by
  ext e
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem map_homogeneousComponent_polynomialCharacterRow (φ : R →+* S)
    (row : I → R) (F : I → MvPolynomial V R) (d : ℕ) :
    map φ (homogeneousComponent d (polynomialCharacterRow row F)) =
      ∑ i, C (φ (row i)) * map φ (homogeneousComponent d (F i)) := by
  rw [polynomialCharacterRow_homogeneousComponent, polynomialCharacterRow_map]
  rfl

theorem map_homogeneousComponent_row_sum (φ : R →+* S)
    (row : I → R) (F : I → MvPolynomial V R) (d : ℕ) :
    map φ (homogeneousComponent d (∑ i, C (row i) * F i)) =
      ∑ i, C (φ (row i)) * map φ (homogeneousComponent d (F i)) :=
  map_homogeneousComponent_polynomialCharacterRow φ row F d

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LargestBadPrimeProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem selected_primePower_factorization (T : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ T, Nat.Prime p) (p : ℕ) :
    (∏ q ∈ T, q ^ a q).factorization p = if p ∈ T then a p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hprime q hq).ne_zero)]
  calc
    ∑ q ∈ T, (q ^ a q).factorization p =
        ∑ q ∈ T, if p = q then a q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hprime q hq).factorization_pow]
      simp only [Finsupp.single_apply, eq_comm]
    _ = _ := by simp

theorem selected_primePower_primeFactors (T : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ T, Nat.Prime p) (ha : ∀ p ∈ T, 0 < a p) :
    (∏ p ∈ T, p ^ a p).primeFactors = T := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
    selected_primePower_factorization T a hprime]
  by_cases hp : p ∈ T
  · simp only [hp, ↓reduceIte, iff_true]
    exact (ha p hp).ne'
  · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false]

theorem selected_primePower_factorization_of_mem (T : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ T, Nat.Prime p) {p : ℕ} (hp : p ∈ T) :
    (∏ q ∈ T, q ^ a q).factorization p = a p := by
  rw [selected_primePower_factorization T a hprime, ite_eq_left hp]

def badPrimeModulusEvent {Ω : Type*} (S : Finset ℕ) (A : ℕ → ℕ) (Qs : ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (d : ℕ) (x : Ω) : Prop :=
  (∀ p ∈ d.primeFactors, p ∈ S ∧ 0 < d.factorization p ∧
    d.factorization p ≤ A p ∧ Qs ≤ p ^ d.factorization p) ∧
  (∀ p ∈ d.primeFactors, bad p (d.factorization p) x)

theorem selected_primePower_badPrimeModulusEvent {Ω : Type*}
    (S T : Finset ℕ) (A a : ℕ → ℕ) (Qs : ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (x : Ω) (hprime : ∀ p ∈ T, Nat.Prime p) (hTS : T ⊆ S)
    (ha : ∀ p ∈ T, 0 < a p) (hA : ∀ p ∈ T, a p ≤ A p)
    (hQs : ∀ p ∈ T, Qs ≤ p ^ a p) (hbad : ∀ p ∈ T, bad p (a p) x) :
    badPrimeModulusEvent S A Qs bad (∏ p ∈ T, p ^ a p) x := by
  constructor
  · intro p hp
    have hpT : p ∈ T := by rwa [selected_primePower_primeFactors T a hprime ha] at hp
    rw [selected_primePower_factorization_of_mem T a hprime hpT]
    exact ⟨hTS hpT, ha p hpT, hA p hpT, hQs p hpT⟩
  · intro p hp
    have hpT : p ∈ T := by rwa [selected_primePower_primeFactors T a hprime ha] at hp
    rw [selected_primePower_factorization_of_mem T a hprime hpT]
    exact hbad p hpT

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def largestTestedBadDepth {Ω : Type*} (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω) : ℕ :=
  ((Finset.Icc 1 (A p)).filter (fun a => bad p a x)).sup id

theorem largestTestedBadDepth_le {Ω : Type*} (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω) :
    largestTestedBadDepth A bad p x ≤ A p := by
  exact Finset.sup_le (fun _ ha => (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2)

theorem largestTestedBadDepth_bad {Ω : Type*} (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω)
    (hpos : 0 < largestTestedBadDepth A bad p x) :
    bad p (largestTestedBadDepth A bad p x) x := by
  obtain ⟨a, ha, hle⟩ := (Finset.le_sup_iff hpos).mp
    (le_refl (largestTestedBadDepth A bad p x))
  have hge : a ≤ largestTestedBadDepth A bad p x := Finset.le_sup (f := id) ha
  have heq : a = largestTestedBadDepth A bad p x := le_antisymm hge hle
  exact heq ▸ (Finset.mem_filter.mp ha).2

noncomputable def smallPrimePowerCorrection (Qs : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range Qs).filter Nat.Prime, p ^ Nat.log p (Qs - 1)

theorem prime_power_small_correction (S : Finset ℕ) (b : ℕ → ℕ) {Qs : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs) :
    (∏ p ∈ S, p ^ b p) ≤ smallPrimePowerCorrection Qs *
      ∏ p ∈ S, (if Qs ≤ p ^ b p then p ^ b p else 1) := by
  let small := (Finset.range Qs).filter Nat.Prime
  let g := fun p => p ^ Nat.log p (Qs - 1)
  have hg (p) (hp : p.Prime) : 1 ≤ g p := one_le_pow₀ hp.one_le
  have hlocal (p) (hp : p ∈ S) : p ^ b p ≤ g p * (if Qs ≤ p ^ b p then p ^ b p else 1) := by
    by_cases hlarge : Qs ≤ p ^ b p
    · simp only [hlarge, ite_true]
      simpa only [one_mul] using Nat.mul_le_mul_right (p ^ b p) (hg p (hprime p hp))
    · simp only [hlarge, ite_false, mul_one]
      exact Nat.pow_le_pow_right (hprime p hp).pos
        (Nat.le_log_of_pow_le (hprime p hp).one_lt (by omega))
  have hout (p) (hp : p ∈ S ∪ small) (hnot : p ∉ small) : g p = 1 := by
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hprime p hp
      · exact (Finset.mem_filter.mp hp).2
    have hcut : Qs ≤ p := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩)
    dsimp only [g]
    rw [Nat.log_eq_zero_iff.mpr (Or.inl (by omega)), pow_zero]
  have hbase : (∏ p ∈ S, g p) ≤ smallPrimePowerCorrection Qs := by
    calc
      _ ≤ ∏ p ∈ S ∪ small, g p :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left (fun p hp _ => by
          apply hg
          rcases Finset.mem_union.mp hp with hp | hp
          · exact hprime p hp
          · exact (Finset.mem_filter.mp hp).2)
      _ = ∏ p ∈ small, g p := (Finset.prod_subset Finset.subset_union_right hout).symm
      _ = _ := rfl
  calc
    _ ≤ ∏ p ∈ S, g p * (if Qs ≤ p ^ b p then p ^ b p else 1) :=
      Finset.prod_le_prod hlocal
    _ = (∏ p ∈ S, g p) * ∏ p ∈ S, (if Qs ≤ p ^ b p then p ^ b p else 1) :=
      Finset.prod_mul_distrib
    _ ≤ _ := Nat.mul_le_mul_right _ hbase

theorem largestBadPrime_large_valid {Ω : Type*} (S : Finset ℕ) (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (x : Ω) {Qs p : ℕ} (hQs : 2 ≤ Qs)
    (_hp : p ∈ S) (hlarge : Qs ≤ p ^ largestTestedBadDepth A bad p x) :
    0 < largestTestedBadDepth A bad p x ∧
      largestTestedBadDepth A bad p x ≤ A p ∧
      bad p (largestTestedBadDepth A bad p x) x := by
  have hb : 0 < largestTestedBadDepth A bad p x := by
    by_contra hn
    have heq : largestTestedBadDepth A bad p x = 0 := by omega
    simp only [heq, pow_zero] at hlarge
    omega
  exact ⟨hb, largestTestedBadDepth_le A bad p x, largestTestedBadDepth_bad A bad p x hb⟩

theorem largestBadPrime_subproduct_modulus_event {Ω : Type*}
    (S T : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (x : Ω) {Qs : ℕ} (hQs : 2 ≤ Qs) (hprime : ∀ p ∈ S, p.Prime) (hTS : T ⊆ S) :
    badPrimeModulusEvent S A Qs bad
      (∏ p ∈ T, if Qs ≤ p ^ largestTestedBadDepth A bad p x then
        p ^ largestTestedBadDepth A bad p x else 1) x := by
  let U := T.filter (fun p => Qs ≤ p ^ largestTestedBadDepth A bad p x)
  have hUS : U ⊆ S := (Finset.filter_subset _ _).trans hTS
  have hvalid (p) (hp : p ∈ U) := largestBadPrime_large_valid S A bad x hQs
    (hUS hp) (Finset.mem_filter.mp hp).2
  have heq : (∏ p ∈ T, if Qs ≤ p ^ largestTestedBadDepth A bad p x then
      p ^ largestTestedBadDepth A bad p x else 1) =
      ∏ p ∈ U, p ^ largestTestedBadDepth A bad p x := (Finset.prod_filter _ _).symm
  rw [heq]
  exact selected_primePower_badPrimeModulusEvent S U A
    (fun p => largestTestedBadDepth A bad p x) Qs bad x
    (fun p hp => hprime p (hUS hp)) hUS (fun p hp => (hvalid p hp).1)
    (fun p hp => (hvalid p hp).2.1) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => (hvalid p hp).2.2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CRTPolynomialImage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {L Tag V : Type*} [Fintype L]

noncomputable def taggedOutputCRTEquiv (J : Tag → Type*) (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k))) :
    (∀ h : Tag, J h → ZMod (∏ l, q l)) ≃+
      (∀ l : L, ∀ h : Tag, J h → ZMod (q l)) where
  toFun y l h j := ZMod.prodEquivPi q hq (y h j) l
  invFun y h j := (ZMod.prodEquivPi q hq).symm (fun l => y l h j)
  left_inv y := by
    funext h j
    exact (ZMod.prodEquivPi q hq).symm_apply_apply (y h j)
  right_inv y := by
    funext l h j
    exact congrFun ((ZMod.prodEquivPi q hq).apply_symm_apply (fun l => y l h j)) l
  map_add' x y := by
    funext l h j
    exact congrFun (map_add (ZMod.prodEquivPi q hq) (x h j) (y h j)) l

theorem taggedOutputCRTEquiv_apply (J : Tag → Type*) (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (y : ∀ h : Tag, J h → ZMod (∏ l, q l)) (l : L) (h : Tag) (j : J h) :
    taggedOutputCRTEquiv J q hq y l h j =
      ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ l)) (ZMod (q l)) (y h j) :=
  ZMod.prodEquivPi_apply q hq (y h j) l

theorem taggedOutputCRTEquiv_symm_apply (J : Tag → Type*) (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (y : ∀ l : L, ∀ h : Tag, J h → ZMod (q l)) (h : Tag) (j : J h) :
    (taggedOutputCRTEquiv J q hq).symm y h j =
      (ZMod.prodEquivPi q hq).symm (fun l => y l h j) := rfl

noncomputable def crtInput (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (x : ∀ l : L, V → ZMod (q l)) (v : V) : ZMod (∏ l, q l) :=
  (ZMod.prodEquivPi q hq).symm (fun l => x l v)

theorem crtInput_reduce (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (x : ∀ l : L, V → ZMod (q l)) (l : L) (v : V) :
    ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ l)) (ZMod (q l))
      (crtInput q hq x v) = x l v := by
  rw [← ZMod.prodEquivPi_apply q hq]
  exact congrFun ((ZMod.prodEquivPi q hq).apply_symm_apply (fun l => x l v)) l

theorem crtInput_integerPolynomial_eval (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (F : MvPolynomial V ℤ) (x : ∀ l : L, V → ZMod (q l)) (l : L) :
    ZMod.prodEquivPi q hq
      (MvPolynomial.eval₂ (Int.castRingHom (ZMod (∏ k, q k))) (crtInput q hq x) F) l =
        MvPolynomial.eval₂ (Int.castRingHom (ZMod (q l))) (x l) F := by
  let e := ZMod.prodEquivPi q hq
  let φ := (Pi.evalRingHom (fun k => ZMod (q k)) l).comp e.toRingHom
  change φ (MvPolynomial.eval₂ _ _ F) = _
  rw [MvPolynomial.hom_eval₂]
  have hc : φ.comp (Int.castRingHom (ZMod (∏ k, q k))) =
      Int.castRingHom (ZMod (q l)) := Subsingleton.elim _ _
  rw [hc]
  congr 1
  funext v
  exact congrFun (e.apply_symm_apply (fun k => x k v)) l

theorem taggedOutputCRTEquiv_integerPolynomial_eval (J : Tag → Type*) (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (F : ∀ h : Tag, J h → MvPolynomial V ℤ) (x : ∀ l : L, V → ZMod (q l)) :
    taggedOutputCRTEquiv J q hq
      (fun h j => MvPolynomial.eval₂ (Int.castRingHom (ZMod (∏ l, q l)))
        (crtInput q hq x) (F h j)) =
      fun l h j => MvPolynomial.eval₂ (Int.castRingHom (ZMod (q l))) (x l) (F h j) := by
  funext l h j
  exact crtInput_integerPolynomial_eval q hq (F h j) x l

theorem taggedOutputCRTEquiv_symm_integerPolynomial_eval (J : Tag → Type*) (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (F : ∀ h : Tag, J h → MvPolynomial V ℤ) (x : ∀ l : L, V → ZMod (q l)) :
    (taggedOutputCRTEquiv J q hq).symm
      (fun l h j => MvPolynomial.eval₂ (Int.castRingHom (ZMod (q l))) (x l) (F h j)) =
      fun h j => MvPolynomial.eval₂ (Int.castRingHom (ZMod (∏ l, q l)))
        (crtInput q hq x) (F h j) := by
  apply (taggedOutputCRTEquiv J q hq).injective
  rw [AddEquiv.apply_symm_apply]
  exact (taggedOutputCRTEquiv_integerPolynomial_eval J q hq F x).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FactorialIntegerScalars
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rat_nat_div_integer_of_dvd {m n : ℕ} (h : n ∣ m) :
    ∃ z : ℤ, (m : ℚ) / n = (z : ℚ) := by
  obtain ⟨d, rfl⟩ := h
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  · exact ⟨d, by push_cast; field_simp⟩

theorem factorial_log_scalar_integer (s k : ℕ) (hk : k ≤ s) :
    ∃ z : ℤ, (s.factorial : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) = (z : ℚ) := by
  by_cases hzero : k = 0
  · exact ⟨0, by simp [hzero]⟩
  obtain ⟨z, hz⟩ := rat_nat_div_integer_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hzero) hk)
  refine ⟨(-1 : ℤ) ^ (k + 1) * z, ?_⟩
  push_cast
  rw [show (s.factorial : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) =
    (-1 : ℚ) ^ (k + 1) * ((s.factorial : ℚ) / k) by ring, hz]

theorem factorial_exp_scalar_integer (s k : ℕ) (hk : k ≤ s) :
    ∃ z : ℤ, (k.factorial : ℚ)⁻¹ * (s.factorial : ℚ) ^ k = (z : ℚ) := by
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k =>
    have hd : (k + 1).factorial ∣ s.factorial ^ (k + 1) := by
      rw [pow_succ']
      exact (Nat.factorial_dvd_factorial hk).trans (Nat.dvd_mul_right _ _)
    obtain ⟨z, hz⟩ := rat_nat_div_integer_of_dvd hd
    exact ⟨z, by simpa only [Nat.cast_pow, div_eq_mul_inv, mul_comm] using hz⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateSupNorm
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def coordinateL2Norm (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

theorem coordinateL2Norm_nonneg (v : ι → ℝ) : 0 ≤ coordinateL2Norm v := Real.sqrt_nonneg _

theorem coordinateL2Norm_le_card_bound (v : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) : coordinateL2Norm v ≤ (Fintype.card ι + 1) * B := by
  unfold coordinateL2Norm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsum : (∑ i, v i ^ 2) ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ =>
        sq_le_sq.mpr ((hv i).trans_eq (abs_of_nonneg hB).symm)
      _ = _ := by simp
  apply hsum.trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), sq_nonneg (Fintype.card ι : ℝ)]

theorem coordinateL2Norm_matrix_le (A : κ → ι → ℝ) (v : ι → ℝ) :
    coordinateL2Norm (fun k => ∑ i, A k i * v i) ≤
      Real.sqrt (∑ k, ∑ i, A k i ^ 2) * coordinateL2Norm v := by
  have h : (∑ k, (∑ i, A k i * v i) ^ 2) ≤
      (∑ k, ∑ i, A k i ^ 2) * ∑ i, v i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A k) v)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) _)

theorem coordinateL2Norm_matrix_entry_bound (A : κ → ι → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ k i, |A k i| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (fun k => ∑ i, A k i * v i) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have hsum : (∑ k, ∑ i, A k i ^ 2) ≤
      (Fintype.card κ : ℝ) * Fintype.card ι * B ^ 2 := by
    calc
      (∑ k, ∑ i, A k i ^ 2) ≤ ∑ _k : κ, ∑ _i : ι, B ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq.mpr ((hA k i).trans_eq (abs_of_nonneg hB).symm)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _
  have hdim : (Fintype.card κ : ℝ) * Fintype.card ι ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) ^ 2 := by nlinarith [sq_nonneg ((Fintype.card κ : ℝ) - Fintype.card ι)]
  have hsq : B ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
  have hroot : Real.sqrt (∑ k, ∑ i, A k i ^ 2) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hsum.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul hdim hsq (sq_nonneg _) (sq_nonneg _)
  exact (coordinateL2Norm_matrix_le A v).trans
    (mul_le_mul_of_nonneg_right hroot (coordinateL2Norm_nonneg v))

end Erdos3

end

section

namespace Erdos3

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype κ] in
theorem coordinateLinearMap_apply_sum (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (v : ι → ℝ) (k : κ) :
    A v k = ∑ i, A (Pi.single i 1) k * v i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, LinearMap.sum_single_apply]
  calc
    A v k = A (∑ i, v i • Pi.single i (1 : ℝ)) k := congrArg (fun w => A w k) hv
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem coordinateLinearMap_L2_bound (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ k i, |A (Pi.single i 1) k| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (A v) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have heq : A v = fun k => ∑ i, A (Pi.single i 1) k * v i :=
    funext (coordinateLinearMap_apply_sum A v)
  rw [heq]
  exact coordinateL2Norm_matrix_entry_bound (fun k i => A (Pi.single i 1) k) B hB hA v

end Erdos3

end

section

namespace Erdos3

theorem abs_coordinate_le_coordinateL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ coordinateL2Norm v := by
  have hsq : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hsum : 0 ≤ ∑ j, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (v j)
  have hroot := Real.sq_sqrt hsum
  have hnonneg := coordinateL2Norm_nonneg v
  unfold coordinateL2Norm at *
  nlinarith [sq_abs (v i), abs_nonneg (v i)]

theorem norm_le_coordinateL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ coordinateL2Norm v := by
  apply (pi_norm_le_iff_of_nonneg (coordinateL2Norm_nonneg v)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using abs_coordinate_le_coordinateL2Norm v i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultilinearFirstOrder
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {R I L E : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]

theorem multilinear_eq_first_order_of_two_vanish
    (f : MultilinearMap (RingHom.id R) (fun _ : I => L) E) (C D : I → Submodule R L)
    (hDC : ∀ i, D i ≤ C i)
    (hvanish : ∀ v : I → L, (∀ i, v i ∈ C i) → ∀ i j, i ≠ j →
      v i ∈ D i → v j ∈ D j → f v = 0)
    (x y : I → L) (hx : ∀ i, x i ∈ C i) (hy : ∀ i, y i ∈ D i) :
    f (x + y) = f x + f.linearDeriv x y := by
  classical
  rw [f.map_add_eq_map_add_linearDeriv_add]
  have hsum : (∑ s : Finset I with 2 ≤ s.card, f (s.piecewise y x)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hs' : 1 < s.card := (Finset.mem_filter.mp hs).2
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs'
    refine hvanish _ ?_ i j hij ?_ ?_
    · intro k
      by_cases hk : k ∈ s
      · simpa only [s.piecewise_eq_of_mem _ _ hk] using hDC k (hy k)
      · simpa only [s.piecewise_eq_of_notMem _ _ hk] using hx k
    · simpa only [s.piecewise_eq_of_mem _ _ hi] using hy i
    · simpa only [s.piecewise_eq_of_mem _ _ hj] using hy j
  rw [hsum, add_zero]

theorem exists_linear_expansion_of_two_vanish
    (f : MultilinearMap (RingHom.id R) (fun _ : I => L) E) (C D : I → Submodule R L)
    (hDC : ∀ i, D i ≤ C i)
    (hvanish : ∀ v : I → L, (∀ i, v i ∈ C i) → ∀ i j, i ≠ j →
      v i ∈ D i → v j ∈ D j → f v = 0)
    (x : I → L) (hx : ∀ i, x i ∈ C i) :
    ∃ A : (∀ i, D i) →ₗ[R] E, ∀ y : ∀ i, D i,
      f (fun i => x i + (y i : L)) = f x + A y := by
  classical
  let inclusion : (∀ i, D i) →ₗ[R] (I → L) :=
    LinearMap.pi (fun i => (D i).subtype.comp (LinearMap.proj i))
  refine ⟨(f.linearDeriv x).comp inclusion, ?_⟩
  intro y
  exact multilinear_eq_first_order_of_two_vanish f C D hDC hvanish x
    (fun i => y i) hx (fun i => (y i).property)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RightCosetMetricMap
noncomputable section
namespace OAI

section

namespace Erdos3

open Set
open scoped ENNReal Topology

variable {G : Type*} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem quotientRightEDist_image_eball (Γ : Subgroup G) (x : G) (r : ℝ≥0∞) :
    (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball x r =
      {y | quotientRightEDist Γ (QuotientGroup.mk x) y < r} := by
  ext y
  induction y using Quotient.inductionOn with
  | h y =>
    constructor
    · rintro ⟨w, hw, hwq⟩
      change (QuotientGroup.mk w : G ⧸ Γ) = QuotientGroup.mk y at hwq
      change quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) < r
      rw [← hwq]
      apply (quotientRightEDist_mk_le Γ x w).trans_lt
      simpa only [Metric.mem_eball, edist_comm] using hw
    · intro hy
      change (⨅ γ : Γ, edist x (y * γ)) < r at hy
      obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hy
      refine ⟨y * γ, ?_, quotient_mk_mul_mem Γ y γ⟩
      simpa only [Metric.mem_eball, edist_comm] using hγ

variable [IsTopologicalGroup G]

theorem quotientRightEDist_nhds_basis (Γ : Subgroup G) (x : G ⧸ Γ) :
    (𝓝 x).HasBasis (fun r : ℝ≥0∞ => 0 < r) (fun r => {y | quotientRightEDist Γ x y < r}) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rw [QuotientGroup.nhds_eq]
    simpa only [quotientRightEDist_image_eball] using
      (Metric.nhds_basis_eball (x := x)).map (QuotientGroup.mk : G → G ⧸ Γ)

@[instance_reducible]
noncomputable def rightCosetPseudoEMetricSpace (Γ : Subgroup G) : PseudoEMetricSpace (G ⧸ Γ) :=
  PseudoEMetricSpace.ofEDistOfTopology (quotientRightEDist Γ)
    (quotientRightEDist_self Γ) (quotientRightEDist_comm Γ) (quotientRightEDist_triangle Γ)
    (quotientRightEDist_nhds_basis Γ)

theorem rightCosetPseudoEMetricSpace_topology (Γ : Subgroup G) :
    (rightCosetPseudoEMetricSpace Γ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ)) := rfl

@[instance_reducible]
noncomputable def rightCosetEMetricSpace (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    EMetricSpace (G ⧸ Γ) := by
  letI := rightCosetPseudoEMetricSpace Γ
  letI := hΓ
  exact EMetricSpace.ofT0PseudoEMetricSpace (G ⧸ Γ)

theorem rightCosetEMetricSpace_topology (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    (rightCosetEMetricSpace Γ hΓ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ)) := rfl

end Erdos3

namespace Erdos3

open Set

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]

@[instance_reducible]
noncomputable def rightCosetMetricSpace (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    MetricSpace (G ⧸ Γ) := by
  letI := rightCosetEMetricSpace Γ hΓ
  apply EMetricSpace.toMetricSpace
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact ne_top_of_le_ne_top (edist_ne_top x y) (quotientRightEDist_mk_le Γ x y)

theorem rightCosetMetricSpace_topology (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    (rightCosetMetricSpace Γ hΓ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ)) := rfl

theorem rightCosetMetricSpace_edist_mk (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) (x y : G) :
    letI := rightCosetMetricSpace Γ hΓ
    edist (QuotientGroup.mk x : G ⧸ Γ) (QuotientGroup.mk y) = ⨅ γ : Γ, edist x (y * γ) := rfl

theorem rightCosetMetricSpace_lipschitz_mk (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    letI := rightCosetMetricSpace Γ hΓ
    LipschitzWith 1 (QuotientGroup.mk : G → G ⧸ Γ) := by
  let := rightCosetMetricSpace Γ hΓ
  intro x y
  change quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ 1 * edist x y
  simpa only [one_mul] using quotientRightEDist_mk_le Γ x y

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ENNReal

variable {G H : Type*} [Group G] [Group H]

def cosetMap (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H) (hφ : Γ ≤ Λ.comap φ) :
    (G ⧸ Γ) → (H ⧸ Λ) :=
  Quotient.map φ (fun {a b} h => by
    apply QuotientGroup.leftRel_apply.mpr
    have hm := hφ (QuotientGroup.leftRel_apply.mp h)
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using hm)

@[simp] theorem cosetMap_mk (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) (x : G) :
    cosetMap Γ Λ φ hφ (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := rfl

theorem cosetMap_surjective (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) (hsurj : Function.Surjective φ) :
    Function.Surjective (cosetMap Γ Λ φ hφ) := by
  intro y
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨QuotientGroup.mk x, rfl⟩

variable [PseudoEMetricSpace G] [PseudoEMetricSpace H]

theorem rightCosetEDist_map_le (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) (x y : G) :
    rightCosetEDist Λ (φ x) (φ y) ≤ C * rightCosetEDist Γ x y := by
  unfold rightCosetEDist
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro γ
  let δ : Λ := ⟨φ γ, hφ γ.property⟩
  calc
    (⨅ a : Λ, edist (φ x) (φ y * a)) ≤ edist (φ x) (φ y * δ) := iInf_le _ δ
    _ = edist (φ x) (φ (y * γ)) := by simp only [δ, map_mul]
    _ ≤ C * edist x (y * γ) := hLip x (y * γ)

variable [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]

theorem quotientRightEDist_map_le (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) (x y : G ⧸ Γ) :
    quotientRightEDist Λ (cosetMap Γ Λ φ hφ x) (cosetMap Γ Λ φ hφ y) ≤
      C * quotientRightEDist Γ x y :=
  Quotient.inductionOn₂ x y (rightCosetEDist_map_le Γ Λ φ hφ hLip)

end Erdos3

namespace Erdos3

open scoped NNReal

variable {G H : Type*} [Group G] [Group H] [MetricSpace G] [MetricSpace H]
  [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem lipschitz_cosetMap (Γ : Subgroup G) (Λ : Subgroup H)
    (hΓ : IsClosed (Γ : Set G)) (hΛ : IsClosed (Λ : Set H))
    (φ : G →* H) (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) :
    letI := rightCosetMetricSpace Γ hΓ
    letI := rightCosetMetricSpace Λ hΛ
    LipschitzWith C (cosetMap Γ Λ φ hφ) := by
  let := rightCosetMetricSpace Γ hΓ
  let := rightCosetMetricSpace Λ hΛ
  intro x y
  exact quotientRightEDist_map_le Γ Λ φ hφ hLip x y

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GroupReductionFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem compact_representatives_step (Γ H J : Subgroup G) {K C : Set G}
    (hK : IsCompact K) (hC : IsCompact C)
    (hreduce : ∀ g ∈ H, ∃ r ∈ K, ∃ w ∈ Γ, r⁻¹ * g * w⁻¹ ∈ J)
    (hrep : ∀ h ∈ J, ∃ c ∈ C, ∃ γ ∈ Γ, h = c * γ) :
    IsCompact (K * C) ∧ ∀ g ∈ H, ∃ c ∈ K * C, ∃ γ ∈ Γ, g = c * γ := by
  refine ⟨hK.mul hC, ?_⟩
  intro g hg
  obtain ⟨r, hr, w, hw, hrem⟩ := hreduce g hg
  obtain ⟨c, hc, γ, hγ, heq⟩ := hrep _ hrem
  refine ⟨r * c, Set.mul_mem_mul hr hc, γ * w, Γ.mul_mem hγ hw, ?_⟩
  calc
    g = r * (r⁻¹ * g * w⁻¹) * w := by group
    _ = (r * c) * (γ * w) := by rw [heq]; group

theorem exists_compact_representatives_of_reductions (Γ : Subgroup G) (H : ℕ → Subgroup G)
    (s : ℕ) (hzero : H 0 = ⊤) (hterminal : H s = ⊥)
    (hstep : ∀ i < s, ∃ K : Set G, IsCompact K ∧
      ∀ g ∈ H i, ∃ r ∈ K, ∃ w ∈ Γ, r⁻¹ * g * w⁻¹ ∈ H (i + 1)) :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ c ∈ C, ∃ γ ∈ Γ, g = c * γ := by
  have haux (n : ℕ) : ∀ i, i + n = s →
      ∃ C : Set G, IsCompact C ∧ ∀ g ∈ H i, ∃ c ∈ C, ∃ γ ∈ Γ, g = c * γ := by
    induction n with
    | zero =>
      intro i hi
      have his : i = s := by omega
      subst i
      refine ⟨{1}, isCompact_singleton, ?_⟩
      intro g hg
      have hg1 : g = 1 := by simpa only [hterminal, Subgroup.mem_bot] using hg
      exact ⟨1, Set.mem_singleton 1, 1, Γ.one_mem, by simp [hg1]⟩
    | succ n ih =>
      intro i hi
      obtain ⟨C, hC, hrep⟩ := ih (i + 1) (by omega)
      obtain ⟨K, hK, hreduce⟩ := hstep i (by omega)
      exact ⟨K * C, compact_representatives_step Γ (H i) (H (i + 1)) hK hC hreduce hrep⟩
  obtain ⟨C, hC, hrep⟩ := haux s 0 (by omega)
  exact ⟨C, hC, fun g => hrep g (by simp [hzero])⟩

omit [IsTopologicalGroup G] in

theorem compactSpace_quotient_of_representatives (Γ : Subgroup G) {C : Set G}
    (hC : IsCompact C) (hrep : ∀ g : G, ∃ c ∈ C, ∃ γ ∈ Γ, g = c * γ) :
    CompactSpace (G ⧸ Γ) := by
  apply isCompact_univ_iff.mp
  have hsurj : QuotientGroup.mk '' C = (Set.univ : Set (G ⧸ Γ)) := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hc, γ, hγ, rfl⟩ := hrep g
    refine ⟨c, hc, ?_⟩
    apply QuotientGroup.eq.mpr
    simpa only [inv_mul_cancel_left] using hγ
  rw [← hsurj]
  exact hC.image QuotientGroup.continuous_mk

end Erdos3

end

section

namespace Erdos3

variable {G : Type*} [Group G]

theorem exists_representative_factors_of_reductions (Γ : Subgroup G)
    (H : ℕ → Subgroup G) (s : ℕ) (P : G → Prop)
    (hzero : H 0 = ⊤) (hterminal : H s = ⊥)
    (hstep : ∀ i < s, ∀ g ∈ H i,
      ∃ r, P r ∧ ∃ w ∈ Γ, r⁻¹ * g * w⁻¹ ∈ H (i + 1)) :
    ∀ g : G, ∃ rs : List G, rs.length = s ∧ (∀ r ∈ rs, P r) ∧
      ∃ γ ∈ Γ, g = rs.prod * γ := by
  have haux (n : ℕ) : ∀ i, i + n = s → ∀ g ∈ H i,
      ∃ rs : List G, rs.length = n ∧ (∀ r ∈ rs, P r) ∧
        ∃ γ ∈ Γ, g = rs.prod * γ := by
    induction n with
    | zero =>
      intro i hi g hg
      have his : i = s := by omega
      subst i
      have hg1 : g = 1 := by simpa only [hterminal, Subgroup.mem_bot] using hg
      exact ⟨[], rfl, by simp, 1, Γ.one_mem, by simpa using hg1⟩
    | succ n ih =>
      intro i hi g hg
      obtain ⟨r, hr, w, hw, hrem⟩ := hstep i (by omega) g hg
      obtain ⟨rs, hlen, hP, γ, hγ, heq⟩ := ih (i + 1) (by omega) _ hrem
      refine ⟨r :: rs, by simp [hlen], ?_, γ * w, Γ.mul_mem hγ hw, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hr
        · exact hP a ha
      · calc
          g = r * (r⁻¹ * g * w⁻¹) * w := by group
          _ = (r :: rs).prod * (γ * w) := by rw [heq, List.prod_cons]; group
  intro g
  exact haux s 0 (by omega) g (by simp [hzero])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteSpanSum
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_list_sum_of_mem_span {R V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] (S : Set V)
    (hsmul : ∀ r : R, ∀ x ∈ S, r • x ∈ S) {v : V} (hv : v ∈ Submodule.span R S) :
    ∃ xs : List V, (∀ x ∈ xs, x ∈ S) ∧ xs.sum = v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨xs, hxs, ex⟩ := hx
    obtain ⟨ys, hys, ey⟩ := hy
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hxs z hz
      · exact hys z hz
    · simp only [List.sum_append, ex, ey]
  | smul r x _ hx =>
    obtain ⟨xs, hxs, ex⟩ := hx
    refine ⟨xs.map (fun y => r • y), ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hsmul r y (hxs y hy)
    · rw [← ex]
      clear hxs ex
      induction xs with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BinomialPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open Polynomial

noncomputable def binomialPolynomial (n : ℕ) : Polynomial ℚ :=
  (n.factorial : ℚ)⁻¹ • descPochhammer ℚ n

@[simp] theorem binomialPolynomial_zero : binomialPolynomial 0 = 1 := by
  simp [binomialPolynomial]

theorem factorial_smul_binomialPolynomial (n : ℕ) :
    (n.factorial : ℚ) • binomialPolynomial n = descPochhammer ℚ n := by
  rw [binomialPolynomial, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast n.factorial_ne_zero

theorem binomialPolynomial_natDegree (n : ℕ) : (binomialPolynomial n).natDegree = n := by
  rw [binomialPolynomial, natDegree_smul]
  · exact descPochhammer_natDegree ℚ n
  · exact inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)

theorem binomialPolynomial_eval_nat (n a : ℕ) :
    (binomialPolynomial n).eval (a : ℚ) = (a.choose n : ℚ) := by
  rw [binomialPolynomial, smul_eq_C_mul, eval_mul, eval_C,
    Nat.cast_choose_eq_descPochhammer_div ℚ a n]
  simp only [div_eq_mul_inv, mul_comm]

theorem X_pow_eq_sum_binomialPolynomial (n : ℕ) :
    (X : Polynomial ℚ) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((Nat.stirlingSecond n k * k.factorial : ℕ) : ℚ) •
        binomialPolynomial k := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite (Set.range (fun a : ℕ => (a : ℚ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  apply hinf.mono
  rintro _ ⟨a, rfl⟩
  change eval (a : ℚ) ((X : Polynomial ℚ) ^ n) = _
  simp only [eval_pow, eval_X, eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C,
    binomialPolynomial_eval_nat, Nat.cast_mul]
  have h := congrArg (fun b : ℕ => (b : ℚ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial a n)
  simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul,
    Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSmooth
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped ContDiff

theorem contDiff_mvPolynomial_aeval {σ R E : Type*} [CommSemiring R] [Algebra R ℝ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    (P : MvPolynomial σ R) (f : σ → E → ℝ)
    (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => aeval (fun i => f i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using (contDiff_const (c := algebraMap R ℝ a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, aeval_X] using hP.mul (hf i)

theorem contDiff_mvPolynomial {σ R : Type*} [Fintype σ] [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial σ R) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : σ → ℝ => aeval x P) :=
  contDiff_mvPolynomial_aeval (E := σ → ℝ) (n := n) P
    (fun i (x : σ → ℝ) => x i) (fun i => contDiff_apply ℝ (fun _ : σ => ℝ) i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FurstenbergWeissProjection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def fourCoordinateKernel (S : Finset (Fin 4)) : Submodule ℚ (Fin 4 → V) :=
  ⨅ k ∈ S, LinearMap.ker (LinearMap.proj k)

theorem mem_fourCoordinateKernel (S : Finset (Fin 4)) (v : Fin 4 → V) :
    v ∈ fourCoordinateKernel S ↔ ∀ k ∈ S, v k = 0 := by
  simp [fourCoordinateKernel]

def fourFirstProjection (J : Submodule ℚ (Fin 4 → V)) : Submodule ℚ V :=
  J.map (LinearMap.proj 0)

theorem mem_fourFirstProjection (J : Submodule ℚ (Fin 4 → V)) (v : V) :
    v ∈ fourFirstProjection J ↔ ∃ w ∈ J, w 0 = v := Iff.rfl

def fourSparseFirstProjection (J : Submodule ℚ (Fin 4 → V)) (S : Finset (Fin 4)) : Submodule ℚ V :=
  (J ⊓ fourCoordinateKernel S).map (LinearMap.proj 0)

theorem mem_fourSparseFirstProjection (J : Submodule ℚ (Fin 4 → V))
    (S : Finset (Fin 4)) (v : V) :
    v ∈ fourSparseFirstProjection J S ↔ ∃ w ∈ J, w 0 = v ∧ ∀ k ∈ S, w k = 0 := by
  change (∃ w, w ∈ J ⊓ fourCoordinateKernel S ∧ w 0 = v) ↔ _
  constructor
  · rintro ⟨w, ⟨hw, hS⟩, hv⟩
    exact ⟨w, hw, hv, (mem_fourCoordinateKernel S w).mp hS⟩
  · rintro ⟨w, hw, hv, hS⟩
    exact ⟨w, ⟨hw, (mem_fourCoordinateKernel S w).mpr hS⟩, hv⟩

theorem fourSparseFirstProjection_le (J : Submodule ℚ (Fin 4 → V)) (S : Finset (Fin 4)) :
    fourSparseFirstProjection J S ≤ fourFirstProjection J :=
  Submodule.map_mono inf_le_left

def fourDependentProjection (J : Submodule ℚ (Fin 4 → V)) : Submodule ℚ V :=
  fourSparseFirstProjection J {1, 2} ⊓ fourSparseFirstProjection J {1, 3}

theorem fourDependentProjection_le (J : Submodule ℚ (Fin 4 → V)) :
    fourDependentProjection J ≤ fourFirstProjection J :=
  inf_le_left.trans (fourSparseFirstProjection_le J {1, 2})

end Erdos3

end

section

namespace Erdos3

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def fourLinearMap (f : V →ₗ[ℚ] W) : (Fin 4 → V) →ₗ[ℚ] (Fin 4 → W) :=
  LinearMap.pi (fun k => f.comp (LinearMap.proj k))

theorem fourFirstProjection_map (f : V →ₗ[ℚ] W) (J : Submodule ℚ (Fin 4 → V)) :
    fourFirstProjection (J.map (fourLinearMap f)) = (fourFirstProjection J).map f := by
  ext y
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v 0, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨fourLinearMap f v, ⟨v, hv, rfl⟩, rfl⟩

theorem fourSparseFirstProjection_map (f : V →ₗ[ℚ] W) (hf : Function.Injective f)
    (J : Submodule ℚ (Fin 4 → V)) (S : Finset (Fin 4)) :
    fourSparseFirstProjection (J.map (fourLinearMap f)) S = (fourSparseFirstProjection J S).map f := by
  ext y
  constructor
  · intro hy
    obtain ⟨w, ⟨v, hv, rfl⟩, hzero, hS⟩ := (mem_fourSparseFirstProjection _ _ _).mp hy
    refine ⟨v 0, (mem_fourSparseFirstProjection _ _ _).mpr ⟨v, hv, rfl, ?_⟩, hzero⟩
    intro k hk
    exact hf ((hS k hk).trans (map_zero f).symm)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl, hS⟩ := (mem_fourSparseFirstProjection _ _ _).mp hx
    refine (mem_fourSparseFirstProjection _ _ _).mpr
      ⟨fourLinearMap f v, ⟨v, hv, rfl⟩, rfl, ?_⟩
    intro k hk
    change f (v k) = 0
    rw [hS k hk, map_zero]

theorem fourDependentProjection_map (f : V →ₗ[ℚ] W) (hf : Function.Injective f)
    (J : Submodule ℚ (Fin 4 → V)) :
    fourDependentProjection (J.map (fourLinearMap f)) = (fourDependentProjection J).map f := by
  rw [fourDependentProjection, fourSparseFirstProjection_map f hf, fourSparseFirstProjection_map f hf]
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
    have hxz : x = z := hf (hxy.trans hzy.symm)
    exact ⟨x, ⟨hx, hxz.symm ▸ hz⟩, hxy⟩
  · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hz, rfl⟩⟩

end Erdos3

end

section

namespace Erdos3

theorem four_sparse_lifts_vanish {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {M A : Type*} [Zero M] [AddCommGroup A]
    (S : Set I) (B : (∀ i, V i) → M)
    (hzero : ∀ v i, i ∈ S → v i = 0 → B v = 0)
    (η : M → A) (hη : η 0 = 0) (J : ∀ i, Submodule ℚ (Fin 4 → V i))
    (hJ : ∀ v : ∀ i, Fin 4 → V i, (∀ i, v i ∈ J i) →
      η (B (fun i => v i 0)) + η (B (fun i => v i 1)) -
        η (B (fun i => v i 2)) - η (B (fun i => v i 3)) = 0)
    (v : ∀ i, V i) (hv : ∀ i, v i ∈ fourFirstProjection (J i))
    (a b : I) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hva : v a ∈ fourSparseFirstProjection (J a) {1, 2})
    (hvb : v b ∈ fourSparseFirstProjection (J b) {1, 3}) : η (B v) = 0 := by
  classical
  have hlift (i : I) : ∃ w ∈ J i, w 0 = v i := (mem_fourFirstProjection (J i) (v i)).mp (hv i)
  choose w hwJ hw0 using hlift
  obtain ⟨xa, hxa, hxa0, hxaz⟩ := (mem_fourSparseFirstProjection (J a) {1, 2} (v a)).mp hva
  obtain ⟨xb, hxb, hxb0, hxbz⟩ := (mem_fourSparseFirstProjection (J b) {1, 3} (v b)).mp hvb
  let z : ∀ i, Fin 4 → V i := Function.update (Function.update w a xa) b xb
  have hza : z a = xa := by simp [z, hab]
  have hzb : z b = xb := by simp [z]
  have hzJ (i : I) : z i ∈ J i := by
    by_cases hib : i = b
    · subst i
      rw [hzb]
      exact hxb
    by_cases hia : i = a
    · subst i
      rw [hza]
      exact hxa
    simpa only [z, Function.update_of_ne hib, Function.update_of_ne hia] using hwJ i
  have hzfirst : (fun i => z i 0) = v := by
    funext i
    by_cases hib : i = b
    · subst i
      rw [hzb]
      exact hxb0
    by_cases hia : i = a
    · subst i
      rw [hza]
      exact hxa0
    simpa only [z, Function.update_of_ne hib, Function.update_of_ne hia] using hw0 i
  have hz1 : B (fun i => z i 1) = 0 := hzero _ a ha (by rw [hza]; exact hxaz 1 (by simp))
  have hz2 : B (fun i => z i 2) = 0 := hzero _ a ha (by rw [hza]; exact hxaz 2 (by simp))
  have hz3 : B (fun i => z i 3) = 0 := hzero _ b hb (by rw [hzb]; exact hxbz 3 (by simp))
  have h := hJ z hzJ
  simpa only [hzfirst, hz1, hz2, hz3, hη, add_zero, sub_zero] using h

theorem four_dependent_inputs_vanish {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {M A : Type*} [Zero M] [AddCommGroup A]
    (S : Set I) (B : (∀ i, V i) → M)
    (hzero : ∀ v i, i ∈ S → v i = 0 → B v = 0)
    (η : M → A) (hη : η 0 = 0) (J : ∀ i, Submodule ℚ (Fin 4 → V i))
    (hJ : ∀ v : ∀ i, Fin 4 → V i, (∀ i, v i ∈ J i) →
      η (B (fun i => v i 0)) + η (B (fun i => v i 1)) -
        η (B (fun i => v i 2)) - η (B (fun i => v i 3)) = 0)
    (v : ∀ i, V i) (hv : ∀ i, v i ∈ fourFirstProjection (J i))
    (a b : I) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hva : v a ∈ fourDependentProjection (J a))
    (hvb : v b ∈ fourDependentProjection (J b)) : η (B v) = 0 :=
  four_sparse_lifts_vanish S B hzero η hη J hJ v hv a b hab ha hb hva.1 hvb.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SeparatedCosetBalls
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ENNReal NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem dist_le_dist_mul_of_separated_ball (Γ : Subgroup G) (z : G) (R : ℝ)
    (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ))
    {x y : G} (hx : dist x z ≤ R) (hy : dist y z ≤ R) (γ : Γ) :
    dist x y ≤ dist x (y * γ) := by
  by_cases hγ : (γ : G) = 1
  · simp only [hγ, mul_one, le_refl]
  · have hs := hsep γ γ.property hγ
    have hchain : dist z (z * γ) ≤ dist z x + dist x (y * γ) + dist (y * γ) (z * γ) :=
      (dist_triangle z x (z * γ)).trans (by linarith [dist_triangle x (y * γ) (z * γ)])
    rw [dist_mul_right] at hchain
    have hxy := dist_triangle x z y
    rw [dist_comm z x] at hchain
    rw [dist_comm z y] at hxy
    linarith

theorem rightCosetEDist_eq_edist_of_separated_ball (Γ : Subgroup G) (z : G) (R : ℝ)
    (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ))
    {x y : G} (hx : dist x z ≤ R) (hy : dist y z ≤ R) :
    rightCosetEDist Γ x y = edist x y := by
  apply le_antisymm (rightCosetEDist_le Γ x y)
  apply le_iInf
  intro γ
  simp only [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le_dist_mul_of_separated_ball Γ z R hsep hx hy γ)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem separated_ball_of_lipschitz_left (Γ : Subgroup G) {δ R : ℝ} {C : ℝ≥0}
    (hC : 0 < C) (hgap : ∀ γ ∈ Γ, γ ≠ 1 → δ ≤ dist 1 γ)
    (hR : 4 * R * C ≤ δ) (z : G) (hleft : LipschitzWith C (fun x => z⁻¹ * x)) :
    ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ) := by
  intro γ hγ hne
  have hLip : dist 1 γ ≤ (C : ℝ) * dist z (z * γ) := by
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using hleft.dist_le_mul z (z * γ)
  have hC' : (0 : ℝ) < C := hC
  have hg := hgap γ hγ hne
  nlinarith

variable [IsTopologicalGroup G]

theorem quotient_dist_eq_of_separated_ball (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (z : G) (R : ℝ) (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ)) :
    letI := rightCosetMetricSpace Γ hΓ
    ∀ {x y : G}, dist x z ≤ R → dist y z ≤ R →
      dist (QuotientGroup.mk x : G ⧸ Γ) (QuotientGroup.mk y) = dist x y := by
  let := rightCosetMetricSpace Γ hΓ
  intro x y hx hy
  have h : edist (QuotientGroup.mk x : G ⧸ Γ) (QuotientGroup.mk y) = edist x y :=
    rightCosetEDist_eq_edist_of_separated_ball Γ z R hsep hx hy
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ImageCosetReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

variable {H G A : Type*} [Group H] [Group G]

theorem factorsThrough_target_cosets (φ : H →* G) (Γ : Subgroup H) (Λ : Subgroup G)
    (hcover : Λ ≤ Γ.map φ) (f : H → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x) :
    Function.FactorsThrough f (fun x => (QuotientGroup.mk (φ x) : G ⧸ Λ)) := by
  intro x y hxy
  have hmem : (φ x)⁻¹ * φ y ∈ Λ := QuotientGroup.eq.mp hxy
  obtain ⟨γ, hγ, hφγ⟩ := hcover hmem
  let k := y * γ⁻¹ * x⁻¹
  have hk : k ∈ φ.ker := by
    change φ k = 1
    simp only [k, map_mul, map_inv, hφγ, mul_inv_rev, inv_inv]
    group
  have hdecomp : k * (x * γ) = y := by
    dsimp [k]
    group
  calc
    f x = f (x * γ) := (hΓ γ hγ x).symm
    _ = f (k * (x * γ)) := (hker k hk (x * γ)).symm
    _ = f y := congrArg f hdecomp

theorem exists_unique_quotient_reconstruction (φ : H →* G) (hφ : Function.Surjective φ)
    (Γ : Subgroup H) (Λ : Subgroup G) (hcover : Λ ≤ Γ.map φ) (f : H → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x) :
    ∃! F : G ⧸ Λ → A, ∀ x, F (QuotientGroup.mk (φ x)) = f x := by
  let π : H → G ⧸ Λ := fun x => QuotientGroup.mk (φ x)
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective.comp hφ
  have hf := factorsThrough_target_cosets φ Γ Λ hcover f hker hΓ
  let F : G ⧸ Λ → A := fun y => f (Function.surjInv hπ y)
  have hF (x : H) : F (π x) = f x := hf (Function.surjInv_eq hπ (π x))
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  funext y
  obtain ⟨x, rfl⟩ := hπ y
  exact (hF' x).trans (hF x).symm

theorem exists_unique_observable_reconstruction (φ : H →* G) (hφ : Function.Surjective φ)
    (Γ : Subgroup H) (Λ : Subgroup G) (hcover : Λ ≤ Γ.map φ) (f : H ⧸ Γ → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (QuotientGroup.mk (k * x)) = f (QuotientGroup.mk x)) :
    ∃! F : G ⧸ Λ → A, ∀ x, F (QuotientGroup.mk (φ x)) = f (QuotientGroup.mk x) := by
  apply exists_unique_quotient_reconstruction φ hφ Γ Λ hcover (fun x => f (QuotientGroup.mk x)) hker
  intro γ hγ x
  apply congrArg f
  apply QuotientGroup.eq.mpr
  simpa only [mul_inv_rev, inv_mul_cancel_left, inv_mul_cancel_right] using Γ.inv_mem hγ

theorem exists_unique_image_reconstruction (φ : H →* G)
    (Γ : Subgroup H) (Λ : Subgroup G) (hcover : Λ ⊓ φ.range ≤ Γ.map φ)
    (f : H ⧸ Γ → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (QuotientGroup.mk (k * x)) = f (QuotientGroup.mk x)) :
    ∃! F : φ.range ⧸ Λ.subgroupOf φ.range → A,
      ∀ x, F (QuotientGroup.mk (φ.rangeRestrict x)) = f (QuotientGroup.mk x) := by
  apply exists_unique_observable_reconstruction φ.rangeRestrict φ.rangeRestrict_surjective
    Γ (Λ.subgroupOf φ.range)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hcover ⟨hy, y.property⟩
    exact ⟨x, hx, Subtype.ext hxy⟩
  · intro k hk x
    apply hker k _ x
    change φ k = 1
    exact congrArg Subtype.val (show φ.rangeRestrict k = 1 from hk)

end Erdos3

end

section

namespace Erdos3

variable {H G A : Type*} [Group H] [Group G]

def CosetImage (φ : H →* G) (Λ : Subgroup G) :=
  Set.range (fun x : H => (QuotientGroup.mk (φ x) : G ⧸ Λ))

def projectToCosetImage (φ : H →* G) (Λ : Subgroup G) (x : H) : CosetImage φ Λ :=
  ⟨QuotientGroup.mk (φ x), ⟨x, rfl⟩⟩

theorem projectToCosetImage_surjective (φ : H →* G) (Λ : Subgroup G) :
    Function.Surjective (projectToCosetImage φ Λ) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

theorem factorsThrough_image_cosets (φ : H →* G) (Γ : Subgroup H) (Λ : Subgroup G)
    (hcover : Λ ⊓ φ.range ≤ Γ.map φ) (f : H → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x) :
    Function.FactorsThrough f (projectToCosetImage φ Λ) := by
  intro x y hxy
  have hmem : (φ x)⁻¹ * φ y ∈ Λ := QuotientGroup.eq.mp (congrArg Subtype.val hxy)
  have hrange : (φ x)⁻¹ * φ y ∈ φ.range := ⟨x⁻¹ * y, by simp only [map_mul, map_inv]⟩
  obtain ⟨γ, hγ, hφγ⟩ := hcover ⟨hmem, hrange⟩
  let k := y * γ⁻¹ * x⁻¹
  have hk : k ∈ φ.ker := by
    change φ k = 1
    simp only [k, map_mul, map_inv, hφγ, mul_inv_rev, inv_inv]
    group
  have hdecomp : k * (x * γ) = y := by dsimp [k]; group
  calc
    f x = f (x * γ) := (hΓ γ hγ x).symm
    _ = f (k * (x * γ)) := (hker k hk (x * γ)).symm
    _ = f y := congrArg f hdecomp

theorem exists_unique_cosetImage_reconstruction (φ : H →* G) (Γ : Subgroup H) (Λ : Subgroup G)
    (hcover : Λ ⊓ φ.range ≤ Γ.map φ) (f : H → A)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x) :
    ∃! F : CosetImage φ Λ → A, ∀ x, F (projectToCosetImage φ Λ x) = f x := by
  let π := projectToCosetImage φ Λ
  have hπ := projectToCosetImage_surjective φ Λ
  have hf := factorsThrough_image_cosets φ Γ Λ hcover f hker hΓ
  let F : CosetImage φ Λ → A := fun y => f (Function.surjInv hπ y)
  have hF (x : H) : F (π x) = f x := hf (Function.surjInv_eq hπ (π x))
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  funext y
  obtain ⟨x, rfl⟩ := hπ y
  exact (hF' x).trans (hF x).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LipschitzExtensionAlongMap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

theorem exists_real_lipschitz_extension_interval (f : X → ℝ) (S : Set X) (L : ℝ≥0)
    (hf : LipschitzOnWith L f S) (a b : ℝ) (hab : a ≤ b)
    (hbound : ∀ x ∈ S, a ≤ f x ∧ f x ≤ b) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ Set.EqOn f g S ∧ ∀ x, a ≤ g x ∧ g x ≤ b := by
  obtain ⟨g, hg, heq⟩ := hf.extend_real
  refine ⟨fun x => max a (min b (g x)), (hg.const_min b).const_max a, ?_, ?_⟩
  · intro x hx
    change f x = max a (min b (g x))
    rw [← heq hx, min_eq_right (hbound x hx).2, max_eq_right (hbound x hx).1]
  · intro x
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem exists_complex_bounded_lipschitz_extension (f : X → ℂ) (S : Set X) (L B : ℝ≥0)
    (hf : LipschitzOnWith L f S) (hbound : ∀ x ∈ S, ‖f x‖ ≤ B) :
    ∃ g : X → ℂ, LipschitzWith (2 * L) g ∧ Set.EqOn f g S ∧ ∀ x, ‖g x‖ ≤ 2 * B := by
  have hre : LipschitzOnWith L (fun x => (f x).re) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |(f x - f y).re| ≤ L * dist x y
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hf.dist_le_mul x hx y hy)
  have him : LipschitzOnWith L (fun x => (f x).im) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |(f x - f y).im| ≤ L * dist x y
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hf.dist_le_mul x hx y hy)
  obtain ⟨u, hu, heu, hub⟩ := exists_real_lipschitz_extension_interval (fun x => (f x).re) S L hre
    (-B) B (neg_le_self B.coe_nonneg) (fun x hx => abs_le.mp ((Complex.abs_re_le_norm _).trans (hbound x hx)))
  obtain ⟨v, hv, hev, hvb⟩ := exists_real_lipschitz_extension_interval (fun x => (f x).im) S L him
    (-B) B (neg_le_self B.coe_nonneg) (fun x hx => abs_le.mp ((Complex.abs_im_le_norm _).trans (hbound x hx)))
  let g : X → ℂ := fun x => ⟨u x, v x⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hu' := hu.dist_le_mul x y
    have hv' := hv.dist_le_mul x y
    rw [Real.dist_eq] at hu' hv'
    calc
      dist (g x) (g y) = ‖g x - g y‖ := dist_eq_norm _ _
      _ ≤ |(g x - g y).re| + |(g x - g y).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (L : ℝ) * dist x y + L * dist x y := add_le_add hu' hv'
      _ = ((2 * L : ℝ≥0) : ℝ) * dist x y := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
  · intro x hx
    exact Complex.ext (heu hx) (hev hx)
  · intro x
    exact (Complex.norm_le_abs_re_add_abs_im (g x)).trans
      (by have h1 := abs_le.mpr (hub x); have h2 := abs_le.mpr (hvb x); change |u x| + |v x| ≤ _; linarith)

theorem exists_complex_extension_from_subset (S : Set X) (f : S → ℂ) (L B : ℝ≥0)
    (hf : LipschitzWith L f) (hbound : ∀ x, ‖f x‖ ≤ B) :
    ∃ g : X → ℂ, LipschitzWith (2 * L) g ∧ (∀ x : S, g x = f x) ∧ ∀ x, ‖g x‖ ≤ 2 * B := by
  classical
  let F : X → ℂ := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0
  have hF (x : S) : F x = f x := by simp only [F, dite_eq_left x.property]
  have hLip : LipschitzOnWith L F S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [F, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq] using hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, heq, hb⟩ := exists_complex_bounded_lipschitz_extension F S L B hLip
    (fun x hx => (congrArg norm (hF ⟨x, hx⟩)).le.trans (hbound ⟨x, hx⟩))
  exact ⟨g, hg, fun x => (heq x.property).symm.trans (hF x), hb⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem complex_half_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖z / 2‖ ≤ 1 := by
  rw [norm_div]
  norm_num
  linarith

theorem lipschitz_complex_half {X : Type*} [PseudoMetricSpace X]
    (g : X → ℂ) (L : ℝ≥0) (hg : LipschitzWith (2 * L) g) :
    LipschitzWith L (fun x => g x / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hg.dist_le_mul x y
  rw [dist_eq_norm] at h ⊢
  rw [← sub_div, norm_div]
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat] at h
  linarith

theorem complex_prod_halves {T : Type*} [Fintype T] (g : T → ℂ) :
    (∏ t, g t) = (2 : ℂ) ^ Fintype.card T * ∏ t, g t / 2 := by
  calc
    _ = ∏ t, (2 : ℂ) * (g t / 2) := Finset.prod_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_complex_extension_along_map {X Y : Type*} [PseudoMetricSpace Y]
    (f : X → Y) (u : X → ℂ) (K B : ℝ≥0)
    (hdist : ∀ x y, dist (u x) (u y) ≤ K * dist (f x) (f y))
    (hbound : ∀ x, ‖u x‖ ≤ B) :
    ∃ g : Y → ℂ, LipschitzWith (2 * K) g ∧ (∀ x, g (f x) = u x) ∧
      ∀ y, ‖g y‖ ≤ 2 * B := by
  classical
  let S := Set.range f
  let pre (y : S) : X := Classical.choose y.property
  have hpre (y : S) : f (pre y) = y.val := Classical.choose_spec y.property
  let v (y : S) : ℂ := u (pre y)
  have hv : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [v, hpre, Subtype.dist_eq] using hdist (pre x) (pre y)
  have hvx (x : X) : v ⟨f x, ⟨x, rfl⟩⟩ = u x := by
    apply dist_le_zero.mp
    have h := hdist (pre ⟨f x, ⟨x, rfl⟩⟩) x
    simpa only [hpre, dist_self, mul_zero] using h
  obtain ⟨g, hg, hge, hgb⟩ := exists_complex_extension_from_subset S v K B hv (fun y => hbound (pre y))
  exact ⟨g, hg, fun x => (hge ⟨f x, ⟨x, rfl⟩⟩).trans (hvx x), hgb⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LipschitzLocalLifts
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [NormedAddCommGroup E]

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
theorem reconstruction_norm_le (π : X → Y) (hπ : Function.Surjective π)
    (f : X → E) (F : Y → E) (hF : ∀ x, F (π x) = f x) {B : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ B) : ∀ y, ‖F y‖ ≤ B := by
  intro y
  obtain ⟨x, rfl⟩ := hπ y
  rw [hF]
  exact hbound x

theorem lipschitz_reconstruction_of_local_lifts (π : X → Y) (hπ : Function.Surjective π)
    (f : X → E) (F : Y → E) (hF : ∀ x, F (π x) = f x)
    (L K B δ : ℝ≥0) (hδ : 0 < δ) (hf : LipschitzWith L f) (hbound : ∀ x, ‖f x‖ ≤ B)
    (hlift : ∀ y z : Y, dist y z < δ →
      ∃ x x' : X, π x = y ∧ π x' = z ∧ dist x x' ≤ K * dist y z) :
    LipschitzWith (max (L * K) (2 * B / δ)) F := by
  have hFbound := reconstruction_norm_le π hπ f F hF hbound
  have hδr : (0 : ℝ) < δ := hδ
  apply LipschitzWith.of_dist_le_mul
  intro y z
  by_cases hyz : dist y z < δ
  · obtain ⟨x, x', hx, hx', hdist⟩ := hlift y z hyz
    rw [← hx, ← hx', hF, hF]
    calc
      dist (f x) (f x') ≤ L * dist x x' := hf.dist_le_mul x x'
      _ ≤ (L : ℝ) * (K * dist (π x) (π x')) := by
        rw [hx, hx']
        exact mul_le_mul_of_nonneg_left hdist L.coe_nonneg
      _ = ((L * K : ℝ≥0) : ℝ) * dist (π x) (π x') := by simp only [NNReal.coe_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (L * K) (2 * B / δ)) dist_nonneg
  · have hdist : (δ : ℝ) ≤ dist y z := le_of_not_gt hyz
    calc
      dist (F y) (F z) ≤ ‖F y‖ + ‖F z‖ := dist_le_norm_add_norm _ _
      _ ≤ (2 : ℝ) * B := by linarith [hFbound y, hFbound z]
      _ = (2 * (B : ℝ) / δ) * δ := (div_mul_cancel₀ _ hδr.ne').symm
      _ ≤ (2 * (B : ℝ) / δ) * dist y z := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = ((2 * B / δ : ℝ≥0) : ℝ) * dist y z := by simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (L * K) (2 * B / δ)) dist_nonneg

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpanningFlagSelection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_nested_independent_spanning_sets (n : ℕ) :
    ∀ (P : Fin n → Submodule K V) (S : Set V), Antitone P →
      (∀ i, Submodule.span K (S ∩ (P i : Set V)) = P i) →
      ∃ B : Set V, B ⊆ S ∧ LinearIndepOn K id B ∧
        Submodule.span K B = Submodule.span K S ∧
        ∃ T : Fin n → Set V, Antitone T ∧ (∀ i, T i ⊆ B) ∧
          ∀ i, Submodule.span K (T i) = P i := by
  induction n with
  | zero =>
      intro P S _ _
      let h := linearIndepOn_empty K (id : V → V)
      let hsub : (∅ : Set V) ⊆ S := Set.empty_subset S
      refine ⟨h.extend hsub, h.extend_subset hsub, h.linearIndepOn_extend hsub,
        h.span_extend_eq_span hsub, Fin.elim0, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro P S hP hspan
      let S₀ := S ∩ (P 0 : Set V)
      let P' : Fin n → Submodule K V := fun i => P i.succ
      have hP' : Antitone P' := fun i j hij => hP (by simpa using hij)
      have hspan' (i : Fin n) : Submodule.span K (S₀ ∩ (P' i : Set V)) = P' i := by
        have heq : S₀ ∩ (P' i : Set V) = S ∩ (P i.succ : Set V) := by
          ext x
          constructor
          · exact fun hx => ⟨hx.1.1, hx.2⟩
          · exact fun hx => ⟨⟨hx.1, hP (Fin.zero_le i.succ) hx.2⟩, hx.2⟩
        rw [heq]
        exact hspan i.succ
      obtain ⟨B₀, hB₀, hiB₀, hspB₀, T₀, hT₀, hTB₀, hspT₀⟩ := ih P' S₀ hP' hspan'
      have hBS : B₀ ⊆ S := fun _ hx => (hB₀ hx).1
      let B := hiB₀.extend hBS
      have hB₀B : B₀ ⊆ B := hiB₀.subset_extend hBS
      let T : Fin (n + 1) → Set V := Fin.cases B₀ T₀
      refine ⟨B, hiB₀.extend_subset hBS, hiB₀.linearIndepOn_extend hBS,
        hiB₀.span_extend_eq_span hBS, T, ?_, ?_, ?_⟩
      · intro i j hij
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
        · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          · exact Set.Subset.rfl
          · exact hTB₀ j
        · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          · exact False.elim ((not_le_of_gt (Fin.succ_pos i)) hij)
          · exact hT₀ (by simpa using hij)
      · intro i
        exact Fin.cases hB₀B (fun j => (hTB₀ j).trans hB₀B) i
      · intro i
        refine Fin.cases ?_ (fun j => hspT₀ j) i
        exact hspB₀.trans (hspan 0)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedFlagBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem span_image_inl_of_basis_extension
    {P R : Submodule K V} (hRP : R ≤ P) {κ μ : Type*}
    (bP : Basis κ K P) (bV : Basis (κ ⊕ μ) K V)
    (hext : ∀ i, bV (Sum.inl i) = (bP i : V)) (s : Set κ)
    (hspan : R.comap P.subtype = Submodule.span K (bP '' s)) :
    R = Submodule.span K (bV '' (Sum.inl '' s)) := by
  have himage : P.subtype '' (bP '' s) = bV '' (Sum.inl '' s) := by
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
    _ = (Submodule.span K (bP '' s)).map P.subtype := by rw [hspan]
    _ = Submodule.span K (P.subtype '' (bP '' s)) := by rw [Submodule.map_span]
    _ = Submodule.span K (bV '' (Sum.inl '' s)) := by rw [himage]

theorem span_range_inl_complement_basis {P Q : Submodule K V} (hPQ : IsCompl P Q)
    {κ μ : Type*} (bP : Basis κ K P) (bQ : Basis μ K Q) :
    let bV := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
    P = Submodule.span K (bV '' Set.range Sum.inl) := by
  classical
  let bV := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
  apply le_antisymm
  · intro x hx
    have hxp : (⟨x, hx⟩ : P) ∈ Submodule.span K (Set.range bP) := by
      rw [bP.span_eq]
      exact Submodule.mem_top
    exact Submodule.span_induction (R := K) (s := Set.range bP)
      (p := fun y _ => (y : V) ∈ Submodule.span K (bV '' Set.range Sum.inl))
      (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        apply Submodule.subset_span
        refine ⟨Sum.inl i, ⟨i, rfl⟩, ?_⟩
        simp [bV])
      (Submodule.zero_mem _)
      (fun _ _ _ _ hy hz => Submodule.add_mem _ hy hz)
      (fun a _ _ hy => Submodule.smul_mem _ a hy) hxp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp

theorem exists_basis_with_nested_supports (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (P : Fin n → Submodule K V), Antitone P →
      ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ K V) (s : Fin n → Set κ),
        Antitone s ∧ ∀ i, P i = Submodule.span K (b '' s i) := by
  induction n with
  | zero =>
      intro V _ _ _ P _
      refine ⟨Fin (finrank K V), inferInstance, finBasis K V, Fin.elim0, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro V _ _ _ P hanti
      classical
      let P₀ : Submodule K V := P 0
      let tail : Fin n → Submodule K P₀ := fun i => (P i.succ).comap P₀.subtype
      have htail : Antitone tail := by
        intro i j hij
        apply Submodule.comap_mono
        exact hanti (by simpa using hij)
      obtain ⟨κ, instκ, bP, sP, hsP, hbP⟩ := ih tail htail
      let : Fintype κ := instκ
      obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P₀
      let bQ := finBasis K Q
      let e : (P₀ × Q) ≃ₗ[K] V := P₀.prodEquivOfIsCompl Q hPQ
      let b : Basis (κ ⊕ Fin (finrank K Q)) K V := (bP.prod bQ).map e
      let s : Fin (n + 1) → Set (κ ⊕ Fin (finrank K Q)) :=
        Fin.cases (Set.range Sum.inl) (fun j => Sum.inl '' sP j)
      refine ⟨κ ⊕ Fin (finrank K Q), inferInstance, b, s, ?_, ?_⟩
      · intro i j hij
        obtain rfl | ⟨i', rfl⟩ := i.eq_zero_or_eq_succ
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact fun _ hx => hx
          · rintro x ⟨k, _, rfl⟩
            exact Set.mem_range.mpr ⟨k, rfl⟩
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact False.elim ((not_le_of_gt (Fin.succ_pos i')) hij)
          · exact Set.image_mono (hsP (by simpa using hij))
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact span_range_inl_complement_basis hPQ bP bQ
        · apply span_image_inl_of_basis_extension
            (P := P₀) (R := P j.succ) (hanti (Fin.zero_le j.succ))
            bP b (fun k => by simp [b, e]) (sP j)
          simpa [tail, P₀] using hbP j

end Erdos3

end

section

namespace Erdos3

open Module

variable {κ : Type*} {n : ℕ}

noncomputable def nestedSupportWeight (S : Fin n → Set κ) (x : κ) : ℕ :=
  by classical exact (Finset.univ.filter fun i => x ∈ S i).card

theorem nestedSupportWeight_le (S : Fin n → Set κ) (x : κ) :
    nestedSupportWeight S x ≤ n := by
  classical
  simpa only [nestedSupportWeight, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => x ∈ S i)

theorem mem_nestedSupport_iff (S : Fin n → Set κ) (hS : Antitone S) (i : Fin n) (x : κ) :
    x ∈ S i ↔ i.val < nestedSupportWeight S x := by
  classical
  let A := Finset.univ.filter fun j => x ∈ S j
  constructor
  · intro hx
    have hle : Finset.Iic i ⊆ A := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS (Finset.mem_Iic.mp hj) hx⟩
    have hcard := Finset.card_le_card hle
    rw [Fin.card_Iic] at hcard
    exact hcard
  · intro hi
    by_contra hx
    have hle : A ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra hij
      exact hx (hS (le_of_not_gt hij) (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card hle
    rw [Fin.card_Iio] at hcard
    exact Nat.not_lt_of_ge hcard hi

theorem exists_sorted_weighted_flag_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : Fin n → Submodule K V) (hP : Antitone P) :
    ∃ (e : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ n) ∧
      ∀ i, P i = Submodule.span K (e '' {j | i.val < w j}) := by
  classical
  obtain ⟨κ, instκ, b, S, hS, hb⟩ := exists_basis_with_nested_supports n P hP
  let : Fintype κ := instκ
  let ρ : κ ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let u : Fin (finrank K V) → ℕ := fun j => nestedSupportWeight S (ρ.symm j)
  let σ := Tuple.sort u
  let e := b.reindex (ρ.trans σ.symm)
  let w : Fin (finrank K V) → ℕ := fun j => u (σ j)
  refine ⟨e, w, Tuple.monotone_sort u, fun j => nestedSupportWeight_le S _, ?_⟩
  intro i
  rw [hb i]
  congr 1
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨σ.symm (ρ k), ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, w, u, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
        (mem_nestedSupport_iff S hS i k).mp hk
    · simp [e, Basis.reindex_apply]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨ρ.symm (σ j), (mem_nestedSupport_iff S hS i _).mpr hj, ?_⟩
    simp [e, Basis.reindex_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedCutoffs
noncomputable section
namespace OAI

section

namespace Erdos3

theorem abs_div_sub_div_bound {a b u v r D M E : ℝ} (hr : 0 < r)
    (hu : r ≤ u) (hv : r ≤ v) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hab : |a - b| ≤ D) (hb : |b| ≤ M) (huv : |u - v| ≤ E) :
    |a / u - b / v| ≤ D / r + M * E / (r * r) := by
  have hu0 : 0 < u := hr.trans_le hu
  have hv0 : 0 < v := hr.trans_le hv
  have heq : a / u - b / v = (a - b) / u + b * (v - u) / (u * v) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ = |a - b| / u + |b| * |u - v| / (u * v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
    _ ≤ D / r + M * E / (r * r) :=
      add_le_add (div_le_div₀ hD hab hr hu)
        (div_le_div₀ (mul_nonneg hM hE) (mul_le_mul hb huv (abs_nonneg _) hM)
          (mul_pos hr hr) (mul_le_mul hu hv hr.le hu0.le))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal Manifold ContDiff

variable {ι X : Type*} [Fintype ι]

noncomputable def normalizedCutoffs (f : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  f i x / ∑ j, f j x

theorem cutoffCover_sum_ge_one (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (x : X) : 1 ≤ ∑ i, f i x := by
  obtain ⟨i, hi⟩ := hcover x
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)

theorem normalizedCutoffs_range (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) (x : X) :
    0 ≤ normalizedCutoffs f i x ∧ normalizedCutoffs f i x ≤ 1 := by
  have hs := cutoffCover_sum_ge_one f hpos hcover x
  refine ⟨div_nonneg (hpos i x) (by linarith), ?_⟩
  apply (div_le_one (by linarith : (0 : ℝ) < ∑ j, f j x)).mpr
  exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)

theorem sum_normalizedCutoffs (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (x : X) : ∑ i, normalizedCutoffs f i x = 1 := by
  simp only [normalizedCutoffs, ← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (cutoffCover_sum_ge_one f hpos hcover x)))

theorem tsupport_normalizedCutoffs_subset [TopologicalSpace X]
    (f : ι → X → ℝ) (i : ι) : tsupport (normalizedCutoffs f i) ⊆ tsupport (f i) := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp only [normalizedCutoffs, hzero, zero_div])

theorem lipschitz_normalizedCutoffs [PseudoMetricSpace X]
    (f : ι → X → ℝ) (K : ℝ≥0) (hLip : ∀ i, LipschitzWith K (f i))
    (hrange : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) :
    LipschitzWith ((Fintype.card ι + 1) * K) (normalizedCutoffs f i) := by
  have hpos := fun i x => (hrange i x).1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdiff (j) : |f j x - f j y| ≤ (K : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (hLip j).dist_le_mul x y
  have hsum : |(∑ j, f j x) - ∑ j, f j y| ≤ (Fintype.card ι : ℝ) * K * dist x y := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |f j x - f j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, (K : ℝ) * dist x y := Finset.sum_le_sum (fun j _ => hdiff j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h := abs_div_sub_div_bound (r := 1) (by norm_num)
    (cutoffCover_sum_ge_one f hpos hcover x) (cutoffCover_sum_ge_one f hpos hcover y)
    (by positivity) (M := 1) (by norm_num) (by positivity) (hdiff i)
    (by rw [abs_of_nonneg (hrange i y).1]; exact (hrange i y).2) hsum
  rw [Real.dist_eq]
  apply h.trans_eq
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  ring

theorem contMDiff_normalizedCutoffs_comp
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (f : ι → X → ℝ) (q : M → X)
    (hsmooth : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g => f i (q g)))
    (hpos : ∀ i x, 0 ≤ f i x) (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g => normalizedCutoffs f i (q g)) := by
  apply (hsmooth i).div₀ (ContMDiff.sum (fun j _ => hsmooth j))
  intro g
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (cutoffCover_sum_ge_one f hpos hcover (q g)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisGradedCoordinateBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def supportedSubmoduleBasis (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) : Basis S K P := by
  let c := Basis.span (b.linearIndependent.comp (fun i : S => (i : ι)) Subtype.val_injective)
  have he : Submodule.span K (Set.range (fun i : S => b i)) = P := by
    rw [hP]
    congr 1
    ext x
    simp
  exact c.map (LinearEquiv.ofEq _ _ he)

@[simp] theorem supportedSubmoduleBasis_coe (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (i : S) :
    (supportedSubmoduleBasis b P S hP i : V) = b i := by
  simp [supportedSubmoduleBasis, Basis.map_apply]

theorem supportedSubmoduleBasis_repr (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (x : P) (i : S) :
    (supportedSubmoduleBasis b P S hP).repr x i = b.repr (x : V) i := by
  classical
  let c := supportedSubmoduleBasis b P S hP
  have he : c.coord i = (b.coord i).comp P.subtype := by
    apply c.ext
    intro j
    simp [c, Basis.coord_apply, Finsupp.single_apply, Subtype.ext_iff]
  change c.coord i x = b.coord i (x : V)
  rw [he]
  rfl

theorem basis_mem_span_image_iff (b : Basis ι K V) (S : Set ι) (x : V) :
    x ∈ Submodule.span K (b '' S) ↔ ∀ i, i ∉ S → b.repr x i = 0 := by
  classical
  rw [b.mem_span_image]
  constructor
  · intro h i hi
    by_contra hne
    exact hi (h (Finsupp.mem_support_iff.mpr hne))
  · intro h i hi
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hi) (h i hnot)

end Erdos3

end

section

namespace Erdos3

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def basisCoordinateProjection (b : Basis ι K V) (S : Set ι) : V →ₗ[K] V := by
  classical
  exact
    { toFun := fun x => b.repr.symm ((b.repr x).filter (· ∈ S))
      map_add' := fun x y => by simp only [map_add, Finsupp.filter_add]
      map_smul' := fun c x => by simp only [map_smul, Finsupp.filter_smul, RingHom.id_apply] }

theorem basisCoordinateProjection_repr (b : Basis ι K V) (S : Set ι)
    [DecidablePred (· ∈ S)] (x : V) (i : ι) :
    b.repr (basisCoordinateProjection b S x) i = if i ∈ S then b.repr x i else 0 := by
  classical
  by_cases hi : i ∈ S <;>
    simp [basisCoordinateProjection, hi]

theorem basisCoordinateProjection_mem_span (b : Basis ι K V) (S : Set ι) (x : V) :
    basisCoordinateProjection b S x ∈ Submodule.span K (b '' S) := by
  classical
  apply (basis_mem_span_image_iff b S _).mpr
  intro i hi
  simp only [basisCoordinateProjection_repr, hi, ↓reduceIte]

theorem basisCoordinateProjection_eq_self (b : Basis ι K V) (S : Set ι) (x : V)
    (hx : x ∈ Submodule.span K (b '' S)) : basisCoordinateProjection b S x = x := by
  classical
  apply b.repr.injective
  ext i
  rw [basisCoordinateProjection_repr]
  split_ifs with hi
  · rfl
  · exact ((basis_mem_span_image_iff b S x).mp hx i hi).symm

theorem basisCoordinateProjection_basis (b : Basis ι K V) (S : Set ι)
    [DecidablePred (· ∈ S)] (i : ι) :
    basisCoordinateProjection b S (b i) = if i ∈ S then b i else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    exact basisCoordinateProjection_eq_self b S (b i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · apply b.repr.injective
    ext j
    classical
    by_cases hj : j ∈ S <;> by_cases hij : i = j <;>
      simp_all [basisCoordinateProjection_repr]

theorem basisCoordinateProjection_idempotent (b : Basis ι K V) (S : Set ι) (x : V) :
    basisCoordinateProjection b S (basisCoordinateProjection b S x) = basisCoordinateProjection b S x :=
  basisCoordinateProjection_eq_self b S _ (basisCoordinateProjection_mem_span b S x)

theorem basisCoordinateProjection_eq_zero_iff (b : Basis ι K V) (S : Set ι) (x : V) :
    basisCoordinateProjection b S x = 0 ↔ x ∈ Submodule.span K (b '' Sᶜ) := by
  classical
  rw [basis_mem_span_image_iff]
  constructor
  · intro hx i hi
    have hiS : i ∈ S := by simpa only [Set.mem_compl_iff, not_not] using hi
    have h := congrArg (fun v => b.repr v i) hx
    simpa only [basisCoordinateProjection_repr, hiS, ↓reduceIte, map_zero, Finsupp.zero_apply] using h
  · intro hx
    apply b.repr.injective
    ext i
    simp only [basisCoordinateProjection_repr, map_zero, Finsupp.zero_apply]
    split_ifs with hi
    · exact hx i (by simpa only [Set.mem_compl_iff, not_not] using hi)
    · rfl

theorem sub_basisCoordinateProjection_mem (b : Basis ι K V) (S : Set ι) (x : V) :
    x - basisCoordinateProjection b S x ∈ Submodule.span K (b '' Sᶜ) := by
  apply (basisCoordinateProjection_eq_zero_iff b S _).mp
  rw [map_sub, basisCoordinateProjection_idempotent, sub_self]

theorem basisCoordinateProjection_eq_iff (b : Basis ι K V) (S : Set ι) (x y : V) :
    basisCoordinateProjection b S x = basisCoordinateProjection b S y ↔
      x - y ∈ Submodule.span K (b '' Sᶜ) := by
  rw [← basisCoordinateProjection_eq_zero_iff, map_sub, sub_eq_zero]

end Erdos3

end

section

namespace Erdos3

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basis_isCompl_span_compl (b : Basis ι K V) (S : Set ι) :
    IsCompl (Submodule.span K (b '' S)) (Submodule.span K (b '' Sᶜ)) := by
  apply b.linearIndependent.isCompl_span_image
  · exact b.span_eq
  · exact isCompl_compl

noncomputable def supportedQuotientBasis (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) : Basis {i // i ∉ S} K (V ⧸ P) :=
  (supportedSubmoduleBasis b (Submodule.span K (b '' Sᶜ)) Sᶜ rfl).map
    (P.quotientEquivOfIsCompl (Submodule.span K (b '' Sᶜ))
      (by rw [hP]; exact basis_isCompl_span_compl b S)).symm

@[simp] theorem supportedQuotientBasis_apply (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (i : {i // i ∉ S}) :
    supportedQuotientBasis b P S hP i = P.mkQ (b i) := by
  change P.mkQ ((supportedSubmoduleBasis b (Submodule.span K (b '' Sᶜ)) Sᶜ rfl) i : V) = _
  exact congrArg P.mkQ (supportedSubmoduleBasis_coe b (Submodule.span K (b '' Sᶜ)) Sᶜ rfl i)

theorem supportedQuotientBasis_repr_mk (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (x : V) (i : {i // i ∉ S}) :
    (supportedQuotientBasis b P S hP).repr (P.mkQ x) i = b.repr x i := by
  classical
  have hker : P ≤ LinearMap.ker (b.coord i) := by
    intro y hy
    rw [hP, basis_mem_span_image_iff] at hy
    exact hy i i.property
  let f := P.liftQ (b.coord i) hker
  have hf : (supportedQuotientBasis b P S hP).coord i = f := by
    apply (supportedQuotientBasis b P S hP).ext
    intro j
    change (supportedQuotientBasis b P S hP).repr (supportedQuotientBasis b P S hP j) i = _
    rw [Basis.repr_self]
    simp [f, Basis.coord_apply, Finsupp.single_apply, Subtype.ext_iff]
  change (supportedQuotientBasis b P S hP).coord i (P.mkQ x) = _
  rw [hf]
  rfl

theorem supportedQuotientBasis_map_span (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (T : Set ι) :
    (Submodule.span K (b '' T)).map P.mkQ = Submodule.span K
      (supportedQuotientBasis b P S hP '' {i : {i // i ∉ S} | (i : ι) ∈ T}) := by
  rw [Submodule.map_span, Set.image_image]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases hs : i ∈ S
    · have hz : P.mkQ (b i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (by
        rw [hP]
        exact Submodule.subset_span ⟨i, hs, rfl⟩)
      change P.mkQ (b i) ∈ _
      rw [hz]
      exact Submodule.zero_mem _
    · have h := Submodule.subset_span (R := K)
        (show supportedQuotientBasis b P S hP ⟨i, hs⟩ ∈
          supportedQuotientBasis b P S hP '' {j : {i // i ∉ S} | (j : ι) ∈ T} from
            ⟨⟨i, hs⟩, hi, rfl⟩)
      simpa only [supportedQuotientBasis_apply] using h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [supportedQuotientBasis_apply]
    exact Submodule.subset_span ⟨i.val, hi, rfl⟩

end Erdos3

end

section

namespace Erdos3

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def basisGradeProjection (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) : V →ₗ[K] V :=
  basisCoordinateProjection b {i | w i = j}

noncomputable def basisBelowProjection (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) : V →ₗ[K] V :=
  basisCoordinateProjection b {i | w i < j}

@[simp] theorem basisGradeProjection_repr (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) (x : V) (i : ι) :
    b.repr (basisGradeProjection b w j x) i = if w i = j then b.repr x i else 0 :=
  basisCoordinateProjection_repr b {i | w i = j} x i

@[simp] theorem basisBelowProjection_repr (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) (x : V) (i : ι) :
    b.repr (basisBelowProjection b w j x) i = if w i < j then b.repr x i else 0 :=
  basisCoordinateProjection_repr b {i | w i < j} x i

theorem basisBelowProjection_eq_sum_grades (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) (x : V) :
    basisBelowProjection b w j x = ∑ k ∈ Finset.range j, basisGradeProjection b w k x := by
  apply b.repr.injective
  ext i
  simp [basisBelowProjection_repr, basisGradeProjection_repr]

def BasisGradedSubmodule (b : Basis ι K V) (w : ι → ℕ) (U : Submodule K V) : Prop :=
  ∀ j x, x ∈ U → basisGradeProjection b w j x ∈ U

theorem BasisGradedSubmodule.below_mem (b : Basis ι K V) (w : ι → ℕ) (U : Submodule K V)
    (hU : BasisGradedSubmodule b w U) (j : ℕ) (x : V) (hx : x ∈ U) :
    basisBelowProjection b w j x ∈ U := by
  rw [basisBelowProjection_eq_sum_grades]
  exact Submodule.sum_mem U (fun k _ => hU k x hx)

theorem sub_basisBelowProjection_mem (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) (x : V) :
    x - basisBelowProjection b w j x ∈ Submodule.span K (b '' {i | j ≤ w i}) := by
  simpa only [basisBelowProjection, Set.compl_ofPred, not_lt] using
    sub_basisCoordinateProjection_mem b {i | w i < j} x

theorem basisBelowProjection_eq_iff (b : Basis ι K V) (w : ι → ℕ) (j : ℕ) (x y : V) :
    basisBelowProjection b w j x = basisBelowProjection b w j y ↔
      x - y ∈ Submodule.span K (b '' {i | j ≤ w i}) := by
  simpa only [basisBelowProjection, Set.compl_ofPred, not_lt] using
    basisCoordinateProjection_eq_iff b {i | w i < j} x y

theorem BasisGradedSubmodule.below_mem_of_mem_sup (b : Basis ι K V) (w : ι → ℕ) (U : Submodule K V)
    (hU : BasisGradedSubmodule b w U) (j : ℕ) (x : V)
    (hx : x ∈ U ⊔ Submodule.span K (b '' {i | j ≤ w i})) :
    basisBelowProjection b w j x ∈ U := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have hzero : basisBelowProjection b w j v = 0 := by
    have h := (basisBelowProjection_eq_iff b w j v 0).mpr (by simpa only [sub_zero] using hv)
    simpa only [map_zero] using h
  rw [map_add, hzero, add_zero]
  exact hU.below_mem b w U j u hu

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem basisGradeProjection_pi_apply (w : σ → ℕ) (j : ℕ)
    (x : σ → ℚ) (i : σ) :
    basisGradeProjection (Pi.basisFun ℚ σ) w j x i =
      if w i = j then x i else 0 := by
  simpa only [Pi.basisFun_repr] using
    basisGradeProjection_repr (Pi.basisFun ℚ σ) w j x i

theorem sum_basisGradeProjection_pi (w : σ → ℕ) (x : σ → ℚ) :
    ∑ j ∈ Finset.univ.image w, basisGradeProjection (Pi.basisFun ℚ σ) w j x = x := by
  classical
  funext i
  simp only [Finset.sum_apply, basisGradeProjection_pi_apply]
  simp

theorem basisGraded_homogeneous_span (w : σ → ℕ) (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K) :
    ⊤ ≤ Submodule.span ℚ {x : K | ∃ j ∈ Set.range w,
      ∀ i, j ≠ w i → x.val i = 0} := by
  classical
  intro x _
  let y (j : ℕ) : K := ⟨basisGradeProjection (Pi.basisFun ℚ σ) w j x.val,
    hK j x.val x.property⟩
  have hsum : ∑ j ∈ Finset.univ.image w, y j = x := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using sum_basisGradeProjection_pi w x.val
  rw [← hsum]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.subset_span
  refine ⟨j, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, rfl⟩
  · intro i hi
    exact (basisGradeProjection_pi_apply w j x.val i).trans (ite_eq_right (Ne.symm hi))

theorem exists_basisGraded_coordinate_basis (w : σ → ℕ)
    (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (b : Basis (Fin n) ℚ K),
      (∀ j, v j ∈ Set.range w) ∧
      ∀ j i, v j ≠ w i → (b j).val i = 0 := by
  classical
  let S : Set K := {x | ∃ j ∈ Set.range w, ∀ i, j ≠ w i → x.val i = 0}
  have hspan : ⊤ ≤ Submodule.span ℚ S := basisGraded_homogeneous_span w K hK
  let B := Basis.ofSpan hspan
  let := FiniteDimensional.fintypeBasisIndex B
  let b := B.reindex (Fintype.equivFin _)
  have hb : ∀ j, b j ∈ S := by
    intro j
    dsimp only [b]
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hspan ⟨_, rfl⟩
  choose v hv hcoord using hb
  exact ⟨_, v, b, hv, hcoord⟩

theorem exists_basisGraded_coordinate_basis_bounded (w : σ → ℕ)
    (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K)
    {d : ℕ} (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (b : Basis (Fin n) ℚ K),
      (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      ∀ j i, v j ≠ w i → (b j).val i = 0 := by
  obtain ⟨n, v, b, hv, hcoord⟩ := exists_basisGraded_coordinate_basis w K hK
  refine ⟨n, v, b, ?_, ?_, hcoord⟩
  · intro j
    obtain ⟨i, hi⟩ := hv j
    simpa only [← hi] using hw i
  · intro j
    obtain ⟨i, hi⟩ := hv j
    simpa only [← hi] using hwd i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CircleFejerKernel
noncomputable section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

def fejerPairFrequency {N : ℕ} (p : Fin N × Fin N) : ℤ :=
  (p.1.val : ℤ) - p.2.val

def fejerFrequencies (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.univ : Finset (Fin N × Fin N)).image fejerPairFrequency

def fejerCoefficient (N : ℕ) (h : ℤ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Fin N × Fin N =>
    fejerPairFrequency p = h).card : ℝ) / N

def fejerPolynomial (N : ℕ) (x : Circle) : ℝ :=
  (∑ h ∈ fejerFrequencies N,
    (fejerCoefficient N h : ℂ) * character (h • x)).re

private lemma fejer_grouped (N : ℕ) (x : Circle) :
    ∑ h ∈ fejerFrequencies N,
        (∑ p ∈ (Finset.univ.filter fun p : Fin N × Fin N =>
          fejerPairFrequency p = h), character (fejerPairFrequency p • x)) =
      ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) := by
  classical
  rw [Finset.sum_fiberwise_eq_sum_filter]
  rw [Finset.filter_eq_self.2]
  intro p hp
  simp only [fejerFrequencies, Finset.mem_image]
  exact ⟨p, Finset.mem_univ _, rfl⟩

private lemma fejer_pair_sum_eq (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) =
      (∑ j : Fin N, character ((j.val : ℤ) • x)) *
        (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) := by
  calc
    _ = ∑ j : Fin N, ∑ k : Fin N,
        character (fejerPairFrequency (j, k) • x) := by
      exact Fintype.sum_prod_type (γ := ℂ)
        (fun p : Fin N × Fin N => character (fejerPairFrequency p • x))
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← character_add]
      congr 2
      simp only [fejerPairFrequency, sub_eq_add_neg, add_smul]

private lemma fejer_neg_sum_eq_conj (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
      star (∑ k : Fin N, character ((k.val : ℤ) • x)) := by
  change (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
    (starRingEnd ℂ) (∑ k : Fin N, character ((k.val : ℤ) • x))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change AddCircle.toCircle ((-(k.val : ℤ)) • x) =
    (starRingEnd ℂ) (AddCircle.toCircle ((k.val : ℤ) • x))
  rw [neg_smul, AddCircle.toCircle_neg]
  exact _root_.Circle.coe_inv_eq_conj _

private lemma fejer_fin_sum_eq_geo (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((k.val : ℤ) • x)) =
      geometricCharacterSum N x := by
  rw [geometricCharacterSum_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro k hk
  rw [natCast_zsmul]

private lemma fejer_pair_sum_eq_norm_sq (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) =
      (‖geometricCharacterSum N x‖ ^ 2 : ℝ) := by
  rw [fejer_pair_sum_eq, fejer_neg_sum_eq_conj, fejer_fin_sum_eq_geo]
  change geometricCharacterSum N x *
    (starRingEnd ℂ) (geometricCharacterSum N x) = _
  rw [Complex.mul_conj]
  norm_cast
  exact Complex.sq_norm _ |>.symm

lemma complex_fejerPolynomial_eq (N : ℕ) (x : Circle) :
    ∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x) =
      ((‖geometricCharacterSum N x‖ ^ 2 / N : ℝ) : ℂ) := by
  classical
  rw [Complex.ofReal_div]
  push_cast
  have hpair := fejer_pair_sum_eq_norm_sq N x
  rw [← Complex.ofReal_pow, ← hpair, ← fejer_grouped N x, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [fejerCoefficient, Complex.ofReal_div]
  push_cast
  rw [div_mul_eq_mul_div]
  congr 1
  calc
    (#{p : Fin N × Fin N | fejerPairFrequency p = h} : ℂ) *
        character (h • x) =
        ∑ p with fejerPairFrequency p = h, character (h • x) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p with fejerPairFrequency p = h,
        character (fejerPairFrequency p • x) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]

lemma fejerPolynomial_eq (N : ℕ) (x : Circle) :
    fejerPolynomial N x = ‖geometricCharacterSum N x‖ ^ 2 / N := by
  have h := congrArg Complex.re (complex_fejerPolynomial_eq N x)
  simpa only [fejerPolynomial, Complex.ofReal_re] using h

lemma fejerPolynomial_nonneg (N : ℕ) (x : Circle) :
    0 ≤ fejerPolynomial N x := by
  rw [fejerPolynomial_eq]
  positivity

lemma fejerPolynomial_le_of_distance {N : ℕ} (hN : 0 < N)
    {η : ℝ} (hη : 0 < η) {x : Circle} (hx : η ≤ integerDistance x) :
    fejerPolynomial N x ≤ 1 / (4 * N * η ^ 2) := by
  rw [fejerPolynomial_eq]
  have hgeom :=
    two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one N x
  have hnorm := norm_nonneg (geometricCharacterSum N x)
  have hdist := integerDistance_nonneg x
  have hbound : 2 * η * ‖geometricCharacterSum N x‖ ≤ 1 := by nlinarith
  have hsquare : 4 * η ^ 2 * ‖geometricCharacterSum N x‖ ^ 2 ≤ 1 := by
    have hs := mul_self_le_mul_self (mul_nonneg (by positivity) hnorm) hbound
    nlinarith
  have hn2 : ‖geometricCharacterSum N x‖ ^ 2 ≤ 1 / (4 * η ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * η ^ 2)]
    nlinarith
  calc
    ‖geometricCharacterSum N x‖ ^ 2 / (N : ℝ) ≤
        (1 / (4 * η ^ 2)) / N := by gcongr
    _ = 1 / (4 * N * η ^ 2) := by field_simp

private lemma integral_character (h : ℤ) :
    ∫ x : Circle, character (h • x) ∂circleHaar = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp
  · simp only [hh, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := circleHaar)
      (fourier_add_half_inv_index hh (by norm_num))

lemma integral_fejerPolynomial {N : ℕ} (hN : 0 < N) :
    ∫ x : Circle, fejerPolynomial N x ∂circleHaar = 1 := by
  simp_rw [fejerPolynomial]
  have hterm : ∀ h ∈ fejerFrequencies N,
      Integrable (fun x : Circle =>
        (fejerCoefficient N h : ℂ) * character (h • x)) circleHaar := by
    intro h hh
    apply Integrable.const_mul
    apply Integrable.of_bound (fourier h).continuous.aestronglyMeasurable 1
    exact ae_of_all _ fun x => (norm_character (h • x)).le
  have hint : Integrable (fun x : Circle =>
      ∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x)) circleHaar := by
    have hi := integrable_finsetSum' (fejerFrequencies N) hterm
    have heq : (∑ h ∈ fejerFrequencies N,
        fun x : Circle => (fejerCoefficient N h : ℂ) * character (h • x)) =
        fun x : Circle => ∑ h ∈ fejerFrequencies N,
          (fejerCoefficient N h : ℂ) * character (h • x) := by
      funext x
      exact Finset.sum_apply x (fejerFrequencies N) _
    rw [← heq]
    exact hi
  calc
    (∫ x : Circle, (∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x)).re ∂circleHaar) =
        (∫ x : Circle, ∑ h ∈ fejerFrequencies N,
          (fejerCoefficient N h : ℂ) * character (h • x) ∂circleHaar).re :=
      integral_re hint
    _ = 1 := by
      rw [integral_finsetSum (fejerFrequencies N) hterm]
      simp_rw [integral_const_mul, integral_character]
      rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left rfl, mul_one]
        unfold fejerCoefficient fejerPairFrequency
        have hdiag : (Finset.univ.filter fun p : Fin N × Fin N =>
            (p.1.val : ℤ) - p.2.val = 0).card = N := by
          rw [show (Finset.univ.filter fun p : Fin N × Fin N =>
              (p.1.val : ℤ) - p.2.val = 0) =
              Finset.univ.image (fun j : Fin N => (j, j)) by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]
            constructor
            · intro hp
              have : p.1 = p.2 := by
                apply Fin.ext
                omega
              exact ⟨p.1, by ext <;> simp [this]⟩
            · rintro ⟨j, -, rfl⟩
              simp]
          calc
            (Finset.univ.image (fun j : Fin N => (j, j))).card =
                (Finset.univ : Finset (Fin N)).card :=
              Finset.card_image_of_injective _ fun i j h => by
                simpa using congrArg Prod.fst h
            _ = N := by simp
        rw [hdiag, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
        norm_num
      · intro h hh hne
        rw [ite_eq_right hne, mul_zero]
      · intro hz
        exfalso
        apply hz
        unfold fejerFrequencies
        apply Finset.mem_image.2
        exact ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _,
          by simp [fejerPairFrequency]⟩

private lemma fejer_fiber_card_le (N : ℕ) (h : ℤ) :
    (Finset.univ.filter fun p : Fin N × Fin N =>
      fejerPairFrequency p = h).card ≤ N := by
  let s := Finset.univ.filter fun p : Fin N × Fin N => fejerPairFrequency p = h
  calc
    s.card ≤ (Finset.univ : Finset (Fin N)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_univ _
      · intro p hp q hq hpq
        apply Prod.ext hpq
        apply Fin.ext
        have hpf := (Finset.mem_filter.mp hp).2
        have hqf := (Finset.mem_filter.mp hq).2
        unfold fejerPairFrequency at hpf hqf
        omega
    _ = N := by simp

lemma fejerCoefficient_nonneg (N : ℕ) (h : ℤ) :
    0 ≤ fejerCoefficient N h := by
  unfold fejerCoefficient
  positivity

lemma fejerCoefficient_le_one {N : ℕ} (hN : 0 < N) (h : ℤ) :
    fejerCoefficient N h ≤ 1 := by
  unfold fejerCoefficient
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact_mod_cast fejer_fiber_card_le N h

lemma continuous_fejerPolynomial (N : ℕ) : Continuous (fejerPolynomial N) := by
  rw [show fejerPolynomial N = fun x =>
      ‖geometricCharacterSum N x‖ ^ 2 / N by
    funext x
    exact fejerPolynomial_eq N x]
  apply Continuous.div_const
  apply Continuous.pow
  apply Continuous.norm
  unfold geometricCharacterSum
  apply continuous_finsetSum
  intro n hn
  unfold character
  exact continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_nsmul n))

lemma norm_geometricCharacterSum_le_card (N : ℕ) (x : Circle) :
    ‖geometricCharacterSum N x‖ ≤ N := by
  unfold geometricCharacterSum
  calc
    ‖∑ n ∈ range N, character (n • x)‖ ≤
        ∑ n ∈ range N, ‖character (n • x)‖ := norm_sum_le _ _
    _ = N := by simp

lemma fejerPolynomial_le_card (N : ℕ) (x : Circle) :
    fejerPolynomial N x ≤ N := by
  rw [fejerPolynomial_eq]
  by_cases hN : N = 0
  · simp [hN]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
    have h := norm_geometricCharacterSum_le_card N x
    simpa [pow_two] using mul_self_le_mul_self (norm_nonneg _) h

lemma integrable_fejerPolynomial_comp_sub (N : ℕ) (x : Circle) :
    Integrable (fun y : Circle => fejerPolynomial N (x - y)) circleHaar := by
  apply Integrable.of_bound
    ((continuous_fejerPolynomial N).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable N
  exact ae_of_all _ fun y => by
    change |fejerPolynomial N (x - y)| ≤ (N : ℝ)
    rw [abs_of_nonneg (fejerPolynomial_nonneg N _)]
    exact fejerPolynomial_le_card N _

lemma fejerPolynomial_neg (N : ℕ) (x : Circle) :
    fejerPolynomial N (-x) = fejerPolynomial N x := by
  rw [fejerPolynomial_eq, fejerPolynomial_eq]
  congr 2
  unfold geometricCharacterSum
  calc
    ‖∑ n ∈ range N, character (n • -x)‖ =
        ‖star (∑ n ∈ range N, character (n • x))‖ := by
      congr 1
      change _ = (starRingEnd ℂ) _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [smul_neg, character_neg]
      rfl
    _ = _ := Complex.norm_conj _

lemma integral_fejerPolynomial_comp_sub {N : ℕ} (hN : 0 < N) (x : Circle) :
    ∫ y : Circle, fejerPolynomial N (x - y) ∂circleHaar = 1 := by
  calc
    ∫ y : Circle, fejerPolynomial N (x - y) ∂circleHaar =
        ∫ y : Circle, fejerPolynomial N (y-x) ∂circleHaar := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [show x-y = -(y-x) by abel, fejerPolynomial_neg]
    _ = ∫ y : Circle, fejerPolynomial N y ∂circleHaar := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (fejerPolynomial N) (-x)
    _ = 1 := integral_fejerPolynomial hN

end
end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CircleFejerAverage
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped BigOperators

theorem abs_lt_of_mem_fejerFrequencies {N : ℕ} {h : ℤ} (hh : h ∈ fejerFrequencies N) :
    |h| < (N : ℤ) := by
  classical
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hh
  unfold fejerPairFrequency
  rw [abs_lt]
  constructor <;> omega

theorem card_fejerFrequencies_le (N : ℕ) : (fejerFrequencies N).card ≤ N ^ 2 := by
  classical
  exact (Finset.card_image_le).trans_eq (by simp [pow_two])

theorem circle_integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Circle → E} (hf : Continuous f) : Integrable f circleHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def fejerFirstMoment (N : ℕ) : ℝ :=
  ∫ x : Circle, ‖x‖ * fejerPolynomial N x ∂circleHaar

theorem fejerFirstMoment_nonneg (N : ℕ) : 0 ≤ fejerFirstMoment N :=
  integral_nonneg (fun x => mul_nonneg (norm_nonneg x) (fejerPolynomial_nonneg N x))

theorem fejerFirstMoment_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    fejerFirstMoment N ≤ η + 1 / (8 * N * η ^ 2) := by
  have hpoint (x : Circle) : ‖x‖ * fejerPolynomial N x ≤
      η * fejerPolynomial N x + 1 / (8 * N * η ^ 2) := by
    by_cases hx : ‖x‖ < η
    · have h := mul_le_mul_of_nonneg_right hx.le (fejerPolynomial_nonneg N x)
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have htail := fejerPolynomial_le_of_distance hN hη (le_of_not_gt hx)
      have hnorm : ‖x‖ ≤ 1 / 2 := integerDistance_le_half x
      have hprod := mul_le_mul hnorm htail (fejerPolynomial_nonneg N x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (1 / 2 : ℝ) * (1 / (4 * N * η ^ 2)) = 1 / (8 * N * η ^ 2) := by ring
      rw [heq] at hprod
      exact hprod.trans (le_add_of_nonneg_left (mul_nonneg hη.le (fejerPolynomial_nonneg N x)))
  have hi : Integrable (fun x : Circle => ‖x‖ * fejerPolynomial N x) circleHaar :=
    circle_integrable_of_continuous (continuous_norm.mul (continuous_fejerPolynomial N))
  have hj : Integrable (fun x : Circle => η * fejerPolynomial N x + 1 / (8 * N * η ^ 2)) circleHaar :=
    circle_integrable_of_continuous ((continuous_const.mul (continuous_fejerPolynomial N)).add continuous_const)
  calc
    fejerFirstMoment N ≤ ∫ x : Circle,
        η * fejerPolynomial N x + 1 / (8 * N * η ^ 2) ∂circleHaar := integral_mono hi hj hpoint
    _ = η + 1 / (8 * N * η ^ 2) := by
      have hk : Integrable (fun x : Circle => η * fejerPolynomial N x) circleHaar :=
        circle_integrable_of_continuous (continuous_const.mul (continuous_fejerPolynomial N))
      rw [integral_add hk (integrable_const _),
        integral_const_mul, integral_fejerPolynomial hN]
      simp

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def fejerAverage (N : ℕ) (f : Circle → E) : E :=
  ∫ t : Circle, fejerPolynomial N t • f t ∂circleHaar

theorem fejerAverage_const {N : ℕ} (hN : 0 < N) (c : E) :
    fejerAverage N (fun _ => c) = c := by
  rw [fejerAverage, integral_smul_const, integral_fejerPolynomial hN, one_smul]

theorem fejerAverage_sub_const {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) (c : E) :
    fejerAverage N f - c = fejerAverage N (fun t => f t - c) := by
  unfold fejerAverage
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => fejerPolynomial N t • f t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hf)
  have hc : Integrable (fun t : Circle => fejerPolynomial N t • c) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul continuous_const)
  rw [integral_sub hi hc,
    integral_smul_const, integral_fejerPolynomial hN, one_smul]

theorem norm_fejerAverage_sub_le {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L : ℝ} (_hL : 0 ≤ L)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖fejerAverage N f - f 0‖ ≤ L * fejerFirstMoment N := by
  rw [fejerAverage_sub_const hN hf (f 0)]
  calc
    ‖fejerAverage N (fun t => f t - f 0)‖ ≤
        ∫ t : Circle, ‖fejerPolynomial N t • (f t - f 0)‖ ∂circleHaar :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : Circle, L * (‖t‖ * fejerPolynomial N t) ∂circleHaar := by
      apply integral_mono
      · exact circle_integrable_of_continuous
          (((continuous_fejerPolynomial N).smul (hf.sub continuous_const)).norm)
      · exact circle_integrable_of_continuous
          (continuous_const.mul (continuous_norm.mul (continuous_fejerPolynomial N)))
      · intro t
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerPolynomial_nonneg N t)]
        nlinarith [mul_le_mul_of_nonneg_left (hbound t) (fejerPolynomial_nonneg N t)]
    _ = L * fejerFirstMoment N := integral_const_mul L _

theorem norm_fejerAverage_sub_le_explicit {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖fejerAverage N f - f 0‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) :=
  (norm_fejerAverage_sub_le hN hf hL hbound).trans
    (mul_le_mul_of_nonneg_left (fejerFirstMoment_le hN hη) hL)

end Erdos3.CircleFourier

end

end OAI
end

