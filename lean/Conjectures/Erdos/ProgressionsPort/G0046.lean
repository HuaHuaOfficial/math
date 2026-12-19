import Conjectures.Erdos.ProgressionsPort.G0042
import Conjectures.Erdos.ProgressionsPort.G0043

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.FreeNilpotentSourceBounds
noncomputable section
namespace OAI

section

namespace Erdos3

variable (X : Type*) (s : ℕ)

noncomputable def freeLieBoundedCoordinates : FreeLieAlgebra ℚ X →ₗ[ℚ] (BoundedFreeWord X s → ℚ) where
  toFun p w := (freeLieWordExpansion p).coeff w.val
  map_add' p q := by ext w; simp
  map_smul' c p := by ext w; simp

theorem freeLieBoundedCoordinates_eq_zero_iff (p : FreeLieAlgebra ℚ X) :
    freeLieBoundedCoordinates X s p = 0 ↔
      p ∈ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s := by
  rw [freeLie_lowerCentralSeries_iff_low_coeff_zero]
  constructor
  · intro hp w hw
    exact congrFun hp ⟨w, hw⟩
  · intro hp
    ext w
    exact hp w.val w.property

namespace FreeNilpotentLieAlgebra

noncomputable def coordinates : FreeNilpotentLieAlgebra X s →ₗ[ℚ] (BoundedFreeWord X s → ℚ) :=
  (LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s).toSubmodule.liftQ
    (freeLieBoundedCoordinates X s)
    (fun p hp => (freeLieBoundedCoordinates_eq_zero_iff X s p).mpr hp)

theorem coordinates_mk (p : FreeLieAlgebra ℚ X) :
    coordinates X s (mk X s p) = freeLieBoundedCoordinates X s p := rfl

theorem coordinates_injective : Function.Injective (coordinates X s) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := mk_surjective X s x
  obtain ⟨b, rfl⟩ := mk_surjective X s y
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (mk_eq_zero X s (a - b)).mpr
  apply (freeLieBoundedCoordinates_eq_zero_iff X s (a - b)).mp
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

instance finite [Fintype X] : Module.Finite ℚ (FreeNilpotentLieAlgebra X s) :=
  Module.Finite.of_injective (coordinates X s) (coordinates_injective X s)

theorem finrank_le [Fintype X] :
    Module.finrank ℚ (FreeNilpotentLieAlgebra X s) ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  have h := LinearMap.finrank_le_finrank_of_injective (coordinates_injective X s)
  calc
    _ ≤ Module.finrank ℚ (BoundedFreeWord X s → ℚ) := h
    _ = Fintype.card (BoundedFreeWord X s) := by simp
    _ ≤ _ := boundedFreeWord_card_le

end FreeNilpotentLieAlgebra

end Erdos3

end

section

namespace Erdos3

theorem wordTruncation_lie {X : Type*} (s : ℕ) (p q : WordPolynomial X) :
    wordTruncation s ⁅p, q⁆ = wordTruncation s ⁅wordTruncation s p, wordTruncation s q⁆ := by
  simp only [wordPolynomial_lie, map_sub]
  exact congrArg₂ (· - ·) (wordTruncation_mul s p q) (wordTruncation_mul s q p)

namespace FreeNilpotentLieAlgebra

variable (X : Type*) (s : ℕ)

noncomputable def expansion : FreeNilpotentLieAlgebra X s →ₗ[ℚ] WordPolynomial X :=
  (LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s).toSubmodule.liftQ
    ((wordTruncation s).comp freeLieWordExpansion.toLinearMap)
    (fun p hp => (wordTruncation_eq_zero_iff s _).mpr
      ((freeLie_lowerCentralSeries_iff_low_coeff_zero s p).mp hp))

theorem expansion_mk (p : FreeLieAlgebra ℚ X) :
    expansion X s (mk X s p) = wordTruncation s (freeLieWordExpansion p) := rfl

theorem expansion_coeff (x : FreeNilpotentLieAlgebra X s) (w : BoundedFreeWord X s) :
    (expansion X s x).coeff w.val = coordinates X s x w := by
  obtain ⟨p, rfl⟩ := mk_surjective X s x
  rw [expansion_mk, wordTruncation_coeff, ite_eq_left w.property]
  rfl

theorem expansion_injective : Function.Injective (expansion X s) := by
  intro x y hxy
  apply coordinates_injective X s
  funext w
  rw [← expansion_coeff, ← expansion_coeff, hxy]

theorem expansion_truncated (x : FreeNilpotentLieAlgebra X s) :
    wordTruncation s (expansion X s x) = expansion X s x := by
  obtain ⟨p, rfl⟩ := mk_surjective X s x
  exact wordTruncation_idempotent s _

theorem expansion_lie (x y : FreeNilpotentLieAlgebra X s) :
    expansion X s ⁅x, y⁆ = wordTruncation s ⁅expansion X s x, expansion X s y⁆ := by
  obtain ⟨a, rfl⟩ := mk_surjective X s x
  obtain ⟨b, rfl⟩ := mk_surjective X s y
  rw [← LieHom.map_lie, expansion_mk, LieHom.map_lie, expansion_mk, expansion_mk]
  exact wordTruncation_lie s _ _

theorem expansion_of (hs : 1 ≤ s) (x : X) :
    expansion X s (of X s x) = MonoidAlgebra.single (FreeSemigroup.of x) 1 := by
  rw [of, expansion_mk, freeLieWordExpansion_of, wordTruncation_single]
  exact ite_eq_left hs

end FreeNilpotentLieAlgebra

end Erdos3

end

section

namespace Erdos3.FreeNilpotentLieAlgebra

variable (X : Type*) (s : ℕ)

theorem mk_tree_eq_zero_of_length_gt (a : FreeMagma X) (ha : s < a.length) :
    mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) a) = 0 := by
  apply (mk_eq_zero X s _).mpr
  apply (freeLie_lowerCentralSeries_iff_low_coeff_zero s _).mpr
  intro w hw
  rw [freeLieWordExpansion_tree]
  by_contra h
  have he := commutatorTree_homogeneous a w h
  omega

noncomputable def treeGenerators [Fintype X] : Finset (FreeNilpotentLieAlgebra X s) := by
  classical
  exact ((finiteLieTrees X s).filter (fun a => a.length ≤ s)).image
    (fun a => mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) a))

theorem treeGenerators_span [Fintype X] :
    Submodule.span ℚ (treeGenerators X s : Set (FreeNilpotentLieAlgebra X s)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := mk_surjective X s x
  apply freeLie_linear_induction
    (fun p => mk X s p ∈ Submodule.span ℚ (treeGenerators X s : Set (FreeNilpotentLieAlgebra X s)))
  · simpa only [map_zero] using (Submodule.zero_mem
      (Submodule.span ℚ (treeGenerators X s : Set (FreeNilpotentLieAlgebra X s))))
  · intro p q hp hq
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  · intro c p hp
    rw [map_smul]
    exact Submodule.smul_mem _ c hp
  · intro a
    by_cases ha : a.length ≤ s
    · apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨mem_finiteLieTrees_of_length_le X a ha, ha⟩, rfl⟩
    · rw [mk_tree_eq_zero_of_length_gt X s a (Nat.lt_of_not_ge ha)]
      exact Submodule.zero_mem _

theorem treeGenerators_card_le [Fintype X] :
    (treeGenerators X s).card ≤ (Fintype.card X + 2) ^ (3 ^ s) := by
  classical
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
    (finiteLieTrees_card_le X s)

end Erdos3.FreeNilpotentLieAlgebra

end

section

namespace Erdos3.FreeNilpotentLieAlgebra

open Module

variable (X : Type*) [Fintype X] (s : ℕ)

theorem treeGenerators_coordinate_height (x : FreeNilpotentLieAlgebra X s)
    (hx : x ∈ treeGenerators X s) (w : BoundedFreeWord X s) :
    RationalHeightLE (coordinates X s x w) ((2 * (s + 1)) ^ s) := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have hlen := (Finset.mem_filter.mp ha).2
  change RationalHeightLE ((freeLieWordExpansion (lieTreeEval (FreeLieAlgebra.of ℚ) a)).coeff w.val) _
  rw [freeLieWordExpansion_tree]
  exact (commutatorTree_coefficient_height s a w.val w.property).mono
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem treeGenerators_coordinate_integral (x : FreeNilpotentLieAlgebra X s)
    (hx : x ∈ treeGenerators X s) (w : BoundedFreeWord X s) :
    ∃ z : ℤ, (z : ℚ) = coordinates X s x w ∧ z.natAbs ≤ (2 * (s + 1)) ^ s := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have hlen := (Finset.mem_filter.mp ha).2
  obtain ⟨z, hz, hbound⟩ := commutatorTree_coefficient_integral s a w.val w.property
  refine ⟨z, ?_, hbound.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  change (z : ℚ) = (freeLieWordExpansion (lieTreeEval (FreeLieAlgebra.of ℚ) a)).coeff w.val
  rwa [freeLieWordExpansion_tree]

theorem exists_bounded_tree_basis :
    ∃ b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
      (∀ i, b i ∈ treeGenerators X s) ∧
      (∀ i w, RationalHeightLE (coordinates X s (b i) w) ((2 * (s + 1)) ^ s)) ∧
      ∀ i w, ∃ z : ℤ, (z : ℚ) = coordinates X s (b i) w ∧ z.natAbs ≤ (2 * (s + 1)) ^ s := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (treeGenerators X s : Set (FreeNilpotentLieAlgebra X s))
  rw [treeGenerators_span, finrank_top] at hex
  obtain ⟨v, hv, hspan, hlin⟩ := hex
  let b := Basis.mk hlin (le_of_eq hspan.symm)
  have hb (i) : b i ∈ treeGenerators X s := by
    simpa only [b, Basis.mk_apply, Finset.mem_coe] using hv i
  exact ⟨b, hb, fun i w => treeGenerators_coordinate_height X s (b i) (hb i) w,
    fun i w => treeGenerators_coordinate_integral X s (b i) (hb i) w⟩

end Erdos3.FreeNilpotentLieAlgebra

end

section

namespace Erdos3.FreeNilpotentLieAlgebra

open Module

variable {X ι L : Type*} [Fintype X] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s H : ℕ} (e : Basis ι ℚ L) (f : X → L)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

theorem lift_treeGenerator_height
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hf : ∀ x i, RationalHeightLE (e.repr (f x) i) H)
    (x : FreeNilpotentLieAlgebra X s) (hx : x ∈ treeGenerators X s) (i : ι) :
    RationalHeightLE (e.repr (lift f hnil x) i) (lieTreeHeight (Fintype.card ι) H s) := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  rw [lift_mk, lift_lieTreeEval]
  exact finiteLieTrees_coordinate_height e f hc hf s a (Finset.mem_filter.mp ha).1 i

theorem lift_basis_matrix_height
    (b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s))
    (hb : ∀ j, b j ∈ treeGenerators X s)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hf : ∀ x i, RationalHeightLE (e.repr (f x) i) H) (i j) :
    RationalHeightLE (LinearMap.toMatrix b e (lift f hnil).toLinearMap i j)
      (lieTreeHeight (Fintype.card ι) H s) := by
  rw [LinearMap.toMatrix_apply]
  exact lift_treeGenerator_height e f hnil hc hf (b j) (hb j) i

theorem lift_basis_matrix_logHeight
    (b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s))
    (hb : ∀ j, b j ∈ treeGenerators X s) {p : ℝ} (hp : 0 ≤ p)
    (hd : (Fintype.card ι : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (hf : ∀ x i, rationalLogHeight (e.repr (f x) i) ≤ p) (i j) :
    rationalLogHeight (LinearMap.toMatrix b e (lift f hnil).toLinearMap i j) ≤
      (p + 3) ^ (6 * s + 2) := by
  have hraw := lift_basis_matrix_height e f hnil b hb
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
    (fun x i => rationalHeightLE_ceil_exp (hf x i)) i j
  apply rationalLogHeight_le_of_height hraw
  have h := lieTreeHeight_le_exp (Fintype.card ι) ⌈Real.exp p⌉₊ s
    (p := p + 1) (by linarith) (by linarith) (ceil_exp_le_exp_add_one hp)
  simpa only [show p + 1 + 2 = p + 3 by ring] using h

end Erdos3.FreeNilpotentLieAlgebra

end

section

namespace Erdos3.FreeNilpotentLieAlgebra

open Module
attribute [local instance] LieRing.ofAssociativeRing

variable (X : Type*) [Fintype X] (s : ℕ)

theorem treeGenerators_lie_or_zero {x y : FreeNilpotentLieAlgebra X s}
    (hx : x ∈ treeGenerators X s) (hy : y ∈ treeGenerators X s) :
    ⁅x, y⁆ = 0 ∨ ⁅x, y⁆ ∈ treeGenerators X s := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  have he : ⁅mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) a),
      mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) b)⁆ =
      mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) (a * b)) := (LieHom.map_lie _ _ _).symm
  rw [he]
  by_cases hab : (a * b).length ≤ s
  · right
    exact Finset.mem_image.mpr ⟨a * b, Finset.mem_filter.mpr
      ⟨mem_finiteLieTrees_of_length_le X (a * b) hab, hab⟩, rfl⟩
  · exact Or.inl (mk_tree_eq_zero_of_length_gt X s (a * b) (Nat.lt_of_not_ge hab))

theorem treeGenerators_lie_coordinate_height {x y : FreeNilpotentLieAlgebra X s}
    (hx : x ∈ treeGenerators X s) (hy : y ∈ treeGenerators X s) (w : BoundedFreeWord X s) :
    RationalHeightLE (coordinates X s ⁅x, y⁆ w) ((2 * (s + 1)) ^ s) := by
  rcases treeGenerators_lie_or_zero X s hx hy with hzero | hmem
  · rw [hzero, map_zero, Pi.zero_apply]
    have hH : 1 ≤ (2 * (s + 1)) ^ s := one_le_pow₀ (by omega)
    simpa only [RationalHeightLE, Rat.num_zero, Int.natAbs_zero, Rat.den_zero, Nat.zero_le,
      true_and] using hH
  · exact treeGenerators_coordinate_height X s _ hmem w

theorem exists_bounded_structure_basis :
    let n := Fintype.card (BoundedFreeWord X s)
    let d := finrank ℚ (FreeNilpotentLieAlgebra X s)
    let H := (2 * (s + 1)) ^ s
    ∃ b : Basis (Fin d) ℚ (FreeNilpotentLieAlgebra X s),
      (∀ i, b i ∈ treeGenerators X s) ∧
      (∀ i w, RationalHeightLE (coordinates X s (b i) w) H) ∧
      ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
        ((n + 1) * (rationalSolveHeight d H * H) ^ n) := by
  dsimp only
  obtain ⟨b, hb, hcoord, _⟩ := exists_bounded_tree_basis X s
  refine ⟨b, hb, hcoord, ?_⟩
  intro i j k
  have h := embedding_basis_coordinate_height b (Pi.basisFun ℚ (BoundedFreeWord X s))
    (coordinates X s) (coordinates_injective X s)
    (show 1 ≤ (2 * (s + 1)) ^ s from one_le_pow₀ (by omega))
    (fun w l => by simpa only [Pi.basisFun_repr] using hcoord l w)
    ⁅b i, b j⁆ (fun w => by simpa only [Pi.basisFun_repr] using
      treeGenerators_lie_coordinate_height X s (hb i) (hb j) w) k
  simpa only [Fintype.card_fin, lieStructureConstants] using h

end Erdos3.FreeNilpotentLieAlgebra

end

section

namespace Erdos3

open Module

theorem exists_bounded_free_nilpotent_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (p : ℝ),
      0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
      (Fintype.card (BoundedFreeWord X s) : ℝ) ≤ (p + C) ^ C ∧
      ∃ b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
        (∀ i, b i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
        (∀ i w, rationalLogHeight (FreeNilpotentLieAlgebra.coordinates X s (b i) w) ≤ (p + C) ^ C) ∧
        ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C := by
  let H := (2 * (s + 1)) ^ s
  let Q : Polynomial ℕ := Polynomial.C (s + 1) * (Polynomial.X + 1) ^ s +
    Polynomial.C H + Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2) ^ 8)
  refine ⟨C, hC, ?_⟩
  intro X _ p hp hX
  let A := ((s : ℝ) + 1) * (p + 1) ^ s
  let T := A + (H : ℝ) + p + 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAT : A ≤ T := by
    exact (le_add_of_nonneg_right (Nat.cast_nonneg H)).trans
      ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (by norm_num)))
  have hT : 0 ≤ T := hA.trans hAT
  have hHT : (H : ℝ) ≤ T := by
    exact (le_add_of_nonneg_left hA).trans
      ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (by norm_num)))
  have hsum : T + (T + 2) ^ 8 ≤ (p + C) ^ C := by
    simpa [Q, T, A, Polynomial.eval₂_pow] using hbudget p hp
  have hTC : T ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (T + 2) ^ 8)).trans hsum
  have hBC : (T + 2) ^ 8 ≤ (p + C) ^ C := (le_add_of_nonneg_left hT).trans hsum
  have hsize : ((s : ℝ) + 1) * ((Fintype.card X : ℝ) + 1) ^ s ≤ A :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add hX (le_refl (1 : ℝ))) s) (by positivity)
  have hn : (Fintype.card (BoundedFreeWord X s) : ℝ) ≤ A := by
    calc
      _ ≤ ((s : ℝ) + 1) * ((Fintype.card X : ℝ) + 1) ^ s := by
        exact_mod_cast (boundedFreeWord_card_le (X := X) (s := s))
      _ ≤ _ := hsize
  have hd : (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ A := by
    calc
      _ ≤ ((s : ℝ) + 1) * ((Fintype.card X : ℝ) + 1) ^ s := by
        exact_mod_cast (FreeNilpotentLieAlgebra.finrank_le X s)
      _ ≤ _ := hsize
  have hHexp : (H : ℝ) ≤ Real.exp T := hHT.trans
    ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp T))
  obtain ⟨b, hb, hcoord, hstructure⟩ := FreeNilpotentLieAlgebra.exists_bounded_structure_basis X s
  refine ⟨hd.trans (hAT.trans hTC), hn.trans (hAT.trans hTC), b, hb, ?_, ?_⟩
  · intro i w
    exact rationalLogHeight_le_of_height (hcoord i w)
      (hHexp.trans (Real.exp_le_exp.mpr hTC))
  · intro i j k
    have hcost := embedding_coordinate_height_budget
      (Fintype.card (BoundedFreeWord X s)) (finrank ℚ (FreeNilpotentLieAlgebra X s)) H H
      hT (hn.trans hAT) (hd.trans hAT) hHexp hHexp
    exact rationalLogHeight_le_of_height (hstructure i j k)
      (hcost.trans (Real.exp_le_exp.mpr hBC))

end Erdos3

end

section

namespace Erdos3

open Module
attribute [local instance] LieRing.ofAssociativeRing

theorem exists_free_nilpotent_source_basis (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (p : ℝ),
      0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
      ((FreeNilpotentLieAlgebra.treeGenerators X s).card : ℝ) ≤ (p + C) ^ C ∧
      ∃ b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
        (∀ i, b i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
        (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C) ∧
        ∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
          rationalLogHeight (b.repr x i) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hmodel⟩ := exists_bounded_free_nilpotent_model s
  let H := (2 * (s + 1)) ^ s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a +
    (Polynomial.X + 2) ^ (3 ^ s) + Polynomial.C H + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2) ^ 8)
  refine ⟨C, hC, ?_⟩
  intro X _ p hp hX
  let B := (p + a) ^ a
  let V := (p + 2) ^ (3 ^ s)
  let T := B + V + (H : ℝ) + 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hBT : B ≤ T := by
    exact (le_add_of_nonneg_right hV).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg H)).trans (le_add_of_nonneg_right (by norm_num)))
  have hVT : V ≤ T := by
    exact (le_add_of_nonneg_left hB).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg H)).trans (le_add_of_nonneg_right (by norm_num)))
  have hHT : (H : ℝ) ≤ T :=
    (le_add_of_nonneg_left (add_nonneg hB hV)).trans (le_add_of_nonneg_right (by norm_num))
  have hT : 0 ≤ T := hB.trans hBT
  have hsum : T + (T + 2) ^ 8 ≤ (p + C) ^ C := by
    simpa [Q, T, B, V, Polynomial.eval₂_pow] using hbudget p hp
  have hTC : T ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (T + 2) ^ 8)).trans hsum
  have hPC : (T + 2) ^ 8 ≤ (p + C) ^ C := (le_add_of_nonneg_left hT).trans hsum
  obtain ⟨hd, hn, b, hb, _, hstructure⟩ := hmodel X p hp hX
  have hgen : ((FreeNilpotentLieAlgebra.treeGenerators X s).card : ℝ) ≤ V := by
    calc
      _ ≤ ((Fintype.card X : ℝ) + 2) ^ (3 ^ s) := by
        exact_mod_cast FreeNilpotentLieAlgebra.treeGenerators_card_le X s
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_le_add hX (le_refl (2 : ℝ))) _
  have hHexp : (H : ℝ) ≤ Real.exp T := hHT.trans
    ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp T))
  refine ⟨hd.trans (hBT.trans hTC), hgen.trans (hVT.trans hTC), b, hb,
    fun i j k => (hstructure i j k).trans (hBT.trans hTC), ?_⟩
  intro x hx i
  have hraw := embedding_basis_coordinate_height b (Pi.basisFun ℚ (BoundedFreeWord X s))
    (FreeNilpotentLieAlgebra.coordinates X s) (FreeNilpotentLieAlgebra.coordinates_injective X s)
    (show 1 ≤ H from one_le_pow₀ (by omega))
    (fun w j => by simpa only [Pi.basisFun_repr] using
      FreeNilpotentLieAlgebra.treeGenerators_coordinate_height X s (b j) (hb j) w)
    x (fun w => by simpa only [Pi.basisFun_repr] using
      FreeNilpotentLieAlgebra.treeGenerators_coordinate_height X s x hx w) i
  have hcost := embedding_coordinate_height_budget
    (Fintype.card (BoundedFreeWord X s)) (finrank ℚ (FreeNilpotentLieAlgebra X s)) H H
    hT (hn.trans hBT) (hd.trans hBT) hHexp hHexp
  apply rationalLogHeight_le_of_height hraw
  simpa only [Fintype.card_fin] using hcost.trans (Real.exp_le_exp.mpr hPC)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalTaggedSpanProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem rationalMatrix_real_ker_eq_range
    (A : Matrix I K ℚ) (D : Matrix J I ℚ)
    (h : LinearMap.ker D.mulVecLin = LinearMap.range A.mulVecLin) :
    LinearMap.ker (Matrix.mulVecLin (fun j i => (D j i : ℝ))) =
      LinearMap.range (Matrix.mulVecLin (fun i k => (A i k : ℝ))) := by
  classical
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  have hex : Function.Exact (A.mulVecLin.baseChange ℝ) (D.mulVecLin.baseChange ℝ) :=
    Module.Flat.lTensor_exact ℝ (LinearMap.exact_iff.mpr h)
  ext x
  change Matrix.mulVecLin (fun j i => (D j i : ℝ)) x = 0 ↔
    ∃ y, Matrix.mulVecLin (fun i k => (A i k : ℝ)) y = x
  constructor
  · intro hx
    have hx' : D.mulVecLin.baseChange ℝ
        ((TensorProduct.piScalarRight ℚ ℝ ℝ I).symm x) = 0 := by
      apply (TensorProduct.piScalarRight ℚ ℝ ℝ J).injective
      rw [rationalMatrix_piScalarRight_baseChange, map_zero,
        LinearEquiv.apply_symm_apply]
      exact hx
    obtain ⟨z, hz⟩ := (hex _).mp hx'
    refine ⟨TensorProduct.piScalarRight ℚ ℝ ℝ K z, ?_⟩
    rw [← rationalMatrix_piScalarRight_baseChange, hz,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    have hz := hex.apply_apply_eq_zero
      ((TensorProduct.piScalarRight ℚ ℝ ℝ K).symm y)
    have he := congrArg (TensorProduct.piScalarRight ℚ ℝ ℝ J) hz
    simpa only [rationalMatrix_piScalarRight_baseChange,
      LinearEquiv.apply_symm_apply, map_zero] using he

theorem rationalMatrix_real_ker_eq_span
    (A : Matrix I K ℚ) (D : Matrix J I ℚ)
    (h : LinearMap.ker D.mulVecLin = LinearMap.range A.mulVecLin) :
    LinearMap.ker (Matrix.mulVecLin (fun j i => (D j i : ℝ))) =
      Submodule.span ℝ (Set.range (fun k i => (A i k : ℝ))) := by
  rw [rationalMatrix_real_ker_eq_range A D h]
  exact Matrix.range_mulVecLin (fun i k => (A i k : ℝ) : Matrix I K ℝ)

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem matrixDenominator_le_exp_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix ι κ ℚ) {p : ℝ} (hp : 0 ≤ p) (a : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hD : ∀ i j, ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a)) :
    (matrixDenominator D : ℝ) ≤ Real.exp ((p + 2) ^ (a + 2)) := by
  have hcard : (Fintype.card (ι × κ) : ℝ) ≤ (p + 2) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, pow_two]
    exact mul_le_mul (hι.trans (by linarith)) (hκ.trans (by linarith))
      (Nat.cast_nonneg _) (by linarith)
  simpa only [matrixDenominator, arrayDenominator, Nat.cast_prod] using
    product_exponential_budget Finset.univ (fun ij : ι × κ => ((D ij.1 ij.2).den : ℝ))
      hp a 2 (fun _ _ => Nat.cast_nonneg _) (fun ij _ => hD ij.1 ij.2) hcard

theorem matrix_weighted_factor_le_exp_power (n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (a : ℕ) (ha : 1 ≤ a) :
    ((n : ℝ) + 1) * (Real.exp ((p + 2) ^ a) + 1) ≤ Real.exp ((p + 2) ^ (a + 2)) := by
  have hA : 1 ≤ (p + 2) ^ a := one_le_pow₀ (by linarith)
  have hpA : p ≤ (p + 2) ^ a := le_power_budget hp ha
  have hplus : Real.exp ((p + 2) ^ a) + 1 ≤ Real.exp ((p + 2) ^ a + 1) := by
    calc
      _ ≤ Real.exp ((p + 2) ^ a) * 2 := by
        have h := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (p + 2) ^ a)
        linarith
      _ ≤ Real.exp ((p + 2) ^ a) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ a + 1) :=
      mul_le_mul (by linarith [Real.add_one_le_exp p]) hplus (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + ((p + 2) ^ a + 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + 2) ^ (a + 2)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 3 * (p + 2) ^ a := by linarith
        _ ≤ (p + 2) ^ 2 * (p + 2) ^ a :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by rw [pow_add]; ring

theorem matrix_pair_denominator_le_exp_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (a : ℕ) (ha : 1 ≤ a) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hD : ∀ i j, ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hS : ∀ i j, ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((matrixDenominator D * matrixDenominator S * l : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ (a + 4)) := by
  have hDb := matrixDenominator_le_exp_power D hp a hκ hι hD
  have hSb := matrixDenominator_le_exp_power S hp a hι hκ hS
  have hlb := hl.trans (Real.exp_le_exp.mpr (le_power_budget hp (by omega : 1 ≤ a + 2)))
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ Real.exp ((p + 2) ^ (a + 2)) * Real.exp ((p + 2) ^ (a + 2)) *
        Real.exp ((p + 2) ^ (a + 2)) :=
      mul_le_mul (mul_le_mul hDb hSb (Nat.cast_nonneg _) (Real.exp_nonneg _)) hlb
        (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (3 * (p + 2) ^ (a + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((p + 2) ^ (a + 4)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (p + 2) ^ 2 * (p + 2) ^ (a + 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem rationalKernelSeparationConstant_ceil_le_exp_power
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι κ ℚ) {H : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (a : ℕ) (ha : 1 ≤ a)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp ((p+2)^a))
    (hQ : ∀ i j, RationalHeightLE (Q i j) H) :
    (⌈(matrixDenominator Q : ℝ) *
      (((Fintype.card κ : ℝ)+1)*((H : ℝ)+1))⌉₊ : ℝ) ≤
        Real.exp ((p+2)^(a+4)) := by
  let c : ℝ := (matrixDenominator Q : ℝ) *
    (((Fintype.card κ : ℝ)+1)*((H : ℝ)+1))
  have hden := matrixDenominator_le_exp_power Q hp a hι hκ
    (fun i j => (Nat.cast_le.mpr (hQ i j).2).trans hH)
  have hfactor : ((Fintype.card κ : ℝ)+1)*((H : ℝ)+1) ≤
      Real.exp ((p+2)^(a+2)) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power (Fintype.card κ) hp hκ a ha)
    exact mul_le_mul_of_nonneg_left (by linarith only [hH]) (by positivity)
  have hc : c ≤ Real.exp ((p+2)^(a+3)) := by
    calc
      _ ≤ Real.exp ((p+2)^(a+2)) * Real.exp ((p+2)^(a+2)) :=
        mul_le_mul hden hfactor (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (2*(p+2)^(a+2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (p+2)*(p+2)^(a+2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by rw [pow_succ]; ring
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hceil : (⌈c⌉₊ : ℝ) ≤ c+1 := (Nat.ceil_lt_add_one hc0).le
  change (⌈c⌉₊ : ℝ) ≤ _
  calc
    _ ≤ Real.exp ((p+2)^(a+3))+1 := hceil.trans (by linarith only [hc])
    _ ≤ Real.exp ((p+2)^(a+3)) * 2 := by
      have hExp := Real.one_le_exp_iff.mpr (show 0 ≤ (p+2)^(a+3) by positivity)
      linarith only [hExp]
    _ ≤ Real.exp ((p+2)^(a+3)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1:ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp ((p+2)^(a+3)+1) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hbase : 1 ≤ (p+2)^(a+3) := one_le_pow₀ (by linarith)
      calc
        _ ≤ 2*(p+2)^(a+3) := by linarith only [hbase]
        _ ≤ (p+2)*(p+2)^(a+3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by rw [pow_succ]; ring

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct Matrix BigOperators

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℚ V]
  (b : Basis ι ℚ V) (e : Basis κ ℚ V)

omit [Fintype κ] in
theorem real_basis_coordinates_transfer (x : ℝ ⊗[ℚ] V) :
    (fun i => (e.baseChange ℝ).repr x i) =
      (fun i j => (e.repr (b j) i : ℝ)) *ᵥ (fun j => (b.baseChange ℝ).repr x j) := by
  classical
  funext i
  conv_lhs => rw [← (b.baseChange ℝ).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  change (∑ j, (b.baseChange ℝ).repr x j * (e.baseChange ℝ).repr ((b.baseChange ℝ) j) i) = _
  have he (j : ι) : (e.baseChange ℝ).repr ((b.baseChange ℝ) j) i = (e.repr (b j) i : ℝ) := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp
  simp only [he, Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype κ] in
theorem real_basis_coordinates_bound {H : ℕ} {B : ℝ}
    (hentries : ∀ i j, RationalHeightLE (e.repr (b j) i) H)
    (x : ℝ ⊗[ℚ] V) (hx : ∀ j, |(b.baseChange ℝ).repr x j| ≤ B) (i : κ) :
    |(e.baseChange ℝ).repr x i| ≤ (Fintype.card ι : ℝ) * H * B := by
  have hcoord := congrFun (real_basis_coordinates_transfer b e x) i
  rw [hcoord]
  calc
    _ ≤ ∑ j, |(e.repr (b j) i : ℝ) * (b.baseChange ℝ).repr x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (H : ℝ) * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hentries i j).abs_real_le (hx j) (abs_nonneg _) (Nat.cast_nonneg H)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem real_basis_coordinates_grid (l : ℕ) (x : ℝ ⊗[ℚ] V)
    (hx : (fun j => (b.baseChange ℝ).repr x j) ∈ realDenominatorGrid l) :
    (fun i => (e.baseChange ℝ).repr x i) ∈
      realDenominatorGrid (matrixDenominator (fun i j => e.repr (b j) i) * l) := by
  rw [real_basis_coordinates_transfer b e x]
  exact real_matrix_denominator_grid (fun i j => e.repr (b j) i) l _ hx

theorem real_basis_transfer_denominator {H : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (hentries : ∀ i j, RationalHeightLE (e.repr (b j) i) H) :
    (matrixDenominator (fun i j => e.repr (b j) i) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  apply matrixDenominator_le_exp_power (fun i j => e.repr (b j) i) hp 1 hκ hι
  intro i j
  exact (show ((e.repr (b j) i).den : ℝ) ≤ H by exact_mod_cast (hentries i j).2).trans
    (hHp.trans (Real.exp_le_exp.mpr (by simp)))

omit [Fintype κ] in
theorem real_basis_coordinates_exp_bound {H : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hentries : ∀ i j, RationalHeightLE (e.repr (b j) i) H)
    (x : ℝ ⊗[ℚ] V) (hx : ∀ j, |(b.baseChange ℝ).repr x j| ≤ Real.exp p) (i : κ) :
    |(e.baseChange ℝ).repr x i| ≤ Real.exp ((p + 2) ^ 2) := by
  have hdim : (Fintype.card ι : ℝ) ≤ Real.exp p := hι.trans (by linarith [Real.add_one_le_exp p])
  calc
    _ ≤ (Fintype.card ι : ℝ) * H * Real.exp p := real_basis_coordinates_bound b e hentries x hx i
    _ ≤ Real.exp p * Real.exp p * Real.exp p :=
      mul_le_mul_of_nonneg_right (mul_le_mul hdim hHp (Nat.cast_nonneg H) (Real.exp_nonneg p))
        (Real.exp_nonneg p)
    _ = Real.exp (3 * p) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])

end Erdos3

end

section

namespace Erdos3
open scoped Matrix

theorem exists_rationalTaggedSpanProjection
    {J : Type*} [Fintype J] {r : ℕ} (g : Fin r → J → ℚ)
    {p : ℝ} (hp : 0 ≤ p) (hJ : (Fintype.card J : ℝ) ≤ p)
    (hr : (r : ℝ) ≤ p) (hg : ∀ a j, rationalLogHeight (g a j) ≤ p) :
    ∃ d : ℕ, d ≤ Fintype.card J ∧
      ∃ Q : (J → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        LinearMap.ker Q = Submodule.span ℝ (Set.range (fun a j => (g a j : ℝ))) ∧
        (∀ x i, |Q x i| ≤ Real.exp ((p + 2) ^ 9) * ‖x‖) ∧
        ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
          ∀ x : J → ℤ, ∃ z : Fin d → ℤ,
            ∀ i, (z i : ℝ) = (D : ℝ) * Q (fun j => (x j : ℝ)) i := by
  classical
  have hheight : ∀ j a, RationalHeightLE (g a j) ⌊Real.exp p⌋₊ := by
    intro j a
    obtain ⟨hn, hd⟩ := (rationalLogHeight_le_iff (g a j) p).mp (hg a j)
    exact ⟨Nat.le_floor hn, Nat.le_floor hd⟩
  obtain ⟨d, hd, M, S, hker, hMS, hM, hS⟩ :=
    exists_quotient_presentation_exp_height (fun j a => g a j)
      ((Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hp)) hheight
      hp hJ (by simpa using hr) (Nat.floor_le (Real.exp_nonneg p))
  have hdp : (Fintype.card (Fin d) : ℝ) ≤ p := by
    simpa using (Nat.cast_le.mpr hd).trans hJ
  let Q : (J → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    Matrix.mulVecLin (fun i j => (M i j : ℝ))
  have hentry : ∀ i j, |(M i j : ℝ)| ≤ Real.exp ((p + 2) ^ 7) :=
    fun i j => (rational_abs_real_le_numerator (M i j)).trans (hM i j).1
  have hbound : ∀ x i, |Q x i| ≤ Real.exp ((p + 2) ^ 9) * ‖x‖ := by
    intro x i
    have hb := abs_matrix_mulVec_le (fun i j => (M i j : ℝ))
      ⟨Real.exp ((p + 2) ^ 7), Real.exp_nonneg _⟩ hentry x i
    exact hb.trans (mul_le_mul_of_nonneg_right
      (matrix_weighted_factor_le_exp_power (Fintype.card J) hp hJ 7 (by decide))
      (norm_nonneg x))
  refine ⟨d, hd, Q, ?_, hbound, matrixDenominator M, matrixDenominator_pos M,
    matrixDenominator_le_exp_power M hp 7 hdp hJ (fun i j => (hM i j).2), ?_⟩
  · exact rationalMatrix_real_ker_eq_span (fun j a => g a j) M hker
  · intro x
    have hx : (fun j => (x j : ℝ)) ∈ realDenominatorGrid 1 :=
      ⟨x, by ext j; simp⟩
    obtain ⟨z, hz⟩ := real_matrix_denominator_grid M 1 (fun j => (x j : ℝ)) hx
    refine ⟨z, fun i => ?_⟩
    change (z i : ℝ) = (matrixDenominator M : ℝ) *
      ((fun i j => (M i j : ℝ)) *ᵥ (fun j => (x j : ℝ))) i
    simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using congrFun hz i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeWeightedLayerBounds
noncomputable section
namespace OAI

section

namespace Erdos3.FreeNilpotentLieAlgebra

variable (X : Type*) (s : ℕ)

theorem mk_lieTreeEval (a : FreeMagma X) :
    mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) a) = lieTreeEval (of X s) a :=
  map_lieTreeEval (mk X s) (FreeLieAlgebra.of ℚ) a

noncomputable def weightedLayer (w : X → ℕ) (d : ℕ) : Submodule ℚ (FreeNilpotentLieAlgebra X s) :=
  weightedLieUpperSpan (of X s) w d

theorem weightedLayer_antitone (w : X → ℕ) : Antitone (weightedLayer X s w) :=
  weightedLieUpperSpan_antitone (of X s) w

theorem weightedLayer_lie_mem (w : X → ℕ) {d e : ℕ} {x y : FreeNilpotentLieAlgebra X s}
    (hx : x ∈ weightedLayer X s w d) (hy : y ∈ weightedLayer X s w e) :
    ⁅x, y⁆ ∈ weightedLayer X s w (d + e) :=
  weightedLieUpperSpan_lie_mem (of X s) w hx hy

theorem weightedLayer_eq_top (w : X → ℕ) (d : ℕ) (hd : ∀ a : FreeMagma X, d ≤ lieTreeWeight w a) :
    weightedLayer X s w d = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := mk_surjective X s x
  apply freeLie_linear_induction (fun p => mk X s p ∈ weightedLayer X s w d)
  · simpa only [map_zero] using (weightedLayer X s w d).zero_mem
  · intro p q hp hq
    rw [map_add]
    exact (weightedLayer X s w d).add_mem hp hq
  · intro c p hp
    rw [map_smul]
    exact (weightedLayer X s w d).smul_mem c hp
  · intro a
    rw [mk_lieTreeEval]
    exact Submodule.subset_span ⟨a, hd a, rfl⟩

theorem weightedLayer_zero (w : X → ℕ) : weightedLayer X s w 0 = ⊤ :=
  weightedLayer_eq_top X s w 0 (fun _ => Nat.zero_le _)

theorem weightedLayer_one (w : X → ℕ) (hw : ∀ i, 0 < w i) : weightedLayer X s w 1 = ⊤ :=
  weightedLayer_eq_top X s w 1 (fun a => a.length_pos.trans_le (lieTree_length_le_weight w hw a))

noncomputable def weightedLayerIdeal (w : X → ℕ) (d : ℕ) : LieIdeal ℚ (FreeNilpotentLieAlgebra X s) :=
  { weightedLayer X s w d with
    lie_mem := by
      intro x y hy
      have hx : x ∈ weightedLayer X s w 0 := by rw [weightedLayer_zero]; exact Submodule.mem_top
      change ⁅x, y⁆ ∈ weightedLayer X s w d
      simpa only [Nat.zero_add] using weightedLayer_lie_mem X s w hx hy }

variable [Fintype X]

noncomputable def weightedLayerGenerators (w : X → ℕ) (d : ℕ) : Finset (FreeNilpotentLieAlgebra X s) := by
  classical
  exact ((finiteLieTrees X s).filter (fun a => a.length ≤ s ∧ d ≤ lieTreeWeight w a)).image
    (fun a => mk X s (lieTreeEval (FreeLieAlgebra.of ℚ) a))

theorem weightedLayer_eq_span (w : X → ℕ) (d : ℕ) :
    weightedLayer X s w d = Submodule.span ℚ (weightedLayerGenerators X s w d : Set _) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, ha, rfl⟩
    by_cases hlen : a.length ≤ s
    · apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨mem_finiteLieTrees_of_length_le X a hlen, hlen, ha⟩, mk_lieTreeEval X s a⟩
    · rw [← mk_lieTreeEval, mk_tree_eq_zero_of_length_gt X s a (Nat.lt_of_not_ge hlen)]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Submodule.subset_span ⟨a, (Finset.mem_filter.mp ha).2.2, (mk_lieTreeEval X s a).symm⟩

theorem weightedLayerGenerators_subset (w : X → ℕ) (d : ℕ) :
    weightedLayerGenerators X s w d ⊆ treeGenerators X s := by
  classical
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩, rfl⟩

theorem weightedLayerGenerators_card_le (w : X → ℕ) (d : ℕ) :
    (weightedLayerGenerators X s w d).card ≤ (Fintype.card X + 2) ^ (3 ^ s) :=
  (Finset.card_le_card (weightedLayerGenerators_subset X s w d)).trans (treeGenerators_card_le X s)

end Erdos3.FreeNilpotentLieAlgebra

end

section

namespace Erdos3.FreeNilpotentLieAlgebra

open Module
attribute [local instance] LieRing.ofAssociativeRing

variable (X : Type*) [Fintype X] (s : ℕ) (w : X → ℕ) (d : ℕ)

theorem weightedLayerGenerators_coordinate_height (x : FreeNilpotentLieAlgebra X s)
    (hx : x ∈ weightedLayerGenerators X s w d) (i : BoundedFreeWord X s) :
    RationalHeightLE (coordinates X s x i) ((2 * (s + 1)) ^ s) :=
  treeGenerators_coordinate_height X s x (weightedLayerGenerators_subset X s w d hx) i

theorem weightedLayerGenerators_basis_height
    (b : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s))
    (hb : ∀ j i, RationalHeightLE (coordinates X s (b j) i) ((2 * (s + 1)) ^ s))
    (x : FreeNilpotentLieAlgebra X s) (hx : x ∈ weightedLayerGenerators X s w d) (j) :
    let n := Fintype.card (BoundedFreeWord X s)
    let H := (2 * (s + 1)) ^ s
    RationalHeightLE (b.repr x j)
      ((n + 1) * (rationalSolveHeight (finrank ℚ (FreeNilpotentLieAlgebra X s)) H * H) ^ n) := by
  have h := embedding_basis_coordinate_height b (Pi.basisFun ℚ (BoundedFreeWord X s))
    (coordinates X s) (coordinates_injective X s)
    (show 1 ≤ (2 * (s + 1)) ^ s from one_le_pow₀ (by omega))
    (fun i j => by simpa only [Pi.basisFun_repr] using hb j i)
    x (fun i => by simpa only [Pi.basisFun_repr] using
      weightedLayerGenerators_coordinate_height X s w d x hx i) j
  simpa only [Fintype.card_fin] using h

end Erdos3.FreeNilpotentLieAlgebra

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSubspaceIntersectionCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

theorem realDenominatorGrid_sub {ι : Type*} (l : ℕ) (x y : ι → ℝ)
    (hx : x ∈ realDenominatorGrid l) (hy : y ∈ realDenominatorGrid l) :
    x - y ∈ realDenominatorGrid l := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  funext i
  change ((a i - b i : ℤ) : ℝ) = (l : ℝ) * (x i - y i)
  rw [Int.cast_sub, mul_sub]
  exact congrArg₂ (· - ·) (congrFun ha i) (congrFun hb i)

theorem realDenominatorGrid_sub_product {ι : Type*} (l m : ℕ) (x y : ι → ℝ)
    (hx : x ∈ realDenominatorGrid l) (hy : y ∈ realDenominatorGrid m) :
    x - y ∈ realDenominatorGrid (l * m) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨fun i => (m : ℤ) * a i - (l : ℤ) * b i, ?_⟩
  funext i
  change (((m : ℤ) * a i - (l : ℤ) * b i : ℤ) : ℝ) =
    (l * m : ℕ) * (x i - y i)
  have h1 : (a i : ℝ) = (l : ℝ) * x i := congrFun ha i
  have h2 : (b i : ℝ) = (m : ℝ) * y i := congrFun hb i
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, h1, h2]
  ring

theorem realDenominatorGrid_linear_combination {ι κ : Type*} [Fintype κ]
    (l m : ℕ) (c : κ → ℝ) (v : κ → ι → ℝ)
    (hc : c ∈ realDenominatorGrid l) (hv : ∀ k, v k ∈ realDenominatorGrid m) :
    (∑ k, c k • v k) ∈ realDenominatorGrid (m * l) := by
  classical
  obtain ⟨a, ha⟩ := hc
  choose b hb using hv
  refine ⟨fun i => ∑ k, a k * b k i, ?_⟩
  funext i
  change ((∑ k, a k * b k i : ℤ) : ℝ) = (m * l : ℕ) * (∑ k, c k • v k) i
  simp only [Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : (a k : ℝ) = (l : ℝ) * c k := congrFun ha k
  have h2 : (b k i : ℝ) = (m : ℝ) * v k i := congrFun (hb k) i
  rw [h1, h2]
  ring

theorem linear_lift_grid_of_coefficients {ι κ K : Type*} [Fintype κ]
    [AddCommGroup K] [Module ℝ K]
    (R : K →ₗ[ℝ] (ι → ℝ)) (v : κ → K) (c : κ → ℝ) (l m : ℕ)
    (hc : c ∈ realDenominatorGrid l) (hR : ∀ k, R (v k) ∈ realDenominatorGrid m) :
    R (∑ k, c k • v k) ∈ realDenominatorGrid (m * l) := by
  simp only [map_sum, map_smul]
  exact realDenominatorGrid_linear_combination l m c (fun k => R (v k)) hc hR

theorem rational_lift_absorption_grid {ι κ K : Type*} [Fintype κ]
    [AddCommGroup K] [Module ℝ K]
    (R : K →ₗ[ℝ] (ι → ℝ)) (v : κ → K) (c : κ → ℝ) (r : ι → ℝ) (l m n : ℕ)
    (hc : c ∈ realDenominatorGrid l) (hR : ∀ k, R (v k) ∈ realDenominatorGrid m)
    (hr : r ∈ realDenominatorGrid n) :
    r - R (∑ k, c k • v k) ∈ realDenominatorGrid (n * (m * l)) :=
  realDenominatorGrid_sub_product n (m * l) r _ hr
    (linear_lift_grid_of_coefficients R v c l m hc hR)

theorem norm_sub_lift_bound {E K V : Type*}
    [AddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup K] [NormedSpace ℝ K]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (N : E →ₗ[ℝ] V) (S : K →ₗ[ℝ] E) (s : E) (k : K)
    (A C M T : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hs : ‖N s‖ ≤ A / T) (hk : ‖k‖ ≤ M / T)
    (hS : ∀ x, ‖N (S x)‖ ≤ C * ‖x‖) :
    ‖N (s - S k)‖ ≤ (A + C * M) / T := by
  rw [map_sub]
  calc
    _ ≤ ‖N s‖ + ‖N (S k)‖ := norm_sub_le _ _
    _ ≤ A / T + C * (M / T) :=
      add_le_add hs ((hS k).trans (mul_le_mul_of_nonneg_left hk hC))
    _ = _ := by field_simp [hT.ne']

theorem norm_removed_derivative_bound {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (N : E →ₗ[ℝ] V) (A : E →ₗ[ℝ] E) (x y : E)
    (C M D T : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hA : ∀ z, ‖N (A z)‖ ≤ C * ‖N z‖)
    (hx : ‖N x‖ ≤ M / T) (hy : ‖N y‖ ≤ D / T) :
    ‖N (A (x - y))‖ ≤ C * (M + D) / T := by
  calc
    _ ≤ C * ‖N (x - y)‖ := hA _
    _ ≤ C * (‖N x‖ + ‖N y‖) := by
      rw [map_sub]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
    _ ≤ C * (M / T + D / T) := mul_le_mul_of_nonneg_left (add_le_add hx hy) hC
    _ = _ := by field_simp [hT.ne']

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

theorem kernel_split_factor_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((n : ℝ) + 1) * (H + 1) * Real.exp ((p + 2) ^ 18) ≤ Real.exp ((p + 2) ^ 19) := by
  have hfac : ((n : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    calc
      _ ≤ ((n : ℝ) + 1) * (Real.exp ((p + 2) ^ 1) + 1) := by
        gcongr
        exact hH.trans (Real.exp_le_exp.mpr (by simp))
      _ ≤ _ := matrix_weighted_factor_le_exp_power n hp hn 1 (by decide)
  have hpow : (p + 2) ^ 3 ≤ (p + 2) ^ 18 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hsum : (p + 2) ^ 3 + (p + 2) ^ 18 ≤ (p + 2) ^ 19 := by
    calc
      _ ≤ (p + 2) ^ 18 + (p + 2) ^ 18 := add_le_add hpow (le_refl ((p + 2) ^ 18))
      _ = 2 * (p + 2) ^ 18 := by ring
      _ ≤ (p + 2) * (p + 2) ^ 18 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := (pow_succ' (p + 2) 18).symm
  calc
    _ ≤ Real.exp ((p + 2) ^ 3) * Real.exp ((p + 2) ^ 18) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
    _ = Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hsum

theorem exists_controlled_kernel_split {ι κ ν τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    (U K : Submodule ℝ (ι → ℝ)) (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ)
    (hAspan : Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) = U)
    (hBspan : Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) = K)
    (b : ν → K) (hb : ∀ j, (b j).val = (B.map (Rat.castHom ℝ)).col j)
    (R : K →ₗ[ℝ] (τ → ℝ)) (n : ℕ) (hR : ∀ j, R (b j) ∈ realDenominatorGrid n)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ split : (ι → ℝ) →ₗ[ℝ] K,
        (∀ x, x ∈ U ⊔ K → x - (split x).val ∈ U) ∧
        (∀ x, ‖split x‖ ≤ Real.exp ((p + 2) ^ 19) * ‖x‖) ∧
        ∀ x, x ∈ realDenominatorGrid l → R (split x) ∈ realDenominatorGrid (n * m) := by
  classical
  obtain ⟨m, hm, hmp, u, v, hdecomp, hnorm, hgrid⟩ :=
    exists_controlled_sum_coordinates A B hH hl hA hB hp hι hcols hHp hlp
  have hν : (Fintype.card ν : ℝ) ≤ p := by
    have hsum : (Fintype.card κ : ℝ) + Fintype.card ν ≤ p := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hcols
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  let C : (ν → ℝ) →ₗ[ℝ] K := {
    toFun := fun c => ∑ j, c j • b j
    map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hC (c : ν → ℝ) : (C c).val = B.map (Rat.castHom ℝ) *ᵥ c := by
    change K.subtype (∑ j, c j • b j) = _
    rw [map_sum]
    simp only [map_smul]
    change (∑ j, c j • (b j).val) = _
    simp only [hb]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨m, hm, hmp, C.comp v, ?_, ?_, ?_⟩
  · intro x hx
    have hd := hdecomp x (by simpa only [hAspan, hBspan] using hx)
    have hu : A.map (Rat.castHom ℝ) *ᵥ u x ∈ U := by
      rw [← hAspan]
      exact (real_column_span_mem_iff A _).mpr ⟨u x, rfl⟩
    change x - (C (v x)).val ∈ U
    have he : x - B.map (Rat.castHom ℝ) *ᵥ v x = A.map (Rat.castHom ℝ) *ᵥ u x :=
      (eq_sub_iff_add_eq.mpr hd).symm
    rw [hC, he]
    exact hu
  · intro x
    change ‖(C (v x)).val‖ ≤ _
    rw [hC]
    have hmat := norm_matrix_mulVec_le (B.map (Rat.castHom ℝ)) (H : ℝ≥0)
      (fun i j => (hB i j).abs_real_le) (v x)
    calc
      _ ≤ (((Fintype.card ν : ℝ) + 1) * (H + 1)) * ‖v x‖ := hmat
      _ ≤ (((Fintype.card ν : ℝ) + 1) * (H + 1)) * (Real.exp ((p + 2) ^ 18) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hnorm x).2 (by positivity)
      _ = (((Fintype.card ν : ℝ) + 1) * (H + 1) * Real.exp ((p + 2) ^ 18)) * ‖x‖ :=
        (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (kernel_split_factor_le_exp (Fintype.card ν) H hp hν hHp) (norm_nonneg x)
  · intro x hx
    exact linear_lift_grid_of_coefficients R b (v x) m n (hgrid x hx).2 hR

theorem horizontal_absorption_with_split {H E : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    (U K : Submodule ℝ H) (P : E →ₗ[ℝ] H)
    (f : E →ₗ[ℝ] E) (hf : P.comp f = P) (S R : K →ₗ[ℝ] E)
    (hSR : S = f.comp R) (hS : P.comp S = K.subtype) (hR : P.comp R = K.subtype)
    (split : H →ₗ[ℝ] K) (hsplit : ∀ x, x ∈ U ⊔ K → x - (split x).val ∈ U)
    (y small rational : E) (k : K) (hsystem : y = small + f rational + S k)
    (hy : P y ∈ U) (hsmall : P small ∈ U ⊔ K) (hrational : P rational ∈ U ⊔ K) :
    let ks := split (P small)
    let kr := split (P rational)
    P (small - S ks) ∈ U ∧ P (rational - R kr) ∈ U ∧ (k + ks + kr).val ∈ U ∧
      y = (small - S ks) + f (rational - R kr) + S (k + ks + kr) := by
  let ks := split (P small)
  let kr := split (P rational)
  have hs : P (small - S ks) ∈ U := by
    rw [map_sub, show P (S ks) = ks.val from DFunLike.congr_fun hS ks]
    exact hsplit (P small) hsmall
  have hr : P (rational - R kr) ∈ U := by
    rw [map_sub, show P (R kr) = kr.val from DFunLike.congr_fun hR kr]
    exact hsplit (P rational) hrational
  have hnew := linear_derivative_absorb f S R hSR y small rational k ks kr hsystem
  refine ⟨hs, hr, ?_, hnew⟩
  have he : P y = P (small - S ks) + P (rational - R kr) + (k + ks + kr).val := by
    rw [hnew, map_add, map_add,
      show P (f (rational - R kr)) = P (rational - R kr) from DFunLike.congr_fun hf _,
      show P (S (k + ks + kr)) = (k + ks + kr).val from DFunLike.congr_fun hS _]
  have hm := U.sub_mem (U.sub_mem hy hs) hr
  have he' : P y - P (small - S ks) - P (rational - R kr) = (k + ks + kr).val := by
    rw [he]
    abel
  exact he' ▸ hm

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

theorem exists_image_intersection_corrections
    {ι κ ν σ : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 36) ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (a b u v : ι → ℝ),
        u ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) →
        v ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) →
        ‖a‖ ≤ Real.exp p / monomialScale T α → b ∈ realDenominatorGrid l →
        u - v = a + b → ∃ e q : ι → ℝ,
          e ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ∧
          q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ∧
          ‖e‖ ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α ∧
          q ∈ realDenominatorGrid m ∧
          u - e - q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ⊓
            LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) := by
  let C := Matrix.fromCols A B
  have hC : ∀ i j, RationalHeightLE (C i j) H := by
    intro i j
    cases j with
    | inl j => exact hA i j
    | inr j => exact hB i j
  obtain ⟨S, m, hm, hmp, hsolve⟩ :=
    exists_controlled_linear_splitting C hH hl hC hp hι hcols hHp hlp T hT
  have hκ : (Fintype.card κ : ℝ) ≤ p := by
    rw [Fintype.card_sum, Nat.cast_add] at hcols
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ν)]
  have hHp' : (H : ℝ) ≤ Real.exp ((p + 2) ^ 1) :=
    hHp.trans (Real.exp_le_exp.mpr (by simp))
  have hden : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    matrixDenominator_le_exp_power A hp 1 hι hκ
      (fun i j => (Nat.cast_le.mpr (hA i j).2).trans hHp')
  have hfac : ((Fintype.card κ : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power (Fintype.card κ) hp hκ 1 (by decide))
    exact mul_le_mul_of_nonneg_left (add_le_add hHp' le_rfl) (by positivity)
  have hnorm (y : κ → ℝ) :
      ‖(fun i j => (A i j : ℝ)) *ᵥ y‖ ≤ Real.exp ((p + 2) ^ 3) * ‖y‖ :=
    (norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hA i j).abs_real_le) y).trans
      (mul_le_mul_of_nonneg_right hfac (norm_nonneg y))
  refine ⟨matrixDenominator A * m, Nat.mul_pos (matrixDenominator_pos A) hm, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hden hmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  · intro α hα a b u v hu hv ha hb hdiff
    have hspan : Submodule.span ℝ (Set.range (fun j i => (C i j : ℝ))) =
        Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) ⊔
          Submodule.span ℝ (Set.range (fun j i => (B i j : ℝ))) :=
      real_column_span_fromCols A B
    have hdiffmem : u - v ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (C i j : ℝ))) := by
      apply (real_column_span_mem_iff C _).mp
      rw [hspan]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ((real_column_span_mem_iff A _).mpr hu))
        (Submodule.mem_sup_right ((real_column_span_mem_iff B _).mpr hv))
    obtain ⟨z, hz⟩ := hdiffmem
    obtain ⟨hSa, hSb, hslow, hgrid, _⟩ := hsolve α hα a b z ha hb (hz.trans hdiff)
    let ca := (fun i j => (S i j : ℝ)) *ᵥ a
    let cb := (fun i j => (S i j : ℝ)) *ᵥ b
    let e := (fun i j => (A i j : ℝ)) *ᵥ (ca ∘ Sum.inl)
    let q := (fun i j => (A i j : ℝ)) *ᵥ (cb ∘ Sum.inl)
    let eB := (fun i j => (B i j : ℝ)) *ᵥ (ca ∘ Sum.inr)
    let qB := (fun i j => (B i j : ℝ)) *ᵥ (cb ∘ Sum.inr)
    have he : e ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := ⟨_, rfl⟩
    have hq : q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := ⟨_, rfl⟩
    have heB : eB ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) := ⟨_, rfl⟩
    have hqB : qB ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) := ⟨_, rfl⟩
    have hea : e + eB = a := by
      change (C.map (Rat.castHom ℝ)) *ᵥ ca = a at hSa
      dsimp only [C] at hSa
      rw [Matrix.fromCols_map, Matrix.fromCols_mulVec] at hSa
      exact hSa
    have hqb : q + qB = b := by
      change (C.map (Rat.castHom ℝ)) *ᵥ cb = b at hSb
      dsimp only [C] at hSb
      rw [Matrix.fromCols_map, Matrix.fromCols_mulVec] at hSb
      exact hSb
    refine ⟨e, q, he, hq, ?_,
      real_matrix_denominator_grid A m _ (realDenominatorGrid_comp m _ hgrid Sum.inl),
      Submodule.sub_mem _ (Submodule.sub_mem _ hu he) hq, ?_⟩
    · calc
        ‖e‖ ≤ Real.exp ((p + 2) ^ 3) * ‖ca ∘ Sum.inl‖ := hnorm _
        _ ≤ Real.exp ((p + 2) ^ 3) *
            (Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) :=
          mul_le_mul_of_nonneg_left ((pi_norm_restriction_le ca Sum.inl).trans hslow)
            (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_div_assoc, ← Real.exp_add]
          congr 2
          ring
    · have heq : u - e - q = v + eB + qB := by
        rw [← hea, ← hqb] at hdiff
        have hu' : u = (e + eB) + (q + qB) + v := (sub_eq_iff_eq_add).mp hdiff
        rw [hu']
        abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ hv heB) hqB

end Erdos3

end

section

namespace Erdos3

theorem exists_common_intersection_corrections
    {ι κ ν σ : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (β e₁ e₂ q₁ q₂ : ι → ℝ),
        β - e₁ - q₁ ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) →
        β - e₂ - q₂ ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) →
        ‖e₁‖ ≤ Real.exp p / monomialScale T α →
        ‖e₂ - e₁‖ ≤ Real.exp p / monomialScale T α →
        q₁ ∈ realDenominatorGrid l → q₂ ∈ realDenominatorGrid l →
        ∃ e q : ι → ℝ,
          ‖e‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) /
            monomialScale T α ∧ q ∈ realDenominatorGrid m ∧
          β - e - q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ⊓
            LinearMap.range (Matrix.mulVecLin (fun i j => (B i j : ℝ))) := by
  obtain ⟨m, hm, hmp, hsolve⟩ := exists_image_intersection_corrections A B hH hl hA hB hp
    hι hcols hHp hlp T hT
  refine ⟨l * m, Nat.mul_pos hl hm, ?_, dvd_mul_right l m, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hlp hmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  · intro α hα β e₁ e₂ q₁ q₂ h₁ h₂ he₁ he₂ hq₁ hq₂
    have hdiff : (β - e₁ - q₁) - (β - e₂ - q₂) = (e₂ - e₁) + (q₂ - q₁) := by abel
    obtain ⟨e, q, _, _, he, hq, hrem⟩ := hsolve α hα (e₂ - e₁) (q₂ - q₁)
      (β - e₁ - q₁) (β - e₂ - q₂) h₁ h₂ he₂
      (realDenominatorGrid_sub l q₂ q₁ hq₂ hq₁) hdiff
    refine ⟨e₁ + e, q₁ + q, ?_, ?_, ?_⟩
    · calc
        ‖e₁ + e‖ ≤ ‖e₁‖ + ‖e‖ := norm_add_le _ _
        _ ≤ Real.exp p / monomialScale T α +
            Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α :=
          add_le_add he₁ he
        _ = _ := (add_div _ _ _).symm
    · simpa only [sub_neg_eq_add] using
        realDenominatorGrid_sub_product l m q₁ (-q) hq₁ (realDenominatorGrid_neg m hq)
    · have heq : β - (e₁ + e) - (q₁ + q) = (β - e₁ - q₁) - e - q := by abel
      rwa [heq]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_basis_intersection_correction
    {μ κ ν σ L : Type*} [Fintype μ] [Fintype κ] [Fintype ν]
    [LieRing L] [LieAlgebra ℚ L]
    (b : Basis μ ℚ L) (U V : Submodule ℚ L) (v : κ → L) (w : ν → L)
    (hv : Submodule.span ℚ (Set.range v) = U) (hw : Submodule.span ℚ (Set.range w) = V)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ a i, RationalHeightLE (b.repr (v a) i) H)
    (hwH : ∀ a i, RationalHeightLE (b.repr (w a) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (x e q : ℝ ⊗[ℚ] L),
        x - e - q ∈ U.baseChange ℝ → x ∈ V.baseChange ℝ →
        ‖(b.baseChange ℝ).equivFun e‖ ≤ Real.exp p / monomialScale T α →
        (b.baseChange ℝ).equivFun q ∈ realDenominatorGrid l →
        ∃ E Q : ℝ ⊗[ℚ] L,
          ‖(b.baseChange ℝ).equivFun E‖ ≤
            (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) / monomialScale T α ∧
          (b.baseChange ℝ).equivFun Q ∈ realDenominatorGrid m ∧
          x - E - Q ∈ (U ⊓ V).baseChange ℝ := by
  let B := (b.baseChange ℝ).equivFun
  let A : Matrix μ κ ℚ := fun i a => b.repr (v a) i
  let C : Matrix μ ν ℚ := fun i a => b.repr (w a) i
  have hU (x : ℝ ⊗[ℚ] L) : x ∈ U.baseChange ℝ ↔
      B x ∈ LinearMap.range (Matrix.mulVecLin (fun i a => (A i a : ℝ))) := by
    rw [← real_span_rational_family U v hv, real_span_family_mem_iff_coordinates b v,
      real_column_span_mem_iff A]
  have hV (x : ℝ ⊗[ℚ] L) : x ∈ V.baseChange ℝ ↔
      B x ∈ LinearMap.range (Matrix.mulVecLin (fun i a => (C i a : ℝ))) := by
    rw [← real_span_rational_family V w hw, real_span_family_mem_iff_coordinates b w,
      real_column_span_mem_iff C]
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_common_intersection_corrections A C hH hl
    (fun i a => hvH a i) (fun i a => hwH a i) hp hμ hcols hHp hlp T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro α hα x e q hxU hxV he hq
  have hu : B x - B e - B q ∈
      LinearMap.range (Matrix.mulVecLin (fun i a => (A i a : ℝ))) := by
    simpa only [map_sub] using (hU (x - e - q)).mp hxU
  have hz : B x - 0 - 0 ∈
      LinearMap.range (Matrix.mulVecLin (fun i a => (C i a : ℝ))) := by
    simpa only [sub_zero] using (hV x).mp hxV
  obtain ⟨E, Q, hE, hQ, hmem⟩ := hsolve α hα (B x) (B e) 0 (B q) 0 hu hz he
    (by simpa only [zero_sub, norm_neg] using he) hq (realDenominatorGrid_zero l)
  refine ⟨B.symm E, B.symm Q, ?_, ?_, ?_⟩
  · change ‖B (B.symm E)‖ ≤ _
    rw [B.apply_symm_apply]
    exact hE
  · change B (B.symm Q) ∈ _
    rw [B.apply_symm_apply]
    exact hQ
  · rw [realification_inf]
    constructor
    · apply (hU _).mpr
      rw [map_sub, map_sub, B.apply_symm_apply, B.apply_symm_apply]
      exact hmem.1
    · apply (hV _).mpr
      rw [map_sub, map_sub, B.apply_symm_apply, B.apply_symm_apply]
      exact hmem.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FreeWeightedNilpotentLieAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3

def FreeWeightedNilpotentLieAlgebra (X : Type*) (s : ℕ) (w : X → ℕ) :=
  FreeNilpotentLieAlgebra X s ⧸ FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1)

namespace FreeWeightedNilpotentLieAlgebra

variable (X : Type*) (s : ℕ) (w : X → ℕ)

noncomputable instance instLieRing : LieRing (FreeWeightedNilpotentLieAlgebra X s w) :=
  inferInstanceAs (LieRing (FreeNilpotentLieAlgebra X s ⧸
    FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1)))

noncomputable instance instLieAlgebra : LieAlgebra ℚ (FreeWeightedNilpotentLieAlgebra X s w) :=
  inferInstanceAs (LieAlgebra ℚ (FreeNilpotentLieAlgebra X s ⧸
    FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1)))

noncomputable def mk : FreeNilpotentLieAlgebra X s →ₗ⁅ℚ⁆ FreeWeightedNilpotentLieAlgebra X s w :=
  lieQuotientMap (FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1))

theorem mk_surjective : Function.Surjective (mk X s w) := lieQuotientMap_surjective _

theorem mk_eq_zero (x : FreeNilpotentLieAlgebra X s) :
    mk X s w x = 0 ↔ x ∈ FreeNilpotentLieAlgebra.weightedLayer X s w (s + 1) :=
  lieQuotientMap_eq_zero _ x

theorem lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ (FreeWeightedNilpotentLieAlgebra X s w)
      (FreeWeightedNilpotentLieAlgebra X s w) s = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (FreeNilpotentLieAlgebra.lowerCentralSeries_eq_bot X s) _

noncomputable def of (x : X) : FreeWeightedNilpotentLieAlgebra X s w :=
  mk X s w (FreeNilpotentLieAlgebra.of X s x)

noncomputable def filtration (hw : ∀ i, 0 < w i) :
    NilpotentLieFiltration (FreeWeightedNilpotentLieAlgebra X s w) s where
  layer d := (FreeNilpotentLieAlgebra.weightedLayer X s w d).map (mk X s w).toLinearMap
  antitone := fun _ _ h => Submodule.map_mono (FreeNilpotentLieAlgebra.weightedLayer_antitone X s w h)
  one_eq_top := by
    rw [FreeNilpotentLieAlgebra.weightedLayer_one X s w hw, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (mk_surjective X s w)
  lie_mem := by
    rintro d e x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨⁅a, b⁆, FreeNilpotentLieAlgebra.weightedLayer_lie_mem X s w ha hb, (mk X s w).map_lie a b⟩
  terminal := by
    apply bot_unique
    rintro x ⟨a, ha, rfl⟩
    exact (mk_eq_zero X s w a).mpr ha

theorem of_mem_layer (hw : ∀ i, 0 < w i) (x : X) :
    of X s w x ∈ (filtration X s w hw).layer (w x) :=
  ⟨FreeNilpotentLieAlgebra.of X s x,
    weightedLieUpperSpan_leaf (FreeNilpotentLieAlgebra.of X s) w x, rfl⟩

instance finite [Fintype X] : Module.Finite ℚ (FreeWeightedNilpotentLieAlgebra X s w) :=
  Module.Finite.of_surjective (mk X s w).toLinearMap (mk_surjective X s w)

theorem finrank_le [Fintype X] :
    Module.finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w) ≤ (s + 1) * (Fintype.card X + 1) ^ s :=
  (LinearMap.finrank_le_finrank_of_surjective (mk_surjective X s w)).trans
    (FreeNilpotentLieAlgebra.finrank_le X s)

end FreeWeightedNilpotentLieAlgebra

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeWeightedModelBounds
noncomputable section
namespace OAI

section

namespace Erdos3.FreeWeightedNilpotentLieAlgebra

variable (X : Type*) [Fintype X] (s : ℕ) (w : X → ℕ)

noncomputable def layerGenerators (d : ℕ) : Finset (FreeWeightedNilpotentLieAlgebra X s w) := by
  classical
  exact (FreeNilpotentLieAlgebra.weightedLayerGenerators X s w d).image (mk X s w)

theorem layer_eq_span (hw : ∀ x, 0 < w x) (d : ℕ) :
    (filtration X s w hw).layer d = Submodule.span ℚ (layerGenerators X s w d : Set _) := by
  classical
  change (FreeNilpotentLieAlgebra.weightedLayer X s w d).map (mk X s w).toLinearMap = _
  rw [FreeNilpotentLieAlgebra.weightedLayer_eq_span, Submodule.map_span]
  simp only [layerGenerators, Finset.coe_image]
  rfl

theorem layerGenerators_mem (hw : ∀ x, 0 < w x) (d : ℕ)
    (x : FreeWeightedNilpotentLieAlgebra X s w) (hx : x ∈ layerGenerators X s w d) :
    x ∈ (filtration X s w hw).layer d := by
  rw [layer_eq_span]
  exact Submodule.subset_span hx

noncomputable def layerFamily (hw : ∀ x, 0 < w x) (d : ℕ)
    (x : layerGenerators X s w d) : (filtration X s w hw).layer d :=
  ⟨x.val, layerGenerators_mem X s w hw d x.val x.property⟩

theorem layerFamily_span (hw : ∀ x, 0 < w x) (d : ℕ) :
    Submodule.span ℚ (Set.range (layerFamily X s w hw d)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff _ _).mpr
  have hrange : Set.range (Subtype.val : layerGenerators X s w d →
      FreeWeightedNilpotentLieAlgebra X s w) = (layerGenerators X s w d : Set _) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hrange]
  exact (layer_eq_span X s w hw d).symm

theorem layerGenerators_card_le (d : ℕ) :
    (layerGenerators X s w d).card ≤ (Fintype.card X + 2) ^ (3 ^ s) := by
  classical
  exact Finset.card_image_le.trans (FreeNilpotentLieAlgebra.weightedLayerGenerators_card_le X s w d)

end Erdos3.FreeWeightedNilpotentLieAlgebra

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bounded_free_weighted_quotient (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (w : X → ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
      ∃ e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
        (∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
        (∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
          rationalLogHeight (e.repr x i) ≤ (p + C) ^ C) ∧
        ∃ d : ℕ, d ≤ finrank ℚ (FreeNilpotentLieAlgebra X s) ∧ (d : ℝ) ≤ (p + C) ^ C ∧
          ∃ b : Basis (Fin d) ℚ (FreeWeightedNilpotentLieAlgebra X s w),
            ∃ D : Matrix (Fin d) (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ,
              ∃ S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) (Fin d) ℚ,
                LinearMap.toMatrix e b (FreeWeightedNilpotentLieAlgebra.mk X s w).toLinearMap = D ∧
                D * S = 1 ∧
                (∀ i j, rationalLogHeight (D i j) ≤ (p + C) ^ C) ∧
                (∀ i j, rationalLogHeight (S i j) ≤ (p + C) ^ C) ∧
                ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hsource⟩ := exists_free_nilpotent_source_basis s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 3) ^ 51)
  refine ⟨C, hC, ?_⟩
  intro X _ w p hp hX
  classical
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsum : B + (B + 3) ^ 51 ≤ (p + C) ^ C := by
    simpa [Q, B, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (B + 3) ^ 51)).trans hsum
  have h51 : (B + 3) ^ 51 ≤ (p + C) ^ C := (le_add_of_nonneg_left hB).trans hsum
  have hsmall (k : ℕ) (hk : k ≤ 51) : (B + 1 + 2) ^ k ≤ (p + C) ^ C := by
    rw [show B + 1 + 2 = B + 3 by ring]
    exact (pow_le_pow_right₀ (by linarith only [hB]) hk).trans h51
  obtain ⟨hdim, hcount, e, he, hstructure, hgen⟩ := hsource X p hp hX
  let T := FreeNilpotentLieAlgebra.weightedLayerGenerators X s w (s + 1)
  let I := FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1)
  let v : T → FreeNilpotentLieAlgebra X s := Subtype.val
  have hrange : Set.range v = (T : Set (FreeNilpotentLieAlgebra X s)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule := by
    rw [hrange]
    exact (FreeNilpotentLieAlgebra.weightedLayer_eq_span X s w (s + 1)).symm
  have hcountT : (Fintype.card T : ℝ) ≤ B := by
    have hsub := Finset.card_le_card (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w (s + 1))
    exact (Nat.cast_le.mpr (by simpa only [T, Fintype.card_coe] using hsub)).trans hcount
  obtain ⟨d, hd, b, D, S, hmatrix, hDS, hD, hS, hbracket⟩ :=
    exists_lie_quotient_basis_exp_height e I v hspan (one_le_ceil_exp B)
      (fun i j => rationalHeightLE_ceil_exp (hgen j.val
        (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w (s + 1) j.property) i))
      (fun i j k => rationalHeightLE_ceil_exp (hstructure i j k))
      (show 0 ≤ B + 1 by linarith only [hB])
      (by simpa only [Fintype.card_fin] using hdim.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))
      (hcountT.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))
      (ceil_exp_le_exp_add_one hB)
  have hd' : d ≤ finrank ℚ (FreeNilpotentLieAlgebra X s) := by simpa only [Fintype.card_fin] using hd
  refine ⟨hdim.trans hBC, e, he, fun x hx i => (hgen x hx i).trans hBC,
    d, hd', (Nat.cast_le.mpr hd').trans (hdim.trans hBC), b, D, S, hmatrix, hDS, ?_, ?_, ?_⟩
  · intro i j
    exact ((rationalLogHeight_le_iff _ _).mpr (hD i j)).trans (hsmall 7 (by omega))
  · intro i j
    exact ((rationalLogHeight_le_iff _ _).mpr (hS i j)).trans (hsmall 45 (by omega))
  · intro i j k
    exact ((rationalLogHeight_le_iff _ _).mpr (hbracket i j k)).trans (hsmall 51 (by omega))

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bounded_free_weighted_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (w : X → ℕ)
      (hw : ∀ x, 0 < w x) (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w) : ℝ) ≤ (p + C) ^ C ∧
      ∃ (b : Basis (Fin (finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w))) ℚ
          (FreeWeightedNilpotentLieAlgebra X s w))
        (u : Fin (finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w)) → ℕ),
        Monotone u ∧ (∀ j, u j ≤ s + 1) ∧ IsCentralLieBasis b ∧
        (∀ d, (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).layer d =
          Submodule.span ℚ (b '' {j | d ≤ u j})) ∧
        (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C) ∧
        (∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
          rationalLogHeight (b.repr (FreeWeightedNilpotentLieAlgebra.mk X s w x) i) ≤ (p + C) ^ C) ∧
        ∃ e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ
            (FreeNilpotentLieAlgebra X s),
          (∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
          (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
          ∃ S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s)))
              (Fin (finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w))) ℚ,
            LinearMap.toMatrix e b (FreeWeightedNilpotentLieAlgebra.mk X s w).toLinearMap * S = 1 ∧
            ∀ i j, rationalLogHeight (S i j) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hquotient⟩ := exists_bounded_free_weighted_quotient s
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let P₀ := (B₀ + 2) ^ 4
  let Q₀ := P₀ + (P₀ + 3) ^ 5
  let R₀ := (Q₀ + 2) ^ 4 + (P₀ + 3) ^ 11 + B₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R₀ + (R₀ + 3) ^ 5)
  refine ⟨C, hC, ?_⟩
  intro X _ w hw p hp hX
  classical
  let B := (p + a) ^ a
  let P := (B + 2) ^ 4
  let Q := P + (P + 3) ^ 5
  let R := (Q + 2) ^ 4 + (P + 3) ^ 11 + B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hBP : B ≤ P := le_power_budget hB (by norm_num : 1 ≤ (4 : ℕ))
  have hPQ : P ≤ Q := le_add_of_nonneg_right (by positivity)
  have hIQ : (P + 3) ^ 5 ≤ Q := le_add_of_nonneg_left hP
  have hBR : B ≤ R := le_add_of_nonneg_left (by positivity)
  have hR : 0 ≤ R := hB.trans hBR
  have hprojectionR : (Q + 2) ^ 4 ≤ R :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (P + 3) ^ 11)).trans
      (le_add_of_nonneg_right hB)
  have hstructureR : (P + 3) ^ 11 ≤ R :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (Q + 2) ^ 4)).trans
      (le_add_of_nonneg_right hB)
  have hsum : R + (R + 3) ^ 5 ≤ (p + C) ^ C := by
    simpa [B₀, P₀, Q₀, R₀, B, P, Q, R, Polynomial.eval₂_pow] using hbudget p hp
  have hRC : R ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (R + 3) ^ 5)).trans hsum
  have hSC : (R + 3) ^ 5 ≤ (p + C) ^ C := (le_add_of_nonneg_left hR).trans hsum
  obtain ⟨hdim, e, he, hgen, d, hd, hdimq, q, D, _, hmatrix, _, hD, _, hc⟩ :=
    hquotient X w p hp hX
  have hdimq' : (finrank ℚ (FreeWeightedNilpotentLieAlgebra X s w) : ℝ) ≤ B := by
    simpa only [finrank_eq_card_basis q, Fintype.card_fin] using hdimq
  have htree (x : FreeNilpotentLieAlgebra X s)
      (hx : x ∈ FreeNilpotentLieAlgebra.treeGenerators X s) (j : Fin d) :
      rationalLogHeight (q.repr (FreeWeightedNilpotentLieAlgebra.mk X s w x) j) ≤ P := by
    apply linearMap_coordinate_logHeight e q
      (FreeWeightedNilpotentLieAlgebra.mk X s w).toLinearMap hB
      (by simpa only [Fintype.card_fin] using hdim) ?_ x (hgen x hx)
    intro i j
    have h := hD j i
    rw [← hmatrix, LinearMap.toMatrix_apply] at h
    exact h
  let F := FreeWeightedNilpotentLieAlgebra.filtration X s w hw
  let v (i : Fin (s + 1)) := FreeWeightedNilpotentLieAlgebra.layerFamily X s w hw (i.val + 1)
  have hv (i : Fin (s + 1)) (x : FreeWeightedNilpotentLieAlgebra.layerGenerators X s w (i.val + 1))
      (j : Fin d) : rationalLogHeight (q.repr (v i x : FreeWeightedNilpotentLieAlgebra X s w) j) ≤ P := by
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp x.property
    change rationalLogHeight (q.repr x.val j) ≤ P
    rw [← hxy]
    exact htree y (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w (i.val + 1) hy) j
  obtain ⟨b, u, hu, hub, hcentral, hlayer, _, hinverse, hstructure⟩ :=
    F.exists_bounded_sorted_adapted_basis_logHeight q v
      (fun i => FreeWeightedNilpotentLieAlgebra.layerFamily_span X s w hw (i.val + 1))
      hP (by simpa only [Fintype.card_fin] using hdimq.trans hBP) hv
      (fun i j k => (hc i j k).trans hBP)
  have htree' (x : FreeNilpotentLieAlgebra X s)
      (hx : x ∈ FreeNilpotentLieAlgebra.treeGenerators X s) (j) :
      rationalLogHeight (b.repr (FreeWeightedNilpotentLieAlgebra.mk X s w x) j) ≤ R := by
    apply le_trans _ hprojectionR
    exact linearMap_coordinate_logHeight q b (LinearMap.id) hQ
      (by simpa only [Fintype.card_fin] using hdimq.trans (hBP.trans hPQ))
      (fun i k => (hinverse i k).trans hIQ)
      (FreeWeightedNilpotentLieAlgebra.mk X s w x) (fun i => (htree x hx i).trans hPQ) j
  let A := LinearMap.toMatrix e b (FreeWeightedNilpotentLieAlgebra.mk X s w).toLinearMap
  have hA (i j) : rationalLogHeight (A i j) ≤ R := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact htree' (e j) (he j) i
  obtain ⟨S, hAS, hS⟩ := exists_rational_section_exp_height A
    (basisMatrix_surjective e b (FreeWeightedNilpotentLieAlgebra.mk X s w).toLinearMap
      (FreeWeightedNilpotentLieAlgebra.mk_surjective X s w))
    (one_le_ceil_exp R) (fun i j => rationalHeightLE_ceil_exp (hA i j))
    (hR.trans (le_add_of_nonneg_right zero_le_one))
    (by simpa only [Fintype.card_fin] using (hdimq'.trans
      (hBR.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))))
    (ceil_exp_le_exp_add_one hR)
  refine ⟨hdimq'.trans (hBR.trans hRC), b, u, hu, hub, hcentral, hlayer,
    fun i j k => (hstructure i j k).trans (hstructureR.trans hRC),
    fun x hx j => (htree' x hx j).trans hRC, e, he, hdim.trans (hBR.trans hRC), S, hAS, ?_⟩
  intro i j
  apply le_trans ((rationalLogHeight_le_iff _ _).mpr (hS i j))
  simpa only [show R + 1 + 2 = R + 3 by ring] using hSC

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreeRankAdaptedBasis
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (e : Basis ι ℚ L)

theorem exists_bounded_rank_adapted_basis
    {η : Fin (s + 1) → Fin (s + 1) → Type*}
    (v : ∀ i j, η i j → F.layer i.val j.val)
    (hspan : ∀ i j, Submodule.span ℚ (Set.range (v i j)) = ⊤) {H : ℕ}
    (hv : ∀ i j a k, RationalHeightLE (e.repr (v i j a : L) k) H) :
    ∃ b : Basis (Fin (finrank ℚ L)) ℚ L,
      IsCentralLieBasis b ∧ (∀ a k, RationalHeightLE (e.repr (b a) k) H) ∧
      ∀ i j, ∃ c ≤ finrank ℚ L, F.layer i j = basisTail b c := by
  let := e.finiteDimensional_of_finite
  let N := (s + 1) * (s + 1)
  let S : Set L := {x | ∀ k, RationalHeightLE (e.repr x k) H}
  let P : Fin (N + 1) → Submodule ℚ L := fun n => F.rankFlag n.val
  have hP : Antitone P := fun _ _ h => F.rankFlag_antitone h
  have hSP (n : Fin (N + 1)) : Submodule.span ℚ (S ∩ (P n : Set L)) = P n := by
    by_cases hn : n.val < (s + 1) * (s + 1)
    · obtain ⟨hi, hj⟩ := rankFlag_decode_lt hn
      let i : Fin (s + 1) := ⟨n.val / (s + 1), Nat.lt_succ_of_le hi⟩
      let j : Fin (s + 1) := ⟨n.val % (s + 1), Nat.lt_succ_of_le hj⟩
      exact span_inter_eq_of_spanning_family _ (v i j) (hspan i j) S (hv i j)
    · have heq : n.val = (s + 1) * (s + 1) := by dsimp only [N] at n; omega
      change Submodule.span ℚ (S ∩ (F.rankFlag n.val : Set L)) = F.rankFlag n.val
      rw [heq, F.rankFlag_terminal]
      exact le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.2)) bot_le
  have hS : Submodule.span ℚ S = ⊤ := by
    apply top_unique
    calc
      ⊤ = P 0 := F.rankFlag_zero.symm
      _ = Submodule.span ℚ (S ∩ (P 0 : Set L)) := (hSP 0).symm
      _ ≤ Submodule.span ℚ S := Submodule.span_mono Set.inter_subset_left
  obtain ⟨b, w, hw, _, hb, hflag⟩ := exists_sorted_flag_basis_from_spanning_set P hP S hS hSP
  refine ⟨b, centralLieBasis_of_finite_flag F.rankFlag b w F.rankFlag_zero F.rankFlag_terminal
    (fun _ {_ _} hy => F.rankFlag_lie_mem hy) hw hflag, hb, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := F.layer_eq_rankFlag i j
  exact ⟨weightCut w k.val, weightCut_le w k.val,
    hk.trans ((hflag k).trans (span_weight_gt_eq_basisTail b w hw k.val))⟩

theorem exists_rank_adapted_basis_logHeight
    {η : Fin (s + 1) → Fin (s + 1) → Type*}
    (v : ∀ i j, η i j → F.layer i.val j.val)
    (hspan : ∀ i j, Submodule.span ℚ (Set.range (v i j)) = ⊤)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hv : ∀ i j a k, rationalLogHeight (e.repr (v i j a : L) k) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ L)) ℚ L,
      IsCentralLieBasis b ∧
      (∀ i j, ∃ c ≤ finrank ℚ L, F.layer i j = basisTail b c) ∧
      (∀ j i, rationalLogHeight (e.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (e i) j) ≤ (p + 3) ^ 5) ∧
      ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11 := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := hp.trans (le_add_of_nonneg_right zero_le_one)
  have hd1 : (Fintype.card ι : ℝ) ≤ p + 1 := hd.trans (le_add_of_nonneg_right zero_le_one)
  have hr : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis e] using hd1
  obtain ⟨b, hcentral, hb, hlayer⟩ := F.exists_bounded_rank_adapted_basis e v hspan
    (fun i j a k => rationalHeightLE_ceil_exp (hv i j a k))
  have hinverse := inverse_basis_entries_height e b hH hb
  have hstructure := basis_change_structure_height e b hH hb
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
  refine ⟨b, hcentral, hlayer, fun j i => rationalLogHeight_le_of_height (hb j i) hHp, ?_, ?_⟩
  · intro i j
    apply rationalLogHeight_le_of_height (hinverse i j)
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      rationalSolveHeight_le_budget (Fintype.card (Fin (finrank ℚ L))) H hp1 hr hHp
  · intro i j k
    apply rationalLogHeight_le_of_height (hstructure i j k)
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      rationalLieStructureHeight_inverse_budget (Fintype.card ι)
        (Fintype.card (Fin (finrank ℚ L))) H hp1 hd1 hr hHp

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeWeightedEvaluationBounds
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : X → ℕ) (f : X → L)
  (hf : ∀ x, f x ∈ F.layer (w x))

include hf in
theorem FreeNilpotentLieAlgebra.lift_weightedLayer {d : ℕ} {x : FreeNilpotentLieAlgebra X s}
    (hx : x ∈ FreeNilpotentLieAlgebra.weightedLayer X s w d) :
    FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot x ∈ F.layer d :=
  weightedLieUpperSpan_le_comap F (FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot)
    (FreeNilpotentLieAlgebra.of X s) w
    (fun i => by rw [FreeNilpotentLieAlgebra.lift_of]; exact hf i) d hx

namespace FreeWeightedNilpotentLieAlgebra

noncomputable def lift : FreeWeightedNilpotentLieAlgebra X s w →ₗ⁅ℚ⁆ L :=
  lieQuotientDescend (FreeNilpotentLieAlgebra.weightedLayerIdeal X s w (s + 1))
    (FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot)
    (fun x hx => by
      have h := FreeNilpotentLieAlgebra.lift_weightedLayer F w f hf hx
      simpa only [F.terminal, Submodule.mem_bot] using h)

theorem lift_mk (x : FreeNilpotentLieAlgebra X s) :
    lift F w f hf (mk X s w x) = FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot x := rfl

@[simp] theorem lift_of (x : X) : lift F w f hf (of X s w x) = f x :=
  FreeNilpotentLieAlgebra.lift_of f F.lowerCentralSeries_eq_bot x

theorem lift_mem_layer (hw : ∀ i, 0 < w i) {d : ℕ} {x : FreeWeightedNilpotentLieAlgebra X s w}
    (hx : x ∈ (filtration X s w hw).layer d) : lift F w f hf x ∈ F.layer d := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact FreeNilpotentLieAlgebra.lift_weightedLayer F w f hf ha

theorem hom_ext {φ ψ : FreeWeightedNilpotentLieAlgebra X s w →ₗ⁅ℚ⁆ L}
    (h : ∀ x, φ (of X s w x) = ψ (of X s w x)) : φ = ψ := by
  have heq : φ.comp (mk X s w) = ψ.comp (mk X s w) := FreeNilpotentLieAlgebra.hom_ext h
  apply LieHom.ext
  intro x
  obtain ⟨a, rfl⟩ := mk_surjective X s w x
  exact LieHom.congr_fun heq a

end FreeWeightedNilpotentLieAlgebra

end Erdos3

end

section

namespace Erdos3.FreeWeightedNilpotentLieAlgebra

open Module
open scoped Matrix

variable {X ι κ L : Type*} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lift_basis_matrix_logHeight
    (F : NilpotentLieFiltration L s) (w : X → ℕ) (f : X → L)
    (hf : ∀ x, f x ∈ F.layer (w x))
    (e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s))
    (he : ∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s)
    (b : Basis κ ℚ (FreeWeightedNilpotentLieAlgebra X s w)) (t : Basis ι ℚ L)
    (S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) κ ℚ)
    (hS : LinearMap.toMatrix e b (mk X s w).toLinearMap * S = 1)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ p)
    (ht : (Fintype.card ι : ℝ) ≤ p)
    (hSH : ∀ i j, rationalLogHeight (S i j) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants t i j k) ≤ p)
    (hg : ∀ x i, rationalLogHeight (t.repr (f x) i) ≤ p) (i : ι) (j : κ) :
    rationalLogHeight (LinearMap.toMatrix b t (lift F w f hf).toLinearMap i j) ≤
      ((p + 3) ^ (6 * s + 2) + p + 2) ^ 4 := by
  classical
  let R := (p + 3) ^ (6 * s + 2) + p
  have hpR : p ≤ R := le_add_of_nonneg_left (by positivity)
  have hpowR : (p + 3) ^ (6 * s + 2) ≤ R := le_add_of_nonneg_right hp
  let σ := Matrix.toLin b e S
  have hσ : mk X s w (σ (b j)) = b j := basisMatrix_section e b (mk X s w).toLinearMap S hS (b j)
  have hcoord (k) : e.repr (σ (b j)) k = S k j := by
    simpa only [σ, LinearMap.toMatrix_toLin] using
      (LinearMap.toMatrix_apply b e (Matrix.toLin b e S) k j).symm
  rw [LinearMap.toMatrix_apply]
  have heval : lift F w f hf (b j) =
      FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot (σ (b j)) := by
    calc
      _ = lift F w f hf (mk X s w (σ (b j))) := congrArg (lift F w f hf) hσ.symm
      _ = _ := lift_mk F w f hf (σ (b j))
  change rationalLogHeight (t.repr (lift F w f hf (b j)) i) ≤ (R + 2) ^ 4
  rw [heval]
  apply linearMap_coordinate_logHeight e t
    (FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot).toLinearMap (hp.trans hpR)
    (by simpa only [Fintype.card_fin] using hn.trans hpR) ?_ (σ (b j)) ?_ i
  · intro u v
    have h := FreeNilpotentLieAlgebra.lift_basis_matrix_logHeight t f
      F.lowerCentralSeries_eq_bot e he hp ht hc hg v u
    apply le_trans _ hpowR
    simpa only [LinearMap.toMatrix_apply] using h
  · intro k
    rw [hcoord]
    exact (hSH k j).trans hpR

end Erdos3.FreeWeightedNilpotentLieAlgebra

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FreeWeightedRankGenerators
noncomputable section
namespace OAI

section

namespace Erdos3.FreeWeightedNilpotentLieAlgebra

open Module

variable (X : Type*) [Fintype X] (s : ℕ) (w : X → ℕ)

abbrev RankAlphabet := Σ i : Fin (s + 1), layerGenerators X s w (i.val + 1)

def rankAlphabetWeight (a : RankAlphabet X s w) : ℕ := a.1.val + 1

noncomputable def rankAlphabetVector (a : RankAlphabet X s w) : FreeWeightedNilpotentLieAlgebra X s w := a.2.val

theorem rankAlphabetWeight_pos (a : RankAlphabet X s w) : 0 < rankAlphabetWeight X s w a := Nat.succ_pos _

theorem rankAlphabetVector_mem (hw : ∀ x, 0 < w x) (a : RankAlphabet X s w) :
    rankAlphabetVector X s w a ∈ (filtration X s w hw).layer (rankAlphabetWeight X s w a) :=
  layerGenerators_mem X s w hw _ a.2.val a.2.property

theorem rankAlphabet_card_le : Fintype.card (RankAlphabet X s w) ≤
    (s + 1) * (Fintype.card X + 2) ^ (3 ^ s) := by
  classical
  simp only [RankAlphabet, Fintype.card_sigma, Fintype.card_coe]
  calc
    _ ≤ ∑ _i : Fin (s + 1), (Fintype.card X + 2) ^ (3 ^ s) :=
      Finset.sum_le_sum (fun i _ => layerGenerators_card_le X s w (i.val + 1))
    _ = _ := by simp

theorem rankAlphabet_spans_layer (hw : ∀ x, 0 < w x) (d : ℕ) (hd : 0 < d) :
    (filtration X s w hw).layer d ≤ Submodule.span ℚ
      (rankAlphabetVector X s w '' {a | rankAlphabetWeight X s w a = d}) := by
  by_cases hds : d ≤ s + 1
  · let j : Fin (s + 1) := ⟨d - 1, by omega⟩
    have hj : j.val + 1 = d := by dsimp only [j]; omega
    rw [layer_eq_span]
    apply Submodule.span_mono
    intro x hx
    have hx' : x ∈ layerGenerators X s w (j.val + 1) := by simpa only [hj, Finset.mem_coe] using hx
    exact ⟨⟨j, ⟨x, hx'⟩⟩, hj, rfl⟩
  · have hbot : (filtration X s w hw).layer d = ⊥ := by
      apply bot_unique
      exact ((filtration X s w hw).antitone (by omega : s + 1 ≤ d)).trans
        (filtration X s w hw).terminal.le
    rw [hbot]
    exact bot_le

noncomputable def topRankGenerators (k : ℕ) : Finset (FreeWeightedNilpotentLieAlgebra X s w) :=
  finiteWeightedLieValues (rankAlphabetVector X s w) (rankAlphabetWeight X s w) s k

theorem topRankGenerators_span (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule.span ℚ (topRankGenerators X s w k : Set _) = (filtration X s w hw).rankLayer s k := by
  rw [(filtration X s w hw).rankLayer_eq_weighted_tree_span
    (rankAlphabetVector X s w) (rankAlphabetWeight X s w) (rankAlphabetWeight_pos X s w)
    (rankAlphabetVector_mem X s w hw) (rankAlphabet_spans_layer X s w hw)]
  rw [(filtration X s w hw).terminal, bot_sup_eq,
    weightedLieTreeSpan_eq_finite_span _ _ (rankAlphabetWeight_pos X s w)]
  rfl

theorem topRankGenerators_card_le (k : ℕ) :
    (topRankGenerators X s w k).card ≤
      ((s + 1) * (Fintype.card X + 2) ^ (3 ^ s) + 2) ^ (3 ^ s) :=
  (finiteWeightedLieValues_card_le (rankAlphabetVector X s w) (rankAlphabetWeight X s w) s k).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (rankAlphabet_card_le X s w) 2) _)

theorem topRankGenerators_logHeight {ι : Type*} [Fintype ι]
    (e : Basis ι ℚ (FreeWeightedNilpotentLieAlgebra X s w)) {p : ℝ}
    (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (hgen : ∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
      rationalLogHeight (e.repr (mk X s w x) i) ≤ p)
    (k : ℕ) (x : FreeWeightedNilpotentLieAlgebra X s w) (hx : x ∈ topRankGenerators X s w k) (i : ι) :
    rationalLogHeight (e.repr x i) ≤ (p + 3) ^ (6 * s + 2) := by
  classical
  have hv (a : RankAlphabet X s w) (j : ι) :
      rationalLogHeight (e.repr (rankAlphabetVector X s w a) j) ≤ p := by
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp a.2.property
    change rationalLogHeight (e.repr a.2.val j) ≤ p
    rw [← hya]
    exact hgen y (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w _ hy) j
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have hraw := finiteLieTrees_coordinate_height e (rankAlphabetVector X s w)
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
    (fun a j => rationalHeightLE_ceil_exp (hv a j)) s a (Finset.mem_filter.mp ha).1 i
  apply rationalLogHeight_le_of_height hraw
  simpa only [show p + 1 + 2 = p + 3 by ring] using
    lieTreeHeight_le_exp (Fintype.card ι) ⌈Real.exp p⌉₊ s
      (hp.trans (le_add_of_nonneg_right zero_le_one))
      (hd.trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hp)

end Erdos3.FreeWeightedNilpotentLieAlgebra

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FreeDegreeRankAdaptedBounds
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def quotientLie (I : LieIdeal ℚ L) {t : ℕ} (ht : t ≤ s)
    (hI : F.layer s (t + 1) ≤ I.toSubmodule) : DegreeRankLieFiltration (L ⧸ I) s t where
  rank_le_degree := ht
  layer d i := (F.layer d i).map (lieQuotientMap I).toLinearMap
  lex_antitone := fun h => Submodule.map_mono (F.lex_antitone h)
  one_eq_top := by
    rw [F.one_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (lieQuotientMap_surjective I)
  rank_zero_eq_one := fun d => congrArg (Submodule.map (lieQuotientMap I).toLinearMap)
    (F.rank_zero_eq_one d)
  overshoot := fun d i h => congrArg (Submodule.map (lieQuotientMap I).toLinearMap)
    (F.overshoot d i h)
  lie_mem := by
    rintro d e i j x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨⁅a, b⁆, F.lie_mem ha hb, (lieQuotientMap I).map_lie a b⟩
  terminal := by
    apply bot_unique
    rintro x ⟨a, ha, rfl⟩
    exact (lieQuotientMap_eq_zero I a).mpr (hI ha)

theorem quotientLie_mem (I : LieIdeal ℚ L) {t : ℕ} (ht : t ≤ s)
    (hI : F.layer s (t + 1) ≤ I.toSubmodule) {d i : ℕ} {x : L}
    (hx : x ∈ F.layer d i) :
    lieQuotientMap I x ∈ (F.quotientLie I ht hI).layer d i := ⟨x, hx, rfl⟩

def quotientRank (t : ℕ) (ht : t ≤ s) :
    DegreeRankLieFiltration (L ⧸ F.layerIdeal s (t + 1)) s t :=
  F.quotientLie (F.layerIdeal s (t + 1)) ht le_rfl

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3

def FreeDegreeRankLieAlgebra (X : Type*) (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x) :=
  FreeWeightedNilpotentLieAlgebra X s w ⧸
    (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1)

namespace FreeDegreeRankLieAlgebra

variable (X : Type*) (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x)

noncomputable instance instLieRing : LieRing (FreeDegreeRankLieAlgebra X s r w hw) :=
  inferInstanceAs (LieRing (FreeWeightedNilpotentLieAlgebra X s w ⧸
    (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1)))

noncomputable instance instLieAlgebra : LieAlgebra ℚ (FreeDegreeRankLieAlgebra X s r w hw) :=
  inferInstanceAs (LieAlgebra ℚ (FreeWeightedNilpotentLieAlgebra X s w ⧸
    (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1)))

noncomputable def mk : FreeWeightedNilpotentLieAlgebra X s w →ₗ⁅ℚ⁆ FreeDegreeRankLieAlgebra X s r w hw :=
  lieQuotientMap ((FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1))

theorem mk_surjective : Function.Surjective (mk X s r w hw) := lieQuotientMap_surjective _

noncomputable def projection : FreeNilpotentLieAlgebra X s →ₗ⁅ℚ⁆ FreeDegreeRankLieAlgebra X s r w hw :=
  (mk X s r w hw).comp (FreeWeightedNilpotentLieAlgebra.mk X s w)

theorem projection_surjective : Function.Surjective (projection X s r w hw) :=
  (mk_surjective X s r w hw).comp (FreeWeightedNilpotentLieAlgebra.mk_surjective X s w)

theorem mk_eq_zero (x : FreeWeightedNilpotentLieAlgebra X s w) :
    mk X s r w hw x = 0 ↔
      x ∈ (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).rankLayer s (r + 1) :=
  lieQuotientMap_eq_zero _ x

theorem lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ (FreeDegreeRankLieAlgebra X s r w hw)
      (FreeDegreeRankLieAlgebra X s r w hw) s = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (FreeWeightedNilpotentLieAlgebra.lowerCentralSeries_eq_bot X s w) _

noncomputable def of (x : X) : FreeDegreeRankLieAlgebra X s r w hw :=
  mk X s r w hw (FreeWeightedNilpotentLieAlgebra.of X s w x)

noncomputable def filtration (hr : r ≤ s) : DegreeRankLieFiltration (FreeDegreeRankLieAlgebra X s r w hw) s r :=
  (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.quotientRank r hr

theorem of_mem_layer (hr : r ≤ s) (x : X) :
    of X s r w hw x ∈ (filtration X s r w hw hr).layer (w x) 1 := by
  refine ⟨FreeWeightedNilpotentLieAlgebra.of X s w x, ?_, rfl⟩
  change FreeWeightedNilpotentLieAlgebra.of X s w x ∈
    (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).rankLayer (w x) 1
  rw [NilpotentLieFiltration.rankLayer_one]
  exact FreeWeightedNilpotentLieAlgebra.of_mem_layer X s w hw x

instance finite [Fintype X] : Module.Finite ℚ (FreeDegreeRankLieAlgebra X s r w hw) :=
  Module.Finite.of_surjective (mk X s r w hw).toLinearMap (mk_surjective X s r w hw)

theorem finrank_le [Fintype X] :
    Module.finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw) ≤ (s + 1) * (Fintype.card X + 1) ^ s :=
  (LinearMap.finrank_le_finrank_of_surjective (mk_surjective X s r w hw)).trans
    (FreeWeightedNilpotentLieAlgebra.finrank_le X s w)

end FreeDegreeRankLieAlgebra

end Erdos3

end

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (G : DegreeRankLieFiltration L s r) (w : X → ℕ) (hw : ∀ x, 0 < w x)
  (f : X → L) (hf : ∀ x, f x ∈ G.layer (w x) 0)

theorem FreeWeightedNilpotentLieAlgebra.lift_mem_degreeRank {d i : ℕ}
    {x : FreeWeightedNilpotentLieAlgebra X s w}
    (hx : x ∈ (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).rankLayer d i) :
    FreeWeightedNilpotentLieAlgebra.lift G.associatedDegree w f hf x ∈ G.layer d i := by
  apply NilpotentLieFiltration.map_rankLayer
    (FreeWeightedNilpotentLieAlgebra.filtration X s w hw) G
    (FreeWeightedNilpotentLieAlgebra.lift G.associatedDegree w f hf) ?_ hx
  intro d x hx
  exact FreeWeightedNilpotentLieAlgebra.lift_mem_layer G.associatedDegree w f hf hw hx

namespace FreeDegreeRankLieAlgebra

noncomputable def lift : FreeDegreeRankLieAlgebra X s r w hw →ₗ⁅ℚ⁆ L :=
  lieQuotientDescend
    ((FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1))
    (FreeWeightedNilpotentLieAlgebra.lift G.associatedDegree w f hf)
    (fun x hx => by
      have h := FreeWeightedNilpotentLieAlgebra.lift_mem_degreeRank G w hw f hf hx
      simpa only [G.terminal, Submodule.mem_bot] using h)

theorem lift_mk (x : FreeWeightedNilpotentLieAlgebra X s w) :
    lift G w hw f hf (mk X s r w hw x) =
      FreeWeightedNilpotentLieAlgebra.lift G.associatedDegree w f hf x := rfl

theorem lift_projection (x : FreeNilpotentLieAlgebra X s) :
    lift G w hw f hf (projection X s r w hw x) =
      FreeNilpotentLieAlgebra.lift f G.associatedDegree.lowerCentralSeries_eq_bot x := rfl

@[simp] theorem lift_of (x : X) : lift G w hw f hf (of X s r w hw x) = f x :=
  FreeWeightedNilpotentLieAlgebra.lift_of G.associatedDegree w f hf x

theorem lift_mem_layer (hr : r ≤ s) {d i : ℕ} {x : FreeDegreeRankLieAlgebra X s r w hw}
    (hx : x ∈ (filtration X s r w hw hr).layer d i) : lift G w hw f hf x ∈ G.layer d i := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact FreeWeightedNilpotentLieAlgebra.lift_mem_degreeRank G w hw f hf ha

theorem hom_ext {φ ψ : FreeDegreeRankLieAlgebra X s r w hw →ₗ⁅ℚ⁆ L}
    (h : ∀ x, φ (of X s r w hw x) = ψ (of X s r w hw x)) : φ = ψ := by
  have heq : φ.comp (mk X s r w hw) = ψ.comp (mk X s r w hw) :=
    FreeWeightedNilpotentLieAlgebra.hom_ext w h
  apply LieHom.ext
  intro x
  obtain ⟨a, rfl⟩ := mk_surjective X s r w hw x
  exact LieHom.congr_fun heq a

end FreeDegreeRankLieAlgebra

end Erdos3

end

section

namespace Erdos3

namespace FreeWeightedNilpotentLieAlgebra

variable (X : Type*) [Fintype X] (s : ℕ) (w : X → ℕ)

noncomputable def canonicalRankGenerators (d k : ℕ) : Finset (FreeWeightedNilpotentLieAlgebra X s w) := by
  classical
  exact layerGenerators X s w (d + 1) ∪
    finiteWeightedLieValues (rankAlphabetVector X s w) (rankAlphabetWeight X s w) d k

theorem canonicalRankGenerators_span (hw : ∀ x, 0 < w x) (d k : ℕ) :
    Submodule.span ℚ (canonicalRankGenerators X s w d k : Set _) =
      (filtration X s w hw).rankLayer d k := by
  classical
  rw [(filtration X s w hw).rankLayer_eq_weighted_tree_span
    (rankAlphabetVector X s w) (rankAlphabetWeight X s w) (rankAlphabetWeight_pos X s w)
    (rankAlphabetVector_mem X s w hw) (rankAlphabet_spans_layer X s w hw)]
  simp only [canonicalRankGenerators, Finset.coe_union, Submodule.span_union]
  rw [← layer_eq_span X s w hw (d + 1),
    weightedLieTreeSpan_eq_finite_span _ _ (rankAlphabetWeight_pos X s w)]

end FreeWeightedNilpotentLieAlgebra

namespace FreeDegreeRankLieAlgebra

open Module

variable (X : Type*) [Fintype X] (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x)

noncomputable def layerGenerators (d k : ℕ) : Finset (FreeDegreeRankLieAlgebra X s r w hw) := by
  classical
  exact (FreeWeightedNilpotentLieAlgebra.canonicalRankGenerators X s w d k).image (mk X s r w hw)

theorem layer_eq_span (hr : r ≤ s) (d k : ℕ) :
    (filtration X s r w hw hr).layer d k = Submodule.span ℚ (layerGenerators X s r w hw d k : Set _) := by
  classical
  change ((FreeWeightedNilpotentLieAlgebra.filtration X s w hw).rankLayer d k).map
    (mk X s r w hw).toLinearMap = _
  rw [← FreeWeightedNilpotentLieAlgebra.canonicalRankGenerators_span X s w hw d k, Submodule.map_span]
  simp only [layerGenerators, Finset.coe_image]
  rfl

noncomputable def layerFamily (hr : r ≤ s) (d k : ℕ)
    (x : layerGenerators X s r w hw d k) : (filtration X s r w hw hr).layer d k :=
  ⟨x.val, by rw [layer_eq_span]; exact Submodule.subset_span x.property⟩

theorem layerFamily_span (hr : r ≤ s) (d k : ℕ) :
    Submodule.span ℚ (Set.range (layerFamily X s r w hw hr d k)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff _ _).mpr
  have hrange : Set.range (Subtype.val : layerGenerators X s r w hw d k →
      FreeDegreeRankLieAlgebra X s r w hw) = (layerGenerators X s r w hw d k : Set _) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hrange]
  exact (layer_eq_span X s r w hw hr d k).symm

theorem layerGenerators_logHeight {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ (FreeDegreeRankLieAlgebra X s r w hw)) {p : ℝ}
    (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p)
    (hgen : ∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
      rationalLogHeight (b.repr (projection X s r w hw x) i) ≤ p)
    (d k : ℕ) (hd : d ≤ s) (x : FreeDegreeRankLieAlgebra X s r w hw)
    (hx : x ∈ layerGenerators X s r w hw d k) (j : ι) :
    rationalLogHeight (b.repr x j) ≤ (p + 3) ^ (6 * s + 2) := by
  classical
  let H := ⌈Real.exp p⌉₊
  have hv (a : FreeWeightedNilpotentLieAlgebra.RankAlphabet X s w) (i : ι) :
      RationalHeightLE (b.repr (mk X s r w hw (FreeWeightedNilpotentLieAlgebra.rankAlphabetVector X s w a)) i) H := by
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp a.2.property
    change RationalHeightLE (b.repr (mk X s r w hw a.2.val) i) H
    rw [← hza]
    exact rationalHeightLE_ceil_exp
      (hgen z (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w _ hz) i)
  have hraw : RationalHeightLE (b.repr x j) (lieTreeHeight (Fintype.card ι) H s) := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (rationalHeightLE_ceil_exp
        (hgen z (FreeNilpotentLieAlgebra.weightedLayerGenerators_subset X s w _ hz) j)).mono
          (lieTreeHeight_ge_input _ _ _)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      rw [map_lieTreeEval]
      exact (finiteLieTrees_coordinate_height b
        (fun a => mk X s r w hw (FreeWeightedNilpotentLieAlgebra.rankAlphabetVector X s w a))
        (fun i j k => rationalHeightLE_ceil_exp (hc i j k)) hv d a (Finset.mem_filter.mp ha).1 j).mono
          (lieTreeHeight_mono _ _ hd)
  apply rationalLogHeight_le_of_height hraw
  simpa only [show p + 1 + 2 = p + 3 by ring] using
    lieTreeHeight_le_exp (Fintype.card ι) H s
      (hp.trans (le_add_of_nonneg_right zero_le_one))
      (hn.trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hp)

end FreeDegreeRankLieAlgebra

end Erdos3

end

section

namespace Erdos3.FreeDegreeRankLieAlgebra

open Module
open scoped Matrix

variable {X ι κ L : Type*} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}

theorem lift_basis_matrix_logHeight
    (F : DegreeRankLieFiltration L s r) (w : X → ℕ) (hw : ∀ x, 0 < w x) (f : X → L)
    (hf : ∀ x, f x ∈ F.layer (w x) 0)
    (e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s))
    (he : ∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s)
    (b : Basis κ ℚ (FreeDegreeRankLieAlgebra X s r w hw)) (t : Basis ι ℚ L)
    (S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) κ ℚ)
    (hS : LinearMap.toMatrix e b (projection X s r w hw).toLinearMap * S = 1)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ p)
    (ht : (Fintype.card ι : ℝ) ≤ p)
    (hSH : ∀ i j, rationalLogHeight (S i j) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants t i j k) ≤ p)
    (hg : ∀ x i, rationalLogHeight (t.repr (f x) i) ≤ p) (i : ι) (j : κ) :
    rationalLogHeight (LinearMap.toMatrix b t (lift F w hw f hf).toLinearMap i j) ≤
      ((p + 3) ^ (6 * s + 2) + p + 2) ^ 4 := by
  classical
  let R := (p + 3) ^ (6 * s + 2) + p
  have hpR : p ≤ R := le_add_of_nonneg_left (by positivity)
  have hpowR : (p + 3) ^ (6 * s + 2) ≤ R := le_add_of_nonneg_right hp
  let σ := Matrix.toLin b e S
  have hσ : projection X s r w hw (σ (b j)) = b j := basisMatrix_section e b (projection X s r w hw).toLinearMap S hS (b j)
  have hcoord (k) : e.repr (σ (b j)) k = S k j := by
    simpa only [σ, LinearMap.toMatrix_toLin] using
      (LinearMap.toMatrix_apply b e (Matrix.toLin b e S) k j).symm
  rw [LinearMap.toMatrix_apply]
  have heval : lift F w hw f hf (b j) =
      FreeNilpotentLieAlgebra.lift f F.associatedDegree.lowerCentralSeries_eq_bot (σ (b j)) := by
    calc
      _ = lift F w hw f hf (projection X s r w hw (σ (b j))) := congrArg (lift F w hw f hf) hσ.symm
      _ = _ := lift_projection F w hw f hf (σ (b j))
  change rationalLogHeight (t.repr (lift F w hw f hf (b j)) i) ≤ (R + 2) ^ 4
  rw [heval]
  apply linearMap_coordinate_logHeight e t
    (FreeNilpotentLieAlgebra.lift f F.associatedDegree.lowerCentralSeries_eq_bot).toLinearMap (hp.trans hpR)
    (by simpa only [Fintype.card_fin] using hn.trans hpR) ?_ (σ (b j)) ?_ i
  · intro u v
    have h := FreeNilpotentLieAlgebra.lift_basis_matrix_logHeight t f
      F.associatedDegree.lowerCentralSeries_eq_bot e he hp ht hc hg v u
    apply le_trans _ hpowR
    simpa only [LinearMap.toMatrix_apply] using h
  · intro k
    rw [hcoord]
    exact (hSH k j).trans hpR

end Erdos3.FreeDegreeRankLieAlgebra

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bounded_free_degree_rank_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (r : ℕ) (w : X → ℕ)
      (hw : ∀ x, 0 < w x) (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw) : ℝ) ≤ (p + C) ^ C ∧
      ∃ b : Basis (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
          (FreeDegreeRankLieAlgebra X s r w hw),
        (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C) ∧
        (∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
          rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) i) ≤ (p + C) ^ C) ∧
        ∃ e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
          (∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
          (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
          ∃ S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s)))
              (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ,
            LinearMap.toMatrix e b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap * S = 1 ∧
            ∀ i j, rationalLogHeight (S i j) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hmodel⟩ := exists_bounded_free_weighted_model s
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let V₀ : Polynomial ℕ := (Polynomial.C (s + 1) * (Polynomial.X + 2) ^ (3 ^ s) + 2) ^ (3 ^ s)
  let T₀ := B₀ + V₀ + (B₀ + 3) ^ (6 * s + 2) + 2
  let W₀ := T₀ + (T₀ + 3) ^ 51
  let R₀ := (W₀ + 2) ^ 4 + W₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R₀ + (R₀ + 3) ^ 5)
  refine ⟨C, hC, ?_⟩
  intro X _ r w hw p hp hX
  classical
  let B := (p + a) ^ a
  let V := (((s + 1 : ℕ) : ℝ) * (p + 2) ^ (3 ^ s) + 2) ^ (3 ^ s)
  let E := (B + 3) ^ (6 * s + 2)
  let T := B + V + E + 2
  let W := T + (T + 3) ^ 51
  let R := (W + 2) ^ 4 + W
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hBT : B ≤ T := (le_add_of_nonneg_right hV).trans
    ((le_add_of_nonneg_right hE).trans (le_add_of_nonneg_right (by norm_num)))
  have hVT : V ≤ T := (le_add_of_nonneg_left hB).trans
    ((le_add_of_nonneg_right hE).trans (le_add_of_nonneg_right (by norm_num)))
  have hET : E ≤ T := (le_add_of_nonneg_left (add_nonneg hB hV)).trans
    (le_add_of_nonneg_right (by norm_num))
  have hT : 0 ≤ T := hB.trans hBT
  have hTW : T ≤ W := le_add_of_nonneg_right (by positivity)
  have hW : 0 ≤ W := hT.trans hTW
  have hWR : W ≤ R := le_add_of_nonneg_left (by positivity)
  have hR : 0 ≤ R := hW.trans hWR
  have hprojR : (W + 2) ^ 4 ≤ R := le_add_of_nonneg_right hW
  have hsmall (k : ℕ) (hk : k ≤ 51) : (T + 1 + 2) ^ k ≤ W := by
    rw [show T + 1 + 2 = T + 3 from
      (add_assoc T 1 2).trans (congrArg (fun z : ℝ => T + z) (by norm_num))]
    exact (pow_le_pow_right₀ (by linarith only [hT]) hk).trans (le_add_of_nonneg_left hT)
  have hsum : R + (R + 3) ^ 5 ≤ (p + C) ^ C := by
    simpa [B₀, V₀, T₀, W₀, R₀, B, V, E, T, W, R, Polynomial.eval₂_pow] using hbudget p hp
  have hRC : R ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (R + 3) ^ 5)).trans hsum
  have hSC : (R + 3) ^ 5 ≤ (p + C) ^ C := (le_add_of_nonneg_left hR).trans hsum
  have hBC : B ≤ (p + C) ^ C := hBT.trans (hTW.trans (hWR.trans hRC))
  obtain ⟨hdim, e, _, _, _, _, _, hc, hgen, e₀, he₀, hdim₀, _⟩ := hmodel X w hw p hp hX
  let A := FreeWeightedNilpotentLieAlgebra.topRankGenerators X s w (r + 1)
  let I := (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).canonicalDegreeRank.layerIdeal s (r + 1)
  let v : A → FreeWeightedNilpotentLieAlgebra X s w := Subtype.val
  have hrange : Set.range v = (A : Set (FreeWeightedNilpotentLieAlgebra X s w)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule := by
    rw [hrange]
    exact FreeWeightedNilpotentLieAlgebra.topRankGenerators_span X s w hw (r + 1)
  have hcount : (Fintype.card A : ℝ) ≤ V := by
    have hcard := FreeWeightedNilpotentLieAlgebra.topRankGenerators_card_le X s w (r + 1)
    have hbase := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Fintype.card X + 2)
      (add_le_add hX (le_refl (2 : ℝ))) (3 ^ s)
    calc
      _ ≤ (((s + 1 : ℕ) : ℝ) * ((Fintype.card X : ℝ) + 2) ^ (3 ^ s) + 2) ^ (3 ^ s) := by
        simpa only [A, Fintype.card_coe, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          using (Nat.cast_le.mpr hcard : ((FreeWeightedNilpotentLieAlgebra.topRankGenerators X s w (r + 1)).card : ℝ) ≤ _)
      _ ≤ V := pow_le_pow_left₀ (by positivity)
        (add_le_add (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (s + 1))) (le_refl (2 : ℝ))) _
  have hv (i) (j : A) : rationalLogHeight (e.repr (v j) i) ≤ T :=
    (FreeWeightedNilpotentLieAlgebra.topRankGenerators_logHeight X s w e hB
      (by simpa only [Fintype.card_fin] using hdim) hc hgen (r + 1) j.val j.property i).trans hET
  obtain ⟨d, hd, b, D, _, hmatrix, _, hD, _, hbracket⟩ :=
    exists_lie_quotient_basis_exp_height e I v hspan (one_le_ceil_exp T)
      (fun i j => rationalHeightLE_ceil_exp (hv i j))
      (fun i j k => rationalHeightLE_ceil_exp ((hc i j k).trans hBT))
      (hT.trans (le_add_of_nonneg_right zero_le_one))
      (by simpa only [Fintype.card_fin] using hdim.trans (hBT.trans (le_add_of_nonneg_right zero_le_one)))
      (hcount.trans (hVT.trans (le_add_of_nonneg_right zero_le_one)))
      (ceil_exp_le_exp_add_one hT)
  change Basis (Fin d) ℚ (FreeDegreeRankLieAlgebra X s r w hw) at b
  change LinearMap.toMatrix e b (FreeDegreeRankLieAlgebra.mk X s r w hw).toLinearMap = D at hmatrix
  have hfin : finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw) = d := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  subst d
  have hdimq : (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw) : ℝ) ≤ B :=
    (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using hd)).trans hdim
  have hD' (i j) : rationalLogHeight (D i j) ≤ W :=
    ((rationalLogHeight_le_iff _ _).mpr (hD i j)).trans (hsmall 7 (by omega))
  have htree (x : FreeNilpotentLieAlgebra X s)
      (hx : x ∈ FreeNilpotentLieAlgebra.treeGenerators X s) (j) :
      rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) j) ≤ R := by
    apply le_trans _ hprojR
    apply linearMap_coordinate_logHeight e b (FreeDegreeRankLieAlgebra.mk X s r w hw).toLinearMap hW
      (by simpa only [Fintype.card_fin] using hdim.trans (hBT.trans hTW)) ?_
      (FreeWeightedNilpotentLieAlgebra.mk X s w x) (fun i => (hgen x hx i).trans (hBT.trans hTW)) j
    intro i j
    have h := hD' j i
    rw [← hmatrix, LinearMap.toMatrix_apply] at h
    exact h
  let M := LinearMap.toMatrix e₀ b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap
  have hM (i j) : rationalLogHeight (M i j) ≤ R := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    exact htree (e₀ j) (he₀ j) i
  obtain ⟨S, hMS, hS⟩ := exists_rational_section_exp_height M
    (basisMatrix_surjective e₀ b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap
      (FreeDegreeRankLieAlgebra.projection_surjective X s r w hw))
    (one_le_ceil_exp R) (fun i j => rationalHeightLE_ceil_exp (hM i j))
    (hR.trans (le_add_of_nonneg_right zero_le_one))
    (by simpa only [Fintype.card_fin] using (hdimq.trans
      (hBT.trans (hTW.trans (hWR.trans (le_add_of_nonneg_right zero_le_one))))))
    (ceil_exp_le_exp_add_one hR)
  refine ⟨hdimq.trans hBC, b, ?_, fun x hx i => (htree x hx i).trans hRC,
    e₀, he₀, hdim₀.trans hBC, S, hMS, ?_⟩
  · intro i j k
    exact ((rationalLogHeight_le_iff _ _).mpr (hbracket i j k)).trans
      ((hsmall 51 (by omega)).trans (hWR.trans hRC))
  · intro i j
    apply le_trans ((rationalLogHeight_le_iff _ _).mpr (hS i j))
    simpa only [show R + 1 + 2 = R + 3 from
      (add_assoc R 1 2).trans (congrArg (fun z : ℝ => R + z) (by norm_num))] using hSC

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_adapted_free_degree_rank_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (r : ℕ) (hr : r ≤ s)
      (w : X → ℕ) (hw : ∀ x, 0 < w x) (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p →
      (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw) : ℝ) ≤ (p + C) ^ C ∧
      ∃ b : Basis (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
          (FreeDegreeRankLieAlgebra X s r w hw),
        IsCentralLieBasis b ∧
        (∀ i j, ∃ c ≤ finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw),
          (FreeDegreeRankLieAlgebra.filtration X s r w hw hr).layer i j = basisTail b c) ∧
        (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + C) ^ C) ∧
        (∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
          rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) i) ≤ (p + C) ^ C) ∧
        ∃ e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
          (∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
          (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
          ∃ S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s)))
              (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ,
            LinearMap.toMatrix e b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap * S = 1 ∧
            ∀ i j, rationalLogHeight (S i j) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hmodel⟩ := exists_bounded_free_degree_rank_model s
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let P₀ := (B₀ + 3) ^ (6 * s + 2)
  let Q₀ := P₀ + (P₀ + 3) ^ 5
  let R₀ := (Q₀ + 2) ^ 4 + (P₀ + 3) ^ 11 + B₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R₀ + (R₀ + 3) ^ 5)
  refine ⟨C, hC, ?_⟩
  intro X _ r hr w hw p hp hX
  classical
  let B := (p + a) ^ a
  let P := (B + 3) ^ (6 * s + 2)
  let Q := P + (P + 3) ^ 5
  let R := (Q + 2) ^ 4 + (P + 3) ^ 11 + B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hBP : B ≤ P :=
    (le_power_budget hB (by omega : 1 ≤ 6 * s + 2)).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl B) (by norm_num : (2 : ℝ) ≤ 3)) _)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (by positivity)
  have hIQ : (P + 3) ^ 5 ≤ Q := le_add_of_nonneg_left hP
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hBR : B ≤ R := le_add_of_nonneg_left (by positivity)
  have hR : 0 ≤ R := hB.trans hBR
  have hprojectionR : (Q + 2) ^ 4 ≤ R :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (P + 3) ^ 11)).trans (le_add_of_nonneg_right hB)
  have hstructureR : (P + 3) ^ 11 ≤ R :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (Q + 2) ^ 4)).trans (le_add_of_nonneg_right hB)
  have hsum : R + (R + 3) ^ 5 ≤ (p + C) ^ C := by
    simpa [B₀, P₀, Q₀, R₀, B, P, Q, R, Polynomial.eval₂_pow] using hbudget p hp
  have hRC : R ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (R + 3) ^ 5)).trans hsum
  have hSC : (R + 3) ^ 5 ≤ (p + C) ^ C := (le_add_of_nonneg_left hR).trans hsum
  obtain ⟨hdim, q, hc, hgen, e, he, hdim₀, _⟩ := hmodel X r w hw p hp hX
  let F := FreeDegreeRankLieAlgebra.filtration X s r w hw hr
  let v (i j : Fin (s + 1)) := FreeDegreeRankLieAlgebra.layerFamily X s r w hw hr i.val j.val
  have hv (i j : Fin (s + 1)) (x : FreeDegreeRankLieAlgebra.layerGenerators X s r w hw i.val j.val) (k) :
      rationalLogHeight (q.repr (v i j x : FreeDegreeRankLieAlgebra X s r w hw) k) ≤ P := by
    exact FreeDegreeRankLieAlgebra.layerGenerators_logHeight X s r w hw q hB
      (by simpa only [Fintype.card_fin] using hdim) hc hgen i.val j.val
      (Nat.le_of_lt_succ i.isLt) x.val x.property k
  obtain ⟨b, hcentral, hlayer, _, hinverse, hstructure⟩ := F.exists_rank_adapted_basis_logHeight q v
    (fun i j => FreeDegreeRankLieAlgebra.layerFamily_span X s r w hw hr i.val j.val) hP
    (by simpa only [Fintype.card_fin] using hdim.trans hBP) hv
    (fun i j k => (hc i j k).trans hBP)
  have htree (x : FreeNilpotentLieAlgebra X s)
      (hx : x ∈ FreeNilpotentLieAlgebra.treeGenerators X s) (j) :
      rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) j) ≤ R := by
    apply le_trans _ hprojectionR
    exact linearMap_coordinate_logHeight q b LinearMap.id hQ
      (by simpa only [Fintype.card_fin] using hdim.trans (hBP.trans hPQ))
      (fun i k => (hinverse i k).trans hIQ) (FreeDegreeRankLieAlgebra.projection X s r w hw x)
      (fun i => (hgen x hx i).trans (hBP.trans hPQ)) j
  let A := LinearMap.toMatrix e b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap
  have hA (i j) : rationalLogHeight (A i j) ≤ R := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact htree (e j) (he j) i
  obtain ⟨S, hAS, hS⟩ := exists_rational_section_exp_height A
    (basisMatrix_surjective e b (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap
      (FreeDegreeRankLieAlgebra.projection_surjective X s r w hw))
    (one_le_ceil_exp R) (fun i j => rationalHeightLE_ceil_exp (hA i j))
    (hR.trans (le_add_of_nonneg_right zero_le_one))
    (by simpa only [Fintype.card_fin] using
      (hdim.trans (hBR.trans (le_add_of_nonneg_right zero_le_one))))
    (ceil_exp_le_exp_add_one hR)
  refine ⟨hdim.trans (hBR.trans hRC), b, hcentral, hlayer,
    fun i j k => (hstructure i j k).trans (hstructureR.trans hRC),
    fun x hx i => (htree x hx i).trans hRC, e, he, hdim₀.trans (hBR.trans hRC), S, hAS, ?_⟩
  intro i j
  apply le_trans ((rationalLogHeight_le_iff _ _).mpr (hS i j))
  simpa only [show R + 1 + 2 = R + 3 from
    (add_assoc R 1 2).trans (congrArg (fun z : ℝ => R + z) (by norm_num))] using hSC

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SquarefreeModelBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem squarefreeBracketHeight_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (squarefreeBracketHeight n H : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  have hcube : ((H * H * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp p := by
        push_cast
        gcongr
      _ = Real.exp (3 * p) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ (p + 2) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (hn.trans (by linarith)) 2
  exact rational_sum_cost_le_exp (n ^ 2) (H * H * H) hp 2 2 hcube hsq

theorem squarefreeStructureHeight_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (squarefreeStructureHeight n H : ℝ) ≤ Real.exp ((p + 2) ^ 8) := by
  have hprod : ((rationalSolveHeight n H * squarefreeBracketHeight n H : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 6) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 5) * Real.exp ((p + 2) ^ 5) :=
        mul_le_mul (rationalSolveHeight_le_budget n H hp hn hH)
          (squarefreeBracketHeight_le_exp n H hp hn hH) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (p + 2) ^ 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (p + 2) * (p + 2) ^ 5 := by gcongr; linarith
          _ = _ := by ring
  exact rational_sum_cost_le_exp n _ hp 6 1 hprod (by simpa only [pow_one] using hn.trans (by linarith))

end Erdos3

end

section

namespace Erdos3

noncomputable def squarefreeInputBudget (t : ℕ) (p : ℝ) : ℝ := (2 : ℝ) ^ t * p + (p + 3) ^ 8

noncomputable def squarefreeModelBudget (t : ℕ) (p : ℝ) : ℝ :=
  squarefreeInputBudget t p +
    (squarefreeInputBudget t p + (bchIntegralDenominatorBound t + 5 : ℕ)) ^
      (bchIntegralDenominatorBound t + 5)

theorem squarefreeInputBudget_nonneg (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ squarefreeInputBudget t p := by
  unfold squarefreeInputBudget
  positivity

theorem le_squarefreeInputBudget (t : ℕ) {p : ℝ} (hp : 0 ≤ p) : p ≤ squarefreeInputBudget t p := by
  have hp2 : p ≤ (2 : ℝ) ^ t * p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hp
  exact hp2.trans (le_add_of_nonneg_right (by positivity))

theorem squarefreeInputBudget_le_model (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    squarefreeInputBudget t p ≤ squarefreeModelBudget t p := by
  have hq := squarefreeInputBudget_nonneg t hp
  exact le_add_of_nonneg_right (pow_nonneg (add_nonneg hq (Nat.cast_nonneg _)) _)

theorem squarefreeStructureHeight_ceil_exp (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) :
    (squarefreeStructureHeight n ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p + 3) ^ 8) := by
  have h := squarefreeStructureHeight_le_exp n ⌈Real.exp p⌉₊
    (p := p + 1) (by linarith) (by linarith) (ceil_exp_le_exp_add_one hp)
  have heq : p + 1 + 2 = p + 3 := by ring
  simpa only [heq] using h

theorem squarefree_grid_budget (t N d l B : ℕ) {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hN : N ≤ 2 ^ t * d) (hl : (l : ℝ) ≤ Real.exp p)
    (hB : B ≤ bchIntegralDenominatorBound t *
      squarefreeStructureHeight d ⌈Real.exp p⌉₊ ^ (N ^ 3) * l) :
    (B : ℝ) ≤ Real.exp (squarefreeModelBudget t p) := by
  have hq := squarefreeInputBudget_nonneg t hp
  have hpq := le_squarefreeInputBudget t hp
  have hNq : (N : ℝ) ≤ squarefreeInputBudget t p := by
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast hN
      _ ≤ (2 : ℝ) ^ t * p := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hHq : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (squarefreeInputBudget t p) :=
    (squarefreeStructureHeight_ceil_exp d hp hd).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg (by positivity) hp)))
  exact (Nat.cast_le.mpr hB).trans ((integral_grid_allowance_le_exp
    (bchIntegralDenominatorBound t) N _ l hq hNq hHq
    (hl.trans (Real.exp_le_exp.mpr hpq))).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left hq)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ComparisonBasisBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem multidegreeFactorial_mono {a b : σ → ℕ} (h : a ≤ b) :
    multidegreeFactorial a ≤ multidegreeFactorial b :=
  Finset.prod_le_prod (fun i _ => Nat.factorial_le (h i))

theorem multidegreeFactorial_le_total (a : σ → ℕ) :
    multidegreeFactorial a ≤ (∑ i, a i).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum Finset.univ a)

noncomputable def comparisonBasisHeight (bound : σ → ℕ) (p : ℝ) : ℕ :=
  ⌈Real.exp p⌉₊ * multidegreeFactorial bound

def comparisonBasisBudget (t : ℕ) (p : ℝ) : ℝ := p + 1 + (t : ℝ) ^ 2

theorem comparisonBasisHeight_ge_ceil (bound : σ → ℕ) (p : ℝ) :
    ⌈Real.exp p⌉₊ ≤ comparisonBasisHeight bound p :=
  Nat.le_mul_of_pos_right _ (multidegreeFactorial_pos bound)

theorem comparisonBasisHeight_ge_factorial (bound : σ → ℕ) (p : ℝ) :
    multidegreeFactorial bound ≤ comparisonBasisHeight bound p :=
  Nat.le_mul_of_pos_left _ (one_le_ceil_exp p)

theorem comparisonBasisHeight_pos (bound : σ → ℕ) (p : ℝ) :
    0 < comparisonBasisHeight bound p :=
  (multidegreeFactorial_pos bound).trans_le (comparisonBasisHeight_ge_factorial bound p)

theorem comparisonBasisHeight_le_exp (bound : σ → ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (comparisonBasisHeight bound p : ℝ) ≤ Real.exp (comparisonBasisBudget (∑ i, bound i) p) := by
  have hf : (multidegreeFactorial bound : ℝ) ≤ Real.exp (((∑ i, bound i : ℕ) : ℝ) ^ 2) := by
    exact (Nat.cast_le.mpr (multidegreeFactorial_le_total bound)).trans (factorial_le_exp_sq _)
  rw [comparisonBasisHeight, Nat.cast_mul]
  calc
    _ ≤ Real.exp (p + 1) * Real.exp (((∑ i, bound i : ℕ) : ℝ) ^ 2) :=
      mul_le_mul (ceil_exp_le_exp_add_one hp) hf (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AdaptedBasisNilmanifold
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

noncomputable def adaptedLayerBasis (j : ℕ) :
    Basis (Fin (finrank ℚ (F.layer j))) ℚ (F.layer j) := by
  classical
  let c := supportedSubmoduleBasis b (F.layer j) {i | j ≤ w i} (hlayers j)
  exact c.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm)

theorem adaptedLayerBasis_height (j : ℕ) (i : Fin (finrank ℚ (F.layer j))) (k : Fin d) :
    RationalHeightLE (b.repr (F.adaptedLayerBasis b w hlayers j i) k) 1 := by
  classical
  unfold adaptedLayerBasis
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one b _ k

noncomputable def ofAdaptedBasis (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold L s d where
  filtration := F
  basis := b
  layerBasis i := F.adaptedLayerBasis b w hlayers (i.val + 1)
  lattice := Γ
  grid := N
  grid_pos := hN
  inner_grid := hin
  outer_grid := hout

theorem ofAdaptedBasis_geometry (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hNp : (N : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) :
    (F.ofAdaptedBasis b w hlayers Γ N hN hin hout).GeometryComplexityLE p := by
  refine ⟨hd, hNp, hc, ?_⟩
  intro i j k
  exact rationalLogHeight_le_of_height (F.adaptedLayerBasis_height b w hlayers _ j k)
    (by simpa only [Nat.cast_one] using Real.one_le_exp hp)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerBoxCoordinateEquiv
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {X Y : Type*}

def coordinateReindexedSides (e : X ≃ Y) (N : X → ℕ) : Y → ℕ :=
  fun y => N (e.symm y)

def coordinateReindexedFunction (e : X ≃ Y) (f : (X → ℤ) → ℝ) : (Y → ℤ) → ℝ :=
  fun y => f (fun x => y (e x))

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem coordinateReindexedSides_mem_integerBox (e : X ≃ Y) (N : X → ℕ) (y : Y → ℤ) :
    y ∈ integerBox (coordinateReindexedSides e N) ↔
      (fun x => y (e x)) ∈ integerBox N := by
  simp only [mem_integerBox, coordinateReindexedSides]
  constructor
  · intro hy x
    simpa only [e.symm_apply_apply] using hy (e x)
  · intro hy j
    simpa only [e.apply_symm_apply] using hy (e.symm j)

theorem coordinateReindexedFunction_expect (e : X ≃ Y) (N : X → ℕ)
    (f : (X → ℤ) → ℝ) :
    (𝔼 y ∈ integerBox (coordinateReindexedSides e N), coordinateReindexedFunction e f y) =
      𝔼 x ∈ integerBox N, f x := by
  apply Finset.expect_bij (fun y _ x => y (e x))
  · intro y hy
    exact (coordinateReindexedSides_mem_integerBox e N y).mp hy
  · intro y _
    rfl
  · intro y _ z _ he
    funext j
    simpa only [e.apply_symm_apply] using congrFun he (e.symm j)
  · intro x hx
    refine ⟨fun j => x (e.symm j), ?_, ?_⟩
    · apply (coordinateReindexedSides_mem_integerBox e N _).mpr
      simpa only [e.symm_apply_apply] using hx
    · funext i
      simp only [e.symm_apply_apply]

theorem coordinateReindexedFunction_bounds (e : X ≃ Y) (N : X → ℕ)
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ integerBox (coordinateReindexedSides e N),
      coordinateReindexedFunction e f y ∈ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  exact hf _ ((coordinateReindexedSides_mem_integerBox e N y).mp hy)

theorem coordinateReindexedFunction_apFree (e : X ≃ Y) (N : X → ℕ)
    (f : (X → ℤ) → ℝ) {k : ℕ}
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k) :
    IntegerVectorAPFree
      {y | y ∈ integerBox (coordinateReindexedSides e N) ∧
        coordinateReindexedFunction e f y ≠ 0} k := by
  intro a d hd
  have hd' : (fun x => d (e x)) ≠ 0 := by
    intro hzero
    apply hd
    funext j
    simpa only [e.apply_symm_apply, Pi.zero_apply] using congrFun hzero (e.symm j)
  obtain ⟨i, hi⟩ := hfree (fun x => a (e x)) (fun x => d (e x)) hd'
  refine ⟨i, ?_⟩
  rintro ⟨hbox, hnonzero⟩
  apply hi
  refine ⟨?_, ?_⟩
  · exact (coordinateReindexedSides_mem_integerBox e N _).mp hbox
  · exact hnonzero

end Erdos3

end

section

namespace Erdos3

variable {X Y : Type*}

def integerPointCoordinateEquiv (e : X ≃ Y) : (X → ℤ) ≃ (Y → ℤ) where
  toFun x y := x (e.symm y)
  invFun y x := y (e x)
  left_inv x := by funext i; simp only [e.symm_apply_apply]
  right_inv y := by funext j; simp only [e.apply_symm_apply]

@[simp] theorem integerPointCoordinateEquiv_apply (e : X ≃ Y) (x : X → ℤ) (y : Y) :
    integerPointCoordinateEquiv e x y = x (e.symm y) := rfl

@[simp] theorem integerPointCoordinateEquiv_symm_apply (e : X ≃ Y) (y : Y → ℤ) (x : X) :
    (integerPointCoordinateEquiv e).symm y x = y (e x) := rfl

@[simp] theorem integerPointCoordinateEquiv_symm (e : X ≃ Y) :
    integerPointCoordinateEquiv e.symm = (integerPointCoordinateEquiv e).symm := rfl

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

@[simp] theorem integerPointCoordinateEquiv_mem_integerBox (e : X ≃ Y)
    (N : X → ℕ) (x : X → ℤ) :
    integerPointCoordinateEquiv e x ∈ integerBox (coordinateReindexedSides e N) ↔
      x ∈ integerBox N := by
  rw [coordinateReindexedSides_mem_integerBox]
  simp only [integerPointCoordinateEquiv_apply, e.symm_apply_apply]

def integerBoxCoordinateEquiv (e : X ≃ Y) (N : X → ℕ) :
    integerBox N ≃ integerBox (coordinateReindexedSides e N) where
  toFun x := ⟨integerPointCoordinateEquiv e x.val,
    (integerPointCoordinateEquiv_mem_integerBox e N x.val).mpr x.property⟩
  invFun y := ⟨(integerPointCoordinateEquiv e).symm y.val,
    (coordinateReindexedSides_mem_integerBox e N y.val).mp y.property⟩
  left_inv x := by apply Subtype.ext; exact (integerPointCoordinateEquiv e).left_inv x.val
  right_inv y := by apply Subtype.ext; exact (integerPointCoordinateEquiv e).right_inv y.val

@[simp] theorem integerBoxCoordinateEquiv_val (e : X ≃ Y) (N : X → ℕ)
    (x : integerBox N) :
    (integerBoxCoordinateEquiv e N x).val = integerPointCoordinateEquiv e x.val := rfl

@[simp] theorem integerBoxCoordinateEquiv_symm_val (e : X ≃ Y) (N : X → ℕ)
    (y : integerBox (coordinateReindexedSides e N)) :
    ((integerBoxCoordinateEquiv e N).symm y).val =
      (integerPointCoordinateEquiv e).symm y.val := rfl

theorem integerBox_map_coordinateEquiv (e : X ≃ Y) (N : X → ℕ) :
    (integerBox N).map (integerPointCoordinateEquiv e).toEmbedding =
      integerBox (coordinateReindexedSides e N) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (integerPointCoordinateEquiv_mem_integerBox e N x).mpr hx
  · intro hy
    refine Finset.mem_map.mpr ⟨(integerPointCoordinateEquiv e).symm y, ?_, ?_⟩
    · exact (coordinateReindexedSides_mem_integerBox e N y).mp hy
    · exact (integerPointCoordinateEquiv e).apply_symm_apply y

theorem integerBox_image_coordinateEquiv (e : X ≃ Y) (N : X → ℕ) :
    (integerBox N).image (integerPointCoordinateEquiv e) =
      integerBox (coordinateReindexedSides e N) := by
  classical
  exact (Finset.map_eq_image (integerPointCoordinateEquiv e).toEmbedding (integerBox N)).symm.trans
    (integerBox_map_coordinateEquiv e N)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRationalRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_rational_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup, (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ) ∧
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = γ * r) := by
  obtain ⟨a, _, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hclosure⟩ := exists_real_bch_rational_closure s
  let X : Polynomial ℕ := Polynomial.X
  let P := (2 * X + 1 + Polynomial.C a) ^ a + (2 * X + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD q hq hqp
  let t := 2 * p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hD.1.trans hpt
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hprod : ((q * D.grid : ℕ) : ℝ) ≤ Real.exp t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hqp hD.2.1 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨m, hm, hmb, _, hmul, _⟩ := hclosure D.basis H t
    D.filtration.lowerCentralSeries_eq_bot ht hd hH hc (q * D.grid)
    (Nat.mul_pos hq D.grid_pos) hprod
  have hsum : (t + a) ^ a + (t + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (t + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (t + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg ht (Nat.cast_nonneg a)) _)).trans hsum
  have hright (g : D.RealGroup) (hg : (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q) :
      ∃ r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
        ∃ γ ∈ D.realLattice, g = r * γ := by
    obtain ⟨r, hr, γ, hγ, heq⟩ := hrep D.basis D.filtration.lowerCentralSeries_eq_bot
      D.lattice D.grid H t D.grid_pos D.inner_grid hc ht hd hH
      (hD.2.1.trans (Real.exp_le_exp.mpr hpt)) g
    have hγgrid := realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid
      γ⁻¹ (D.realLattice.inv_mem hγ)
    have hrgrid : (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m := by
      have h := hmul g γ⁻¹
        (realDenominatorGrid_subset_of_dvd hq (dvd_mul_right q D.grid) hg)
        (realDenominatorGrid_subset_of_dvd D.grid_pos (dvd_mul_left D.grid q) hγgrid)
      simpa only [heq, mul_inv_cancel_right] using h
    exact ⟨r, fun i => (hr i).trans (Real.exp_le_exp.mpr haC), hrgrid, γ, hγ, heq⟩
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hg
  refine ⟨hright g hg, ?_⟩
  have hginv : (D.basis.baseChange ℝ).equivFun g⁻¹.coord ∈ realDenominatorGrid q := by
    change (D.basis.baseChange ℝ).equivFun (-g.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg q hg
  obtain ⟨r, hr, hrgrid, γ, hγ, heq⟩ := hright g⁻¹ hginv
  refine ⟨r⁻¹, ?_, ?_, γ⁻¹, D.realLattice.inv_mem hγ, ?_⟩
  · intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hr i
  · change (D.basis.baseChange ℝ).equivFun (-r.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg m hrgrid
  · have h := congrArg (fun z : D.RealGroup => z⁻¹) heq
    simpa only [inv_inv, mul_inv_rev] using h

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateQuotientModel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
  (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
  (S : Set ι) [DecidablePred (· ∈ S)]
  (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))

noncomputable def quotientFinBasis :
    Basis (Fin (Fintype.card {i // i ∉ S})) ℚ (L ⧸ I) :=
  (supportedQuotientBasis b I.toSubmodule S hspan).reindex (Fintype.equivFin _)

noncomputable def quotientFinWeight : Fin (Fintype.card {i // i ∉ S}) → ℕ :=
  fun i => w ((Fintype.equivFin {i // i ∉ S}).symm i)

include hlayers in
theorem quotientFinBasis_layers (j : ℕ) :
    (F.quotientLie I hI).layer j = Submodule.span ℚ
      (quotientFinBasis b I S hspan '' {i | j ≤ quotientFinWeight w S i}) := by
  rw [F.supportedQuotientBasis_layers b w hlayers I hI S hspan]
  exact (basis_reindex_span_weights (L := L ⧸ I)
    (supportedQuotientBasis b I.toSubmodule S hspan) (Fintype.equivFin _)
    (fun i => w i) j).symm

noncomputable def coordinateQuotientModel (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold (L ⧸ I) t (Fintype.card {i // i ∉ S}) :=
  (F.quotientLie I hI).ofAdaptedBasis (quotientFinBasis b I S hspan)
    (quotientFinWeight w S) (F.quotientFinBasis_layers b w hlayers I hI S hspan)
    (Γ.map (F.quotientStepHom I hI)) N hN
    (bchSubgroup_inner_grid_reindex _ (Fintype.equivFin _) _
      (F.quotientStep_inner_grid_supported b I hI S hspan Γ hin))
    (bchSubgroup_outer_grid_reindex _ (Fintype.equivFin _) _
      (F.quotientStep_outer_grid_supported b I hI S hspan Γ hout))

theorem coordinateQuotientModel_geometry (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hNp : (N : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) :
    (F.coordinateQuotientModel b w hlayers I hI S hspan Γ N hN hin hout).GeometryComplexityLE p := by
  apply (F.quotientLie I hI).ofAdaptedBasis_geometry _ _ _ _ _ _ _ _ hp
  · exact (Nat.cast_le.mpr (Fintype.card_subtype_le (fun i => i ∉ S))).trans hd
  · exact hNp
  · intro i j k
    simp only [quotientFinBasis, lieStructureConstants_reindex, supportedQuotientBasis_lieStructure]
    exact hc _ _ _

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RationalLatticeFunctional
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem realLattice_functional_integral (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ g : D.filtration.Group, g ∈ D.lattice → ∃ n : ℤ, η g.coord = n)
    (z : D.RealGroup) (hz : z ∈ D.realLattice) :
    ∃ n : ℤ, realifyFunctional η z.coord = n := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨n, hn⟩ := hη g hg
  refine ⟨n, ?_⟩
  change realifyFunctional η ((1 : ℝ) ⊗ₜ[ℚ] g.coord) = _
  rw [realifyFunctional_tmul, one_mul, hn, Rat.cast_intCast]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.NativeGridRightDictionary
noncomputable section
namespace OAI

section

namespace Erdos3

-- The identically typed grid bound is provided by BoundedKernelGridEnumerationBudget.

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_bounded_native_grid_enumeration
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (m : ℕ) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (2 * ⌈(m : ℝ) * B⌉₊ + 1) ^ d ∧
      ∃ rep : Fin n → D.RealGroup,
        (∀ j, (∀ i, |(D.basis.baseChange ℝ).repr (rep j).coord i| ≤ B) ∧
          (D.basis.baseChange ℝ).equivFun (rep j).coord ∈ realDenominatorGrid m) ∧
        ∀ g : D.RealGroup,
          (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ B) →
          (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid m →
          ∃ j, g = rep j := by
  classical
  let A : Set (Fin d → ℝ) :=
    {x | (∀ i, |x i| ≤ B) ∧ x ∈ realDenominatorGrid m}
  obtain ⟨hAfin, hAcard⟩ := finite_card_real_grid_box A m ⌈(m : ℝ) * B⌉₊ hm
    (fun _ hx => hx.2) (fun _ hx => hx.1) (Nat.le_ceil _)
  let S : Set D.RealGroup :=
    {g | (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ B) ∧
      (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid m}
  let f : D.RealGroup → (Fin d → ℝ) :=
    fun g => (D.basis.baseChange ℝ).equivFun g.coord
  have hf : Function.Injective f := by
    intro g h hgh
    apply NilpotentLieBCHGroup.ext
    exact (D.basis.baseChange ℝ).equivFun.injective hgh
  have hmaps : Set.MapsTo f S A := by
    intro g hg
    exact ⟨by simpa only [f, Basis.equivFun_apply] using hg.1, hg.2⟩
  have hSfin : S.Finite := Set.Finite.of_injOn hmaps hf.injOn hAfin
  have hScard : S.ncard ≤ (2 * ⌈(m : ℝ) * B⌉₊ + 1) ^ d := by
    exact (Set.ncard_le_ncard_of_injOn f hmaps hf.injOn hAfin).trans
      (by simpa only [Fintype.card_fin] using hAcard)
  let : Fintype S := hSfin.fintype
  have hone : (1 : D.RealGroup) ∈ S := by
    constructor
    · simpa only [coord_one, map_zero, Finsupp.zero_apply, abs_zero] using
        fun _ : Fin d => hB
    · change (D.basis.baseChange ℝ).equivFun (0 : ℝ ⊗[ℚ] L) ∈ _
      rw [map_zero]
      exact ⟨0, by ext i; simp⟩
  let : Nonempty S := ⟨⟨1, hone⟩⟩
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, Fintype.card_pos, ?_, fun j => (e.symm j).val,
    fun j => (e.symm j).property, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hScard
  · intro g hbound hgrid
    let x : S := ⟨g, hbound, hgrid⟩
    exact ⟨e x, (congrArg Subtype.val (e.symm_apply_apply x)).symm⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

structure NativeGridRightDictionary
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (inputDenominator : ℕ) (B : ℝ) where
  denominator : ℕ
  count : ℕ
  denominator_pos : 0 < denominator
  count_pos : 0 < count
  denominator_bound : (denominator : ℝ) ≤ B
  count_bound : (count : ℝ) ≤ B
  representative : Fin count → D.RealGroup
  representative_bounds : ∀ j,
    (∀ i, |(D.basis.baseChange ℝ).repr (representative j).coord i| ≤ B) ∧
    (D.basis.baseChange ℝ).equivFun (representative j).coord ∈
      realDenominatorGrid denominator
  cover : ∀ g : D.RealGroup,
    (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid inputDenominator →
    ∃ j : Fin count, ∃ γ ∈ D.realLattice, g = representative j * γ

namespace NativeGridRightDictionary

theorem labeling
    {X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d m : ℕ} {B : ℝ}
    {D : RationalFilteredNilmanifold L s d}
    (dictionary : NativeGridRightDictionary D m B) (rightAt : X → D.RealGroup)
    (hgrid : ∀ x, (D.basis.baseChange ℝ).equivFun (rightAt x).coord ∈
      realDenominatorGrid m) :
    ∃ label : X → Fin dictionary.count, ∀ x,
      (∃ γ ∈ D.realLattice, rightAt x = dictionary.representative (label x) * γ) ∧
      ∀ g : D.RealGroup,
        (QuotientGroup.mk (g * rightAt x) : D.Space) =
          QuotientGroup.mk (g * dictionary.representative (label x)) := by
  classical
  choose label γ hγ heq using fun x => dictionary.cover (rightAt x) (hgrid x)
  refine ⟨label, fun x => ⟨⟨γ x, hγ x, heq x⟩, ?_⟩⟩
  intro g
  rw [heq x, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ (hγ x)

end NativeGridRightDictionary

theorem exists_native_grid_right_dictionary (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p →
      Nonempty (NativeGridRightDictionary D m (Real.exp ((p + C) ^ C))) := by
  obtain ⟨a, _, hrep⟩ := exists_native_rational_representatives s
  let P : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 7) ^ 7
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD m hm hmp
  obtain ⟨q, hq, hqp, hreps⟩ := hrep D p hp hD m hm hmp
  let t := p + (p + a) ^ a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    dsimp [t]
    exact le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hat : (p + a) ^ a ≤ t := by dsimp [t]; linarith
  have htbox : t ≤ (t + 2) ^ 2 := le_power_budget ht (by decide)
  have hboxcount : (t + 2) ^ 2 ≤ (t + 7) ^ 7 :=
    (pow_le_pow_left₀ (by linarith) (by linarith : t + 2 ≤ t + 7) 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ t + 7) (by decide : 2 ≤ 7))
  have hcountC : (t + 7) ^ 7 ≤ (p + C) ^ C := by
    simpa [P, t, Polynomial.eval₂_pow] using hbudget p hp
  have hboxC := hboxcount.trans hcountC
  have haC := hat.trans (htbox.trans hboxC)
  obtain ⟨n, hn, hncount, rep, hrepbounds, hcover⟩ :=
    exists_bounded_native_grid_enumeration D q hq (Real.exp_pos ((t + 2) ^ 2)).le
  have hnexp : (n : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    apply (Nat.cast_le.mpr hncount).trans
    have hcount := grid_box_count_le_exp 2 d q (by decide) ht (hD.1.trans hpt)
      (hqp.trans (Real.exp_le_exp.mpr hat))
    norm_num at hcount
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using hcount.trans (Real.exp_le_exp.mpr hcountC)
  refine ⟨{
    denominator := q
    count := n
    denominator_pos := hq
    count_pos := hn
    denominator_bound := hqp.trans (Real.exp_le_exp.mpr haC)
    count_bound := hnexp
    representative := rep
    representative_bounds := fun j =>
      ⟨fun i => ((hrepbounds j).1 i).trans (Real.exp_le_exp.mpr hboxC), (hrepbounds j).2⟩
    cover := ?_
  }⟩
  intro g hg
  obtain ⟨r, hr, hrgrid, γ, hγ, heq⟩ := (hreps g hg).1
  obtain ⟨j, hj⟩ := hcover r
    (fun i => (hr i).trans (Real.exp_le_exp.mpr (hat.trans htbox))) hrgrid
  exact ⟨j, γ, hγ, by simpa only [hj] using heq⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ProductFrequencyKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

noncomputable def piFrequency (eta : ∀ i, L i →ₗ[ℚ] ℚ) : (∀ i, L i) →ₗ[ℚ] ℚ :=
  ∑ i, (eta i).comp (liePiEval i).toLinearMap

theorem piFrequency_apply (eta : ∀ i, L i →ₗ[ℚ] ℚ) (x : ∀ i, L i) :
    piFrequency eta x = ∑ i, eta i (x i) := by
  simp only [piFrequency, LinearMap.sum_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    liePiEval_apply]

theorem piFrequency_single (eta : ∀ i, L i →ₗ[ℚ] ℚ) (i : ι) (x : L i) :
    letI := Classical.decEq ι
    piFrequency eta (Pi.single i x) = eta i x := by
  classical
  rw [piFrequency_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

theorem realify_piFrequency (eta : ∀ i, L i →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] (∀ i, L i)) :
    realifyFunctional (piFrequency eta) x =
      ∑ i, realifyFunctional (eta i) (realificationLieHom (liePiEval i) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, piFrequency_apply, Rat.cast_sum,
      realificationLieHom_tmul, liePiEval_apply, Finset.mul_sum]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

namespace RationalFilteredNilmanifold

variable {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem piFrequency_basis (eta : ∀ i, L i →ₗ[ℚ] ℚ)
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
    piFrequency eta ((pi D).basis k) = eta z.1 ((D z.1).basis z.2) := by
  classical
  change piFrequency eta (productFinBasis D k) = _
  rw [productFinBasis, Basis.reindex_apply]
  generalize hz : (Fintype.equivFin (Σ i, Fin (d i))).symm k = z
  rcases z with ⟨i, j⟩
  rw [Pi.basis_apply, piFrequency_single]

theorem piFrequency_logHeight (eta : ∀ i, L i →ₗ[ℚ] ℚ) {p : ℝ}
    (hheight : ∀ i j, rationalLogHeight (eta i ((D i).basis j)) ≤ p)
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight (piFrequency eta ((pi D).basis k)) ≤ p := by
  rw [piFrequency_basis D]
  exact hheight _ _

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

theorem realify_piFrequency_eq_component (eta : ∀ i, L i →ₗ[ℚ] ℚ) (i : ι)
    (x : ℝ ⊗[ℚ] (∀ i, L i))
    (hother : ∀ j, j ≠ i → realificationLieHom (liePiEval j) x = 0) :
    realifyFunctional (piFrequency eta) x =
      realifyFunctional (eta i) (realificationLieHom (liePiEval i) x) := by
  classical
  rw [realify_piFrequency, Finset.sum_eq_single i]
  · intro j _ hji
    rw [hother j hji, map_zero]
  · simp

theorem realify_component_zero_of_piFrequency_zero (eta : ∀ i, L i →ₗ[ℚ] ℚ) (i : ι)
    (x : ℝ ⊗[ℚ] (∀ i, L i)) (hzero : realifyFunctional (piFrequency eta) x = 0)
    (hother : ∀ j, j ≠ i → realificationLieHom (liePiEval j) x = 0) :
    realifyFunctional (eta i) (realificationLieHom (liePiEval i) x) = 0 := by
  rw [← realify_piFrequency_eq_component eta i x hother]
  exact hzero

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RationalFrequencyHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators

variable {L ι κ : Type*} [AddCommGroup L] [Module ℚ L]

theorem basisFrequency_logHeight_le (e : Basis κ ℚ L) (b : Basis ι ℚ L)
    (S : Set ι) [Fintype S] (N : ℕ) (hN : 0 < N) (n : S → ℤ)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card S : ℝ) ≤ p)
    (hNp : (N : ℝ) ≤ Real.exp p) (hn : ∀ j, (|n j| : ℝ) ≤ Real.exp p)
    (hb : ∀ i j, rationalLogHeight (b.repr (e i) j) ≤ p) (i : κ) :
    rationalLogHeight (basisFrequency b S N n (e i)) ≤ (p + 2) ^ 4 := by
  classical
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hfrac (j : S) : RationalHeightLE ((n j : ℚ) / (N : ℚ)) H := by
    have ha : (n j).natAbs ≤ H := by
      apply (Nat.cast_le (α := ℝ)).mp
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (hn j).trans (Nat.le_ceil (Real.exp p))
    have hbN : (N : ℤ).natAbs ≤ H := by
      simpa only [Int.natAbs_natCast] using
        (Nat.cast_le.mp (hNp.trans (Nat.le_ceil (Real.exp p))) : N ≤ H)
    simpa only [Int.cast_natCast] using
      rationalHeightLE_fraction (n j) (N : ℤ) (by exact_mod_cast hN.ne') ha hbN
  have hterms (j : S) :
      RationalHeightLE (((n j : ℚ) / (N : ℚ)) * b.repr (e i) j) (H * H) :=
    (hfrac j).mul (rationalHeightLE_ceil_exp (hb i j))
  have hHH : ((H * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (p + 1) * Real.exp (p + 1) := by gcongr
      _ = Real.exp (2 * p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  rw [basisFrequency_apply]
  apply (rationalLogHeight_le_iff _ _).mpr
  simpa only [show (2 + 1 + 1 : ℕ) = 4 from rfl] using
    rational_sum_exp_height _ hterms hp 2 1 hHH (by simpa using hd.trans (by linarith : p ≤ p + 2))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SourceLatticeCover
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup

noncomputable def withLattice {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (Λ : Subgroup D.filtration.Group)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold L s d :=
  { D with lattice := Λ, grid := N, grid_pos := hN, inner_grid := hin, outer_grid := hout }

theorem withLattice_geometry {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (Λ : Subgroup D.filtration.Group)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
    {p q : ℝ} (hD : D.GeometryComplexityLE p) (hpq : p ≤ q) (hNb : (N : ℝ) ≤ Real.exp q) :
    (D.withLattice Λ N hN hin hout).GeometryComplexityLE q :=
  ⟨hD.1.trans hpq, hNb, fun i j k => (hD.2.2.1 i j k).trans hpq,
    fun i j k => (hD.2.2.2 i j k).trans hpq⟩

theorem exists_native_image_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup E.filtration.Group,
        Λ ≤ E.lattice ∧ (Λ.subgroupOf E.lattice).Characteristic ∧
        (Λ.subgroupOf E.lattice).Normal ∧ (Λ.subgroupOf E.lattice).FiniteIndex ∧
        (Λ.relIndex E.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates E.basis Λ)
          (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid N),
          (E.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
          Λ.map realificationHom ⊓
              (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := E.filtration.lowerCentralSeries_eq_bot) φ).range ≤
            (D.lattice.map realificationHom).map
              (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
  obtain ⟨c, _, hbudget⟩ := exists_image_cover_reconstruction_budget (bchIntegralDenominatorBound s) 0
  let P : Polynomial ℕ := Polynomial.X + 1 + (Polynomial.X + 1 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ d e D E φ p hp hD hE hφ
  let t := p + 1
  have ht : 0 ≤ t := add_nonneg hp zero_le_one
  have hpt : p ≤ t := le_add_of_nonneg_right zero_le_one
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHt : (H : ℝ) ≤ Real.exp t := ceil_exp_le_exp_add_one hp
  have hdt : (Fintype.card (Fin d) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  have het : (Fintype.card (Fin e) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hE.1.trans hpt
  have hlt : (D.grid : ℝ) ≤ Real.exp t := hD.2.1.trans (Real.exp_le_exp.mpr hpt)
  have hmt : (E.grid : ℝ) ≤ Real.exp t := hE.2.1.trans (Real.exp_le_exp.mpr hpt)
  obtain ⟨A, Λ, hA, hAb, hΛ, hchar, hnormal, hfinite, hindex, hin, hout, hcover⟩ :=
    E.filtration.exists_image_lattice_cover D.basis E.basis φ D.lattice E.lattice
      D.grid E.grid H D.grid_pos E.grid_pos hH D.inner_grid E.inner_grid E.outer_grid
      (fun i j => rationalHeightLE_ceil_exp (hφ i j))
      (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
  let a := imageLatticeLogBudget (bchIntegralDenominatorBound s) t
  have ha : 0 ≤ a := imageLatticeLogBudget_nonneg _ ht
  have hAt : (A : ℝ) ≤ Real.exp a :=
    (Nat.cast_le.mpr hAb).trans (imageLatticeBound_le_exp _ _ _ H D.grid E.grid ht hdt het hHt hlt hmt)
  have hprod : ((E.grid * A : ℕ) : ℝ) ≤ Real.exp (t + a) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hmt hAt (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hN : 0 < (E.grid * A) * E.grid := Nat.mul_pos (Nat.mul_pos E.grid_pos hA) E.grid_pos
  have hNg : (((E.grid * A) * E.grid : ℕ) : ℝ) ≤ Real.exp (2 * t + a) := by
    calc
      _ = ((E.grid * A : ℕ) : ℝ) * (E.grid : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp (t + a) * Real.exp t := mul_le_mul hprod hmt (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hidx : (Λ.relIndex E.lattice : ℝ) ≤ Real.exp (t * (t + a)) := by
    apply (Nat.cast_le.mpr hindex).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right het (add_nonneg ht ha)
  obtain ⟨hq, hi, _⟩ := hbudget t ht
  have hsum : t + (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, t, Polynomial.eval₂_pow] using hfinal p hp
  have hcC : (t + c) ^ c ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg _)) _)).trans hsum
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite,
    hidx.trans (Real.exp_le_exp.mpr (hi.trans hcC)), (E.grid * A) * E.grid, hN, hin, hout, ?_, hcover⟩
  exact E.withLattice_geometry Λ _ hN hin hout hE (hpt.trans htC)
    (hNg.trans (Real.exp_le_exp.mpr (hq.trans hcC)))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)
  (Λ : Subgroup (D.raiseStep hst).filtration.Group)

noncomputable def lowerCoverLattice : Subgroup D.filtration.Group :=
  Λ.map (changeStep (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot
    D.filtration.lowerCentralSeries_eq_bot).toMonoidHom

theorem lowerCoverLattice_coordinates :
    bchSubgroupCoordinates D.basis (D.lowerCoverLattice hst Λ) =
      bchSubgroupCoordinates D.basis Λ :=
  bchSubgroupCoordinates_changeStep _ _ D.basis Λ

theorem lowerCoverLattice_forward :
    D.lowerCoverLattice hst Λ ≤ Λ.comap
      (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
        (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  exact hy

theorem lowerCoverLattice_backward :
    Λ ≤ (D.lowerCoverLattice hst Λ).comap
      (mapOfSteps (hL := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro x hx
  exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

theorem lowerCoverLattice_le (hΛ : Λ ≤ (D.raiseStep hst).lattice) :
    D.lowerCoverLattice hst Λ ≤ D.lattice := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  exact D.raiseStep_lattice_back hst (hΛ hy)

variable (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)

noncomputable def loweredCover : RationalFilteredNilmanifold L s d :=
  D.withLattice (D.lowerCoverLattice hst Λ) N hN
    (by rw [D.lowerCoverLattice_coordinates]; exact hin)
    (by rw [D.lowerCoverLattice_coordinates]; exact hout)

theorem loweredCover_filtration : (D.loweredCover hst Λ N hN hin hout).filtration = D.filtration := rfl

theorem loweredCover_geometry {p q : ℝ} (hD : D.GeometryComplexityLE p)
    (hpq : p ≤ q) (hNb : (N : ℝ) ≤ Real.exp q) :
    (D.loweredCover hst Λ N hN hin hout).GeometryComplexityLE q :=
  D.withLattice_geometry _ _ _ _ _ hD hpq hNb

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix

theorem bchSubgroupCoordinates_comap_ofSteps
    {ι κ L M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}
    (b : Basis ι ℚ L) (e : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup M t hM)) :
    bchSubgroupCoordinates b (Γ.comap (mapOfSteps (hL := hL) φ)) =
      (LinearMap.toMatrix b e φ.toLinearMap).mulVec ⁻¹' bchSubgroupCoordinates e Γ := by
  ext x
  change ((⟨φ (b.equivFun.symm x)⟩ : NilpotentLieBCHGroup M t hM) ∈ Γ) ↔
    ((⟨e.equivFun.symm (LinearMap.toMatrix b e φ.toLinearMap *ᵥ x)⟩ :
      NilpotentLieBCHGroup M t hM) ∈ Γ)
  rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
  rfl

namespace RationalFilteredNilmanifold

theorem exists_native_source_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).Characteristic ∧
        (Λ.subgroupOf D.lattice).Normal ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
          Λ ≤ E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 2 * R ^ 2 + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d e D E φ p hp hD hE hφ
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  have hAb : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  let N₀ := E.grid * matrixDenominator A
  let Λ₀ := E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
  have hN₀ : 0 < N₀ := Nat.mul_pos E.grid_pos (matrixDenominator_pos A)
  have hgrid : scaledIntegerGrid N₀ ⊆ bchSubgroupCoordinates D.basis Λ₀ := by
    rw [bchSubgroupCoordinates_comap_ofSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) D.basis E.basis φ E.lattice]
    intro x hx
    exact E.inner_grid (matrix_mulVec_fine_grid A E.grid hx)
  let r := p + (p + 2) ^ 3
  have hpr : p ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := hp.trans hpr
  have hN₀b : (N₀ : ℝ) ≤ Real.exp r := by
    rw [show (N₀ : ℝ) = (E.grid : ℝ) * matrixDenominator A by exact Nat.cast_mul _ _]
    exact (mul_le_mul hE.2.1 hAb (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice Λ₀
      D.grid N₀ D.grid_pos hN₀ D.inner_grid D.outer_grid hgrid hr
      (by simpa only [Fintype.card_fin] using hD.1.trans hpr)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpr)) hN₀b
  have htotal : r + 2 * r ^ 2 + (r + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by nlinarith [sq_nonneg r, sq_nonneg (r + 2)]
  have hiC : 2 * r ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 2)]
  have hgC : (r + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg r]
  exact ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hiC),
    N, hN, hin, hout,
    D.withLattice_geometry Λ N hN hin hout hD (hpr.trans hrC)
      (hNb.trans (Real.exp_le_exp.mpr hgC)), htarget⟩

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

abbrev RankAlphabet := Σ i : Fin (s + 1), Fin (finrank ℚ (D.filtration.layer (i.val + 1)))

def rankAlphabetWeight (a : D.RankAlphabet) : ℕ := a.1.val + 1

noncomputable def rankAlphabetVector (a : D.RankAlphabet) : L := D.layerBasis a.1 a.2

theorem rankAlphabetWeight_pos (a : D.RankAlphabet) : 0 < D.rankAlphabetWeight a := Nat.succ_pos _

theorem rankAlphabetVector_mem (a : D.RankAlphabet) :
    D.rankAlphabetVector a ∈ D.filtration.layer (D.rankAlphabetWeight a) :=
  (D.layerBasis a.1 a.2).property

theorem rankAlphabet_card_le : Fintype.card D.RankAlphabet ≤ (s + 1) * d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  simp only [RankAlphabet, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ ∑ _i : Fin (s + 1), d := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
        (D.filtration.layer (i.val + 1)).finrank_le
    _ = _ := by simp

theorem rankAlphabet_spans_layer (i : ℕ) (hi : 0 < i) :
    D.filtration.layer i ≤ Submodule.span ℚ
      (D.rankAlphabetVector '' {a | D.rankAlphabetWeight a = i}) := by
  by_cases his : i ≤ s + 1
  · let j : Fin (s + 1) := ⟨i - 1, by omega⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    have heq : D.filtration.layer i = Submodule.span ℚ
        (Set.range (fun k => ((D.layerBasis j k : D.filtration.layer (j.val + 1)) : L))) := by
      rw [span_submodule_basis, hj]
    rw [heq]
    apply Submodule.span_mono
    rintro x ⟨k, rfl⟩
    exact ⟨⟨j, k⟩, hj, rfl⟩
  · have hbot : D.filtration.layer i = ⊥ := by
      apply bot_unique
      exact (D.filtration.antitone (show s + 1 ≤ i by omega)).trans D.filtration.terminal.le
    rw [hbot]
    exact bot_le

theorem rankAlphabet_span_layer (i : ℕ) (hi : 0 < i) :
    Submodule.span ℚ (D.rankAlphabetVector '' {a | D.rankAlphabetWeight a = i}) =
      D.filtration.layer i := by
  apply le_antisymm _ (D.rankAlphabet_spans_layer i hi)
  apply Submodule.span_le.mpr
  rintro x ⟨a, ha, rfl⟩
  exact ha ▸ D.rankAlphabetVector_mem a

noncomputable def finiteRankGenerators (i r : ℕ) : Finset L := by
  classical
  exact ((Finset.univ.filter (fun a : D.RankAlphabet => D.rankAlphabetWeight a = i + 1)).image
    D.rankAlphabetVector) ∪ finiteWeightedLieValues D.rankAlphabetVector D.rankAlphabetWeight i r

theorem finiteRankGenerators_span (i r : ℕ) :
    Submodule.span ℚ (D.finiteRankGenerators i r : Set L) = D.filtration.rankLayer i r := by
  classical
  rw [D.filtration.rankLayer_eq_weighted_tree_span D.rankAlphabetVector D.rankAlphabetWeight
    D.rankAlphabetWeight_pos D.rankAlphabetVector_mem D.rankAlphabet_spans_layer]
  rw [weightedLieTreeSpan_eq_finite_span _ _ D.rankAlphabetWeight_pos]
  have hleaf : Submodule.span ℚ
      (((Finset.univ.filter (fun a : D.RankAlphabet => D.rankAlphabetWeight a = i + 1)).image
        D.rankAlphabetVector : Finset L) : Set L) = D.filtration.layer (i + 1) := by
    simpa only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
      true_and] using D.rankAlphabet_span_layer (i + 1) (Nat.succ_pos i)
  change Submodule.span ℚ ((_ ∪ _ : Finset L) : Set L) = _
  rw [Finset.coe_union, Submodule.span_union, hleaf]

theorem finiteRankGenerators_card_le (i r : ℕ) (hi : i ≤ s) :
    (D.finiteRankGenerators i r).card ≤
      (s + 1) * d + ((s + 1) * d + 2) ^ (3 ^ s) := by
  classical
  have hleaf : ((Finset.univ.filter
      (fun a : D.RankAlphabet => D.rankAlphabetWeight a = i + 1)).image D.rankAlphabetVector).card ≤
      Fintype.card D.RankAlphabet := by
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ))
  have htree := finiteWeightedLieValues_card_le D.rankAlphabetVector D.rankAlphabetWeight i r
  have htree' : (finiteWeightedLieValues D.rankAlphabetVector D.rankAlphabetWeight i r).card ≤
      ((s + 1) * d + 2) ^ (3 ^ s) := by
    apply htree.trans
    apply (Nat.pow_le_pow_left (Nat.add_le_add_right D.rankAlphabet_card_le 2) _).trans
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hi)
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (hleaf.trans D.rankAlphabet_card_le) htree')

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem finiteRankGenerators_height {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (hb : ∀ i j k, RationalHeightLE (D.basis.repr (D.layerBasis i j) k) H)
    (i r : ℕ) (hi : i ≤ s) (x : L) (hx : x ∈ D.finiteRankGenerators i r) (k : Fin d) :
    RationalHeightLE (D.basis.repr x k) (lieTreeHeight d H s) := by
  classical
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact (hb a.1 a.2 k).mono (lieTreeHeight_ge_input d H s)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    have h := finiteLieTrees_coordinate_height D.basis D.rankAlphabetVector hc
      (fun a j => hb a.1 a.2 j) i a (Finset.mem_filter.mp ha).1 k
    simp only [Fintype.card_fin] at h
    exact h.mono (lieTreeHeight_mono d H hi)

theorem exists_rankLayer_basis_height {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (hb : ∀ i j k, RationalHeightLE (D.basis.repr (D.layerBasis i j) k) H)
    (i r : ℕ) (hi : i ≤ s) :
    ∃ b : Basis (Fin (finrank ℚ (D.filtration.rankLayer i r))) ℚ (D.filtration.rankLayer i r),
      ∀ j k, RationalHeightLE (D.basis.repr (b j : L) k) (lieTreeHeight d H s) := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (D.finiteRankGenerators i r : Set L)
  rw [D.finiteRankGenerators_span] at hex
  obtain ⟨v, hv, hvspan, hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hvspan), ?_⟩
  intro j k
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  exact D.finiteRankGenerators_height hc hb i r hi (v j) (hv j) k

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_canonical_rank_basis_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ i r : ℕ, i ≤ s →
      ∃ b : Basis (Fin (finrank ℚ (D.filtration.rankLayer i r))) ℚ (D.filtration.rankLayer i r),
        (finrank ℚ (D.filtration.rankLayer i r) : ℝ) ≤ p ∧
        ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ (p + C) ^ C := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 3 : Polynomial ℕ) ^ (6 * s + 2))
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD i r hi
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hcost : (p + 3) ^ (6 * s + 2) ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have htree : (lieTreeHeight d ⌈Real.exp p⌉₊ s : ℝ) ≤ Real.exp ((p + 3) ^ (6 * s + 2)) := by
    simpa only [add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using
      lieTreeHeight_le_exp d ⌈Real.exp p⌉₊ s (p := p + 1) (by linarith)
        (hD.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
  obtain ⟨b, hb⟩ := D.exists_rankLayer_basis_height
    (fun a b c => rationalHeightLE_ceil_exp (hD.2.2.1 a b c))
    (fun a b c => rationalHeightLE_ceil_exp (hD.2.2.2 a b c)) i r hi
  refine ⟨b, ?_, fun j k => rationalLogHeight_le_of_height (hb j k)
    (htree.trans (Real.exp_le_exp.mpr hcost))⟩
  have hdim : finrank ℚ (D.filtration.rankLayer i r) ≤ d := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
      (D.filtration.rankLayer i r).finrank_le
  exact (Nat.cast_le.mpr hdim).trans hD.1

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ChosenBasisGeometryBounds
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem basis_geometry_of_forward_height {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (b : Basis ι ℚ L)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p + 1) :
    (Fintype.card ι : ℝ) ≤ p ∧
      (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 4) ^ 5) ∧
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 4) ^ 11) := by
  have hdim : (Fintype.card ι : ℝ) ≤ p := by
    rw [← finrank_eq_card_basis b, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp (p + 1)
  have hHp : (H : ℝ) ≤ Real.exp (p + 2) := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)
  have hentries : ∀ i j, RationalHeightLE (D.basis.repr (b i) j) H :=
    fun i j => rationalHeightLE_ceil_exp (hb i j)
  have hstructure : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp ((hD.2.2.1 i j k).trans (by linarith))
  have hp2 : 0 ≤ p + 2 := by linarith
  have hdim2 : (Fintype.card ι : ℝ) ≤ p + 2 := hdim.trans (by linarith)
  have hd2 : (Fintype.card (Fin d) : ℝ) ≤ p + 2 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 2 by linarith)
  have hinverse : (rationalSolveHeight (Fintype.card ι) H : ℝ) ≤ Real.exp ((p + 4) ^ 5) := by
    simpa only [show p + 2 + 2 = p + 4 by ring] using
      rationalSolveHeight_le_budget (Fintype.card ι) H hp2 hdim2 hHp
  have hbracket : (rationalLieStructureHeight (Fintype.card (Fin d))
      (max H (rationalSolveHeight (Fintype.card ι) H)) : ℝ) ≤ Real.exp ((p + 4) ^ 11) := by
    simpa only [show p + 2 + 2 = p + 4 by ring] using
      rationalLieStructureHeight_inverse_budget (Fintype.card (Fin d)) (Fintype.card ι) H hp2 hd2 hdim2 hHp
  exact ⟨hdim,
    fun i j => rationalLogHeight_le_of_height (inverse_basis_entries_height D.basis b hH hentries i j) hinverse,
    fun i j k => rationalLogHeight_le_of_height
      (basis_change_structure_height D.basis b hH hentries hstructure i j k) hbracket⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.NaturalFrequencyMultiples
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem rationalLogHeight_nat_mul (n : ℕ) {x : ℚ} {p : ℝ}
    (hx : rationalLogHeight x ≤ p) : rationalLogHeight ((n : ℚ) * x) ≤ p + n + 1 := by
  have hp : 0 ≤ p := (rationalLogHeight_nonneg x).trans hx
  have hn : RationalHeightLE (n : ℚ) (n + 1) := by
    simp [RationalHeightLE]
  apply rationalLogHeight_le_of_height (hn.mul (rationalHeightLE_ceil_exp hx))
  calc
    (((n + 1) * ⌈Real.exp p⌉₊ : ℕ) : ℝ) = ((n : ℝ) + 1) * (⌈Real.exp p⌉₊ : ℝ) := by push_cast; rfl
    _ ≤ Real.exp (n : ℝ) * Real.exp (p + 1) :=
      mul_le_mul (Real.add_one_le_exp _) (ceil_exp_le_exp_add_one hp)
        (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p + n + 1) := by rw [← Real.exp_add]; congr 1; ring

theorem realifyFunctional_nsmul {L : Type*} [AddCommGroup L] [Module ℚ L]
    (n : ℕ) (η : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L) :
    realifyFunctional (n • η) x = n • realifyFunctional η x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, LinearMap.smul_apply, nsmul_eq_mul,
      Rat.cast_mul, Rat.cast_natCast]
    ring
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AdaptedMarkedMapHeight
noncomputable section
namespace OAI

section

namespace Erdos3

def adaptedMarkedMapHeightBudget (p : ℝ) : ℝ :=
  (p + (p + 4) ^ 5 + (p + 2) ^ 4 + 2) ^ 4

theorem exists_adaptedMarkedMapHeightBudget_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → adaptedMarkedMapHeightBudget p ≤ (p + C) ^ C := by
  let P : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + 4) ^ 5 + (Polynomial.X + 2) ^ 4 + 2) ^ 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, adaptedMarkedMapHeightBudget, Polynomial.eval₂_pow] using hbound p hp

namespace RationalFilteredNilmanifold

open Module

theorem markedMap_basisChange_logHeight
    {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e)
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p)
    (hc : ∀ i j, rationalLogHeight (E.basis.repr (c i) j) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis i)) j) ≤ p) :
    ∀ i j, rationalLogHeight (c.repr (φ (b i)) j) ≤ adaptedMarkedMapHeightBudget p := by
  obtain ⟨_, hinv, _⟩ := E.basis_geometry_of_forward_height c hp hE
    (fun i j => (hc i j).trans (by linarith))
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin] using hD.1
  have he : (Fintype.card (Fin e) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin] using hE.1
  have hnative (i : ι) (j : Fin e) :
      rationalLogHeight (E.basis.repr (φ (b i)) j) ≤ (p + 2) ^ 4 :=
    linearMap_coordinate_logHeight D.basis E.basis φ hp hd hφ (b i) (hb i) j
  let q := p + (p + 4) ^ 5 + (p + 2) ^ 4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h5 : 0 ≤ (p + 4) ^ 5 := by positivity
  have h4 : 0 ≤ (p + 2) ^ 4 := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hinvq : (p + 4) ^ 5 ≤ q := by dsimp [q]; linarith
  have hnativeq : (p + 2) ^ 4 ≤ q := by dsimp [q]; linarith
  intro i j
  exact linearMap_coordinate_logHeight E.basis c LinearMap.id hq (he.trans hpq)
    (fun a k => (hinv a k).trans hinvq) (φ (b i))
    (fun k => (hnative i k).trans hnativeq) j

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSlowConstantProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_native_slow_left_constant_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (weight : Fin d → ℕ)
      (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ weight i}))
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      ∀ A : σ → ℝ, (∀ i, 0 < A i) → ∀ a : D.RealGroup,
      (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp p) →
      ∀ e : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      D.filtration.PolynomialSlowBound D.basis (fun _ => 1) A (Real.exp p) e →
      D.filtration.PolynomialSlowBound D.basis (fun _ => 1) A (Real.exp ((p + C) ^ C))
        (D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) a * e) := by
  obtain ⟨c, _, hproduct⟩ := exists_polynomial_slow_product_bound s 1 2
  let P : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ d D weight hF p hp hD hσ A hA a ha e he
  have hbound : (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  let cA := D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) a
  have hcA : D.filtration.PolynomialSlowBound D.basis (fun _ => 1) A (Real.exp p) cA :=
    D.filtration.polynomialSlowBound_constant D.basis (fun _ => 1) A hA (Real.exp_nonneg p) a ha
  have hsmall : Real.exp p ≤ Real.exp ((p + 1 + 2) ^ (1 : ℕ)) :=
    Real.exp_le_exp.mpr (by simp only [pow_one]; linarith)
  have hlist : ∀ r ∈ [cA, e], D.filtration.PolynomialSlowBound D.basis (fun _ => 1) A
      (Real.exp ((p + 1 + 2) ^ (1 : ℕ))) r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hA hsmall cA hcA
    · have hr' : r = e := List.mem_singleton.mp hr
      subst r
      exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hA hsmall e he
  have hout := hproduct D.filtration D.basis weight hF (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) ⌈Real.exp p⌉₊ (p + 1) (one_le_ceil_exp p) (by linarith)
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith : p ≤ p + 1))
    (hσ.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) A hA [cA, e]
    (by simp) hlist
  have hslow : D.filtration.PolynomialSlowBound D.basis (fun _ => 1) A
      (Real.exp ((p + 1 + c) ^ c)) (cA * e) := by
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hout
  exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hA
    (Real.exp_le_exp.mpr hbound) (cA * e) hslow

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AdaptedMapGeometryBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def adaptedMapGeometryBudget (p : ℝ) : ℝ :=
  (p + 3) ^ 11 + (p + 4) ^ 11 + adaptedMarkedMapHeightBudget (p + 1) + p + 2

theorem adaptedMapGeometryBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ adaptedMapGeometryBudget p := by
  unfold adaptedMapGeometryBudget adaptedMarkedMapHeightBudget
  positivity

theorem adaptedMapGeometryBudget_geometry {p : ℝ} (hp : 0 ≤ p) :
    (p + 3) ^ 11 ≤ adaptedMapGeometryBudget p := by
  have hinverse : 0 ≤ (p + 4) ^ 11 := by positivity
  have hmap : 0 ≤ adaptedMarkedMapHeightBudget (p + 1) := by
    unfold adaptedMarkedMapHeightBudget
    positivity
  unfold adaptedMapGeometryBudget
  linarith

theorem adaptedMapGeometryBudget_inverse {p : ℝ} (hp : 0 ≤ p) :
    (p + 4) ^ 11 ≤ adaptedMapGeometryBudget p := by
  have hgeometry : 0 ≤ (p + 3) ^ 11 := by positivity
  have hmap : 0 ≤ adaptedMarkedMapHeightBudget (p + 1) := by
    unfold adaptedMarkedMapHeightBudget
    positivity
  unfold adaptedMapGeometryBudget
  linarith

theorem adaptedMapGeometryBudget_markedMap {p : ℝ} (hp : 0 ≤ p) :
    adaptedMarkedMapHeightBudget (p + 1) ≤ adaptedMapGeometryBudget p := by
  have hgeometry : 0 ≤ (p + 3) ^ 11 := by positivity
  have hinverse : 0 ≤ (p + 4) ^ 11 := by positivity
  unfold adaptedMapGeometryBudget
  linarith

theorem adaptedMapGeometryBudget_parameter {p : ℝ} (hp : 0 ≤ p) :
    p + 2 ≤ adaptedMapGeometryBudget p := by
  have hgeometry : 0 ≤ (p + 3) ^ 11 := by positivity
  have hinverse : 0 ≤ (p + 4) ^ 11 := by positivity
  have hmap : 0 ≤ adaptedMarkedMapHeightBudget (p + 1) := by
    unfold adaptedMarkedMapHeightBudget
    positivity
  unfold adaptedMapGeometryBudget
  linarith

theorem exists_adaptedMapGeometryBudget_fixed_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      adaptedMapGeometryBudget p + 1 ≤ (p + 2) ^ C := by
  let P : Polynomial ℕ :=
    (Polynomial.X + 3) ^ 11 + (Polynomial.X + 4) ^ 11 +
      ((Polynomial.X + 1) + ((Polynomial.X + 1) + 4) ^ 5 +
        ((Polynomial.X + 1) + 2) ^ 4 + 2) ^ 4 + Polynomial.X + 2 + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, adaptedMapGeometryBudget, adaptedMarkedMapHeightBudget, Polynomial.eval₂_pow]
    using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SymbolRepresentativeTransport
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ M : Type*} [Fintype ι] [Fintype κ] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration M s) (b : Basis ι ℚ M) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (e : Basis κ ℚ M)

omit [Fintype κ] in
theorem realSymbolRepresentative_slow_original_coordinates (w : σ → ℕ)
    (T : σ → ℝ) (hT : ∀ j, 0 < T j) {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ j i, rationalLogHeight (e.repr (b j) i) ≤ p)
    (E : F.RealPolynomialSymbolGroup w) (hE : F.SymbolSlowBound b ω hF w T (Real.exp p) E)
    (α : σ →₀ ℕ) (i : κ) :
    |(e.baseChange ℝ).repr (coefficients (F.realSymbolRepresentative b ω hF w E.coord) α) i| ≤
      Real.exp ((p + 3) ^ 2) / monomialScale T α := by
  have hH : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hdim' : (Fintype.card ι : ℝ) ≤ Real.exp p :=
    hdim.trans (by linarith [Real.add_one_le_exp p])
  have hbound : (Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * Real.exp p ≤ Real.exp ((p + 3) ^ 2) := by
    calc
      _ ≤ Real.exp p * Real.exp (p + 1) * Real.exp p := by gcongr
      _ = Real.exp (3 * p + 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  calc
    _ ≤ (Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * (Real.exp p / monomialScale T α) :=
      real_basis_coordinates_bound b e (fun i j => rationalHeightLE_ceil_exp (hentries j i)) _
        (fun j => F.realSymbolRepresentative_slow_coefficients b ω hF w T hT
          (Real.exp_pos p).le E hE α j) i
    _ = ((Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * Real.exp p) / monomialScale T α := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hbound (monomialScale_pos T hT α).le

theorem realSymbolRepresentative_original_grid (w : σ → ℕ) (l : ℕ)
    (R : F.RealPolynomialSymbolGroup w) (hR : F.SymbolRationalGrid b ω hF w l R)
    (α : σ →₀ ℕ) :
    (fun i => (e.baseChange ℝ).repr (coefficients (F.realSymbolRepresentative b ω hF w R.coord) α) i)
      ∈ realDenominatorGrid (matrixDenominator (fun i j => e.repr (b j) i) * l) := by
  obtain ⟨z, hz⟩ := F.realSymbolRepresentative_rational_coefficients b ω hF w l R hR
  apply real_basis_coordinates_grid b e l
  exact ⟨fun j => z (α, j), funext (fun j => congrFun hz (α, j))⟩

theorem original_coordinate_denominator_bound {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hentries : ∀ j i, rationalLogHeight (e.repr (b j) i) ≤ p)
    (l : ℕ) (hl : (l : ℝ) ≤ Real.exp p) :
    ((matrixDenominator (fun i j => e.repr (b j) i) * l : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 3 + p) := by
  have hD : (matrixDenominator (fun i j => e.repr (b j) i) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power (fun i j => e.repr (b j) i) hp 1 hκ hι
    intro i j
    exact ((rationalLogHeight_le_iff _ _).mp (hentries j i)).2.trans
      (Real.exp_le_exp.mpr (by simp))
  rw [Nat.cast_mul]
  exact (mul_le_mul hD hl (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialBasisTransport
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (e : Basis κ ℚ L)
  (w : σ → ℕ)

theorem polynomialRationalGrid_change_basis (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w l g) :
    F.PolynomialRationalGrid e w
      (matrixDenominator (fun i j => e.repr (b j) i) * l) g := by
  classical
  obtain ⟨z, hz⟩ := hg
  have hgrid (α : σ →₀ ℕ) :
      (fun i => (e.baseChange ℝ).repr
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i) ∈
        realDenominatorGrid (matrixDenominator (fun i j => e.repr (b j) i) * l) := by
    apply real_basis_coordinates_grid b e l
    exact ⟨fun j => z (α, j), funext fun j => congrFun hz (α, j)⟩
  choose a ha using hgrid
  exact ⟨fun z => a z.1 z.2, funext fun z => congrFun (ha z.1) z.2⟩

omit [Fintype κ] in
theorem polynomialSlowBound_change_basis_exp (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {p : ℝ} (hp : 0 ≤ p) (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ j i, rationalLogHeight (e.repr (b j) i) ≤ p)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T (Real.exp p) g) :
    F.PolynomialSlowBound e w T (Real.exp ((p + 3) ^ 2)) g := by
  have hH : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hdim' : (Fintype.card ι : ℝ) ≤ Real.exp p :=
    hdim.trans (by linarith [Real.add_one_le_exp p])
  have hbound : (Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * Real.exp p ≤ Real.exp ((p + 3) ^ 2) := by
    calc
      _ ≤ Real.exp p * Real.exp (p + 1) * Real.exp p := by gcongr
      _ = Real.exp (3 * p + 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  intro α i
  calc
    _ ≤ (Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * (Real.exp p / monomialScale T α) :=
      real_basis_coordinates_bound b e (fun i j => rationalHeightLE_ceil_exp (hentries j i)) _
        (fun j => hg α j) i
    _ = ((Fintype.card ι : ℝ) * ⌈Real.exp p⌉₊ * Real.exp p) / monomialScale T α := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hbound (monomialScale_pos T hT α).le

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TopInvariantReconstructionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_topInvariant_reconstruction_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M σ : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d n : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (Q : RationalFilteredNilmanifold M s n) {w : σ → ℕ}
      (T : D.Niltest w) (S : Q.Niltest w) (p : ℝ),
      0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
      S.normBound = T.normBound →
      S.lipBound = rationalReconstructionLipschitzBound s d n ⌈Real.exp p⌉₊
        T.lipBound T.normBound →
      S.ComplexityLE ((p + C) ^ C) := by
  obtain ⟨a, _, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 1 + Polynomial.C a) ^ a + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M σ _ _ _ _ _ _ _ _ _ _ _ _ d n D Q w T S p hp hT hQ hSn hSl
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.lipBound.coe_nonneg]
  have hL : (T.lipBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.normBound.coe_nonneg]
  have hpp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  let r := (p + 1 + a) ^ a
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : (S.lipBound : ℝ) ≤ Real.exp r := by
    rw [hSl]
    exact hcost d n ⌈Real.exp p⌉₊ T.lipBound T.normBound (p + 1) (by linarith)
      (hT.1.1.trans (by linarith)) (hQ.1.trans (by linarith))
      (ceil_exp_le_exp_add_one hp) (hL.trans hpp) (hB.trans hpp)
  have hnum : 2 + (S.normBound : ℝ) + (S.lipBound : ℝ) ≤ Real.exp (r + p + 4) := by
    have hSn' : (S.normBound : ℝ) ≤ Real.exp (r + p) := by
      rw [hSn]
      exact hB.trans (Real.exp_le_exp.mpr (by linarith))
    have hSl' : (S.lipBound : ℝ) ≤ Real.exp (r + p) :=
      hK.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ 4 * Real.exp (r + p) := by
        linarith [Real.one_le_exp (show 0 ≤ r + p by linarith)]
      _ ≤ Real.exp 4 * Real.exp (r + p) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbound : r + p + 4 ≤ (p + C) ^ C := by
    simpa [r, P, X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨hQ.mono Q ((by linarith : p ≤ r + p + 4).trans hbound), ?_⟩
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr hnum).trans hbound

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LayerOneTransportBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem layerOne_basis_transport_height_le_exp (a m J : ℕ) (C p : ℝ)
    (hp : 0 ≤ p) (ha : (a : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hC0 : 0 ≤ C) (hC : C ≤ Real.exp p) (hJ : (J : ℝ) ≤ Real.exp p) :
    (((a + 1) * (max m (Nat.ceil ((m : ℝ) * C)) * J) ^ a : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 3) := by
  have hprod : (m : ℝ) * C ≤ Real.exp (2 * p) := by
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hm hC hC0 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hheight : ((max m (Nat.ceil ((m : ℝ) * C)) : ℕ) : ℝ) ≤ Real.exp (2 * p + 1) := by
    rw [Nat.cast_max]
    apply max_le
    · exact hm.trans (Real.exp_le_exp.mpr (by linarith))
    · calc
        _ ≤ (Nat.ceil (Real.exp (2 * p)) : ℝ) := Nat.cast_le.mpr (Nat.ceil_mono hprod)
        _ ≤ _ := ceil_exp_le_exp_add_one (by positivity)
  have hHJ : ((max m (Nat.ceil ((m : ℝ) * C)) : ℕ) : ℝ) * J ≤ Real.exp (3 * p + 1) := by
    calc
      _ ≤ Real.exp (2 * p + 1) * Real.exp p :=
        mul_le_mul hheight hJ (Nat.cast_nonneg J) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg J)) hHJ a
  rw [← Real.exp_nat_mul] at hpow
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
  calc
    _ ≤ Real.exp a * Real.exp ((a : ℝ) * (3 * p + 1)) :=
      mul_le_mul (Real.add_one_le_exp a) hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp ((a : ℝ) * (3 * p + 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (p * (3 * p + 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (by positivity))
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hp (sq_nonneg p)])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ControlledKernelSplitTransport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_controlled_kernel_split_equiv {H ι κ ν τ : Type*}
    [AddCommGroup H] [Module ℝ H] [Fintype ι] [Fintype κ] [Fintype ν]
    (e : H ≃ₗ[ℝ] (ι → ℝ)) (U K : Submodule ℝ H)
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ)
    (hAspan : Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) = U.map e.toLinearMap)
    (hBspan : Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) = K.map e.toLinearMap)
    (b : ν → K) (hb : ∀ j, e (b j).val = (B.map (Rat.castHom ℝ)).col j)
    (R : K →ₗ[ℝ] (τ → ℝ)) (n : ℕ) (hR : ∀ j, R (b j) ∈ realDenominatorGrid n)
    {J l : ℕ} (hJ : 1 ≤ J) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) J) (hB : ∀ i j, RationalHeightLE (B i j) J)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hJp : (J : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ split : H →ₗ[ℝ] K,
        (∀ x, x ∈ U ⊔ K → x - (split x).val ∈ U) ∧
        (∀ x, ‖e (split x).val‖ ≤ Real.exp ((p + 2) ^ 19) * ‖e x‖) ∧
        ∀ x, e x ∈ realDenominatorGrid l → R (split x) ∈ realDenominatorGrid (n * m) := by
  let eK : K ≃ₗ[ℝ] K.map e.toLinearMap := e.submoduleMap K
  let R' := R.comp eK.symm.toLinearMap
  have hb' : ∀ j, (eK (b j)).val = (B.map (Rat.castHom ℝ)).col j := hb
  have hR' : ∀ j, R' (eK (b j)) ∈ realDenominatorGrid n := by
    intro j
    simpa only [R', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using hR j
  obtain ⟨m, hm, hmp, split', hsplit', hnorm, hgrid⟩ :=
    exists_controlled_kernel_split (U.map e.toLinearMap) (K.map e.toLinearMap)
      A B hAspan hBspan (fun j => eK (b j)) hb' R' n hR' hJ hl hA hB hp hι hcols hJp hlp
  let split : H →ₗ[ℝ] K := eK.symm.toLinearMap.comp (split'.comp e.toLinearMap)
  have hsplit (x : H) : e (split x).val = (split' (e x)).val :=
    congrArg Subtype.val (eK.apply_symm_apply (split' (e x)))
  refine ⟨m, hm, hmp, split, ?_, ?_, ?_⟩
  · intro x hx
    have hex : e x ∈ U.map e.toLinearMap ⊔ K.map e.toLinearMap := by
      rw [← Submodule.map_sup]
      exact ⟨x, hx, rfl⟩
    have hmem : e (x - (split x).val) ∈ U.map e.toLinearMap := by
      rw [map_sub, hsplit]
      exact hsplit' (e x) hex
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem
  · intro x
    rw [hsplit]
    exact hnorm (e x)
  · intro x hx
    exact hgrid (e x) hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.HorizontalSeparationTransport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem horizontal_parts_separation_equiv {H ι κ ν σ : Type*}
    [AddCommGroup H] [Module ℝ H] [Fintype ι] [Fintype κ] [Fintype ν]
    (e : H ≃ₗ[ℝ] (ι → ℝ)) (U K : Submodule ℝ H)
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ)
    (hAspan : Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) = U.map e.toLinearMap)
    (hBspan : Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) = K.map e.toLinearMap)
    {J l : ℕ} (hJ : 1 ≤ J) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) J) (hB : ∀ i j, RationalHeightLE (B i j) J)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hJp : (J : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) (i : σ)
    (y small rational : H) (k : K) (hsystem : y = small + rational + k.val)
    (hy : y ∈ U) (hs : ‖e small‖ ≤ Real.exp p / T i)
    (hr : e rational ∈ realDenominatorGrid l) :
    small ∈ U ⊔ K ∧ rational ∈ U ⊔ K := by
  classical
  let M := Matrix.fromCols A B
  have hM : ∀ i j, RationalHeightLE (M i j) J := by
    intro i j
    cases j with
    | inl j => exact hA i j
    | inr j => exact hB i j
  have hspan : Submodule.span ℝ (Set.range (fun j i => (M i j : ℝ))) =
      U.map e.toLinearMap ⊔ K.map e.toLinearMap := by
    change Submodule.span ℝ (Set.range ((Matrix.fromCols A B).map (Rat.castHom ℝ)).col) = _
    rw [real_column_span_fromCols, hAspan, hBspan]
  have heq : e y = e small + e rational + e k.val := by rw [hsystem, map_add, map_add]
  have hs' : ‖e small‖ ≤ Real.exp p / monomialScale T (Finsupp.single i 1) := by
    simpa [monomialScale] using hs
  have hparts := horizontal_parts_separation (U.map e.toLinearMap) (K.map e.toLinearMap)
    M hspan hJ hl hM hp hι hcols hJp hlp T hT
    (show (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 by simp) (e y) (e small) (e rational) (e k.val)
    heq ⟨y, hy, rfl⟩ ⟨k.val, k.property, rfl⟩ hs' hr
  have hmem (x : H) (hx : e x ∈ U.map e.toLinearMap ⊔ K.map e.toLinearMap) : x ∈ U ⊔ K := by
    rw [← Submodule.map_sup, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hx
    exact hx
  exact ⟨hmem small hparts.1, hmem rational hparts.2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RationalModelCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

abbrev RationalModelCoordinateIndex (s d : ℕ) :=
  (Fin d × Fin d × Fin d) ⊕ (Fin (s + 1) × Fin d × Fin d)

namespace RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

noncomputable def paddedLayerVector (i : Fin (s + 1)) (k : Fin d) : L :=
  if h : k.val < finrank ℚ (D.filtration.layer (i.val + 1)) then
    (D.layerBasis i ⟨k.val, h⟩ : L) else 0

theorem paddedLayerVector_span (i : Fin (s + 1)) :
    Submodule.span ℚ (Set.range (D.paddedLayerVector i)) = D.filtration.layer (i.val + 1) := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hd : finrank ℚ (D.filtration.layer (i.val + 1)) ≤ d := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
      (D.filtration.layer (i.val + 1)).finrank_le
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    dsimp only [paddedLayerVector]
    split_ifs
    · exact (D.layerBasis i _).property
    · exact Submodule.zero_mem _
  · intro x hx
    have hb (k : Fin (finrank ℚ (D.filtration.layer (i.val + 1)))) :
        (D.layerBasis i k : L) ∈ Submodule.span ℚ (Set.range (D.paddedLayerVector i)) := by
      apply Submodule.subset_span
      refine ⟨⟨k.val, k.isLt.trans_le hd⟩, ?_⟩
      simp only [paddedLayerVector, k.isLt, dite_true]
    have heq : (∑ k, (D.layerBasis i).repr ⟨x, hx⟩ k • (D.layerBasis i k : L)) = x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val ((D.layerBasis i).sum_repr ⟨x, hx⟩)
    rw [← heq]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hb k))

theorem paddedLayerVector_height {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (i : Fin (s + 1)) (j k : Fin d) :
    rationalLogHeight (D.basis.repr (D.paddedLayerVector i j) k) ≤ p := by
  dsimp only [paddedLayerVector]
  split_ifs
  · exact hD.2.2.2 i _ k
  · simpa [rationalLogHeight] using hp

noncomputable def rationalModelCoordinates : RationalModelCoordinateIndex s d → ℚ
  | .inl z => lieStructureConstants D.basis z.1 z.2.1 z.2.2
  | .inr z => D.basis.repr (D.paddedLayerVector z.1 z.2.1) z.2.2

theorem rationalModelCoordinates_height {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (z : RationalModelCoordinateIndex s d) :
    rationalLogHeight (D.rationalModelCoordinates z) ≤ p := by
  rcases z with z | z
  · exact hD.2.2.1 z.1 z.2.1 z.2.2
  · exact D.paddedLayerVector_height hp hD z.1 z.2.1 z.2.2

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeTotalDegreeMultifiltration
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_totalDegree_layer_basis (n : ℕ) {p : ℝ} (hD : D.GeometryComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (D.filtration.layer n))) ℚ (D.filtration.layer n),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ p := by
  by_cases hn : n = 0
  · subst n
    have hzero : D.filtration.layer 0 = D.filtration.layer 1 :=
      D.filtration.totalDegree_zero_layer.trans D.filtration.one_eq_top.symm
    rw [hzero]
    exact D.exists_positive_layer_basis 1 le_rfl hD
  · exact D.exists_positive_layer_basis n (by omega) hD

noncomputable def totalDegreeMultidegree (σ : Type*) [Fintype σ] [Nonempty σ]
    {p : ℝ} (hD : D.GeometryComplexityLE p) : D.MultidegreeStructure (fun _ : σ => s) where
  filtration := D.filtration.totalDegreeMultifiltration σ
  ordinary := rfl
  basis a := Classical.choose (D.exists_totalDegree_layer_basis (∑ i, (a i).val) hD)

theorem totalDegreeMultidegree_complexity (σ : Type*) [Fintype σ] [Nonempty σ]
    {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (D.totalDegreeMultidegree σ hD).ComplexityLE p :=
  ⟨hD, fun a => Classical.choose_spec (D.exists_totalDegree_layer_basis (∑ i, (a i).val) hD)⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CurrentLayerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def currentLayerConstructionBudget (p : ℝ) : ℝ := 2 * p + 2

def currentLayerRemovalBudget (p : ℝ) : ℝ :=
  2 * (p + 2) ^ 3 + (currentLayerConstructionBudget p + 2) ^ 36 +
    (currentLayerConstructionBudget p + 2) ^ 18 + currentLayerConstructionBudget p + 5 * p + 10

theorem currentLayerConstructionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ currentLayerConstructionBudget p := by unfold currentLayerConstructionBudget; positivity

theorem currentLayerRemovalBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ currentLayerRemovalBudget p := by
  unfold currentLayerRemovalBudget currentLayerConstructionBudget
  positivity

theorem le_currentLayerConstructionBudget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ currentLayerConstructionBudget p := by unfold currentLayerConstructionBudget; linarith

theorem current_layer_construction_budget_bounds {p M : ℝ} (hM : 0 ≤ M)
    (n j l : ℕ) (hn : (n : ℝ) ≤ p) (hj : 1 ≤ j) (hjp : (j : ℝ) ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hMp : M ≤ Real.exp p) :
    ((l * j : ℕ) : ℝ) ≤ Real.exp (currentLayerConstructionBudget p) ∧
      (n : ℝ) / j * M ≤ Real.exp (currentLayerConstructionBudget p) := by
  have hpE : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hexp : Real.exp (2 * p) ≤ Real.exp (currentLayerConstructionBudget p) := by
    apply Real.exp_le_exp.mpr
    unfold currentLayerConstructionBudget
    linarith
  constructor
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hl (hjp.trans hpE) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hexp
  · have hdiv : (n : ℝ) / j ≤ n := div_le_self (Nat.cast_nonneg _) hjR
    calc
      _ ≤ (n : ℝ) * M := mul_le_mul_of_nonneg_right hdiv hM
      _ ≤ Real.exp p * Real.exp p := mul_le_mul (hn.trans hpE) hMp hM (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hexp

theorem current_layer_coordinate_factor_bound {p : ℝ} (hp : 0 ≤ p)
    (n H : ℕ) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((n : ℝ) + 1) * (H + 1) ≤ Real.exp (2 * p + 1) := by
  have hplus : Real.exp p + 1 ≤ Real.exp (p + 1) := by
    calc
      _ ≤ Real.exp p * 2 := by linarith [Real.one_le_exp hp]
      _ ≤ Real.exp p * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hnplus : (n : ℝ) + 1 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hHplus : (H : ℝ) + 1 ≤ Real.exp (p + 1) := by linarith
  calc
    _ ≤ Real.exp p * Real.exp (p + 1) :=
      mul_le_mul hnplus hHplus (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem current_layer_removal_budget_bounds {p M : ℝ} (hp : 0 ≤ p)
    (a b j J Q l D E : ℕ) (ha : (a : ℝ) ≤ p) (hb : (b : ℝ) ≤ p) (hj : (j : ℝ) ≤ p)
    (hJ : (J : ℝ) ≤ Real.exp p) (hQ : (Q : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) (hM : M ≤ Real.exp p)
    (hD : (D : ℝ) ≤ Real.exp ((p + 2) ^ 3))
    (hE : (E : ℝ) ≤ Real.exp ((p + 2) ^ 3)) :
    p ≤ currentLayerRemovalBudget p ∧
      ((l * D * E : ℕ) : ℝ) * Real.exp ((currentLayerConstructionBudget p + 2) ^ 36) ≤
        Real.exp (currentLayerRemovalBudget p) ∧
      M + j * ((((a : ℝ) + 1) * (Q + 1)) * (((b : ℝ) + 1) * (J + 1)) *
        Real.exp ((currentLayerConstructionBudget p + 2) ^ 18 + currentLayerConstructionBudget p)) ≤
        Real.exp (currentLayerRemovalBudget p) ∧
      Real.exp ((currentLayerConstructionBudget p + 2) ^ 36) ≤ Real.exp (currentLayerRemovalBudget p) ∧
      (((b : ℝ) + 1) * (J + 1)) *
        Real.exp ((currentLayerConstructionBudget p + 2) ^ 18 + currentLayerConstructionBudget p) ≤
        Real.exp (currentLayerRemovalBudget p) ∧
      (E : ℝ) * Real.exp ((currentLayerConstructionBudget p + 2) ^ 36) ≤
        Real.exp (currentLayerRemovalBudget p) := by
  let t := currentLayerConstructionBudget p
  let u := (p + 2) ^ 3
  let r := (t + 2) ^ 36
  let v := (t + 2) ^ 18 + t
  have ht : 0 ≤ t := currentLayerConstructionBudget_nonneg hp
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hq : currentLayerRemovalBudget p = 2 * u + r + v + 5 * p + 10 := by
    dsimp [currentLayerRemovalBudget, u, r, v, t]
    ring
  have hpq : p ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hdenExp : p + u + u + r ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hsizeExp : 5 * p + 2 + v + 1 ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hrq : r ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hcorrExp : 2 * p + 1 + v ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hgridExp : u + r ≤ currentLayerRemovalBudget p := by rw [hq]; linarith
  have hfQ := current_layer_coordinate_factor_bound hp a Q ha hQ
  have hfJ := current_layer_coordinate_factor_bound hp b J hb hJ
  have hpE : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hcorr : (((b : ℝ) + 1) * (J + 1)) * Real.exp v ≤ Real.exp (2 * p + 1 + v) := by
    calc
      _ ≤ Real.exp (2 * p + 1) * Real.exp v := mul_le_mul_of_nonneg_right hfJ (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  refine ⟨hpq, ?_, ?_, Real.exp_le_exp.mpr hrq,
    hcorr.trans (Real.exp_le_exp.mpr hcorrExp), ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (Real.exp p * Real.exp u * Real.exp u) * Real.exp r := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul (mul_le_mul hl hD (Nat.cast_nonneg _) (Real.exp_nonneg _)) hE
          (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (p + u + u + r) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hdenExp
  · have hproduct : j * ((((a : ℝ) + 1) * (Q + 1)) * (((b : ℝ) + 1) * (J + 1)) * Real.exp v) ≤
        Real.exp (5 * p + 2 + v) := by
      calc
        _ ≤ Real.exp p * ((Real.exp (2 * p + 1) * Real.exp (2 * p + 1)) * Real.exp v) := by
          apply mul_le_mul (hj.trans hpE) _ (by positivity) (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfQ hfJ (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hM' : M ≤ Real.exp (5 * p + 2 + v) := hM.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ Real.exp (5 * p + 2 + v) * 2 := by linarith
      _ ≤ Real.exp (5 * p + 2 + v) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (5 * p + 2 + v + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsizeExp
  · calc
      _ ≤ Real.exp u * Real.exp r := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
      _ = Real.exp (u + r) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hgridExp

theorem exists_current_layer_uniform_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      separationBudget (currentLayerConstructionBudget p) +
        separationBudget (currentLayerRemovalBudget p) + currentLayerRemovalBudget p ≤ (p + C) ^ C := by
  let T : Polynomial ℕ := 2 * Polynomial.X + 2
  let Q : Polynomial ℕ := 2 * (Polynomial.X + 2) ^ 3 + (T + 2) ^ 36 + (T + 2) ^ 18 + T + 5 * Polynomial.X + 10
  let B : Polynomial ℕ := ((T + 2) ^ 48 + (T + 2) ^ 24 + T + 1) +
    ((Q + 2) ^ 48 + (Q + 2) ^ 24 + Q + 1) + Q
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [B, Q, T, separationBudget, currentLayerConstructionBudget, currentLayerRemovalBudget,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BracketStepBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def bracketConstructionBudget (p : ℝ) : ℝ := (p + 2) ^ 3 + 3 * p + 2

def bracketCorrectionBudget (p : ℝ) : ℝ :=
  (bracketConstructionBudget p + 2) ^ 36 + (bracketConstructionBudget p + 2) ^ 18 +
    bracketConstructionBudget p + (p + 2) ^ 3 + 2 * p + 1

theorem bracketConstructionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ bracketConstructionBudget p := by unfold bracketConstructionBudget; positivity

theorem bracketCorrectionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ bracketCorrectionBudget p := by
  have hq := bracketConstructionBudget_nonneg hp
  unfold bracketCorrectionBudget
  positivity

theorem bracket_construction_budget_bounds {p : ℝ} (hp : 0 ≤ p) :
    p ≤ bracketConstructionBudget p ∧ (p + 2) ^ 2 ≤ bracketConstructionBudget p ∧
      (p + 2) ^ 3 + p ≤ bracketConstructionBudget p ∧
      3 * p + 1 ≤ bracketConstructionBudget p := by
  have hc : 0 ≤ (p + 2) ^ 3 := by positivity
  have hpow : (p + 2) ^ 2 ≤ (p + 2) ^ 3 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 2) (by decide : 2 ≤ 3)
  unfold bracketConstructionBudget
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem bracket_correction_budget_bounds {p : ℝ} (hp : 0 ≤ p)
    (n J D : ℕ) (hn : (n : ℝ) ≤ p) (hJ : (J : ℝ) ≤ Real.exp p)
    (hD : (D : ℝ) ≤ Real.exp ((p + 2) ^ 3)) :
    (((n : ℝ) + 1) * (J + 1)) *
        Real.exp ((bracketConstructionBudget p + 2) ^ 18 + bracketConstructionBudget p) ≤
        Real.exp (bracketCorrectionBudget p) ∧
      (D : ℝ) * Real.exp ((bracketConstructionBudget p + 2) ^ 36) ≤
        Real.exp (bracketCorrectionBudget p) := by
  have hq := bracketConstructionBudget_nonneg hp
  have h36 : 0 ≤ (bracketConstructionBudget p + 2) ^ 36 := by positivity
  have h18 : 0 ≤ (bracketConstructionBudget p + 2) ^ 18 := by positivity
  have h3 : 0 ≤ (p + 2) ^ 3 := by positivity
  constructor
  · calc
      _ ≤ Real.exp (2 * p + 1) *
          Real.exp ((bracketConstructionBudget p + 2) ^ 18 + bracketConstructionBudget p) :=
        mul_le_mul_of_nonneg_right (current_layer_coordinate_factor_bound hp n J hn hJ)
          (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 1 +
          ((bracketConstructionBudget p + 2) ^ 18 + bracketConstructionBudget p)) :=
        (Real.exp_add _ _).symm
      _ ≤ _ := by apply Real.exp_le_exp.mpr; unfold bracketCorrectionBudget; linarith
  · calc
      _ ≤ Real.exp ((p + 2) ^ 3) * Real.exp ((bracketConstructionBudget p + 2) ^ 36) :=
        mul_le_mul_of_nonneg_right hD (Real.exp_nonneg _)
      _ = Real.exp ((p + 2) ^ 3 + (bracketConstructionBudget p + 2) ^ 36) :=
        (Real.exp_add _ _).symm
      _ ≤ _ := by apply Real.exp_le_exp.mpr; unfold bracketCorrectionBudget; linarith

theorem exists_bracket_uniform_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      separationBudget (bracketConstructionBudget p) + bracketCorrectionBudget p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ 3 + 3 * Polynomial.X + 2
  let B : Polynomial ℕ := (Q + 2) ^ 48 + (Q + 2) ^ 24 + Q + 1 +
    ((Q + 2) ^ 36 + (Q + 2) ^ 18 + Q + (Polynomial.X + 2) ^ 3 + 2 * Polynomial.X + 1)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [B, Q, separationBudget, bracketCorrectionBudget, bracketConstructionBudget,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.NiltestConjugateFrequency
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realifyFunctional_neg {V : Type*} [AddCommGroup V] [Module ℚ V]
    (eta : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional (-eta) x = -realifyFunctional eta x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realifyFunctional_tmul, LinearMap.neg_apply, Rat.cast_neg, mul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem conjugate_vertical (T : D.Niltest w) (eta : L →ₗ[ℚ] ℚ)
    (hvert : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      T.observable (z • x) = CircleFourier.character
        ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x)
    (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s) (x : D.Space) :
    T.conjugate.observable (z • x) = CircleFourier.character
      ((realifyFunctional (-eta) z.coord : ℝ) : CircleFourier.Circle) * T.conjugate.observable x := by
  change star (T.observable (z • x)) = _ * star (T.observable x)
  rw [hvert z hz x, star_mul, realifyFunctional_neg, AddCircle.coe_neg, CircleFourier.character_neg]
  exact mul_comm _ _

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.LieSubalgebraRepresentativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rational_matrix_column_mem_denominatorGrid {ι κ : Type*}
    [Fintype ι] [Fintype κ] (S : Matrix ι κ ℚ) (j : κ) :
    (fun i => (S i j : ℝ)) ∈ realDenominatorGrid (matrixDenominator S) := by
  classical
  refine ⟨fun i => clearedMatrix S i j, funext (fun i => ?_)⟩
  exact (matrixDenominator_mul_entry_real S i j).symm

theorem rational_matrix_entry_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℚ) {p : ℝ} (hp : 0 ≤ p) (a : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hS : ∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ a) ∧
      ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a)) :
    (∀ i j, |(S i j : ℝ)| ≤ Real.exp ((p + 2) ^ a)) ∧
    0 < matrixDenominator S ∧
    (matrixDenominator S : ℝ) ≤ Real.exp ((p + 2) ^ (a + 2)) ∧
    ∀ i j, ∃ z : ℤ, (matrixDenominator S : ℝ) * (S i j : ℝ) = z := by
  refine ⟨?_, matrixDenominator_pos S, ?_, ?_⟩
  · intro i j
    exact (rational_abs_real_le_numerator (S i j)).trans (hS i j).1
  · apply matrixDenominator_le_exp_power S hp a hι hκ
    intro i j
    exact (hS i j).2
  · exact matrixDenominator_mul_entry_real_integral S

theorem rational_section_entry_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hS : ∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 45) ∧
      ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 45)) :
    (∀ i j, |(S i j : ℝ)| ≤ Real.exp ((p + 2) ^ 45)) ∧
    ∃ q : ℕ, q = matrixDenominator S ∧ 0 < q ∧
      (q : ℝ) ≤ Real.exp ((p + 2) ^ 47) ∧
      ∀ i j, ∃ z : ℤ, (q : ℝ) * (S i j : ℝ) = z := by
  obtain ⟨hentry, hpos, hden, hint⟩ := rational_matrix_entry_budget S hp 45 hι hκ hS
  exact ⟨hentry, matrixDenominator S, rfl, hpos, hden, hint⟩

end Erdos3

end

section

namespace Erdos3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem representativeInclusion_scaledIntegerGrid_subset (A : Matrix ι κ ℚ) (l : ℕ) :
    scaledIntegerGrid (l * matrixDenominator A) ⊆ A.mulVec ⁻¹' scaledIntegerGrid l := by
  classical
  rintro x ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := integralVector_denominator_mulVec A (fun i => (z i : ℚ))
    ⟨z, fun _ => rfl⟩
  refine ⟨w, ?_⟩
  rw [Matrix.mulVec_smul, Nat.cast_mul, mul_smul, funext hw]

theorem representativeInclusion_matrixDenominator_le_exp
    (A : Matrix ι κ ℚ) {p : ℝ} {H : ℕ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hH : (H : ℝ) ≤ Real.exp p) :
    (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  apply matrixDenominator_le_exp_power A hp 1 hι hκ
  intro i j
  have hd : ((A i j).den : ℝ) ≤ H := by exact_mod_cast (hA i j).2
  simpa only [pow_one] using
    hd.trans (hH.trans (Real.exp_le_exp.mpr (by linarith : p ≤ p + 2)))

theorem representativeInclusion_denominator_spec
    (A : Matrix ι κ ℚ) {p : ℝ} {H : ℕ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hH : (H : ℝ) ≤ Real.exp p) :
    0 < matrixDenominator A ∧
      (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ∀ i j, ∃ z : ℤ, (matrixDenominator A : ℝ) * (A i j : ℝ) = (z : ℝ) :=
  ⟨matrixDenominator_pos A,
    representativeInclusion_matrixDenominator_le_exp A hp hι hκ hA hH,
    matrixDenominator_mul_entry_real_integral A⟩

theorem representativeInclusion_gridDenominator_le_exp
    (A : Matrix ι κ ℚ) (l : ℕ) {p : ℝ} {H : ℕ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((l * matrixDenominator A : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  have hq := representativeInclusion_matrixDenominator_le_exp A hp hι hκ hA hH
  have hbudget : p + (p + 2) ^ 3 ≤ (p + 2) ^ 4 := by
    have hc : p ≤ (p + 2) ^ 3 := le_power_budget hp (by norm_num)
    calc
      _ ≤ 2 * (p + 2) ^ 3 := by linarith
      _ ≤ (p + 2) * (p + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 3) :=
      mul_le_mul hl hq (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p + (p + 2) ^ 3) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbudget

end Erdos3

end

section

namespace Erdos3
open Module
open scoped Matrix

def lieSubalgebraRepresentativeHeight (d r H : ℕ) : ℕ :=
  rationalLieStructureHeight d (max H (rationalSolveHeight r H))

noncomputable def lieSubalgebraRepresentativeParameter (p : ℝ) : ℝ := (p + 2) ^ 12

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [LieRing L] [LieAlgebra ℚ L]

theorem lieSubalgebraRepresentative_bracket_height (b : Basis ι ℚ L)
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hinc : ∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) :
    ∀ i j k, RationalHeightLE (lieStructureConstants bk i j k)
      (lieSubalgebraRepresentativeHeight (Fintype.card ι) (Fintype.card κ) H) := by
  obtain ⟨P, hP, hPH, hsource⟩ := exists_bounded_lie_embedding_retraction bk b K.incl
    (fun _ _ h => Subtype.ext h) hH hc (by
      intro i j
      rw [LinearMap.toMatrix_apply]
      exact hinc i j)
  exact hsource

theorem lieSubalgebraRepresentativeHeight_le_exp (d r H : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hr : (r : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (lieSubalgebraRepresentativeHeight d r H : ℝ) ≤ Real.exp ((p + 2) ^ 11) :=
  rationalLieStructureHeight_inverse_budget d r H hp hd hr hH

theorem lieSubalgebraRepresentativeParameter_dimension {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    (r : ℝ) ≤ lieSubalgebraRepresentativeParameter p :=
  hr.trans (le_power_budget hp (by decide : 1 ≤ 12))

theorem lieSubalgebraRepresentativeParameter_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < lieSubalgebraRepresentativeParameter p := by
  unfold lieSubalgebraRepresentativeParameter
  positivity

theorem lieSubalgebraRepresentativeHeight_le_exp_parameter (d r H : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hr : (r : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (lieSubalgebraRepresentativeHeight d r H : ℝ) ≤
      Real.exp (lieSubalgebraRepresentativeParameter p) := by
  apply (lieSubalgebraRepresentativeHeight_le_exp d r H hp hd hr hH).trans
  apply Real.exp_le_exp.mpr
  exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 11 ≤ 12)

noncomputable def lieSubalgebraInclusionDenominator (b : Basis ι ℚ L)
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) : ℕ :=
  matrixDenominator (fun i j => b.repr (bk j : L) i)

theorem lieSubalgebraInclusionDenominator_spec {ι κ L : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [LieRing L] [LieAlgebra ℚ L] (b : Basis ι ℚ L)
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hinc : ∀ i j, RationalHeightLE (b.repr (bk j : L) i) H)
    (hH : (H : ℝ) ≤ Real.exp p) :
    0 < lieSubalgebraInclusionDenominator b K bk ∧
      (lieSubalgebraInclusionDenominator b K bk : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ∀ i j, ∃ z : ℤ, (lieSubalgebraInclusionDenominator b K bk : ℝ) *
        (b.repr (bk j : L) i : ℝ) = (z : ℝ) :=
  representativeInclusion_denominator_spec (fun i j => b.repr (bk j : L) i)
    hp hι hκ hinc hH

theorem lieSubalgebraInclusionDenominator_grid_bound {ι κ L : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [LieRing L] [LieAlgebra ℚ L]
    (b : Basis ι ℚ L)
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) (l : ℕ) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hinc : ∀ i j, RationalHeightLE (b.repr (bk j : L) i) H)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((l * lieSubalgebraInclusionDenominator b K bk : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) :=
  representativeInclusion_gridDenominator_le_exp (fun i j => b.repr (bk j : L) i)
    l hp hι hκ hinc hH hl

theorem lieSubalgebraRepresentativeBudget_spec (b : Basis ι ℚ L)
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) (l : ℕ) {H : ℕ} {p : ℝ}
    (hHpos : 1 ≤ H) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hinc : ∀ i j, RationalHeightLE (b.repr (bk j : L) i) H)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    let HC := lieSubalgebraRepresentativeHeight (Fintype.card ι) (Fintype.card κ) H
    let q := lieSubalgebraInclusionDenominator b K bk
    let t := lieSubalgebraRepresentativeParameter p
    (∀ i j k, RationalHeightLE (lieStructureConstants bk i j k) HC) ∧
      (HC : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧ 0 < q ∧
      (q : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ((l * q : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧
      0 < t ∧ (Fintype.card κ : ℝ) ≤ t ∧
      (HC : ℝ) ≤ Real.exp t ∧ ((l * q : ℕ) : ℝ) ≤ Real.exp t := by
  dsimp only
  have hq := lieSubalgebraInclusionDenominator_spec b K bk hp hι hκ hinc hH
  have hgrid := lieSubalgebraInclusionDenominator_grid_bound b K bk l hp hι hκ hinc hH hl
  refine ⟨lieSubalgebraRepresentative_bracket_height b K bk hHpos hc hinc,
    lieSubalgebraRepresentativeHeight_le_exp _ _ H hp hι hκ hH,
    hq.1, hq.2.1, hgrid, lieSubalgebraRepresentativeParameter_pos hp,
    lieSubalgebraRepresentativeParameter_dimension hp hκ,
    lieSubalgebraRepresentativeHeight_le_exp_parameter _ _ H hp hι hκ hH, ?_⟩
  apply hgrid.trans (Real.exp_le_exp.mpr ?_)
  exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 4 ≤ 12)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.QuotientDetectorHeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem quotient_detector_height_budget {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ ⌈Real.exp ((p + 2) ^ 7)⌉₊ ∧
    (⌈Real.exp ((p + 2) ^ 7)⌉₊ : ℝ) ≤ Real.exp ((p + 2) ^ 8) := by
  refine ⟨one_le_ceil_exp _, ?_⟩
  apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 7)).trans
  apply Real.exp_le_exp.mpr
  have hpow : 1 ≤ (p + 2) ^ 7 := one_le_pow₀ (by linarith)
  calc
    (p + 2) ^ 7 + 1 ≤ (p + 2) ^ 7 + (p + 2) ^ 7 := by linarith
    _ = (p + 2) ^ 7 * 2 := by ring
    _ ≤ (p + 2) ^ 7 * (p + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (p + 2) ^ 8 := (pow_succ (p + 2) 7).symm

theorem rationalHeightLE_ceil_exp_of_entries {q : ℚ} {r : ℝ}
    (hq : (q.num.natAbs : ℝ) ≤ Real.exp r ∧ (q.den : ℝ) ≤ Real.exp r) :
    RationalHeightLE q ⌈Real.exp r⌉₊ :=
  ⟨Nat.cast_le.mp (hq.1.trans (Nat.le_ceil _)),
    Nat.cast_le.mp (hq.2.trans (Nat.le_ceil _))⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.StepOneSplittingBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem stepOne_linear_budget {p : ℝ} (hp : 0 ≤ p) :
    3 * p + 1 ≤ (p + 2) ^ 4 := by
  have hs : 3 * p + 1 ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  exact hs.trans (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 2 ≤ 4))

theorem stepOne_denominator_budget {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p + 2) ^ 4) :=
  (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr
    ((show p + 1 ≤ 3 * p + 1 by linarith).trans (stepOne_linear_budget hp)))

theorem stepOne_slow_budget {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp p⌉₊ : ℝ) / (2 * (Real.exp (-p) / Real.exp p)) ≤ Real.exp ((p + 2) ^ 4) := by
  have hδ : 0 < Real.exp (-p) / Real.exp p := div_pos (Real.exp_pos _) (Real.exp_pos _)
  calc
    _ ≤ (⌈Real.exp p⌉₊ : ℝ) / (Real.exp (-p) / Real.exp p) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (by linarith)
    _ ≤ Real.exp (p + 1) / (Real.exp (-p) / Real.exp p) :=
      div_le_div_of_nonneg_right (ceil_exp_le_exp_add_one hp) hδ.le
    _ = Real.exp (3 * p + 1) := by
      rw [← Real.exp_sub, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (stepOne_linear_budget hp)

theorem stepOne_kernel_height_budget {p : ℝ} (hp : 0 ≤ p) :
    ((2 * ⌈Real.exp p⌉₊ ^ 2 : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ Real.exp 1 * (Real.exp (p + 1)) ^ 2 := by
      apply mul_le_mul
      · have h := Real.add_one_le_exp (1 : ℝ)
        linarith only [h]
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_exp_le_exp_add_one hp) 2
      · positivity
      · positivity
    _ = Real.exp (2 * p + 3) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h : 2 * p + 3 ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
      exact h.trans (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 2 ≤ 4))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisFamilyLogHeight
noncomputable section
namespace OAI

section

namespace Erdos3

def BasisFamilyLogHeight {ι κ V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) (v : κ → V) (p : ℝ) : Prop :=
  ∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedImageCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix NNReal

theorem exists_selected_image_corrections
    {η ι κ σ : Type*} [Fintype η] [Fintype ι] [Fintype κ]
    (A : Matrix η κ ℚ) (ρ : ι → η) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hη : (Fintype.card η : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ (S : Matrix κ ι ℚ) (m : ℕ), 0 < m ∧
      (m : ℝ) ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 36) ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (a b : ι → ℝ) (x : η → ℝ),
        x ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) →
        ‖a‖ ≤ Real.exp p / monomialScale T α → b ∈ realDenominatorGrid l →
        (∀ i, x (ρ i) = a i + b i) →
        let e := (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ a)
        let q := (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ b)
        e ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ∧
        q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ∧
        (∀ i, e (ρ i) = a i) ∧ (∀ i, q (ρ i) = b i) ∧
        ‖e‖ ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α ∧
        q ∈ realDenominatorGrid m ∧
        x - e - q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) ∧
        ∀ i, (x - e - q) (ρ i) = 0 := by
  let C : Matrix ι κ ℚ := fun i j => A (ρ i) j
  obtain ⟨S, m, hm, hmp, hsolve⟩ := exists_controlled_linear_splitting C hH hl
    (fun i j => hA (ρ i) j) hp hι hκ hHp hlp T hT
  have hHp' : (H : ℝ) ≤ Real.exp ((p + 2) ^ 1) :=
    hHp.trans (Real.exp_le_exp.mpr (by simp))
  have hden : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    matrixDenominator_le_exp_power A hp 1 hη hκ
      (fun i j => (Nat.cast_le.mpr (hA i j).2).trans hHp')
  have hfac : ((Fintype.card κ : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power (Fintype.card κ) hp hκ 1 (by decide))
    exact mul_le_mul_of_nonneg_left (add_le_add hHp' le_rfl) (by positivity)
  have hnorm (y : κ → ℝ) :
      ‖(fun i j => (A i j : ℝ)) *ᵥ y‖ ≤ Real.exp ((p + 2) ^ 3) * ‖y‖ :=
    (norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hA i j).abs_real_le) y).trans
      (mul_le_mul_of_nonneg_right hfac (norm_nonneg y))
  refine ⟨S, matrixDenominator A * m, Nat.mul_pos (matrixDenominator_pos A) hm, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hden hmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  · intro α hα a b x hx ha hb hselect e q
    obtain ⟨z, hz⟩ := hx
    have hC : (fun i j => (C i j : ℝ)) *ᵥ z = a + b := by
      funext i
      exact (congrFun hz (ρ i)).trans (hselect i)
    obtain ⟨hSa, hSb, hslow, hgrid, _⟩ := hsolve α hα a b z ha hb hC
    have he : e ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) :=
      ⟨(fun i j => (S i j : ℝ)) *ᵥ a, rfl⟩
    have hq : q ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) :=
      ⟨(fun i j => (S i j : ℝ)) *ᵥ b, rfl⟩
    have heq (i : ι) : e (ρ i) = a i := congrFun hSa i
    have hqq (i : ι) : q (ρ i) = b i := congrFun hSb i
    refine ⟨he, hq, heq, hqq, ?_, real_matrix_denominator_grid A m _ hgrid,
      Submodule.sub_mem _ (Submodule.sub_mem _ ⟨z, hz⟩ he) hq, ?_⟩
    · calc
        ‖e‖ ≤ Real.exp ((p + 2) ^ 3) * ‖(fun i j => (S i j : ℝ)) *ᵥ a‖ := hnorm _
        _ ≤ Real.exp ((p + 2) ^ 3) *
            (Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) :=
          mul_le_mul_of_nonneg_left hslow (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_div_assoc, ← Real.exp_add]
          congr 2
          ring
    · intro i
      change x (ρ i) - e (ρ i) - q (ρ i) = 0
      rw [hselect i, heq i, hqq i]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ControlledIntegralGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_controlled_integral_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (L ι : Type*) [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (e : Basis ι ℚ L) (_hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (l : ℕ), 0 < l → ∀ (p : ℝ), 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (l : ℝ) ≤ Real.exp p →
      (∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) →
      p ≤ (p + C) ^ C ∧ ∃ B : ℕ, 0 < B ∧ l ∣ B ∧ (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ x ∈ coordinateGridModule e B, ∀ y ∈ coordinateGridModule e B,
          lieBCH s x y ∈ coordinateGridModule e B := by
  let K := bchIntegralDenominatorBound s
  let Q : Polynomial ℕ := Polynomial.C K + (Polynomial.X + 1) * Polynomial.X ^ 3 + Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + Polynomial.X)
  refine ⟨C, hC, ?_⟩
  intro L ι _ _ _ e hnil l hl p hp hd hlp hc
  let H := ⌈Real.exp p⌉₊
  let E := (K : ℝ) + (p + 1) * p ^ 3 + p
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have htotal : E + p ≤ (p + C) ^ C := by
    simpa [Q, E, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := (le_add_of_nonneg_left hE).trans htotal
  have hEC : E ≤ (p + C) ^ C := (le_add_of_nonneg_right hp).trans htotal
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hn3 : ((Fintype.card ι ^ 3 : ℕ) : ℝ) ≤ p ^ 3 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd _
  have hHpow : (H : ℝ) ^ (Fintype.card ι ^ 3) ≤ Real.exp ((p + 1) * p ^ 3) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg H) hH _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hn3 (by linarith)).trans_eq (mul_comm _ _)
  have hK : (K : ℝ) ≤ Real.exp (K : ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  obtain ⟨B, hB, hdiv, hbound, hstable⟩ := exists_bch_stable_integral_grid e hnil l hl
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
  have hBexp : (B : ℝ) ≤ Real.exp E := by
    calc
      _ ≤ (K : ℝ) * (H : ℝ) ^ (Fintype.card ι ^ 3) * (l : ℝ) := by exact_mod_cast hbound
      _ ≤ Real.exp (K : ℝ) * Real.exp ((p + 1) * p ^ 3) * Real.exp p :=
        mul_le_mul (mul_le_mul hK hHpow (by positivity) (Real.exp_nonneg _)) hlp
          (Nat.cast_nonneg l) (by positivity)
      _ = Real.exp E := by rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨hpC, B, hB, hdiv, hBexp.trans (Real.exp_le_exp.mpr hEC), hstable⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DescendedLinearMapBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L M Z ι κ ν : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] [AddCommGroup Z] [Module ℚ Z]
  [Fintype ι] [Fintype κ]

theorem descended_linear_map_coordinate_height
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (b : Basis ν ℚ Z)
    (π : L →ₗ[ℚ] M) (hπ : Function.Surjective π) (φ : M →ₗ[ℚ] Z)
    {Q H : ℕ} (hQ : 1 ≤ Q)
    (hproj : ∀ i j, RationalHeightLE (f.repr (π (e j)) i) Q)
    (hcomp : ∀ i j, RationalHeightLE (b.repr (φ (π (e j))) i) H) (i : ν) (j : κ) :
    RationalHeightLE (b.repr (φ (f j)) i)
      ((Fintype.card ι + 1) * (rationalSolveHeight (Fintype.card κ) Q * H) ^ Fintype.card ι) := by
  obtain ⟨σ, hσ, hσH⟩ := exists_bounded_linear_section e f π hπ hQ hproj
  have h := linearMap_coordinate_height e b (φ.comp π) (fun j i => hcomp i j)
    (σ (f j)) (fun k => hσH k j) i
  simpa only [LinearMap.comp_apply, hσ (f j)] using h

theorem descended_linear_map_coordinate_logHeight
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (b : Basis ν ℚ Z)
    (π : L →ₗ[ℚ] M) (hπ : Function.Surjective π) (φ : M →ₗ[ℚ] Z)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p)
    (hproj : ∀ i j, rationalLogHeight (f.repr (π (e j)) i) ≤ p)
    (hcomp : ∀ i j, rationalLogHeight (b.repr (φ (π (e j))) i) ≤ p) (i : ν) (j : κ) :
    rationalLogHeight (b.repr (φ (f j)) i) ≤ (p + 3) ^ 8 := by
  have h := descended_linear_map_coordinate_height e f b π hπ φ (one_le_ceil_exp p)
    (fun i j => rationalHeightLE_ceil_exp (hproj i j))
    (fun i j => rationalHeightLE_ceil_exp (hcomp i j)) i j
  apply rationalLogHeight_le_of_height h
  have hb := embedding_coordinate_height_budget (Fintype.card ι) (Fintype.card κ)
    ⌈Real.exp p⌉₊ ⌈Real.exp p⌉₊ (by linarith : 0 ≤ p + 1)
    (hn.trans (by linarith)) (hd.trans (by linarith))
    (ceil_exp_le_exp_add_one hp) (ceil_exp_le_exp_add_one hp)
  simpa only [show p + 1 + 2 = p + 3 by ring] using hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealFunctionalBCH
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realifyFunctional_lie_eq_zero (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ x y : L, η ⁅x, y⁆ = 0) (x y : ℝ ⊗[ℚ] L) :
    realifyFunctional η ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, realifyFunctional_tmul,
        hη, Rat.cast_zero, mul_zero]
    | add y z hy hz => simp only [LieRing.lie_add, map_add, hy, hz, add_zero]
  | add x z hx hz => simp only [LieRing.add_lie, map_add, hx, hz, add_zero]

attribute [local instance] LieRing.ofAssociativeRing

noncomputable def realifyFunctionalLie (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ x y : L, η ⁅x, y⁆ = 0) : (ℝ ⊗[ℚ] L) →ₗ⁅ℚ⁆ ℝ where
  toLinearMap := (realifyFunctional η).restrictScalars ℚ
  map_lie' {x y} := by
    change realifyFunctional η ⁅x, y⁆ = ⁅realifyFunctional η x, realifyFunctional η y⁆
    rw [realifyFunctional_lie_eq_zero η hη]
    simp only [Ring.lie_def, mul_comm, sub_self]

theorem realifyFunctional_lieBCH (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ x y : L, η ⁅x, y⁆ = 0) {s : ℕ} (hs : 1 ≤ s)
    (x y : ℝ ⊗[ℚ] L) :
    realifyFunctional η (lieBCH s x y) = realifyFunctional η x + realifyFunctional η y := by
  change realifyFunctionalLie η hη (lieBCH s x y) = _
  rw [map_lieBCH, lieBCH_eq_add_of_lie_eq_zero_pos hs
    (by simp only [Ring.lie_def, mul_comm, sub_self])]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearObservableNet
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

abbrev PatchTopCoefficientIndex (d s : ℕ) := Fin d × BoundedIntegerExponent (Fin d) s

theorem patchTopCoefficientIndex_card (d s : ℕ) :
    Fintype.card (PatchTopCoefficientIndex d s) ≤ d * (d + 1) ^ s := by
  simpa only [PatchTopCoefficientIndex, Fintype.card_prod, Fintype.card_fin] using
    Nat.mul_le_mul_left d (boundedIntegerExponent_card_le (Fin d) s)

theorem patchTopCoefficientCode_card (d s N : ℕ) :
    Fintype.card (PatchTopCoefficientIndex d s → Fin (N + 1)) ≤
      (N + 1) ^ (d * (d + 1) ^ s) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (patchTopCoefficientIndex_card d s)

noncomputable def patchTopNetError (d s N : ℕ) (M : ℝ) : ℝ :=
  ((s + 1) * (d + 1) ^ s : ℕ) * (4 * (1 + M) / N) * ((1 + M) ^ (s * d)) ^ s

theorem patchTopNetError_nonneg (d s N : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ patchTopNetError d s N M := by unfold patchTopNetError; positivity

namespace PolynomialSlots

theorem exists_shear_observable_net {X Ω : Type*} [Nonempty Ω] {d s N : ℕ} {w : Fin d → ℕ}
    (A : Ω → PolynomialSlots X d w) (hw : Monotone w)
    (hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s) (Φ : PatchKernel d)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ a i, realPolynomialMass ((A a).center i) ≤ M)
    (hN : 0 < N) (hsmall : patchTopNetError d s N M < 1 / 4) :
    ∃ (code : Ω → PatchTopCoefficientIndex d s → Fin (N + 1))
      (rep : (PatchTopCoefficientIndex d s → Fin (N + 1)) → Ω),
      ∀ a e, dist (((A a).shearTransformedSlots hw e).patchValue Φ)
        (((A (rep (code a))).shearTransformedSlots hw e).patchValue Φ) ≤
        Φ.lip * patchTopNetError d s N M := by
  let coordinates : Ω → PatchTopCoefficientIndex d s → ℝ :=
    fun a j => ((A a).topResidualEquiv (MvPolynomial.X j.1)).coeff j.2.val
  have hbound (a) (j : PatchTopCoefficientIndex d s) : |coordinates a j| ≤ 1 + M :=
    (realPolynomialMass_coeff_le _ _).trans ((A a).topResidualEquiv_X_mass (hA a) j.1)
  obtain ⟨code, rep, hnet⟩ := exists_uniform_parameter_net coordinates (by linarith : 0 < 1 + M) hbound hN
  refine ⟨code, rep, fun a e => ?_⟩
  apply (A a).shearPatchValue_dist (A (rep (code a))) hw hpos s hs Φ hM
    (patchTopNetError_nonneg d s N hM) hsmall (hA a) (hA _) _ e
  intro x hx
  apply (dist_pi_le_iff (patchTopNetError_nonneg d s N hM)).mpr
  intro i
  have hdegree (a : Ω) : ((A a).topResidualEquiv (MvPolynomial.X i)).totalDegree ≤ s :=
    (totalDegree_le_of_positive_weightedSupport w hpos
      ((A a).topResidualEquiv_degree (weightedSupportLE_X w i))).trans (hs i)
  have hcoeff (m : BoundedIntegerExponent (Fin d) s) :
      |((A a).topResidualEquiv (MvPolynomial.X i)).coeff m.val -
        ((A (rep (code a))).topResidualEquiv (MvPolynomial.X i)).coeff m.val| ≤ 4 * (1 + M) / N := by
    exact (dist_le_pi_dist (coordinates a) (coordinates (rep (code a))) (i,m)).trans (hnet a)
  have h := bounded_coefficients_evaluation_error _ _ (hdegree a) (hdegree _)
    (by positivity : 0 ≤ 4 * (1 + M) / N)
    (one_le_pow₀ (by linarith : 1 ≤ 1 + M) : 1 ≤ (1 + M) ^ (s * d)) hcoeff x hx
  change |aeval x ((A a).topResidualEquiv (MvPolynomial.X i)) -
    aeval x ((A (rep (code a))).topResidualEquiv (MvPolynomial.X i))| ≤ patchTopNetError d s N M
  simpa only [Fintype.card_fin, patchTopNetError] using h

end PolynomialSlots
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedKernelPatchFunction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

namespace PolynomialSlots

theorem loweringAt_patchValue {X : Type*} {d : ℕ} {w : Fin d → ℕ}
    (A : PolynomialSlots X d w) (hw : Monotone w) (Φ : PatchKernel d) (t : X → ℝ) :
    ((A.shearTransformedSlots hw (A.loweringAt t)).patchValue Φ) = (A.slots t).patchValue Φ := by
  unfold TriangularSlots.patchValue
  apply tsum_congr
  intro b
  congr 1
  rw [shearTransformedSlots_residual]
  exact A.top_factorization_residual t b

theorem exists_fixed_kernel_patch_function {X Ω T : Type*} [Fintype Ω] [Nonempty Ω] [Fintype T]
    {d s N : ℕ} {w : Fin d → ℕ}
    (A : Ω → PolynomialSlots X d w) (hw : Monotone w)
    (hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s) (Φ : PatchKernel d)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ a i, realPolynomialMass ((A a).center i) ≤ M)
    (hN : 0 < N) (hsmall : patchTopNetError d s N M < 1 / 4)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℝ)
    (score : Ω → T → ℝ) (hscore : ∀ a t, |score a t| ≤ 1)
    {δ : ℝ} (_hδ : 0 < δ)
    (hpositive : ∀ a ∈ productive, δ ≤
      (localLaw a).mean (fun t => score a t * ((A a).slots (point a t)).patchValue Φ))
    (herror : Φ.lip * patchTopNetError d s N M ≤ δ / 2) :
    ∃ (B : PolynomialSlots X d w) (retained : Finset Ω),
      (∀ i, realPolynomialMass (B.center i) ≤ M) ∧
      retained ⊆ productive ∧
      outer.mass productive / ((N + 1 : ℕ) : ℝ) ^ (d * (d + 1) ^ s) ≤ outer.mass retained ∧
      ∀ a ∈ retained, δ / 2 ≤ (localLaw a).mean (fun t => score a t *
        (B.shearTransformedSlots hw ((A a).loweringAt (point a t))).patchValue Φ) := by
  obtain ⟨code, rep, hnet⟩ := exists_shear_observable_net A hw hpos hs Φ hM hA hN hsmall
  obtain ⟨i, hi⟩ := outer.exists_code_fiber_mass productive code
  refine ⟨A (rep i), productive.filter (fun a => code a = i), hA _, Finset.filter_subset _ _, ?_, ?_⟩
  · have hcard : outer.mass productive / ((N + 1 : ℕ) : ℝ) ^ (d * (d + 1) ^ s) ≤
        outer.mass productive / Fintype.card (PatchTopCoefficientIndex d s → Fin (N + 1)) := by
      apply div_le_div_of_nonneg_left (outer.mass_nonneg productive)
      · exact_mod_cast Fintype.card_pos (α := PatchTopCoefficientIndex d s → Fin (N + 1))
      · exact_mod_cast patchTopCoefficientCode_card d s N
    apply hcard.trans
    convert hi using 1; try rfl
    congr 1
    ext a
    simp only [Finset.mem_filter]
  · intro a ha
    obtain ⟨ha, hcode⟩ := Finset.mem_filter.mp ha
    have hclose (t : T) :
        dist (((A a).slots (point a t)).patchValue Φ)
          (((A (rep i)).shearTransformedSlots hw ((A a).loweringAt (point a t))).patchValue Φ) ≤
            Φ.lip * patchTopNetError d s N M := by
      have h := hnet a ((A a).loweringAt (point a t))
      rw [hcode, loweringAt_patchValue] at h
      exact h
    let u := fun t => score a t * ((A a).slots (point a t)).patchValue Φ
    let v := fun t => score a t *
      ((A (rep i)).shearTransformedSlots hw ((A a).loweringAt (point a t))).patchValue Φ
    have he : |(localLaw a).mean (fun t => u t - v t)| ≤ Φ.lip * patchTopNetError d s N M := by
      apply (localLaw a).abs_mean_le_on_support
      intro t _
      change |score a t * _ - score a t * _| ≤ _
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hscore a t) (abs_nonneg _)).trans
        (by simpa only [one_mul, Real.dist_eq] using hclose t)
    rw [(localLaw a).mean_sub] at he
    have hp := hpositive a ha
    change δ ≤ (localLaw a).mean u at hp
    change δ / 2 ≤ (localLaw a).mean v
    linarith [le_abs_self ((localLaw a).mean u - (localLaw a).mean v)]

end PolynomialSlots
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MassBoundedShearBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_mass_bounded_shear_parameter_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d D : ℕ) (M p : ℝ),
      0 ≤ p → 0 ≤ M → M ≤ p → (d : ℝ) ≤ p → D ≤ d * (d + 1) ^ s →
      ∃ t : ℝ, 0 ≤ t ∧
        (D + s.factorial + 2 * s + 1 : ℕ) ≤ t ∧
        t + shearKernelLogBudget s d M p + shearActionLogBudget s d M + (t + a) ^ a + 4 ≤
          (p + 2) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := 1 + X + Polynomial.C (s.factorial + 2 * s + 1) + X * (X + 1) ^ s
  let K := Q + Q + Q + Polynomial.C s +
    (Polynomial.C s * Q * Q + 1) * (Polynomial.C s * (Q + 1))
  let T := Polynomial.C s + Polynomial.C s *
    (Q * (Polynomial.C (s + 1) * (Q + 1) ^ s) * Polynomial.C s) +
    Polynomial.C s * (Polynomial.C s * Q * Q)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (Q + K + T + (Q + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro d D M p hp hM hMp hd hD
  let t : ℝ := 1 + p + (s.factorial + 2 * s + 1 : ℕ) + p * (p + 1) ^ s
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    have hprod : 0 ≤ p * (p + 1) ^ s := by positivity
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (s.factorial + 2 * s + 1)]
  have hdt := hd.trans hpt
  have hMt := hMp.trans hpt
  have hDb : (D : ℝ) ≤ p * (p + 1) ^ s := by
    apply (Nat.cast_le.mpr hD).trans
    push_cast
    gcongr
  have hgeo : ((D + s.factorial + 2 * s + 1 : ℕ) : ℝ) ≤ t := by
    dsimp [t]
    push_cast at *
    linarith
  have hK : shearKernelLogBudget s d M p ≤
      t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1)) := by
    unfold shearKernelLogBudget
    push_cast
    gcongr
  have hT : shearActionLogBudget s d M ≤
      s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t) := by
    unfold shearActionLogBudget
    push_cast
    gcongr
  have htotal : t +
      (t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1))) +
      (s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t)) + (t + a) ^ a + 4 ≤ (p + 2) ^ C := by
    simpa [X, Q, K, T, t, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul] using hbound p hp
  refine ⟨t, ht, hgeo, ?_⟩
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PatchTopNetBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def patchTopNetNumerator (d s : ℕ) (M : ℝ) : ℝ :=
  ((s + 1) * (d + 1) ^ s : ℕ) * 4 * (1 + M) * ((1 + M) ^ (s * d)) ^ s

def patchTopNetNumeratorLog (s : ℕ) (p : ℝ) : ℝ :=
  s + s * p + p + 4 + s * s * p * (p + 1)

theorem patchTopNetError_eq_div (d s N : ℕ) (M : ℝ) :
    patchTopNetError d s N M = patchTopNetNumerator d s M / N := by
  unfold patchTopNetError patchTopNetNumerator
  ring

theorem patchTopNetNumeratorLog_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ patchTopNetNumeratorLog s p := by unfold patchTopNetNumeratorLog; positivity

theorem patchTopNetNumerator_le_exp (d s : ℕ) {M p : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hd : (d : ℝ) ≤ p) (hMp : M ≤ Real.exp p) :
    patchTopNetNumerator d s M ≤ Real.exp (patchTopNetNumeratorLog s p) := by
  have hs : (s : ℝ) + 1 ≤ Real.exp s := Real.add_one_le_exp _
  have hd1 : (d : ℝ) + 1 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hM1 : 1 + M ≤ Real.exp (p + 1) := by
    simpa only [zero_add] using add_le_exp_add_one (le_refl (0 : ℝ)) hp
      (by simp : (1 : ℝ) ≤ Real.exp 0) hMp
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    patchTopNetNumerator d s M ≤
        (Real.exp s * (Real.exp p) ^ s) * Real.exp 3 * Real.exp (p + 1) *
          ((Real.exp (p + 1)) ^ (s * d)) ^ s := by
      unfold patchTopNetNumerator
      push_cast
      gcongr
    _ = Real.exp (s + s * p + 3 + (p + 1) + s * ((s * d : ℕ) : ℝ) * (p + 1)) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold patchTopNetNumeratorLog
      push_cast
      have h := mul_le_mul_of_nonneg_left hd
        (by positivity : 0 ≤ (s : ℝ) * s * (p + 1))
      nlinarith

theorem exists_small_patch_top_mesh (d s : ℕ) {M L p : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hd : (d : ℝ) ≤ p) (hMp : M ≤ Real.exp p) (hLp : L ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧
      ((N + 1 : ℕ) : ℝ) ≤ Real.exp (patchTopNetNumeratorLog s p + 2 * p + 6) ∧
      patchTopNetError d s N M < 1 / 4 ∧
      L * patchTopNetError d s N M ≤ Real.exp (-p) / 2 := by
  let b := patchTopNetNumeratorLog s p
  let E := b + 2 * p + 4
  let N := ⌈Real.exp E⌉₊
  have hb : 0 ≤ b := patchTopNetNumeratorLog_nonneg s hp
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hNlo : Real.exp E ≤ (N : ℝ) := Nat.le_ceil _
  have hNr : (0 : ℝ) < N := (Real.exp_pos E).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNr
  have hNhi : ((N + 1 : ℕ) : ℝ) ≤ Real.exp (E + 2) := by
    have hc := (Nat.ceil_lt_add_one (Real.exp_nonneg E)).le
    have h1 := Real.one_le_exp hE
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg E)
    dsimp only [N] at *
    linarith
  have herr : patchTopNetError d s N M ≤ Real.exp (-2 * p - 4) := by
    rw [patchTopNetError_eq_div]
    apply (div_le_iff₀ hNr).mpr
    calc
      _ ≤ Real.exp b := patchTopNetNumerator_le_exp d s hp hM hd hMp
      _ = Real.exp (-2 * p - 4) * Real.exp E := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [E]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNlo (Real.exp_nonneg _)
  have hfour : (4 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsmall : Real.exp (-4 : ℝ) < 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hfour
  have hsmall' : patchTopNetError d s N M < 1 / 4 :=
    (herr.trans (Real.exp_le_exp.mpr (by linarith))).trans_lt hsmall
  have hloss : L * patchTopNetError d s N M ≤ Real.exp (-p) / 2 := by
    calc
      _ ≤ Real.exp p * Real.exp (-2 * p - 4) :=
        (mul_le_mul_of_nonneg_left herr hL).trans
          (mul_le_mul_of_nonneg_right hLp (Real.exp_nonneg _))
      _ = Real.exp (-p) * Real.exp (-4) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-p) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hsmall.le.trans (by norm_num)) (Real.exp_nonneg _)
      _ = _ := by ring
  have he : E + 2 = patchTopNetNumeratorLog s p + 2 * p + 6 := by dsimp only [E, b]; ring
  rw [he] at hNhi
  exact ⟨N, hN, hNhi, hsmall', hloss⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedPatchFunction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem fixed_weight_patch_function {X Ω T : Type*} [Fintype Ω] [Nonempty Ω] [Fintype T]
    {d s N J : ℕ} {w : Fin d → ℕ}
    (A : Ω → PolynomialSlots X d w) (Φ : Ω → PatchKernel d)
    (hw : Monotone w) (hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s)
    {M L δ : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hA : ∀ a i, realPolynomialMass ((A a).center i) ≤ M)
    (hΦ : ∀ a, ((Φ a).lip : ℝ) ≤ L)
    (hN : 8 ≤ N) (hkernel : 2 * L * (patchKernelGridRadius N : ℝ) ≤ δ / 2)
    (hJ : 0 < J) (hsmall : patchTopNetError d s J (M + 1 / 4) < 1 / 4)
    (hhomogeneous : ((2 * ((N + 1) ^ d : ℕ) + 1 : ℝ≥0) / patchKernelGridRadius N : ℝ≥0) *
      patchTopNetError d s J (M + 1 / 4) ≤ δ / (4 * ((N + 1 : ℕ) : ℝ) ^ d))
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℝ)
    (score : Ω → T → ℝ) (hscore : ∀ a t, |score a t| ≤ 1)
    (hpositive : ∀ a ∈ productive, δ ≤
      (localLaw a).mean (fun t => score a t * ((A a).slots (point a t)).patchValue (Φ a))) :
    ∃ (i : Fin d → Fin (N + 1)) (B : PolynomialSlots X d w)
      (localForm : Ω → PolynomialSlots X d w) (retained : Finset Ω),
      (∀ j, realPolynomialMass (B.center j) ≤ M + 1 / 4) ∧
      retained ⊆ productive ∧
      outer.mass productive /
        (((N + 1 : ℕ) : ℝ) ^ d * ((J + 1 : ℕ) : ℝ) ^ (d * (d + 1) ^ s)) ≤ outer.mass retained ∧
      ∀ a ∈ retained, δ / (4 * ((N + 1 : ℕ) : ℝ) ^ d) ≤
        (localLaw a).mean (fun t => score a t *
          (B.shearTransformedSlots hw ((localForm a).loweringAt (point a t))).patchValue
            (gridPatchKernel d N hN i)) := by
  let P : Ω → PolynomialPatch X s d := fun a =>
    ⟨w, hpos, hs, hw, A a, Φ a⟩
  have hk (a) : 2 * ((Φ a).lip : ℝ) * (patchKernelGridRadius N : ℝ) ≤ δ / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (hΦ a) (by norm_num))
      le_rfl (patchKernelGridRadius N).coe_nonneg
      (mul_nonneg (by norm_num) hL)).trans hkernel
  have hchoose (a : Ω) : ∃ i : Fin d → Fin (N + 1), a ∈ productive →
      δ / (2 * ((N + 1 : ℕ) : ℝ) ^ d) ≤ (localLaw a).mean (fun t => score a t *
        ((P a).gridKernelReplacement hN i).value (point a t)) := by
    by_cases ha : a ∈ productive
    · obtain ⟨i, hi⟩ := (P a).exists_gridKernelReplacement_score hN (localLaw a) (point a)
        (score a) (hscore a) hδ (hpositive a ha) (hk a)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  choose code hcode using hchoose
  obtain ⟨i, hi⟩ := outer.exists_code_fiber_mass productive code
  let Q := productive.filter (fun a => code a = i)
  let A' : Ω → PolynomialSlots X d w := fun a => ((P a).gridKernelReplacement hN i).form
  have hA' (a) (j) : realPolynomialMass ((A' a).center j) ≤ M + 1 / 4 := by
    change realPolynomialMass ((A a).center j + MvPolynomial.C (uniformBoxGrid (1 / 4) N i j)) ≤ _
    apply (realPolynomialMass_add_le _ _).trans
    rw [realPolynomialMass_C]
    exact add_le_add (hA a j) (uniformBoxGrid_mem (by norm_num) (by omega : 0 < N) i j)
  have hδ' : 0 < δ / (2 * ((N + 1 : ℕ) : ℝ) ^ d) := by positivity
  have hpositive' (a) (ha : a ∈ Q) : δ / (2 * ((N + 1 : ℕ) : ℝ) ^ d) ≤
      (localLaw a).mean (fun t => score a t * ((A' a).slots (point a t)).patchValue
        (gridPatchKernel d N hN i)) := by
    obtain ⟨ha, hai⟩ := Finset.mem_filter.mp ha
    have h := hcode a ha
    rw [hai] at h
    exact h
  have he : (gridPatchKernel d N hN i).lip * patchTopNetError d s J (M + 1 / 4) ≤
      (δ / (2 * ((N + 1 : ℕ) : ℝ) ^ d)) / 2 := by
    simp only [gridPatchKernel]
    convert hhomogeneous using 1; ring
  obtain ⟨B, retained, hB, hretained, hmass, hlocal⟩ :=
    PolynomialSlots.exists_fixed_kernel_patch_function A' hw hpos hs (gridPatchKernel d N hN i)
      (by linarith : 0 ≤ M + 1 / 4) hA' hJ hsmall outer Q localLaw point score hscore hδ' hpositive' he
  refine ⟨i, B, A', retained, hB, fun a ha => (Finset.mem_filter.mp (hretained ha)).1, ?_, ?_⟩
  · have hi' : outer.mass productive / ((N + 1 : ℕ) : ℝ) ^ d ≤ outer.mass Q := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hi
      convert hi using 1; try rfl
      congr 1
      ext a
      simp only [Q, Finset.mem_filter]
    apply le_trans _ hmass
    rw [← div_div]
    exact div_le_div_of_nonneg_right hi' (by positivity)
  · intro a ha
    convert hlocal a ha using 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PatchTopNetPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_patch_top_net_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d : ℕ) (M L p : ℝ),
      0 ≤ p → 0 ≤ M → 0 ≤ L → (d : ℝ) ≤ p → M ≤ Real.exp p → L ≤ Real.exp p →
      ∃ N : ℕ, 0 < N ∧ ((N + 1 : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (((N + 1) ^ (d * (d + 1) ^ s) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        patchTopNetError d s N M < 1 / 4 ∧
        L * patchTopNetError d s N M ≤ Real.exp (-p) / 2 := by
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := Polynomial.C s + Polynomial.C s * X + X + 4 +
    Polynomial.C s * Polynomial.C s * X * (X + 1) + 2 * X + 6
  let I : Polynomial ℕ := X * (X + 1) ^ s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (Q + I * Q)
  refine ⟨C, hC, ?_⟩
  intro d M L p hp hM hL hd hMp hLp
  let q := patchTopNetNumeratorLog s p + 2 * p + 6
  have hq : 0 ≤ q := by
    have := patchTopNetNumeratorLog_nonneg s hp
    dsimp only [q]
    positivity
  have hcount : 0 ≤ p * (p + 1) ^ s := by positivity
  have ht : q + p * (p + 1) ^ s * q ≤ (p + 2) ^ C := by
    simpa [Q, I, X, q, patchTopNetNumeratorLog, Polynomial.eval₂_pow] using hbudget p hp
  have hqp : q ≤ (p + 2) ^ C := by nlinarith
  have hcp : p * (p + 1) ^ s * q ≤ (p + 2) ^ C := by linarith
  obtain ⟨N, hN, hNbound, hsmall, hloss⟩ := exists_small_patch_top_mesh d s hp hM hL hd hMp hLp
  refine ⟨N, hN, hNbound.trans (Real.exp_le_exp.mpr hqp), ?_, hsmall, hloss⟩
  have hdc : ((d * (d + 1) ^ s : ℕ) : ℝ) ≤ p * (p + 1) ^ s := by
    push_cast
    gcongr
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp q) ^ (d * (d + 1) ^ s) := pow_le_pow_left₀ (by positivity) hNbound _
    _ = Real.exp (((d * (d + 1) ^ s : ℕ) : ℝ) * q) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (p * (p + 1) ^ s * q) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdc hq)
    _ ≤ _ := Real.exp_le_exp.mpr hcp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RelativeSliceFiniteLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

namespace ResidueBoxSlice

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {keep : X → Prop} [DecidablePred keep] {N : X → ℕ} {q : ℕ}

theorem fiberIntegerPoint_mem_integerBox
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (u : ∀ k, Fin (S.length k)) : S.fiberIntegerPoint fixed u ∈ integerBox N := by
  rw [mem_integerBox]
  intro i
  by_cases hi : keep i
  · change 0 ≤ finiteSplitPoint keep _ fixed i ∧ finiteSplitPoint keep _ fixed i < (N i : ℤ)
    simp only [finiteSplitPoint, dite_eq_left hi]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (S.point u ⟨i, hi⟩).isLt⟩
  · change 0 ≤ finiteSplitPoint keep _ fixed i ∧ finiteSplitPoint keep _ fixed i < (N i : ℤ)
    simpa only [finiteSplitPoint, dite_eq_right hi] using hfixed ⟨i, hi⟩

theorem fiberIntegerPoint_injective
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hq : 0 < q) (fixed : {x // ¬keep x} → ℤ) :
    Function.Injective (S.fiberIntegerPoint fixed) := by
  let _ : Fintype X := inferInstance
  let _ : DecidableEq X := inferInstance
  intro u v huv
  funext k
  apply Fin.ext
  have hk := congrFun huv k.val
  change finiteSplitPoint keep _ fixed k = finiteSplitPoint keep _ fixed k at hk
  rw [finiteSplitPoint_fixed, finiteSplitPoint_fixed] at hk
  have he : S.start k + q * (u k).val = S.start k + q * (v k).val := by
    exact_mod_cast hk
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

def fiberPointInBox (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (u : ∀ k, Fin (S.length k)) : integerBox N :=
  ⟨S.fiberIntegerPoint fixed u, S.fiberIntegerPoint_mem_integerBox fixed hfixed u⟩

noncomputable def fiberSliceLaw
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ)) :
    FiniteProbabilityWeights (integerBox N) := by
  letI : ∀ k, Nonempty (Fin (S.length k)) := fun k => ⟨⟨0, hlen k⟩⟩
  exact (FiniteProbabilityWeights.uniform (∀ k, Fin (S.length k))).finitePushforward
    (S.fiberPointInBox fixed hfixed)

theorem fiberSliceLaw_mean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : integerBox N → ℝ) :
    (S.fiberSliceLaw hlen fixed hfixed).mean test =
      𝔼 u, test (S.fiberPointInBox fixed hfixed u) := by
  let : ∀ k, Nonempty (Fin (S.length k)) := fun k => ⟨⟨0, hlen k⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_mean _ _

theorem fiberSliceLaw_weight
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ)) (x : integerBox N) :
    (S.fiberSliceLaw hlen fixed hfixed).weight x =
      𝔼 u, if S.fiberPointInBox fixed hfixed u = x then (1 : ℝ) else 0 := by
  have h := S.fiberSliceLaw_mean hlen fixed hfixed
    (fun y => if y = x then (1 : ℝ) else 0)
  simpa only [FiniteProbabilityWeights.mean, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

theorem fiberSliceLaw_score {s d : ℕ}
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (hq : 0 < q) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (Q : PolynomialPatch {x // keep x} s d) (f : (X → ℤ) → ℝ) (target : ℝ) :
    (S.fiberSliceLaw hlen fixed hfixed).mean
      (fun x => (f x.val - target) *
        (S.fiberReinsertPatch Q).value (fun i => (x.val i : ℝ))) =
      relativePatchSliceScore S (fun x => f (finiteSplitPoint keep x fixed)) target Q := by
  rw [fiberSliceLaw_mean]
  unfold relativePatchSliceScore
  congr 1
  · ext u
    simp
  · funext u
    change (f (S.fiberIntegerPoint fixed u) - target) *
      (S.fiberReinsertPatch Q).value (fun i => (S.fiberIntegerPoint fixed u i : ℝ)) = _
    rw [fiberReinsertPatch_integerPoint_value S Q hq]
    rfl

end ResidueBoxSlice

theorem RelativePatchSliceConclusion.exists_fiber_law
    {X : Type*} [Fintype X] [DecidableEq X] {keep : X → Prop} [DecidablePred keep]
    {s rankBound : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {target cost : ℝ}
    (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hN : ∀ k : {x // keep x}, 0 < N k.val)
    (h : RelativePatchSliceConclusion s (fun k : {x // keep x} => N k.val)
      (fun x => f (finiteSplitPoint keep x fixed)) target rankBound cost) :
    ∃ (d : ℕ) (Qfull : PolynomialPatch X s d)
      (law : FiniteProbabilityWeights (integerBox N)),
      d ≤ rankBound ∧ relativePatchComplexity Qfull ≤ cost ∧
      (Qfull.kernel.lip : ℝ) ≤ Real.exp cost ∧
      Real.exp (-cost) ≤ law.mean
        (fun x => (f x.val - target) * Qfull.value (fun i => (x.val i : ℝ))) := by
  obtain ⟨q, hq, S, d, Q, hlength, hd, hcost, hscore⟩ := h
  have hlen : ∀ k, 0 < S.length k := by
    intro k
    exact_mod_cast (mul_pos (Real.exp_pos (-cost))
      (Nat.cast_pos.mpr (hN k))).trans_le (hlength k)
  have hlog : Real.log (1 + (Q.kernel.lip : ℝ)) ≤ cost := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    dsimp only [relativePatchComplexity] at hcost
    linarith
  have hlip : (Q.kernel.lip : ℝ) ≤ Real.exp cost := by
    have hpos : 0 < 1 + (Q.kernel.lip : ℝ) := by positivity
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at he
    linarith
  refine ⟨d, S.fiberReinsertPatch Q, S.fiberSliceLaw hlen fixed hfixed,
    hd, hcost, hlip, ?_⟩
  rwa [S.fiberSliceLaw_score hlen hq fixed hfixed Q f target]

theorem RelativePatchSliceConclusion.exists_fiber_law_with_slice
    {X : Type*} [Fintype X] [DecidableEq X] {keep : X → Prop} [DecidablePred keep]
    {s rankBound : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {target cost : ℝ}
    (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hN : ∀ k : {x // keep x}, 0 < N k.val)
    (h : RelativePatchSliceConclusion s (fun k : {x // keep x} => N k.val)
      (fun x => f (finiteSplitPoint keep x fixed)) target rankBound cost) :
    ∃ (d : ℕ) (Qfull : PolynomialPatch X s d)
      (law : FiniteProbabilityWeights (integerBox N)),
      d ≤ rankBound ∧ relativePatchComplexity Qfull ≤ cost ∧
      (Qfull.kernel.lip : ℝ) ≤ Real.exp cost ∧
      Real.exp (-cost) ≤ law.mean
        (fun x => (f x.val - target) * Qfull.value (fun i => (x.val i : ℝ))) ∧
      ∃ (q : ℕ), 0 < q ∧
        ∃ (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
          (hlen : ∀ k, 0 < S.length k),
          (∀ k, Real.exp (-cost) * (N k.val : ℝ) ≤ (S.length k : ℝ)) ∧
          law = S.fiberSliceLaw hlen fixed hfixed := by
  obtain ⟨q, hq, S, d, Q, hlength, hd, hcost, hscore⟩ := h
  have hlen : ∀ k, 0 < S.length k := by
    intro k
    exact_mod_cast (mul_pos (Real.exp_pos (-cost))
      (Nat.cast_pos.mpr (hN k))).trans_le (hlength k)
  have hlog : Real.log (1 + (Q.kernel.lip : ℝ)) ≤ cost := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    dsimp only [relativePatchComplexity] at hcost
    linarith
  have hlip : (Q.kernel.lip : ℝ) ≤ Real.exp cost := by
    have hpos : 0 < 1 + (Q.kernel.lip : ℝ) := by positivity
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at he
    linarith
  refine ⟨d, S.fiberReinsertPatch Q, S.fiberSliceLaw hlen fixed hfixed,
    hd, hcost, hlip, ?_, q, hq, S, hlen, hlength, rfl⟩
  rwa [S.fiberSliceLaw_score hlen hq fixed hfixed Q f target]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PartitionFixedListLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem partition_pair_log_bound {F Q : ℝ} (hF : 0 ≤ F) (hQ : 0 ≤ Q)
    (hcard : F ≤ Real.exp Q) : Real.log (F + F ^ 2 + 2) ≤ 2 * Q + 4 := by
  have h1 : 1 ≤ Real.exp Q := Real.one_le_exp hQ
  have hE : Real.exp Q ≤ Real.exp Q ^ 2 := by nlinarith
  have hF2 : F ^ 2 ≤ Real.exp Q ^ 2 := pow_le_pow_left₀ hF hcard 2
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsum : F + F ^ 2 + 2 ≤ Real.exp (2 * Q + 4) := by
    calc
      _ ≤ 4 * Real.exp Q ^ 2 := by nlinarith
      _ ≤ Real.exp 4 * Real.exp Q ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = Real.exp (2 * Q + 4) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hsum

theorem log_reciprocal_of_exp_lower {R δ : ℝ} (hδ : Real.exp (-R) ≤ δ) :
    Real.log (1 / δ) ≤ R := by
  have hh := Real.log_le_log (Real.exp_pos (-R)) hδ
  rw [Real.log_exp] at hh
  rw [one_div, Real.log_inv]
  linarith

theorem exists_partition_fixed_list_log_budget (C k : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ p : ℝ, 0 ≤ p →
      3 * ((p + C) ^ C + 2) + 4 + 2 * (p + 2) ^ k ≤ (p + 2) ^ b := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨b, hb, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (3 * ((X + Polynomial.C C) ^ C + 2) + 4 + 2 * (X + 2) ^ k)
  refine ⟨b, hb, ?_⟩
  intro p hp
  simpa [X, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeChartPartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

theorem exists_native_chart_partition (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      letI := D.metricSpace
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ centers : Fin n → D.RealGroup,
        ∃ phi : Fin n → OpenPartialHomeomorph (Fin d → ℝ) D.Space,
          (∀ j i, |(D.basis.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ j v, phi j v = QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (D.basis.baseChange ℝ)).symm v)) ∧
          (∀ j, (phi j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          ∃ f : Fin n → D.Space → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (phi j).target) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ phi j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
              ∀ j, LipschitzOnWith K (phi j) (phi j).source := by
  obtain ⟨A, _, hpartition⟩ := exists_realification_smooth_partition_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + 1 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp hD
  let := D.metricSpace
  let H := ⌈Real.exp p⌉₊
  have hc (i j k) : RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  obtain ⟨r, hr, hr1, hri, n, hn, hnb, centers, phi, hcenters, hphi, hsource, _,
    P, hP, f, hfrange, hfsum, hfsupport, _, hfLip, hfInner, K, hK, hForward⟩ :=
    hpartition D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid H (p + 1)
      D.grid_pos D.inner_grid D.outer_grid hc (by linarith)
      (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  have hb : (p + 1 + A) ^ A ≤ (p + 2) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have heb := Real.exp_le_exp.mpr hb
  exact ⟨r, hr, hr1, hri.trans heb, n, hn, hnb.trans heb, centers, phi,
    fun j i => (hcenters j i).trans heb, hphi, hsource, P, hP.trans heb,
    f, hfrange, hfsum, hfsupport, hfLip, hfInner, K, hK.trans heb, hForward⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AbsoluteIncrementBudgets
noncomputable section
namespace OAI

section

namespace Erdos3

theorem absolute_normalization_budget (C : ℕ) {p alpha : ℝ} (hp : 2 ≤ p)
    (halpha : 0 < alpha) (hlower : Real.exp (-p) ≤ alpha) :
    (p + 2) ^ C ≤ (p + 2) ^ (C + 1) ∧
      Real.exp (-((p + 2) ^ (C + 1))) / alpha ≤ Real.exp (-((p + 2) ^ C)) := by
  have hb : 1 ≤ p + 2 := by linarith
  have hpow : 1 ≤ (p + 2) ^ C := one_le_pow₀ hb
  have hs : (p + 2) ^ C + p ≤ (p + 2) ^ (C + 1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p + 1) (sub_nonneg.mpr hpow)]
  refine ⟨by linarith, (div_le_iff₀ halpha).mpr ?_⟩
  calc
    _ ≤ Real.exp (-((p + 2) ^ C) - p) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-((p + 2) ^ C)) * Real.exp (-p) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le

theorem exists_absolute_side_budget (Csc k : ℕ) (hk : 0 < k) {xi : ℝ} (hxi : 0 < xi) :
    ∃ C : ℕ, 2 ≤ C ∧ Csc < C ∧ ∀ p : ℝ, 2 ≤ p →
      (p + 2) ^ Csc ≤ (p + 2) ^ C ∧
      (64 * (k : ℝ)) ≤ Real.exp ((p + 2) ^ C) ∧
      100 * (1 + xi) * Real.exp ((p + 2) ^ Csc) ≤ Real.exp ((p + 2) ^ C) := by
  obtain ⟨ell, hell⟩ := exists_nat_ge (Real.log (64 * (k : ℝ)))
  obtain ⟨b, hb⟩ := exists_nat_ge (Real.log (100 * (1 + xi)))
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + 2) ^ Csc + Polynomial.C ell + Polynomial.C b)
  let C := max D (Csc + 1)
  refine ⟨C, hD.trans (le_max_left _ _), by dsimp [C]; omega, ?_⟩
  intro p hp
  have hp0 : 0 ≤ p := by linarith
  have hbase : 1 ≤ p + 2 := by linarith
  have hpoly : (p + 2) ^ Csc + ell + b ≤ (p + 2) ^ D := by
    simpa [Polynomial.eval₂_pow] using hbound p hp0
  have hDC : (p + 2) ^ D ≤ (p + 2) ^ C := pow_le_pow_right₀ hbase (le_max_left _ _)
  have hsum := hpoly.trans hDC
  have hell0 : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hpow0 : 0 ≤ (p + 2) ^ Csc := pow_nonneg (by linarith) _
  have hside : Real.log (64 * (k : ℝ)) ≤ (p + 2) ^ C := by linarith
  have hscore : Real.log (100 * (1 + xi)) + (p + 2) ^ Csc ≤ (p + 2) ^ C := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      _ = Real.exp (Real.log (64 * (k : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hside
  · calc
      _ = Real.exp (Real.log (100 * (1 + xi)) + (p + 2) ^ Csc) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr hscore

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RepresentativeWindowBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_representativeWindow_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p M sigma : ℝ, 0 ≤ p → 0 < M → M ≤ Real.exp p →
      Real.exp (-p) ≤ sigma →
      Real.log (2 + 100 * M / sigma + representativeWindowPartitionLip) ≤ (p + 2) ^ C ∧
      Real.exp (-((p + 2) ^ C)) ≤ 3 * sigma / (4 * representativeWindowCount) := by
  obtain ⟨a, ha⟩ := exists_nat_ge
    (Real.log (102 + (representativeWindowPartitionLip : ℝ)))
  obtain ⟨b, hb⟩ := exists_nat_ge (Real.log (4 * (representativeWindowCount : ℝ)))
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (2 * Polynomial.X + Polynomial.C (a + b))
  refine ⟨C, hC, ?_⟩
  intro p M sigma hp hM hMexp hsigma
  have hspos : 0 < sigma := lt_of_lt_of_le (Real.exp_pos _) hsigma
  have hbudget : 2 * p + a + b ≤ (p + 2) ^ C := by
    simpa [Nat.cast_add, add_assoc] using hbound p hp
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hK : 0 ≤ (representativeWindowPartitionLip : ℝ) := NNReal.coe_nonneg _
  have hdiv : M / sigma ≤ Real.exp (2 * p) := by
    calc
      _ ≤ Real.exp p / Real.exp (-p) :=
        div_le_div₀ (Real.exp_pos _).le hMexp (Real.exp_pos _) hsigma
      _ = Real.exp (2 * p) := by rw [← Real.exp_sub]; congr 1; ring
  have he : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by positivity)
  have hlip : 2 + 100 * M / sigma + representativeWindowPartitionLip ≤
      (102 + (representativeWindowPartitionLip : ℝ)) * Real.exp (2 * p) := by
    have hscaled := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 100)
    have hrest := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 +
      (representativeWindowPartitionLip : ℝ) by positivity)
    rw [mul_div_assoc]
    nlinarith
  have hcount : 0 < (4 * (representativeWindowCount : ℝ)) := by
    have : (0 : ℝ) < representativeWindowCount := by exact_mod_cast representativeWindowCount_pos
    positivity
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ (102 + (representativeWindowPartitionLip : ℝ)) * Real.exp (2 * p) := hlip
      _ = Real.exp (Real.log (102 + (representativeWindowPartitionLip : ℝ)) + 2 * p) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ Real.exp (-p - Real.log (4 * (representativeWindowCount : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-p) / (4 * representativeWindowCount) := by
        rw [Real.exp_sub, Real.exp_log hcount]
      _ ≤ 3 * sigma / (4 * representativeWindowCount) :=
        div_le_div_of_nonneg_right (by linarith) hcount.le

theorem exists_polynomial_scored_crt_representative_patch :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J]
      (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (s : ℕ) (hs : 1 ≤ s)
      (f : ZMod (∏ j, N j) → ℝ) {p M sigma : ℝ},
      0 ≤ p → 0 < M → M ≤ Real.exp p → Real.exp (-p) ≤ sigma →
      (∀ x, |f x| ≤ M) → sigma ≤ (𝔼 x, f x) →
      1 / ((∏ j, N j : ℕ) : ℝ) ≤ sigma / (100 * M) →
      ∃ w : RepresentativeWindow,
        Real.log (2 + ((w.crtPatch N hN s hs).kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤
          𝔼 u : (j : J) → ZMod (N j), f ((ZMod.prodEquivPi N hN).symm u) *
            (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) := by
  obtain ⟨C, hC, hbudget⟩ := exists_representativeWindow_budget
  refine ⟨C, hC, ?_⟩
  intro J _ _ N _ _ hN s hs f p M sigma hp hM hMexp hsigma hf hscore hsize
  obtain ⟨w, hw, hws⟩ := exists_scored_crt_representative_patch N hN s hs f hM
    (lt_of_lt_of_le (Real.exp_pos _) hsigma) hf hscore hsize
  have hb := hbudget p M sigma hp hM hMexp hsigma
  refine ⟨w, ?_, hb.2.trans hws⟩
  rw [RepresentativeWindow.crtPatch_lip, hw]
  simpa only [add_assoc] using hb.1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RelativePatchBoxRestriction
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def relativeBoxInput {X : Type*} [Fintype X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (x : X → ℤ) : ℝ :=
  if x ∈ integerBox N then f x else 0

@[simp] theorem relativeBoxInput_eq {X : Type*} [Fintype X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ) {x : X → ℤ} (hx : x ∈ integerBox N) :
    relativeBoxInput N f x = f x := by
  simp only [relativeBoxInput, ite_eq_left hx]

theorem relativeBoxInput_unitInterval {X : Type*} [Fintype X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x, relativeBoxInput N f x ∈ Set.Icc (0 : ℝ) 1 := by
  intro x
  by_cases hx : x ∈ integerBox N
  · simpa only [relativeBoxInput_eq N f hx] using hf x hx
  · simp only [relativeBoxInput, ite_eq_right hx, Set.mem_Icc]
    constructor <;> norm_num

theorem relativeBoxInput_signed_norm {X : Type*} [Fintype X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : X → ℤ) :
    ‖((relativeBoxInput N f x - lam : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hx := relativeBoxInput_unitInterval N f hf x
  constructor <;> linarith only [hx.1, hx.2, hlam.1, hlam.2]

theorem relativeBoxInput_progressionFree {X : Type*} [Fintype X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ) {k : ℕ}
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k) :
    IntegerVectorAPFree {x | x ∈ integerBox N ∧ relativeBoxInput N f x ≠ 0} k := by
  convert hfree using 1
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simpa only [relativeBoxInput_eq N f hx] using h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simpa only [relativeBoxInput_eq N f hx] using h⟩

theorem relativePatchBoxScore_congr_input {X : Type*} [Fintype X] [DecidableEq X]
    {s d : ℕ} (N : X → ℕ) {f g : (X → ℤ) → ℝ}
    (hfg : ∀ x ∈ integerBox N, f x = g x) (target : ℝ) (A : PolynomialPatch X s d) :
    relativePatchBoxScore N f target A = relativePatchBoxScore N g target A := by
  apply Finset.expect_congr rfl
  intro x hx
  rw [hfg x hx]

theorem relativePatchSliceScore_congr_input {X : Type*} [Fintype X]
    {s d q : ℕ} {N : X → ℕ} (S : ResidueBoxSlice N q)
    {f g : (X → ℤ) → ℝ} (hfg : ∀ x ∈ integerBox N, f x = g x)
    (target : ℝ) (A : PolynomialPatch X s d) :
    relativePatchSliceScore S f target A = relativePatchSliceScore S g target A := by
  apply Finset.expect_congr rfl
  intro x _
  have hx : (fun i => ((S.point x i).val : ℤ)) ∈ integerBox N := by
    rw [mem_integerBox]
    intro i
    exact ⟨by positivity, by exact_mod_cast (S.point x i).isLt⟩
  rw [hfg _ hx]

theorem RelativePatchSliceConclusion.congr_input {X : Type*} [Fintype X]
    {s : ℕ} {N : X → ℕ} {f g : (X → ℤ) → ℝ}
    {target cost : ℝ} {rankBound : ℕ}
    (h : RelativePatchSliceConclusion s N f target rankBound cost)
    (hfg : ∀ x ∈ integerBox N, f x = g x) :
    RelativePatchSliceConclusion s N g target rankBound cost := by
  obtain ⟨q, hq, S, d, A, hlength, hrank, hcost, hscore⟩ := h
  refine ⟨q, hq, S, d, A, hlength, hrank, hcost, ?_⟩
  rwa [relativePatchSliceScore_congr_input S hfg target A] at hscore

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativeChildSliceGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {X : Type*} {N : X → ℕ} {q : ℕ}

theorem coordinate_progression_subset (S : ResidueBoxSlice N q) (i : X) :
    integerProgressionSupport (S.start i : ℤ) (q : ℤ) (S.length i) ⊆
      Finset.Ico (0 : ℤ) (N i : ℤ) := by
  intro x hx
  rw [integerProgressionSupport, mem_translateSupport, Finset.mem_image] at hx
  obtain ⟨y, hy, he⟩ := hx
  have hy0 := (Finset.mem_Ico.mp hy).1
  have hyL := (Finset.mem_Ico.mp hy).2
  have hycast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
  have hyt : y.toNat < S.length i := by exact_mod_cast hycast ▸ hyL
  have hx' : x = (S.start i : ℤ) + (q : ℤ) * y := by
    change (q : ℤ) * y = x - S.start i at he
    omega
  rw [hx']
  refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
  have hh := S.inside i y.toNat hyt
  have hh' : (S.start i : ℤ) + (q : ℤ) * (y.toNat : ℤ) < N i := by exact_mod_cast hh
  simpa only [hycast] using hh'

theorem stride_lt_two_div_density (S : ResidueBoxSlice N q) {i : X}
    (hql : 0 < q) (hlen : 2 ≤ S.length i) {δ : ℝ} (hδ : 0 < δ)
    (hdense : δ * (N i : ℝ) ≤ S.length i) : (q : ℝ) < 2 / δ := by
  have hh := S.inside i (S.length i - 1) (by omega)
  have hlast : (S.start i : ℝ) + (q : ℝ) * ((S.length i : ℝ) - 1) < N i := by
    have h : (S.start i : ℝ) + (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) < N i := by
      exact_mod_cast hh
    simpa only [Nat.cast_sub (by omega : 1 ≤ S.length i), Nat.cast_one] using h
  have hN : (0 : ℝ) < N i := by
    have : 0 < N i := lt_of_le_of_lt (Nat.zero_le _) hh
    exact_mod_cast this
  have hl : (2 : ℝ) ≤ S.length i := by exact_mod_cast hlen
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hql
  have hstart : (0 : ℝ) ≤ S.start i := Nat.cast_nonneg _
  have hwidth : (q : ℝ) * S.length i < 2 * N i := by nlinarith
  have hd := mul_le_mul_of_nonneg_left hdense hq.le
  apply (lt_div_iff₀ hδ).mpr
  exact (mul_lt_mul_iff_right₀ hN).mp (by nlinarith)

theorem stride_le_exp_cost (S : ResidueBoxSlice N q) {i : X}
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (N i : ℝ))
    (hdense : Real.exp (-cost) * (N i : ℝ) ≤ S.length i) :
    2 ≤ S.length i ∧ (q : ℝ) ≤ 2 * Real.exp cost := by
  have hmul : Real.exp (-cost) * (2 * Real.exp cost) = 2 := by
    rw [Real.exp_neg]
    field_simp
  have hl : (2 : ℝ) ≤ S.length i := by
    calc
      2 = Real.exp (-cost) * (2 * Real.exp cost) := hmul.symm
      _ ≤ Real.exp (-cost) * N i := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le
      _ ≤ S.length i := hdense
  have hlen : 2 ≤ S.length i := by exact_mod_cast hl
  refine ⟨hlen, ?_⟩
  have hs := S.stride_lt_two_div_density hq hlen (Real.exp_pos (-cost)) hdense
  simpa only [Real.exp_neg, div_inv_eq_mul] using hs.le

theorem normalized_endpoint_geometry (S : ResidueBoxSlice N q) (i : X)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (N i : ℝ))
    (hdense : Real.exp (-cost) * (N i : ℝ) ≤ S.length i) :
    2 ≤ S.length i ∧
    0 ≤ (S.start i : ℝ) / N i ∧
    Real.exp (-cost) / 2 ≤ (q : ℝ) * ((S.length i : ℝ) - 1) / N i ∧
    |(S.start i : ℝ) / N i| +
      |(q : ℝ) * ((S.length i : ℝ) - 1) / N i| ≤ 1 := by
  have hN : 0 < N i := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos cost)).trans_le hlarge
  have hl := (S.stride_le_exp_cost hq hlarge hdense).1
  have hg := progression_slice_endpoint_geometry (S.start i : ℤ) hN hq hl
    (Real.exp_pos (-cost)) (S.coordinate_progression_subset i)
    (by simpa only [card_integerProgressionSupport _ _ _ hq] using hdense)
  exact ⟨hl, by simpa only [Int.cast_natCast] using hg.1,
    hg.2.1, by simpa only [Int.cast_natCast] using hg.2.2.1⟩

theorem commonStrideBox_subset [Fintype X] [DecidableEq X]
    (S : ResidueBoxSlice N q) :
    commonStrideBox (fun i => (S.start i : ℤ)) q S.length ⊆ integerBox N := by
  intro x hx
  rw [mem_integerBox]
  intro i
  exact Finset.mem_Ico.mp (S.coordinate_progression_subset i
    (Fintype.mem_piFinset.mp hx i))

theorem commonStrideBox_eq_parameter_image [Fintype X] [DecidableEq X]
    (S : ResidueBoxSlice N q) :
    commonStrideBox (fun i => (S.start i : ℤ)) q S.length =
      (integerBox S.length).image (fun u i => (S.start i : ℤ) + (q : ℤ) * u i) :=
  Erdos3.commonStrideBox_eq_image _ _ _

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CopiedLayerSpace
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

def copiedLayerSpace {J K : Type*} (W : Submodule ℝ (J → ℝ)) (V : Submodule ℝ (K → ℝ)) :
    Submodule ℝ (J ⊕ K → ℝ) where
  carrier := {x | (fun j => x (.inl j)) ∈ W ∧ (fun k => x (.inr k)) ∈ V}
  zero_mem' := ⟨W.zero_mem, V.zero_mem⟩
  add_mem' hx hy := ⟨W.add_mem hx.1 hy.1, V.add_mem hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨W.smul_mem r hx.1, V.smul_mem r hx.2⟩

noncomputable def copiedLayerSpaceEquiv {J K : Type*}
    (W : Submodule ℝ (J → ℝ)) (V : Submodule ℝ (K → ℝ)) :
    copiedLayerSpace W V ≃ₗ[ℝ] W × V where
  toFun x := (⟨fun j => x.val (.inl j), x.property.1⟩, ⟨fun k => x.val (.inr k), x.property.2⟩)
  invFun x := ⟨Sum.elim x.1.val x.2.val, x.1.property, x.2.property⟩
  left_inv x := by ext j; cases j <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copiedLayerSpace_finrank {J K : Type*} [Fintype J] [Fintype K]
    (W : Submodule ℝ (J → ℝ)) (V : Submodule ℝ (K → ℝ)) :
    Module.finrank ℝ (copiedLayerSpace W V) = Module.finrank ℝ W + Module.finrank ℝ V := by
  rw [(copiedLayerSpaceEquiv W V).finrank_eq, Module.finrank_prod]

theorem copiedLayerSpace_line_finrank {J K : Type*} [Fintype J] [Fintype K]
    (W : Submodule ℝ (J → ℝ)) (e : K → ℝ) (he : e ≠ 0) :
    Module.finrank ℝ (copiedLayerSpace W (Submodule.span ℝ {e})) = Module.finrank ℝ W + 1 := by
  rw [copiedLayerSpace_finrank, finrank_span_singleton he]

def copiedLayerMatrix {J K C : Type*} (B : Matrix J C ℚ) (e : K → ℚ) :
    Matrix (J ⊕ K) (Option C) ℚ :=
  Matrix.of (fun j c => match j, c with
    | .inl j, .some c => B j c
    | .inr k, .none => e k
    | _, _ => 0)

def copiedLayerRows {J K V : Type*} (A : Matrix V J ℚ) : Matrix V (J ⊕ K) ℚ :=
  Matrix.of (fun r j => Sum.elim (A r) (fun _ => 0) j)

theorem copiedLayerMatrix_height {J K C : Type*} (B : Matrix J C ℚ) (e : K → ℚ)
    {H He : ℕ} (hH : 1 ≤ H) (hB : ∀ j c, RationalHeightLE (B j c) H)
    (he : ∀ k, RationalHeightLE (e k) He) :
    ∀ j c, RationalHeightLE (copiedLayerMatrix B e j c) (max H He) := by
  intro j c
  cases j <;> cases c
  · exact rationalHeightLE_zero (hH.trans (le_max_left _ _))
  · exact (hB _ _).mono (le_max_left _ _)
  · exact (he _).mono (le_max_right _ _)
  · exact rationalHeightLE_zero (hH.trans (le_max_left _ _))

theorem copiedLayerRows_height {J K V : Type*} (A : Matrix V J ℚ)
    {R : ℕ} (hR : 1 ≤ R) (hA : ∀ r j, RationalHeightLE (A r j) R) :
    ∀ r j, RationalHeightLE (copiedLayerRows (K := K) A r j) R := by
  intro r j
  cases j with
  | inl j => exact hA r j
  | inr _ => exact rationalHeightLE_zero hR

theorem copiedLayerMatrix_real_mulVec {J K C : Type*} [Fintype C]
    (B : Matrix J C ℚ) (e : K → ℚ) (z : Option C → ℝ) :
    Matrix.of (fun j c => (copiedLayerMatrix B e j c : ℝ)) *ᵥ z =
      Sum.elim (Matrix.of (fun j c => (B j c : ℝ)) *ᵥ (fun c => z (some c)))
        (fun k => z none * (e k : ℝ)) := by
  classical
  ext j
  cases j <;> simp [Matrix.mulVec, dotProduct, copiedLayerMatrix, Fintype.sum_option, mul_comm]

theorem copiedLayerRows_real_mulVec {J K V : Type*} [Fintype J] [Fintype K]
    (A : Matrix V J ℚ) (x : J ⊕ K → ℝ) :
    Matrix.of (fun r j => (copiedLayerRows A r j : ℝ)) *ᵥ x =
      Matrix.of (fun r j => (A r j : ℝ)) *ᵥ (fun j => x (.inl j)) := by
  classical
  ext r
  simp [Matrix.mulVec, dotProduct, copiedLayerRows, Fintype.sum_sum_type]

theorem jointRationalSpace_copiedLayer {J K C V : Type*}
    [Fintype J] [Fintype K] [Fintype C]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) (e : K → ℚ) :
    jointRationalSpace (copiedLayerMatrix B e) (copiedLayerRows A) =
      copiedLayerSpace (jointRationalSpace B A) (Submodule.span ℝ {fun k => (e k : ℝ)}) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz⟩, hA⟩
    change Matrix.of (fun j c => (copiedLayerMatrix B e j c : ℝ)) *ᵥ z = x at hz
    rw [copiedLayerMatrix_real_mulVec] at hz
    change Matrix.of (fun r j => (copiedLayerRows A r j : ℝ)) *ᵥ x = 0 at hA
    rw [copiedLayerRows_real_mulVec] at hA
    refine ⟨⟨⟨fun c => z (some c), ?_⟩, hA⟩, ?_⟩
    · ext j
      exact congrFun hz (.inl j)
    · apply Submodule.mem_span_singleton.mpr
      refine ⟨z none, ?_⟩
      ext k
      exact congrFun hz (.inr k)
  · rintro ⟨⟨⟨z, hz⟩, hA⟩, he⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp he
    refine ⟨⟨Option.elim' t z, ?_⟩, ?_⟩
    · change Matrix.of (fun j c => (copiedLayerMatrix B e j c : ℝ)) *ᵥ Option.elim' t z = x
      rw [copiedLayerMatrix_real_mulVec]
      ext j
      cases j with
      | inl j => exact congrFun hz j
      | inr k => exact congrFun ht k
    · change Matrix.of (fun r j => (copiedLayerRows A r j : ℝ)) *ᵥ x = 0
      rw [copiedLayerRows_real_mulVec]
      exact hA

def copyLeft {J K : Type*} : (J → ℝ) →ₗ[ℝ] (J ⊕ K → ℝ) where
  toFun v := Sum.elim v 0
  map_add' _ _ := by ext j; cases j <;> simp
  map_smul' _ _ := by ext j; cases j <;> simp

def copyRight {J K : Type*} : (K → ℝ) →ₗ[ℝ] (J ⊕ K → ℝ) where
  toFun v := Sum.elim 0 v
  map_add' _ _ := by ext j; cases j <;> simp
  map_smul' _ _ := by ext j; cases j <;> simp

noncomputable def copiedLayerPolynomial {I J K : Type*}
    (p : VectorPolynomial I ℝ (J → ℝ)) (q : VectorPolynomial I ℝ (K → ℝ)) :
    VectorPolynomial I ℝ (J ⊕ K → ℝ) := map copyLeft p + map copyRight q

theorem coefficients_copiedLayerPolynomial {I J K : Type*}
    (p : VectorPolynomial I ℝ (J → ℝ)) (q : VectorPolynomial I ℝ (K → ℝ)) (α : I →₀ ℕ) :
    coefficients (copiedLayerPolynomial p q) α = Sum.elim (coefficients p α) (coefficients q α) := by
  ext j
  cases j <;> simp [copiedLayerPolynomial, copyLeft, copyRight]

theorem copiedLayerPolynomial_mem {I J K : Type*}
    (W : Submodule ℝ (J → ℝ)) (V : Submodule ℝ (K → ℝ))
    (p : VectorPolynomial I ℝ (J → ℝ)) (q : VectorPolynomial I ℝ (K → ℝ))
    (hp : ∀ α, coefficients p α ∈ W) (hq : ∀ α, coefficients q α ∈ V) :
    ∀ α, coefficients (copiedLayerPolynomial p q) α ∈ copiedLayerSpace W V := by
  intro α
  rw [coefficients_copiedLayerPolynomial]
  exact ⟨hp α, hq α⟩

theorem copiedLayerPolynomial_degree {I J K : Type*}
    {p : VectorPolynomial I ℝ (J → ℝ)} {q : VectorPolynomial I ℝ (K → ℝ)}
    {w : I → ℕ} {h : ℕ} (hp : DegreeLE w h p) (hq : DegreeLE w h q) :
    DegreeLE w h (copiedLayerPolynomial p q) := by
  intro α hα
  rw [coefficients_copiedLayerPolynomial, hp α hα, hq α hα]
  ext j
  cases j <;> rfl

theorem eval_copiedLayerPolynomial {I J K : Type*}
    (p : VectorPolynomial I ℝ (J → ℝ)) (q : VectorPolynomial I ℝ (K → ℝ)) (x : I → ℝ) :
    eval x (copiedLayerPolynomial p q) = Sum.elim (eval x p) (eval x q) := by
  ext j
  cases j <;> simp [copiedLayerPolynomial, copyLeft, copyRight]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateCopySum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def coordinateCopySum {C J R : Type*} [Fintype C]
    [DecidableEq J] [CommRing R] (label : C → J) : (C → R) →ₗ[R] (J → R) where
  toFun x j := ∑ c, if label c = j then x c else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp

@[simp] theorem coordinateCopySum_apply {C J R : Type*} [Fintype C]
    [DecidableEq J] [CommRing R] (label : C → J) (x : C → R) (j : J) :
    coordinateCopySum label x j = ∑ c, if label c = j then x c else 0 := rfl

theorem coordinateCopySum_sum {C D J R : Type*} [Fintype C] [Fintype D]
    [DecidableEq J] [CommRing R] (a : C → J) (b : D → J) (x : C → R) (y : D → R) :
    coordinateCopySum (Sum.elim a b) (Sum.elim x y) =
      coordinateCopySum a x + coordinateCopySum b y := by
  ext j
  simp only [coordinateCopySum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply]
  rfl

theorem coordinateCopySum_abs_le {C J : Type*} [Fintype C] [DecidableEq J]
    (label : C → J) {x : C → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ c, |x c| ≤ δ) (j : J) :
    |coordinateCopySum label x j| ≤ Fintype.card C * δ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ c, |if label c = j then x c else 0|) ≤ ∑ _c : C, δ := by
      apply Finset.sum_le_sum
      intro c _
      split_ifs <;> simp_all
    _ = _ := by simp

theorem coordinateCopySum_intCast {C J : Type*} [Fintype C] [DecidableEq J]
    (label : C → J) (x : C → ℤ) (j : J) :
    coordinateCopySum label (fun c => (x c : ℝ)) j =
      ((coordinateCopySum (R := ℤ) label x j : ℤ) : ℝ) := by
  simp only [coordinateCopySum_apply, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem coordinateCopySum_map {C J R S : Type*} [Fintype C] [DecidableEq J]
    [CommRing R] [CommRing S] (label : C → J) (f : R →+* S) (x : C → R) (j : J) :
    f (coordinateCopySum label x j) = coordinateCopySum label (fun c => f (x c)) j := by
  simp only [coordinateCopySum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

theorem coordinateCopySum_polynomial_degree {C J I R : Type*} [Fintype C] [DecidableEq J]
    [CommRing R] (label : C → J) (p : C → MvPolynomial I R) {d : ℕ}
    (hp : ∀ c, (p c).totalDegree ≤ d) (j : J) :
    (coordinateCopySum label p j).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro c _
  split_ifs
  · exact hp c
  · simp

end Erdos3

end

end OAI
end

