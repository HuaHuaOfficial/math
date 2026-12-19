import ReciprocalSums.Analysis.VerticalCharacters.Prefix
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {ι V : Type*} [Fintype ι] [LieRing V] [LieAlgebra ℝ V] [LieAlgebra ℚ V]
  [IsScalarTower ℚ ℝ V] (b : Basis ι ℝ V) (w : ι → ℕ)
  (W : LieSubalgebra ℝ V) (k : ℕ)

def Low (x : V) := ∀ i < k, basisGradeProjection b w i x ∈ W

theorem sum_grades (x : V) :
    ∑ i ∈ univ.image w, basisGradeProjection b w i x = x := by
  apply b.repr.injective
  ext j
  simp [Finsupp.finsetSum_apply, basisGradeProjection_repr, mem_image]

theorem proj_id (j : ℕ) (x : V) :
    basisGradeProjection b w j (basisGradeProjection b w j x) =
    basisGradeProjection b w j x := by
  apply b.repr.injective
  ext i
  by_cases h : w i = j <;> simp [h]

variable (hw : ∀ i, 0 < w i) (hb : BasisHomogeneousBrackets b w)
include hw hb

theorem bracket_through {x y : V} (hx : Low b w W k x) (hy : Low b w W k y)
    {l : ℕ} (hl : l ≤ k) : basisGradeProjection b w l ⁅x,y⁆ ∈ W := by
  classical
  rw [←sum_grades b w x, ←sum_grades b w y, sum_lie_sum, map_sum]
  apply W.toSubmodule.sum_mem
  intro i hi
  rw [map_sum]
  apply W.toSubmodule.sum_mem
  intro j hj
  have h1 := hb.projection_lie b w (proj_id b w i x) (proj_id b w j y)
  by_cases h : l = i+j
  · rw [h,h1]
    obtain ⟨a,_,ha⟩ := mem_image.mp hi
    obtain ⟨d,_,hd⟩ := mem_image.mp hj
    exact W.lie_mem (hx i (by have := hw d; omega)) (hy j (by have := hw a; omega))
  · rw [← h1, basisGradeProjection_other b w h]
    exact W.zero_mem

def lower : LieSubalgebra ℚ V where
  carrier := {x | Low b w W k x}
  zero_mem' := by intro i hi; rw [map_zero]; exact W.zero_mem
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add]
    exact W.add_mem (hx i hi) (hy i hi)
  smul_mem' := by
    intro r x hx i hi
    rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul]
    exact W.toSubmodule.smul_mem _ (hx i hi)
  lie_mem' := by
    intro x y hx hy i hi
    exact bracket_through b w W k hw hb hx hy hi.le

attribute [local instance] LieRing.ofAssociativeRing

/-- Only brackets of elements of the lower-layer subalgebra have to vanish. -/
theorem additive {s : ℕ} (hs : 1 ≤ s) (χ : V →ₗ[ℝ] ℝ)
    (hχ : ∀ z ∈ W, χ z = 0) {x y : V} (hx : Low b w W k x) (hy : Low b w W k y) :
    χ (basisGradeProjection b w k (lieBCH s x y)) =
      χ (basisGradeProjection b w k x) + χ (basisGradeProjection b w k y) := by
  let K := lower b w W k hw hb
  let f := (χ.comp (basisGradeProjection b w k)).restrictScalars ℚ
  let φ : K →ₗ⁅ℚ⁆ ℝ := {
    toLinearMap := f.comp K.incl.toLinearMap
    map_lie' := by
      intro a c
      change χ (basisGradeProjection b w k ⁅(a:V),(c:V)⁆) = ⁅f a,f c⁆
      rw [hχ _ (bracket_through b w W k hw hb a.property c.property le_rfl),
        Ring.lie_def,mul_comm,sub_self] }
  let a : K := ⟨x,hx⟩
  let c : K := ⟨y,hy⟩
  have h : K.incl (lieBCH s a c) = lieBCH s x y := map_lieBCH K.incl s a c
  rw [← h]
  change φ (lieBCH s a c) = φ a + φ c
  rw [map_lieBCH,lieBCH_eq_add_of_lie_eq_zero_pos hs (by rw [Ring.lie_def,mul_comm,sub_self])]

theorem bch_mod {s : ℕ} (hs : 1 ≤ s)
    {x y : V} (hx : Low b w W k x) (hy : Low b w W k y) :
    basisGradeProjection b w k (lieBCH s x y - x - y) ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W.toSubmodule _).mp
  intro χ hχ
  rw [map_sub,map_sub,map_sub,map_sub,
    additive b w W k hw hb hs χ ((W.toSubmodule.mem_dualAnnihilator χ).mp hχ) hx hy]
  abel

end ReciprocalSums.Analysis.Factorization
