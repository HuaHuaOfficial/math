import DotsCrossForms
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith

/-! A single open, positive neighbourhood of the fixed centre (1,4).
No partition and no limiting family of rectangles is involved. -/
namespace DotsLift.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem single_rectangle {k : ℕ} {F : Forms k} (h : ∀ j, 0 < V F (1:ℤ) 4 j) :
    ∃ u₀ u₁ v₀ v₁ : ℚ, (0 < u₀ ∧ u₀ < u₁ ∧ 0 < v₀ ∧ v₀ < v₁) ∧
    ∀ x y : ℝ, (u₀:ℝ) ≤ x → x ≤ (u₁:ℝ) → (v₀:ℝ) ≤ y → y ≤ (v₁:ℝ) →
      ∀ j, 0 < V F x y j := by
  let S := ⋂ j : Slot k, {z : ℝ × ℝ | 0 < V F z.1 z.2 j}
  have ho : IsOpen S := by
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    rcases j with _|i
    · simp only [V]
      exact ((continuous_const.mul (continuous_fst.pow 2)).add
        ((continuous_const.mul continuous_fst).mul continuous_snd)).add
        (continuous_const.mul (continuous_snd.pow 2))
    · simp only [V]
      exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hm : ((1,4) : ℝ × ℝ) ∈ S := by
    refine Set.mem_iInter.mpr fun j => ?_
    change 0 < V F (1:ℝ) 4 j
    have hj := h j
    rcases j with _|i <;> simp only [V,Int.cast_id] at hj ⊢ <;> exact_mod_cast hj
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho _ hm
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn (lt_min hε (show (0:ℝ) < 1 by norm_num))
  have hd : 0 < δ := by exact_mod_cast hδ
  have hd' : δ < 1 := by exact_mod_cast (lt_min_iff.mp hδ').2
  refine ⟨1-δ,1+δ,4-δ,4+δ,⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  intro x y hx hx' hy hy' j
  have hlt := (lt_min_iff.mp hδ').1
  push_cast at hx hx' hy hy'
  have hball : (x,y) ∈ Metric.ball ((1,4) : ℝ × ℝ) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    change |x-1| < ε ∧ |y-4| < ε
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
  exact Set.mem_iInter.mp (he hball) j

theorem positive_discriminant {k : ℕ} {F : Forms k}
    (h : 0 < V F (1:ℤ) 4 none) (hc : F.c < 0) : 0 < disc F := by
  simp only [disc,V,Int.cast_id] at h ⊢
  nlinarith only [sq_nonneg (F.b+8*F.c),mul_neg_of_neg_of_pos hc h]

#print axioms single_rectangle
#print axioms positive_discriminant
end DotsLift.CrossPrime.Prepare
