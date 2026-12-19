import ReciprocalSums.SimultaneousPrimes.CrossProduct
import ReciprocalSums.SimultaneousPrimes.CrossPlaces
import Mathlib.Tactic.ByContra

/-! The paired local conditions, including the infinite place.
The nonzero coordinates and all translation laws are explicit. -/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 300000

structure EveryChart (α β x y : ℚ) : Prop where
  nx : x ≠ 0
  ny : y ≠ 0
  real : SplitChart (α:ℝ) (β:ℝ) (x:ℝ) (y:ℝ)
  finite : ∀ j : ℕ, ∀ [Fact j.Prime],
    SplitChart (α:ℚ_[j]) (β:ℚ_[j]) (x:ℚ_[j]) (y:ℚ_[j])

namespace EveryChart
variable {α β x y X Y : ℚ}

theorem unit (α β : ℚ) : EveryChart α β 1 1 := by
  refine ⟨one_ne_zero,one_ne_zero,?_,?_⟩
  · simpa only [Rat.cast_one] using SplitChart.unit (α:ℝ) (β:ℝ)
  · intro j hj
    simpa only [Rat.cast_one] using SplitChart.unit (α:ℚ_[j]) (β:ℚ_[j])

theorem torsionA (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    EveryChart α β α (α*(α-β)) := by
  refine ⟨ha,mul_ne_zero ha (sub_ne_zero.mpr hab),?_,?_⟩
  · rw [Rat.cast_mul,Rat.cast_sub]
    exact SplitChart.torsionA (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab)
  · intro j hj
    rw [Rat.cast_mul,Rat.cast_sub]
    exact SplitChart.torsionA (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab)

theorem torsionB (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    EveryChart α β β (-(α-β)) := by
  refine ⟨hb,neg_ne_zero.mpr (sub_ne_zero.mpr hab),?_,?_⟩
  · rw [Rat.cast_neg,Rat.cast_sub]
    exact SplitChart.torsionB (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab)
  · intro j hj
    rw [Rat.cast_neg,Rat.cast_sub]
    exact SplitChart.torsionB (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab)

theorem mul (h : EveryChart α β x y) (h' : EveryChart α β X Y)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    EveryChart α β (x*X) (y*Y) := by
  refine ⟨mul_ne_zero h.nx h'.nx,mul_ne_zero h.ny h'.ny,?_,?_⟩
  · rw [Rat.cast_mul,Rat.cast_mul]
    exact SplitChart.mul (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab) (by exact_mod_cast h.nx) (by exact_mod_cast h.ny)
      (by exact_mod_cast h'.nx) (by exact_mod_cast h'.ny) h.real h'.real
  · intro j hj
    rw [Rat.cast_mul,Rat.cast_mul]
    exact SplitChart.mul (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab) (by exact_mod_cast h.nx) (by exact_mod_cast h.ny)
      (by exact_mod_cast h'.nx) (by exact_mod_cast h'.ny) (h.finite j) (h'.finite j)

theorem moves (h : EveryChart α β X Y) (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    Moves (EveryChart α β) X Y :=
  fun _ _ v => v.mul h ha hb hab

theorem positive (h : EveryChart α β x y) (ha : 0 < α) (hb : 0 < β) : 0 < x := by
  by_contra! hx
  have hx' : (x:ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hx h.nx
  have ha' : 0 < (α:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (β:ℝ) := by exact_mod_cast hb
  rcases h.real with ⟨⟨v,hv⟩,_⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact hx'.not_ge (by rw [hv]; exact mul_self_nonneg _)
  have hz : z ≤ 0 := by rw [hi]; exact mul_nonpos_of_nonpos_of_nonneg hx'.le (sq_nonneg _)
  have hy : (y:ℝ) < 0 := by
    by_contra! hn
    have hv := mul_nonneg hn (sq_nonneg j)
    rw [← hj] at hv
    linarith
  have hv := mul_nonneg (mul_pos_of_neg_of_neg hx' hy).le (sq_nonneg l)
  rw [← hl] at hv
  linarith

end EveryChart
end ReciprocalSums.CrossPrime
