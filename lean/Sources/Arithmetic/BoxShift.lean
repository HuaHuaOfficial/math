import AstraMeanCS

/-!
Translation cost for the complete integer rectangles in the Type II argument.
The bounds remain valid when a displacement is larger than a side length.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

def segment (l : ℤ) (n : ℕ) := Ico l (l+n)

theorem segment_nonempty (l : ℤ) {n : ℕ} (hn : 0 < n) :
    (segment l n).Nonempty := ⟨l,mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

theorem segment_mean (l : ℤ) (n : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ segment l n, F x) = 𝔼 i ∈ range n, F (l+i) := by
  symm
  refine expect_bij (fun i _ => l + (i:ℤ)) ?_ (fun _ _ => rfl) ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi j hj hij
    omega
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_Ico.mp hy
    refine ⟨(y-l).toNat,mem_range.mpr ?_,?_⟩ <;> omega

theorem unit_shift (l : ℤ) (n : ℕ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖(𝔼 x ∈ segment l n, F x) - 𝔼 x ∈ segment l n, F (x+1)‖ ≤ 2/(n:ℝ) := by
  rw [norm_sub_rev,segment_mean,segment_mean,← expect_sub_distrib,expect_eq_sum_div_card,
    card_range,norm_div,Complex.norm_natCast]
  have h : (∑ i ∈ range n, (F (l+i+1)-F (l+i))) = F (l+n) - F l := by
    simpa only [Nat.cast_succ,Nat.cast_zero,add_zero,add_assoc] using
      sum_range_sub (fun i => F (l+i)) n
  rw [h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by linarith [hF (l+n),hF l])

theorem segment_shift_nat (l : ℤ) (n m : ℕ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖(𝔼 x ∈ segment l n, F x) - 𝔼 x ∈ segment l n, F (x+(m:ℤ))‖ ≤
      2*(m:ℝ)/(n:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := unit_shift l n (fun x => F (x+m)) (fun x => hF _)
    simp only [show ∀ x : ℤ, x+1+m = x+((m+1:ℕ):ℤ) from fun x => by omega] at hs
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 x ∈ segment l n, F (x+m)) _)
      ((add_le_add ih hs).trans ?_)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem segment_shift (l : ℤ) (n : ℕ) (d : ℤ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖(𝔼 x ∈ segment l n, F x) - 𝔼 x ∈ segment l n, F (x+d)‖ ≤
      2*(d.natAbs:ℝ)/(n:ℝ) := by
  by_cases hd : 0 ≤ d
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hd] using segment_shift_nat l n d.natAbs F hF
  · have h := segment_shift_nat l n d.natAbs (fun x => F (x+d)) (fun x => hF _)
    have hi : ∀ x : ℤ, x + (d.natAbs:ℤ) + d = x := fun x => by omega
    simp only [hi] at h
    rw [norm_sub_rev]
    exact h

def square (l : ℤ) (n : ℕ) := segment l n ×ˢ segment l n

theorem square_nonempty (l : ℤ) {n : ℕ} (hn : 0 < n) : (square l n).Nonempty :=
  (segment_nonempty l hn).product (segment_nonempty l hn)

theorem square_shift (l : ℤ) (n : ℕ) (hn : 0 < n) (d : ℤ × ℤ)
    (F : ℤ × ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖(𝔼 x ∈ square l n, F x) - 𝔼 x ∈ square l n, F (x+d)‖ ≤
      2*((d.1.natAbs:ℝ)+d.2.natAbs)/(n:ℝ) := by
  let S := segment l n
  have hS := segment_nonempty l hn
  have hx : ‖(𝔼 x ∈ S, 𝔼 y ∈ S, F (x,y)) -
      𝔼 x ∈ S, 𝔼 y ∈ S, F (x+d.1,y)‖ ≤ 2*(d.1.natAbs:ℝ)/(n:ℝ) :=
    segment_shift l n d.1 (fun x => 𝔼 y ∈ S, F (x,y))
      (fun x => avg_le_one S hS _ (fun _ _ => hF _))
  have hy : ‖(𝔼 x ∈ S, 𝔼 y ∈ S, F (x+d.1,y)) -
      𝔼 x ∈ S, 𝔼 y ∈ S, F (x+d.1,y+d.2)‖ ≤ 2*(d.2.natAbs:ℝ)/(n:ℝ) := by
    rw [← expect_sub_distrib]
    exact (norm_avg S _).trans (expect_le hS fun x _ =>
      segment_shift l n d.2 (fun y => F (x+d.1,y)) (fun _ => hF _))
  unfold square
  rw [expect_product,expect_product]
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _
    (𝔼 x ∈ S, 𝔼 y ∈ S, F (x+d.1,y)) _) ((add_le_add hx hy).trans ?_)
  exact le_of_eq (by ring)

end AstraMean

#check AstraMean.square_shift
#print axioms AstraMean.segment_shift
#print axioms AstraMean.square_shift
