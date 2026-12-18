import PrimeCramerFactor

noncomputable section
open Finset
open scoped BigOperators Classical

namespace DotsCramerCutoff

theorem finite_inverse_square_bound {w L : ℕ} (hw : 0<w) (s : Finset ℕ)
    (hs : ∀ p∈s, w<p ∧ p≤w+L) :
    (∑ p∈s, 1/(p:ℝ)^2) ≤ 1/(w:ℝ) := by
  let f := fun j : ℕ => w+j+1
  have sub : s ⊆ (range L).image f := by
    intro p hp
    have hh := hs p hp
    refine mem_image.mpr ⟨p-w-1, mem_range.mpr (by omega),?_⟩
    dsimp [f]
    omega
  have he : Set.InjOn f (range L : Set ℕ) := by
    intro a _ b _ h
    dsimp [f] at h
    omega
  calc
    _ ≤ ∑ p∈(range L).image f, 1/(p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = ∑ j∈range L, 1/((w:ℝ)+j+1)^2 := by
      rw [sum_image he]
      simp [f,Nat.cast_add]
    _ ≤ _ := (inverse_square_tail w L hw).trans (by
      have hh : 0≤1/((w:ℝ)+L) := by positivity
      linarith)

theorem cutoff_tail_factor_bound {w L : ℕ} (hw : 0<w) (s : Finset ℕ)
    (hs : ∀ p∈s, w<p ∧ p≤w+L) {C : ℝ} (hC : 0≤C)
    (f : ℕ→ℝ) (hf : ∀ p∈s, |f p-1|≤C/(p:ℝ)^2) :
    |(∏ p∈s,f p)-1|≤Real.exp (C/(w:ℝ))-1 := by
  refine (prod_error_le_exp s f (fun p => C/(p:ℝ)^2) hf).trans ?_
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  calc
    _ = C*(∑ p∈s,1/(p:ℝ)^2) := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ C*(1/(w:ℝ)) := mul_le_mul_of_nonneg_left (finite_inverse_square_bound hw s hs) hC
    _ = _ := by simp [div_eq_mul_inv]

#print axioms finite_inverse_square_bound
#print axioms cutoff_tail_factor_bound
end DotsCramerCutoff
