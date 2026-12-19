import ReciprocalSums.IdealSieve.IdealFiber
import ReciprocalSums.IdealSieve.IdealRemoval

/-! The rational-prime tail of prime ideals of residue degree at least two. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem card_small {s : Finset (Ideals K)} {M : ℕ}
    (hs : ∀ P ∈ s, Prime P ∧ below P ≤ M) :
    s.card ≤ (M+1) * Module.finrank ℤ (𝓞 K) := by
  have hm : ∀ P ∈ s, below P ∈ Finset.range (M+1) :=
    fun P hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hs P hp).2)
  calc
    _ = ∑ _ ∈ s, (1:ℕ) := by simp
    _ = ∑ n ∈ Finset.range (M+1), ∑ P ∈ s with below P = n, (1:ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hm (fun _ ↦ (1:ℕ))).symm
    _ ≤ ∑ _ ∈ Finset.range (M+1), Module.finrank ℤ (𝓞 K) := by
      refine Finset.sum_le_sum ?_
      intro n _
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      apply card_fiber (p := n)
      intro P hp
      exact ⟨(hs P (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    _ = _ := by simp

theorem weight_nonlinear {P : Ideals K} (h : Prime P) (hn : ¬(absNorm P).Prime) :
    weight P ≤ 1 / (below P : ℝ)^2 := by
  have hp := below_prime h
  have : P.IsPrime := isPrime_of_prime h
  have hdeg := inertiaDeg_pos P ℤ
  have h1 : P.inertiaDeg ℤ ≠ 1 := by
    intro h1
    apply hn
    rw [← below_pow h, h1, pow_one]
    exact hp
  have hh : below P ^ 2 ≤ absNorm P := by
    rw [← below_pow h]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  rw [weight, ← one_div]
  apply one_div_le_one_div_of_le
  · exact pow_pos (Nat.cast_pos.mpr hp.pos) _
  · exact_mod_cast hh

private theorem telescope_step (i : ℕ) (hi : 0 < i) :
    1 / ((i:ℝ) + 1)^2 ≤ (-(1 / ((i:ℝ) + 1))) - (-(1 / (i:ℝ))) := by
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  field_simp
  linarith

theorem large_tail {s : Finset (Ideals K)} {M : ℕ} (hm : 0 < M)
    (hs : ∀ P ∈ s, Prime P ∧ M < below P ∧ ¬(absNorm P).Prime) :
    total s ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (1 / (M:ℝ)) := by
  let U := max M (s.sup below)
  let t := Finset.Ico M U
  let r : ℝ := Module.finrank ℤ (𝓞 K)
  let f : ℕ → ℝ := fun n ↦ -(1 / (n:ℝ))
  have hmU : M ≤ U := le_max_left _ _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hmap : ∀ P ∈ s, below P - 1 ∈ t := by
    intro P hp
    have hb := (hs P hp).2.1
    have hu : below P ≤ U := (Finset.le_sup (f := below) hp).trans (le_max_right _ _)
    exact Finset.mem_Ico.mpr (by omega)
  calc
    total s = ∑ n ∈ t, ∑ P ∈ s with below P - 1 = n, weight P :=
      (Finset.sum_fiberwise_of_maps_to (g := fun P ↦ below P - 1) hmap weight).symm
    _ ≤ ∑ n ∈ t, r * (f (n+1) - f n) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      let u := s.filter fun P ↦ below P - 1 = n
      have hn0 := hm.trans_le (Finset.mem_Ico.mp hn).1
      have hu : ∀ P ∈ u, Prime P ∧ below P = n+1 := by
        intro P hp
        obtain ⟨hs',hb⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP,hpm,_⟩ := hs P hs'
        exact ⟨hP, by omega⟩
      have hc : (u.card:ℝ) ≤ r := Nat.cast_le.mpr (card_fiber hu)
      have hstep : 1 / ((n:ℝ)+1)^2 ≤ f (n+1) - f n := by
        simpa [f] using telescope_step n hn0
      calc
        _ ≤ ∑ _ ∈ u, (1:ℝ) / ((n:ℝ)+1)^2 := by
          refine Finset.sum_le_sum ?_
          intro P hp
          have hb := (hs P (Finset.mem_filter.mp hp).1).2.2
          simpa [(hu P hp).2] using weight_nonlinear (hu P hp).1 hb
        _ = (u.card:ℝ) * (1 / ((n:ℝ)+1)^2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul hc hstep (by positivity) hr
    _ = r * (f U - f M) := by
      unfold t
      rw [← Finset.mul_sum, Finset.sum_Ico_sub f hmU]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hr
      unfold f
      linarith [show (0:ℝ) ≤ 1 / (U:ℝ) by positivity]

end ReciprocalSums.Frobenius
