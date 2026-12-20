import ReciprocalSums.Quantitative.Conditions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Filter Topology
namespace ReciprocalSums.Quantitative
set_option autoImplicit false

/-- Consecutive polynomial scales eventually fit any prescribed multiplicative margin. -/
theorem fit {m t : ℕ} (hm : 0 < m) (ht : 0 < t) {R : ℝ} (hR : 1 < R)
    (N : ℕ) : ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∃ n : ℕ, N ≤ n ∧ 1 < (↑((m*n)^t / m):ℝ) ∧
      (↑((m*n)^t / m):ℝ) ≤ H ∧ H ≤ R * (↑((m*n)^t / m):ℝ) := by
  classical
  let B (n : ℕ) : ℝ := ↑((m*n)^t / m)
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hb (n : ℕ) : B n = ((m:ℝ)*n)^t / m := by
    unfold B
    apply (eq_div_iff hpos.ne').mpr
    rw [← Nat.cast_mul, Nat.div_mul_cancel ((dvd_mul_right m n).trans (dvd_pow_self _ ht.ne'))]
    push_cast
    rfl
  have hmono : Monotone B := by
    intro i j hij
    rw [hb,hb]
    gcongr
  have hn (n : ℕ) : (n:ℝ) ≤ B n := by
    unfold B
    exact_mod_cast (show n ≤ (m*n)^t/m by
      rw [Nat.le_div_iff_mul_le hm, mul_comm]
      exact Nat.le_self_pow ht.ne' _)
  have hlim : Tendsto (fun n : ℕ => (1+(n:ℝ)⁻¹)^t) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).pow t
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hR))
  refine ⟨B (M+N+2),?_⟩
  intro H hH
  have hs : ∃ j : ℕ, H < B j := by
    obtain ⟨j,hj⟩ := exists_nat_gt H
    exact ⟨j,hj.trans_le (hn j)⟩
  have hj : M+N+2 < Nat.find hs :=
    lt_of_not_ge fun hl => (Nat.find_spec hs).not_ge ((hmono hl).trans hH)
  let n := Nat.find hs - 1
  have hn' : n+1 = Nat.find hs := by unfold n; omega
  have hN : M+N+2 ≤ n := by omega
  have hnr : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hl : 1 < B n := hnr.trans_le (hn n)
  refine ⟨n, by omega, hl, le_of_not_gt (Nat.find_min hs (show n < Nat.find hs by omega)), ?_⟩
  calc H
    _ ≤ B (n+1) := by rw [hn']; exact (Nat.find_spec hs).le
    _ = (1+(n:ℝ)⁻¹)^t * B n := by
      rw [hb,hb, ← mul_div_assoc, ← mul_pow, Nat.cast_add, Nat.cast_one]
      congr 2
      field_simp

    _ ≤ R * B n := mul_le_mul_of_nonneg_right (hM n (by omega)).le (by linarith)

end ReciprocalSums.Quantitative
