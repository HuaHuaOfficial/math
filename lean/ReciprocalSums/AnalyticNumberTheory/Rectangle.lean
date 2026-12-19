import ReciprocalSums.AnalyticNumberTheory.Wide

open AnalyticNumberTheory.LargeSieve DirichletLGlobalConductorLogValueBound

namespace ReciprocalSums.FourierEstimates.Wide
noncomputable section

def radius (D T : ℝ) : ℝ :=
  1 / (274877906944 * (1 + D / 8 + Real.log (T+1)) ^ 9)

theorem cutoff_log {q : ℕ} [NeZero q] {D T t : ℝ}
    (hq : (q : ℝ) ≤ Real.exp (D/8)) (ht : |t| ≤ T) :
    Real.log (dirichletLConductorHeightCutoff q t : ℝ) ≤ D / 8 + Real.log (T+1) := by
  have ha : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hb : 0 < (dirichletLHeightBlock t : ℝ) := by
    unfold dirichletLHeightBlock
    positivity
  rw [dirichletLConductorHeightCutoff, Nat.cast_mul, Real.log_mul ha.ne' hb.ne']
  apply add_le_add ((Real.log_le_iff_le_exp ha).mpr hq)
  apply Real.log_le_log hb
  unfold dirichletLHeightBlock
  push_cast
  exact add_le_add_left ((Nat.floor_le (abs_nonneg t)).trans ht) _

theorem rectangle {q : ℕ} [NeZero q] {D T : ℝ}
    (hq : (q : ℝ) ≤ Real.exp (D/8)) (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 ≠ 1) {s : ℂ} (ht : |s.im| ≤ T)
    (hσ : 1 - radius D T ≤ s.re) : χ.LFunction s ≠ 0 := by
  have hn : χ ≠ 1 := fun h => hχ (by rw [h, one_pow])
  rcases le_or_gt 1 s.re with h | h
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hn) h
  have hb := cutoff_log hq ht
  have hp := log_conductorHeightCutoff_pos χ hn s.im
  have hr : radius D T ≤ 1 / (274877906944 *
      (1 + Real.log (dirichletLConductorHeightCutoff q s.im : ℝ)) ^ 9) := by
    unfold radius
    apply one_div_le_one_div_of_le (by positivity)
    have ha : 1 + Real.log (dirichletLConductorHeightCutoff q s.im : ℝ) ≤
        1 + D / 8 + Real.log (T+1) := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 9) (by norm_num)
  have hz := norm_LFunction_ne_zero_of_nonquadratic_conductorLog χ hχ
      (β := s.re) (t := s.im) ⟨(sub_le_sub_left hr _).trans hσ, h⟩
  rw [mul_comm Complex.I, Complex.re_add_im] at hz
  exact hz


end
end ReciprocalSums.FourierEstimates.Wide

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
