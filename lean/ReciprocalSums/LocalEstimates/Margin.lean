import ReciprocalSums.HigherOrderEstimates.Lift
import ReciprocalSums.Analysis.Factorization.Ready

/-! Fixed-degree envelope updates and strict recovery on each original
shell. No fresh choice of the density or of the pair set is made. -/
open OAI.Erdos3 ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization Filter
open scoped Classical
noncomputable section
namespace ReciprocalSums.LocalEstimates
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

/-- One new log-budget absorbs the products of the two updated grids
as well as the height needed before pair dilation. -/
theorem margin (R A c C : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop,
      let Z := envelope R A c H
      let W := envelope R A t H
      0 ≤ Z ∧ Z ≤ W ∧ (Z+2)^5 ≤ W ∧
        2 * ((Z + ReciprocalSums.Diophantine.High.liftCost Z + 2) + (C:ℝ))^C ≤ W ∧
        Real.exp W ≤ Real.sqrt (ReciprocalSums.Analysis.InverseTheorem.R H) := by
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  let U := 2*(Y+2)^4 + (1+((Y+2)^3+Y))
  let P := Y + (Y+2)^5 + 2*((Y+U+2)+Polynomial.C C)^C
  obtain ⟨t,_,hp⟩ := exists_natPolynomial_eval_budget P
  refine ⟨t,?_⟩
  filter_upwards [scale_bounds R A t] with H hl
  intro Z W
  have hs : 0 ≤ testScale R A H := le_trans (by norm_num) hl.1
  have hz : 0 ≤ Z := by unfold Z envelope; positivity
  have hu : 0 ≤ ReciprocalSums.Diophantine.High.liftCost Z := by unfold ReciprocalSums.Diophantine.High.liftCost; positivity
  have hw : Z + (Z+2)^5 + 2*((Z+ReciprocalSums.Diophantine.High.liftCost Z+2)+(C:ℝ))^C ≤ W := by
    simpa [P,Y,U,Z,W,envelope,ReciprocalSums.Diophantine.High.liftCost,Polynomial.eval₂_pow] using hp (testScale R A H) hs
  have h0 : 0 ≤ (Z+2)^5 := by positivity
  have h1 : Z+(Z+2)^5 ≤ W := le_trans (le_add_of_nonneg_right (by positivity)) hw
  exact ⟨hz,(le_add_of_nonneg_right h0).trans h1,(le_add_of_nonneg_left hz).trans h1,
    (le_add_of_nonneg_left (add_nonneg hz h0)).trans hw,hl.2.2⟩

theorem bound_budget {m n : ℕ} {B Z Q : ℝ}
    (hb : B ≤ Z) (hq : 0 ≤ Q) (hh : Q ≤ height Z n) :
    budget m n B Q ≤ budget m n Z (height Z n) := by
  unfold budget
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by positivity))
    hh hq (by positivity)

/-- strict lower-layer recovery, denominator room, and the simultaneous
rounding condition are all valid for the same period, dilation and x-range. -/
theorem shell (R A c : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      let Z := envelope R A c H
      ∀ {k D m n j : ℕ} {B Qrow : ℝ},
        1 ≤ k → k ≤ R → H.sqrt.sqrt+1 < 2^(j+1) → H.sqrt.sqrt < H/2^j →
        B ≤ Z → (n:ℝ) ≤ Z → (m:ℝ) ≤ Real.exp Z → 0 ≤ Qrow → Qrow ≤ height Z n →
        D ≤ ⌈2*Real.exp Z⌉₊ →
        let X := budget m n B Qrow
        X / (2:ℝ)^j < 1 ∧ rate k D ≤ H/2^j ∧
          (rate k D:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1 := by
  filter_upwards [eventual_room R A c] with H h
  intro Z k D m n j B Qrow hk hkr hj hn hB hd hm hq hq' hD X
  let Y := budget m n Z (height Z n)
  have hXY : X ≤ Y := bound_budget hB hq hq'
  obtain ⟨hQ,hK⟩ := (h.2 k hk hkr Z n m D le_rfl hd hm hD).2 j hj hn
  have hD1 : 1 ≤ ⌈2*Real.exp Z⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h1 := ((h.2 1 le_rfl (hk.trans hkr) Z n m 1 le_rfl hd hm hD1).2 j hj hn).2
  rw [Nat.mul_one] at h1
  have hsmall : Y / (2:ℝ)^j < 1 := by
    by_contra! hbad
    have hlarge : (1:ℝ) < (rate 1 1:ℝ) := by norm_num [rate,expandCost]
    exact (not_lt_of_ge h1) (hlarge.trans_le (le_mul_of_one_le_right (by positivity) hbad))
  exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right hXY (by positivity)) hsmall,
    hQ, (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hXY (by positivity))
      (Nat.cast_nonneg _)).trans hK⟩

end ReciprocalSums.LocalEstimates
end
