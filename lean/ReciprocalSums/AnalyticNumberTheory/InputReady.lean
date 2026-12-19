import ReciprocalSums.AnalyticNumberTheory.Normalize
noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Literature ReciprocalSums.FourierEstimates
open ReciprocalSums.PrimeSums.Analytic (scale)
open ReciprocalSums.MeanValues.Lattice OAI.Erdos3
open scoped Classical
namespace ReciprocalSums.CyclicTransfer
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem abs_signal {H Q : ℕ} (hl : 2 ≤ Real.log H) (hQ : 0 < Q)
    (hw : ReciprocalSums.MeanEstimates.weight Q ≤ (Real.log H)^8) :
    ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |(symmetricPrime - rawCramer Q) x| ≤ (Real.log H)^9 := by
  intro x hx hu
  let n := x.toNat
  have hn : 0 < n ∧ n ≤ H := by unfold n;omega
  rw [show x = (n : ℤ) by unfold n;omega, Pi.sub_apply]
  have h1 : Real.log H ≤ (Real.log H)^8 := le_self_pow₀ (by linarith) (by decide)
  have h2 : |symmetricPrime n| ≤ (Real.log H)^8 := by
    simp only [symmetricPrime,Int.natAbs_natCast]
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact (Real.log_le_log (by exact_mod_cast hn.1) (Nat.cast_le.mpr hn.2)).trans h1
    · rw [abs_zero]; positivity
  have h3 : |rawCramer Q n| ≤ (Real.log H)^8 := by
    rw [raw_at, G5.RootBonferroni.avoidance]
    split
    · rwa [mul_one,abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
    · rw [mul_zero,abs_zero]; positivity
  rw [pow_succ]
  exact (abs_sub _ _).trans ((add_le_add h2 h3).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Real.log H)^8 by positivity)]))

def price (r A H : ℕ) : ℝ :=
  2 + Real.log (expense r * ((Real.log H)^9)^(2^(r+1):ℕ) * (Real.log H)^A)

theorem expense_one (r : ℕ) : 1 ≤ expense r := by
  unfold expense below
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
  refine one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ?_)
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem price_bound (r A H : ℕ) (hl : 2 ≤ Real.log H) :
    2 ≤ price r A H ∧
    expense r * Real.exp (-price r A H)^(2^(r+1):ℕ) * ((Real.log H)^9)^(2^(r+1):ℕ)
      ≤ 1/(Real.log H)^A := by
  let B := ((Real.log H)^9)^(2^(r+1):ℕ)
  have h1 : 1 ≤ Real.log H := by linarith
  have hE : 1 ≤ expense r * B * (Real.log H)^A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (expense_one r)
      (one_le_pow₀ (one_le_pow₀ h1))) (one_le_pow₀ h1)
  have hE' : 0 < expense r * B * (Real.log H)^A := by linarith
  have hP : 2 ≤ price r A H := le_add_of_nonneg_right (Real.log_nonneg hE)
  refine ⟨hP, ?_⟩
  have hpow : Real.exp (-price r A H)^(2^(r+1):ℕ) ≤ Real.exp (-price r A H) :=
    pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
  have hint := Real.exp_le_exp.mpr
    (show -price r A H ≤ -Real.log (expense r * B * (Real.log H)^A) by unfold price;dsimp [B];linarith)
  rw [Real.exp_neg (Real.log _), Real.exp_log hE'] at hint
  rw [le_div_iff₀ (by positivity)]
  change expense r * _ * B * (Real.log H)^A ≤ _
  rw [show expense r * Real.exp (-price r A H)^(2^(r+1):ℕ) * B * (Real.log H)^A =
    Real.exp (-price r A H)^(2^(r+1):ℕ) * (expense r * B * (Real.log H)^A) by ring]
  exact (mul_le_mul_of_nonneg_right (hpow.trans hint) hE'.le).trans_eq (inv_mul_cancel₀ hE'.ne')

def F (Y : ℕ) : ZMod (6*scale Y+1) → ℂ :=
  liftSignal (6*scale Y+1) (scale Y)
    (scaled ((Real.log (scale Y))^9) (symmetricPrime - rawCramer (cutoff Y)))

/-- A failure of the power saving supplies all numerical hypotheses for
    G0123.lean:1665 (take s=r with r ≥ 1). -/
theorem input_ready (r A : ℕ) :
    ∀ᶠ Y : ℕ in atTop,
      1 / (Real.log (scale Y))^A ≤
        intervalU r (scale Y) (symmetricPrime - rawCramer (cutoff Y)) ^ (2^(r+1):ℕ) →
      2 ≤ price r A (scale Y) ∧ (∀ x, ‖F Y x‖ ≤ 1) ∧
        Real.exp (-price r A (scale Y)) ≤ gowersNorm (r+1) (F Y) := by
  filter_upwards [scale_top.eventually weight_poly,scale_top.eventually (log_eventually 2),
    scale_top.eventually (eventually_ge_atTop 2)] with Y hw hl hH
  intro hbad
  obtain ⟨hL,hU⟩ := real_cutoff Y (scale Y) (by omega) rfl
  have hq : 0 < cutoff Y := (one_upper _).trans hL
  have h := price_bound r A (scale Y) hl
  refine ⟨h.1, ?_⟩
  exact large_input _ hH (by positivity : 0 < (Real.log (scale Y))^9)
    (abs_signal hl hq (hw _ hq hU)) (h.2.trans hbad)

end ReciprocalSums.CyclicTransfer
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
