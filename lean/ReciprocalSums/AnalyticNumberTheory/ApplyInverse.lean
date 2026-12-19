import ReciprocalSums.AnalyticNumberTheory.Receiver
import ReciprocalSums.AnalyticNumberTheory.Transfer
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 ReciprocalSums.CyclicTransfer
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem

def budgetP (r A H : ℕ) := price r (A + 2^(r+1)) H
def loss (r A C H : ℕ) := (budgetP r A H + (C:ℝ))^C

theorem large_center {r A H q : ℕ} (hh : 2 ≤ H) (hl : 2 ≤ Real.log H)
    (hb : ∀ x : ℤ, 1 ≤ x → x ≤ H → |center H q (ReciprocalSums.Analysis.InverseTheorem.F H) x| ≤ (Real.log H)^10)
    (hm : 1/(Real.log H)^A ≤ cubeAverage (r+1) H (center H q (ReciprocalSums.Analysis.InverseTheorem.F H))) :
    let f := liftSignal (6*H+1) H (ReciprocalSums.CyclicTransfer.scaled ((Real.log H)^10) (center H q (ReciprocalSums.Analysis.InverseTheorem.F H)))
    2 ≤ budgetP r A H ∧ (∀ x, ‖f x‖ ≤ 1) ∧ Real.exp (-budgetP r A H) ≤ gowersNorm (r+1) f := by
  have ht : 0 < Real.log H := by linarith
  obtain ⟨hp,hc⟩ := price_bound r (A+2^(r+1)) H hl
  refine ⟨hp,large_input _ hh (by positivity) hb ?_⟩
  rw [intervalU_pow]
  refine le_trans ?_ hm
  have he : (Real.log H)^10 = (Real.log H)^9 * Real.log H := by ring
  rw [he,mul_pow,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- Choose the modulus before the test. No raw-weight cancellation hypothesis. -/
def Remaining (r C : ℕ) (tests : Family) : Prop :=
  ∀ A : ℕ, ∀ᶠ H : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ (q:ℝ)^4 ≤ R H ∧
    ∀ g ∈ tests (6*H+1) (loss r A C H),
      ‖∑ n ∈ Icc 1 (H:ℤ), (center H q (ReciprocalSums.Analysis.InverseTheorem.F H) n : ℂ) * star (g n)‖ <
        (((6*H+1:ℕ):ℝ) * (Real.log H)^10) * Real.exp (-loss r A C H)

theorem saving_from_tests {r C : ℕ} {tests : Family}
    (hi : Inverse r C tests) (hr : Remaining r C tests) (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, cubeAverage (r+1) H (ReciprocalSums.Analysis.InverseTheorem.F H) ≤ 1/(Real.log H)^A := by
  filter_upwards [hr (A+1), bounds, cube_close (r+1) (A+1),
    log_eventually 2, eventually_ge_atTop 2] with H h hb hc hl hh
  obtain ⟨q,hq,hqr,ho⟩ := h
  have hclose := le_of_abs_le (hc q hq hqr)
  apply (sub_le_iff_le_add.mp hclose).trans
  have ht : 0 < Real.log H := by linarith
  refine le_trans (add_le_add le_rfl (show _ ≤ 1/(Real.log H)^(A+1) from ?_)) ?_
  case refine_2 =>
    rw [←add_div,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Real.log H)^A by positivity)]
  by_contra! hbad
  obtain ⟨hp,hf,hg⟩ := large_center (q:=q) hh hl
    (fun x hx hx' => (hb q hq hqr x hx hx').2) hbad.le
  obtain ⟨g,hmem,hlow⟩ := hi hp _ hf hg
  have hu := ho g hmem
  apply (not_lt_of_ge hlow)
  rw [pull _ _ (by omega)]
  simp only [ReciprocalSums.CyclicTransfer.scaled,Complex.ofReal_div,div_mul_eq_mul_div,←sum_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  have hl0 : 0 < Real.log H := by linarith
  rw [abs_of_pos (pow_pos hl0 _), div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact hu.trans_eq (by unfold loss;ring)

def Route (r : ℕ) : Prop := ∃ (C : ℕ) (tests : Family), Inverse r C tests ∧ Remaining r C tests

theorem profile {D r : ℕ} (hD : 1 ≤ D) (hr : Route r) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (ReciprocalSums.CramerModel.positive (ReciprocalSums.Diophantine.PrimeProfile.theta - fullModel D X)) ≤ 1/(Real.log X)^A := by
  suffices h : RapidPaper r (spanN D) (fun X => ReciprocalSums.Diophantine.PrimeProfile.theta - fullModel D X) from
    (rapid_iff_interval D r hD _).mpr h A
  obtain ⟨C,T,hi,hrem⟩ := hr
  intro B
  obtain ⟨M,hM⟩ := eventually_atTop.mp (saving_from_tests hi hrem B)
  filter_upwards [eventually_ge_atTop M, log_eventually 1, eventually_ge_atTop 1] with X hx hl hp
  have hh := span_le hD X
  have h := hM (spanN D X) (hx.trans hh)
  unfold ReciprocalSums.Analysis.InverseTheorem.F at h
  rw [raw_eq,same] at h
  have hpos : 0 < (X:ℝ) := by positivity
  have hm := Real.log_le_log hpos (Nat.cast_le.mpr hh)
  exact h.trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (by linarith : 0 < Real.log X) B) (pow_le_pow_left₀ (by linarith) hm B))

theorem high (h7 : Route 6)
    (hrest : ∀ q : ℕ, 8 ≤ q → Route (responseIndex 3 q + 1)) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  intro D hD q hq P
  exact (profile (r:=6) hD h7 (ReciprocalSums.PrimesInNumberFields.budget P+1)).and
    (profile (r:=responseIndex 3 q + 1) hD (hrest q hq) (ReciprocalSums.PrimesInNumberFields.budget P+1))

end ReciprocalSums.Analysis.InverseTheorem
end
