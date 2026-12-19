import ReciprocalSums.AnalyticNumberTheory.U2
import ReciprocalSums.AnalyticNumberTheory.Page
import ReciprocalSums.AnalyticNumberTheory.Rectangle

/-! Downstream at square cutoffs. Adapted from ReciprocalSums.Diophantine.Literature.rapid44. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.Literature
open scoped Classical BigOperators
namespace ReciprocalSums.FourierEstimates

def AtOrder (k : ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    intervalU (k-1) ⌊Real.sqrt (Y:ℝ)⌋₊
      (symmetricPrime - rawCramer (cutoff Y)) ^ (2^k:ℕ) ≤ C * (Real.log Y)^(-A)

theorem rapid_at {D r : ℕ} (hD : 1 ≤ D) (h : AtOrder (r+1)) :
    RapidPaper r (spanN D) (fun X => theta - fullModel D X) := by
  intro A
  obtain ⟨C,hC,hg⟩ := h ((A+1:ℕ):ℝ) (by exact_mod_cast Nat.succ_pos A)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    log_eventually C,log_eventually 1] with X hn hx hc hl
  have hy : X ≤ (spanN D X)^2 := (span_le hD X).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have ht := hN _ (hn.trans hy)
  rw [Nat.add_sub_cancel,(at_square _).1,(at_square _).2,intervalU_pow,raw_eq,same,
    Real.rpow_neg (Real.log_natCast_nonneg _),Real.rpow_natCast,←div_eq_mul_inv] at ht
  have hm := Real.log_le_log (show (0:ℝ)<X by positivity) (Nat.cast_le.mpr hy)
  have hL : 0 < Real.log X := by linarith
  refine ht.trans ?_
  rw [div_le_div_iff₀ (pow_pos (hL.trans_le hm) _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hL.le A)).trans
    ((pow_succ' _ A).symm.le.trans (pow_le_pow_left₀ hL.le hm _))


theorem profile_at {D r : ℕ} (hD : 1 ≤ D) (h : AtOrder (r+1)) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (ReciprocalSums.CramerModel.positive (theta - fullModel D X)) ≤ 1/(Real.log X)^A :=
  (rapid_iff_interval D r hD _).mpr (rapid_at hD h) A

theorem profile_two {D : ℕ} (hD : 1 ≤ D) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X 1
      (ReciprocalSums.CramerModel.positive (theta - fullModel D X)) ≤ 1/(Real.log X)^A :=
  profile_at hD (fun a ha => ⟨1000, by norm_num, GS44_two_bound a ha⟩) A

def NeededOrders : Prop :=
  AtOrder 7 ∧ ∀ q : ℕ, 8 ≤ q → AtOrder (responseIndex 3 q + 1 + 1)

theorem high_from_needed (h : NeededOrders) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  intro D hD q hq P
  exact (profile_at hD (r:=6) h.1 (ReciprocalSums.PrimesInNumberFields.budget P+1)).and
    (profile_at hD (r:=responseIndex 3 q + 1) (h.2 q hq) (ReciprocalSums.PrimesInNumberFields.budget P+1))

theorem width_min (s b : ℕ) : s+b ≤ ReciprocalSums.MeanValues.GP.width s b := by
  induction s generalizing b with
  | zero => simp [ReciprocalSums.MeanValues.GP.width]
  | succ s ih =>
    rw [ReciprocalSums.MeanValues.GP.width]
    have ha := ih (b+1)
    have hb := ih (b+ReciprocalSums.MeanValues.GP.width s (b+1))
    omega

theorem size_min (k s : ℕ) : s ≤ ReciprocalSums.MeanValues.GP.finalSize k s := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [ReciprocalSums.MeanValues.GP.finalSize]
    exact (width_min s 0).trans (ih _)

theorem response_min (q : ℕ) : 10 ≤ responseIndex 3 q + 1 + 1 := by
  unfold responseIndex
  have h := size_min (rounds q) (2*3+1)
  omega

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
