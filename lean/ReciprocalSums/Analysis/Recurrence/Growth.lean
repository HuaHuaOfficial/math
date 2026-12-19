import ReciprocalSums.Analysis.Recurrence.Scale
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.ShortIntervals OAI.Erdos3 Filter
/-- Both the length requirement and the small-error requirement can be met
at the project scale for any fixed polynomial in testScale in the logarithm. -/
theorem eventual_rate (r A k c : ℕ) :
    ∀ᶠ H : ℕ in atTop, let B := Real.exp ((testScale r A H + (c:ℝ))^c)
                       B ≤ Real.sqrt (R H) ∧
                       ∀ D : ℕ, (D:ℝ) ≤ B → (rate k D:ℝ) ≤ Real.sqrt (R H) := by
  obtain ⟨P,hP⟩ := rate_poly k
  obtain ⟨s,hs,hp⟩ := exists_natPolynomial_eval_budget P
  let W : ℕ[X] := Polynomial.C s * ((X + Polynomial.C c)^c + Polynomial.C s)
  obtain ⟨t,ht,hW⟩ := exists_natPolynomial_eval_budget W
  filter_upwards [scale_bounds r A c,scale_bounds r A t] with H hc he
  refine ⟨hc.2.2,?_⟩
  intro D hD
  let L := testScale r A H
  let b := (L+(c:ℝ))^c
  have hl : 0 ≤ L := le_trans (by norm_num) he.1
  have hb : 0 ≤ b := by unfold b; positivity
  have hB : (s:ℝ) * (b+s) ≤ (L+t)^t := by
    have hh := hW L hl
    simp only [W,eval₂_mul,eval₂_C,eval₂_add,eval₂_pow,eval₂_X] at hh
    exact hh
  have hd : (D:ℝ)+s ≤ Real.exp (b+s) := by
    rw [Real.exp_add]
    have h1 := Real.one_le_exp hb
    change (D:ℝ) ≤ Real.exp b at hD
    calc
      _ ≤ Real.exp b * ((s:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hcast : (rate k D:ℝ) ≤ ((D:ℝ)+s)^s := by
    have h := hp (Nat.castRingHom ℝ D) (Nat.cast_nonneg _)
    rw [eval₂_hom,hP] at h
    exact h
  refine hcast.trans ((pow_le_pow_left₀ (by positivity) hd s).trans ?_)
  rw [←Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr hB).trans he.2.2
end ReciprocalSums.ReturnTimes
