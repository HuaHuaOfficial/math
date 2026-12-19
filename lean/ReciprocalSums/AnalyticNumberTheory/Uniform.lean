import ReciprocalSums.AnalyticNumberTheory.Signal
import ReciprocalSums.AnalyticNumberTheory.Frequency

set_option autoImplicit false
set_option maxHeartbeats 140000
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.FourierEstimates

theorem periodic_reduce {N Q q : ℕ} {E : ℝ} (hq : 0 < q) (hqQ : q ≤ Q)
    (hp : ∀ χ : DirichletCharacter ℂ q, ‖corr N Q χ‖ ≤ E)
    (g : ZMod q → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ n ∈ Ioc 0 N, g (n : ZMod q) * signal Q n‖ ≤ (q:ℝ)*E + Real.log q := by
  let : NeZero q := ⟨hq.ne'⟩
  refine ReciprocalSums.ResidueClassEstimates.periodic_bound (N:=N) (q:=q) (E:=E) (R:=Real.log q)
    (signal Q) g hp hg ?_
  apply le_trans _ (nonunit_signal N Q hq hqQ)
  refine le_of_eq (sum_congr ?_ (fun _ _ => rfl))
  ext n
  simp only [mem_filter]

theorem periodic_cost {q H A B : ℕ} (hl : 2 ≤ Real.log H)
    (hlog : (q:ℝ) ≤ (Real.log H)^B)
    (hpol : 1 * (Real.log H)^(B+(A+1)) ≤ (H:ℝ)) :
    (q:ℝ)*(H/(Real.log H)^(B+(A+1))) + Real.log q ≤ H/(Real.log H)^A := by
  have ht : 0 < Real.log H := by linarith
  refine absorb_pair hl ?_ ?_
  · calc
      _ ≤ (Real.log H)^B * (H/(Real.log H)^(B+(A+1))) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  · refine (Real.log_le_self (Nat.cast_nonneg q)).trans (hlog.trans ?_)
    rw [le_div_iff₀ (by positivity), ← pow_add]
    rwa [one_mul] at hpol

theorem periodic_prefix (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, upper H ≤ Q → Q ≤ z H →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^B →
      ∀ g : ZMod q → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ‖∑ n ∈ Ioc 0 N, g (n : ZMod q) * signal Q n‖ ≤ H/(Real.log H)^A := by
  filter_upwards [maxSmall (B+(A+1)) B, lower_le_upper B,
    log_eventually 2, log_power_small 1 (B+(A+1))] with H hp hlow hl hpol
  intro N hn Q hL hU q hq hlog g hg
  have hqQ : q ≤ Q := (Nat.le_floor hlog).trans ((hlow H le_rfl).trans hL)
  exact (periodic_reduce (N:=N) (Q:=Q) (E:=H/(Real.log H)^(B+(A+1))) hq hqQ
    (hp N hn Q hU q hq hqQ hlog) g hg).trans (periodic_cost hl hlog hpol)

open ReciprocalSums.PrimeSums.Analytic (scale)

theorem scale_top : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b^2)] with Y hY
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast hY

theorem interval_sub {a b : ℕ} (h : a ≤ b) (f : ℕ → ℂ) :
    ∑ n ∈ Ioc a b, f n = (∑ n ∈ Ioc 0 b, f n) - ∑ n ∈ Ioc 0 a, f n := by
  rw [eq_sub_iff_add_eq,add_comm,← sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h]

/-- All intervals, all bounded tests, the actual weights of ReciprocalSums.Diophantine.Literature.GS44. -/
theorem periodic_GS (A B : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ a b : ℕ, a ≤ b → b ≤ scale Y →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log (scale Y))^B →
      ∀ g : ZMod q → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      ‖∑ n ∈ Ioc a b, g (n : ZMod q) * signal (cutoff Y) n‖ ≤
        scale Y/(Real.log (scale Y))^A := by
  filter_upwards [scale_top.eventually (periodic_prefix (A+1) B),
    scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (log_eventually 2)] with Y hp h1 hl
  intro a b hab hb q hq hlog g hg
  obtain ⟨hL,hU⟩ := real_cutoff Y (scale Y) h1 rfl
  rw [interval_sub hab]
  exact (norm_sub_le _ _).trans (absorb_pair hl
    (hp b hb _ hL hU q hq hlog g hg)
    (hp a (hab.trans hb) _ hL hU q hq hlog g hg))

end ReciprocalSums.FourierEstimates
end


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
