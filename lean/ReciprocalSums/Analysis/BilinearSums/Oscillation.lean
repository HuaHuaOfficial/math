import ReciprocalSums.Analysis.BilinearSums.Consumer
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The test alone determines whether this holds. No prime weights in the criterion. -/
def Oscillates (H : ℕ) (L : ℝ) (g : ZMod (6*H+1) → ℂ) : Prop :=
  ∀ (J : ℕ) (p : Fin J → Piece H), (∑ j, ((p j).q:ℝ)) ≤ Real.sqrt (R H) →
    (H:ℝ) * Real.exp (-L) < ∑ n ∈ Ioc 0 H, ‖against g n - approxSum p n‖

theorem cheap (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ w : ℕ → ℂ,
    (∑ n ∈ Ioc 0 H, ‖w n‖) ≤ (H:ℝ) * Real.exp (-loss r A C H) →
      ‖pair H w‖ < cost r A C H / 2 := by
  filter_upwards [F_bound,log_eventually 2,eventually_ge_atTop 1] with H hb hl h1
  intro w hw
  have hx : 0 < Real.log H := by linarith
  have hc : (H:ℝ)*2 < (((6*H+1:ℕ):ℝ)*Real.log H) := by
    have ht : (H:ℝ)*2 < ((6*H+1:ℕ):ℝ)*2 := by push_cast; linarith
    exact ht.trans_le (by gcongr)
  calc
    _ ≤ ∑ n ∈ Ioc 0 H, ‖w n * signal (upper H) n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 H, ‖w n‖ * (Real.log H)^9 := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [ReciprocalSums.Analysis.InverseTheorem.F,signal,Complex.norm_real,Real.norm_eq_abs] using hb n hn
    _ ≤ (H:ℝ) * Real.exp (-loss r A C H) * (Real.log H)^9 := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ < _ := by
      unfold cost
      rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
      convert mul_lt_mul_of_pos_right hc
        (show 0 < Real.exp (-loss r A C H) * (Real.log H)^9 by positivity) using 1 <;> ring

/-- Restrict the remaining analytic estimate to quantitatively oscillating tests. -/
def OscInput (T : ℕ → Family) : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ T r (6*H+1) (loss r A (exponent r (T r)) H),
      Oscillates H (loss r A (exponent r (T r)) H) g →
      ‖pair H (against g)‖ < cost r A (exponent r (T r)) H / 2

theorem osc_local {T : ℕ → Family} (h : OscInput T) : LocalInput T := by
  intro r hr A
  let C := exponent r (T r)
  filter_upwards [cheap r A C,h r hr A] with H hc hh
  intro g hg
  by_cases he : Oscillates H (loss r A C H) g
  · refine ⟨0,Fin.elim0,by rw [Fin.sum_univ_zero]; exact Real.sqrt_nonneg _,?_⟩
    have z : approxSum (H:=H) (J:=0) Fin.elim0 = 0 := by funext n; exact Fin.sum_univ_zero _
    rw [z,sub_zero]
    exact hh g hg he
  · unfold Oscillates at he
    push Not at he
    obtain ⟨J,p,hp,he⟩ := he
    exact ⟨J,p,hp,hc _ he⟩

theorem no_single {H : ℕ} {L : ℝ} {g : ZMod (6*H+1) → ℂ}
    (ho : Oscillates H L g)
    {q : ℕ} (hq : 0 < q) (hqr : (q:ℝ) ≤ Real.sqrt (R H))
    (tag : ZMod q → ℂ) (ht : ∀ x, ‖tag x‖ ≤ 1) :
    (H:ℝ) * Real.exp (-L) < ∑ n ∈ Ioc 0 H, ‖against g n - tag n‖ := by
  let p : Piece H := ⟨0,H,Nat.zero_le H,le_rfl,q,hq,tag,ht⟩
  refine (ho 1 (fun _ => p) (by simpa [p] using hqr)).trans_eq ?_
  exact sum_congr rfl fun n hn => by simp [approxSum,Piece.eval,p,hn]

end ReciprocalSums.Analysis.BilinearSums
