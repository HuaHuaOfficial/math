import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation
import ReciprocalSums.PrimeModels.Product
import ReciprocalSums.PrimeModels.Saving
import ReciprocalSums.AnalyticNumberTheory.SWBridge

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature
namespace ReciprocalSums.FourierEstimates

def u (H : ℕ) := width (2*H)
def z (H : ℕ) := upper (2*H)
def maxLevel (H : ℕ) := z H ^ depth (u H)
def allowance (H : ℕ) := 4*(H:ℝ)/Real.exp (u H)
def truncPrice (N Q q m : ℕ) :=
  (Q:ℝ)*(truncCost Q (2*m+1)*(q:ℝ) + (N:ℝ)*((Q:ℝ)^2/(2:ℝ)^(2*m+1)))

theorem width_mono {M N : ℕ} (hM : 1≤M) (h : M≤N) : width M ≤ width N := by
  have h1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  exact Real.rpow_le_rpow (Real.log_nonneg h1)
    (Real.log_le_log (by linarith) (Nat.cast_le.mpr h)) (by norm_num)

theorem upper_mono {M N : ℕ} (hM : 1≤M) (h : M≤N) : upper M ≤ upper N :=
  Nat.floor_mono (Real.exp_le_exp.mpr (width_mono hM h))

theorem big_u : ∀ᶠ H : ℕ in atTop, 1 ≤ H ∧ budget 0 1 ≤ u H := by
  filter_upwards [eventually_ge_atTop 1, large_width (budget 0 1)] with H h1 h
  exact ⟨h1,h (2*H) (by omega)⟩

theorem level_room {H Q : ℕ} (hQ : 0<Q) (h : Q ≤ z H) : Q ≤ maxLevel H :=
  h.trans (by
    unfold maxLevel
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<z H from hQ.trans_le h) (show 1 ≤ depth (u H) by unfold depth;omega))

theorem price_bound {H N Q q : ℕ}
    (hH : 1 ≤ H) (hu : budget 0 1 ≤ u H) (hN : N ≤ 2*H)
    (hQ : Q ≤ z H) (hq : q ≤ maxLevel H) :
    truncPrice N Q q (order (u H)) ≤ allowance H := by
  have hu1 : 3*((1:ℕ):ℝ)+1 ≤ u H := by unfold budget at hu;norm_num at hu ⊢;linarith
  have hz : (z H:ℝ) ≤ Real.exp (u H) := upper_le _
  have hp : Real.exp (u H ^ 10) ≤ (((2*H:ℕ)):ℝ) :=
    (width_exact (H:=2*H) (by omega)).le
  have a := empirical_budget hu hz hp
  have b := tail_budget hu1 hz
  simp only [pow_one, Nat.zero_add] at a b
  have hd : (Q:ℝ) ≤ z H := by exact_mod_cast hQ
  have ht : truncCost Q (depth (u H)) ≤ truncCost (z H) (depth (u H)) := by
    unfold truncCost
    gcongr
  have hq' : (q:ℝ) ≤ ((z H ^ depth (u H) : ℕ):ℝ) := Nat.cast_le.mpr hq
  have h1 : (Q:ℝ)*truncCost Q (depth (u H))*q*Real.exp (u H) ≤ ((2*H:ℕ):ℝ) := by
    apply le_trans _ a
    have h0 : 0 ≤ truncCost Q (depth (u H)) := by unfold truncCost;positivity
    have h0' : 0 ≤ truncCost (z H) (depth (u H)) := h0.trans ht
    gcongr
  have h2 : (Q:ℝ)*((Q:ℝ)^2/(2:ℝ)^depth (u H))*Real.exp (u H) ≤ 1 := by
    apply le_trans _ b
    gcongr
  have h3 : (N:ℝ) ≤ ((2*H:ℕ):ℝ) := Nat.cast_le.mpr hN
  unfold allowance truncPrice
  rw [le_div_iff₀ (Real.exp_pos _)]
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) N)
  unfold depth at h1 h4
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1 h3
  linarith only [h1,h4,h3]

theorem saving (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, allowance H ≤ H / (Real.log H)^A := by
  filter_upwards [large_width ((10*(A+1)+1).factorial:ℝ),
    ReciprocalSums.CramerModel.log_tends.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with H hu hl hp
  have hlog : 0 < Real.log H := by linarith
  have hb : 4*(Real.log H)^A ≤ Real.exp (u H) := by
    calc
      _ ≤ Real.log H * (Real.log H)^A := by gcongr
      _ = width H ^ (10*(A+1)) := by rw [pow_mul,width_pow hp,pow_succ']
      _ ≤ Real.exp (width H) := power_le_exp _ (hu H le_rfl)
      _ ≤ _ := Real.exp_le_exp.mpr (width_mono hp (show H ≤ 2*H by omega))
  unfold allowance
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) H)]

theorem real_cutoff (Y H : ℕ) (hH : 1 ≤ H) (he : H=⌊Real.sqrt (Y:ℝ)⌋₊) :
    upper H ≤ cutoff Y ∧ cutoff Y ≤ z H := by
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h2 : (H:ℝ) ≤ Real.sqrt Y := by rw [he]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have h3 : Real.sqrt Y ≤ ((2*H:ℕ):ℝ) := by
    have h4 := Nat.lt_floor_add_one (Real.sqrt (Y:ℝ))
    rw [←he] at h4
    push_cast
    linarith
  have h4 : 0 < (H:ℝ) := by linarith
  exact ⟨Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg h1)
      (Real.log_le_log h4 h2) (by norm_num : (0:ℝ) ≤ 1/10))),
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (h1.trans h2))
      (Real.log_le_log (h4.trans_le h2) h3) (by norm_num : (0:ℝ) ≤ 1/10)))⟩

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
