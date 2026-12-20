import ReciprocalSums.AnalyticNumberTheory.Centered
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.MeanValues.Cube
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem bounds :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
      ∀ x : ℤ, 1 ≤ x → x ≤ H →
      |F H x| ≤ (Real.log H)^10 ∧ |center H q (F H) x| ≤ (Real.log H)^10 := by
  filter_upwards [F_bound,mean_rapid 0,log_eventually 2] with H hf hm hl
  intro q hq hq4 x h1 h2
  have ha := hf x.toNat (mem_Ioc.mpr ⟨by omega,by omega⟩)
  rw [Int.toNat_of_nonneg (by omega)] at ha
  have hb := hm q hq hq4 (x:ZMod q)
  rw [pow_zero,div_one] at hb
  have ht : 1 ≤ (Real.log H)^9 := one_le_pow₀ (by linarith)
  have hd : (Real.log H)^9 + 1 ≤ (Real.log H)^10 := by
    rw [pow_succ]
    nlinarith
  exact ⟨ha.trans (by linarith), (abs_sub _ _).trans ((add_le_add ha hb).trans hd)⟩

theorem cube_close (s A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
    |cubeAverage s H (F H) - cubeAverage s H (center H q (F H))| ≤ 1 / (Real.log H)^A := by
  letI : Fintype (Vertex s) := @Pi.instFintype (Fin s) (fun _ => Bool)
    (instDecidableEqFin s) (Fin.fintype s) (fun _ => Bool.fintype)
  let k := Fintype.card (Vertex s)
  let b := (A+10*k)+1
  filter_upwards [bounds,mean_rapid b,log_eventually (k:ℝ),log_eventually 2,
    eventually_ge_atTop 1] with H hb hm hk hl hp
  intro q hq hq4
  have ht : 0 < Real.log H := by linarith
  have hc : 0 < ((valid s H).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (valid_nonempty s hp))
  rw [cubeAverage,cubeAverage,←sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  have hi (v : Vertex s) := between_iff z |>.mp (mem_valid.mp hz) v
  have hh (v : Vertex s) := hb q hq hq4 _ (hi v).1 (hi v).2
  unfold cubeProd
  refine (products univ (fun v : Vertex s => F H (eval v z))
    (fun v => center H q (F H) (eval v z)) (one_le_pow₀ (by linarith))
    (by positivity : 0 ≤ 1/(Real.log H)^b) (fun i => (hh i).1)
    (fun i => (hh i).2) ?_).trans ?_
  · intro i
    rw [center,sub_sub_cancel]
    exact hm q hq hq4 _
  · rw [card_univ]
    calc
      _ ≤ Real.log H*(1/(Real.log H)^b)*((Real.log H)^10)^k := by
        change (k:ℝ) * _ * _ ≤ _
        gcongr
      _ = _ := by unfold b; rw [pow_succ (Real.log H) (A+10*k),pow_add, pow_mul];field_simp

end ReciprocalSums.Analysis.InverseTheorem
end
