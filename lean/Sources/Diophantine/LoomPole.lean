import Mathlib

/-! Pole removal on a compact disk and exact division by the actual order.
The same finite product is used for every degree and every coefficient array. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace DotsShield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

theorem clear_poles {U : ℂ → ℂ} {r : ℝ}
    (hU : MeromorphicOn U (closedBall 0 r)) (h0 : AnalyticAt ℂ U 0) :
    ∃ p : ℂ → ℂ, p 0 = 1 ∧ (∀ z, AnalyticAt ℂ p z) ∧
      AnalyticOnNhd ℂ (fun z => p z * U z) (closedBall 0 r) := by
  classical
  have hf : ((closedBall 0 r) \ {x | AnalyticAt ℂ U x}).Finite :=
    (isCompact_closedBall (0:ℂ) r).finite_sdiff_of_mem_codiscreteWithin
      (MeromorphicOn.eventually_codiscreteWithin_analyticAt U hU)
  let S := hf.toFinset
  have hspec (x : ℂ) : x ∈ S ↔ x ∈ closedBall 0 r ∧ ¬AnalyticAt ℂ U x :=
    hf.mem_toFinset
  have hmer : ∀ x ∈ S, ∃ n : ℕ, AnalyticAt ℂ (fun z => (z-x)^n * U z) x := by
    intro x hx
    obtain ⟨n, hn⟩ := hU x ((hspec x).mp hx).1
    exact ⟨n, by simpa only [smul_eq_mul] using hn⟩
  choose! k hk using hmer
  let t : ℂ → ℂ → ℂ := fun x z => (z-x)^(k x) / (-x)^(k x)
  have ht (x z : ℂ) : AnalyticAt ℂ (t x) z := by
    unfold t
    fun_prop
  let p := fun z : ℂ => ∏ x ∈ S, t x z
  have hp (z : ℂ) : AnalyticAt ℂ p z :=
    S.analyticAt_fun_prod (f := t) (fun x _ => ht x z)
  refine ⟨p, ?_, hp, ?_⟩
  · apply Finset.prod_eq_one
    intro x hx
    have hx0 : x ≠ 0 := fun e => ((hspec x).mp hx).2 (e.symm ▸ h0)
    simp only [t,zero_sub]
    exact div_self (pow_ne_zero _ (neg_ne_zero.mpr hx0))
  · intro x hx
    by_cases h : AnalyticAt ℂ U x
    · exact (hp x).mul h
    have hS := (hspec x).mpr ⟨hx,h⟩
    have he : (fun z => p z * U z) =
        fun z => (∏ y ∈ S.erase x, t y z) * (((z-x)^(k x)*U z) / (-x)^(k x)) := by
      funext z
      dsimp only [p]
      rw [← Finset.prod_erase_mul _ _ hS]
      unfold t
      ring
    rw [he]
    exact ((S.erase x).analyticAt_fun_prod (f := t) (fun y _ => ht y x)).mul
      ((hk x hS).div_const)

theorem max_disk {F : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ F (closedBall 0 r))
    (hc : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ C := by
  have hd : DifferentiableOn ℂ F (closedBall 0 r) :=
    fun x hx => (ha x hx).differentiableAt.differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (c := 0) (R := r) Set.Subset.rfl) ?_ ?_
  · intro w hw
    apply hc
    simpa only [mem_sphere_iff_norm,sub_zero] using frontier_ball_subset_sphere hw
  · rw [closure_ball _ hr.ne']
    exact mem_closedBall_zero_iff.mpr hz

theorem strip {F : ℂ → ℂ} {r : ℝ} {k : ℕ}
    (h0 : AnalyticAt ℂ F 0)
    (ha : AnalyticOnNhd ℂ (fun z => z^k * F z) (closedBall 0 r)) :
    AnalyticOnNhd ℂ F (closedBall 0 r) := by
  intro x hx
  rcases eq_or_ne x 0 with e|e
  · exact e.symm ▸ h0
  have hq : AnalyticAt ℂ (fun z : ℂ => z ^ k) x := by fun_prop
  refine ((ha x hx).div hq (pow_ne_zero _ e)).congr ?_
  filter_upwards [eventually_ne_nhds e] with z hz
  exact mul_div_cancel_left₀ _ (pow_ne_zero k hz)

theorem first_coeff {f : ℂ → ℂ} {m : ℕ} (ha : AnalyticAt ℂ f 0)
    (hz : ∀ i < m, iteratedDeriv i f 0 = 0)
    (hint : ∀ i : ℕ, iteratedDeriv i f 0 ≠ 0 → (i.factorial : ℝ) ≤ ‖iteratedDeriv i f 0‖)
    (hne : ¬∀ᶠ z in 𝓝 0, f z = 0) :
    ∃ (k : ℕ) (F : ℂ → ℂ), m ≤ k ∧ AnalyticAt ℂ F 0 ∧ 1 ≤ ‖F 0‖ ∧
      ∀ z, f z = z^k * F z := by
  let k := analyticOrderNatAt f 0
  have horder : analyticOrderAt f 0 = k :=
    (Nat.cast_analyticOrderNatAt (mt analyticOrderAt_eq_top.mp hne)).symm
  obtain ⟨hsmall,hbig⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp horder
  obtain ⟨G,hG,hfg⟩ := ha.exists_eq_sum_add_pow_mul (k+1)
  let c := iteratedDeriv k f 0 / (k.factorial : ℂ)
  refine ⟨k, fun z => c + z * G z, le_of_not_gt (fun h => hbig (hz k h)), ?_, ?_, ?_⟩
  · fun_prop
  · simp only [c,zero_mul,add_zero,norm_div,Complex.norm_natCast]
    exact (one_le_div (by positivity)).mpr (hint k hbig)
  · intro z
    have hs : ∑ i ∈ Finset.range k, (z^i / (i.factorial : ℂ)) • iteratedDeriv i f 0 = 0 := by
      exact Finset.sum_eq_zero (fun i hi => by rw [hsmall i (Finset.mem_range.mp hi),smul_zero])
    rw [hfg z,Finset.sum_range_succ,hs,zero_add,smul_eq_mul,smul_eq_mul,pow_succ]
    unfold c
    ring

theorem inside {F : ℂ → ℂ} {k : ℕ} {ρ C : ℝ} (hρ : 0 < ρ) (h0 : AnalyticAt ℂ F 0)
    (ha : AnalyticOnNhd ℂ (fun z => z^k * F z) (closedBall 0 ρ))
    (hc : ∀ z : ℂ, ‖z‖ = ρ → ‖z^k * F z‖ ≤ C) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖F w‖ ≤ C / ρ^k := by
  refine max_disk hρ (strip h0 ha) ?_ hw
  intro z hz
  rw [le_div_iff₀ (pow_pos hρ k)]
  simpa only [norm_mul,norm_pow,hz,mul_comm] using hc z hz

#print axioms clear_poles
#print axioms first_coeff
#print axioms inside
end DotsShield
end