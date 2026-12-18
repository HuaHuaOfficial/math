import DotsG5GermB
import DotsG5SlotsB

/- Uniform integral height and relation between the coefficient rows and actual Taylor derivatives. -/
open Finset Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {U V : ℂ → ℂ} {d : ℕ}

def mon (U V : ℂ → ℂ) {d : ℕ} (i j : Fin d) (z : ℂ) : ℂ :=
  z ^ (3*d - i.val - 2*j.val) * U z ^ i.val * V z ^ j.val

def sumFn (U V : ℂ → ℂ) {d : ℕ} (c : Fin d → Fin d → ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (c i j:ℂ) * z^(3*d-i.val-2*j.val) * U z^i.val * V z^j.val

theorem mon_integral (hU : IntegralSeries U) (hV : IntegralSeries V) (i j : Fin d) :
    IntegralSeries (mon U V i j) :=
  ((integral_zpow _).mul (hU.pow i.val)).mul (hV.pow j.val)

theorem uniform_disk (hU : AnalyticAt ℂ U 0) (hV : AnalyticAt ℂ V 0) :
    ∃ (R : ℝ) (M : ℕ), 0 < R ∧ 1 ≤ (M:ℝ) ∧ R⁻¹ ≤ M ∧
      ∀ z ∈ closedBall (0:ℂ) R, AnalyticAt ℂ U z ∧ AnalyticAt ℂ V z ∧
          ‖z‖ ≤ 1 ∧ ‖U z‖ ≤ M ∧ ‖V z‖ ≤ M := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ U z ∧ AnalyticAt ℂ V z ∧
      ‖z‖ ≤ 1 ∧ ‖U z‖ ≤ ‖U 0‖ + 1 ∧ ‖V z‖ ≤ ‖V 0‖ + 1 := by
    filter_upwards [hU.eventually_analyticAt, hV.eventually_analyticAt,
      Metric.ball_mem_nhds (0:ℂ) one_pos,
      hU.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖U 0‖)),
      hV.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖V 0‖))] with z h1 h2 h3 h4 h5
    exact ⟨h1,h2,(show ‖z‖ < 1 by simpa using h3).le, le_of_lt h4, le_of_lt h5⟩
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  obtain ⟨M,hm⟩ := exists_nat_gt (R⁻¹ + ‖U 0‖ + ‖V 0‖ + 1)
  have hi : 0 < R⁻¹ := inv_pos.mpr hR
  have hu := norm_nonneg (U 0)
  have hv := norm_nonneg (V 0)
  refine ⟨R,M,hR,by linarith,by linarith,?_⟩
  intro z hz
  obtain ⟨h1,h2,h3,h4,h5⟩ := hb hz
  exact ⟨h1,h2,h3,by linarith,by linarith⟩

theorem mon_bound (hU : AnalyticAt ℂ U 0) (hV : AnalyticAt ℂ V 0) (A : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d : ℕ, ∀ n < A*d, ∀ i j : Fin d, ∀ b : ℤ,
      iteratedDeriv n (mon U V i j) 0 = (b:ℂ) * n.factorial → |b| ≤ (K:ℤ)^d := by
  obtain ⟨R,M,hr,hm,hi,hb⟩ := uniform_disk hU hV
  have hm' : 0 < M := by exact_mod_cast (zero_lt_one.trans_le hm)
  refine ⟨M^(A+2),by positivity,?_⟩
  intro d n hn i j b he
  have hd : DifferentiableOn ℂ (mon U V i j) (closedBall (0:ℂ) R) := by
    intro z hz
    obtain ⟨ha,hb',_⟩ := hb z hz
    have h : AnalyticAt ℂ (mon U V i j) z :=
      ((analyticAt_id.pow _).mul (ha.pow _)).mul (hb'.pow _)
    exact h.differentiableAt.differentiableWithinAt
  have hsup : ∀ z ∈ sphere (0:ℂ) R, ‖mon U V i j z‖ ≤ (M:ℝ)^(2*d) := by
    intro z hz
    obtain ⟨_,_,hz1,hu,hv⟩ := hb z (sphere_subset_closedBall hz)
    simp only [mon,norm_mul,norm_pow]
    have hx := pow_le_one₀ (norm_nonneg z) hz1 (n := 3*d-i.val-2*j.val)
    calc
      _ ≤ 1 * (M:ℝ)^i.val * (M:ℝ)^j.val := by
        exact mul_le_mul (mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)
          zero_le_one) (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [one_mul,← pow_add]
        exact pow_le_pow_right₀ hm (by omega)
  have hx := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hd.mono closure_ball_subset_closedBall).diffContOnCl hsup
  rw [he,norm_mul,Complex.norm_intCast,Complex.norm_natCast,div_eq_mul_inv,← inv_pow,
    mul_assoc] at hx
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hout : |(b:ℝ)| ≤ ((M:ℝ)^(A+2))^d := by
    calc
      _ ≤ (M:ℝ)^(2*d) * (R⁻¹)^n := by
        apply le_of_mul_le_mul_left _ hf
        rw [mul_comm (n.factorial:ℝ) (abs (b:ℝ))]
        exact hx
      _ ≤ (M:ℝ)^(2*d) * (M:ℝ)^(A*d) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hi n).trans
          (pow_le_pow_right₀ hm hn.le)) (by positivity)
      _ = _ := by rw [← pow_add,← pow_mul]; congr 1; ring
  exact_mod_cast hout

def bilinearRows {d : ℕ} (c b : Fin d → Fin d → ℤ) : ℤ := ∑ i, ∑ j, c i j * b i j

theorem rows_to_deriv (hU : IntegralSeries U) (hV : IntegralSeries V) (n : ℕ)
    (c b : Fin d → Fin d → ℤ)
    (hb : ∀ i j : Fin d, iteratedDeriv n (mon U V i j) 0 = (b i j:ℂ) * n.factorial) :
    iteratedDeriv n (sumFn U V c) 0 = (bilinearRows c b:ℂ) * n.factorial := by
  let f : Fin d → Fin d → ℂ → ℂ := fun i j z => (c i j:ℂ) * mon U V i j z
  have hf (i j : Fin d) : ContDiffAt ℂ n (f i j) 0 :=
    contDiffAt_const.mul (mon_integral hU hV i j).1.contDiffAt
  have hg (i : Fin d) : ContDiffAt ℂ n (fun z => ∑ j, f i j z) 0 := by
    exact ContDiffAt.sum (s := univ) (f := f i) (fun j _ => hf i j)
  have hs : sumFn U V c = (fun z => ∑ i, ∑ j, f i j z) := by
    funext z
    simp only [sumFn,f,mon,mul_assoc]
  rw [hs,iteratedDeriv_fun_sum (f := fun i z => ∑ j, f i j z) (fun i _ => hg i),
      bilinearRows,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_fun_sum (f := f i) (fun j _ => hf i j),Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [iteratedDeriv_const_mul_field,hb,Int.cast_mul,mul_assoc]

theorem high_order (hU : IntegralSeries U) (hV : IntegralSeries V) (A : ℕ) :
    ∃ H : ℕ, ∀ᶠ d : ℕ in atTop, ∃ c : Fin d → Fin d → ℤ, c ≠ 0 ∧
      (∀ i j, |c i j| ≤ (H:ℤ)) ∧
      (∀ n < A*d, iteratedDeriv n (sumFn U V c) 0 = 0) ∧
      (∀ n : ℕ, iteratedDeriv n (sumFn U V c) 0 ≠ 0 →
        (n.factorial:ℝ) ≤ ‖iteratedDeriv n (sumFn U V c) 0‖) := by
  obtain ⟨K,hk,hb⟩ := mon_bound hU.1 hV.1 A
  obtain ⟨H,hh⟩ := collide A K hk
  refine ⟨H, ?_⟩
  filter_upwards [hh] with d hd
  choose b he using (fun (n : ℕ) (i j : Fin d) => (mon_integral hU hV i j).at_order n)
  obtain ⟨c,hc,hcap,hzero⟩ := hd b (fun n hn i j => hb d n hn i j _ (he n i j))
  have hx (n : ℕ) := rows_to_deriv hU hV n c (b n) (he n)
  refine ⟨c,hc,hcap,?_,?_⟩
  · intro n hn
    have hz : bilinearRows c (b n) = 0 := hzero n hn
    rw [hx,hz,Int.cast_zero,zero_mul]
  · have ha : AnalyticAt ℂ (sumFn U V c) 0 := by
      unfold sumFn
      refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
      refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
      exact ((analyticAt_const.mul (analyticAt_id.pow _)).mul (hU.1.pow _)).mul (hV.1.pow _)
    exact (of_deriv ha (fun n => ⟨_,hx n⟩)).large

#print axioms uniform_disk
#print axioms mon_integral
#print axioms mon_bound
#print axioms rows_to_deriv
#print axioms high_order
#check high_order
end DotsG5Auxiliary
end
