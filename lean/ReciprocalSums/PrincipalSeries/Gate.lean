import ReciprocalSums.PrincipalSeries.Field
import ReciprocalSums.PrincipalSeries.Combo

/-! The outer circle is fixed before the coefficient height and the degree.
Only the actual leading Taylor coefficient is used. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace ReciprocalSums.Diophantine.Shield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def Echo (U V : ℂ → ℂ) (ζ : ℂ) (a b : ℝ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → b < a*((ζ+q)/(ζ-q)).re →
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ Real.exp (b-a*((ζ+q)/(ζ-q)).re) ∧
      U q/q=U w/w ∧ V q/q^2=V w/w^2

variable {U V p t F : ℂ → ℂ} {ζ z : ℂ} {a b r K ρ : ℝ}
  {k d : ℕ} {c : Fin d → Fin d → ℤ}

theorem bounded {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    ∀ᶠ B : ℝ in atTop, ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hf.continuousOn
  exact (eventually_ge_atTop B).mono (fun _ h _ hz => (hB _ hz).trans h)

theorem inner_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hK : 1 ≤ K)
    (hc : ∀ i j, |c i j| ≤ (d:ℤ))
    (hU : AnalyticOnNhd ℂ U (closedBall 0 ρ)) (hV : AnalyticOnNhd ℂ V (closedBall 0 ρ))
    (hUb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖U z‖ ≤ K) (hVb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖V z‖ ≤ K)
    (h0 : AnalyticAt ℂ F 0) (hf : ∀ x, combo U V c x = x^k * F x) :
    ∀ w, ‖w‖ ≤ ρ → ‖F w‖ ≤ (8*K*K)^d / ρ^k := by
  have he : (fun x => x^k * F x) = combo U V c := funext (fun x => (hf x).symm)
  intro w hw
  refine inside (k := k) hρ h0 ?_ ?_ hw
  · rw [he]
    exact fun x hx => combo_analytic (hU x hx) (hV x hx)
  · intro x hx
    rw [← hf x]
    have hxm : x ∈ closedBall (0:ℂ) ρ := mem_closedBall_zero_iff.mpr hx.le
    have h := cleared_bound (K:=K) (p := fun _ => 1) (t := fun _ => 1)
        (U:=U) (V:=V) hc (hx.le.trans hρ') (by simpa using hK)
        (by simpa using hK) (by simpa using hUb x hxm) (by simpa using hVb x hxm)
    simpa using h

theorem circle (hζ : ‖ζ‖ = 1) (he : Echo U V ζ a b) (hr : 0 < r) (hr' : r < 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hK : 1 ≤ K) (hc : ∀ i j, |c i j| ≤ (d:ℤ))
    (hk : 6*d ≤ k) (hf : ∀ x, combo U V c x = x^k*F x)
    (hsmall : ∀ w, ‖w‖ ≤ ρ → ‖F w‖ ≤ (8*K*K)^d / ρ^k)
    (hz : ‖z‖ = r) (hp : ‖p z‖ ≤ K) (ht : ‖t z‖ ≤ K)
    (hu : ‖p z * U z‖ ≤ K) (hv : ‖t z * V z‖ ≤ K) :
    ‖(p z*t z)^d * combo U V c z‖ *
      Real.exp (k * (shield ζ (a/2) (b/2-Real.log ρ) r z).re) ≤ (K*K*(8*K*K))^d := by
  let s := (shield ζ (a/2) (b/2-Real.log ρ) r z).re
  let X := b - a*(cayley ζ z).re
  have hk0 : 0 ≤ K := zero_le_one.trans hK
  have hX : s ≤ max 0 (-X/2 + Real.log ρ) := by
    have hb := boundary (a:=a/2) (b:=b/2-Real.log ρ) hζ hr' hz
    rw [show -X/2 + Real.log ρ = (a/2)*(cayley ζ z).re - (b/2-Real.log ρ) by unfold X; ring]
    exact hb
  have hb : ‖(p z*t z)^d * combo U V c z‖ ≤ (K*K*(8*K*K))^d := by
    apply (cleared_bound hc (hz.le.trans hr'.le) hp ht hu hv).trans
    apply pow_le_pow_left₀ (by positivity)
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hK hK)
  by_contra! hbad
  have hs : 0 < s := by
    by_contra! hn
    exact hbad.not_ge ((mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hn))).trans hb)
  have hmain : s ≤ -X/2 + Real.log ρ := le_of_not_gt (fun h => (max_lt_iff.mpr ⟨hs,h⟩).not_ge hX)
  have hl := Real.log_nonpos hρ.le hρ'
  have hx : X < 0 := by linarith
  have hxr : X ≤ Real.log ρ := by linarith
  have hnear : b < a*((ζ+z)/(ζ-z)).re := sub_neg.mp hx
  obtain ⟨w,hw,hsize,hU,hV⟩ := he z (hz.trans_lt hr') hnear
  have hwρ : ‖w‖ ≤ ρ := hsize.trans ((Real.exp_le_exp.mpr hxr).trans_eq (Real.exp_log hρ))
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
  have hcore : ‖combo U V c z‖ ≤ Real.exp X^(k-3*d) * ((8*K*K)^d / ρ^k) := by
    rw [transfer (by omega) hzn hw hf hU hV,norm_mul,norm_pow,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · exact pow_le_one₀ (norm_nonneg _) (hz.le.trans hr'.le)
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsize _) (hsmall w hwρ)
        (norm_nonneg _) (by positivity)
  have hout : ‖(p z*t z)^d‖ ≤ (K*K)^d := by
    rw [norm_pow,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hp ht (norm_nonneg _) hk0) _
  apply hbad.not_ge
  rw [norm_mul]
  calc
    _ ≤ ((K*K)^d * (Real.exp X^(k-3*d)*((8*K*K)^d/ρ^k))) * Real.exp (k*s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hout hcore (norm_nonneg _) (by positivity))
        (by positivity)
    _ = (K*K*(8*K*K))^d * ((Real.exp X^(k-3*d)*Real.exp (k*s))/ρ^k) := by
      rw [mul_pow (K*K) (8*K*K)]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (pow_pos hρ k)).mpr (discount hρ hk hx.le hmain))

def Auxiliary (U V : ℂ → ℂ) : Prop :=
  ∀ A : ℕ, ∃ H : ℕ, ∀ᶠ d : ℕ in atTop, ∃ c : Fin d → Fin d → ℤ,
    c ≠ 0 ∧ (∀ i j, |c i j| ≤ (H:ℤ)) ∧
    (∀ n < A*d, iteratedDeriv n (combo U V c) 0 = 0) ∧
    (∀ n : ℕ, iteratedDeriv n (combo U V c) 0 ≠ 0 →
      (n.factorial : ℝ) ≤ ‖iteratedDeriv n (combo U V c) 0‖)

theorem dependence (hU : MeromorphicOn U (ball 0 1)) (hV : MeromorphicOn V (ball 0 1))
    (hU₀ : AnalyticAt ℂ U 0) (hV₀ : AnalyticAt ℂ V 0)
    (hζ : ‖ζ‖ = 1) (ha : 0 < a) (he : Echo U V ζ a b) (haux : Auxiliary U V) :
    ∃ (d : ℕ) (c : Fin d → Fin d → ℤ), c ≠ 0 ∧ ∀ᶠ z in 𝓝 0, combo U V c z = 0 := by
  obtain ⟨q,hq,hqa⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hU₀.eventually_analyticAt.and hV₀.eventually_analyticAt)
  let ρ := min q 1
  have hρ : 0 < ρ := lt_min hq zero_lt_one
  have hρ' : ρ ≤ 1 := min_le_right _ _
  have hsub : closedBall (0:ℂ) ρ ⊆ closedBall 0 q :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hiu : AnalyticOnNhd ℂ U (closedBall 0 ρ) := fun x hx => (hqa (hsub hx)).1
  have hiv : AnalyticOnNhd ℂ V (closedBall 0 ρ) := fun x hx => (hqa (hsub hx)).2
  have ha' : 0 < a/2 := half_pos ha
  obtain ⟨r,hr,hr',hgap⟩ := radius ha' (b/2-Real.log ρ)
  have hrsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr'
  obtain ⟨p,hp0,hp,hpu⟩ := clear_poles (hU.mono_set hrsub) hU₀
  obtain ⟨t,ht0,ht,htv⟩ := clear_poles (hV.mono_set hrsub) hV₀
  have hKall : ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧
      (∀ z ∈ closedBall (0:ℂ) ρ, ‖U z‖ ≤ K) ∧ (∀ z ∈ closedBall (0:ℂ) ρ, ‖V z‖ ≤ K) ∧
      (∀ z ∈ closedBall (0:ℂ) r, ‖p z‖ ≤ K) ∧ (∀ z ∈ closedBall (0:ℂ) r, ‖t z‖ ≤ K) ∧
      (∀ z ∈ closedBall (0:ℂ) r, ‖p z*U z‖ ≤ K) ∧ (∀ z ∈ closedBall (0:ℂ) r, ‖t z*V z‖ ≤ K) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),bounded hiu,bounded hiv,
      bounded (r:=r) (f:=p) (fun x _ => hp x), bounded (r:=r) (f:=t) (fun x _ => ht x),
      bounded hpu,bounded htv] with K hK h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨hK,h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨K,hK,hUb,hVb,hpb,htb,hu,hv⟩ := hKall.exists
  have hkpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨A,hA,hs⟩ := obstruction ha' (show 0 < K*K*(8*K*K) by positivity)
  obtain ⟨H,hH⟩ := haux A
  obtain ⟨d,⟨hd,hHd⟩,c,hc,hcoef,hvan,hint⟩ :=
    (((eventually_ge_atTop (1:ℕ)).and (eventually_ge_atTop H)).and hH).exists
  refine ⟨d,c,hc,?_⟩
  by_contra hne
  have hcd : ∀ i j, |c i j| ≤ (d:ℤ) :=
    fun i j => (hcoef i j).trans (by exact_mod_cast hHd)
  obtain ⟨k,F,hk,hF,hF0,hf⟩ := first_coeff (combo_analytic hU₀ hV₀) hvan hint hne
  have hk6 := (Nat.mul_le_mul_right d hA).trans hk
  have hsmall := inner_bound hρ hρ' hK hcd hiu hiv hUb hVb hF hf
  let G := fun z => (p z*t z)^d * F z
  have hG0 : 1 ≤ ‖G 0‖ := by simpa [G,hp0,ht0] using hF0
  have hG : AnalyticOnNhd ℂ G (closedBall 0 r) := by
    have hGa : AnalyticAt ℂ G 0 := (((hp 0).mul (ht 0)).pow d).mul hF
    refine strip (k:=k) hGa ?_
    have heq : (fun x => x^k*G x) = fun x => (p x*t x)^d*combo U V c x := by
      funext x
      rw [hf]
      unfold G
      ring
    rw [heq]
    exact fun x hx => cleared_analytic (hp x) (ht x) (hpu x hx) (htv x hx)
  apply (hs d k hd hk).not_ge
  refine barrier hζ hr hr' hgap hG hG0 ?_
  intro z hz
  have hzm : z ∈ closedBall (0:ℂ) r := mem_closedBall_zero_iff.mpr hz.le
  rw [show z^k * G z = (p z*t z)^d * combo U V c z by rw [hf]; unfold G; ring]
  exact circle hζ he hr hr' hρ hρ' hK hcd hk6 hf hsmall hz
    (hpb z hzm) (htb z hzm) (hu z hzm) (hv z hzm)

end ReciprocalSums.Diophantine.Shield
end
