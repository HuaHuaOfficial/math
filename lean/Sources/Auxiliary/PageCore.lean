import PageBC
import Wide
import SW
-- Adapted sections of lixiang90/AnalyticNumberTheory-Lean, Apache 2.0.
namespace AnalyticNumberTheory.RiemannZeta
theorem riemannZeta_sub_one_div_eq_riemannZeta₀ {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) = riemannZeta₀ s := by
  rw [riemannZeta_eq_inv_sub_add hs, one_div]
  ring

/-- The entire completion `riemannZeta₀` of `ζ(s) - 1/(s-1)` is differentiable everywhere. -/
theorem differentiable_riemannZeta₀_bridge : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀
theorem riemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  _root_.riemannZeta_ne_zero_of_one_le_re hs.le

end AnalyticNumberTheory.RiemannZeta
open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions

section
variable {q : ℕ}
theorem norm_char_le_one (χ : DirichletCharacter ℂ q) (a : ZMod q) : ‖χ a‖ ≤ 1 :=
  χ.norm_le_one a

/-- Complex conjugation of a complex Dirichlet character equals its multiplicative inverse. -/
theorem star_char_eq_inv (χ : DirichletCharacter ℂ q) : star χ = χ⁻¹ :=
  MulChar.star_eq_inv χ
theorem conductor_changeLevel_of_isPrimitive [NeZero q] {d : ℕ} (hd : d ∣ q)
    {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    (DirichletCharacter.changeLevel hd ψ).conductor = d := by
  rw [DirichletCharacter.conductor_changeLevel ψ hd, hψ]
def IsReal (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ a : ZMod q, (χ a).im = 0

/-- A Dirichlet character `χ` is a nontrivial quadratic character if `χ ≠ 1` and `χ ^ 2 = 1`. -/
def IsQuadratic (χ : DirichletCharacter ℂ q) : Prop :=
  χ ≠ 1 ∧ χ ^ 2 = 1

/-- A Dirichlet character `χ` is complex (non-real) if `χ ^ 2 ≠ 1`. -/
def IsComplexChar (χ : DirichletCharacter ℂ q) : Prop :=
  χ ^ 2 ≠ 1

/-- `IsReal χ` if and only if `star χ = χ`. -/
theorem isReal_iff_star_eq (χ : DirichletCharacter ℂ q) : IsReal χ ↔ star χ = χ := by
  constructor
  · intro h
    ext1 a
    rw [MulChar.star_apply]
    exact Complex.ext rfl (by simp [h a])
  · intro h a
    have ha : star (χ a) = χ a := by
      have := congr_fun (congr_arg DFunLike.coe h) a
      simpa using this
    have him : -(χ a).im = (χ a).im := by
      have := congr_arg Complex.im ha
      simpa using this
    linarith

/-- `star χ = χ` if and only if `χ ^ 2 = 1`. -/
theorem star_eq_self_iff_sq_eq_one (χ : DirichletCharacter ℂ q) : star χ = χ ↔ χ ^ 2 = 1 := by
  rw [star_char_eq_inv, inv_eq_iff_mul_eq_one, pow_two]

/-- `IsReal χ` if and only if `χ ^ 2 = 1`. -/
theorem isReal_iff_sq_eq_one (χ : DirichletCharacter ℂ q) : IsReal χ ↔ χ ^ 2 = 1 :=
  (isReal_iff_star_eq χ).trans (star_eq_self_iff_sq_eq_one χ)

end
theorem LFunction_changeLevel_eq {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdq χ) s =
      DirichletCharacter.LFunction χ s * ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) :=
  DirichletCharacter.LFunction_changeLevel hdq χ h

theorem LFunction_ne_zero_on_re_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ h hs
private lemma lseries_summable_of_one_lt_re_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s ∧ ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hs_ne0 : s.re ≠ 0 := by linarith
  have hsum_nat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s.re)⁻¹) :=
    Real.summable_nat_rpow_inv.2 hs
  have hls : LSeriesSummable f s := by
    refine Summable.of_norm_bounded hsum_nat fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow hs_ne0]
    · have hpos : (0 : ℝ) < (n : ℝ) ^ s.re :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        inv_eq_one_div]
      exact div_le_div_of_nonneg_right (hf n) hpos.le

  refine ⟨hls, (norm_tsum_le_tsum_norm (show Summable (LSeries.term f s) from hls).norm).trans ?_⟩
  refine le_trans (Summable.tsum_le_tsum ?_ (show Summable (LSeries.term f s) from hls).norm
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)))
    (AnalyticNumberTheory.LargeSieve.tsum_nat_rpow_neg_le _ hs)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term,Real.zero_rpow (by linarith : -s.re ≠ 0)]
  rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
  exact div_le_div_of_nonneg_right (hf n) (by positivity)

theorem norm_inv_LFunction_le_one_add_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
  have hinv : (DirichletCharacter.LFunction χ s)⁻¹ =
      LSeries (fun n : ℕ ↦ χ n * ((μ n : ℤ) : ℂ)) s :=
    inv_eq_of_mul_eq_one_right (by simpa [Pi.mul_def] using hmul)
  rw [hinv]
  refine (lseries_summable_of_one_lt_re_bound (fun n ↦ ?_) hs).2
  rw [norm_mul]
  have h1 : ‖χ n‖ ≤ 1 := norm_char_le_one χ (n : ZMod q)
  have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
theorem norm_LFunction_re_ge_half_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|s.im| + 2) ^ 2 := by

  have hp : 0 < s.re := by linarith
  have hb := OAI.LargePrimeGaps.regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => OAI.LargePrimeGaps.discrepancy_character_bound hχ t) hp
  rw [OAI.LargePrimeGaps.regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  have hn : ‖s‖ ≤ s.re * (|s.im| + 2) * 2 := by
    have ht := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hp] at ht
    nlinarith [abs_nonneg s.im]
  apply (div_le_iff₀ hp).mpr
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq' : 2*((q:ℝ)+1) ≤ q + 48*(q:ℝ)^2 + 2 := by nlinarith
  calc
    _ ≤ s.re * (|s.im| + 2) * 2 * (q+1) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2*((q:ℝ)+1))*(|s.im|+2)*s.re := by ring
    _ ≤ _ := by
      have hi : |s.im|+2 ≤ (|s.im|+2)^2 := by nlinarith [abs_nonneg s.im]
      gcongr
theorem neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ χ n * (Λ n : ℂ)) s ∧
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        LSeries (fun n ↦ χ n * (Λ n : ℂ)) s := by

  refine ⟨DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs, ?_⟩
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm
theorem neg_logDeriv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s ∧
      -deriv riemannZeta s / riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s := by

  exact ⟨ArithmeticFunction.LSeriesSummable_vonMangoldt hs,
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm⟩
noncomputable def zetaOne (s : ℂ) : ℂ :=
  1 + (s - 1) * riemannZeta₀ s

/-- `zetaOne` is differentiable everywhere on `ℂ`. -/
theorem differentiable_zetaOne : Differentiable ℂ zetaOne :=
  (differentiable_const 1).add
    ((differentiable_id.sub_const 1).mul AnalyticNumberTheory.RiemannZeta.differentiable_riemannZeta₀_bridge)

/-- Away from `s = 1`, `zetaOne s = (s - 1) * riemannZeta s`. -/
theorem zetaOne_eq_sub_one_mul {s : ℂ} (hs : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  dsimp only [zetaOne]
  rw [← AnalyticNumberTheory.RiemannZeta.riemannZeta_sub_one_div_eq_riemannZeta₀ hs]
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs']
  ring

/-- Value `zetaOne 1 = 1`. -/
@[simp]
theorem zetaOne_one : zetaOne 1 = 1 := by
  simp [zetaOne]

theorem neg_logDeriv_riemannZeta_real_le :
    ∃ C_zeta : ℝ, 0 < C_zeta ∧ ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta := by
  have hcomp : IsCompact ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hne : ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2).Nonempty :=
    ⟨(1 : ℂ), 1, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hcont_z : Continuous zetaOne := differentiable_zetaOne.continuous
  have hd_z : Differentiable ℂ (deriv zetaOne) := by
    have ha : AnalyticOnNhd ℂ zetaOne Set.univ :=
      differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ
    exact differentiableOn_univ.mp ha.deriv.differentiableOn
  have hne0 : ∀ z ∈ (Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2, zetaOne z ≠ 0 := by
    rintro _ ⟨σ, hσ, rfl⟩
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ1
    · simp
    · have hne1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
      rw [zetaOne_eq_sub_one_mul hne1]
      refine mul_ne_zero (sub_ne_zero.mpr hne1) ?_
      exact AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1)
  obtain ⟨z₁, _, hz₁_min⟩ := hcomp.exists_isMinOn hne hcont_z.norm.continuousOn
  obtain ⟨z₂, _, hz₂_max⟩ := hcomp.exists_isMaxOn hne hd_z.continuous.norm.continuousOn
  have hm_pos : 0 < ‖zetaOne z₁‖ :=
    norm_pos_iff.mpr (hne0 z₁ ‹_›)
  let C_zeta : ℝ := (‖deriv zetaOne z₂‖ + 1) / ‖zetaOne z₁‖
  refine ⟨C_zeta, by positivity, fun σ hσ ↦ ?_⟩
  have hσ1 : 1 < σ := hσ.1
  have hσ_mem : (σ : ℂ) ∈ (Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2 :=
    ⟨σ, ⟨hσ.1.le, hσ.2⟩, rfl⟩
  have hne_s : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hloc : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z ↦ zetaOne z / (z - 1) := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds hne_s] with z hz
    rw [zetaOne_eq_sub_one_mul hz]
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hz']
  have hld_eq : logDeriv riemannZeta (σ : ℂ) = logDeriv (fun z ↦ zetaOne z / (z - 1)) (σ : ℂ) := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hdiv_ld : logDeriv (fun z ↦ zetaOne z / (z - 1)) (σ : ℂ) =
      logDeriv zetaOne (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    let lin : ℂ → ℂ := fun z ↦ z - 1
    have h1 : DifferentiableAt ℂ zetaOne (σ : ℂ) := differentiable_zetaOne _
    have h2 : DifferentiableAt ℂ lin (σ : ℂ) := differentiableAt_id.sub_const 1
    have hld := logDeriv_div (f := zetaOne) (g := lin) (σ : ℂ) (hne0 _ hσ_mem)
      (sub_ne_zero.mpr hne_s) h1 h2
    change logDeriv (zetaOne / lin) (σ : ℂ) = _
    simpa [lin, logDeriv_apply] using hld
  have hneg_ld : -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
      ((σ : ℂ) - 1)⁻¹ - logDeriv zetaOne (σ : ℂ) := by
    rw [show -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) = -logDeriv riemannZeta (σ : ℂ) by
      simp [logDeriv_apply]; ring, hld_eq, hdiv_ld]
    ring
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have hld_norm : ‖logDeriv zetaOne (σ : ℂ)‖ ≤ C_zeta := by
    rw [logDeriv_apply, norm_div]
    have hnum : ‖deriv zetaOne (σ : ℂ)‖ ≤ ‖deriv zetaOne z₂‖ + 1 :=
      le_trans (hz₂_max hσ_mem) (by linarith)
    have hden : ‖zetaOne z₁‖ ≤ ‖zetaOne (σ : ℂ)‖ := hz₁_min hσ_mem
    exact div_le_div₀ (by positivity) hnum hm_pos hden
  have hld_re : -(logDeriv zetaOne (σ : ℂ)).re ≤ C_zeta :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hld_norm)
  rw [hneg_ld, Complex.sub_re, hinv_re]
  linarith

end AnalyticNumberTheory.DirichletLFunctions

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
