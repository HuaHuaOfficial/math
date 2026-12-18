import PageAux
-- Adapted from lixiang90/AnalyticNumberTheory-Lean.
open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions
private lemma landau_LFunction_center_sub_two_zeros_le {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    {ρ₁ ρ₂ : ℂ} (hρ₁_mem : ρ₁ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ))
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ))
    (hρ₁ : DirichletCharacter.LFunction ψ ρ₁ = 0)
    (hρ₂ : (ρ₂ ≠ ρ₁ ∧ DirichletCharacter.LFunction ψ ρ₂ = 0) ∨
      (ρ₂ = ρ₁ ∧ deriv (DirichletCharacter.LFunction ψ) ρ₁ = 0)) :
    -(logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ))) -
        (((((1 + η : ℝ) : ℂ) - ρ₁)⁻¹).re) - (((((1 + η : ℝ) : ℂ) - ρ₂)⁻¹).re) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ)
  let M : ℝ := 408 * ((q : ℝ) * (|(0 : ℝ)| + 2)) ^ 2 / η
  let g : ℂ → ℂ := dslope (DirichletCharacter.LFunction ψ) ρ₁
  have hf_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
    DirichletCharacter.differentiable_LFunction hψ
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ ρ₁))).mpr
      hf_diff.differentiableOn
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hρ₁_re_lt : ρ₁.re < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one ψ hle (Or.inl hψ) hρ₁
  have hne_z₀ : z₀ ≠ ρ₁ := fun h ↦ by
    have : z₀.re = ρ₁.re := congr_arg Complex.re h
    rw [hz₀_re] at this
    linarith
  have hg_val : ∀ w : ℂ, w ≠ ρ₁ → g w = (w - ρ₁)⁻¹ * DirichletCharacter.LFunction ψ w := by
    intro w hw
    dsimp only [g]
    rw [dslope_of_ne _ hw, slope_def_module, hρ₁, sub_zero, smul_eq_mul]
  have hgz₀_ne : g z₀ ≠ 0 := by
    rw [hg_val z₀ hne_z₀]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne_z₀)) hz₀_ne
  have hg_sphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖g w / g z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hdist1 : ‖z₀ - ρ₁‖ ≤ 1 / 4 := by
      have h := hρ₁_mem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h
      exact h
    have hdist2 : 1 / 4 ≤ ‖w - ρ₁‖ := by
      have htri : ‖w - z₀‖ ≤ ‖w - ρ₁‖ + ‖z₀ - ρ₁‖ := by
        calc
          ‖w - z₀‖ = ‖(w - ρ₁) - (z₀ - ρ₁)‖ := by ring_nf
          _ ≤ ‖w - ρ₁‖ + ‖z₀ - ρ₁‖ := norm_sub_le _ _
      linarith
    have hw_ne : w ≠ ρ₁ := fun h ↦ by
      rw [h, sub_self, norm_zero] at hdist2
      linarith
    have hfac : ‖(z₀ - ρ₁) / (w - ρ₁)‖ ≤ 1 := by
      rw [norm_div, div_le_one (by linarith)]
      exact hdist1.trans hdist2
    have hratio : g w / g z₀ = ((z₀ - ρ₁) / (w - ρ₁)) *
        (DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀) := by
      rw [hg_val w hw_ne, hg_val z₀ hne_z₀]
      have h1 : w - ρ₁ ≠ 0 := sub_ne_zero.mpr hw_ne
      have h2 : z₀ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne_z₀
      field_simp [h1, h2, hz₀_ne]
    rw [hratio, norm_mul]
    have hw0 : w ∈ Metric.sphere (((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) (1 / 2 : ℝ) := by
      simpa [z₀] using hw
    have hLsph := landau_LFunction_sphere_bound hψ hη_pos hη_le 0 w hw0
    have hLsph' : ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖ ≤ M := by
      simpa [z₀, M] using hLsph
    calc
      ‖(z₀ - ρ₁) / (w - ρ₁)‖ * ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖
        ≤ 1 * M := mul_le_mul hfac hLsph' (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hg_zero₂ : g ρ₂ = 0 := by
    rcases hρ₂ with ⟨hne, hz⟩ | ⟨rfl, hd⟩
    · rw [hg_val ρ₂ hne, hz, mul_zero]
    · dsimp only [g]
      rw [dslope_same, hd]
  have hρ₂_mem' : ρ₂ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ₂_mem using 2
    norm_num
  have hlandau_g :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := g) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((hg_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hgz₀_ne hg_sphere
      (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        have hw_gt : 1 < w.re := by linarith
        have hw_ne : w ≠ ρ₁ := fun h ↦ by
          have : w.re = ρ₁.re := congr_arg Complex.re h
          linarith
        rw [hg_val w hw_ne] at hw_zero
        have hLw := (mul_eq_zero.mp hw_zero).resolve_left (inv_ne_zero (sub_ne_zero.mpr hw_ne))
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hLw)
      hρ₂_mem' hg_zero₂
  have hloc : DirichletCharacter.LFunction ψ =ᶠ[𝓝 z₀] fun w ↦ (w - ρ₁) * g w := by
    filter_upwards with w
    by_cases hw : w = ρ₁
    · subst hw
      simp [hρ₁]
    · rw [hg_val w hw]
      have hne : w - ρ₁ ≠ 0 := sub_ne_zero.mpr hw
      field_simp [hne]
  have hld_f : logDeriv (DirichletCharacter.LFunction ψ) z₀ = (z₀ - ρ₁)⁻¹ + logDeriv g z₀ := by
    let lin : ℂ → ℂ := fun w ↦ w - ρ₁
    have hloc' : DirichletCharacter.LFunction ψ =ᶠ[𝓝 z₀] (lin * g) := hloc
    have h1 : logDeriv (DirichletCharacter.LFunction ψ) z₀ = logDeriv (lin * g) z₀ := by
      simp only [logDeriv_apply, hloc'.deriv_eq, hloc'.eq_of_nhds]
    have hlin : DifferentiableAt ℂ lin z₀ := differentiableAt_id.sub_const ρ₁
    rw [h1, logDeriv_mul (f := lin) (g := g) z₀ (sub_ne_zero.mpr hne_z₀) hgz₀_ne hlin (hg_diff z₀)]
    simp [lin, logDeriv_apply]
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|(0 : ℝ)| + 2)) ^ 2 / η = (408 / η) * (2 * (q : ℝ)) ^ 2 by
      simp; ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  rw [hld_f, Complex.add_re, neg_add]
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ))) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau_g
  dsimp only [z₀] at hlandau_g ⊢
  linarith [hlandau_g]

private lemma landau_zetaOne_center_exists :
    ∃ C_z1 : ℝ, 1 ≤ C_z1 ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
  obtain ⟨C, hC_pos, hbd⟩ := norm_zetaOne_re_ge_half_le
  let C_z1 : ℝ := max 1 (32 * C)
  refine ⟨C_z1, le_max_left _ _, fun {η} hη_pos hη_le T ↦ ?_⟩
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hz₀_1_lt : 1 < z₀.re := by rw [hz₀_re]; linarith
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ by simp [h] at hz₀_1_lt
  have hzeta_ne : riemannZeta z₀ ≠ 0 :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hz₀_1_lt
  have hz₀_ne0 : zetaOne z₀ ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1) hzeta_ne
  have hinv_z₀ : ‖(zetaOne z₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1, mul_inv, norm_mul]
    have hsub_ge : η ≤ ‖z₀ - 1‖ := by
      calc
        η = |(z₀ - 1).re| := by simp [hz₀_re, abs_of_pos hη_pos]
        _ ≤ ‖z₀ - 1‖ := Complex.abs_re_le_norm (z₀ - 1)
    have h1 : ‖(z₀ - 1)⁻¹‖ ≤ 1 / η := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hη_pos hsub_ge
    have hzeta_inv : ‖(riemannZeta z₀)⁻¹‖ ≤ 1 + 1 / η := by
      have hz_eq := LFunction_one_eq_mul_riemannZeta (q := 1) hz₀_ne1
      simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul] at hz_eq
      rw [← hz_eq]
      simpa [hz₀_re] using norm_inv_LFunction_le_one_add_inv (1 : DirichletCharacter ℂ 1) hz₀_1_lt
    have h2 : 1 + 1 / η ≤ 2 / η := by
      have : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
      rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
      linarith
    calc
      ‖(z₀ - 1)⁻¹‖ * ‖(riemannZeta z₀)⁻¹‖ ≤ (1 / η) * (2 / η) :=
        mul_le_mul h1 (hzeta_inv.trans h2) (norm_nonneg _) (by positivity)
      _ = 2 / η ^ 2 := by ring
  let M : ℝ := C_z1 / η ^ 2 * (|T| + 3) ^ 2
  have hsphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖zetaOne w / zetaOne z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_re_lo : 1 / 2 ≤ w.re := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).2]
    have hw_im : |w.im| + 3 ≤ 4 * (|T| + 3) := by
      have him : |w.im - z₀.im| ≤ 1 / 2 := by
        calc
          |w.im - z₀.im| = |(w - z₀).im| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ = 1 / 2 := hw
      have hw_abs : |w.im| ≤ |T| + 1 / 2 := by
        rw [hz₀_im] at him
        have h1 := (abs_le.mp him).1
        have h2 := (abs_le.mp him).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le T, le_abs_self T]
      linarith [abs_nonneg T]
    have hzw : ‖zetaOne w‖ ≤ C * (4 * (|T| + 3)) ^ 2 := by
      refine (hbd w hw_re_lo hw_re_hi).trans ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im)
        hC_pos.le
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖zetaOne w‖ * ‖(zetaOne z₀)⁻¹‖
        ≤ (C * (4 * (|T| + 3)) ^ 2) * (2 / η ^ 2) :=
          mul_le_mul hzw hinv_z₀ (norm_nonneg _) (by positivity)
      _ = (32 * C) / η ^ 2 * (|T| + 3) ^ 2 := by ring
      _ ≤ M := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
            (sq_nonneg η)) (sq_nonneg _)
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le
      (f := zetaOne) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne0 hsphere (fun ρ _ hρ_zero ↦ by
        by_contra hlt
        push Not at hlt
        have hρ_gt : 1 < ρ.re := hz₀_1_lt.trans hlt
        have hρ_ne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_gt
        have hζ_ne := AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hρ_gt
        rw [zetaOne_eq_sub_one_mul hρ_ne1] at hρ_zero
        exact hζ_ne ((mul_eq_zero.mp hρ_zero).resolve_left (sub_ne_zero.mpr hρ_ne1)))
  have hlogM : Real.log M = Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3) := by
    dsimp only [M]
    have hpos1 : 0 < C_z1 / η ^ 2 := by positivity
    have hpos2 : 0 < |T| + 3 := by linarith [abs_nonneg T]
    rw [Real.log_mul hpos1.ne' (pow_ne_zero 2 hpos2.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M = 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau
  exact hlandau

private lemma landau_zetaOne_center_sub_zero_exists :
    ∃ C_z1 : ℝ, 1 ≤ C_z1 ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ, ∀ {ρ : ℂ},
      ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (T : ℂ) * I) (1 / 4 : ℝ) →
      zetaOne ρ = 0 →
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) -
          (((((1 + η : ℝ) : ℂ) + (T : ℂ) * I - ρ)⁻¹).re) := by
  obtain ⟨C, hC_pos, hbd⟩ := norm_zetaOne_re_ge_half_le
  let C_z1 : ℝ := max 1 (32 * C)
  refine ⟨C_z1, le_max_left _ _, fun {η} hη_pos hη_le T {ρ} hρ_mem hρ_zero ↦ ?_⟩
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hz₀_1_lt : 1 < z₀.re := by rw [hz₀_re]; linarith
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ by simp [h] at hz₀_1_lt
  have hz₀_ne0 : zetaOne z₀ ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1)
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hz₀_1_lt)
  have hinv_z₀ : ‖(zetaOne z₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1, mul_inv, norm_mul]
    have hsub_ge : η ≤ ‖z₀ - 1‖ := by
      calc
        η = |(z₀ - 1).re| := by simp [hz₀_re, abs_of_pos hη_pos]
        _ ≤ ‖z₀ - 1‖ := Complex.abs_re_le_norm (z₀ - 1)
    have h1 : ‖(z₀ - 1)⁻¹‖ ≤ 1 / η := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hη_pos hsub_ge
    have hzeta_inv : ‖(riemannZeta z₀)⁻¹‖ ≤ 1 + 1 / η := by
      have hz_eq := LFunction_one_eq_mul_riemannZeta (q := 1) hz₀_ne1
      simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul] at hz_eq
      rw [← hz_eq]
      simpa [hz₀_re] using norm_inv_LFunction_le_one_add_inv (1 : DirichletCharacter ℂ 1) hz₀_1_lt
    have h2 : 1 + 1 / η ≤ 2 / η := by
      have : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
      rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
      linarith
    calc
      ‖(z₀ - 1)⁻¹‖ * ‖(riemannZeta z₀)⁻¹‖ ≤ (1 / η) * (2 / η) :=
        mul_le_mul h1 (hzeta_inv.trans h2) (norm_nonneg _) (by positivity)
      _ = 2 / η ^ 2 := by ring
  let M : ℝ := C_z1 / η ^ 2 * (|T| + 3) ^ 2
  have hsphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖zetaOne w / zetaOne z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_re_lo : 1 / 2 ≤ w.re := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).2]
    have hw_im : |w.im| + 3 ≤ 4 * (|T| + 3) := by
      have him : |w.im - z₀.im| ≤ 1 / 2 := by
        calc
          |w.im - z₀.im| = |(w - z₀).im| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ = 1 / 2 := hw
      have hw_abs : |w.im| ≤ |T| + 1 / 2 := by
        rw [hz₀_im] at him
        have h1 := (abs_le.mp him).1
        have h2 := (abs_le.mp him).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le T, le_abs_self T]
      linarith [abs_nonneg T]
    have hzw : ‖zetaOne w‖ ≤ C * (4 * (|T| + 3)) ^ 2 := by
      refine (hbd w hw_re_lo hw_re_hi).trans ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im)
        hC_pos.le
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖zetaOne w‖ * ‖(zetaOne z₀)⁻¹‖
        ≤ (C * (4 * (|T| + 3)) ^ 2) * (2 / η ^ 2) :=
          mul_le_mul hzw hinv_z₀ (norm_nonneg _) (by positivity)
      _ = (32 * C) / η ^ 2 * (|T| + 3) ^ 2 := by ring
      _ ≤ M := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
            (sq_nonneg η)) (sq_nonneg _)
  have hρ_mem' : ρ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ_mem using 2
    norm_num
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := zetaOne) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne0 hsphere (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        have hw_gt : 1 < w.re := hz₀_1_lt.trans hlt
        have hw_ne1 : w ≠ 1 := fun h ↦ by simp [h] at hw_gt
        have hζ_ne := AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hw_gt
        rw [zetaOne_eq_sub_one_mul hw_ne1] at hw_zero
        exact hζ_ne ((mul_eq_zero.mp hw_zero).resolve_left (sub_ne_zero.mpr hw_ne1)))
      hρ_mem' hρ_zero
  have hlogM : Real.log M = Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3) := by
    dsimp only [M]
    have hpos1 : 0 < C_z1 / η ^ 2 := by positivity
    have hpos2 : 0 < |T| + 3 := by linarith [abs_nonneg T]
    rw [Real.log_mul hpos1.ne' (pow_ne_zero 2 hpos2.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M = 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau
  exact hlandau

private lemma logDeriv_riemannZeta_eq_zetaOne {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv zetaOne s - (s - 1)⁻¹ := by
  have hloc : riemannZeta =ᶠ[𝓝 s] fun z ↦ zetaOne z / (z - 1) := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds hs] with z hz'
    rw [zetaOne_eq_sub_one_mul hz']
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz'
    field_simp [hz1]
  let lin : ℂ → ℂ := fun z ↦ z - 1
  have hloc' : riemannZeta =ᶠ[𝓝 s] (zetaOne / lin) := hloc
  have hld_eq : logDeriv riemannZeta s = logDeriv (zetaOne / lin) s := by
    simp only [logDeriv_apply, hloc'.deriv_eq, hloc'.eq_of_nhds]
  have hz1_ne : zetaOne s ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hs]
    exact mul_ne_zero (sub_ne_zero.mpr hs) hz
  have hlin : DifferentiableAt ℂ lin s := differentiableAt_id.sub_const 1
  rw [hld_eq, logDeriv_div (f := zetaOne) (g := lin) s hz1_ne (sub_ne_zero.mpr hs)
    (differentiable_zetaOne s) hlin]
  simp [lin, logDeriv_apply]

private lemma re_inv_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I)⁻¹.re = a / (a ^ 2 + b ^ 2) := by
  have h := Complex.inv_re ((a : ℂ) + (b : ℂ) * I)
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * I) = a ^ 2 + b ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hns] at h
  simpa using h

private lemma zeta_zeroFreeRegion_contradiction
    {C_zeta C_max δ K_const c₀ L η σ₀ β : ℝ}
    (hK_def : K_const = (3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2)
    (hc₀_def : c₀ = δ / 16) (hη_def : η = δ / L) (hσ₀_def : σ₀ = 1 + η)
    (hC_zeta : 0 < C_zeta) (_hC_max : 1 ≤ C_max)
    (hL_ge : Real.log 2 ≤ L) (hδ_pos : 0 < δ)
    (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((Real.sqrt C_max + 1) / δ) ≤ 1 / 640 * Real.log 2)
    (hβ_lt1 : β < 1) (hβ_ge : 1 - c₀ / L ≤ β)
    (h_rearrange : 4 / (σ₀ - β) ≤ 3 / η + 3 * C_zeta + 4 / (17 * η) + 1 / (65 * η) +
      80 * Real.log ((Real.sqrt C_max + 1) / δ) + 160 * L + 64 * Real.log 2 + 16 * Real.log 4) :
    False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos hδ_pos hL_pos
  have hη_inv : L / δ = 1 / η := by rw [hη_def, one_div_div]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_part1 : 3 * C_zeta + 160 * L + 64 * Real.log 2 + 16 * Real.log 4 ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hlog2_le_4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hle0 : 3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4 ≤
        3 * C_zeta + 80 * (Real.log 4 + 1) := by linarith
    have hpos : 0 ≤ 3 * C_zeta + 80 * (Real.log 4 + 1) := by positivity
    have h2 : 3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4 ≤
        (3 * C_zeta + 80 * (Real.log 4 + 1)) * (L / Real.log 2) :=
      hle0.trans (le_mul_of_one_le_right hpos h1)
    calc
      3 * C_zeta + 160 * L + 64 * Real.log 2 + 16 * Real.log 4
        = (3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4) + 160 * L := by ring
      _ ≤ (3 * C_zeta + 80 * (Real.log 4 + 1)) * (L / Real.log 2) + 160 * L :=
            add_le_add h2 le_rfl
      _ = ((3 * C_zeta + 80 * (Real.log 4 + 1) + 160 * Real.log 2) / Real.log 2) * L := by
            field_simp [hlog2.ne']
      _ ≤ ((3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
            exact div_le_div_of_nonneg_right (by linarith) hlog2.le
      _ = K_const * L := by rw [← hK_def]
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 80 * Real.log ((Real.sqrt C_max + 1) / δ) ≤ (1 / 8) / η := by
    have hmul : 80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ)) ≤ 1 / 8 * L := by
      calc
        80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ)) ≤ 80 * (1 / 640 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 8 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      80 * Real.log ((Real.sqrt C_max + 1) / δ)
        = (80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (15 / 4) / η := by
    have hcoeff : 3 / η + 4 / (17 * η) + 1 / (65 * η) + (1 / 8) / η + (1 / 8) / η ≤ (15 / 4) / η := by
      have hnum : (3 : ℝ) + 4 / 17 + 1 / 65 + 1 / 8 + 1 / 8 ≤ 15 / 4 := by norm_num
      have heq1 : 3 / η + 4 / (17 * η) + 1 / (65 * η) + (1 / 8) / η + (1 / 8) / η =
          (3 + 4 / 17 + 1 / 65 + 1 / 8 + 1 / 8) / η := by ring
      rw [heq1]
      exact div_le_div_of_nonneg_right hnum hη_pos.le
    linarith [h_rearrange, h_part1, h_part1_mul, h_part2_mul, hcoeff]
  have hσ_sub : (16 / 15) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by rw [hσ₀_def]; linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    calc
      (16 / 15) * η = (4 / 15) * (4 * η) := by ring
      _ ≤ (4 / 15) * ((15 / 4) * (σ₀ - β)) := mul_le_mul_of_nonneg_left h_upper (by norm_num)
      _ = σ₀ - β := by ring
  have hβ_le : β ≤ 1 - η / 15 := by rw [hσ₀_def] at hσ_sub; linarith [hσ_sub]
  have hc₀_lt : c₀ / L < η / 15 := by
    rw [hc₀_def, hη_def, div_right_comm]
    exact div_lt_div_of_pos_left (div_pos hδ_pos hL_pos) (by norm_num) (by norm_num)
  linarith [hβ_le, hc₀_lt, hβ_ge]

/-- Classical de la Vallée Poussin zero-free region for `riemannZeta`:
there exists `c₀ > 0` such that `riemannZeta s ≠ 0` whenever `s ≠ 1` and
`1 - c₀ / Real.log (|Im s| + 2) ≤ Re s`. -/
theorem zeta_zeroFreeRegion :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℂ, s ≠ 1 → 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  obtain ⟨C_z1, hC_z1, hz1_bd⟩ := landau_zetaOne_center_exists
  obtain ⟨C_z2, hC_z2, hz2_bd⟩ := landau_zetaOne_center_sub_zero_exists
  let C_max : ℝ := max C_z1 C_z2
  have hC_max : 1 ≤ C_max := le_trans hC_z1 (le_max_left _ _)
  have hcont_z1 : Continuous zetaOne := differentiable_zetaOne.continuous
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp (hcont_z1.continuousAt (x := (1 : ℂ)))
    (1 / 2) (by norm_num)
  let r₁ : ℝ := min r₀ (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by norm_num)
  have hnear1 : ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < r₁ → riemannZeta s ≠ 0 := by
    intro s hs1 hsdist hzero
    have hnorm_half : 1 / 2 ≤ ‖zetaOne s‖ := by
      have hlt : dist (zetaOne s) (zetaOne 1) < 1 / 2 := hr₀ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hsdist (min_le_left _ _))
      rw [zetaOne_one, dist_eq_norm] at hlt
      have hrev := norm_sub_norm_le 1 (zetaOne s)
      rw [norm_one, norm_sub_rev] at hrev
      linarith
    rw [zetaOne_eq_sub_one_mul hs1, hzero, mul_zero, norm_zero] at hnorm_half
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2
  have hK_nn : 0 ≤ K_const := by positivity
  let a_bound : ℝ := min (r₁ * Real.log 2 / 8) (Real.log 2 / 8)
  have ha_pos : 0 < a_bound := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    exists_small_delta a_bound (Real.sqrt C_max + 1) K_const (1 / 640 * Real.log 2)
      ha_pos (by positivity) hK_nn (by positivity)
  let c₀ : ℝ := δ / 16
  refine ⟨c₀, by positivity, fun ρ hρ1 hρ_re hρ_zero ↦ ?_⟩
  by_cases hre1 : 1 ≤ ρ.re
  · exact AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_le_re_bridge hre1 hρ_zero
  push Not at hre1
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  let L : ℝ := Real.log (|t| + 2)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hδ_le_eighth : δ ≤ Real.log 2 / 8 := hδ_le_a.trans (min_le_right _ _)
  have hδ_le_r₁ : δ ≤ r₁ * Real.log 2 / 8 := hδ_le_a.trans (min_le_left _ _)
  have hη_le_eighth : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  have hη_le_r₁ : η ≤ r₁ / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith [hr₁_pos]
  have h_one_sub_β : 1 - β ≤ c₀ / L := by linarith
  have hc₀_lt_r1 : c₀ / L < r₁ / 2 := by
    dsimp only [c₀]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hr₁_pos]
  have ht_ge : r₁ / 2 ≤ |t| := by
    by_contra hlt
    push Not at hlt
    have hdist : ‖ρ - 1‖ < r₁ := by
      calc
        ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (1 - β) + |t| := by
            simp [β, t, abs_of_neg (by linarith : β - 1 < 0)]
        _ < r₁ / 2 + r₁ / 2 := add_lt_add (lt_of_le_of_lt h_one_sub_β hc₀_lt_r1) hlt
        _ = r₁ := by ring
    exact hnear1 ρ hρ1 hdist hρ_zero
  have ht_ge_4η : 4 * η ≤ |t| := by linarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h341 := three_four_one_neg_logDeriv_nonneg (1 : DirichletCharacter ℂ 1) hσ₀_gt1 t
  have h_L1_eq : ∀ s : ℂ, s ≠ 1 →
      -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s =
      -deriv riemannZeta s / riemannZeta s := by
    intro s hs
    have hloc : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 s] riemannZeta := by
      have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      filter_upwards [hopen.mem_nhds hs] with w hw
      rw [LFunction_one_eq_mul_riemannZeta hw]
      simp
    rw [hloc.deriv_eq, hloc.eq_of_nhds]
  have hs1_ne : ((σ₀ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp [σ₀] at this
    linarith
  have hs2_ne : ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp [σ₀] at this
    linarith
  rw [one_pow] at h341
  rw [h_L1_eq _ hs1_ne, h_L1_eq _ hs2_ne] at h341
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hlog_sub : ∀ c : ℝ, 1 ≤ c → c ≤ C_max →
      Real.log (c / η ^ 2) ≤ 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * L := by
    intro c hc1 hcmax
    have h1 : c / η ^ 2 ≤ ((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2 := by
      have hnum : c ≤ (Real.sqrt C_max + 1) ^ 2 := by
        have hsq : C_max = Real.sqrt C_max ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [Real.sqrt_nonneg C_max]
      rw [div_eq_mul_inv, show η = δ / L from rfl, div_pow, inv_div, ← mul_div_assoc]
      calc
        c * L ^ 2 / δ ^ 2 ≤ ((Real.sqrt C_max + 1) ^ 2) * L ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg L)) (sq_nonneg δ)
        _ = ((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2 := by ring
    have hpos : 0 < c / η ^ 2 := by positivity
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    calc
      Real.log (c / η ^ 2) ≤ Real.log (((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2) :=
        Real.log_le_log hpos h1
      _ = 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * Real.log L := by
          rw [Real.log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hL_pos.ne'),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * L := by linarith
  have hlog_T1 : Real.log (|t| + 3) ≤ L + Real.log 2 := by
    have h1 : |t| + 3 ≤ 2 * (|t| + 2) := by linarith [abs_nonneg t]
    calc
      Real.log (|t| + 3) ≤ Real.log (2 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg t]) h1
      _ = Real.log 2 + L := Real.log_mul (by norm_num) (by linarith [abs_nonneg t])
      _ = L + Real.log 2 := by ring
  have hlog_T2 : Real.log (|2 * t| + 3) ≤ L + Real.log 4 := by
    have h1 : |2 * t| + 3 ≤ 4 * (|t| + 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg t]
    calc
      Real.log (|2 * t| + 3) ≤ Real.log (4 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg (2 * t)]) h1
      _ = Real.log 4 + L := Real.log_mul (by norm_num) (by linarith [abs_nonneg t])
      _ = L + Real.log 4 := by ring
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hc₀_le_eighth : c₀ / L ≤ 1 / 16 := by
      rw [div_le_iff₀ hL_pos]
      dsimp only [c₀]
      nlinarith
    linarith
  have hζ1_zero : zetaOne ρ = 0 := by
    rw [zetaOne_eq_sub_one_mul hρ1, hρ_zero, mul_zero]
  have hz2_re := hz2_bd hη_pos (by linarith) t hρ_mem hζ1_zero
  have hld1_eq : -deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I) =
      -logDeriv zetaOne (σ₀ + t * I) + ((σ₀ + t * I) - 1)⁻¹ := by
    have h := logDeriv_riemannZeta_eq_zetaOne hs1_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa [σ₀] using hσ₀_gt1))
    rw [show -deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I) =
      -logDeriv riemannZeta (σ₀ + t * I) by simp [logDeriv_apply]; ring, h]
    ring
  have hinv1_re : (((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹).re ≤ 1 / (17 * η) := by
    have hsub : (σ₀ : ℂ) + (t : ℂ) * I - 1 = (η : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp [σ₀]
    rw [hsub, re_inv_add_mul_I]
    have hden : 17 * η ^ 2 ≤ η ^ 2 + t ^ 2 := by
      have htsq : 16 * η ^ 2 ≤ t ^ 2 := by
        have hsq := sq_le_sq' (by linarith : -|t| ≤ 4 * η) ht_ge_4η
        rw [sq_abs] at hsq
        linarith
      linarith
    calc
      η / (η ^ 2 + t ^ 2) ≤ η / (17 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (17 * η) := by
          have hne : η ≠ 0 := hη_pos.ne'
          field_simp [hne]
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hterm2 : (-deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)).re ≤
      8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 2) +
        1 / (17 * η) - 1 / (σ₀ - β) := by
    rw [hld1_eq, Complex.add_re, Complex.neg_re]
    have h1 : 8 * (Real.log (C_z2 / η ^ 2) + 2 * Real.log (|t| + 3)) ≤
        8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 2) := by
      have ha := hlog_sub C_z2 hC_z2 (le_max_right _ _)
      linarith [hlog_T1]
    rw [hsub_rho_re, show (1 + η : ℝ) = σ₀ from rfl] at hz2_re
    have hinv1' : (((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹).re ≤ 1 / (17 * η) := hinv1_re
    linarith [hz2_re, h1, hinv1']
  have hz1_re := hz1_bd hη_pos (by linarith) (2 * t)
  have hld2_eq : -deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv zetaOne (σ₀ + ((2 * t : ℝ) : ℂ) * I) +
        ((σ₀ + ((2 * t : ℝ) : ℂ) * I) - 1)⁻¹ := by
    have h := logDeriv_riemannZeta_eq_zetaOne hs2_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa [σ₀] using hσ₀_gt1))
    rw [show -deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
        riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) by simp [logDeriv_apply]; ring, h]
    ring
  have hinv2_re : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (65 * η) := by
    have hsub : (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1 = (η : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [σ₀]
    rw [hsub, re_inv_add_mul_I]
    have hden : 65 * η ^ 2 ≤ η ^ 2 + (2 * t) ^ 2 := by
      have htsq : 16 * η ^ 2 ≤ t ^ 2 := by
        have hsq := sq_le_sq' (by linarith : -|t| ≤ 4 * η) ht_ge_4η
        rw [sq_abs] at hsq
        linarith
      linarith
    calc
      η / (η ^ 2 + (2 * t) ^ 2) ≤ η / (65 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (65 * η) := by
          have hne : η ≠ 0 := hη_pos.ne'
          field_simp [hne]
  have hterm3 : (-deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I)).re ≤
      8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 4) +
        1 / (65 * η) := by
    rw [hld2_eq, Complex.add_re, Complex.neg_re]
    have h1 : 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|2 * t| + 3)) ≤
        8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 4) := by
      have ha := hlog_sub C_z1 hC_z1 (le_max_left _ _)
      linarith [hlog_T2]
    rw [show (1 + η : ℝ) = σ₀ from rfl] at hz1_re
    have hinv2' : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (65 * η) := hinv2_re
    linarith [hz1_re, h1, hinv2']
  have hmul3 : 3 * (1 / η) = 3 / η := by ring
  have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
  have hmul4_17 : 4 * (1 / (17 * η)) = 4 / (17 * η) := by ring
  have h_rearrange : 4 / (σ₀ - β) ≤ 3 / η + 3 * C_zeta + 4 / (17 * η) + 1 / (65 * η) +
      80 * Real.log ((Real.sqrt C_max + 1) / δ) + 160 * L + 64 * Real.log 2 + 16 * Real.log 4 := by
    linarith [h341, hterm1, hterm2, hterm3, hmul3, hmul4, hmul4_17]
  exact zeta_zeroFreeRegion_contradiction rfl rfl rfl rfl hC_zeta hC_max hL_ge hδ_pos hδ_K hδ_log
    hre1 hρ_re h_rearrange

private lemma log_408_div_eta_le {q : ℕ} [NeZero q] (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
    let η : ℝ := δ / L
    Real.log (408 / η) ≤ Real.log (408 / δ) + L ∧
      Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := by
  intro L η
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqt : 2 ≤ (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL_le : L ≤ (q : ℝ) * (|t| + 2) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : 408 / η ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := by
    have heq : 408 / η = (408 / δ) * L := by
      dsimp only [η]
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp [hδ_ne, hL_ne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hL_le (by positivity)
  have hpart1 : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by dsimp only [η]; positivity) h1
      _ = Real.log (408 / δ) + L :=
        Real.log_mul (by positivity) (by positivity)
  have h2 : (q : ℝ) * (|2 * t| + 2) ≤ 2 * ((q : ℝ) * (|t| + 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg t]
  have hpart2 : Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := by
    calc
      Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ Real.log (2 * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h2
      _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
      _ = L + Real.log 2 := by ring
  exact ⟨hpart1, hpart2⟩

/-- Classical de la Vallée Poussin zero-free region for complex Dirichlet characters (`χ² ≠ 1`):
there exists a universal constant `c > 0` such that `L(s, χ) ≠ 0` whenever
`1 - c / Real.log (q * (|Im s| + 2)) ≤ Re s`. -/
theorem zeroFreeRegion_complex :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsComplexChar χ → ∀ s : ℂ, 1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 16 * Real.log 2) / Real.log 2 + 120
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    exists_small_delta (Real.log 2 / 8) 408 K_const (1 / 160 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c : ℝ := δ / 8
  refine ⟨c, by positivity, fun {q} _ χ hχ ρ hρ_re hρ_zero ↦ ?_⟩
  have hχ2 : χ ^ 2 ≠ 1 := (isComplexChar_iff_not_isReal χ).mp hχ |> fun h ↦ by
    rwa [isReal_iff_sq_eq_one] at h
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by simp [h])
  by_cases hre1 : 1 ≤ ρ.re
  · exact LFunction_ne_zero_on_re_one χ hre1 (Or.inl hχ1) hρ_zero
  push Not at hre1
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hβ_lt1 : β < 1 := hre1
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hβ_ge : 1 - c / L ≤ β := hρ_re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h341 := three_four_one_neg_logDeriv_nonneg χ hσ₀_gt1 t
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hc_le_eighth : c / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hL_pos]
      dsimp only [c]
      nlinarith
    linarith
  have hL1 := landau_LFunction_center_sub_zero_le hχ1 hη_pos (by linarith) t hρ_mem hρ_zero
  have hL2 := landau_LFunction_center_le hχ2 hη_pos (by linarith) (2 * t)
  obtain ⟨hlog_eta, hlog_2t⟩ := log_408_div_eta_le (q := q) t hδ_pos
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hsub_rho_re] at hL1
  have hld_eq : ∀ {ψ : DirichletCharacter ℂ q} {z : ℂ},
      -deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
      -logDeriv (DirichletCharacter.LFunction ψ) z := by
    intro ψ z
    simp [logDeriv_apply, neg_div]
  rw [hld_eq, hld_eq] at h341
  have hlog_eta' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := hlog_eta
  have hlog_2t' : Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := hlog_2t
  have hterm2 : -(logDeriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L - 1 / (σ₀ - β) := by
    change -(logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re ≤ _
    linarith [hL1, hlog_eta']
  have hterm3 : -(logDeriv (DirichletCharacter.LFunction (χ ^ 2))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L + 16 * Real.log 2 := by
    change -(logDeriv (DirichletCharacter.LFunction (χ ^ 2))
      (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤ _
    linarith [hL2, hlog_eta', hlog_2t']
  have h_comb : 4 / (σ₀ - β) ≤ 3 / η + (3 * C_zeta + 16 * Real.log 2 + 120 * L) +
      40 * Real.log (408 / δ) := by
    have hre_neg : ∀ z : ℂ, (-logDeriv (DirichletCharacter.LFunction χ) z).re =
        -(logDeriv (DirichletCharacter.LFunction χ) z).re := fun _ ↦ rfl
    have hre_neg2 : ∀ z : ℂ, (-logDeriv (DirichletCharacter.LFunction (χ ^ 2)) z).re =
        -(logDeriv (DirichletCharacter.LFunction (χ ^ 2)) z).re := fun _ ↦ rfl
    rw [hre_neg, hre_neg2] at h341
    have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
    have hmul3 : 3 * (1 / η) = 3 / η := by ring
    linarith [hterm1, hterm2, hterm3, h341, hmul4, hmul3]
  have h_part1 : (3 * C_zeta + 16 * Real.log 2 + 120 * L) ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hpos : 0 ≤ 3 * C_zeta + 16 * Real.log 2 := by positivity
    dsimp only [K_const]
    have hmul1 : 3 * C_zeta + 16 * Real.log 2 ≤ (3 * C_zeta + 16 * Real.log 2) * (L / Real.log 2) :=
      le_mul_of_one_le_right hpos h1
    have hmul2 : (3 * C_zeta + 16 * Real.log 2) * (L / Real.log 2) =
        ((3 * C_zeta + 16 * Real.log 2) / Real.log 2) * L := by ring
    linarith
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp [hδ_ne, hL_ne]
  have h_part1_mul : K_const * L ≤ (1 / 4) / η := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 160 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 4) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
      _ = (1 / 4) / η := by ring
  have h_part2_mul : 40 * Real.log (408 / δ) ≤ (1 / 4) / η := by
    have hmul : 40 * (δ * Real.log (408 / δ)) ≤ 1 / 4 * L := by
      calc
        40 * (δ * Real.log (408 / δ)) ≤ 40 * (1 / 160 * Real.log 2) := by linarith
        _ = 1 / 4 * Real.log 2 := by ring
        _ ≤ 1 / 4 * L := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      40 * Real.log (408 / δ) = (40 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 4 * L) / δ := hdiv
      _ = 1 / 4 * (L / δ) := by ring
      _ = (1 / 4) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (7 / 2) / η := by
    have : 3 / η + (1 / 4) / η + (1 / 4) / η = (7 / 2) / η := by ring
    linarith
  have hσ_sub : (8 / 7) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    linarith
  have hβ_le : β ≤ 1 - η / 7 := by dsimp only [σ₀] at hσ_sub; linarith
  have hc_lt : c / L < η / 7 := by
    dsimp only [c, η]
    rw [div_right_comm]
    nlinarith [div_pos hδ_pos hL_pos]
  linarith [hβ_ge]

/-- Classical zero-free region for the principal Dirichlet character `1 : DirichletCharacter ℂ q`:
there exists `c > 0` such that `L(s, 1_q) ≠ 0` whenever `s ≠ 1` and
`1 - c / Real.log (q * (|Im s| + 2)) ≤ Re s`. -/
theorem zeroFreeRegion_principal :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (s : ℂ), s ≠ 1 →
      1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s ≠ 0 := by
  obtain ⟨c₀, hc₀_pos, hzeta⟩ := zeta_zeroFreeRegion
  let c : ℝ := min c₀ (Real.log 2 / 2)
  refine ⟨c, lt_min hc₀_pos (by positivity), fun {q} _ s hs1 hs_re ↦ ?_⟩
  rw [LFunction_one_eq_mul_riemannZeta hs1]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])
  have hs_pos : 0 < s.re := by
    have hc_le : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge)]
      have h1 : c ≤ Real.log 2 / 2 := min_le_right _ _
      linarith
    linarith
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact sub_ne_zero.mpr fun heq ↦ by
      rw [← heq, norm_one] at hnorm
      exact lt_irrefl _ hnorm
  have hL_im_le : Real.log (|s.im| + 2) ≤ Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by linarith [abs_nonneg s.im]) (by nlinarith [abs_nonneg s.im])
  have hc₀_le : 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re := by
    have h1 : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₀ / Real.log (|s.im| + 2) :=
      div_le_div₀ (by positivity) (min_le_left _ _) (Real.log_pos (by linarith [abs_nonneg s.im]))
        hL_im_le
    linarith
  exact mul_ne_zero hprod_ne (hzeta s hs1 hc₀_le)

private lemma real_nonreal_large_im_term3
    {C_z1 δ t L η σ₀ : ℝ} {q : ℕ} [NeZero q]
    (hC_z1 : 1 ≤ C_z1)
    (hz1_bd : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)))
    (hδ_pos : 0 < δ) (hq1 : (1 : ℝ) ≤ q) (hL_def : L = Real.log ((q : ℝ) * (|t| + 2)))
    (hη_def : η = δ / L) (hη_le : η ≤ 1 / 8) (hσ₀_def : σ₀ = 1 + η)
    (ht_ge : η / 2 ≤ |t|) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 33 * L + 16 * Real.log 2 + 1 / (2 * η) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hL_ge : Real.log 2 ≤ L := by
    rw [hL_def]; exact Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos hδ_pos hL_pos
  have hσ₀_gt1 : 1 < σ₀ := by rw [hσ₀_def]; linarith
  have hs2_ne : ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp at this
    linarith
  have hdiff_1q := norm_logDeriv_LFunction_one_sub_riemannZeta_le (q := q)
    (s := (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ₀_gt1)
  have hre_1q : -(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re + Real.log q := by
    have hsub := (Complex.abs_re_le_norm _).trans hdiff_1q
    rw [Complex.sub_re] at hsub
    linarith [(abs_le.mp hsub).1]
  have hlog_q_le : Real.log q ≤ L := by
    rw [hL_def]; exact Real.log_le_log hq_pos (by nlinarith [abs_nonneg t])
  have hld2_eq : -logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv zetaOne ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) +
        (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) - 1)⁻¹ := by
    rw [logDeriv_riemannZeta_eq_zetaOne hs2_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ₀_gt1))]
    ring
  have hinv2_re : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (2 * η) := by
    have hsub : (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1 = (η : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hσ₀_def]
    rw [hsub, re_inv_add_mul_I]
    have h2t : η ≤ |2 * t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htsq : η ^ 2 ≤ 4 * t ^ 2 := by
      have hsq := sq_le_sq' (by linarith [abs_nonneg (2 * t)]) h2t
      rw [sq_abs] at hsq
      linarith
    have hden : 2 * η ^ 2 ≤ η ^ 2 + (2 * t) ^ 2 := by linarith
    calc
      η / (η ^ 2 + (2 * t) ^ 2) ≤ η / (2 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (2 * η) := by field_simp [hη_pos.ne']
  have hz1 := hz1_bd hη_pos (by linarith) (2 * t)
  have hlog_Cz : Real.log (C_z1 / η ^ 2) ≤
      2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * L := by
    have h1 : C_z1 / η ^ 2 ≤ ((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2 := by
      have hnum : C_z1 ≤ (Real.sqrt C_z1 + 1) ^ 2 := by
        have hsq : C_z1 = Real.sqrt C_z1 ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [Real.sqrt_nonneg C_z1]
      have heq_eta : C_z1 / η ^ 2 = C_z1 * L ^ 2 / δ ^ 2 := by
        rw [hη_def]; field_simp [hδ_pos.ne', hL_pos.ne']
      rw [heq_eta]
      calc
        C_z1 * L ^ 2 / δ ^ 2 ≤ ((Real.sqrt C_z1 + 1) ^ 2) * L ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg L)) (sq_nonneg δ)
        _ = ((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2 := by ring
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    calc
      Real.log (C_z1 / η ^ 2) ≤ Real.log (((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2) :=
        Real.log_le_log (by positivity) h1
      _ = 2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * Real.log L := by
          rw [Real.log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hL_pos.ne'),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * L := by linarith
  have hlog_2t_3 : Real.log (|2 * t| + 3) ≤ L + Real.log 2 := by
    have h1 : |2 * t| + 3 ≤ 2 * ((q : ℝ) * (|t| + 2)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |t| + 3 ≤ 2 * (|t| + 2) := by linarith
        _ = 2 * (1 * (|t| + 2)) := by ring
        _ ≤ 2 * ((q : ℝ) * (|t| + 2)) := by gcongr
    calc
      Real.log (|2 * t| + 3) ≤ Real.log (2 * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log 2 + L := by rw [hL_def, Real.log_mul (by norm_num) (by positivity)]
      _ = L + Real.log 2 := by ring
  rw [show -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
    -logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) by rw [logDeriv_apply, neg_div]]
  have h1 : -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 32 * L + 16 * Real.log 2 + 1 / (2 * η) := by
    have hre_add : -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
        (-logDeriv zetaOne ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re +
          (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re := by
      rw [← Complex.neg_re, hld2_eq, Complex.add_re]
    rw [hre_add, hσ₀_def]
    have hz1' : (-logDeriv zetaOne (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|2 * t| + 3)) := hz1
    have hinv2' : (((((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹)).re ≤ 1 / (2 * η) := by
      simpa [hσ₀_def] using hinv2_re
    linarith [hz1', hinv2', hlog_Cz, hlog_2t_3]
  have hre1q : (-logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
      -(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := rfl
  rw [hre1q]
  linarith [hre_1q, h1, hlog_q_le]

private lemma zeroFreeRegion_real_nonreal_large_im
    {C_zeta C_z1 δ K_const : ℝ} (hC_zeta : 0 < C_zeta) (hC_z1 : 1 ≤ C_z1)
    (hzeta_bd : ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta)
    (hz1_bd : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)))
    (hK_def : K_const = (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129)
    (hδ_pos : 0 < δ) (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ 1 / 640 * Real.log 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hreal : IsReal χ) (hχ1 : χ ≠ 1)
    {ρ : ℂ} (hρ_re : 1 - (δ / 16) / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ ρ.re)
    (hβ_lt1 : ρ.re < 1) (hρ_zero : DirichletCharacter.LFunction χ ρ = 0)
    (hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8)
    (ht_ge : (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2 ≤ |ρ.im|) : False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by linarith
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le' : η ≤ 1 / 8 := hη_le
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h_one_sub_β_η : 1 - β ≤ η / 16 := by
    have h1 : 1 - β ≤ (δ / 16) / L := by linarith [hρ_re]
    rwa [div_right_comm] at h1
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    field_simp [hδ_pos.ne', hL_pos.ne']
  have hlog_408_le : Real.log (408 / δ) ≤ Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hδ_pos.le)
  have hlog_Cz_le : Real.log ((Real.sqrt C_z1 + 1) / δ) ≤
      Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) hδ_pos.le)
  have hχ2 : χ ^ 2 = 1 := (isReal_iff_sq_eq_one χ).mp hreal
  have h341 := three_four_one_neg_logDeriv_nonneg χ hσ₀_gt1 t
  rw [hχ2] at h341
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hL1 := landau_LFunction_center_sub_zero_le hχ1 hη_pos (by linarith) t hρ_mem hρ_zero
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hsub_rho_re] at hL1
  obtain ⟨hlog_eta, _⟩ := log_408_div_eta_le (q := q) t hδ_pos
  have hlog_eta' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := hlog_eta
  have hterm2 : (-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
      DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L - 1 / (σ₀ - β) := by
    rw [show -deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I) =
      -logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) by
        simp [σ₀, logDeriv_apply, neg_div]]
    have hre : (-logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re =
        -(logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re := rfl
    rw [hre]
    linarith [hL1, hlog_eta']
  have hterm3 := real_nonreal_large_im_term3 hC_z1 hz1_bd hδ_pos hq1 rfl rfl (by linarith) rfl ht_ge
  have hmul3 : 3 * (1 / η) = 3 / η := by ring
  have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
  have hterm2' : (-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
      DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) + 24 * L - 1 / (σ₀ - β) := by
    linarith [hterm2, hlog_408_le]
  have hterm3' : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) + 33 * L + 16 * Real.log 2 + 1 / (2 * η) := by
    linarith [hterm3, hlog_Cz_le]
  have h_comb : 4 / (σ₀ - β) ≤ 3 / η + 1 / (2 * η) + (3 * C_zeta + 16 * Real.log 2 + 129 * L) +
      48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) := by
    linarith [hterm1, hterm2', hterm3', h341, hmul3, hmul4]
  have h_part1 : 3 * C_zeta + 16 * Real.log 2 + 129 * L ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hlog2_le_3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hpos : 0 ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by positivity
    have hmul1 : 3 * C_zeta + 16 * Real.log 2 ≤
        (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) := by
      have hle : 3 * C_zeta + 16 * Real.log 2 ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by linarith
      exact hle.trans (le_mul_of_one_le_right hpos h1)
    have hmul2 : (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) =
        ((3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2) * L := by ring
    calc
      3 * C_zeta + 16 * Real.log 2 + 129 * L
        ≤ (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) + 129 * L :=
            add_le_add hmul1 le_rfl
      _ = (((3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2) + 129) * L := by
            rw [hmul2]; ring
      _ = K_const * L := by rw [hK_def]
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith [hlog2_le1]) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ (1 / 8) / η := by
    have hmul : 48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) ≤ 1 / 8 * L := by
      calc
        48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) ≤
            48 * (1 / 640 * Real.log 2) := mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 3 / 40 * Real.log 2 := by ring
        _ ≤ 1 / 8 * Real.log 2 := by linarith
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)
        = (48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ))) / δ := by
            field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (15 / 4) / η := by
    have : 3 / η + 1 / (2 * η) + (1 / 8) / η + (1 / 8) / η = (15 / 4) / η := by ring
    linarith
  have hσ_sub : (16 / 15) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    linarith
  have hβ_le : β ≤ 1 - η / 15 := by dsimp only [σ₀] at hσ_sub; linarith
  linarith [h_one_sub_β_η, hη_pos]

private lemma zeroFreeRegion_real_nonreal_small_im
    {C_zeta C_z1 δ K_const : ℝ} (hC_zeta : 0 < C_zeta)
    (hzeta_bd : ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta)
    (hK_def : K_const = (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129)
    (hδ_pos : 0 < δ) (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ 1 / 640 * Real.log 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hreal : IsReal χ) (hχ1 : χ ≠ 1)
    {ρ : ℂ} (hρ_im : ρ.im ≠ 0)
    (hρ_re : 1 - (δ / 16) / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ ρ.re)
    (hβ_lt1 : ρ.re < 1) (hρ_zero : DirichletCharacter.LFunction χ ρ = 0)
    (hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8)
    (ht_lt : |ρ.im| < (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2) : False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le' : η ≤ 1 / 8 := hη_le
  have ht_lt' : |t| < η / 2 := ht_lt
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h_one_sub_β_η : 1 - β ≤ η / 16 := by
    have h1 : 1 - β ≤ (δ / 16) / L := by linarith [hρ_re]
    rwa [div_right_comm] at h1
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    field_simp [hδ_pos.ne', hL_pos.ne']
  have hlog_408_le : Real.log (408 / δ) ≤ Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hδ_pos.le)
  have hstar_zero : DirichletCharacter.LFunction χ (star ρ) = 0 := by
    rw [LFunction_conj_of_isReal hχ1 hreal ρ, hρ_zero, star_zero]
  have hstar_ne : star ρ ≠ ρ := by
    intro heq
    have him := congr_arg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him
    exact hρ_im (by linarith)
  have hρ_mem : ρ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm : ‖ρ - ((1 + η : ℝ) : ℂ)‖ ≤ |β - (1 + η)| + |t| := by
      simpa [β, t] using Complex.norm_le_abs_re_add_abs_im (ρ - ((1 + η : ℝ) : ℂ))
    rw [abs_of_neg (by linarith)] at hnorm
    linarith
  have hstar_mem : star ρ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show star ρ - ((1 + η : ℝ) : ℂ) =
      star (ρ - ((1 + η : ℝ) : ℂ)) by simp, norm_star]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
  have htwo := landau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
    hρ_mem hstar_mem hρ_zero (Or.inl ⟨hstar_ne, hstar_zero⟩)
  have hupper_ld : -(1 / η + C_zeta) ≤
      -(logDeriv (DirichletCharacter.LFunction χ) ((1 + η : ℝ) : ℂ)).re := by
    have h1 := norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta χ hσ₀_gt1
    have h2 := hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
    have h3 : ((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re) ≤
        |((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re)| := le_abs_self _
    dsimp only [σ₀] at h1 h2 h3 ⊢
    rw [show 1 + η - 1 = η by ring] at h2
    linarith
  have hinv_re_ρ : ((((1 + η : ℝ) : ℂ) - ρ)⁻¹).re = (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hsub : ((1 + η : ℝ) : ℂ) - ρ = ((1 + η - β : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, re_inv_add_mul_I]
    ring
  have hinv_re_star : ((((1 + η : ℝ) : ℂ) - star ρ)⁻¹).re =
      (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hsub : ((1 + η : ℝ) : ℂ) - star ρ = ((1 + η - β : ℝ) : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, re_inv_add_mul_I]
  have hL2q_le : Real.log (2 * (q : ℝ)) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have h_log408_le' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ (q : ℝ) * (|t| + 2) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by positivity)
  have h_comb_2 : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) ≤
      1 / η + C_zeta + 8 * Real.log (408 / δ) + 24 * L := by
    rw [hinv_re_ρ, hinv_re_star] at htwo
    have heq2 : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) =
        (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) + (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
      ring
    linarith [htwo, hupper_ld, hL2q_le, h_log408_le', heq2]
  have h_part1 : C_zeta + 24 * L ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hpos : 0 ≤ C_zeta := hC_zeta.le
    have hmul : C_zeta ≤ (C_zeta / Real.log 2) * L := by
      calc
        C_zeta = C_zeta * 1 := (mul_one _).symm
        _ ≤ C_zeta * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1 hpos
        _ = (C_zeta / Real.log 2) * L := by ring
    have h3pos : 0 < 3 * C_zeta + 16 * Real.log 3 + 121 := by
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith
    have hcoeff : C_zeta / Real.log 2 + 24 ≤ K_const := by
      rw [hK_def]
      have : C_zeta ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by
        have : 0 < Real.log 3 := Real.log_pos (by norm_num)
        linarith
      have : C_zeta / Real.log 2 ≤ (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 :=
        div_le_div_of_nonneg_right this hlog2.le
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff hL_pos.le
    linarith
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 8 * Real.log (408 / δ) ≤ (1 / 8) / η := by
    have hmul : 8 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
      calc
        8 * (δ * Real.log (408 / δ)) ≤ 8 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_408_le hδ_pos.le) (by norm_num)
        _ ≤ 8 * (1 / 640 * Real.log 2) := mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 80 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      8 * Real.log (408 / δ) = (8 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = (1 / 8) * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) ≤ (5 / 4) / η := by
    have : 1 / η + (1 / 8) / η + (1 / 8) / η = (5 / 4) / η := by ring
    linarith
  have h_lo_num : η ≤ 1 + η - β := by linarith
  have h_hi_num : 1 + η - β ≤ (17 / 16) * η := by linarith
  have h_den_le : (1 + η - β) ^ 2 + t ^ 2 ≤ (353 / 256) * η ^ 2 := by
    have h1 : (1 + η - β) ^ 2 ≤ ((17 / 16) * η) ^ 2 :=
      sq_le_sq' (by linarith) h_hi_num
    have h2 : t ^ 2 ≤ (η / 2) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [neg_abs_le t] : -(η / 2) ≤ t)
        (by linarith [le_abs_self t] : t ≤ η / 2)
      exact hsq
    nlinarith
  have h_lower : (512 / 353) / η ≤ 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hnum : 2 * η ≤ 2 * (1 + η - β) := by linarith
    have hden_pos : 0 < (1 + η - β) ^ 2 + t ^ 2 := by positivity
    calc
      (512 / 353) / η = (2 * η) / ((353 / 256) * η ^ 2) := by
          field_simp [hη_pos.ne']
          ring
      _ ≤ (2 * (1 + η - β)) / ((353 / 256) * η ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * (1 + η - β)) / ((1 + η - β) ^ 2 + t ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos h_den_le
  have hcmp : (512 / 353 : ℝ) / η ≤ (5 / 4) / η := h_lower.trans h_upper
  have hmul : (512 / 353 : ℝ) ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_right hcmp hη_pos.le
    field_simp [hη_pos.ne'] at this
    linarith
  norm_num at hmul

/-- Classical zero-free region off the real axis for real non-principal characters:
there exists `c > 0` such that for any real `χ ≠ 1`, `L(s, χ) ≠ 0` whenever `Im s ≠ 0` and
`1 - c / Real.log (q * (|Im s| + 2)) ≤ Re s`. -/
theorem zeroFreeRegion_real_nonreal :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsReal χ → χ ≠ 1 → ∀ s : ℂ, s.im ≠ 0 →
        1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
          DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  obtain ⟨C_z1, hC_z1, hz1_bd⟩ := landau_zetaOne_center_exists
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    exists_small_delta (Real.log 2 / 8) (max 408 (Real.sqrt C_z1 + 1)) K_const (1 / 640 * Real.log 2)
      (by positivity) (by positivity) (by positivity) (by positivity)
  let c : ℝ := δ / 16
  refine ⟨c, by positivity, fun {q} _ χ hreal hχ1 ρ hρ_im hρ_re hρ_zero ↦ ?_⟩
  by_cases hre1 : 1 ≤ ρ.re
  · exact LFunction_ne_zero_on_re_one χ hre1 (Or.inl hχ1) hρ_zero
  push Not at hre1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg ρ.im])
  have hL_pos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := lt_of_lt_of_le hlog2 hL_ge
  have hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  by_cases ht_ge : (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2 ≤ |ρ.im|
  · exact zeroFreeRegion_real_nonreal_large_im hC_zeta hC_z1 hzeta_bd hz1_bd rfl
      hδ_pos hδ_K hδ_log χ hreal hχ1 hρ_re hre1 hρ_zero hη_le ht_ge
  · push Not at ht_ge
    exact zeroFreeRegion_real_nonreal_small_im hC_zeta hzeta_bd rfl
      hδ_pos hδ_K hδ_log χ hreal hχ1 hρ_im hρ_re hre1 hρ_zero hη_le ht_ge

/-- For a real non-principal character `χ`, there is at most one real zero `β` in the
classical zero-free interval `[1 - c / Real.log (2 * q), 1]`, and any such zero satisfies
`β < 1` and is simple (`analyticOrderNatAt (LFunction χ) β = 1`). -/
theorem zeroFreeRegion_real_at_most_one :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsReal χ → χ ≠ 1 →
      Set.Subsingleton {β : ℝ | 1 - c / Real.log (2 * (q : ℝ)) ≤ β ∧
        DirichletCharacter.LFunction χ (β : ℂ) = 0} ∧
      ∀ β : ℝ, 1 - c / Real.log (2 * (q : ℝ)) ≤ β →
        DirichletCharacter.LFunction χ (β : ℂ) = 0 →
        β < 1 ∧ analyticOrderNatAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := C_zeta / Real.log 2 + 24
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    exists_small_delta (Real.log 2 / 8) 408 K_const (1 / 64 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c : ℝ := δ / 16
  refine ⟨c, by positivity, fun {q} _ χ hreal hχ1 ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L : ℝ := Real.log (2 * (q : ℝ))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have hupper_ld : -(1 / η + C_zeta) ≤
      -(logDeriv (DirichletCharacter.LFunction χ) ((1 + η : ℝ) : ℂ)).re := by
    have h1 := norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta χ hσ₀_gt1
    have h2 := hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
    have h3 : ((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re) ≤
        |((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re)| := le_abs_self _
    dsimp only [σ₀] at h1 h2 h3 ⊢
    rw [show 1 + η - 1 = η by ring] at h2
    linarith
  have hη_inv : L / δ = 1 / η := by dsimp only [η]; rw [one_div_div]
  have h_log408_le : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ 2 * (q : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * (2 * (q : ℝ)) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * (2 * (q : ℝ))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by positivity)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_err : C_zeta + 8 * Real.log (408 / δ) + 24 * L ≤ (1 / 4) / η := by
    have h_p1 : C_zeta + 24 * L ≤ K_const * L := by
      have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
      have hmul : C_zeta ≤ (C_zeta / Real.log 2) * L := by
        calc
          C_zeta = C_zeta * 1 := (mul_one _).symm
          _ ≤ C_zeta * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1 hC_zeta.le
          _ = (C_zeta / Real.log 2) * L := by ring
      dsimp only [K_const]
      linarith
    have h_p1_mul : K_const * L ≤ (1 / 8) / η := by
      calc
        K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
        _ ≤ (1 / 64 * Real.log 2) * (1 / η) := by
            rw [hη_inv]
            exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
        _ ≤ (1 / 8) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
        _ = (1 / 8) / η := by ring
    have h_p2_mul : 8 * Real.log (408 / δ) ≤ (1 / 8) / η := by
      have hmul : 8 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
        calc
          8 * (δ * Real.log (408 / δ)) ≤ 8 * (1 / 64 * Real.log 2) := by linarith
          _ = 1 / 8 * Real.log 2 := by ring
          _ ≤ 1 / 8 * L := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
      calc
        8 * Real.log (408 / δ) = (8 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
        _ ≤ (1 / 8 * L) / δ := hdiv
        _ = 1 / 8 * (L / δ) := by ring
        _ = (1 / 8) / η := by rw [hη_inv]; ring
    have : (1 / 8) / η + (1 / 8) / η = (1 / 4) / η := by ring
    linarith
  have hmem_of_ge : ∀ β : ℝ, 1 - c / L ≤ β → DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      β < 1 ∧ (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) ∧
        (16 / 17) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
    intro β hβ_ge hβ_zero
    have hβ_lt : β < 1 := by
      by_contra hge
      push Not at hge
      exact LFunction_ne_zero_on_re_one χ (by simpa using hge) (Or.inl hχ1) hβ_zero
    have hsub_hi : 1 + η - β ≤ (17 / 16) * η := by
      dsimp only [c, η] at hβ_ge ⊢
      rw [div_right_comm] at hβ_ge
      linarith
    have hmem : (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show (β : ℂ) - ((1 + η : ℝ) : ℂ) =
        ((β - (1 + η) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      linarith
    have hinv_ge : (16 / 17) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
      rw [show ((1 + η : ℝ) : ℂ) - (β : ℂ) = ((1 + η - β : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      calc
        (16 / 17) / η = ((17 / 16) * η)⁻¹ := by
            have hne : η ≠ 0 := hη_pos.ne'
            field_simp [hne]
        _ ≤ (1 + η - β)⁻¹ := inv_anti₀ (by linarith) hsub_hi
    exact ⟨hβ_lt, hmem, hinv_ge⟩
  constructor
  · intro β₁ h₁ β₂ h₂
    by_contra hne
    obtain ⟨_, hmem₁, hge₁⟩ := hmem_of_ge β₁ h₁.1 h₁.2
    obtain ⟨_, hmem₂, hge₂⟩ := hmem_of_ge β₂ h₂.1 h₂.2
    have hne_c : (β₂ : ℂ) ≠ (β₁ : ℂ) := by exact_mod_cast Ne.symm hne
    have htwo := landau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
      hmem₁ hmem₂ h₁.2 (Or.inl ⟨hne_c, h₂.2⟩)
    rw [show Real.log (2 * (q : ℝ)) = L from rfl] at htwo
    have hcontr : (32 / 17) / η ≤ (5 / 4) / η := by
      have h1 : (16 / 17) / η + (16 / 17) / η = (32 / 17) / η := by ring
      have h2 : 1 / η + (1 / 4) / η = (5 / 4) / η := by ring
      linarith [htwo, hupper_ld, h_err, h_log408_le, hge₁, hge₂, h1, h2]
    have : (32 / 17 : ℝ) ≤ 5 / 4 := by
      have := mul_le_mul_of_nonneg_right hcontr hη_pos.le
      field_simp [hη_pos.ne'] at this
      linarith
    norm_num at this
  · intro β hβ_ge hβ_zero
    obtain ⟨hβ_lt, hmem, hge⟩ := hmem_of_ge β hβ_ge hβ_zero
    refine ⟨hβ_lt, ?_⟩
    have hd_ne : deriv (DirichletCharacter.LFunction χ) (β : ℂ) ≠ 0 := by
      intro hd0
      have htwo := landau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
        hmem hmem hβ_zero (Or.inr ⟨rfl, hd0⟩)
      rw [show Real.log (2 * (q : ℝ)) = L from rfl] at htwo
      have hcontr : (32 / 17) / η ≤ (5 / 4) / η := by
        have h1 : (16 / 17) / η + (16 / 17) / η = (32 / 17) / η := by ring
        have h2 : 1 / η + (1 / 4) / η = (5 / 4) / η := by ring
        linarith [htwo, hupper_ld, h_err, h_log408_le, hge, h1, h2]
      have : (32 / 17 : ℝ) ≤ 5 / 4 := by
        have := mul_le_mul_of_nonneg_right hcontr hη_pos.le
        field_simp [hη_pos.ne'] at this
        linarith
      norm_num at this
    have hf_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ1
    let g : ℂ → ℂ := dslope (DirichletCharacter.LFunction χ) (β : ℂ)
    have hg_diff : Differentiable ℂ g := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (β : ℂ)))).mpr
        hf_diff.differentiableOn
    have hf_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (β : ℂ) :=
      (hf_diff.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
    have hg_an : AnalyticAt ℂ g (β : ℂ) :=
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
    have hg_ne : g (β : ℂ) ≠ 0 := by simpa [g, dslope_same] using hd_ne
    have hfac : ∀ᶠ z in 𝓝 (β : ℂ), DirichletCharacter.LFunction χ z = (z - (β : ℂ)) ^ 1 • g z := by
      filter_upwards with z
      by_cases hz : z = (β : ℂ)
      · subst hz; simp [hβ_zero]
      · simp only [pow_one, smul_eq_mul, g, dslope_of_ne _ hz, slope_def_module, hβ_zero, sub_zero]
        have hne : z - (β : ℂ) ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hne]
    have hord : analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = (1 : ℕ) :=
      (hf_an.analyticOrderAt_eq_natCast).2 ⟨g, hg_an, hg_ne, hfac⟩
    simp [analyticOrderNatAt, hord]

/-- Unified classical zero-free region for all Dirichlet L-functions: there exists `c > 0`
such that inside `1 - c / Real.log (q * (|Im s| + 2)) ≤ Re s` (`s ≠ 1` if `χ = 1`),
`L(s, χ) ≠ 0` unless `χ` is real non-principal and `s` is its unique simple real zero in that strip. -/
theorem zeroFreeRegion :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) →
      1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
      DirichletCharacter.LFunction χ s = 0 →
      IsReal χ ∧ χ ≠ 1 ∧ s.im = 0 ∧ s.re < 1 ∧
        analyticOrderNatAt (DirichletCharacter.LFunction χ) s = 1 ∧
        ∀ t : ℝ, 1 - c / Real.log (2 * (q : ℝ)) ≤ t →
          DirichletCharacter.LFunction χ (t : ℂ) = 0 → t = s.re := by
  obtain ⟨c₁, hc₁, hcomp⟩ := zeroFreeRegion_complex
  obtain ⟨c₂, hc₂, hprin⟩ := zeroFreeRegion_principal
  obtain ⟨c₃, hc₃, hrnr⟩ := zeroFreeRegion_real_nonreal
  obtain ⟨c₄, hc₄, hrreal⟩ := zeroFreeRegion_real_at_most_one
  let c : ℝ := min (min c₁ c₂) (min c₃ c₄)
  have hc_pos : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  refine ⟨c, hc_pos, fun {q} _ χ s hχs hs_re hs_zero ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_pos (by nlinarith [abs_nonneg s.im])
  rcases eq_or_ne χ 1 with rfl | hχ1
  · have hs1 : s ≠ 1 := hχs.resolve_left (fun h ↦ h rfl)
    have hc2_le : 1 - c₂ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
      have : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
      have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₂ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
        div_le_div_of_nonneg_right this hL_pos.le
      linarith
    exact False.elim (hprin s hs1 hc2_le hs_zero)
  rcases trichotomy χ with h_prin | hquad | hcx
  · exact False.elim (hχ1 ((isPrincipal_iff).mp h_prin))
  · have hreal : IsReal χ := (isReal_iff_sq_eq_one χ).mpr hquad.2
    have him0 : s.im = 0 := by
      by_contra him_ne
      have hc3_le : 1 - c₃ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
        have : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
        have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₃ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
          div_le_div_of_nonneg_right this hL_pos.le
        linarith
      exact hrnr χ hreal hχ1 s him_ne hc3_le hs_zero
    have hs_real : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hs_zero_r : DirichletCharacter.LFunction χ (s.re : ℂ) = 0 := by rwa [← hs_real]
    have hc4_le : 1 - c₄ / Real.log (2 * (q : ℝ)) ≤ s.re := by
      have hL0 : Real.log ((q : ℝ) * (|s.im| + 2)) = Real.log (2 * (q : ℝ)) := by
        simp [him0, mul_comm]
      rw [hL0] at hs_re
      have : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
      have hL2q : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
      have : c / Real.log (2 * (q : ℝ)) ≤ c₄ / Real.log (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right this hL2q.le
      linarith
    obtain ⟨hsub, hprop⟩ := hrreal χ hreal hχ1
    obtain ⟨hre_lt, hord⟩ := hprop s.re hc4_le hs_zero_r
    refine ⟨hreal, hχ1, him0, hre_lt, ?_, fun t ht_ge ht_zero ↦ ?_⟩
    · rwa [hs_real]
    · have ht_c4 : 1 - c₄ / Real.log (2 * (q : ℝ)) ≤ t := by
        have : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
        have hL2q : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
        have : c / Real.log (2 * (q : ℝ)) ≤ c₄ / Real.log (2 * (q : ℝ)) :=
          div_le_div_of_nonneg_right this hL2q.le
        linarith
      exact hsub ⟨ht_c4, ht_zero⟩ ⟨hc4_le, hs_zero_r⟩
  · have hc1_le : 1 - c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
      have : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
      have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
        div_le_div_of_nonneg_right this hL_pos.le
      linarith
    exact False.elim (hcomp χ hcx s hc1_le hs_zero)

#print axioms zeroFreeRegion
end AnalyticNumberTheory.DirichletLFunctions

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
