import PageCore
-- Adapted sections of lixiang90/AnalyticNumberTheory-Lean.
open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions
private lemma exists_small_delta (a B C ε : ℝ) (ha : 0 < a) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ δ * C ≤ ε ∧ δ * Real.log (B / δ) ≤ ε := by
  let δ₁ : ℝ := ε / (C + 1)
  let δ₂ : ℝ := (ε / (2 * Real.sqrt B + 1)) ^ 2
  let δ : ℝ := min a (min δ₁ δ₂)
  have hδ₁ : 0 < δ₁ := div_pos hε (by linarith)
  have hδ₂ : 0 < δ₂ := sq_pos_of_pos (div_pos hε (by positivity))
  have hδ_pos : 0 < δ := lt_min ha (lt_min hδ₁ hδ₂)
  have hδ_le_a : δ ≤ a := min_le_left _ _
  have hδ_le_1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le_a, ?_, ?_⟩
  · calc
      δ * C ≤ δ₁ * C := mul_le_mul_of_nonneg_right hδ_le_1 hC
      _ = ε * (C / (C + 1)) := by dsimp only [δ₁]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  · have hlog_sqrt : Real.log (B / δ) ≤ 2 * Real.sqrt (B / δ) := by
      have hpos : 0 < B / δ := div_pos hB hδ_pos
      have hspos : 0 < Real.sqrt (B / δ) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (B / δ) * Real.sqrt (B / δ) = B / δ := Real.mul_self_sqrt hpos.le
      have h2 := Real.log_le_sub_one_of_pos hspos
      calc
        Real.log (B / δ) = Real.log (Real.sqrt (B / δ) * Real.sqrt (B / δ)) := by rw [hsq]
        _ = Real.log (Real.sqrt (B / δ)) + Real.log (Real.sqrt (B / δ)) :=
          Real.log_mul hspos.ne' hspos.ne'
        _ ≤ 2 * Real.sqrt (B / δ) := by linarith
    have hsqrt_le : Real.sqrt δ ≤ ε / (2 * Real.sqrt B + 1) := by
      have h := Real.sqrt_le_sqrt hδ_le_2
      rwa [Real.sqrt_sq (div_pos hε (by positivity)).le] at h
    calc
      δ * Real.log (B / δ) ≤ δ * (2 * Real.sqrt (B / δ)) :=
        mul_le_mul_of_nonneg_left hlog_sqrt hδ_pos.le
      _ = 2 * Real.sqrt B * Real.sqrt δ := by
          rw [Real.sqrt_div hB.le]
          have hsqd : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
          calc
            δ * (2 * (Real.sqrt B / Real.sqrt δ))
              = (Real.sqrt δ * Real.sqrt δ) * (2 * (Real.sqrt B / Real.sqrt δ)) := by rw [hsqd]
            _ = 2 * Real.sqrt B * Real.sqrt δ := by field_simp [hne]
      _ ≤ 2 * Real.sqrt B * (ε / (2 * Real.sqrt B + 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ε * ((2 * Real.sqrt B) / (2 * Real.sqrt B + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := mul_one ε

private lemma landau_LFunction_sphere_bound {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (T : ℝ) :
    let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
    let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
    ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖ ≤ M := by
  intro z₀ M w hw
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hw_re : 1 / 2 ≤ w.re := by
    have hre : |w.re - z₀.re| ≤ 1 / 2 := by
      calc
        |w.re - z₀.re| = |(w - z₀).re| := by simp
        _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
        _ = 1 / 2 := hw
    rw [hz₀_re] at hre
    linarith [(abs_le.mp hre).1]
  have hw_im : |w.im| + 2 ≤ 2 * (|T| + 2) := by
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
  have hLw : ‖DirichletCharacter.LFunction ψ w‖ ≤ 204 * ((q : ℝ) * (|T| + 2)) ^ 2 := by
    have hbd := norm_LFunction_re_ge_half_le hψ hw_re
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq_poly : (q : ℝ) + 48 * (q : ℝ) ^ 2 + 2 ≤ 51 * (q : ℝ) ^ 2 := by nlinarith
    have him_sq : (|w.im| + 2) ^ 2 ≤ 4 * (|T| + 2) ^ 2 := by
      calc
        (|w.im| + 2) ^ 2 ≤ (2 * (|T| + 2)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im
        _ = 4 * (|T| + 2) ^ 2 := by ring
    calc
      ‖DirichletCharacter.LFunction ψ w‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|w.im| + 2) ^ 2 := hbd
      _ ≤ (51 * (q : ℝ) ^ 2) * (4 * (|T| + 2) ^ 2) :=
        mul_le_mul hq_poly him_sq (sq_nonneg _) (by positivity)
      _ = 204 * ((q : ℝ) * (|T| + 2)) ^ 2 := by ring
  have hinv : ‖(DirichletCharacter.LFunction ψ z₀)⁻¹‖ ≤ 2 / η := by
    have hz₀_gt1 : 1 < z₀.re := by rw [hz₀_re]; linarith
    have h1 := norm_inv_LFunction_le_one_add_inv ψ hz₀_gt1
    rw [hz₀_re, show 1 + η - 1 = η by ring] at h1
    have h1_le : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
    have h2 : 1 + 1 / η ≤ 2 / η := by rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]; linarith
    linarith
  rw [div_eq_mul_inv, norm_mul]
  calc
    ‖DirichletCharacter.LFunction ψ w‖ * ‖(DirichletCharacter.LFunction ψ z₀)⁻¹‖
      ≤ (204 * ((q : ℝ) * (|T| + 2)) ^ 2) * (2 / η) :=
        mul_le_mul hLw hinv (norm_nonneg _) (by positivity)
    _ = M := by ring

private lemma landau_LFunction_center_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (T : ℝ) :
    -(logDeriv (DirichletCharacter.LFunction ψ) (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le
      (f := DirichletCharacter.LFunction ψ) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      (((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne
      (landau_LFunction_sphere_bound hψ hη_pos hη_le T)
      (fun ρ _ hρ_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hρ_zero)
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < (q : ℝ) * (|T| + 2) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η = (408 / η) * ((q : ℝ) * (|T| + 2)) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
    rw [hlogM]; ring
  rw [h4] at hlandau
  exact hlandau

/-- Landau's local logarithmic derivative estimate with one specified zero retained. -/
lemma landau_LFunction_center_sub_zero_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (T : ℝ)
    {ρ : ℂ} (hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (T : ℂ) * I) (1 / 4 : ℝ))
    (hρ_zero : DirichletCharacter.LFunction ψ ρ = 0) :
    -(logDeriv (DirichletCharacter.LFunction ψ) (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) -
        (((((1 + η : ℝ) : ℂ) + (T : ℂ) * I - ρ)⁻¹).re) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hρ_mem' : ρ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ_mem using 2
    norm_num
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := DirichletCharacter.LFunction ψ) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      (((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne
      (landau_LFunction_sphere_bound hψ hη_pos hη_le T)
      (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hw_zero)
      hρ_mem' hρ_zero
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < (q : ℝ) * (|T| + 2) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η = (408 / η) * ((q : ℝ) * (|T| + 2)) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
    rw [hlogM]; ring
  rw [h4] at hlandau
  exact hlandau

section LandauTheorem

/-- Reality of a character is preserved by induction to a multiple of its modulus. -/
theorem changeLevel_isReal {d q : ℕ} (hd : d ∣ q) {χ : DirichletCharacter ℂ d}
    (hreal : IsReal χ) : IsReal (DirichletCharacter.changeLevel hd χ) := by
  rw [isReal_iff_sq_eq_one] at hreal ⊢
  rw [← map_pow, hreal, map_one]

/-- Inducing two distinct primitive nonprincipal characters to a common modulus
preserves nonprincipality of both factors and of their product when the first is real. -/
theorem changeLevel_ne_one_of_distinct_primitive {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (hr₁ : IsReal χ₁) (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (hneq : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩) :
    let ψ₁ : DirichletCharacter ℂ (q₁ * q₂) := DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁
    let ψ₂ : DirichletCharacter ℂ (q₁ * q₂) := DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
    ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧ ψ₁ * ψ₂ ≠ 1 := by
  have : NeZero (q₁ * q₂) := inferInstance
  intro ψ₁ ψ₂
  have hψ₁ : ψ₁ ≠ 1 := by
    intro h
    have hc := conductor_changeLevel_of_isPrimitive (dvd_mul_right q₁ q₂) hp₁
    change ψ₁.conductor = q₁ at hc
    rw [h, DirichletCharacter.conductor_one] at hc
    have hq₁ : q₁ = 1 := hc.symm
    subst hq₁
    exact h₁ (DirichletCharacter.level_one χ₁)
  have hψ₂ : ψ₂ ≠ 1 := by
    intro h
    have hc := conductor_changeLevel_of_isPrimitive (dvd_mul_left q₂ q₁) hp₂
    change ψ₂.conductor = q₂ at hc
    rw [h, DirichletCharacter.conductor_one] at hc
    have hq₂ : q₂ = 1 := hc.symm
    subst hq₂
    exact h₂ (DirichletCharacter.level_one χ₂)
  refine ⟨hψ₁, hψ₂, fun hprod ↦ ?_⟩
  have hψ₁_sq : ψ₁ * ψ₁ = 1 := by
    have hsq := (isReal_iff_sq_eq_one ψ₁).mp (changeLevel_isReal (dvd_mul_right q₁ q₂) hr₁)
    rwa [← sq]
  have hψ_eq : ψ₁ = ψ₂ := by
    calc
      ψ₁ = ψ₁ * 1 := (mul_one ψ₁).symm
      _ = ψ₁ * (ψ₁ * ψ₂) := by rw [hprod]
      _ = (ψ₁ * ψ₁) * ψ₂ := by rw [mul_assoc]
      _ = 1 * ψ₂ := by rw [hψ₁_sq]
      _ = ψ₂ := one_mul ψ₂
  have hq_eq : q₁ = q₂ := by
    have hc₁ := conductor_changeLevel_of_isPrimitive (dvd_mul_right q₁ q₂) hp₁
    have hc₂ := conductor_changeLevel_of_isPrimitive (dvd_mul_left q₂ q₁) hp₂
    change ψ₁.conductor = q₁ at hc₁
    change ψ₂.conductor = q₂ at hc₂
    rw [← hc₁, hψ_eq, hc₂]
  subst hq_eq
  have hχ_eq : χ₁ = χ₂ :=
    DirichletCharacter.changeLevel_injective (dvd_mul_right q₁ q₁) hψ_eq
  exact hneq (congrArg (Sigma.mk q₁) hχ_eq)

private lemma four_char_term_nonneg {q : ℕ} [NeZero q] {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) {σ : ℝ} (_hσ : 1 < σ) (n : ℕ) :
    0 ≤ (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ ψ₁ k * (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ ψ₂ k * (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ (ψ₁ * ψ₂) k * (Λ k : ℂ)) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow_re : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
  have hterm : ∀ ψ : DirichletCharacter ℂ q,
      (LSeries.term (fun k ↦ ψ k * (Λ k : ℂ)) (σ : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-σ) * (ψ n).re := by
    intro ψ
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re]
    have heq : ψ n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * ψ n := by push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  have hterm_z : (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re = Λ n * (n : ℝ) ^ (-σ) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm_z, hterm ψ₁, hterm ψ₂, hterm (ψ₁ * ψ₂)]
  have him₁ : (ψ₁ n).im = 0 := hr₁ (n : ZMod q)
  have him₂ : (ψ₂ n).im = 0 := hr₂ (n : ZMod q)
  have hprod_re : ((ψ₁ * ψ₂) n).re = (ψ₁ n).re * (ψ₂ n).re := by
    change (ψ₁ (n : ZMod q) * ψ₂ (n : ZMod q)).re = _
    rw [Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
  have hfactor : Λ n * (n : ℝ) ^ (-σ) + Λ n * (n : ℝ) ^ (-σ) * (ψ₁ n).re +
      Λ n * (n : ℝ) ^ (-σ) * (ψ₂ n).re + Λ n * (n : ℝ) ^ (-σ) * ((ψ₁ * ψ₂) n).re =
      (Λ n * (n : ℝ) ^ (-σ)) * ((1 + (ψ₁ n).re) * (1 + (ψ₂ n).re)) := by
    rw [hprod_re]; ring
  rw [hfactor]
  have h1 : 0 ≤ 1 + (ψ₁ n).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (ψ₁ n)).trans (norm_char_le_one ψ₁ (n : ZMod q)))).1
    linarith
  have h2 : 0 ≤ 1 + (ψ₂ n).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (ψ₂ n)).trans (norm_char_le_one ψ₂ (n : ZMod q)))).1
    linarith
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
    (mul_nonneg h1 h2)

private lemma four_char_neg_logDeriv_nonneg {q : ℕ} [NeZero q]
    {ψ₁ ψ₂ : DirichletCharacter ℂ q} (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction ψ₁) (σ : ℂ) /
          DirichletCharacter.LFunction ψ₁ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction ψ₂) (σ : ℂ) /
          DirichletCharacter.LFunction ψ₂ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction (ψ₁ * ψ₂)) (σ : ℂ) /
          DirichletCharacter.LFunction (ψ₁ * ψ₂) (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  obtain ⟨hz_s, hz_eq⟩ := neg_logDeriv_riemannZeta_eq_LSeries hs
  obtain ⟨h1_s, h1_eq⟩ := neg_logDeriv_LFunction_eq_LSeries ψ₁ hs
  obtain ⟨h2_s, h2_eq⟩ := neg_logDeriv_LFunction_eq_LSeries ψ₂ hs
  obtain ⟨h12_s, h12_eq⟩ := neg_logDeriv_LFunction_eq_LSeries (ψ₁ * ψ₂) hs
  rw [hz_eq, h1_eq, h2_eq, h12_eq, LSeries, LSeries, LSeries, LSeries]
  have hz_re := (Complex.reCLM.hasSum hz_s.hasSum).tsum_eq.symm
  have h1_re := (Complex.reCLM.hasSum h1_s.hasSum).tsum_eq.symm
  have h2_re := (Complex.reCLM.hasSum h2_s.hasSum).tsum_eq.symm
  have h12_re := (Complex.reCLM.hasSum h12_s.hasSum).tsum_eq.symm
  simp only [Complex.reCLM_apply] at hz_re h1_re h2_re h12_re
  rw [hz_re, h1_re, h2_re, h12_re]
  have hz_sr : Summable fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum hz_s.hasSum).summable
  have h1_sr : Summable fun n ↦ (LSeries.term (fun k ↦ ψ₁ k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h1_s.hasSum).summable
  have h2_sr : Summable fun n ↦ (LSeries.term (fun k ↦ ψ₂ k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h2_s.hasSum).summable
  have h12_sr : Summable fun n ↦ (LSeries.term (fun k ↦ (ψ₁ * ψ₂) k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h12_s.hasSum).summable
  rw [← hz_sr.tsum_add h1_sr, ← (hz_sr.add h1_sr).tsum_add h2_sr,
    ← ((hz_sr.add h1_sr).add h2_sr).tsum_add h12_sr]
  exact tsum_nonneg fun n ↦ four_char_term_nonneg hr₁ hr₂ hσ n

/-- **Landau's two-character repulsion theorem**: there exists a universal constant `c_L > 0`
such that for any two distinct primitive real non-principal Dirichlet characters `χ₁` mod `q₁`
and `χ₂` mod `q₂`, if `L(β₁, χ₁) = 0` and `L(β₂, χ₂) = 0` with `0 < β₁, β₂`, then
`min β₁ β₂ < 1 - c_L / Real.log (q₁ * q₂ + 2)`. Equivalently, at most one primitive real
character has a real zero exceeding `1 - c_L / Real.log (q₁ * q₂ + 2)`. -/
theorem landau_two_characters :
    ∃ c_L : ℝ, 0 < c_L ∧ ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
      {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
      χ₁.IsPrimitive → χ₂.IsPrimitive →
      IsReal χ₁ → IsReal χ₂ → χ₁ ≠ 1 → χ₂ ≠ 1 →
      (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩ →
      ∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
        DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
        DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0 →
        min β₁ β₂ < 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := C_zeta / Real.log 2 + 120
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    exists_small_delta (Real.log 2 / 8) 408 K_const (1 / 192 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c_L : ℝ := δ / 32
  refine ⟨c_L, by positivity, fun {q₁ q₂} _ _ {χ₁ χ₂} hp₁ hp₂ hr₁ hr₂ h₁ h₂ hneq
      {β₁ β₂} _ _ hz₁ hz₂ ↦ ?_⟩
  by_contra hcontr
  push Not at hcontr
  have hβ₁_ge : 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) ≤ β₁ :=
    le_trans hcontr (min_le_left _ _)
  have hβ₂_ge : 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) ≤ β₂ :=
    le_trans hcontr (min_le_right _ _)
  have hβ₁_lt : β₁ < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one χ₁ (by simpa using hle) (Or.inl h₁) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one χ₂ (by simpa using hle) (Or.inl h₂) hz₂
  let q : ℕ := q₁ * q₂
  have : NeZero q := inferInstance
  let ψ₁ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁
  let ψ₂ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
  obtain ⟨hψ₁, hψ₂, hψ₁₂⟩ := changeLevel_ne_one_of_distinct_primitive hp₁ hp₂ hr₁ h₁ h₂ hneq
  have hrψ₁ : IsReal ψ₁ := changeLevel_isReal (dvd_mul_right q₁ q₂) hr₁
  have hrψ₂ : IsReal ψ₂ := changeLevel_isReal (dvd_mul_left q₂ q₁) hr₂
  have hψ₁_zero : DirichletCharacter.LFunction ψ₁ (β₁ : ℂ) = 0 := by
    dsimp only [ψ₁]
    rw [LFunction_changeLevel_eq (dvd_mul_right q₁ q₂) χ₁ (Or.inl h₁), hz₁, zero_mul]
  have hψ₂_zero : DirichletCharacter.LFunction ψ₂ (β₂ : ℂ) = 0 := by
    dsimp only [ψ₂]
    rw [LFunction_changeLevel_eq (dvd_mul_left q₂ q₁) χ₂ (Or.inl h₂), hz₂, zero_mul]
  have hq₁ : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq₂ : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hq : (1 : ℝ) ≤ q := by
    dsimp only [q]
    push_cast
    nlinarith
  let L : ℝ := Real.log ((q₁ : ℝ) * q₂ + 2)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have hfour := four_char_neg_logDeriv_nonneg hrψ₁ hrψ₂ hσ₀_gt1
  have hterm_z : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hq2_le : Real.log (2 * (q : ℝ)) ≤ 2 * L := by
    have hmul_le : 2 * (q : ℝ) ≤ ((q₁ : ℝ) * q₂ + 2) ^ 2 := by
      have : (q : ℝ) = (q₁ : ℝ) * q₂ := by dsimp only [q]; push_cast; ring
      rw [this]
      nlinarith
    calc
      Real.log (2 * (q : ℝ)) ≤ Real.log (((q₁ : ℝ) * q₂ + 2) ^ 2) :=
        Real.log_le_log (by positivity) hmul_le
      _ = 2 * L := by
          rw [Real.log_pow]
          push_cast
          ring
  have hlog408_le : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ (q₁ : ℝ) * q₂ + 2 :=
      (Real.log_le_sub_one_of_pos (by nlinarith)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * ((q₁ : ℝ) * q₂ + 2) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * ((q₁ : ℝ) * q₂ + 2) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q₁ : ℝ) * q₂ + 2)) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by nlinarith)
  have hmk_mem : ∀ β : ℝ, 1 - c_L / L ≤ β → β < 1 →
      (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) ∧
        (32 / 33) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
    intro β hβ_ge hβ_lt
    have hsub_hi : 1 + η - β ≤ (33 / 32) * η := by
      dsimp only [c_L, η] at hβ_ge ⊢
      rw [div_right_comm] at hβ_ge
      linarith
    have hmem : (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show (β : ℂ) - ((1 + η : ℝ) : ℂ) =
        ((β - (1 + η) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      linarith
    have hinv_ge : (32 / 33) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
      rw [show ((1 + η : ℝ) : ℂ) - (β : ℂ) = ((1 + η - β : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      calc
        (32 / 33) / η = ((33 / 32) * η)⁻¹ := by field_simp [hη_pos.ne']
        _ ≤ (1 + η - β)⁻¹ := inv_anti₀ (by linarith) hsub_hi
    exact ⟨hmem, hinv_ge⟩
  obtain ⟨hmem₁, hge₁⟩ := hmk_mem β₁ hβ₁_ge hβ₁_lt
  obtain ⟨hmem₂, hge₂⟩ := hmk_mem β₂ hβ₂_ge hβ₂_lt
  have hL1 := landau_LFunction_center_sub_zero_le hψ₁ hη_pos (by linarith) 0 (by simpa using hmem₁) hψ₁_zero
  have hL2 := landau_LFunction_center_sub_zero_le hψ₂ hη_pos (by linarith) 0 (by simpa using hmem₂) hψ₂_zero
  have hL12 := landau_LFunction_center_le hψ₁₂ hη_pos (by linarith) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hL1 hL2 hL12
  have hld_eq : ∀ ψ : DirichletCharacter ℂ q,
      (-deriv (DirichletCharacter.LFunction ψ) (σ₀ : ℂ) /
        DirichletCharacter.LFunction ψ (σ₀ : ℂ)).re =
        -(logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ)).re := by
    intro ψ
    rw [show -deriv (DirichletCharacter.LFunction ψ) (σ₀ : ℂ) /
        DirichletCharacter.LFunction ψ (σ₀ : ℂ) =
      -logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ) by
        rw [logDeriv_apply, neg_div]]
    rfl
  rw [hld_eq ψ₁, hld_eq ψ₂, hld_eq (ψ₁ * ψ₂)] at hfour
  have hq2_le' : Real.log ((q : ℝ) * 2) ≤ 2 * L := by rw [mul_comm]; exact hq2_le
  have hcomb : (32 / 33) / η + (32 / 33) / η ≤
      1 / η + C_zeta + 24 * Real.log (408 / δ) + 120 * L := by
    linarith [hfour, hterm_z, hL1, hL2, hL12, hge₁, hge₂, hq2_le', hlog408_le]
  have hη_inv : L / δ = 1 / η := by dsimp only [η]; rw [one_div_div]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_p1 : C_zeta + 120 * L ≤ K_const * L := by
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
      _ ≤ (1 / 192 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_p2_mul : 24 * Real.log (408 / δ) ≤ (1 / 8) / η := by
    have hmul : 24 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
      calc
        24 * (δ * Real.log (408 / δ)) ≤ 24 * (1 / 192 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 8 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      24 * Real.log (408 / δ) = (24 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have hcontra : (64 / 33 : ℝ) / η ≤ (5 / 4) / η := by
    have h1 : (32 / 33) / η + (32 / 33) / η = (64 / 33) / η := by ring
    have h2 : 1 / η + (1 / 8) / η + (1 / 8) / η = (5 / 4) / η := by ring
    linarith
  have hfinal : (64 / 33 : ℝ) ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_right hcontra hη_pos.le
    field_simp [hη_pos.ne'] at this
    linarith
  norm_num at hfinal

end LandauTheorem

#print axioms landau_two_characters
end AnalyticNumberTheory.DirichletLFunctions

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
