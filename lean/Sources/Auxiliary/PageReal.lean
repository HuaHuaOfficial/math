import PageLandau
-- Adapted from lixiang90/AnalyticNumberTheory-Lean.
open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions

section
variable {q : ℕ}
theorem card_dirichletCharacter_eq_totient [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
theorem conductor_pos [NeZero q] (χ : DirichletCharacter ℂ q) : 0 < χ.conductor :=
  Nat.pos_of_ne_zero χ.conductor_ne_zero

/-- Characterization of `χ.conductor = 1`: `χ` is principal if and only if its conductor is `1`. -/
theorem conductor_eq_one_iff [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.conductor = 1 ↔ χ = 1 :=
  χ.eq_one_iff_conductor_eq_one.symm

/-- Non-principal characters have conductor at least `3` (since modulus `2` has only the
principal character). -/
theorem three_le_conductor_of_ne_one [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    3 ≤ χ.conductor := by
  have hpos : 0 < χ.conductor := conductor_pos χ
  have hne1 : χ.conductor ≠ 1 := by rwa [ne_eq, conductor_eq_one_iff]
  have hne2 : χ.conductor ≠ 2 := by
    intro h2
    have h1 : χ.primitiveCharacter = 1 := by
      have hcard : Nat.totient 2 = 1 := by decide
      have hfc : Fintype.card (DirichletCharacter ℂ χ.conductor) = 1 := by
        have : NeZero χ.conductor := ⟨hpos.ne'⟩
        rw [card_dirichletCharacter_eq_totient, h2, hcard]
      have : Subsingleton (DirichletCharacter ℂ χ.conductor) :=
        Fintype.card_le_one_iff_subsingleton.mp hfc.le
      exact Subsingleton.elim χ.primitiveCharacter 1
    have hc := χ.primitiveCharacter_isPrimitive
    rw [DirichletCharacter.isPrimitive_def, h1,
      @DirichletCharacter.conductor_one ℂ _ χ.conductor ⟨hpos.ne'⟩] at hc
    omega
  omega

end
theorem page_real_only :
    ∃ c_P : ℝ, 0 < c_P ∧ ∀ Q : ℝ, 2 ≤ Q →
      ∃ exc : Σ q : ℕ, DirichletCharacter ℂ q,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → (q : ℝ) ≤ Q →
          ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive → IsReal χ → χ ≠ 1 →
            (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ exc →
            (∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
              DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) := by
  obtain ⟨c_L, hc_L, hlandau⟩ := landau_two_characters
  let c_P : ℝ := min (c_L / 2) (1 / 4)
  have hc_P_pos : 0 < c_P := lt_min (by positivity) (by norm_num)
  refine ⟨c_P, hc_P_pos, fun Q hQ ↦ ?_⟩
  have hLQ_ge1 : 1 ≤ Real.log (Q + 2) := by
    have hexp : Real.exp 1 ≤ Q + 2 := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hLQ_pos : 0 < Real.log (Q + 2) := lt_of_lt_of_le zero_lt_one hLQ_ge1
  have hcP_div : c_P / Real.log (Q + 2) ≤ 1 / 4 := by
    calc
      c_P / Real.log (Q + 2) ≤ (1 / 4) / 1 :=
          div_le_div₀ (by norm_num) (min_le_right _ _) zero_lt_one hLQ_ge1
      _ = 1 / 4 := div_one _
  by_cases hEx : ∃ (q₀ : ℕ) (_ : NeZero q₀), 2 ≤ q₀ ∧ (q₀ : ℝ) ≤ Q ∧
      ∃ χ₀ : DirichletCharacter ℂ q₀, χ₀.IsPrimitive ∧ IsReal χ₀ ∧ χ₀ ≠ 1 ∧
        ∃ β₀ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
          DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0
  · obtain ⟨q₀, hnz₀, hq₀_ge, hq₀_le, χ₀, hp₀, hr₀, hχ₀, β₀, hβ₀_mem, hβ₀_zero⟩ := hEx
    refine ⟨⟨q₀, χ₀⟩, fun {q} _ hq hqQ {χ} hp hr hχ hneq ↦ ?_⟩
    have hno : ∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      intro β hβ_mem hβ_zero
      have hsub_ge : (3 / 4 : ℝ) ≤ 1 - c_P / Real.log (Q + 2) := by
        have := sub_le_sub_left hcP_div 1
        linarith only [this]
      have hβ_pos : 0 < β := by linarith only [hβ_mem.1, hsub_ge]
      have hβ₀_pos : 0 < β₀ := by linarith only [hβ₀_mem.1, hsub_ge]
      have hmin := hlandau hp hp₀ hr hr₀ hχ hχ₀ hneq hβ_pos hβ₀_pos hβ_zero hβ₀_zero
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hq₀2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq₀_ge
      have hprod_le : (q : ℝ) * q₀ + 2 ≤ (Q + 2) ^ 2 := by nlinarith
      have hlog_le : Real.log ((q : ℝ) * q₀ + 2) ≤ 2 * Real.log (Q + 2) := by
        calc
          Real.log ((q : ℝ) * q₀ + 2) ≤ Real.log ((Q + 2) ^ 2) :=
              Real.log_le_log (by positivity) hprod_le
          _ = 2 * Real.log (Q + 2) := by rw [Real.log_pow]; ring
      have hcL_le : c_P / Real.log (Q + 2) ≤ c_L / Real.log ((q : ℝ) * q₀ + 2) := by
        calc
          c_P / Real.log (Q + 2) ≤ (c_L / 2) / Real.log (Q + 2) :=
              div_le_div_of_nonneg_right (min_le_left _ _) hLQ_pos.le
          _ = c_L / (2 * Real.log (Q + 2)) := by ring
          _ ≤ c_L / Real.log ((q : ℝ) * q₀ + 2) :=
              div_le_div_of_nonneg_left hc_L.le (Real.log_pos (by nlinarith)) hlog_le
      have hmin_ge : 1 - c_P / Real.log (Q + 2) ≤ min β β₀ := le_min hβ_mem.1 hβ₀_mem.1
      have hcL_sub : 1 - c_L / Real.log ((q : ℝ) * q₀ + 2) ≤ 1 - c_P / Real.log (Q + 2) :=
        sub_le_sub_left hcL_le 1
      linarith only [hmin, hcL_sub, hmin_ge]
    exact hno
  · refine ⟨⟨1, 1⟩, fun {q} _ hq hqQ {χ} hp hr hχ _ ↦ ?_⟩
    have hno : ∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      intro β hβ_mem hβ_zero
      exact hEx ⟨q, inferInstance, hq, hqQ, χ, hp, hr, hχ, β, hβ_mem, hβ_zero⟩
    exact hno

#print axioms page_real_only
end AnalyticNumberTheory.DirichletLFunctions
open Complex Filter Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

private noncomputable def levelEulerProduct {d : ℕ} (χ : DirichletCharacter ℂ d) (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - χ p * (p:ℂ)^(-s))

private theorem analyticAt_levelEulerProduct {d : ℕ} (χ : DirichletCharacter ℂ d) (q : ℕ) (s : ℂ) :
    AnalyticAt ℂ (levelEulerProduct χ q) s := by
  apply Differentiable.analyticAt
  intro w
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply (differentiableAt_const _).sub
  apply (differentiableAt_const _).mul
  exact differentiableAt_id.neg.const_cpow (Or.inl hp0)

private theorem levelEulerProduct_ne_zero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (q : ℕ)
    {s : ℂ} (hs : 0 < s.re) : levelEulerProduct χ q s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlt : ‖χ p * (p:ℂ)^(-s)‖ < 1 := calc
    _ ≤ ‖(p:ℂ)^(-s)‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_char_le_one _ _)
    _ < 1 := by
      rw [norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hs)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hlt
  exact hlt.false

/-- On the open critical strip changing the level preserves both the zero
condition and the analytic multiplicity. -/
theorem LFunction_changeLevel_strip_zero_order {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    (DirichletCharacter.LFunction (χ.changeLevel hdq) s = 0 ↔ DirichletCharacter.LFunction χ s = 0) ∧
    analyticOrderNatAt (DirichletCharacter.LFunction (χ.changeLevel hdq)) s =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  have hsne : s ≠ 1 := by rintro rfl; simp at hs1
  have he : DirichletCharacter.LFunction (χ.changeLevel hdq) =ᶠ[𝓝 s]
      (DirichletCharacter.LFunction χ * levelEulerProduct χ q) := by
    filter_upwards [isOpen_ne.mem_nhds hsne] with w hw using LFunction_changeLevel_eq hdq χ (Or.inr hw)
  have hp := levelEulerProduct_ne_zero χ q hs
  constructor
  · rw [he.eq_of_nhds, Pi.mul_apply, mul_eq_zero]
    exact or_iff_left hp
  · have hana : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
      have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {w : ℂ | w ≠ 1} :=
        fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)).differentiableWithinAt
      exact hd.analyticAt (isOpen_ne.mem_nhds hsne)
    simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hana (analyticAt_levelEulerProduct χ q s),
      (analyticAt_levelEulerProduct χ q s).analyticOrderAt_eq_zero.mpr hp, add_zero]

end AnalyticNumberTheory.DirichletLFunctions

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
