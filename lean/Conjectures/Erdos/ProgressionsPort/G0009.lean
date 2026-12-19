import Conjectures.Erdos.ProgressionsPort.G0000
import Conjectures.Erdos.ProgressionsPort.G0001
import Conjectures.Erdos.ProgressionsPort.G0002
import Conjectures.Erdos.ProgressionsPort.G0003
import Conjectures.Erdos.ProgressionsPort.G0004
import Conjectures.Erdos.ProgressionsPort.G0005

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPerturbationScaleLowerBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem polynomialPerturbationScale_inverse_le_exp {K M Q τ P : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hτ : 0 < τ) (hP : 0 ≤ P)
    (m : ℕ) (hm : (m : ℝ) ≤ Real.exp P)
    (hKP : K ≤ Real.exp P) (hMP : M ≤ Real.exp P) (hQP : Q ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) :
    (polynomialPerturbationScale K M Q τ m)⁻¹ ≤ Real.exp (6*P+8) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc
      _ = (2 : ℝ)^4 := by norm_num
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hm1 : (m : ℝ)+1 ≤ Real.exp (P+1) := by
    simpa only [add_comm] using one_add_le_exp_succ hP hm
  have hK1 := one_add_le_exp_succ hP hKP
  have hM1 := one_add_le_exp_succ hP hMP
  have hQ1 := one_add_le_exp_succ hP hQP
  apply inv_min_le_of_inv_le
  · simpa only [inv_one] using Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 6*P+8)
  · apply inv_min_le_of_inv_le
    · calc
        (1/(2*(1+K)*(1+M)))⁻¹ = 2*(1+K)*(1+M) := by simp
        _ ≤ Real.exp 1*Real.exp (P+1)*Real.exp (P+1) := by gcongr
        _ = Real.exp (2*P+3) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · calc
        (τ^2/(16*((m : ℝ)+1)^2*(1+Q)*(1+M)))⁻¹ =
            16*((m : ℝ)+1)^2*(1+Q)*(1+M)*(τ⁻¹)^2 := by
              rw [inv_div, div_eq_mul_inv, inv_pow]
        _ ≤ Real.exp 4*(Real.exp (P+1))^2*Real.exp (P+1)*Real.exp (P+1)*(Real.exp P)^2 := by
          gcongr
        _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

theorem polynomialPerturbationScale_log_inverse_le {K M Q τ P : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hτ : 0 < τ) (hP : 0 ≤ P)
    (m : ℕ) (hm : (m : ℝ) ≤ Real.exp P)
    (hKP : K ≤ Real.exp P) (hMP : M ≤ Real.exp P) (hQP : Q ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) :
    Real.log (polynomialPerturbationScale K M Q τ m)⁻¹ ≤ 6*P+8 :=
  (Real.log_le_log (inv_pos.mpr (polynomialPerturbationScale_spec hK hM hQ hτ m).1)
    (polynomialPerturbationScale_inverse_le_exp hK hM hQ hτ hP m hm hKP hMP hQP hτP)).trans_eq
    (Real.log_exp _)

end Erdos3

end

section

namespace Erdos3

theorem polynomialPerturbationScale_unit_inverse_le_exp
    {K Q τ Klog Qlog Tlog D : ℝ}
    (hKlog : 0 ≤ Klog) (hQlog : 0 ≤ Qlog) (hTlog : 0 ≤ Tlog) (hD : 0 ≤ D)
    (O : ℕ) (hO : (O : ℝ) ≤ D)
    (hK : K ≤ Real.exp Klog) (hQ : Q ≤ Real.exp Qlog)
    (hτ : τ⁻¹ ≤ Real.exp Tlog) (hτ0 : 0 < τ) (hQ0 : 0 ≤ Q) (hK0 : 0 ≤ K) :
    (polynomialPerturbationScale K 1 Q τ O)⁻¹ ≤
      Real.exp (2 * Klog + 2 * Qlog + 2 * Tlog + 2 * D + 20) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h32 : (32 : ℝ) ≤ Real.exp 5 := by
    calc
      _ = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hO1 : (O : ℝ) + 1 ≤ Real.exp D := by
    linarith [Real.add_one_le_exp D]
  have hK1 := one_add_le_exp_succ hKlog hK
  have hQ1 := one_add_le_exp_succ hQlog hQ
  unfold polynomialPerturbationScale
  apply inv_min_le_of_inv_le
  · simpa only [inv_one] using
      Real.one_le_exp_iff.mpr (by positivity :
        0 ≤ 2 * Klog + 2 * Qlog + 2 * Tlog + 2 * D + 20)
  · apply inv_min_le_of_inv_le
    · calc
        (1 / (2 * (1 + K) * (1 + 1 : ℝ)))⁻¹ = 4 * (1 + K) := by simp; ring
        _ ≤ Real.exp 2 * Real.exp (Klog + 1) := by gcongr
        _ = Real.exp (Klog + 3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · calc
        (τ ^ 2 / (16 * ((O : ℝ) + 1) ^ 2 * (1 + Q) * (1 + 1)))⁻¹ =
            32 * ((O : ℝ) + 1) ^ 2 * (1 + Q) * (τ⁻¹) ^ 2 := by
          rw [inv_div, div_eq_mul_inv, inv_pow]
          ring
        _ ≤ Real.exp 5 * (Real.exp D) ^ 2 * Real.exp (Qlog + 1) *
            (Real.exp Tlog) ^ 2 := by gcongr
        _ = Real.exp (2 * D + Qlog + 2 * Tlog + 6) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem polynomialPerturbationScale_unit_exp_lower
    {K Q τ Klog Qlog Tlog D : ℝ}
    (hK0 : 0 ≤ K) (hQ0 : 0 ≤ Q) (hτ0 : 0 < τ)
    (hKlog : 0 ≤ Klog) (hQlog : 0 ≤ Qlog) (hTlog : 0 ≤ Tlog) (hD : 0 ≤ D)
    (O : ℕ) (hO : (O : ℝ) ≤ D)
    (hK : K ≤ Real.exp Klog) (hQ : Q ≤ Real.exp Qlog)
    (hτ : τ⁻¹ ≤ Real.exp Tlog) :
    Real.exp (-(2 * Klog + 2 * Qlog + 2 * Tlog + 2 * D + 20)) ≤
      polynomialPerturbationScale K 1 Q τ O := by
  have hpos := (polynomialPerturbationScale_spec hK0 zero_le_one hQ0 hτ0 O).1
  have hinv := polynomialPerturbationScale_unit_inverse_le_exp
    hKlog hQlog hTlog hD O hO hK hQ hτ hτ0 hQ0 hK0
  have h := one_div_le_one_div_of_le (inv_pos.mpr hpos) hinv
  simpa only [one_div, inv_inv, ← Real.exp_neg] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedDualVector
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

noncomputable def uniformDualVector (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (x : Ω) : ℂ :=
  (Fintype.card Ω : ℂ) * star (f (Pi.single x 1))

omit [Nonempty Ω] in
theorem functional_eq_sum_coordinates (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (v : Ω → ℂ) :
    f v = ∑ x, v x * f (Pi.single x 1) := by
  calc
    _ = f (∑ x, Pi.single x (v x)) := by rw [Finset.univ_sum_single]
    _ = ∑ x, f (Pi.single x (v x)) := map_sum f _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      have h : Pi.single x (v x) = v x • Pi.single x (1 : ℂ) := by
        ext y
        by_cases hy : y = x <;> simp [hy]
      rw [h, map_smul, smul_eq_mul]

theorem functional_eq_uniform_inner (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (v : Ω → ℂ) :
    f v = 𝔼 x, v x * star (uniformDualVector f x) := by
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, functional_eq_sum_coordinates]
  simp only [uniformDualVector, star_mul, star_natCast, star_star]
  have hsum : (∑ x, v x * (f (Pi.single x 1) * (Fintype.card Ω : ℂ))) =
      (Fintype.card Ω : ℂ) * ∑ x, v x * f (Pi.single x 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum]
  field_simp

omit [Nonempty Ω] in
theorem uniformDualVector_norm (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (x : Ω) :
    ‖uniformDualVector f x‖ = (Fintype.card Ω : ℝ) * ‖f (Pi.single x 1)‖ := by
  simp [uniformDualVector]

omit [Nonempty Ω] in
theorem uniform_single_norm_mean (x : Ω) :
    (𝔼 y, ‖(Pi.single x (1 : ℂ) : Ω → ℂ) y‖) = 1 / (Fintype.card Ω : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  have hpoint : (fun y => ‖(Pi.single x (1 : ℂ) : Ω → ℂ) y‖) = Pi.single x (1 : ℝ) := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  rw [hpoint]
  simp

theorem uniformDualVector_self (f : (Ω → ℂ) →ₗ[ℂ] ℂ) :
    f (uniformDualVector f) = ((𝔼 x, ‖uniformDualVector f x‖ ^ 2) : ℝ) := by
  rw [functional_eq_uniform_inner]
  have hpoint (x : Ω) : uniformDualVector f x * star (uniformDualVector f x) =
      ((‖uniformDualVector f x‖ ^ 2 : ℝ) : ℂ) := by
    change uniformDualVector f x * (starRingEnd ℂ) (uniformDualVector f x) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpoint]
  simp [Fintype.expect_eq_sum_div_card]

theorem uniformDualVector_cap (X : Seminorm ℂ (Ω → ℂ))
    (f : (Ω → ℂ) →ₗ[ℂ] ℂ) {K tau : ℝ} (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (hdual : ∀ v, tau * ‖f v‖ ≤ X v) :
    ∀ x, ‖uniformDualVector f x‖ ≤ K / tau := by
  intro x
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hbound := (hdual (Pi.single x 1)).trans (hX (Pi.single x 1))
  rw [uniform_single_norm_mean] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound hcard.le
  have hcancel : (Fintype.card Ω : ℝ) * (K * (1 / (Fintype.card Ω : ℝ))) = K := by
    field_simp
  rw [hcancel] at hscaled
  apply (le_div_iff₀ htau).mpr
  rw [uniformDualVector_norm]
  nlinarith only [hscaled]

theorem uniformDualVector_detectable (X : Seminorm ℂ (Ω → ℂ))
    (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (b : Ω → ℂ) {M tau : ℝ}
    (hM : 0 < M) (htau : 0 < tau) (hb : ∀ x, ‖b x‖ ≤ M)
    (hfb : 1 < (f b).re) (hdual : ∀ v, tau * ‖f v‖ ≤ X v) :
    tau / M ^ 2 < X (uniformDualVector f) := by
  have hbMean : (𝔼 x, ‖b x‖ ^ 2) ≤ M ^ 2 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)).trans_eq
        (Finset.expect_const Finset.univ_nonempty (M ^ 2))
  have hself : ‖f (uniformDualVector f)‖ = 𝔼 x, ‖uniformDualVector f x‖ ^ 2 := by
    rw [uniformDualVector_self, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.expect_nonneg (fun x _ => sq_nonneg _))]
  have hcs := norm_expect_mul_star_sq_le b (uniformDualVector f)
  rw [← functional_eq_uniform_inner, ← hself] at hcs
  have hupper := mul_le_mul_of_nonneg_right hbMean (norm_nonneg (f (uniformDualVector f)))
  have hnorm : 1 < ‖f b‖ := hfb.trans_le (Complex.re_le_norm _)
  have hlarge : 1 < M ^ 2 * ‖f (uniformDualVector f)‖ := by
    nlinarith only [hcs, hupper, hnorm]
  have hscaled := mul_lt_mul_of_pos_left hlarge htau
  have hdom := mul_le_mul_of_nonneg_left (hdual (uniformDualVector f)) (sq_nonneg M)
  apply (div_lt_iff₀ (pow_pos hM 2)).mpr
  nlinarith only [hscaled, hdom]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable def weightedDualVector (p : FiniteProbabilityWeights Ω)
    (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (x : Ω) : ℂ :=
  star (f (Pi.single x 1)) / (p.weight x : ℂ)

theorem functional_eq_weighted_inner (p : FiniteProbabilityWeights Ω)
    (f : (Ω → ℂ) →ₗ[ℂ] ℂ)
    (hzero : ∀ x, p.weight x = 0 → f (Pi.single x 1) = 0) (v : Ω → ℂ) :
    f v = p.correlation v (weightedDualVector p f) := by
  rw [functional_eq_sum_coordinates, FiniteProbabilityWeights.correlation]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.weight x = 0
  · simp [weightedDualVector, hx, hzero x hx]
  · have hxC : (p.weight x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp only [weightedDualVector, star_div₀, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    field_simp

theorem weightedDualVector_norm (p : FiniteProbabilityWeights Ω)
    (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (x : Ω) :
    ‖weightedDualVector p f x‖ = ‖f (Pi.single x 1)‖ / p.weight x := by
  rw [weightedDualVector, norm_div, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (p.nonneg x)]

theorem modeling_dual_zero_weight (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (f : (Ω → ℂ) →ₗ[ℂ] ℂ) {K tau : ℝ}
    (htau : 0 < tau) (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdual : ∀ v, tau * ‖f v‖ ≤ X v) :
    ∀ x, p.weight x = 0 → f (Pi.single x 1) = 0 := by
  intro x hx
  have h := (hdual (Pi.single x 1)).trans (hX (Pi.single x 1))
  rw [p.mean_single_norm, hx, mul_zero] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (f (Pi.single x 1))]

theorem weightedDualVector_cap (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (f : (Ω → ℂ) →ₗ[ℂ] ℂ) {K tau : ℝ}
    (hK : 0 ≤ K) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdual : ∀ v, tau * ‖f v‖ ≤ X v) :
    ∀ x, ‖weightedDualVector p f x‖ ≤ K / tau := by
  intro x
  rw [weightedDualVector_norm]
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    exact div_nonneg hK htau.le
  · have h := (hdual (Pi.single x 1)).trans (hX (Pi.single x 1))
    rw [p.mean_single_norm] at h
    apply (div_le_iff₀ hx).mpr
    have h' : ‖f (Pi.single x 1)‖ ≤ (K * p.weight x) / tau :=
      (le_div_iff₀ htau).mpr (by nlinarith only [h])
    calc
      _ ≤ (K * p.weight x) / tau := h'
      _ = _ := by ring

theorem weightedDualVector_detectable (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (f : (Ω → ℂ) →ₗ[ℂ] ℂ) (b : Ω → ℂ) {M tau : ℝ}
    (hM : 0 < M) (htau : 0 < tau) (hb : ∀ x, ‖b x‖ ≤ M)
    (hfb : 1 < (f b).re) (hdual : ∀ v, tau * ‖f v‖ ≤ X v)
    (hzero : ∀ x, p.weight x = 0 → f (Pi.single x 1) = 0) :
    tau / M ^ 2 < X (weightedDualVector p f) := by
  have hbMean : p.mean (fun x => ‖b x‖ ^ 2) ≤ M ^ 2 :=
    (p.mean_mono (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)).trans_eq
      (p.mean_const (M ^ 2))
  have hself : ‖f (weightedDualVector p f)‖ =
      p.mean (fun x => ‖weightedDualVector p f x‖ ^ 2) := by
    rw [functional_eq_weighted_inner p f hzero, p.correlation_self,
      Complex.norm_real, Real.norm_of_nonneg (p.mean_nonneg (fun x => sq_nonneg _))]
  have hcs := p.norm_correlation_sq_le b (weightedDualVector p f)
  rw [← functional_eq_weighted_inner p f hzero, ← hself] at hcs
  have hupper := mul_le_mul_of_nonneg_right hbMean
    (norm_nonneg (f (weightedDualVector p f)))
  have hnorm : 1 < ‖f b‖ := hfb.trans_le (Complex.re_le_norm _)
  have hlarge : 1 < M ^ 2 * ‖f (weightedDualVector p f)‖ := by
    nlinarith only [hcs, hupper, hnorm]
  have hscaled := mul_lt_mul_of_pos_left hlarge htau
  have hdom := mul_le_mul_of_nonneg_left (hdual (weightedDualVector p f)) (sq_nonneg M)
  apply (div_lt_iff₀ (pow_pos hM 2)).mpr
  nlinarith only [hscaled, hdom]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalizedAverageScaleOrder
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def localizedAverageScale (rank : ℕ) (R epsilon : ℝ) : ℝ≥0 :=
  (min ((1 : ℝ) / (200 * (max rank 1 : ℕ)))
    (epsilon / (400 * (max rank 1 : ℕ) * (R + 1)))).toNNReal

theorem localizedAverageScale_spec (rank : ℕ) {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 < epsilon) :
    0 < localizedAverageScale rank R epsilon ∧
      localizedAverageScale rank R epsilon ≤ 1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      R * (400 * (max rank 1 : ℕ) * (localizedAverageScale rank R epsilon : ℝ)) ≤ epsilon := by
  let d : ℝ := (max rank 1 : ℕ)
  let r : ℝ := min (1 / (200 * d)) (epsilon / (400 * d * (R + 1)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hcast : (localizedAverageScale rank R epsilon : ℝ) = r := Real.coe_toNNReal r hr.le
  refine ⟨Real.toNNReal_pos.mpr hr, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    push_cast
    rw [hcast]
    have hdcast : max (rank : ℝ) 1 = d := by simp [d]
    rw [hdcast]
    have h : r ≤ 1 / (200 * d) := min_le_left _ _
    convert h using 1
    ring
  · rw [hcast]
    change R * (400 * d * r) ≤ epsilon
    have h : r * (400 * d * (R + 1)) ≤ epsilon :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_nonneg hr.le hd.le]

end Erdos3

end

section

namespace Erdos3

theorem localizedAverageScale_antitone_rank {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 ≤ epsilon) :
    Antitone (fun rank : ℕ => localizedAverageScale rank R epsilon) := by
  intro a b hab
  have hd : (max a 1 : ℕ) ≤ max b 1 := max_le_max hab le_rfl
  have hdR : ((max a 1 : ℕ) : ℝ) ≤ (max b 1 : ℕ) := by exact_mod_cast hd
  unfold localizedAverageScale
  apply Real.toNNReal_mono
  apply min_le_min
  · apply one_div_le_one_div_of_le (by positivity)
    gcongr
  · apply div_le_div_of_nonneg_left hepsilon (by positivity)
    gcongr

theorem localizedAverageScale_le_one (rank : ℕ) {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 < epsilon) :
    localizedAverageScale rank R epsilon ≤ 1 := by
  apply (localizedAverageScale_spec rank hR hepsilon).2.1.trans
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (show 1 ≤ 100 * (2 * max rank 1) by omega)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteApproximationComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem indicator_comparison_le {I lower upper a b W : ℝ}
    (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : b ≤ W) (hlo : lower ≤ I) (hhi : I ≤ upper) :
    I * (a - b) ≤ upper * (a - b) + W * (upper - lower) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) ha,
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hhi),
    mul_nonneg hW (sub_nonneg.mpr hlo)]

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem mean_indicator_comparison_le (S : Finset G) (f g lower upper : G → ℝ)
    {W epsilon gamma : ℝ} (hW : 0 ≤ W) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hsand : ∀ x, lower x ≤ (if x ∈ S then (1 : ℝ) else 0) ∧
      (if x ∈ S then (1 : ℝ) else 0) ≤ upper x)
    (hmean : (𝔼 x, upper x * (f x - g x)) ≤ epsilon)
    (hgap : (𝔼 x, (upper x - lower x)) ≤ gamma) :
    (𝔼 x, if x ∈ S then f x - g x else 0) ≤ epsilon + W * gamma := by
  calc
    _ ≤ 𝔼 x, (upper x * (f x - g x) + W * (upper x - lower x)) := by
      apply Finset.expect_le_expect
      intro x _
      have h := indicator_comparison_le hW (hf x) (hg x) (hsand x).1 (hsand x).2
      simpa only [ite_mul, one_mul, zero_mul] using h
    _ = (𝔼 x, upper x * (f x - g x)) + W * (𝔼 x, (upper x - lower x)) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    _ ≤ _ := add_le_add hmean (mul_le_mul_of_nonneg_left hgap hW)

theorem local_average_le_of_approximation (S : Finset G) (hS : S.Nonempty)
    (f g lower upper : G → ℝ) {W epsilon kappa : ℝ}
    (hW : 0 ≤ W) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hsand : ∀ x, lower x ≤ (if x ∈ S then (1 : ℝ) else 0) ∧
      (if x ∈ S then (1 : ℝ) else 0) ≤ upper x)
    (hmean : (𝔼 x, upper x * (f x - g x)) ≤ epsilon)
    (hgap : (𝔼 x, (upper x - lower x)) ≤ kappa * ((S.card : ℝ) / Fintype.card G)) :
    (𝔼 x ∈ S, (f x - g x)) ≤ (Fintype.card G : ℝ) / S.card * epsilon + W * kappa := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hGc : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast hS.card_pos.trans_le (Finset.card_le_univ S)
  have h := mean_indicator_comparison_le S f g lower upper hW hf hg hsand hmean hgap
  have heq : (𝔼 x, if x ∈ S then f x - g x else 0) =
      (S.card : ℝ) / Fintype.card G * (𝔼 x ∈ S, (f x - g x)) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.card_mul_expect S (fun x => f x - g x)]
    ring
  rw [heq] at h
  calc
    _ = ((Fintype.card G : ℝ) / S.card) *
        (((S.card : ℝ) / Fintype.card G) * (𝔼 x ∈ S, (f x - g x))) := by
      field_simp
    _ ≤ ((Fintype.card G : ℝ) / S.card) *
        (epsilon + W * (kappa * ((S.card : ℝ) / Fintype.card G))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteShellSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_le_local_sum_add_shell {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L U : Finset ι) (hLU : L ⊆ U) (f : ι → ℝ) {M : ℝ}
    (hsupport : ∀ x, x ∉ U → f x = 0) (hf : ∀ x, f x ≤ M) :
    (∑ x, f x) ≤ (∑ x ∈ L, f x) + M * ((U.card : ℝ) - L.card) := by
  have hpoint (x : ι) : f x ≤ (if x ∈ L then f x else 0) +
      M * ((if x ∈ U then 1 else 0) - (if x ∈ L then 1 else 0)) := by
    by_cases hxL : x ∈ L
    · simp [hxL, hLU hxL]
    · by_cases hxU : x ∈ U
      · simpa only [hxL, hxU, ite_false, ite_true, sub_zero, mul_one, zero_add] using hf x
      · simp [hxL, hxU, hsupport x hxU]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset ι)) => hpoint x)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MassConvolution
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [DecidableEq G]

noncomputable def realUniformMass (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

theorem realUniformMass_nonneg (A : Finset G) (x : G) : 0 ≤ realUniformMass A x := by
  unfold realUniformMass
  split_ifs <;> positivity

theorem sum_realUniformMass [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    ∑ x, realUniformMass A x = 1 := by
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [realUniformMass, hcard]

theorem uniformMass_translation_le_shell [Fintype G] [AddCommGroup G]
    (A I O : Finset G) (t : G)
    (hinner : ∀ x ∈ I, x ∈ A ∧ x - t ∈ A)
    (houter : ∀ x, x ∈ A ∨ x - t ∈ A → x ∈ O) :
    ∑ x, |realUniformMass A (x - t) - realUniformMass A x| ≤
      ((O.card : ℝ) - I.card) / A.card := by
  have hpoint (x : G) :
      |realUniformMass A (x - t) - realUniformMass A x| ≤
        (if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
          (if x ∈ I then (A.card : ℝ)⁻¹ else 0) := by
    by_cases hi : x ∈ I
    · obtain ⟨ha, ht⟩ := hinner x hi
      have ho := houter x (Or.inl ha)
      simp [realUniformMass, hi, ho, ha, ht]
    · by_cases ha : x ∈ A <;> by_cases ht : x - t ∈ A
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inr ht)
        simp [realUniformMass, hi, ho, ha, ht]
      · simp only [realUniformMass, ha, ht, hi, ite_false, sub_zero, abs_zero]
        split_ifs <;> positivity
  calc
    _ ≤ ∑ x, ((if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
        (if x ∈ I then (A.card : ℝ)⁻¹ else 0)) := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by simp [Finset.sum_sub_distrib, div_eq_mul_inv, sub_mul]

end Erdos3

end

section

open Finset
open scoped BigOperators

namespace Erdos3

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def massConvolution (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, f y * g (x - y)

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem realUniformMass_apply_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    realUniformMass A x = (A.card : ℝ)⁻¹ := by
  simp [realUniformMass, hx]

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem realUniformMass_apply_not_mem {A : Finset G} {x : G} (hx : x ∉ A) :
    realUniformMass A x = 0 := by
  simp [realUniformMass, hx]

omit [AddCommGroup G] [Fintype G] in
theorem realUniformMass_ne_zero_iff {A : Finset G} (hA : A.Nonempty) (x : G) :
    realUniformMass A x ≠ 0 ↔ x ∈ A := by
  unfold realUniformMass
  split_ifs with hx
  · simp [hx, hA.card_ne_zero]
  · simp [hx]

omit [DecidableEq G] in
theorem massConvolution_nonneg {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : G) :
    0 ≤ massConvolution f g z := by
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x) (hg (z - x))

omit [DecidableEq G] in

theorem massConvolution_comm (f g : G → ℝ) :
    massConvolution f g = massConvolution g f := by
  funext x
  rw [massConvolution, massConvolution]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp [mul_comm]

omit [DecidableEq G] in

theorem sum_massConvolution (f g : G → ℝ) :
    ∑ x : G, massConvolution f g x = (∑ x : G, f x) * ∑ x : G, g x := by
  simp_rw [massConvolution, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ by simp

def convolutionPower (f : G → ℝ) : ℕ → G → ℝ
  | 0 => realUniformMass {0}
  | n + 1 => massConvolution (convolutionPower f n) f

@[simp] theorem convolutionPower_zero (f : G → ℝ) :
    convolutionPower f 0 = realUniformMass {0} := rfl

@[simp] theorem convolutionPower_succ (f : G → ℝ) (n : ℕ) :
    convolutionPower f (n + 1) =
      massConvolution (convolutionPower f n) f := rfl

theorem convolutionPower_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ n x, 0 ≤ convolutionPower f n x := by
  intro n
  induction n with
  | zero =>
      exact realUniformMass_nonneg {0}
  | succ n ihn =>
      exact massConvolution_nonneg ihn hf

theorem sum_convolutionPower {f : G → ℝ} (hf : ∑ x : G, f x = 1) :
    ∀ n, ∑ x : G, convolutionPower f n x = 1 := by
  intro n
  induction n with
  | zero =>
      exact sum_realUniformMass (Finset.singleton_nonempty 0)
  | succ n ihn =>
      rw [convolutionPower_succ, sum_massConvolution, ihn, hf, one_mul]

end

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.LocalizedAverageScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem localizedAverageScale_exp_lower (rank : ℕ) {W A E : ℝ}
    (hW : 0 ≤ W) (hWA : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    Real.exp (-((rank : ℝ) + A + E + 1600)) ≤
      (localizedAverageScale rank W (Real.exp (-E) / 2) : ℝ) := by
  let m : ℝ := (max rank 1 : ℕ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmexp : m ≤ Real.exp (rank : ℝ) := by
    apply le_trans _ (Real.add_one_le_exp (rank : ℝ))
    dsimp [m]
    exact_mod_cast (show max rank 1 ≤ rank + 1 by omega)
  have hWexp : W + 1 ≤ 2 * Real.exp A := by
    linarith [Real.one_le_exp hA]
  have hden : 800 * m * (W + 1) ≤ Real.exp ((rank : ℝ) + A + 1600) := by
    calc
      _ ≤ 800 * Real.exp (rank : ℝ) * (2 * Real.exp A) := by gcongr
      _ = 1600 * Real.exp ((rank : ℝ) + A) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp 1600 * Real.exp ((rank : ℝ) + A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp 1600]
      _ = Real.exp ((rank : ℝ) + A + 1600) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hscaled : Real.exp (-((rank : ℝ) + A + E + 1600)) *
      (800 * m * (W + 1)) ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp (-((rank : ℝ) + A + E + 1600)) *
          Real.exp ((rank : ℝ) + A + 1600) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmin : 0 ≤ min (1 / (200 * m)) ((Real.exp (-E) / 2) / (400 * m * (W + 1))) := by
    exact le_of_lt (lt_min (by positivity) (by positivity))
  change Real.exp (-((rank : ℝ) + A + E + 1600)) ≤
    ((min (1 / (200 * m)) ((Real.exp (-E) / 2) / (400 * m * (W + 1)))).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ hmin]
  apply le_min
  · apply (le_div_iff₀ (by positivity : 0 < 200 * m)).mpr
    have hsmall : 200 * m ≤ 800 * m * (W + 1) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg _)).trans
      (hscaled.trans (Real.exp_le_one_iff.mpr (by linarith)))
  · rw [div_div, show 2 * (400 * m * (W + 1)) = 800 * m * (W + 1) by ring]
    exact (le_div_iff₀ (by positivity)).mpr hscaled

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UniformExternalNetScalarBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_uniformExternalNetScalarBudget (netExponent localExponent : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p ε : ℝ, 0 ≤ p → 0 < ε → ε ≤ 1 →
      ∃ q : ℝ, 0 ≤ q ∧ p ≤ q ∧ Real.log (1 / ε) ≤ q ∧
        (p + Real.log (1 / (ε / 3)) + netExponent) ^ netExponent ≤ q ∧
        (q + localExponent) ^ localExponent ≤ (p + Real.log (1 / ε) + C) ^ C := by
  let P : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + Polynomial.C netExponent + 3) ^ netExponent +
      3 + Polynomial.C localExponent) ^ localExponent
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p ε hp hε hε1
  have hlog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε).2 hε1)
  have hlogThree : Real.log (1 / (ε / 3)) = Real.log (1 / ε) + Real.log 3 := by
    rw [show (1 : ℝ) / (ε / 3) = (1 / ε) * 3 by field_simp]
    exact Real.log_mul (by positivity) (by norm_num)
  have hthree : Real.log (3 : ℝ) ≤ 3 := Real.log_le_self (by norm_num)
  have hthree0 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  let x := p + Real.log (1 / ε)
  have hx : 0 ≤ x := add_nonneg hp hlog
  let q := x + (x + netExponent + 3) ^ netExponent + 3
  have hpower : 0 ≤ (x + netExponent + 3) ^ netExponent := by positivity
  refine ⟨q, by dsimp [q]; positivity, ?_, ?_, ?_, ?_⟩
  · dsimp [q, x]
    linarith only [hlog, hpower]
  · dsimp [q, x]
    linarith only [hp, hpower]
  · have hbase0 : 0 ≤ p + Real.log (1 / (ε / 3)) + netExponent := by
      rw [hlogThree]
      positivity
    have hbase : p + Real.log (1 / (ε / 3)) + netExponent ≤
        x + netExponent + 3 := by
      rw [hlogThree]
      dsimp [x]
      linarith only [hthree]
    exact (pow_le_pow_left₀ hbase0 hbase netExponent).trans (by dsimp [q]; linarith)
  · simpa [P, q, x, Polynomial.eval₂_pow] using hbudget x hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MomentEvaluationBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def momentWeightBound (m : ℕ) : ℕ := (m + 1) * (m * m + 1) ^ m

theorem momentWeightBound_pos (m : ℕ) : 0 < momentWeightBound m := by
  unfold momentWeightBound
  positivity

theorem norm_momentWeight_le {m : ℕ} (z : Fin (m * m + 1)) (j : Fin m) :
    ‖(z.val : ℂ) ^ j.val‖ ≤ ((m * m + 1) ^ m : ℕ) := by
  rw [norm_pow, Complex.norm_natCast]
  have hz : (z.val : ℝ) ≤ (m * m + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt z.isLt)
  calc
    _ ≤ ((m * m + 1 : ℕ) : ℝ) ^ j.val := pow_le_pow_left₀ (Nat.cast_nonneg _) hz _
    _ ≤ ((m * m + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast (Nat.le_add_left 1 (m * m))) (Nat.le_of_lt j.isLt)
    _ = _ := by norm_cast

noncomputable def momentLinear {m : ℕ} (v : Fin m → ℂ) (z : Fin (m * m + 1)) : ℂ :=
  ∑ j, v j * (z.val : ℂ) ^ j.val

theorem norm_momentLinear_le {m : ℕ} (v : Fin m → ℂ) (z : Fin (m * m + 1))
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) :
    ‖momentLinear v z‖ ≤ (momentWeightBound m : ℝ) * M := by
  calc
    _ ≤ ∑ j, ‖v j‖ * ‖(z.val : ℂ) ^ j.val‖ := by
      simpa only [momentLinear, norm_mul] using norm_sum_le (s := Finset.univ)
        (f := fun j => v j * (z.val : ℂ) ^ j.val)
    _ ≤ ∑ _j : Fin m, M * (((m * m + 1) ^ m : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul (hv j) (norm_momentWeight_le z j) (norm_nonneg _) hM)
    _ ≤ (momentWeightBound m : ℝ) * M := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, momentWeightBound]
      push_cast
      nlinarith [mul_nonneg hM (pow_nonneg (by positivity : (0 : ℝ) ≤ m * m + 1) m)]

theorem momentLinear_lipschitz {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → ℂ) {K : ℝ≥0} (hf : ∀ j, LipschitzWith K (f j))
    (z : Fin (m * m + 1)) :
    LipschitzWith ((momentWeightBound m : ℝ≥0) * K) (fun x => momentLinear (fun j => f j x) z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have heq : momentLinear (fun j => f j x) z - momentLinear (fun j => f j y) z =
      momentLinear (fun j => f j x - f j y) z := by
    simp only [momentLinear, Finset.sum_sub_distrib, sub_mul]
  rw [heq]
  calc
    _ ≤ (momentWeightBound m : ℝ) * ((K : ℝ) * dist x y) :=
      norm_momentLinear_le _ z (by positivity)
        (fun j => by simpa only [dist_eq_norm] using (hf j).dist_le_mul x y)
    _ = _ := by push_cast; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.VerticalDecompositionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def centralActionBudget (p : ℝ) : ℝ := (p + 3) ^ 9 + 2 * p + 2

def verticalDecompositionBudget (p : ℝ) : ℝ :=
  let q := centralActionBudget p
  2 * q * (2 * q + 2) ^ 4 + ((2 * q + 2) ^ 4 + q + (p + 3) ^ 5 + 2) ^ 4

theorem centralActionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ centralActionBudget p := by
  unfold centralActionBudget
  positivity

theorem le_centralActionBudget {p : ℝ} (hp : 0 ≤ p) : p ≤ centralActionBudget p := by
  have h : 0 ≤ (p + 3) ^ 9 := by positivity
  unfold centralActionBudget
  linarith

theorem verticalDecompositionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ verticalDecompositionBudget p := by
  unfold verticalDecompositionBudget
  have := centralActionBudget_nonneg hp
  positivity

theorem exists_verticalDecompositionBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → verticalDecompositionBudget p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + 3) ^ 9 + 2 * Polynomial.X + 2
  let P : Polynomial ℕ :=
    2 * Q * (2 * Q + 2) ^ 4 + ((2 * Q + 2) ^ 4 + Q + (Polynomial.X + 3) ^ 5 + 2) ^ 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [P, Q, verticalDecompositionBudget, centralActionBudget,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SymmetricEvaluationMetric
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def symmetricEvaluationLip (m : ℕ) (K : ℝ≥0) : ℝ≥0 :=
  m * ((momentWeightBound m : ℝ≥0) * K) * (momentWeightBound m : ℝ≥0) ^ m

theorem symmetricEvaluation_metric {m : ℕ} {I X : Type*} [PseudoMetricSpace X]
    (f : Fin m → I → X → ℂ) {K : ℝ≥0}
    (hf : ∀ i j, LipschitzWith K (f i j)) (hn : ∀ i j x, ‖f i j x‖ ≤ 1)
    (k : SymmetricEvaluationIndex m I) :
    (∀ x, ‖symmetricEvaluation (fun i j => f i j x) k‖ ≤ (momentWeightBound m : ℝ) ^ m) ∧
      LipschitzWith (symmetricEvaluationLip m K)
        (fun x => symmetricEvaluation (fun i j => f i j x) k) := by
  have hB : (1 : ℝ≥0) ≤ momentWeightBound m := by exact_mod_cast momentWeightBound_pos m
  have h := bounded_lipschitz_fintype_prod
    (fun i x => momentLinear (fun j => f i (k.1 j) x) k.2) hB
    (fun i => momentLinear_lipschitz _ (fun j => hf i (k.1 j)) k.2)
    (fun i x => by simpa only [mul_one, NNReal.coe_natCast] using
      norm_momentLinear_le (fun j => f i (k.1 j) x) k.2 zero_le_one (fun j => hn i (k.1 j) x))
  simpa only [Fintype.card_fin, symmetricEvaluationLip, NNReal.coe_natCast,
    symmetricEvaluation, momentProduct, momentLinear] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InvariantUnitFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def symmetricEvaluationRadius (m n : ℕ) : ℝ≥0 :=
  ⟨momentLowerConstant m / (n + 1 : ℝ) ^ m, by
    have := momentLowerConstant_pos m
    positivity⟩

theorem symmetricEvaluationRadius_pos (m n : ℕ) : 0 < symmetricEvaluationRadius m n := by
  change 0 < momentLowerConstant m / (n + 1 : ℝ) ^ m
  have := momentLowerConstant_pos m
  positivity

noncomputable def symmetricUnitFamilyLip (m n : ℕ) (K : ℝ≥0) : ℝ≥0 :=
  2 / symmetricEvaluationRadius m n *
    ((n ^ m * (m * m + 1) + 1 : ℝ≥0) * symmetricEvaluationLip m K)

theorem exists_symmetric_unit_family {m : ℕ} {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (f : Fin m → I → X → ℂ) {K : ℝ≥0}
    (hf : ∀ i j, LipschitzWith K (f i j))
    (hunit : ∀ i x, ∑ j, ‖f i j x‖ ^ 2 = 1) :
    ∃ g : SymmetricEvaluationIndex m I → X → ℂ,
      (∀ x, ∑ k, ‖g k x‖ ^ 2 = 1) ∧ (∀ k x, ‖g k x‖ ≤ 1) ∧
      (∀ k, LipschitzWith (symmetricUnitFamilyLip m (Fintype.card I) K) (g k)) ∧
      ∀ x y (c : ℂ) (e : Equiv.Perm (Fin m)), ‖c‖ = 1 →
        (∀ i j, f i j x = c * f (e i) j y) → ∀ k, g k x = c ^ m * g k y := by
  have hnorm (i j x) : ‖f i j x‖ ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => ‖f i j x‖ ^ 2) (fun j _ => sq_nonneg ‖f i j x‖) (Finset.mem_univ j)
    rw [hunit] at h
    nlinarith [norm_nonneg (f i j x)]
  let u (k : SymmetricEvaluationIndex m I) (x : X) := symmetricEvaluation (fun i j => f i j x) k
  have hlower (x) : ∃ k, (symmetricEvaluationRadius m (Fintype.card I) : ℝ) ≤ ‖u k x‖ :=
    symmetricEvaluation_lower (fun i j => f i j x) (fun i => hunit i x)
  obtain ⟨g, hgunit, hgnorm, hglip, hgphase⟩ := exists_normalized_complex_family u
    (symmetricEvaluationRadius_pos m (Fintype.card I))
    (fun k => (symmetricEvaluation_metric f hf hnorm k).2) hlower
  refine ⟨g, hgunit, hgnorm, ?_, ?_⟩
  · intro k
    simpa only [symmetricUnitFamilyLip, symmetricEvaluationIndex_card,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hglip k
  · intro x y c e hc hxy k
    apply hgphase x y (c ^ m) (by rw [norm_pow, hc, one_pow]) _ k
    intro a
    change symmetricEvaluation (fun i j => f i j x) a =
      c ^ m * symmetricEvaluation (fun i j => f i j y) a
    simp_rw [hxy]
    rw [symmetricEvaluation_const_mul]
    exact congrArg (fun z => c ^ m * z)
      (congrFun (symmetricEvaluation_permute (fun i j => f i j y) e) a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_invariant_unit_family {Γ I X : Type*} [Group Γ] [Fintype Γ]
    [Fintype I] [PseudoMetricSpace X] [MulAction Γ X]
    (f : I → X → ℂ) {K A : ℝ≥0} (hf : ∀ j, LipschitzWith K (f j))
    (hunit : ∀ x, ∑ j, ‖f j x‖ ^ 2 = 1)
    (hact : ∀ a : Γ, LipschitzWith A (fun x : X => a • x)) :
    ∃ g : SymmetricEvaluationIndex (Fintype.card Γ) I → X → ℂ,
      (∀ x, ∑ k, ‖g k x‖ ^ 2 = 1) ∧ (∀ k x, ‖g k x‖ ≤ 1) ∧
      (∀ k, LipschitzWith
        (symmetricUnitFamilyLip (Fintype.card Γ) (Fintype.card I) (K * A)) (g k)) ∧
      (∀ a : Γ, ∀ k x, g k (a • x) = g k x) ∧
      ∀ x y (c : ℂ), ‖c‖ = 1 → (∀ a : Γ, ∀ j, f j (a • x) = c * f j (a • y)) →
        ∀ k, g k x = c ^ Fintype.card Γ * g k y := by
  classical
  let e := (Fintype.equivFin Γ).symm
  let F (i : Fin (Fintype.card Γ)) (j : I) (x : X) := f j (e i • x)
  obtain ⟨g, hgunit, hgnorm, hglip, hgphase⟩ := exists_symmetric_unit_family F
    (fun i j => (hf j).comp (hact (e i))) (fun i x => hunit (e i • x))
  refine ⟨g, hgunit, hgnorm, hglip, ?_, ?_⟩
  · intro a k x
    let ε : Equiv.Perm (Fin (Fintype.card Γ)) := e.trans ((Equiv.mulRight a).trans e.symm)
    have he (i) : e (ε i) = e i * a := by simp [ε]
    have h := hgphase (a • x) x 1 ε (by simp) (fun i j => by
      change f j (e i • (a • x)) = 1 * f j (e (ε i) • x)
      rw [he, mul_smul, one_mul]) k
    simpa only [one_pow, one_mul] using h
  · intro x y c hc hxy k
    exact hgphase x y c (Equiv.refl _) hc (fun i j => hxy (e i) j) k

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SymmetricUnitBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def symmetricUnitConstant (m : ℕ) : ℕ :=
  ⌈2 / momentLowerConstant m⌉₊ + m * m + 2 + (m + 1) * momentWeightBound m

noncomputable def symmetricUnitBudget (m : ℕ) (p : ℝ) : ℝ :=
  (2 * m + 2 : ℝ) * (p + 1) + symmetricUnitConstant m

theorem symmetricUnitBudget_bounds (m n : ℕ) (K : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) :
    ((n ^ m * (m * m + 1) : ℕ) : ℝ) ≤ Real.exp (symmetricUnitBudget m p) ∧
      (symmetricUnitFamilyLip m n K : ℝ) ≤ Real.exp (symmetricUnitBudget m p) := by
  let D := ⌈2 / momentLowerConstant m⌉₊
  let B := momentWeightBound m
  have hc := momentLowerConstant_pos m
  have hnplus : (n + 1 : ℝ) ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp := Real.one_le_exp hp
    nlinarith
  have hnpow : (n : ℝ) ^ m ≤ Real.exp ((m : ℝ) * p) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg n) hn m
  have hnpowplus : (n + 1 : ℝ) ^ m ≤ Real.exp ((m : ℝ) * (p + 1)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) hnplus m
  have hd : 2 / momentLowerConstant m ≤ Real.exp D :=
    (Nat.le_ceil _).trans (by linarith [Real.add_one_le_exp (D : ℝ)])
  have hout : (n : ℝ) ^ m * (m * m + 1) + 1 ≤ Real.exp ((m : ℝ) * p + (m * m + 2)) := by
    rw [Real.exp_add]
    have hcoef : (m * m + 2 : ℝ) ≤ Real.exp (m * m + 2 : ℝ) := by
      linarith [Real.add_one_le_exp (m * m + 2 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hnpow (by positivity : (0 : ℝ) ≤ m * m + 1)
    have heone := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg m) hp)
    nlinarith
  have hradius : 2 / (symmetricEvaluationRadius m n : ℝ) ≤
      Real.exp ((D : ℝ) + m * (p + 1)) := by
    change 2 / (momentLowerConstant m / (n + 1 : ℝ) ^ m) ≤ _
    rw [Real.exp_add]
    calc
      _ = (2 / momentLowerConstant m) * (n + 1 : ℝ) ^ m := by field_simp
      _ ≤ _ := mul_le_mul hd hnpowplus (by positivity) (Real.exp_pos _).le
  have hB : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
  have hBpow : (B : ℝ) ^ (m + 1) ≤ Real.exp ((m + 1 : ℝ) * B) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg B) hB (m + 1)
    rw [← Real.exp_nat_mul] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hraw : (symmetricEvaluationLip m K : ℝ) ≤
      Real.exp ((m : ℝ) + (m + 1) * B + p) := by
    change (m : ℝ) * ((B : ℝ) * K) * (B : ℝ) ^ m ≤ _
    rw [Real.exp_add, Real.exp_add]
    calc
      _ = (m : ℝ) * (B : ℝ) ^ (m + 1) * K := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul
        (by linarith [Real.add_one_le_exp (m : ℝ)]) hBpow (by positivity) (Real.exp_pos _).le)
        hK K.coe_nonneg (by positivity)
  have htotal : (symmetricUnitFamilyLip m n K : ℝ) ≤ Real.exp
      ((D : ℝ) + m * (p + 1) + (m * p + (m * m + 2)) + (m + (m + 1) * B + p)) := by
    change (2 / (symmetricEvaluationRadius m n : ℝ)) *
      (((n : ℝ) ^ m * (m * m + 1) + 1) * (symmetricEvaluationLip m K : ℝ)) ≤ _
    calc
      _ ≤ Real.exp ((D : ℝ) + m * (p + 1)) *
          (Real.exp (m * p + (m * m + 2)) * Real.exp (m + (m + 1) * B + p)) :=
        mul_le_mul hradius (mul_le_mul hout hraw (by positivity) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hbudget : (D : ℝ) + m * (p + 1) + (m * p + (m * m + 2)) +
      (m + (m + 1) * B + p) ≤ symmetricUnitBudget m p := by
    dsimp [symmetricUnitBudget, symmetricUnitConstant, D, B]
    push_cast
    nlinarith
  constructor
  · have hle : (m : ℝ) * p + (m * m + 2) ≤ symmetricUnitBudget m p := by
      dsimp [symmetricUnitBudget, symmetricUnitConstant]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) ⌈2 / momentLowerConstant m⌉₊,
        Nat.cast_nonneg (α := ℝ) (momentWeightBound m)]
    push_cast
    exact (le_add_of_nonneg_right zero_le_one).trans (hout.trans (Real.exp_le_exp.mpr hle))
  · exact htotal.trans (Real.exp_le_exp.mpr hbudget)

theorem exists_symmetricUnit_cost (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → symmetricUnitBudget m p ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := Polynomial.C (2 * m + 2) * (Polynomial.X + 1) +
    Polynomial.C (symmetricUnitConstant m)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [P, symmetricUnitBudget] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ScaledPairBasisHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_scaledPair_basis_height {ι α β L : Type*} [Fintype α] [Fintype β]
    [AddCommGroup L] [Module ℚ L] (e : Basis ι ℚ L)
    (P Q : Submodule ℚ L) (hQP : Q ≤ P) (a : Basis α ℚ Q) (b : Basis β ℚ P)
    (q : ℚ) {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hq : RationalHeightLE q K)
    (ha : ∀ j k, RationalHeightLE (e.repr (a j : L) k) H)
    (hb : ∀ j k, RationalHeightLE (e.repr (b j : L) k) H) :
    ∃ c : Basis (Fin (finrank ℚ (scaledPairLayer P Q q))) ℚ (scaledPairLayer P Q q),
      ∀ j k, RationalHeightLE (e.repr (c j).val.1 k) (H * K) ∧
        RationalHeightLE (e.repr (c j).val.2 k) (H * K) := by
  classical
  let c := (a.prod b).map (scaledPairLayerEquiv P Q hQP q)
  have hHK : H ≤ H * K := Nat.le_mul_of_pos_right H (by omega)
  have hz (k : ι) : RationalHeightLE (e.repr 0 k) (H * K) := by
    simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero (hH.trans hHK)
  have hc (j : α ⊕ β) (k : ι) :
      RationalHeightLE (e.repr (c j).val.1 k) (H * K) ∧
        RationalHeightLE (e.repr (c j).val.2 k) (H * K) := by
    rcases j with j | j
    · simpa [c, Basis.prod_apply, scaledPairLayerEquiv, scaledPairAssemble] using
        (show RationalHeightLE (e.repr (a j : L) k) (H * K) ∧
          RationalHeightLE (e.repr 0 k) (H * K) from ⟨(ha j k).mono hHK, hz k⟩)
    · have hmul : RationalHeightLE (q * e.repr (b j : L) k) (H * K) := by
        simpa only [Nat.mul_comm K H] using hq.mul (hb j k)
      simpa [c, Basis.prod_apply, scaledPairLayerEquiv, scaledPairAssemble, smul_eq_mul] using
        (show RationalHeightLE (q * e.repr (b j : L) k) (H * K) ∧
          RationalHeightLE (e.repr (b j : L) k) (H * K) from ⟨hmul, (hb j k).mono hHK⟩)
  let c' := c.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm)
  exact ⟨c', fun j k => by simpa only [c', Basis.reindex_apply] using hc _ k⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RestrictedDegreeSupports
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable (I : Type*) [Fintype I] [DecidableEq I]

def lowDegreeCoordinateSets (b : ℕ) : Finset (Finset I) :=
  (Finset.range (b + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ)

theorem mem_lowDegreeCoordinateSets (b : ℕ) (S : Finset I) :
    S ∈ lowDegreeCoordinateSets I b ↔ S.card ≤ b := by
  simp only [lowDegreeCoordinateSets, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨j, hj, hcard⟩
    omega
  · intro h
    exact ⟨S.card, by omega, rfl⟩

theorem lowDegreeCoordinateSets_card (b : ℕ) :
    (lowDegreeCoordinateSets I b).card = ∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j := by
  rw [lowDegreeCoordinateSets, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

def restrictedDegreeSupports (J : Finset ι) (b : ℕ) : Finset (Finset ι) :=
  J.powerset.filter (fun S => S.card ≤ b)

def degreeTailSupports (J : Finset ι) (r b : ℕ) : Finset (Finset ι) :=
  J.powerset.filter (fun S => r < S.card ∧ S.card ≤ b)

omit [DecidableEq ι] in
theorem mem_restrictedDegreeSupports (J S : Finset ι) (b : ℕ) :
    S ∈ restrictedDegreeSupports J b ↔ S ⊆ J ∧ S.card ≤ b := by
  simp only [restrictedDegreeSupports, Finset.mem_filter, Finset.mem_powerset]

omit [DecidableEq ι] in
theorem mem_degreeTailSupports (J S : Finset ι) (r b : ℕ) :
    S ∈ degreeTailSupports J r b ↔ S ⊆ J ∧ r < S.card ∧ S.card ≤ b := by
  simp only [degreeTailSupports, Finset.mem_filter, Finset.mem_powerset]

theorem restrictedDegreeSupports_eq_biUnion (J : Finset ι) (b : ℕ) :
    restrictedDegreeSupports J b = (Finset.range (b + 1)).biUnion (fun k => J.powersetCard k) := by
  ext S
  simp only [mem_restrictedDegreeSupports, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hS, hb⟩
    exact ⟨S.card, by omega, hS, rfl⟩
  · rintro ⟨k, hk, hS, he⟩
    exact ⟨hS, by omega⟩

theorem sum_restrictedDegreeSupports (J : Finset ι) (b : ℕ) (F : Finset ι → ℝ) :
    (∑ S ∈ restrictedDegreeSupports J b, F S) =
      ∑ k ∈ Finset.range (b + 1), ∑ S ∈ J.powersetCard k, F S := by
  rw [restrictedDegreeSupports_eq_biUnion, Finset.sum_biUnion]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hSi hSj
  exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

theorem sum_restrictedDegreeSupports_zero (J : Finset ι) (r : ℕ) (F : Finset ι → ℝ) :
    (∑ S ∈ restrictedDegreeSupports J r, F S) =
      F ∅ + ∑ k ∈ Finset.range r, ∑ S ∈ J.powersetCard (k + 1), F S := by
  rw [sum_restrictedDegreeSupports, Finset.sum_range_succ']
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, add_comm]

theorem sum_restrictedDegreeSupports_split (J : Finset ι) {r b : ℕ} (hrb : r ≤ b)
    (F : Finset ι → ℝ) :
    (∑ S ∈ restrictedDegreeSupports J b, F S) =
      (∑ S ∈ restrictedDegreeSupports J r, F S) + (∑ S ∈ degreeTailSupports J r b, F S) := by
  have he : restrictedDegreeSupports J b = restrictedDegreeSupports J r ∪ degreeTailSupports J r b := by
    ext S
    simp only [Finset.mem_union, mem_restrictedDegreeSupports, mem_degreeTailSupports]
    constructor
    · rintro ⟨hS, hb⟩
      by_cases hr : S.card ≤ r
      · exact Or.inl ⟨hS, hr⟩
      · exact Or.inr ⟨hS, by omega, hb⟩
    · rintro (⟨hS, hr⟩ | ⟨hS, _, hb⟩)
      · exact ⟨hS, hr.trans hrb⟩
      · exact ⟨hS, hb⟩
  rw [he]
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro S hlow htail
  have hl := (mem_restrictedDegreeSupports J S r).mp hlow
  have ht := (mem_degreeTailSupports J S r b).mp htail
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FiniteWeightedScorePerturbation
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

variable {J : Type*} [Fintype J] (p : FiniteProbabilityWeights J)

theorem norm_complexMean_weighted_sub_le (c f g : J → ℂ) {B ε : ℝ}
    (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (hfg : ∀ j, ‖f j - g j‖ ≤ ε) :
    ‖p.complexMean (fun j => c j * f j) - p.complexMean (fun j => c j * g j)‖ ≤
      B * ε := by
  apply (p.norm_complexMean_sub_le _ _ (fun _ => B * ε) ?_).trans_eq
    (p.mean_const (B * ε))
  intro j _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hc j) (hfg j) (norm_nonneg _) hB

theorem abs_re_complexMean_weighted_sub_le (c f g : J → ℂ) {B ε : ℝ}
    (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (hfg : ∀ j, ‖f j - g j‖ ≤ ε) :
    |(p.complexMean (fun j => c j * f j)).re -
      (p.complexMean (fun j => c j * g j)).re| ≤ B * ε := by
  exact (Complex.abs_re_le_norm
    (p.complexMean (fun j => c j * f j) - p.complexMean (fun j => c j * g j))).trans
      (p.norm_complexMean_weighted_sub_le c f g hB hc hfg)

theorem re_complexMean_weighted_lower_of_perturbation (c f g : J → ℂ) {B ε δ : ℝ}
    (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (hfg : ∀ j, ‖f j - g j‖ ≤ ε)
    (hscore : δ ≤ (p.complexMean (fun j => c j * g j)).re) :
    δ - B * ε ≤ (p.complexMean (fun j => c j * f j)).re := by
  have h := (abs_sub_le_iff.mp (p.abs_re_complexMean_weighted_sub_le c f g hB hc hfg)).2
  linarith

theorem norm_complexMean_weighted_lower_of_perturbation (c f g : J → ℂ) {B ε δ : ℝ}
    (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (hfg : ∀ j, ‖f j - g j‖ ≤ ε)
    (hscore : δ ≤ ‖p.complexMean (fun j => c j * g j)‖) :
    δ - B * ε ≤ ‖p.complexMean (fun j => c j * f j)‖ := by
  have he := p.norm_complexMean_weighted_sub_le c f g hB hc hfg
  have ht := norm_le_norm_sub_add (p.complexMean (fun j => c j * g j))
    (p.complexMean (fun j => c j * f j))
  rw [norm_sub_rev] at ht
  linarith

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CircleResiduePartition
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open scoped NNReal

theorem one_le_mul_dist_toAddCircle {q : ℕ} [NeZero q] {j k : ZMod q} (hjk : j ≠ k) :
    1 ≤ (q : ℝ) * dist (ZMod.toAddCircle j) (ZMod.toAddCircle k) := by
  let z := j - k
  have hz : z ≠ 0 := sub_ne_zero.mpr hjk
  have hzval : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
  have hzlt := z.val_lt
  have hmin : 1 ≤ min z.val (q - z.val) := le_min hzval (by omega)
  have hdist : dist (ZMod.toAddCircle j) (ZMod.toAddCircle k) =
      ((min z.val (q - z.val) : ℕ) : ℝ) / q := by
    rw [dist_eq_norm, ← map_sub, ZMod.toAddCircle_apply]
    have hn := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := z.val) (n := q)
    simpa only [mul_one, one_mul, Nat.mod_eq_of_lt z.val_lt] using hn
  rw [hdist, mul_div_cancel₀ _ (show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q))]
  exact_mod_cast hmin

noncomputable def residueCutoff {q : ℕ} [NeZero q] (j : ZMod q) (x : Circle) : ℝ :=
  max 0 (1 - (q : ℝ) * dist x (ZMod.toAddCircle j))

theorem residueCutoff_unit_interval {q : ℕ} [NeZero q] (j : ZMod q) (x : Circle) :
    0 ≤ residueCutoff j x ∧ residueCutoff j x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  linarith [mul_nonneg (Nat.cast_nonneg q) (dist_nonneg (x := x) (y := ZMod.toAddCircle j))]

theorem residueCutoff_lipschitz {q : ℕ} [NeZero q] (j : ZMod q) :
    LipschitzWith (q : ℝ≥0) (residueCutoff j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max 0 (1 - (q : ℝ) * dist x (ZMod.toAddCircle j)) -
    max 0 (1 - (q : ℝ) * dist y (ZMod.toAddCircle j))| ≤ (q : ℝ) * dist x y
  calc
    _ ≤ |(1 - (q : ℝ) * dist x (ZMod.toAddCircle j)) -
        (1 - (q : ℝ) * dist y (ZMod.toAddCircle j))| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ _
    _ = (q : ℝ) * |dist x (ZMod.toAddCircle j) - dist y (ZMod.toAddCircle j)| := by
      rw [show (1 - (q : ℝ) * dist x (ZMod.toAddCircle j)) -
          (1 - (q : ℝ) * dist y (ZMod.toAddCircle j)) =
          -(q : ℝ) * (dist x (ZMod.toAddCircle j) - dist y (ZMod.toAddCircle j)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg q)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (ZMod.toAddCircle j)) (Nat.cast_nonneg q)

theorem residueCutoff_at_grid {q : ℕ} [NeZero q] (j k : ZMod q) :
    residueCutoff j (ZMod.toAddCircle k) = if k = j then 1 else 0 := by
  classical
  by_cases h : k = j
  · subst k
    simp [residueCutoff]
  · simp only [h, ↓reduceIte]
    exact max_eq_left (by linarith [one_le_mul_dist_toAddCircle h])

theorem sum_residueCutoff_at_grid {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ j : ZMod q, residueCutoff j (ZMod.toAddCircle k) = 1 := by
  classical
  simp [residueCutoff_at_grid]

theorem residueCutoff_positive_iff {q : ℕ} [NeZero q] (j k : ZMod q) :
    0 < residueCutoff j (ZMod.toAddCircle k) ↔ k = j := by
  classical
  rw [residueCutoff_at_grid]
  split_ifs <;> simp_all

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EuclideanGraphNorm
noncomputable section
namespace OAI

section

namespace Erdos3

theorem euclidean_graph_gram {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (A : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    Matrix.gram ℝ (fun i => productEuclideanEquiv (Pi.basisFun ℝ σ i, A (Pi.basisFun ℝ σ i))) =
      1 + (LinearMap.toMatrix' A).transpose * LinearMap.toMatrix' A := by
  ext i j
  simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_sum_type, Pi.star_apply, star_trivial, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  change (∑ k : σ, (Pi.basisFun ℝ σ j) k * (Pi.basisFun ℝ σ i) k) +
      (∑ k : κ, A (Pi.basisFun ℝ σ j) k * A (Pi.basisFun ℝ σ i) k) = _
  congr 1
  · simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  · apply Finset.sum_congr rfl
    intro k _
    simpa only [Pi.basisFun_apply] using
      mul_comm (A (Pi.single j 1) k) (A (Pi.single i 1) k)

theorem euclidean_section_gram {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i) :
    let A := ((LinearMap.snd ℝ (σ → ℝ) (κ → ℝ)).comp
      productEuclideanEquiv.symm.toLinearMap).comp (Z.subtype.comp G)
    Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i)) =
      1 + (LinearMap.toMatrix' A).transpose * LinearMap.toMatrix' A := by
  let A := ((LinearMap.snd ℝ (σ → ℝ) (κ → ℝ)).comp
    productEuclideanEquiv.symm.toLinearMap).comp (Z.subtype.comp G)
  have he (y : σ → ℝ) : (G y).val = productEuclideanEquiv (y, A y) := by
    apply PiLp.ext
    intro i
    cases i with
    | inl i => exact hG y i
    | inr j => rfl
  change Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i)) = _
  calc
    _ = Matrix.gram ℝ (fun i => productEuclideanEquiv
        (Pi.basisFun ℝ σ i, A (Pi.basisFun ℝ σ i))) := by
      ext i j
      change inner ℝ (G (Pi.basisFun ℝ σ i)).val (G (Pi.basisFun ℝ σ j)).val = _
      rw [he, he]
      rfl
    _ = _ := euclidean_graph_gram A

end Erdos3

end

section

namespace Erdos3

open Matrix

theorem gram_linearMap_quadratic
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : (ι → ℝ) →ₗ[ℝ] E) (x : ι → ℝ) :
    star x ⬝ᵥ (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ ι i))) *ᵥ x = ‖G x‖ ^ 2 := by
  have hsum : (∑ i, x i • G (Pi.basisFun ℝ ι i)) = G x := by
    simp_rw [← map_smul]
    rw [← map_sum]
    apply congrArg G
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ ι).sum_repr x
  rw [Matrix.star_dotProduct_gram_mulVec, hsum, real_inner_self_eq_norm_sq]

theorem norm_le_sqrt_gram_det_mul
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : (ι → ℝ) →ₗ[ℝ] E)
    (hG : (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ ι i)) - 1).PosSemidef)
    (x : ι → ℝ) :
    ‖G x‖ ≤ Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ ι i))).det *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  let M := Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ ι i))
  have hM : M.IsHermitian := Matrix.isHermitian_gram ℝ _
  have hdet : 0 ≤ M.det := zero_le_one.trans (one_le_det_of_sub_one_posSemidef hM hG)
  have hp := (det_smul_one_sub_posSemidef hM hG).dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  have hx : star x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 := by
    rw [dotProduct_comm]
    exact real_inner_self_eq_norm_sq (WithLp.toLp 2 x : EuclideanSpace ℝ ι)
  rw [hx, gram_linearMap_quadratic G x] at hp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hdet]
  linarith

end Erdos3

end

section

namespace Erdos3

theorem euclidean_section_gram_sub_one_posSemidef
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i) :
    (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i)) - 1).PosSemidef := by
  let A := ((LinearMap.snd ℝ (σ → ℝ) (κ → ℝ)).comp
    productEuclideanEquiv.symm.toLinearMap).comp (Z.subtype.comp G)
  have he : Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i)) =
      1 + (LinearMap.toMatrix' A).transpose * LinearMap.toMatrix' A :=
    euclidean_section_gram Z G hG
  rw [he, add_sub_cancel_left]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (LinearMap.toMatrix' A)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  exact hp

theorem one_le_euclidean_section_gram_sqrt
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i) :
    1 ≤ Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det := by
  have hd := one_le_det_of_sub_one_posSemidef (Matrix.isHermitian_gram ℝ _)
    (euclidean_section_gram_sub_one_posSemidef Z G hG)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd

theorem euclidean_section_norm_le_gram_sqrt
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i)
    (x : σ → ℝ) :
    ‖G x‖ ≤ Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ σ)‖ :=
  norm_le_sqrt_gram_det_mul G (euclidean_section_gram_sub_one_posSemidef Z G hG) x

theorem euclidean_section_basis_norm_le_gram_sqrt
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i)
    (i : σ) :
    ‖G (Pi.basisFun ℝ σ i)‖ ≤
      Real.sqrt (Matrix.gram ℝ (fun j => G (Pi.basisFun ℝ σ j))).det := by
  simpa only [Pi.basisFun_apply, PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] using
    euclidean_section_norm_le_gram_sqrt Z G hG (Pi.basisFun ℝ σ i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerMinorNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integer_row_normalization_entry {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (p : Fin k → ι) (hp : (Z.submatrix p id).det ≠ 0)
    (i : ι) (j : Fin k) :
    let H := Z.map (Int.castRingHom ℚ)
    (H * (H.submatrix p id)⁻¹) i j =
      ((Z.submatrix (Function.update p j i) id).det : ℚ) / ((Z.submatrix p id).det : ℚ) := by
  let H := Z.map (Int.castRingHom ℚ)
  have hdet (q : Fin k → ι) : (H.submatrix q id).det = ((Z.submatrix q id).det : ℚ) := by
    change ((Z.submatrix q id).map (Int.castRingHom ℚ)).det = _
    exact ((Int.castRingHom ℚ).map_det _).symm
  have hp' : (H.submatrix p id).det ≠ 0 := by rw [hdet]; exact_mod_cast hp
  change (H * (H.submatrix p id)⁻¹) i j = _
  calc
    _ = (H.submatrix (Function.update p j i) id).det / (H.submatrix p id).det :=
      row_normalization_entry H p hp' i j
    _ = _ := by rw [hdet, hdet]

theorem integer_row_normalization_height {ι : Type*} {k : ℕ}
    (Z : Matrix ι (Fin k) ℤ) (p : Fin k → ι) (hp : (Z.submatrix p id).det ≠ 0)
    (N : ℕ) (hN : ∀ q : Fin k → ι, (Z.submatrix q id).det.natAbs ≤ N)
    (i : ι) (j : Fin k) :
    let H := Z.map (Int.castRingHom ℚ)
    RationalHeightLE ((H * (H.submatrix p id)⁻¹) i j) N := by
  dsimp only
  rw [integer_row_normalization_entry Z p hp i j]
  exact rationalHeightLE_fraction _ _ hp (hN _) (hN _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedSubquotient
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem supportedSubmoduleBasis_comap_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (P Q : Submodule K V) (S T : Set ι)
    (hP : P = Submodule.span K (b '' S)) (hQ : Q = Submodule.span K (b '' T)) :
    Q.comap P.subtype = Submodule.span K
      (supportedSubmoduleBasis b P S hP '' {i : S | i.val ∈ T}) := by
  ext x
  change x.val ∈ Q ↔ _
  rw [hQ, basis_mem_span_image_iff, basis_mem_span_image_iff]
  constructor
  · intro h i hi
    rw [supportedSubmoduleBasis_repr]
    exact h i.val hi
  · intro h i hi
    by_cases hs : i ∈ S
    · have hh := h ⟨i, hs⟩ hi
      simpa only [supportedSubmoduleBasis_repr] using hh
    · exact (basis_mem_span_image_iff b S x.val).mp (hP.le x.property) i hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedMinorBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem row_normalization_abs_le {ι : Type*} {k : ℕ}
    (M : Matrix ι (Fin k) ℝ) (p : Fin k → ι)
    (hp : (M.submatrix p id).det ≠ 0) (C D : ℝ) (hD : 0 < D)
    (hminor : ∀ q : Fin k → ι, |(M.submatrix q id).det| ≤ C)
    (hlower : 1 / D ≤ |(M.submatrix p id).det|) (i : ι) (j : Fin k) :
    |(M * (M.submatrix p id)⁻¹) i j| ≤ C * D := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hminor p)
  calc
    _ = |(M.submatrix (Function.update p j i) id).det| /
        |(M.submatrix p id).det| := by rw [row_normalization_entry M p hp i j, abs_div]
    _ ≤ C / |(M.submatrix p id).det| :=
      div_le_div_of_nonneg_right (hminor _) (abs_nonneg _)
    _ ≤ C / (1 / D) := div_le_div_of_nonneg_left hC (one_div_pos.mpr hD) hlower
    _ = C * D := by rw [one_div, div_inv_eq_mul]

set_option maxHeartbeats 3000000 in
theorem euclidean_matrix_mulVec_norm_le {ι : Type*} [Fintype ι] {k : ℕ}
    (M : Matrix ι (Fin k) ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hM : ∀ i j, |M i j| ≤ H) (x : Fin k → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x)‖ ≤
      (Fintype.card ι : ℝ) * k * H * ‖x‖ := by
  have hi (i : ι) : |(M *ᵥ x) i| ≤ (k : ℝ) * H * ‖x‖ := by
    calc
      _ ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, H * ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hM i j)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _) hH
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ i, |(M *ᵥ x) i| := euclidean_norm_le_sum_abs _
    _ ≤ ∑ _i : ι, (k : ℝ) * H * ‖x‖ := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SynchronizeSplittingProjection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G Q : Type*} [Group G] [Group Q]

theorem synchronize_splitting_projection (q : G →* Q) (H : Subgroup G)
    (E P R a d : G) (A D : Q) (hP : P ∈ H) (ha : a ∈ H) (hd : d ∈ H)
    (haq : q a = A⁻¹ * q E) (hdq : q d = q R * D⁻¹) :
    (E * a⁻¹) * (a * P * d) * (d⁻¹ * R) = E * P * R ∧
      a * P * d ∈ H ∧ q (E * a⁻¹) = A ∧ q (d⁻¹ * R) = D ∧
      q (a * P * d) = A⁻¹ * q (E * P * R) * D⁻¹ := by
  refine ⟨?_, H.mul_mem (H.mul_mem ha hP) hd, ?_, ?_, ?_⟩
  · group
  · rw [map_mul, map_inv, haq]
    group
  · rw [map_mul, map_inv, hdq]
    group
  · simp only [map_mul, haq, hdq]
    group

theorem exists_synchronized_splitting (q : G →* Q) (H : Subgroup G)
    (E P R : G) (A D : Q) (hP : P ∈ H)
    (hleft : A⁻¹ * q E ∈ H.map q) (hright : q R * D⁻¹ ∈ H.map q) :
    ∃ a d : G, a ∈ H ∧ d ∈ H ∧ q a = A⁻¹ * q E ∧ q d = q R * D⁻¹ ∧
      (E * a⁻¹) * (a * P * d) * (d⁻¹ * R) = E * P * R ∧
      a * P * d ∈ H ∧ q (E * a⁻¹) = A ∧ q (d⁻¹ * R) = D ∧
      q (a * P * d) = A⁻¹ * q (E * P * R) * D⁻¹ := by
  obtain ⟨a, ha, haq⟩ := hleft
  obtain ⟨d, hd, hdq⟩ := hright
  exact ⟨a, d, ha, hd, haq, hdq,
    synchronize_splitting_projection q H E P R a d A D hP ha hd haq hdq⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.EuclideanVerticalProjection
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def euclideanVerticalProjection {σ κ : Type*} :
    EuclideanSpace ℝ (σ ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm.toLinearMap.comp
    ((LinearMap.snd ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap)

@[simp] theorem euclideanVerticalProjection_apply {σ κ : Type*}
    (x : EuclideanSpace ℝ (σ ⊕ κ)) (j : κ) :
    euclideanVerticalProjection x j = x (Sum.inr j) := rfl

theorem euclideanVerticalProjection_norm_le {σ κ : Type*} [Fintype σ] [Fintype κ]
    (x : EuclideanSpace ℝ (σ ⊕ κ)) : ‖euclideanVerticalProjection x‖ ≤ ‖x‖ := by
  have hs : ‖euclideanVerticalProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [euclideanVerticalProjection_apply]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x (Sum.inl i)‖))
  nlinarith [norm_nonneg (euclideanVerticalProjection x), norm_nonneg x]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ScaledBasisNorm
noncomputable section
namespace OAI

section

namespace Erdos3

theorem divided_basisFun_eq_smul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (T : σ → ℝ) (i : σ) :
    (fun j => (Pi.basisFun ℝ σ i) j / T j) = (1 / T i) • Pi.basisFun ℝ σ i := by
  funext j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Pi.basisFun_apply, Ne.symm hij]

theorem linearMap_divided_basis_norm_le {E σ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype σ] [DecidableEq σ]
    (G : (σ → ℝ) →ₗ[ℝ] E) (T : σ → ℝ) (i : σ) (hTi : 0 < T i)
    (B : ℝ) (hB : ‖G (Pi.basisFun ℝ σ i)‖ ≤ B) :
    ‖G (fun j => (Pi.basisFun ℝ σ i) j / T j)‖ ≤ B / T i := by
  rw [divided_basisFun_eq_smul, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hTi)]
  calc
    _ ≤ (1 / T i) * B := mul_le_mul_of_nonneg_left hB (one_div_pos.mpr hTi).le
    _ = B / T i := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReducedRelativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def reducedRelativeParameter (s : ℕ) (p : ℝ) : ℝ :=
  2 * p + 2 * (p + (s + 2)) ^ (s + 2) + 4

theorem reducedRelativeParameter_controls (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ reducedRelativeParameter s p ∧ p ≤ reducedRelativeParameter s p ∧
      2 * p ≤ reducedRelativeParameter s p ∧
      p + 2 * (p + (s + 2)) ^ (s + 2) + 2 ≤ reducedRelativeParameter s p + 2 := by
  have hd : 0 ≤ (p + (s + 2)) ^ (s + 2) := by positivity
  unfold reducedRelativeParameter
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem exists_reducedRelative_budget (s a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      4 * (p + (s + 2)) ^ (s + 2) + 2 + (reducedRelativeParameter s p + a) ^ a ≤
        (p + C) ^ C ∧
      (reducedRelativeParameter s p + b) ^ b ≤ (p + C) ^ C := by
  let D : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2)
  let Q : Polynomial ℕ := 2 * Polynomial.X + 2 * D + 4
  let P : Polynomial ℕ := 4 * D + 2 + (Q + Polynomial.C a) ^ a + (Q + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hd : 0 ≤ (p + (s + 2)) ^ (s + 2) := by positivity
  have hq := (reducedRelativeParameter_controls s hp).1
  have ha : 0 ≤ (reducedRelativeParameter s p + a) ^ a := by positivity
  have hb : 0 ≤ (reducedRelativeParameter s p + b) ^ b := by positivity
  have hsum : 4 * (p + (s + 2)) ^ (s + 2) + 2 + (reducedRelativeParameter s p + a) ^ a +
      (reducedRelativeParameter s p + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Q, D, reducedRelativeParameter, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CosetPairInjective
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G H K : Type*} [Group G] [Group H] [Group K]

theorem cosetPairMap_injective (Γ : Subgroup G) (Λ : Subgroup H) (Ω : Subgroup K)
    (φ : G →* H) (ψ : G →* K) (hφ : Γ ≤ Λ.comap φ) (hψ : Γ ≤ Ω.comap ψ)
    (hdetect : ∀ g : G, φ g ∈ Λ → ψ g ∈ Ω → g ∈ Γ) :
    Function.Injective (fun x : G ⧸ Γ => (cosetMap Γ Λ φ hφ x, cosetMap Γ Ω ψ hψ x)) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.mpr
      apply hdetect
      · have he : (QuotientGroup.mk (φ x) : H ⧸ Λ) = QuotientGroup.mk (φ y) := congrArg Prod.fst h
        have hr := QuotientGroup.leftRel_apply.mp (Quotient.exact he)
        simpa only [map_mul, map_inv] using hr
      · have he : (QuotientGroup.mk (ψ x) : K ⧸ Ω) = QuotientGroup.mk (ψ y) := congrArg Prod.snd h
        have hr := QuotientGroup.leftRel_apply.mp (Quotient.exact he)
        simpa only [map_mul, map_inv] using hr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FinitePhaseCancellation
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators

theorem circle_character_mul_star (θ : CircleFourier.Circle) :
    character θ * star (character θ) = 1 := by
  rw [← character_neg, ← character_add, add_neg_cancel, character_zero]

theorem finite_phase_cancellation {I : Type*} [Fintype I]
    (v : ℂ) (w : I → ℂ) (θ₀ : CircleFourier.Circle) (θ : I → CircleFourier.Circle)
    (hθ : θ₀ = ∑ i, θ i) :
    (character θ₀ * v) * star (∏ i, character (θ i) * w i) = v * star (∏ i, w i) := by
  rw [Finset.prod_mul_distrib, ← character_fintype_sum, ← hθ, star_mul]
  calc
    _ = (character θ₀ * star (character θ₀)) * (v * star (∏ i, w i)) := by ring
    _ = _ := by rw [circle_character_mul_star, one_mul]

theorem power_phase_cancellation (n : ℕ) (v : ℂ) (w : Fin n → ℂ)
    (θ : CircleFourier.Circle) :
    (character (n • θ) * v) * star (∏ i, character θ * w i) = v * star (∏ i, w i) := by
  exact finite_phase_cancellation v w (n • θ) (fun _ => θ) (by simp)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FastRemovalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_fast_removal_factor_budget (s a cA cD : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (p : ℝ), 0 ≤ p → ∀ (K : ℝ), 0 ≤ K → K ≤ Real.exp p →
      K * Real.exp ((p + cA) ^ cA) * K ≤ Real.exp ((p + C) ^ C) ∧
      K * (Real.exp ((p + cD) ^ cD) * ((s + 1 : ℕ) * Real.exp ((p + 2) ^ a))) ≤
        Real.exp ((p + C) ^ C) := by
  let P : Polynomial ℕ := 2 * Polynomial.X + (Polynomial.X + Polynomial.C cA) ^ cA +
    (Polynomial.X + Polynomial.C cD) ^ cD + Polynomial.C (s + 1) + (Polynomial.X + 2) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp K hK hKp
  have hpoly : 2 * p + (p + cA) ^ cA + (p + cD) ^ cD + (s + 1 : ℕ) + (p + 2) ^ a ≤
      (p + C) ^ C := by simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hAexp : 2 * p + (p + cA) ^ cA ≤ (p + C) ^ C := by
    have h1 : 0 ≤ (p + cD) ^ cD := by positivity
    have h2 : 0 ≤ (p + 2) ^ a := by positivity
    have h3 : (0 : ℝ) ≤ (s + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hDexp : p + (p + cD) ^ cD + (s + 1 : ℕ) + (p + 2) ^ a ≤ (p + C) ^ C := by
    have h1 : 0 ≤ (p + cA) ^ cA := by positivity
    linarith
  have hAfactor : K * Real.exp ((p + cA) ^ cA) * K ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp p * Real.exp ((p + cA) ^ cA) * Real.exp p := by gcongr
      _ = Real.exp (2 * p + (p + cA) ^ cA) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hAexp
  have hstep : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (s + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (s + 1 : ℝ))
  have hDfactor : K * (Real.exp ((p + cD) ^ cD) * ((s + 1 : ℕ) * Real.exp ((p + 2) ^ a))) ≤
      Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp p * (Real.exp ((p + cD) ^ cD) * (Real.exp (s + 1) * Real.exp ((p + 2) ^ a))) := by
        gcongr
      _ = Real.exp (p + (p + cD) ^ cD + (s + 1 : ℕ) + (p + 2) ^ a) := by
        simp only [← Real.exp_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hDexp
  exact ⟨hAfactor, hDfactor⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.InitialRemovalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_initial_removal_budget (cS cR : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let A := (p + cS) ^ cS
      let B := (p + cR) ^ cR
      let r := p + 1 + 2 * A
      Real.exp A * Real.exp p ≤ Real.exp r ∧
      Real.exp A * (Real.exp p + Real.exp A) ≤ Real.exp r ∧
      Real.exp p * Real.exp r ≤ Real.exp ((p + C) ^ C) ∧
      Real.exp p * Real.exp B ≤ Real.exp ((p + C) ^ C) := by
  let P : Polynomial ℕ := 2 * Polynomial.X + 1 +
    2 * (Polynomial.X + Polynomial.C cS) ^ cS +
    (Polynomial.X + Polynomial.C cR) ^ cR
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp A B r
  have hA : 0 ≤ A := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  have hB : 0 ≤ B := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  have hpoly : 2 * p + 1 + 2 * A + B ≤ (p + C) ^ C := by
    simpa [P, A, B, Polynomial.eval₂_pow] using hbudget p hp
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hsmall : Real.exp A * (Real.exp p + Real.exp A) ≤ Real.exp r := by
    calc
      _ ≤ Real.exp A * (Real.exp (p + A) + Real.exp (p + A)) := by
        gcongr <;> linarith
      _ = 2 * Real.exp (p + 2 * A) := by
        rw [← two_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp 1 * Real.exp (p + 2 * A) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp r := by rw [← Real.exp_add]; congr 1; dsimp [r]; ring
  refine ⟨?_, hsmall, ?_, ?_⟩
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [r]
    linarith
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [r]
    linarith
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TriplePhaseCancellation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem circle_character_triple_cancel (a b : CircleFourier.Circle) :
    CircleFourier.character (a + b) * star (CircleFourier.character a) *
      star (CircleFourier.character b) = 1 := by
  rw [← CircleFourier.character_neg, ← CircleFourier.character_neg,
    ← CircleFourier.character_add, ← CircleFourier.character_add]
  convert CircleFourier.character_zero using 1
  congr 1
  abel

theorem triple_phase_cancellation (v : Fin 3 → ℂ) (θ : Fin 3 → CircleFourier.Circle)
    (hθ : θ 0 = θ 1 + θ 2) :
    (CircleFourier.character (θ 0) * v 0) * star (CircleFourier.character (θ 1) * v 1) *
      star (CircleFourier.character (θ 2) * v 2) = v 0 * star (v 1) * star (v 2) := by
  rw [star_mul, star_mul]
  calc
    _ = (CircleFourier.character (θ 0) * star (CircleFourier.character (θ 1)) *
        star (CircleFourier.character (θ 2))) * (v 0 * star (v 1) * star (v 2)) := by ring
    _ = _ := by rw [hθ, circle_character_triple_cancel, one_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SynchronizedCorrectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exp_repeated_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.exp p + Real.exp p + Real.exp q ≤ Real.exp (p + q + 2) := by
  have hpq : Real.exp p ≤ Real.exp (p + q) := Real.exp_le_exp.mpr (le_add_of_nonneg_right hq)
  have hqp : Real.exp q ≤ Real.exp (p + q) := Real.exp_le_exp.mpr (le_add_of_nonneg_left hp)
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ Real.exp (p + q) + Real.exp (p + q) + Real.exp (p + q) := add_le_add (add_le_add hpq hpq) hqp
    _ = 3 * Real.exp (p + q) := by ring
    _ ≤ Real.exp 2 * Real.exp (p + q) := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_synchronizedCorrection_budget (a d r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + a) ^ a + p + (p + d) ^ d + 2 ≤ (p + C) ^ C ∧
      (p + r) ^ r ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + Polynomial.X +
    (Polynomial.X + Polynomial.C d) ^ d + 2 + (Polynomial.X + Polynomial.C r) ^ r
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hd : 0 ≤ (p + d) ^ d := by positivity
  have hr : 0 ≤ (p + r) ^ r := by positivity
  have hsum : (p + a) ^ a + p + (p + d) ^ d + 2 + (p + r) ^ r ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FastTerminalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def doublePowerParameter (a b : ℕ) (p : ℝ) : ℝ := p + (3 * p + 2) ^ a + (p + 2) ^ b + 2

theorem doublePowerParameter_controls (a b : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ doublePowerParameter a b p ∧ (3 * p + 2) ^ a ≤ doublePowerParameter a b p ∧
      (p + 2) ^ b ≤ doublePowerParameter a b p := by
  have h₁ : 0 ≤ (3 * p + 2) ^ a := by positivity
  have h₂ : 0 ≤ (p + 2) ^ b := by positivity
  have hlast : p + (3 * p + 2) ^ a + (p + 2) ^ b ≤ doublePowerParameter a b p :=
    le_add_of_nonneg_right (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)).trans hlast
  · exact ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right h₂)).trans hlast
  · exact (le_add_of_nonneg_left (add_nonneg hp h₁)).trans hlast

theorem exists_doublePowerParameter_budget (a b C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      (doublePowerParameter a b p + C) ^ C ≤ (p + D) ^ D := by
  let Q : Polynomial ℕ := Polynomial.X + (3 * Polynomial.X + 2) ^ a + (Polynomial.X + 2) ^ b + 2
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  simpa [Q, doublePowerParameter, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

section

namespace Erdos3

def fastTerminalParameter (p : ℝ) : ℝ := doublePowerParameter 294 7 p

theorem fastTerminalParameter_controls {p : ℝ} (hp : 0 ≤ p) :
    p ≤ fastTerminalParameter p ∧ (3 * p + 2) ^ 294 ≤ fastTerminalParameter p ∧
      (p + 2) ^ 7 ≤ fastTerminalParameter p :=
  doublePowerParameter_controls 294 7 hp

theorem exists_fastTerminalParameter_budget (C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      (fastTerminalParameter p + C) ^ C ≤ (p + D) ^ D :=
  exists_doublePowerParameter_budget 294 7 C

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexExchangeTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def exchangeTransfer {J K : Type*} (a : J → ℂ) (b : K → ℂ)
    (i : J) (j : K) (k : J) (l : K) : ℂ :=
  (a i * star (a k)) * (b l * star (b j))

theorem exchange_transfer_diagonal {J K : Type*} (a : J → ℂ) (b : K → ℂ) (i : J) (j : K) :
    exchangeTransfer a b i j i j = (‖star (a i) * b j‖ ^ 2 : ℝ) := by
  simp only [norm_mul, norm_star, mul_pow, Complex.ofReal_mul]
  simp only [exchangeTransfer, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem exchange_transfer_identity {J K : Type*} (a : J → ℂ) (b : K → ℂ)
    (i k : J) (j l : K) :
    (star (a i) * b j) * exchangeTransfer a b i j k l =
      (‖star (a i) * b j‖ ^ 2 : ℝ) * (star (a k) * b l) := by
  rw [← exchange_transfer_diagonal a b i j]
  unfold exchangeTransfer
  ring

theorem exchange_error_identity {J K : Type*} (a : J → ℂ) (b : K → ℂ)
    (i k : J) (j l : K) (w : ℝ) (g : ℂ) :
    (star (a k) * b l) * (w * ‖star (a i) * b j‖ ^ 2 : ℝ) -
        g * exchangeTransfer a b i j k l =
      ((star (a i) * b j) * (w : ℂ) - g) * exchangeTransfer a b i j k l := by
  rw [Complex.ofReal_mul]
  calc
    _ = (w : ℂ) * ((‖star (a i) * b j‖ ^ 2 : ℝ) * (star (a k) * b l)) -
        g * exchangeTransfer a b i j k l := by ring
    _ = (w : ℂ) * ((star (a i) * b j) * exchangeTransfer a b i j k l) -
        g * exchangeTransfer a b i j k l := by rw [exchange_transfer_identity]
    _ = _ := by ring

theorem exchange_transfer_square_sum {J K : Type*} [Fintype J] [Fintype K]
    (a : J → ℂ) (b : K → ℂ) (ha : ∑ k, ‖a k‖ ^ 2 = 1) (hb : ∑ l, ‖b l‖ ^ 2 = 1)
    (i : J) (j : K) :
    (∑ k, ∑ l, ‖exchangeTransfer a b i j k l‖ ^ 2) = ‖a i‖ ^ 2 * ‖b j‖ ^ 2 := by
  calc
    _ = (∑ k, ‖a k‖ ^ 2) * (∑ l, ‖b l‖ ^ 2) * (‖a i‖ ^ 2 * ‖b j‖ ^ 2) := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      simp only [exchangeTransfer, norm_mul, norm_star, mul_pow]
      ring
    _ = _ := by rw [ha, hb]; ring

theorem exchange_matrix_error_le {J K : Type*} [Fintype J] [Fintype K]
    (a : J → ℂ) (b : K → ℂ) (ha : ∑ k, ‖a k‖ ^ 2 = 1) (hb : ∑ l, ‖b l‖ ^ 2 = 1)
    (i : J) (j : K) (hi : ‖a i‖ ≤ 1) (hj : ‖b j‖ ≤ 1) (w : ℝ) (g : ℂ) :
    Real.sqrt (∑ k, ∑ l,
      ‖(star (a k) * b l) * (w * ‖star (a i) * b j‖ ^ 2 : ℝ) -
        g * exchangeTransfer a b i j k l‖ ^ 2) ≤ ‖(star (a i) * b j) * (w : ℂ) - g‖ := by
  let e := (star (a i) * b j) * (w : ℂ) - g
  have hsq : (∑ k, ∑ l,
      ‖(star (a k) * b l) * (w * ‖star (a i) * b j‖ ^ 2 : ℝ) -
        g * exchangeTransfer a b i j k l‖ ^ 2) =
      ‖e‖ ^ 2 * (‖a i‖ ^ 2 * ‖b j‖ ^ 2) := by
    simp_rw [exchange_error_identity, norm_mul, mul_pow]
    calc
      _ = ‖e‖ ^ 2 * (∑ k, ∑ l, ‖exchangeTransfer a b i j k l‖ ^ 2) := by
        simp only [Finset.mul_sum, e]
      _ = _ := by rw [exchange_transfer_square_sum a b ha hb i j]
  have hcoeff : ‖a i‖ ^ 2 * ‖b j‖ ^ 2 ≤ 1 := by
    have hi2 : ‖a i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a i)]
    have hj2 : ‖b j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (b j)]
    exact (mul_le_of_le_one_left (sq_nonneg _) hi2).trans hj2
  apply (Real.sqrt_le_sqrt (show _ ≤ ‖e‖ ^ 2 from ?_)).trans (Real.sqrt_sq (norm_nonneg e)).le
  rw [hsq]
  exact mul_le_of_le_one_right (sq_nonneg _) hcoeff

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CommonInitialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def commonExtractionParameter (p : ℝ) : ℝ := 3 * p + 3

def commonInitialParameter (p : ℝ) : ℝ := (commonExtractionParameter p + 2) ^ 3

theorem commonExtractionParameter_controls {p : ℝ} (hp : 0 ≤ p) :
    p ≤ commonExtractionParameter p ∧ 2 * p ≤ commonExtractionParameter p ∧
      1 ≤ commonExtractionParameter p ∧ commonExtractionParameter p ≤ commonInitialParameter p := by
  have hq : 1 ≤ commonExtractionParameter p + 2 := by
    unfold commonExtractionParameter
    linarith
  have hpow := pow_le_pow_right₀ hq (show 1 ≤ (3 : ℕ) by decide)
  simp only [pow_one] at hpow
  unfold commonInitialParameter
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold commonExtractionParameter; linarith
  · unfold commonExtractionParameter; linarith
  · unfold commonExtractionParameter; linarith
  · linarith

theorem commonExtractionParameter_products {p C M : ℝ} (hp : 0 ≤ p)
    (_hC : 0 ≤ C) (hCp : C ≤ Real.exp p) (hM : 0 ≤ M) (hMp : M ≤ Real.exp p)
    (δ l : ℕ) (hδ : (δ : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    max 2 (C * (M + M)) ≤ Real.exp (commonExtractionParameter p) ∧
      ((δ * l : ℕ) : ℝ) ≤ Real.exp (commonExtractionParameter p) := by
  have hq := commonExtractionParameter_controls hp
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  constructor
  · apply max_le (htwo.trans (Real.exp_le_exp.mpr hq.2.2.1))
    calc
      _ ≤ Real.exp p * (Real.exp p + Real.exp p) :=
        mul_le_mul hCp (add_le_add hMp hMp) (add_nonneg hM hM) (Real.exp_nonneg _)
      _ = 2 * (Real.exp p * Real.exp p) := by ring
      _ ≤ Real.exp 1 * (Real.exp p * Real.exp p) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = Real.exp (1 + (p + p)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold commonExtractionParameter; linarith)
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hδ hl (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hq.2.1

theorem exists_commonInitialParameter_budget (C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      commonInitialParameter p + 1 ≤ (p + D) ^ D ∧
      (commonInitialParameter p + 2) ^ 3 ≤ (p + D) ^ D ∧
      (commonInitialParameter p + C) ^ C ≤ (p + D) ^ D := by
  let Q : Polynomial ℕ := (3 * Polynomial.X + 3 + 2) ^ 3
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + 1 + (Q + 2) ^ 3 + (Q + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  have hq : 0 ≤ commonInitialParameter p :=
    (hp.trans (commonExtractionParameter_controls hp).1).trans
      (commonExtractionParameter_controls hp).2.2.2
  have h2 : 0 ≤ (commonInitialParameter p + 2) ^ 3 := by positivity
  have hC : 0 ≤ (commonInitialParameter p + C) ^ C := by positivity
  have hsum : commonInitialParameter p + 1 + (commonInitialParameter p + 2) ^ 3 +
      (commonInitialParameter p + C) ^ C ≤ (p + D) ^ D := by
    simpa [Q, commonInitialParameter, commonExtractionParameter, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CommonTerminalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def fullInitialParameter (s C : ℕ) (p : ℝ) : ℝ :=
  p + p * (s + 2) * (p + 1) ^ (s + 1) + (p + C) ^ C + 2

theorem fullInitialParameter_controls (s C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ fullInitialParameter s C p ∧
      p * (s + 2) * (p + 1) ^ (s + 1) ≤ fullInitialParameter s C p ∧
      (p + C) ^ C ≤ fullInitialParameter s C p := by
  have hdim : 0 ≤ p * (s + 2) * (p + 1) ^ (s + 1) := by positivity
  have hC : 0 ≤ (p + C) ^ C := by positivity
  unfold fullInitialParameter
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exists_fullInitialParameter_budget (s c C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      (fullInitialParameter s c p + C) ^ C ≤ (p + D) ^ D := by
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.X * Polynomial.C (s + 2) *
    (Polynomial.X + 1) ^ (s + 1) + (Polynomial.X + Polynomial.C c) ^ c + 2
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  simpa [Q, fullInitialParameter, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

section

namespace Erdos3

def commonTerminalParameter (s c : ℕ) (p : ℝ) : ℝ := fullInitialParameter s c p + (s + 1)

theorem commonTerminalParameter_controls (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ commonTerminalParameter s c p ∧
      p * (s + 2) * (p + 1) ^ (s + 1) ≤ commonTerminalParameter s c p ∧
      (p + c) ^ c ≤ commonTerminalParameter s c p ∧
      (s + 1 : ℕ) ≤ commonTerminalParameter s c p := by
  have h := fullInitialParameter_controls s c hp
  have hle : fullInitialParameter s c p ≤ commonTerminalParameter s c p :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.trans hle, ?_⟩
  have hnonneg : 0 ≤ fullInitialParameter s c p := hp.trans h.1
  simpa only [commonTerminalParameter, Nat.cast_add, Nat.cast_one] using
    (le_add_of_nonneg_left hnonneg : ((s : ℝ) + 1) ≤ fullInitialParameter s c p + ((s : ℝ) + 1))

theorem exists_commonTerminalParameter_budget (s c C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      commonTerminalParameter s c p ≤ (p + D) ^ D ∧
      (commonTerminalParameter s c p + C) ^ C ≤ (p + D) ^ D := by
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.X * Polynomial.C (s + 2) *
    (Polynomial.X + 1) ^ (s + 1) + (Polynomial.X + Polynomial.C c) ^ c + 2 + Polynomial.C (s + 1)
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  have hq : 0 ≤ commonTerminalParameter s c p := hp.trans (commonTerminalParameter_controls s c hp).1
  have hpow : 0 ≤ (commonTerminalParameter s c p + C) ^ C := by positivity
  have hsum : commonTerminalParameter s c p + (commonTerminalParameter s c p + C) ^ C ≤ (p + D) ^ D := by
    simpa [Q, commonTerminalParameter, fullInitialParameter, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TerminalCompositionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_terminalComposition_budget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      p ≤ (p + C) ^ C ∧ (2 * p + a) ^ a ≤ (p + C) ^ C ∧ (2 * p + b) ^ b ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := Polynomial.X +
    (2 * Polynomial.X + Polynomial.C a) ^ a + (2 * Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  have ha : 0 ≤ (2 * p + a) ^ a := by positivity
  have hb : 0 ≤ (2 * p + b) ^ b := by positivity
  have hsum : p + (2 * p + a) ^ a + (2 * p + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FourAffineRefinement
noncomputable section
namespace OAI

section

namespace Erdos3

variable {R I E : Type*} {V : I → Type*} [CommRing R]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [AddCommGroup E] [Module R E]

def fourFunctionDifference (f : (∀ i, V i) → E) (v : ∀ i, Fin 4 → V i) : E :=
  f (fun i => v i 0) + f (fun i => v i 1) - f (fun i => v i 2) - f (fun i => v i 3)

theorem four_affine_balanced_invariant (f : (∀ i, V i) → E) (C D : ∀ i, Submodule R (V i))
    (haffine : ∀ x : ∀ i, V i, (∀ i, x i ∈ C i) →
      ∃ A : (∀ i, D i) →ₗ[R] E, ∀ y : ∀ i, D i,
        f (fun i => x i + (y i : V i)) = f x + A y)
    (v z : ∀ i, Fin 4 → V i) (hv : ∀ i, v i ∈ fourCommonModulo (C i) (D i))
    (hz : ∀ i, z i ∈ fourBalancedDependent (D i)) :
    fourFunctionDifference f (fun i k => v i k + z i k) = fourFunctionDifference f v := by
  let x : ∀ i, V i := fun i => v i 0
  obtain ⟨A, hA⟩ := haffine x (fun i => ((mem_fourCommonModulo (C i) (D i) (v i)).mp (hv i)).1 0)
  let y (k : Fin 4) : ∀ i, D i := fun i =>
    ⟨v i k - v i 0, ((mem_fourCommonModulo (C i) (D i) (v i)).mp (hv i)).2 k⟩
  let t (k : Fin 4) : ∀ i, D i := fun i =>
    ⟨z i k, ((mem_fourBalancedDependent (D i) (z i)).mp (hz i)).1 k⟩
  have hbase (k : Fin 4) : f (fun i => v i k) = f x + A (y k) := by
    have heq : (fun i => x i + ((y k) i : V i)) = fun i => v i k := by
      funext i
      dsimp only [x, y]
      abel
    simpa only [heq] using hA (y k)
  have hnew (k : Fin 4) : f (fun i => v i k + z i k) = f x + (A (y k) + A (t k)) := by
    have heq : (fun i => x i + ((y k + t k) i : V i)) = fun i => v i k + z i k := by
      funext i
      change v i 0 + (v i k - v i 0 + z i k) = _
      abel
    simpa only [heq, map_add] using hA (y k + t k)
  have ht : t 0 + t 1 - t 2 - t 3 = 0 := by
    funext i
    apply Subtype.ext
    change z i 0 + z i 1 - z i 2 - z i 3 = 0
    exact ((mem_fourBalancedDependent (D i) (z i)).mp (hz i)).2
  have hAt : A (t 0) + A (t 1) - A (t 2) - A (t 3) = 0 := by
    rw [← map_add, ← map_sub, ← map_sub, ht, map_zero]
  calc
    _ = fourFunctionDifference f v + (A (t 0) + A (t 1) - A (t 2) - A (t 3)) := by
      unfold fourFunctionDifference
      rw [hnew 0, hnew 1, hnew 2, hnew 3, hbase 0, hbase 1, hbase 2, hbase 3]
      abel
    _ = _ := by rw [hAt, add_zero]

theorem four_refined_affine_identity (f : (∀ i, V i) → E) (C D : ∀ i, Submodule R (V i))
    (haffine : ∀ x : ∀ i, V i, (∀ i, x i ∈ C i) →
      ∃ A : (∀ i, D i) →ₗ[R] E, ∀ y : ∀ i, D i,
        f (fun i => x i + (y i : V i)) = f x + A y)
    (K : ∀ i, Submodule R (Fin 4 → V i))
    (hK : ∀ v : ∀ i, Fin 4 → V i, (∀ i, v i ∈ K i) → fourFunctionDifference f v = 0)
    (v : ∀ i, Fin 4 → V i) (hv : ∀ i, v i ∈ fourRefinedRelation (C i) (D i) (K i)) :
    fourFunctionDifference f v = 0 := by
  classical
  have hdecomp (i : I) : ∃ u ∈ K i ⊓ fourCommonModulo (C i) (D i),
      ∃ z ∈ fourBalancedDependent (D i), u + z = v i := Submodule.mem_sup.mp (hv i)
  choose u hu z hz heq using hdecomp
  have hvEq : (fun i k => u i k + z i k) = v := by
    funext i k
    exact congrFun (heq i) k
  rw [← hvEq, four_affine_balanced_invariant f C D haffine u z (fun i => (hu i).2) hz]
  exact hK u (fun i => (hu i).1)

omit [Module R E] in
theorem four_single_input_vanish (f : (∀ i, V i) → E)
    (K : ∀ i, Submodule R (Fin 4 → V i))
    (hK : ∀ v : ∀ i, Fin 4 → V i, (∀ i, v i ∈ K i) → fourFunctionDifference f v = 0)
    (v : ∀ i, V i) (hv : ∀ i, v i ∈ (K i).map (LinearMap.proj 0))
    (i : I) (hzero : ∀ x : ∀ i, V i, x i = 0 → f x = 0)
    (hi : LinearMap.single R (fun _ : Fin 4 => V i) 0 (v i) ∈ K i) : f v = 0 := by
  classical
  have hlift (j : I) : ∃ w ∈ K j, w 0 = v j := hv j
  choose w hw hw0 using hlift
  let z : ∀ j, Fin 4 → V j := Function.update w i (LinearMap.single R (fun _ : Fin 4 => V i) 0 (v i))
  have hz (j : I) : z j ∈ K j := by
    by_cases hji : j = i
    · subst j; simpa only [z, Function.update_self] using hi
    · simpa only [z, Function.update_of_ne hji] using hw j
  have hz0 : (fun j => z j 0) = v := by
    funext j
    by_cases hji : j = i
    · subst j; simp [z, LinearMap.single_apply]
    · simpa only [z, Function.update_of_ne hji] using hw0 j
  have hz1 : f (fun j => z j 1) = 0 := hzero _ (by simp [z, LinearMap.single_apply])
  have hz2 : f (fun j => z j 2) = 0 := hzero _ (by simp [z, LinearMap.single_apply])
  have hz3 : f (fun j => z j 3) = 0 := hzero _ (by simp [z, LinearMap.single_apply])
  simpa only [fourFunctionDifference, hz0, hz1, hz2, hz3, add_zero, sub_zero] using hK z hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeDependentSelectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_native_dependent_selection_budget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let P₀ := (p + a) ^ a
      let P := (P₀ + 2) ^ 3 + 2 * P₀
      P₀ ≤ (p + C) ^ C ∧ 2 * P ≤ (p + C) ^ C ∧ (P + c) ^ c ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := (X + Polynomial.C a) ^ a
  let P := (P₀ + 2) ^ 3 + 2 * P₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (P₀ + 2 * P + (P + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p hp P₀' P'
  have hP₀ : 0 ≤ P₀' := by dsimp only [P₀']; positivity
  have hP : 0 ≤ P' := by dsimp only [P']; positivity
  have hpow : 0 ≤ (P' + c) ^ c := by positivity
  have hsum : P₀' + 2 * P' + (P' + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, P₀, P, P₀', P', Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hP, hpow, hsum],
    by linarith only [hP₀, hpow, hsum], by linarith only [hP₀, hP, hsum]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FourBalancedDual
noncomputable section
namespace OAI

section

namespace Erdos3

variable {R V E : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup E] [Module R E]

def fourDiagonalMap : V →ₗ[R] (Fin 4 → V) := LinearMap.pi (fun _ => LinearMap.id)

theorem four_annihilator_decomposition (C D : Submodule R V)
    (ℓ : (Fin 4 → V) →ₗ[R] E)
    (hℓ : ∀ z ∈ fourBalancedDependent D, ℓ z = 0)
    (v : Fin 4 → V) (hv : v ∈ fourCommonModulo C D) :
    ℓ v = ℓ (fourDiagonalMap (R := R) (v 0)) +
      ℓ (LinearMap.single R (fun _ : Fin 4 => V) 0 (fourAlternatingMap (R := R) v)) := by
  let a := fourAlternatingMap (R := R) v
  have ha : a ∈ D := fourAlternatingMap_mem_dependent C D v hv
  let z : Fin 4 → V := fun k => v k - v 0 - (Pi.single (0 : Fin 4) a : Fin 4 → V) k
  have hz : z ∈ fourBalancedDependent D := by
    apply (mem_fourBalancedDependent D z).mpr
    refine ⟨?_, ?_⟩
    · intro k
      apply D.sub_mem (((mem_fourCommonModulo C D v).mp hv).2 k)
      by_cases hk : k = 0
      · subst k; simpa only [Pi.single_eq_same] using ha
      · simpa only [Pi.single_eq_of_ne hk] using D.zero_mem
    · change (v 0 - v 0 - a) + (v 1 - v 0 - 0) - (v 2 - v 0 - 0) - (v 3 - v 0 - 0) = 0
      dsimp only [a]
      rw [fourAlternatingMap_apply]
      abel
  have h := hℓ z hz
  change ℓ (v - fourDiagonalMap (R := R) (v 0) -
    LinearMap.single R (fun _ : Fin 4 => V) 0 a) = 0 at h
  rw [map_sub, map_sub] at h
  calc
    ℓ v = (ℓ v - ℓ (fourDiagonalMap (R := R) (v 0))) +
        ℓ (fourDiagonalMap (R := R) (v 0)) := (sub_add_cancel _ _).symm
    _ = ℓ (LinearMap.single R (fun _ : Fin 4 => V) 0 a) +
        ℓ (fourDiagonalMap (R := R) (v 0)) := by rw [sub_eq_zero.mp h]
    _ = _ := add_comm _ _

theorem four_annihilator_common_zero (D : Submodule R V)
    (ℓ : (Fin 4 → V) →ₗ[R] E)
    (hℓ : ∀ z ∈ fourBalancedDependent D, ℓ z = 0) (v : V) (hv : v ∈ D) :
    ℓ (fourDiagonalMap (R := R) v) = 0 := by
  apply hℓ
  apply (mem_fourBalancedDependent D _).mpr
  exact ⟨fun _ => hv, by change v + v - v - v = 0; abel⟩

theorem four_refined_annihilator_identity (C D : Submodule R V) (hDC : D ≤ C)
    (K : Submodule R (Fin 4 → V)) (ℓ : (Fin 4 → V) →ₗ[R] E)
    (hℓ : ∀ z ∈ fourRefinedRelation C D K, ℓ z = 0)
    (v : Fin 4 → V) (hv : v ∈ fourRefinedRelation C D K) :
    ℓ (fourDiagonalMap (R := R) (v 0)) +
      ℓ (LinearMap.single R (fun _ : Fin 4 => V) 0 (v 0 + v 1 - v 2 - v 3)) = 0 := by
  have h := four_annihilator_decomposition C D ℓ
    (fun z hz => hℓ z (fourBalancedDependent_le_refined C D K hz)) v
    (fourRefinedRelation_le_common C D hDC K hv)
  rw [fourAlternatingMap_apply] at h
  exact h.symm.trans (hℓ v hv)

theorem four_refined_annihilator_petal_zero (D : Submodule R V)
    (K : Submodule R (Fin 4 → V)) (ℓ : (Fin 4 → V) →ₗ[R] E)
    (hℓ : ∀ z ∈ K, ℓ z = 0) (v : V) (hv : v ∈ fourPetalSpace D K) :
    ℓ (LinearMap.single R (fun _ : Fin 4 => V) 0 v) = 0 :=
  hℓ _ hv.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedMeanBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_expect_le_of_nonneg_bound {X : Type*} (s : Finset X) (f : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ s, f x ≤ C) : (𝔼 x ∈ s, f x) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  · exact (Finset.expect_le_expect hf).trans_eq (Finset.expect_const hs C)

theorem finiteMean_le_of_support {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (f : X → ℝ) {C : ℝ}
    (hf : ∀ x, p.weight x ≠ 0 → f x ≤ C) : p.mean f ≤ C := by
  rw [← p.mean_const C]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hf x hx) (p.nonneg x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FinitePairProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem good_pair_expect_ge {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (hA : A.Nonempty) (hB : B.Nonempty) (bad : ι → κ → Bool) {epsilon : ℝ}
    (hbad : (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
      epsilon * (A.card : ℝ) * B.card) :
    1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if bad a b then (0 : ℝ) else 1 := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hbadmean : (𝔼 a ∈ A, 𝔼 b ∈ B, if bad a b then (1 : ℝ) else 0) ≤ epsilon := by
    simp_rw [Finset.expect_eq_sum_div_card]
    rw [← Finset.sum_div, div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hbad]
  have hpoint (a : ι) (b : κ) : (if bad a b then (0 : ℝ) else 1) =
      1 - (if bad a b then (1 : ℝ) else 0) := by
    cases bad a b <;> norm_num
  simp_rw [hpoint, Finset.expect_sub_distrib, Finset.expect_const hB, Finset.expect_const hA]
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RectangleDensity
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rectangle_density_bounds {ι κ : Type*} {A S : Finset ι} {B T : Finset κ}
    (hAS : A ⊆ S) (hBT : B ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    {delta : ℝ} (hdelta : 0 < delta)
    (hprod : delta * (S.card : ℝ) * T.card ≤ (A.card : ℝ) * B.card) :
    A.Nonempty ∧ B.Nonempty ∧
      delta * (S.card : ℝ) ≤ A.card ∧ delta * (T.card : ℝ) ≤ B.card := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hAc : (0 : ℝ) ≤ A.card := by positivity
  have hBc : (0 : ℝ) ≤ B.card := by positivity
  have hASc : (A.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hAS
  have hBTc : (B.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hBT
  have hab : 0 < (A.card : ℝ) * B.card :=
    lt_of_lt_of_le (by positivity) hprod
  have ha : (0 : ℝ) < A.card := (mul_pos_iff.mp hab).resolve_right
    (fun h => (not_lt_of_ge hAc) h.1)
    |>.1
  have hb : (0 : ℝ) < B.card := (mul_pos_iff.mp hab).resolve_right
    (fun h => (not_lt_of_ge hAc) h.1)
    |>.2
  have hleft : delta * (S.card : ℝ) ≤ A.card := by
    apply (mul_le_mul_iff_left₀ hTc).mp
    nlinarith [mul_le_mul_of_nonneg_left hBTc hAc]
  have hright : delta * (T.card : ℝ) ≤ B.card := by
    apply (mul_le_mul_iff_left₀ hSc).mp
    nlinarith [mul_le_mul_of_nonneg_right hASc hBc]
  exact ⟨Finset.card_pos.mp (by exact_mod_cast ha),
    Finset.card_pos.mp (by exact_mod_cast hb), hleft, hright⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SeparatedChartExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_complex_extension_of_distance_bound
    {A Y : Type*} [PseudoMetricSpace Y] (embed : A → Y) (f : A → ℂ) (L B : ℝ≥0)
    (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (embed a) (embed b))
    (hb : ∀ a, ‖f a‖ ≤ B) :
    ∃ g : Y → ℂ, LipschitzWith (2 * L) g ∧ (∀ a, g (embed a) = f a) ∧
      ∀ y, ‖g y‖ ≤ 2 * B := by
  classical
  let S := Set.range embed
  let pre (y : S) : A := Classical.choose y.property
  have hpre (y : S) : embed (pre y) = y.val := Classical.choose_spec y.property
  have hF : LipschitzWith L (fun y : S => f (pre y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have h := hf (pre y) (pre z)
    rw [hpre y, hpre z] at h
    exact h
  obtain ⟨g, hg, heq, hgb⟩ := exists_complex_extension_from_subset S
    (fun y => f (pre y)) L B hF (fun y => hb (pre y))
  refine ⟨g, hg, ?_, hgb⟩
  intro a
  let y : S := ⟨embed a, ⟨a, rfl⟩⟩
  have hzero : dist (f (pre y)) (f a) ≤ 0 := by
    have h := hf (pre y) a
    rw [hpre y] at h
    simpa only [y, dist_self, mul_zero] using h
  exact (heq y).trans (dist_le_zero.mp hzero)

theorem exists_bounded_extension_on_separated_charts
    {A X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (chart : A → X → Y) (S : Set X) (K D L B : ℝ≥0)
    (hwithin : ∀ a x, x ∈ S → ∀ y, y ∈ S → dist x y ≤ K * dist (chart a x) (chart a y))
    (hsep : ∀ a b, a ≠ b → ∀ x, x ∈ S → ∀ y, y ∈ S →
      (1 : ℝ) ≤ D * dist (chart a x) (chart b y))
    (f : A → X → ℂ) (hf : ∀ a, LipschitzOnWith L (f a) S)
    (hb : ∀ a x, x ∈ S → ‖f a x‖ ≤ B) :
    ∃ g : Y → ℂ, LipschitzWith (2 * max (L * K) (2 * B * D)) g ∧
      (∀ a x, x ∈ S → g (chart a x) = f a x) ∧ ∀ y, ‖g y‖ ≤ 2 * B := by
  let P := {p : A × X // p.2 ∈ S}
  let embed : P → Y := fun p => chart p.val.1 p.val.2
  let F : P → ℂ := fun p => f p.val.1 p.val.2
  let C := max (L * K) (2 * B * D)
  have hLC : ((L * K : ℝ≥0) : ℝ) ≤ C := by exact_mod_cast le_max_left (L * K) (2 * B * D)
  have hDC : ((2 * B * D : ℝ≥0) : ℝ) ≤ C := by exact_mod_cast le_max_right (L * K) (2 * B * D)
  have hF (p q : P) : dist (F p) (F q) ≤ C * dist (embed p) (embed q) := by
    rcases p with ⟨⟨a, x⟩, hx⟩
    rcases q with ⟨⟨b, y⟩, hy⟩
    change dist (f a x) (f b y) ≤ C * dist (chart a x) (chart b y)
    by_cases hab : a = b
    · subst b
      calc
        _ ≤ (L : ℝ) * dist x y := (hf a).dist_le_mul x hx y hy
        _ ≤ (L : ℝ) * (K * dist (chart a x) (chart a y)) :=
          mul_le_mul_of_nonneg_left (hwithin a x hx y hy) L.coe_nonneg
        _ = ((L * K : ℝ≥0) : ℝ) * dist (chart a x) (chart a y) := by
          rw [NNReal.coe_mul, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hLC dist_nonneg
    · have hs := hsep a b hab x hx y hy
      have hn : dist (f a x) (f b y) ≤ 2 * (B : ℝ) := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hb a x hx, hb b y hy])
      calc
        _ ≤ 2 * (B : ℝ) := hn
        _ ≤ (2 * (B : ℝ)) * (D * dist (chart a x) (chart b y)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * (B : ℝ))
        _ = ((2 * B * D : ℝ≥0) : ℝ) * dist (chart a x) (chart b y) := by
          simp only [NNReal.coe_mul, NNReal.coe_ofNat]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDC dist_nonneg
  obtain ⟨g, hg, heq, hgb⟩ := exists_complex_extension_of_distance_bound embed F C B hF
    (fun p => hb p.val.1 p.val.2 p.property)
  exact ⟨g, hg, fun a x hx => heq ⟨(a, x), hx⟩, hgb⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RationalBohrWidth
noncomputable section
namespace OAI

section

namespace Erdos3.BohrWidthBudget

theorem selector_scale_lower_bound {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    1 / (1000 * d * (D + 1)) ≤
      (100 * (2 * d) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  have hceil := (Nat.ceil_lt_add_one hD).le
  have hsmall : (((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ)) ≤ 5 * (D + 1) := by
    push_cast
    linarith
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 100 * (2 * d) by positivity)
  nlinarith

theorem polynomial_denominator_le_exp {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
      Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
  have hWexp : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hd0 : 0 ≤ d := by linarith
  have hdlog : d ^ 3 ≤ Real.exp (3 * Real.log (2 + d)) := by
    calc
      d ^ 3 ≤ (2 + d) ^ 3 := pow_le_pow_left₀ hd0 (by linarith) 3
      _ = Real.exp (3 * Real.log (2 + d)) := by
        simpa only [Nat.cast_ofNat, Real.exp_log (by positivity : 0 < 2 + d)] using
          (Real.exp_nat_mul (Real.log (2 + d)) 3).symm
  have hppow : (p + 1) ^ 4 ≤ Real.exp (4 * p) := by
    calc
      (p + 1) ^ 4 ≤ Real.exp p ^ 4 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) 4
      _ = Real.exp (4 * p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul p 4).symm
  have hlog : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith)
  calc
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
        Real.exp p * Real.exp W * Real.exp (3 * Real.log (2 + d)) * Real.exp (4 * p) := by
      gcongr
    _ = Real.exp (p + W + 3 * Real.log (2 + d) + 4 * p) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hW.le hp, mul_nonneg hW.le hlog]

theorem exp_neg_budget_le_reciprocal {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (polynomial_denominator_le_exp hW hp hd)

end Erdos3.BohrWidthBudget

end

section

namespace Erdos3.BohrWidthBudget

theorem rational_width_lower_bound {u d D w v a : ℝ}
    (hu : 0 < u) (hd : 1 ≤ d) (hD : 0 ≤ D) (hw : 0 < w) (hw1 : w ≤ 1)
    (hv : w / (400 * d) ≤ v) (ha : 1 / (1000 * d * (D + 1)) ≤ a) :
    u * w / (10240000000 * d ^ 3 * (D + 1)) ≤
      min ((u / (6400 * d)) * (a * v / 2)) (u / (8 * (D + 1))) / 2 := by
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hprod : (1 / (1000 * d * (D + 1))) * (w / (400 * d)) ≤ a * v :=
    mul_le_mul ha hv (by positivity) ha0.le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_min
  · calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (6400 * d)) * ((1 / (1000 * d * (D + 1))) * (w / (400 * d)) / 2) := by
        field_simp
        ring
      _ ≤ (u / (6400 * d)) * (a * v / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod (by norm_num)) (by positivity)
  · have hd3 : 1 ≤ d ^ 3 := one_le_pow₀ hd
    have hfrac : w / (5120000000 * d ^ 3) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (D + 1)) * (w / (5120000000 * d ^ 3)) := by
        field_simp
        ring
      _ ≤ (u / (D + 1)) * (1 / 8) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = u / (8 * (D + 1)) := by field_simp

theorem rational_width_ge_exponential {epsilon C p d w : ℝ}
    (hepsilon : 0 < epsilon) (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 1 ≤ d) (hw : 0 ≤ w) :
    let W := 10240000000 * (C + 1) / epsilon
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      epsilon * Real.exp (-p) * w / (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) := by
  intro W
  have hW : 0 < W := by dsimp [W]; positivity
  have hd0 : 0 < d := by linarith
  have hbound := mul_le_mul_of_nonneg_left (exp_neg_budget_le_reciprocal hW hp hd) hw
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hden : 10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1) ≤
      10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  calc
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
        w * (1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4)) := hbound
    _ = epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4)) := by
      rw [Real.exp_neg]
      dsimp [W]
      field_simp
    _ ≤ epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end Erdos3.BohrWidthBudget

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SiftingDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

theorem exists_moment_separation {alpha threshold epsilon : ℝ}
    (halpha : 0 < alpha) (hthreshold : 0 ≤ threshold) (hgap : threshold < alpha)
    (hepsilon : 0 < epsilon) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, threshold ^ q ≤ epsilon / 2 * alpha ^ q := by
  have hr0 : 0 ≤ threshold / alpha := div_nonneg hthreshold halpha.le
  have hr1 : threshold / alpha < 1 := (div_lt_one halpha).mpr hgap
  obtain ⟨q₀, hq₀⟩ := exists_pow_lt_of_lt_one (show 0 < epsilon / 2 by positivity) hr1
  refine ⟨q₀, ?_⟩
  intro q hq
  have h : (threshold / alpha) ^ q ≤ epsilon / 2 :=
    (pow_le_pow_of_le_one hr0 hr1.le hq).trans hq₀.le
  rw [div_pow] at h
  exact (div_le_iff₀ (pow_pos halpha q)).mp h

theorem sifting_density_ge_exp {M alpha p : ℝ} (hM : 0 < M) (halpha : 1 ≤ alpha)
    (hp : 1 ≤ p) (hcap : M ≤ Real.exp p) (q : ℕ) :
    Real.exp (-(3 * (q : ℝ) * p + 1)) ≤ (alpha / (2 * M ^ 2)) ^ q / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have htwoP : (2 : ℝ) ≤ Real.exp p := htwo.trans (Real.exp_le_exp.mpr hp)
  have hden : 2 * M ^ 2 ≤ Real.exp (3 * p) := by
    calc
      _ ≤ Real.exp p * (Real.exp p) ^ 2 :=
        mul_le_mul htwoP (pow_le_pow_left₀ hM.le hcap 2) (sq_nonneg M) (Real.exp_nonneg p)
      _ = _ := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hbase : Real.exp (-3 * p) ≤ alpha / (2 * M ^ 2) := by
    calc
      _ = 1 / Real.exp (3 * p) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
      _ ≤ 1 / (2 * M ^ 2) := one_div_le_one_div_of_le (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right halpha (by positivity)
  have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) htwo
  have hpow : (Real.exp (-3 * p)) ^ q = Real.exp (-3 * (q : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ = (Real.exp (-3 * p)) ^ q * Real.exp (-1) := by
      rw [hpow, ← Real.exp_add]
      congr 1
      ring
    _ ≤ (alpha / (2 * M ^ 2)) ^ q * (1 / 2) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hbase q) hhalf
        (Real.exp_nonneg _) (pow_nonneg (div_nonneg (by linarith) (by positivity)) q)
    _ = _ := by ring

theorem sifting_density_ge_exp_quadratic {M alpha p C : ℝ}
    (hM : 0 < M) (halpha : 1 ≤ alpha) (hp : 1 ≤ p) (hcap : M ≤ Real.exp p)
    (q : ℕ) (hq : (q : ℝ) ≤ C * p) :
    Real.exp (-((3 * C + 1) * p ^ 2)) ≤ (alpha / (2 * M ^ 2)) ^ q / 2 := by
  have hp0 : 0 ≤ p := by linarith
  have hcost : 3 * (q : ℝ) * p + 1 ≤ (3 * C + 1) * p ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq hp0]
  exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (sifting_density_ge_exp hM halpha hp hcap q)

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreimanFivefoldCardinality
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def fiveTermValue (x : Fin 5 → G) : G := x 0 + x 1 + x 2 - x 3 - x 4

theorem fiveTermValue_eq_iff {A : Set G} {B : Set H} {f : G → H}
    (hf : IsAddFreimanIso 5 A B f) {x y : Fin 5 → G}
    (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A) :
    fiveTermValue (f ∘ x) = fiveTermValue (f ∘ y) ↔ fiveTermValue x = fiveTermValue y := by
  let s : Multiset G := x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ y 3 ::ₘ y 4 ::ₘ 0
  let t : Multiset G := y 0 ::ₘ y 1 ::ₘ y 2 ::ₘ x 3 ::ₘ x 4 ::ₘ 0
  have hsA : ∀ ⦃a⦄, a ∈ s → a ∈ A := by
    intro a ha
    simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    exacts [hx 0, hx 1, hx 2, hy 3, hy 4]
  have htA : ∀ ⦃a⦄, a ∈ t → a ∈ A := by
    intro a ha
    simp only [t, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    exacts [hy 0, hy 1, hy 2, hx 3, hx 4]
  have hrel := hf.map_sum_eq_map_sum hsA htA (by simp [s]) (by simp [t])
  simp only [fiveTermValue, Function.comp_apply, sub_sub, sub_eq_sub_iff_add_eq_add, add_assoc]
  simpa [s, t, add_assoc] using hrel

theorem card_fiveTermValues_le [DecidableEq G] [DecidableEq H] [Fintype H]
    (A : Finset G) {B : Set H} (f : G → H)
    (hf : IsAddFreimanIso 5 (A : Set G) B f) :
    ((Fintype.piFinset fun _ : Fin 5 => A).image fiveTermValue).card ≤ Fintype.card H := by
  classical
  let U := Fintype.piFinset fun _ : Fin 5 => A
  have hrel : ∀ x ∈ U, ∀ y ∈ U,
      fiveTermValue x = fiveTermValue y ↔
        fiveTermValue (f ∘ x) = fiveTermValue (f ∘ y) := by
    intro x hx y hy
    exact (fiveTermValue_eq_iff hf (Fintype.mem_piFinset.mp hx)
      (Fintype.mem_piFinset.mp hy)).symm
  have hcard := card_image_eq_of_same_fibers U fiveTermValue (fun x => fiveTermValue (f ∘ x)) hrel
  change (U.image fiveTermValue).card ≤ _
  rw [hcard]
  exact Finset.card_le_univ _

theorem sub_subset_fiveTermValues [DecidableEq G] (A P : Finset G)
    (hP : P ⊆ 2 • A - 2 • A) :
    A - P ⊆ (Fintype.piFinset fun _ : Fin 5 => A).image fiveTermValue := by
  classical
  intro z hz
  obtain ⟨a, ha, p, hp, rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨q, hq, hval⟩ := mem_two_nsmul_sub_two_nsmul_iff.mp (hP hp)
  let x : Fin 5 → G := ![a, q.neg₁, q.neg₂, q.pos₁, q.pos₂]
  have hx : x ∈ Fintype.piFinset (fun _ : Fin 5 => A) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hq.2.2.1
    · exact hq.2.2.2
    · exact hq.1
    · exact hq.2.1
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  rw [← hval]
  change a + q.neg₁ + q.neg₂ - q.pos₁ - q.pos₂ = a - (q.pos₁ + q.pos₂ - q.neg₁ - q.neg₂)
  abel

theorem card_sub_le_of_fourfold_subset [DecidableEq G] [DecidableEq H] [Fintype H]
    (A P : Finset G) {B : Set H} (f : G → H)
    (hf : IsAddFreimanIso 5 (A : Set G) B f) (hP : P ⊆ 2 • A - 2 • A) :
    (A - P).card ≤ Fintype.card H :=
  (Finset.card_le_card (sub_subset_fiveTermValues A P hP)).trans (card_fiveTermValues_le A f hf)

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ProperAffineBoxRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def centeredScalarBlock (R k : ℕ) (x : ℤ) : ℕ :=
  (x + (R : ℤ)).toNat / (2 * (R / (2 * k)) + 1)

def centeredScalarCenter (R k c : ℕ) : ℤ :=
  (c : ℤ) * (2 * (R / (2 * k) : ℕ) + 1) - R + (R / (2 * k) : ℕ)

theorem centeredScalarBlock_lt (R k : ℕ) (hk : 0 < k) (x : ℤ)
    (hx : |x| ≤ (R : ℤ)) : centeredScalarBlock R k x < 4 * k := by
  have htwo : 0 < 2 * k := by omega
  have hR := Nat.lt_mul_div_succ R htwo
  have ht : (x + (R : ℤ)).toNat ≤ 2 * R := by
    have h := abs_le.mp hx
    omega
  have hku : 0 ≤ k * (R / (2 * k)) := Nat.zero_le _
  have hcover : 2 * R < 4 * k * (2 * (R / (2 * k)) + 1) := by
    nlinarith only [hR, hku]
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (R / (2 * k)) + 1)).mpr
  exact ht.trans_lt hcover

theorem centeredScalarCenter_offset (R k : ℕ) (x : ℤ)
    (hx : |x| ≤ (R : ℤ)) :
    |x - centeredScalarCenter R k (centeredScalarBlock R k x)| ≤ (R / (2 * k) : ℕ) := by
  let t := (x + (R : ℤ)).toNat
  let L := 2 * (R / (2 * k)) + 1
  have ht : (t : ℤ) = x + R := by
    apply Int.toNat_of_nonneg
    have h := abs_le.mp hx
    omega
  have hmod : t % L < L := Nat.mod_lt t (by dsimp [L]; omega)
  have hrem : ((t % L : ℕ) : ℤ) + (L : ℤ) * (t / L : ℕ) = x + R := by
    rw [← ht]
    exact_mod_cast Nat.mod_add_div t L
  have hcancel : x - centeredScalarCenter R k (centeredScalarBlock R k x) =
      (t % L : ℕ) - (R / (2 * k) : ℕ) := by
    unfold centeredScalarCenter centeredScalarBlock
    change x - ((t / L : ℕ) * (2 * ((R / (2 * k) : ℕ) : ℤ) + 1) - R +
      ((R / (2 * k) : ℕ) : ℤ)) = ((t % L : ℕ) : ℤ) - ((R / (2 * k) : ℕ) : ℤ)
    have hL : (L : ℤ) = 2 * ((R / (2 * k) : ℕ) : ℤ) + 1 := by
      simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hL] at hrem
    nlinarith only [hrem]
  have hmod' : ((t % L : ℕ) : ℤ) ≤ 2 * ((R / (2 * k) : ℕ) : ℤ) := by
    have h : t % L ≤ 2 * (R / (2 * k)) := Nat.le_of_lt_succ hmod
    exact_mod_cast h
  rw [hcancel, abs_le]
  constructor <;> linarith only [hmod', Int.natCast_nonneg (t % L)]

theorem exists_dense_centered_box_block {ι α : Type*} [Fintype ι]
    (S : Finset α) (hS : S.Nonempty) (x : α → ι → ℤ) (R : ι → ℕ)
    (k : ℕ) (hk : 0 < k) (hbound : ∀ a ∈ S, ∀ i, |x a i| ≤ (R i : ℤ)) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ (4 * k) ^ Fintype.card ι * T.card ∧
      ∃ c : ι → ℤ, ∀ a ∈ T, ∀ i, |x a i - c i| ≤ (R i / (2 * k) : ℕ) := by
  classical
  have hfour : 0 < 4 * k := by omega
  let : NeZero (4 * k) := ⟨hfour.ne'⟩
  let label (a : α) (i : ι) : Fin (4 * k) :=
    ⟨centeredScalarBlock (R i) k (x a i) % (4 * k), Nat.mod_lt _ hfour⟩
  obtain ⟨b, hT, hsize⟩ := FreimanModel.exists_nonempty_large_fiber S hS label
  let T := S.filter fun a => label a = b
  refine ⟨T, Finset.filter_subset _ _, hT, ?_,
    (fun i => centeredScalarCenter (R i) k (b i).val), ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hsize
  · intro a ha i
    have hmem := (Finset.mem_filter.mp ha).1
    have heq := congrArg Fin.val (congrFun (Finset.mem_filter.mp ha).2 i)
    have hlt := centeredScalarBlock_lt (R i) k hk (x a i) (hbound a hmem i)
    change centeredScalarBlock (R i) k (x a i) % (4 * k) = (b i).val at heq
    rw [Nat.mod_eq_of_lt hlt] at heq
    change |x a i - centeredScalarCenter (R i) k (b i).val| ≤ (R i / (2 * k) : ℕ)
    rw [← heq]
    exact centeredScalarCenter_offset (R i) k (x a i) (hbound a hmem i)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_dense_proper_coordinate_restriction
    {r : ℕ} {G : Type*} [AddCommGroup G] (J : Finset G) (hJ : J.Nonempty)
    (R : Fin r → ℕ) (η : (Fin r → ℤ) →+ G) (a : G)
    (x : {h // h ∈ J} → Fin r → ℤ)
    (hx : ∀ h i, |x h i| ≤ (R i : ℤ))
    (hrepr : ∀ h, h.val = a + η (x h)) :
    let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J.card + 1
    ∃ (T : Finset G) (hTJ : T ⊆ J), T.Nonempty ∧
      J.card ≤ (4 * k) ^ r * T.card ∧
      ∃ c : Fin r → ℤ,
        Set.InjOn η (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) ∧
        ∀ h : {h // h ∈ T}, ∀ i,
          |x ⟨h.val, hTJ h.property⟩ i - c i| ≤ (R i / (2 * k) : ℕ) := by
  intro k
  classical
  let : Nonempty {h // h ∈ J} := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  have hk : 0 < k := Nat.succ_pos _
  have hproper := injOn_shrunk_integer_box_of_distinct_points J hJ R η a
    (fun h hh => ⟨x ⟨h, hh⟩, hx ⟨h, hh⟩, hrepr ⟨h, hh⟩⟩)
  obtain ⟨U, _hUuniv, hU, hsize, c, hsmall⟩ :=
    exists_dense_centered_box_block (Finset.univ : Finset {h // h ∈ J})
      Finset.univ_nonempty x R k hk (fun h _ => hx h)
  let T := U.image Subtype.val
  have hTJ : T ⊆ J := by
    intro h hh
    obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hh
    exact h'.property
  have hcard : T.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨T, hTJ, hU.image _, ?_, c, hproper, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin, hcard] using hsize
  · intro h i
    obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp h.property
    have hident : h' = ⟨h.val, hTJ h.property⟩ := Subtype.ext heq
    simpa only [hident] using hsmall h' hh' i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedCoefficientEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem bounded_coefficients_evaluation_error {J : Type*} [Fintype J]
    (P Q : MvPolynomial J ℝ) {s : ℕ} (hP : P.totalDegree ≤ s) (hQ : Q.totalDegree ≤ s)
    {η B : ℝ} (hη : 0 ≤ η) (hB : 1 ≤ B)
    (hcoeff : ∀ e : BoundedIntegerExponent J s, |P.coeff e.val - Q.coeff e.val| ≤ η)
    (x : J → ℝ) (hx : ∀ j, |x j| ≤ B) :
    |aeval x P - aeval x Q| ≤ ((s + 1) * (Fintype.card J + 1) ^ s : ℕ) * η * B ^ s := by
  have hdeg : (P - Q).totalDegree ≤ s := (totalDegree_sub P Q).trans (max_le hP hQ)
  have hmass : realPolynomialMass (P - Q) ≤ ((s + 1) * (Fintype.card J + 1) ^ s : ℕ) * η := by
    calc
      _ ≤ ∑ _e ∈ (P - Q).support, η := by
        apply Finset.sum_le_sum
        intro e he
        simpa only [coeff_sub] using hcoeff ⟨e, (le_totalDegree he).trans hdeg⟩
      _ = ((P - Q).support.card : ℝ) * η := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (polynomial_support_card_le _ hdeg)) hη
  rw [← map_sub]
  exact (abs_aeval_le_mass_box (P - Q) x hB hx hdeg).trans
    (mul_le_mul_of_nonneg_right hmass (pow_nonneg (zero_le_one.trans hB) s))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformParameterNet
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_uniform_parameter_net {J Ω : Type*} [Fintype J] [Nonempty Ω]
    (f : Ω → J → ℝ) {B : ℝ} (hB : 0 < B) (hf : ∀ x j, |f x j| ≤ B)
    {N : ℕ} (hN : 0 < N) :
    ∃ (code : Ω → J → Fin (N + 1)) (rep : (J → Fin (N + 1)) → Ω),
      ∀ x, dist (f x) (f (rep (code x))) ≤ 4 * B / N := by
  classical
  choose code hcode using fun x => exists_uniformBoxGrid_approx hB hN (f x) (hf x)
  let rep : (J → Fin (N + 1)) → Ω := fun i =>
    if h : ∃ x, code x = i then h.choose else Classical.choice inferInstance
  have hrep (x : Ω) : code (rep (code x)) = code x := by
    have h : ∃ y, code y = code x := ⟨x, rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  refine ⟨code, rep, fun x => ?_⟩
  calc
    dist (f x) (f (rep (code x))) ≤
        dist (f x) (uniformBoxGrid B N (code x)) +
          dist (uniformBoxGrid B N (code x)) (f (rep (code x))) := dist_triangle _ _ _
    _ ≤ 2 * B / N + 2 * B / N := by
      apply add_le_add (hcode x)
      have hr := hcode (rep (code x))
      rw [hrep x] at hr
      exact (dist_comm _ _).trans_le hr
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteWindowWeightError
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem finite_window_weight_error {V : Type*}
    (s t : Finset V) (a b φ : V → ℂ) (ε C : ℝ)
    (ha : ∀ v ∈ s, ‖a v‖ ≤ C) (hb : ∀ v ∈ t, ‖b v‖ ≤ C)
    (he : ∀ v ∈ s, v ∈ t → ‖a v - b v‖ ≤ ε) :
    ‖(∑ v ∈ s, a v * φ v) - ∑ v ∈ t, b v * φ v‖ ≤
      ∑ v ∈ s ∪ t, (if v ∈ s ∩ t then ε else C) * ‖φ v‖ := by
  have hs : (∑ v ∈ s, a v * φ v) =
      ∑ v ∈ s ∪ t, (if v ∈ s then a v else 0) * φ v := by
    calc
      _ = ∑ v ∈ s, (if v ∈ s then a v else 0) * φ v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [ite_eq_left hv]
      _ = _ := Finset.sum_subset Finset.subset_union_left (by
        intro v _ hv
        simp only [ite_eq_right hv, zero_mul])
  have ht : (∑ v ∈ t, b v * φ v) =
      ∑ v ∈ s ∪ t, (if v ∈ t then b v else 0) * φ v := by
    calc
      _ = ∑ v ∈ t, (if v ∈ t then b v else 0) * φ v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [ite_eq_left hv]
      _ = _ := Finset.sum_subset Finset.subset_union_right (by
        intro v _ hv
        simp only [ite_eq_right hv, zero_mul])
  rw [hs, ht, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hvs : v ∈ s
  · by_cases hvt : v ∈ t
    · simpa only [ite_eq_left hvs, ite_eq_left hvt, ite_eq_left (Finset.mem_inter.mpr ⟨hvs, hvt⟩)] using he v hvs hvt
    · have hnot : v ∉ s ∩ t := fun h => hvt (Finset.mem_inter.mp h).2
      simpa only [ite_eq_left hvs, ite_eq_right hvt, ite_eq_right hnot, sub_zero] using ha v hvs
  · have hvt : v ∈ t := (Finset.mem_union.mp hv).resolve_left hvs
    have hnot : v ∉ s ∩ t := fun h => hvs (Finset.mem_inter.mp h).1
    simpa only [ite_eq_right hvs, ite_eq_left hvt, ite_eq_right hnot, zero_sub, norm_neg] using hb v hvt

namespace FiniteProbabilityWeights

theorem norm_window_weight_error {Ω V : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (s t : Ω → Finset V)
    (a b φ : Ω → V → ℂ) (ε C : ℝ) {Z : ℝ} (hZ : 0 < Z)
    (ha : ∀ y, p.weight y ≠ 0 → ∀ v ∈ s y, ‖a y v‖ ≤ C)
    (hb : ∀ y, p.weight y ≠ 0 → ∀ v ∈ t y, ‖b y v‖ ≤ C)
    (he : ∀ y, p.weight y ≠ 0 → ∀ v ∈ s y, v ∈ t y → ‖a y v - b y v‖ ≤ ε) :
    ‖p.complexMean (fun y => ∑ v ∈ s y, a y v * φ y v) / (Z : ℂ) -
      p.complexMean (fun y => ∑ v ∈ t y, b y v * φ y v) / (Z : ℂ)‖ ≤
      p.mean (fun y => ∑ v ∈ s y ∪ t y,
        (if v ∈ s y ∩ t y then ε else C) * ‖φ y v‖) / Z := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  exact p.norm_complexMean_sub_le _ _ _ (fun y hy =>
    finite_window_weight_error (s y) (t y) (a y) (b y) (φ y) ε C (ha y hy) (hb y hy) (he y hy))

end FiniteProbabilityWeights
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastGoodPathMeanNorm
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem forecastUniformAtomTransfer
    {Sample Term : Type*} [Fintype Sample] [Fintype Term]
    (μ : FiniteProbabilityWeights Sample)
    (target signal : Sample → ℂ) (coefficient : Term → ℂ)
    (atom : Term → Sample → ℂ) {M ε δ : ℝ}
    (hε : 0 ≤ ε)
    (happrox : ∀ x, ‖target x - ∑ t, coefficient t * atom t x‖ ≤ δ)
    (hmass : (∑ t, ‖coefficient t‖) ≤ M)
    (hsignal : ∀ x, ‖signal x‖ ≤ 1)
    (hatom : ∀ t, ‖μ.complexMean (fun x => signal x * atom t x)‖ ≤ ε) :
    ‖μ.complexMean (fun x => signal x * target x)‖ ≤ M * ε + δ := by
  let model := fun x => ∑ t, coefficient t * atom t x
  have hmodel : μ.complexMean (fun x => signal x * model x) =
      ∑ t, coefficient t * μ.complexMean (fun x => signal x * atom t x) := by
    unfold FiniteProbabilityWeights.complexMean
    simp only [model, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hmodelBound : ‖μ.complexMean (fun x => signal x * model x)‖ ≤ M * ε := by
    rw [hmodel]
    calc
      _ ≤ ∑ t, ‖coefficient t * μ.complexMean (fun x => signal x * atom t x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ t, ‖coefficient t‖ * ε := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hatom t) (norm_nonneg _)
      _ = (∑ t, ‖coefficient t‖) * ε := (Finset.sum_mul ..).symm
      _ ≤ M * ε := mul_le_mul_of_nonneg_right hmass hε
  have herror : ‖μ.complexMean (fun x => signal x * target x) -
      μ.complexMean (fun x => signal x * model x)‖ ≤ δ := by
    apply (μ.norm_complexMean_sub_le _ _ (fun _ => δ) ?_).trans_eq (μ.mean_const δ)
    intro x _
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hsignal x)).trans (happrox x)
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (μ.complexMean (fun x => signal x * target x))
    (μ.complexMean (fun x => signal x * model x)) 0
  simp only [sub_zero] at htriangle
  exact (htriangle.trans (add_le_add herror hmodelBound)).trans_eq (add_comm δ (M * ε))

theorem forecastUniformAtomTransfer_outer
    {Path Sample : Type*} [Fintype Path] [Fintype Sample]
    (p : FiniteProbabilityWeights Path) (μ : Path → FiniteProbabilityWeights Sample)
    (Term : Path → Type*) [∀ path, Fintype (Term path)]
    (target signal : Path → Sample → ℂ)
    (coefficient : (path : Path) → Term path → ℂ)
    (atom : (path : Path) → Term path → Sample → ℂ) {M ε δ : ℝ}
    (hε : 0 ≤ ε)
    (happrox : ∀ path x, ‖target path x - ∑ t, coefficient path t * atom path t x‖ ≤ δ)
    (hmass : ∀ path, (∑ t, ‖coefficient path t‖) ≤ M)
    (hsignal : ∀ path x, ‖signal path x‖ ≤ 1)
    (hatom : ∀ path t,
      ‖(μ path).complexMean (fun x => signal path x * atom path t x)‖ ≤ ε) :
    ‖p.complexMean (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x))‖ ≤ M * ε + δ := by
  apply (p.norm_complexMean_le_mean_norm _).trans
  exact (p.mean_mono (fun path => forecastUniformAtomTransfer (μ path)
    (target path) (signal path) (coefficient path) (atom path) hε
    (happrox path) (hmass path) (hsignal path) (hatom path))).trans_eq
    (p.mean_const (M * ε + δ))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem forecastBoundedSignalTransfer
    {Sample Term : Type*} [Fintype Sample] [Fintype Term]
    (μ : FiniteProbabilityWeights Sample)
    (target signal : Sample → ℂ) (coefficient : Term → ℂ)
    (atom : Term → Sample → ℂ) {M ε δ B : ℝ}
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (happrox : ∀ x, ‖target x - ∑ t, coefficient t * atom t x‖ ≤ δ)
    (hmass : (∑ t, ‖coefficient t‖) ≤ M)
    (hsignal : ∀ x, ‖signal x‖ ≤ B)
    (hatom : ∀ t, ‖μ.complexMean (fun x => signal x * atom t x)‖ ≤ ε) :
    ‖μ.complexMean (fun x => signal x * target x)‖ ≤ M * ε + B * δ := by
  let model := fun x => ∑ t, coefficient t * atom t x
  have hmodel : μ.complexMean (fun x => signal x * model x) =
      ∑ t, coefficient t * μ.complexMean (fun x => signal x * atom t x) := by
    unfold FiniteProbabilityWeights.complexMean
    simp only [model, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hmodelBound : ‖μ.complexMean (fun x => signal x * model x)‖ ≤ M * ε := by
    rw [hmodel]
    calc
      _ ≤ ∑ t, ‖coefficient t * μ.complexMean (fun x => signal x * atom t x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ t, ‖coefficient t‖ * ε := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hatom t) (norm_nonneg _)
      _ = (∑ t, ‖coefficient t‖) * ε := (Finset.sum_mul ..).symm
      _ ≤ M * ε := mul_le_mul_of_nonneg_right hmass hε
  have herror : ‖μ.complexMean (fun x => signal x * target x) -
      μ.complexMean (fun x => signal x * model x)‖ ≤ B * δ := by
    apply (μ.norm_complexMean_sub_le _ _ (fun _ => B * δ) ?_).trans_eq (μ.mean_const (B * δ))
    intro x _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hsignal x) (happrox x) (norm_nonneg _) hB
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (μ.complexMean (fun x => signal x * target x))
    (μ.complexMean (fun x => signal x * model x)) 0
  simp only [sub_zero] at htriangle
  exact (htriangle.trans (add_le_add herror hmodelBound)).trans_eq (add_comm (B * δ) (M * ε))

theorem exists_forecast_detecting_atom
    {Sample Term : Type*} [Fintype Sample] [Fintype Term]
    (μ : FiniteProbabilityWeights Sample) (target signal : Sample → ℂ)
    (coefficient : Term → ℂ) (atom : Term → Sample → ℂ)
    {a B M : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hsignal : ∀ x, ‖signal x‖ ≤ B)
    (happrox : ∀ x, ‖target x - ∑ t, coefficient t * atom t x‖ ≤ a / (2 * (B + 1)))
    (hmass : (∑ t, ‖coefficient t‖) ≤ M)
    (hlarge : a ≤ ‖μ.complexMean (fun x => signal x * target x)‖) :
    ∃ t, a / (4 * (M + 1)) ≤ ‖μ.complexMean (fun x => signal x * atom t x)‖ := by
  by_contra! hn
  have hu := forecastBoundedSignalTransfer μ target signal coefficient atom
    (show 0 ≤ a / (4 * (M + 1)) by positivity) hB happrox hmass hsignal
    (fun t => (hn t).le)
  have hm : M * (a / (4 * (M + 1))) ≤ a / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * (M + 1))]
    nlinarith
  have hb : B * (a / (2 * (B + 1))) ≤ a / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (B + 1))]
    nlinarith
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

universe uTerm

theorem forecastUniformAtomTransfer_integral_of_exists
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (μ : Path → FiniteProbabilityWeights Sample)
    (target signal : Path → Sample → ℂ) {M ε δ : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : AEStronglyMeasurable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p)
    (hsignal : ∀ᵐ path ∂p, ∀ x, ‖signal path x‖ ≤ 1)
    (hmodels : ∀ᵐ path ∂p,
      ∃ (Term : Type uTerm) (termFinite : Fintype Term),
        let _ := termFinite
        ∃ (coefficient : Term → ℂ) (atom : Term → Sample → ℂ),
          (∀ x, ‖target path x - ∑ t, coefficient t * atom t x‖ ≤ δ) ∧
          (∑ t, ‖coefficient t‖) ≤ M ∧
          ∀ t, ‖(μ path).complexMean (fun x => signal path x * atom t x)‖ ≤ ε) :
    Integrable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p ∧
    ‖∫ path, (μ path).complexMean (fun x => signal path x * target path x) ∂p‖ ≤
      M * ε + δ := by
  have hbound : ∀ᵐ path ∂p,
      ‖(μ path).complexMean (fun x => signal path x * target path x)‖ ≤ M * ε + δ := by
    filter_upwards [hsignal, hmodels] with path hs hm
    obtain ⟨Term, termFinite, coefficient, atom, happ, hmass, hatom⟩ := hm
    let _ := termFinite
    exact forecastUniformAtomTransfer (μ path) (target path) (signal path)
      coefficient atom hε happ hmass hs hatom
  refine ⟨Integrable.of_bound hmeas (M * ε + δ) hbound, ?_⟩
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound

theorem forecastUniformAtomTransfer_integral
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (μ : Path → FiniteProbabilityWeights Sample)
    (Term : Path → Type uTerm) [∀ path, Fintype (Term path)]
    (target signal : Path → Sample → ℂ)
    (coefficient : (path : Path) → Term path → ℂ)
    (atom : (path : Path) → Term path → Sample → ℂ) {M ε δ : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : AEStronglyMeasurable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p)
    (happrox : ∀ᵐ path ∂p,
      ∀ x, ‖target path x - ∑ t, coefficient path t * atom path t x‖ ≤ δ)
    (hmass : ∀ᵐ path ∂p, (∑ t, ‖coefficient path t‖) ≤ M)
    (hsignal : ∀ᵐ path ∂p, ∀ x, ‖signal path x‖ ≤ 1)
    (hatom : ∀ᵐ path ∂p, ∀ t,
      ‖(μ path).complexMean (fun x => signal path x * atom path t x)‖ ≤ ε) :
    Integrable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p ∧
    ‖∫ path, (μ path).complexMean (fun x => signal path x * target path x) ∂p‖ ≤
      M * ε + δ := by
  apply forecastUniformAtomTransfer_integral_of_exists p μ target signal hε hmeas hsignal
  filter_upwards [happrox, hmass, hatom] with path happ hm ha
  exact ⟨Term path, inferInstance, coefficient path, atom path, happ, hm, ha⟩

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators
universe uTerm

theorem norm_integral_le_good_bound_add_exception
    {Path : Type*} [MeasurableSpace Path] (p : Measure Path) [IsProbabilityMeasure p]
    (f : Path → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {B C η : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable f p)
    (hglobal : ∀ᵐ path ∂p, ‖f path‖ ≤ B)
    (hgood : ∀ᵐ path ∂p, path ∉ bad → ‖f path‖ ≤ C)
    (hprob : p.real bad ≤ η) :
    Integrable f p ∧ ‖∫ path, f path ∂p‖ ≤ C + B * η := by
  have hf : Integrable f p := Integrable.of_bound hmeas B hglobal
  have hbi : Integrable (bad.indicator (fun _ : Path => B)) p :=
    (integrable_const B).indicator hbad
  have henv : ∀ᵐ path ∂p, ‖f path‖ ≤ C + bad.indicator (fun _ : Path => B) path := by
    filter_upwards [hglobal, hgood] with path hg hh
    by_cases hx : path ∈ bad
    · simp only [Set.indicator_of_mem hx]
      linarith
    · simpa only [Set.indicator_of_notMem hx, add_zero] using hh hx
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ path, ‖f path‖ ∂p := norm_integral_le_integral_norm f
    _ ≤ ∫ path, C + bad.indicator (fun _ : Path => B) path ∂p :=
      integral_mono_ae hf.norm ((integrable_const C).add hbi) henv
    _ = C + B * p.real bad := by
      rw [integral_add (integrable_const C) hbi, integral_const,
        integral_indicator_const B hbad, probReal_univ, one_smul, smul_eq_mul, mul_comm]
    _ ≤ C + B * η := add_le_add_right (mul_le_mul_of_nonneg_left hprob hB) C

theorem forecastUniformAtomTransfer_integral_of_exists_off_exception
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (μ : Path → FiniteProbabilityWeights Sample)
    (target signal : Path → Sample → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {M ε δ B η : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hmeas : AEStronglyMeasurable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p)
    (hglobal : ∀ᵐ path ∂p,
      ‖(μ path).complexMean (fun x => signal path x * target path x)‖ ≤ B)
    (hsignal : ∀ᵐ path ∂p, ∀ x, ‖signal path x‖ ≤ 1)
    (hmodels : ∀ᵐ path ∂p, path ∉ bad →
      ∃ (Term : Type uTerm) (termFinite : Fintype Term),
        let _ := termFinite
        ∃ (coefficient : Term → ℂ) (atom : Term → Sample → ℂ),
          (∀ x, ‖target path x - ∑ t, coefficient t * atom t x‖ ≤ δ) ∧
          (∑ t, ‖coefficient t‖) ≤ M ∧
          ∀ t, ‖(μ path).complexMean (fun x => signal path x * atom t x)‖ ≤ ε)
    (hprob : p.real bad ≤ η) :
    Integrable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p ∧
    ‖∫ path, (μ path).complexMean (fun x => signal path x * target path x) ∂p‖ ≤
      M * ε + δ + B * η := by
  apply norm_integral_le_good_bound_add_exception p _ bad hbad hB
    (add_nonneg (mul_nonneg hM hε) hδ) hmeas hglobal _ hprob
  filter_upwards [hsignal, hmodels] with path hs hm
  intro hg
  obtain ⟨Term, termFinite, coefficient, atom, happ, hmass, hatom⟩ := hm hg
  let _ := termFinite
  exact forecastUniformAtomTransfer (μ path) (target path) (signal path)
    coefficient atom hε happ hmass hs hatom

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators
universe uTerm

theorem integral_norm_le_good_bound_add_exception
    {Path : Type*} [MeasurableSpace Path] (p : Measure Path) [IsProbabilityMeasure p]
    (f : Path → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {B C η : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable f p)
    (hglobal : ∀ᵐ path ∂p, ‖f path‖ ≤ B)
    (hgood : ∀ᵐ path ∂p, path ∉ bad → ‖f path‖ ≤ C)
    (hprob : p.real bad ≤ η) :
    Integrable f p ∧ (∫ path, ‖f path‖ ∂p) ≤ C + B * η := by
  have hf : Integrable f p := Integrable.of_bound hmeas B hglobal
  have hbi : Integrable (bad.indicator (fun _ : Path => B)) p :=
    (integrable_const B).indicator hbad
  have henv : ∀ᵐ path ∂p, ‖f path‖ ≤ C + bad.indicator (fun _ : Path => B) path := by
    filter_upwards [hglobal, hgood] with path hg hh
    by_cases hx : path ∈ bad
    · simp only [Set.indicator_of_mem hx]
      linarith
    · simpa only [Set.indicator_of_notMem hx, add_zero] using hh hx
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ path, C + bad.indicator (fun _ : Path => B) path ∂p :=
      integral_mono_ae hf.norm ((integrable_const C).add hbi) henv
    _ = C + B * p.real bad := by
      rw [integral_add (integrable_const C) hbi, integral_const,
        integral_indicator_const B hbad, probReal_univ, one_smul, smul_eq_mul, mul_comm]
    _ ≤ C + B * η := add_le_add_right (mul_le_mul_of_nonneg_left hprob hB) C

theorem forecastUniformAtomTransfer_mean_norm_of_exists_off_exception
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (μ : Path → FiniteProbabilityWeights Sample)
    (target signal : Path → Sample → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {M ε δ B η : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hmeas : AEStronglyMeasurable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p)
    (hglobal : ∀ᵐ path ∂p,
      ‖(μ path).complexMean (fun x => signal path x * target path x)‖ ≤ B)
    (hsignal : ∀ᵐ path ∂p, ∀ x, ‖signal path x‖ ≤ 1)
    (hmodels : ∀ᵐ path ∂p, path ∉ bad →
      ∃ (Term : Type uTerm) (termFinite : Fintype Term),
        let _ := termFinite
        ∃ (coefficient : Term → ℂ) (atom : Term → Sample → ℂ),
          (∀ x, ‖target path x - ∑ t, coefficient t * atom t x‖ ≤ δ) ∧
          (∑ t, ‖coefficient t‖) ≤ M ∧
          ∀ t, ‖(μ path).complexMean (fun x => signal path x * atom t x)‖ ≤ ε)
    (hprob : p.real bad ≤ η) :
    Integrable (fun path =>
      (μ path).complexMean (fun x => signal path x * target path x)) p ∧
    (∫ path, ‖(μ path).complexMean (fun x => signal path x * target path x)‖ ∂p) ≤
      M * ε + δ + B * η := by
  apply integral_norm_le_good_bound_add_exception p _ bad hbad hB
    (add_nonneg (mul_nonneg hM hε) hδ) hmeas hglobal _ hprob
  filter_upwards [hsignal, hmodels] with path hs hm
  intro hg
  obtain ⟨Term, termFinite, coefficient, atom, happ, hmass, hatom⟩ := hm hg
  let _ := termFinite
  exact forecastUniformAtomTransfer (μ path) (target path) (signal path)
    coefficient atom hε happ hmass hs hatom

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators
universe uTerm

theorem physicalForecastComparison_mean_norm
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (actual : Path → ℂ) (μ : Path → FiniteProbabilityWeights Sample)
    (target signal : Path → Sample → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {M ε δ ζ B η : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hζ : 0 ≤ ζ) (hB : 0 ≤ B)
    (hmeas : AEStronglyMeasurable actual p)
    (hglobal : ∀ᵐ path ∂p, ‖actual path‖ ≤ B)
    (hcomparison : ∀ᵐ path ∂p, path ∉ bad →
      ‖actual path - (μ path).complexMean (fun x => signal path x * target path x)‖ ≤ ζ)
    (hsignal : ∀ᵐ path ∂p, path ∉ bad → ∀ x, ‖signal path x‖ ≤ 1)
    (hmodels : ∀ᵐ path ∂p, path ∉ bad →
      ∃ (Term : Type uTerm) (termFinite : Fintype Term),
        let _ := termFinite
        ∃ (coefficient : Term → ℂ) (atom : Term → Sample → ℂ),
          (∀ x, ‖target path x - ∑ t, coefficient t * atom t x‖ ≤ δ) ∧
          (∑ t, ‖coefficient t‖) ≤ M ∧
          ∀ t, ‖(μ path).complexMean (fun x => signal path x * atom t x)‖ ≤ ε)
    (hprob : p.real bad ≤ η) :
    Integrable actual p ∧ (∫ path, ‖actual path‖ ∂p) ≤ ζ + (M * ε + δ) + B * η := by
  apply integral_norm_le_good_bound_add_exception p actual bad hbad hB
    (add_nonneg hζ (add_nonneg (mul_nonneg hM hε) hδ)) hmeas hglobal _ hprob
  filter_upwards [hcomparison, hsignal, hmodels] with path hcomp hs hm
  intro hg
  obtain ⟨Term, termFinite, coefficient, atom, happ, hmass, hatom⟩ := hm hg
  let _ := termFinite
  have hc := forecastUniformAtomTransfer (μ path) (target path) (signal path)
    coefficient atom hε happ hmass (hs hg) hatom
  have ht := norm_sub_le_norm_sub_add_norm_sub (actual path)
    ((μ path).complexMean (fun x => signal path x * target path x)) 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add (hcomp hg) hc)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators
universe uTerm

theorem integral_norm_off_exception_le
    {Path : Type*} [MeasurableSpace Path]
    (p : Measure Path) [IsProbabilityMeasure p]
    (f : Path → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {C : ℝ} (hC : 0 ≤ C) (hmeas : AEStronglyMeasurable f p)
    (hgood : ∀ᵐ path ∂p, path ∉ bad → ‖f path‖ ≤ C) :
    Integrable (badᶜ.indicator f) p ∧
      (∫ path, ‖badᶜ.indicator f path‖ ∂p) ≤ C := by
  have hbound : ∀ᵐ path ∂p, ‖badᶜ.indicator f path‖ ≤ C := by
    filter_upwards [hgood] with path hg
    by_cases hb : path ∈ badᶜ
    · simpa only [Set.indicator_of_mem hb] using hg hb
    · simpa only [Set.indicator_of_notMem hb, norm_zero] using hC
  have hi : Integrable (badᶜ.indicator f) p :=
    Integrable.of_bound (hmeas.indicator hbad.compl) C hbound
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _, C ∂p := integral_mono_ae hi.norm (integrable_const C) hbound
    _ = C := by simp

theorem physicalForecastComparison_good_mean_norm
    {Path Sample : Type*} [MeasurableSpace Path] [Fintype Sample]
    (p : Measure Path) [IsProbabilityMeasure p]
    (actual : Path → ℂ) (μ : Path → FiniteProbabilityWeights Sample)
    (target signal : Path → Sample → ℂ) (bad : Set Path) (hbad : MeasurableSet bad)
    {M ε δ ζ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hmeas : AEStronglyMeasurable actual p)
    (hcomparison : ∀ᵐ path ∂p, path ∉ bad →
      ‖actual path - (μ path).complexMean (fun x => signal path x * target path x)‖ ≤ ζ)
    (hsignal : ∀ᵐ path ∂p, path ∉ bad → ∀ x, ‖signal path x‖ ≤ 1)
    (hmodels : ∀ᵐ path ∂p, path ∉ bad →
      ∃ (Term : Type uTerm) (termFinite : Fintype Term),
        let _ := termFinite
        ∃ (coefficient : Term → ℂ) (atom : Term → Sample → ℂ),
          (∀ x, ‖target path x - ∑ t, coefficient t * atom t x‖ ≤ δ) ∧
          (∑ t, ‖coefficient t‖) ≤ M ∧
          ∀ t, ‖(μ path).complexMean (fun x => signal path x * atom t x)‖ ≤ ε) :
    Integrable (badᶜ.indicator actual) p ∧
      (∫ path, ‖badᶜ.indicator actual path‖ ∂p) ≤ ζ + (M * ε + δ) := by
  apply integral_norm_off_exception_le p actual bad hbad
    (add_nonneg hζ (add_nonneg (mul_nonneg hM hε) hδ)) hmeas
  filter_upwards [hcomparison, hsignal, hmodels] with path hcomp hs hm
  intro hg
  obtain ⟨Term, termFinite, coefficient, atom, happ, hmass, hatom⟩ := hm hg
  let _ := termFinite
  have hc := forecastUniformAtomTransfer (μ path) (target path) (signal path)
    coefficient atom hε happ hmass (hs hg) hatom
  have ht := norm_sub_le_norm_sub_add_norm_sub (actual path)
    ((μ path).complexMean (fun x => signal path x * target path x)) 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add (hcomp hg) hc)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProbabilityMeanConjugate
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators

theorem complexMean_star {Ω : Type*} [Fintype Ω]
    (law : FiniteProbabilityWeights Ω) (f : Ω → ℂ) :
    law.complexMean (fun x => star (f x)) = star (law.complexMean f) := by
  simp only [complexMean, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DenseRowPhaseAlignment
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_dense_row_phase_alignment {G X : Type*} [Fintype G] [Nonempty G]
    (Q : Finset G) (S : Finset X) (f : G → X → ℂ) {δ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdense : δ * Fintype.card G ≤ (Q.card : ℝ))
    (hcorr : ∀ t ∈ Q, ρ ≤ ‖𝔼 x ∈ S, f t x‖) :
    ∃ w : G → ℂ, (∀ t, ‖w t‖ ≤ 1) ∧ (∀ t, t ∉ Q → w t = 0) ∧
      δ * ρ ≤ (𝔼 t, 𝔼 x ∈ S, w t * f t x).re := by
  classical
  choose c hc hphase using fun t => exists_complex_unit_phase (𝔼 x ∈ S, f t x)
  let w (t : G) := if t ∈ Q then c t else 0
  have hpoint (t : G) : (𝔼 x ∈ S, w t * f t x).re =
      if t ∈ Q then ‖𝔼 x ∈ S, f t x‖ else 0 := by
    rw [← Finset.mul_expect]
    by_cases ht : t ∈ Q
    · simp only [w, ht, ite_true, hphase, Complex.ofReal_re]
    · simp only [w, ht, ite_false, zero_mul, Complex.zero_re]
  have hsum : ρ * (Q.card : ℝ) ≤
      ∑ t : G, if t ∈ Q then ‖𝔼 x ∈ S, f t x‖ else 0 := by
    calc
      _ = ∑ t : G, if t ∈ Q then ρ else 0 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
        by_cases ht : t ∈ Q
        · simpa only [ht, ite_true] using hcorr t ht
        · simp only [ht, ite_false, le_refl]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Q <;> simp [w, ht, hc]
  · intro t ht
    simp only [w, ht, ite_false]
  · rw [expect_re]
    simp_rw [hpoint]
    rw [Fintype.expect_eq_sum_div_card]
    apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card G)).mpr
    calc
      _ = (δ * Fintype.card G) * ρ := by ring
      _ ≤ (Q.card : ℝ) * ρ := mul_le_mul_of_nonneg_right hdense hρ
      _ = ρ * (Q.card : ℝ) := mul_comm _ _
      _ ≤ _ := hsum

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UniformDependentSubtypeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem uniformDependentSubtype_expect
    {P : Type*} [Fintype P] [DecidableEq P]
    (active : P → Prop) [DecidablePred active]
    (A : P → Type*) [∀ p, Fintype (A p)] (f : (∀ p, A p) → ℂ) :
    (𝔼 u : ∀ p, A p, f u) =
      𝔼 a : ∀ i : {p // active p}, A i.val,
        𝔼 s : ∀ i : {p // ¬active p}, A i.val,
          f ((Equiv.piEquivPiSubtypeProd active A).symm (a, s)) := by
  calc
    _ = 𝔼 pair : (∀ i : {p // active p}, A i.val) ×
        (∀ i : {p // ¬active p}, A i.val),
        f ((Equiv.piEquivPiSubtypeProd active A).symm pair) := by
      apply Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd active A)
      intro u
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product'
          (Finset.univ : Finset (∀ i : {p // active p}, A i.val))
          (Finset.univ : Finset (∀ i : {p // ¬active p}, A i.val))
          (fun a s => f ((Equiv.piEquivPiSubtypeProd active A).symm (a, s)))

theorem uniformDependentFinSubtype_expect
    {P : Type*} [Fintype P] [DecidableEq P]
    (active : P → Prop) [DecidablePred active]
    (L : P → ℕ) (f : (∀ p, Fin (L p)) → ℂ) :
    (𝔼 u : ∀ p, Fin (L p), f u) =
      𝔼 a : ∀ i : {p // active p}, Fin (L i.val),
        𝔼 s : ∀ i : {p // ¬active p}, Fin (L i.val),
          f ((Equiv.piEquivPiSubtypeProd active (fun p => Fin (L p))).symm (a, s)) :=
  uniformDependentSubtype_expect active (fun p => Fin (L p)) f

namespace FiniteProbabilityWeights

theorem uniform_complexMean_dependent_subtype
    {P : Type*} [Fintype P] [DecidableEq P]
    (active : P → Prop) [DecidablePred active]
    (A : P → Type*) [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)]
    (f : (∀ p, A p) → ℂ) :
    (uniform (∀ p, A p)).complexMean f =
      (uniform (∀ i : {p // active p}, A i.val)).complexMean (fun a =>
        (uniform (∀ i : {p // ¬active p}, A i.val)).complexMean (fun s =>
          f ((Equiv.piEquivPiSubtypeProd active A).symm (a, s)))) := by
  simp only [uniform_complexMean]
  exact uniformDependentSubtype_expect active A f

end FiniteProbabilityWeights
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UniformDependentSumCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem uniformDependentSum_expect
    {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
    (A : G ⊕ P → Type*) [∀ k, Fintype (A k)] (f : (∀ k, A k) → ℂ) :
    (𝔼 u : ∀ k, A k, f u) =
      𝔼 g : ∀ i, A (Sum.inl i), 𝔼 p : ∀ j, A (Sum.inr j), f (Sum.rec g p) := by
  calc
    _ = 𝔼 gp : (∀ i, A (Sum.inl i)) × (∀ j, A (Sum.inr j)), f (Sum.rec gp.1 gp.2) := by
      apply Fintype.expect_equiv (Equiv.sumPiEquivProdPi A)
      intro u
      congr 1
      funext k
      cases k <;> rfl
    _ = _ := by
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product' (Finset.univ : Finset (∀ i, A (Sum.inl i)))
          (Finset.univ : Finset (∀ j, A (Sum.inr j)))
          (fun g p => f (Sum.rec g p))

theorem uniformDependentFin_expect
    {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
    (L : G ⊕ P → ℕ) (f : (∀ k, Fin (L k)) → ℂ) :
    (𝔼 u : ∀ k, Fin (L k), f u) =
      𝔼 g : ∀ i, Fin (L (Sum.inl i)), 𝔼 p : ∀ j, Fin (L (Sum.inr j)), f (Sum.rec g p) :=
  uniformDependentSum_expect (fun k => Fin (L k)) f

namespace FiniteProbabilityWeights

theorem uniform_complexMean_dependent_sum
    {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
    (A : G ⊕ P → Type*) [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (f : (∀ k, A k) → ℂ) :
    (uniform (∀ k, A k)).complexMean f =
      (uniform (∀ i, A (Sum.inl i))).complexMean (fun g =>
        (uniform (∀ j, A (Sum.inr j))).complexMean (fun p => f (Sum.rec g p))) := by
  simp only [uniform_complexMean]
  exact uniformDependentSum_expect A f

theorem uniform_complexMean_dependent_fin_sum
    {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
    (L : G ⊕ P → ℕ) [∀ k, NeZero (L k)] (f : (∀ k, Fin (L k)) → ℂ) :
    (uniform (∀ k, Fin (L k))).complexMean f =
      (uniform (∀ i, Fin (L (Sum.inl i)))).complexMean (fun g =>
        (uniform (∀ j, Fin (L (Sum.inr j)))).complexMean (fun p => f (Sum.rec g p))) :=
  uniform_complexMean_dependent_sum (fun k => Fin (L k)) f

end FiniteProbabilityWeights
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CyclicDetectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def cyclicCutoffBudget (s c : ℕ) (p : ℝ) : ℝ :=
  ((s + 3) ^ (s + 3) : ℕ) + (s + 3 : ℕ) * (2 * p + 8) +
    (2 ^ (s + 2) : ℕ) * (p + 8 + c) ^ c

def cyclicDetectionBudget (s c : ℕ) (p : ℝ) : ℝ :=
  (2 ^ (s + 2) + 1 : ℕ) * (cyclicCutoffBudget s c p + 1) + 4

theorem cyclicCutoffBudget_nonneg (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ cyclicCutoffBudget s c p := by
  unfold cyclicCutoffBudget
  positivity

theorem exists_cyclicDetectionBudget_bound (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cyclicDetectionBudget s c p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := Polynomial.C ((s + 3) ^ (s + 3)) + Polynomial.C (s + 3) * (2 * X + 8) +
    Polynomial.C (2 ^ (s + 2)) * (X + 8 + Polynomial.C c) ^ c
  let P := Polynomial.C (2 ^ (s + 2) + 1) * (R + 1) + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, R, X, Polynomial.eval₂_pow, cyclicDetectionBudget, cyclicCutoffBudget] using hbound p hp

theorem exp_sub_eight_le_eighth_exp (x : ℝ) : Real.exp (x - 8) ≤ Real.exp x / 8 := by
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  calc
    _ ≤ Real.exp (x - 8) * Real.exp 8 := mul_le_mul_of_nonneg_left h8 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem cyclic_retained_volume_exp (p : ℝ) :
    Real.exp (-(2 * p + 8)) ≤ Real.exp (-p) / (8 * Real.exp p) := by
  have h := div_le_div_of_nonneg_right (exp_sub_eight_le_eighth_exp (-p)) (Real.exp_nonneg p)
  calc
    _ = Real.exp (-p - 8) / Real.exp p := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ _ := by simpa only [div_div] using h

theorem cyclic_cutoff_exponential_product (s c : ℕ) (p : ℝ) :
    Real.exp (-cyclicCutoffBudget s c p) ≤
      ((1 : ℝ) / ((s : ℝ) + 3) ^ (s + 3)) *
        Real.exp (-(2 * p + 8)) ^ (s + 3) *
        Real.exp (-((p + 8 + c) ^ c)) ^ (2 ^ (s + 2)) := by
  have hc : Real.exp (-(((s + 3) ^ (s + 3) : ℕ) : ℝ)) ≤
      (1 : ℝ) / ((s : ℝ) + 3) ^ (s + 3) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_one, pow_one] using
      exp_neg_nat_mul_le_inverse_pow ((s + 3) ^ (s + 3)) 1 (by positivity) (p := 1) (by norm_num)
  calc
    _ = Real.exp (-(((s + 3) ^ (s + 3) : ℕ) : ℝ)) *
        Real.exp (-(2 * p + 8)) ^ (s + 3) *
        Real.exp (-((p + 8 + c) ^ c)) ^ (2 ^ (s + 2)) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold cyclicCutoffBudget
      ring
    _ ≤ _ := by gcongr

theorem cyclic_transfer_exponential (s c : ℕ) (p : ℝ) :
    Real.exp (-cyclicDetectionBudget s c p) ≤
      (Real.exp (-cyclicCutoffBudget s c p) / 2) ^ (2 ^ (s + 2) + 1) / 4 := by
  have h4 : Real.exp (-(4 : ℝ)) ≤ 1 / 4 := by
    simpa only [Nat.cast_ofNat, mul_one, pow_one] using
      exp_neg_nat_mul_le_inverse_pow 4 1 (by norm_num) (p := 1) (by norm_num)
  calc
    _ = Real.exp (-cyclicCutoffBudget s c p - 1) ^ (2 ^ (s + 2) + 1) * Real.exp (-4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold cyclicDetectionBudget
      push_cast
      ring
    _ ≤ (Real.exp (-cyclicCutoffBudget s c p) / 2) ^ (2 ^ (s + 2) + 1) * (1 / 4) := by
      gcongr
      exact exp_sub_one_le_half_exp _
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AnchorLossBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem anchor_power_lower {p delta : ℝ} {m : ℕ} (hp : 0 ≤ p)
    (hm : (m : ℝ) ≤ p) (hdelta : Real.exp (-p) ≤ delta) :
    Real.exp (-(2 * p ^ 2)) ≤ delta ^ (2 * m) := by
  have hm' : ((2 * m : ℕ) : ℝ) ≤ 2 * p := by push_cast; linarith
  calc
    _ ≤ Real.exp (((2 * m : ℕ) : ℝ) * (-p)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = Real.exp (-p) ^ (2 * m) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hdelta _

theorem anchor_halved_power_lower {p delta : ℝ} {m : ℕ} (hp : 0 ≤ p)
    (hm : (m : ℝ) ≤ p) (hdelta : Real.exp (-p) ≤ delta) :
    Real.exp (-(2 * p ^ 2) - 1) ≤ delta ^ (2 * m) / 2 := by
  have hd0 : 0 ≤ delta := (Real.exp_nonneg _).trans hdelta
  rw [Real.exp_sub]
  apply div_le_div₀ (pow_nonneg hd0 _) (anchor_power_lower hp hm hdelta) (by norm_num)
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

theorem anchor_branch_lower {p : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ p) :
    Real.exp (-(4 * p)) ≤ Real.exp (-Real.log 4 * m) := by
  apply Real.exp_le_exp.mpr
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem anchored_interval_budget {p delta : ℝ} {m : ℕ} (hp : 2 ≤ p)
    (hm : (m : ℝ) ≤ p) (hdelta : Real.exp (-p) ≤ delta) :
    Real.exp (-((p + 2) ^ 3)) ≤ delta ^ (2 * m) / 40 := by
  have hp0 : 0 ≤ p := by linarith
  have hd0 : 0 ≤ delta := (Real.exp_nonneg _).trans hdelta
  have h40 : (40 : ℝ) ≤ Real.exp 6 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 6
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  calc
    _ ≤ Real.exp (-(2 * p ^ 2) - 6) := by
      apply Real.exp_le_exp.mpr
      nlinarith [pow_nonneg hp0 3, sq_nonneg p]
    _ = Real.exp (-(2 * p ^ 2)) / Real.exp 6 := Real.exp_sub _ _
    _ ≤ _ := div_le_div₀ (pow_nonneg hd0 _) (anchor_power_lower hp0 hm hdelta) (by norm_num) h40

theorem anchored_density_budget {p delta sigma : ℝ} {m : ℕ} (hp : 2 ≤ p)
    (hm : (m : ℝ) ≤ p) (hdelta : Real.exp (-p) ≤ delta) (hsigma : Real.exp (-p) ≤ sigma) :
    Real.exp (-((p + 2) ^ 3)) ≤
      Real.exp (-Real.log 4 * m) * (delta ^ (2 * m) / 2) * sigma := by
  have hp0 : 0 ≤ p := by linarith
  have hd0 : 0 ≤ delta := (Real.exp_nonneg _).trans hdelta
  have hmul := mul_le_mul (anchor_branch_lower hm) (anchor_halved_power_lower hp0 hm hdelta)
    (Real.exp_nonneg _) (Real.exp_nonneg _)
  have htotal := mul_le_mul hmul hsigma (Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (by positivity))
  apply le_trans _ htotal
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [pow_nonneg hp0 3, sq_nonneg p]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ConditionalCoordinateExceptions
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_split_coordinate {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    (i : I) (F : (I → G) → ℝ) :
    (𝔼 t, F t) = 𝔼 z : ({j : I // j ≠ i} → G),
      𝔼 a : G, F ((Equiv.funSplitAt i G).symm (a, z)) := by
  calc
    _ = 𝔼 u : G × ({j : I // j ≠ i} → G), F ((Equiv.funSplitAt i G).symm u) := by
      apply Fintype.expect_equiv (Equiv.funSplitAt i G)
      intro t
      rw [Equiv.symm_apply_apply]
    _ = 𝔼 a : G, 𝔼 z : ({j : I // j ≠ i} → G), F ((Equiv.funSplitAt i G).symm (a, z)) := by
      exact Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset ({j : I // j ≠ i} → G))
        (fun a z => F ((Equiv.funSplitAt i G).symm (a, z)))
    _ = _ := Finset.expect_comm _ _ _

theorem expect_neg_membership {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (E : Finset G) :
    (𝔼 a : G, if -a ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) / Fintype.card G := by
  classical
  let e : G ≃ G := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  calc
    _ = 𝔼 a : G, if a ∈ E then (1 : ℝ) else 0 := by
      apply Fintype.expect_equiv e
      intro a
      rfl
    _ = _ := by simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem]

theorem conditional_neg_coordinate_bad_mean {I G : Type*}
    [Fintype I] [DecidableEq I] [AddGroup G] [Fintype G] [DecidableEq G]
    (i : I) (E : (I → G) → Finset G) {delta : ℝ}
    (hE : ∀ t, ((E t).card : ℝ) ≤ delta * (Fintype.card G : ℝ))
    (hindependent : ∀ t a, E (Function.update t i a) = E t) :
    (𝔼 t : I → G, if -(t i) ∈ E t then (1 : ℝ) else 0) ≤ delta := by
  classical
  rw [expect_split_coordinate i]
  apply (Finset.expect_le_expect (fun z _ => ?_)).trans_eq (Finset.expect_const Finset.univ_nonempty delta)
  let e := Equiv.funSplitAt i G
  have hupdate (a : G) : Function.update (e.symm (0, z)) i a = e.symm (a, z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have heq (a : G) : E (e.symm (a, z)) = E (e.symm (0, z)) := by
    rw [← hupdate a]
    exact hindependent _ _
  have hval (a : G) : e.symm (a, z) i = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  change (𝔼 a : G, if -(e.symm (a, z) i) ∈ E (e.symm (a, z)) then (1 : ℝ) else 0) ≤ delta
  simp_rw [hval, heq]
  rw [expect_neg_membership]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card G)).mpr
  exact hE _

theorem finite_union_indicator_mean_le {I X : Type*} [Fintype I] [Fintype X]
    (bad : I → X → Prop) [∀ i, DecidablePred (bad i)] {delta : ℝ}
    (hbad : ∀ i, (𝔼 x, if bad i x then (1 : ℝ) else 0) ≤ delta) :
    (𝔼 x, if ∃ i, bad i x then (1 : ℝ) else 0) ≤ (Fintype.card I : ℝ) * delta := by
  classical
  have hpoint (x : X) : (if ∃ i, bad i x then (1 : ℝ) else 0) ≤
      ∑ i, if bad i x then (1 : ℝ) else 0 := by
    split_ifs with hx
    · obtain ⟨i, hi⟩ := hx
      have h := Finset.single_le_sum (f := fun i => if bad i x then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      simpa only [hi, ite_true] using h
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  calc
    _ ≤ 𝔼 x, ∑ i, if bad i x then (1 : ℝ) else 0 := Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ i, 𝔼 x, if bad i x then (1 : ℝ) else 0 := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _i : I, delta := Finset.sum_le_sum (fun i _ => hbad i)
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateExceptionUnion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_coordinate_exception_union {I G : Type*} [Fintype I] [DecidableEq I]
    [AddGroup G] [Fintype G] [DecidableEq G]
    (E : I → (I → G) → Finset G) {delta : ℝ}
    (hE : ∀ i t, ((E i t).card : ℝ) ≤ delta * Fintype.card G)
    (hindependent : ∀ i t a, E i (Function.update t i a) = E i t) :
    ∃ S : Finset (I → G),
      (S.card : ℝ) ≤ (Fintype.card I : ℝ) * delta * Fintype.card (I → G) ∧
      ∀ t, t ∉ S → ∀ i, -(t i) ∉ E i t := by
  classical
  let S : Finset (I → G) := Finset.univ.filter (fun t => ∃ i, -(t i) ∈ E i t)
  have hmean := finite_union_indicator_mean_le (fun i t => -(t i) ∈ E i t)
    (fun i => conditional_neg_coordinate_bad_mean i (E i) (hE i) (hindependent i))
  have hid : (𝔼 t : I → G, if ∃ i, -(t i) ∈ E i t then (1 : ℝ) else 0) =
      (S.card : ℝ) / Fintype.card (I → G) := by
    simp [Fintype.expect_eq_sum_div_card, S]
  rw [hid] at hmean
  refine ⟨S, ?_, ?_⟩
  · exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (I → G))).mp hmean
  · intro t ht i hi
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteExceptionalMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_le_of_exceptional_set {X : Type*} [Fintype X] [Nonempty X]
    (E : Finset X) (F : X → ℝ) {A B delta : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : (E.card : ℝ) ≤ delta * Fintype.card X)
    (hbound : ∀ x, F x ≤ B) (hgood : ∀ x, x ∉ E → F x ≤ A) :
    (𝔼 x, F x) ≤ A + B * delta := by
  classical
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hind : (𝔼 x : X, if x ∈ E then (1 : ℝ) else 0) ≤ delta := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (div_le_iff₀ hcard).mpr hE
  calc
    _ ≤ 𝔼 x, (A + B * (if x ∈ E then (1 : ℝ) else 0)) := by
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : x ∈ E
      · simpa only [ite_eq_left hx, mul_one] using (hbound x).trans (le_add_of_nonneg_left hA)
      · simpa only [ite_eq_right hx, mul_zero, add_zero] using hgood x hx
    _ = A + B * (𝔼 x : X, if x ∈ E then (1 : ℝ) else 0) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hind hB)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexPositiveMasks
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def complexMaskComponent (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def complexMaskSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def complexPositiveMask (t : Bool × Bool) (z : ℂ) : ℝ :=
  (1 + complexMaskSign t.2 * complexMaskComponent t.1 z) / 2

def complexMaskCoefficient (t : Bool × Bool) : ℂ :=
  (complexMaskSign t.2 : ℂ) * (if t.1 then 1 else Complex.I)

theorem complexMaskComponent_abs_le (b : Bool) (z : ℂ) :
    |complexMaskComponent b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem complexPositiveMask_bounds (t : Bool × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ complexPositiveMask t z ∧ complexPositiveMask t z ≤ 1 := by
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have h : |complexMaskSign t.2 * complexMaskComponent t.1 z| ≤ 1 := by
    rw [abs_mul, hs, one_mul]
    exact (complexMaskComponent_abs_le t.1 z).trans hz
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp [complexPositiveMask]
  constructor <;> linarith

theorem complexPositiveMask_lipschitz (t : Bool × Bool) :
    LipschitzWith 1 (complexPositiveMask t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have hc : complexMaskComponent t.1 (z - w) =
      complexMaskComponent t.1 z - complexMaskComponent t.1 w := by
    cases t.1 <;> rfl
  have he : complexPositiveMask t z - complexPositiveMask t w =
      complexMaskSign t.2 * complexMaskComponent t.1 (z - w) / 2 := by
    rw [hc]
    dsimp [complexPositiveMask]
    ring
  rw [NNReal.coe_one, one_mul, Real.dist_eq, he, abs_div, abs_mul, hs, one_mul]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  rw [dist_eq_norm]
  linarith [complexMaskComponent_abs_le t.1 (z - w), norm_nonneg (z - w)]

theorem complexMaskCoefficient_norm (t : Bool × Bool) : ‖complexMaskCoefficient t‖ = 1 := by
  rcases t with ⟨b, c⟩
  cases b <;> cases c <;> norm_num [complexMaskCoefficient, complexMaskSign]

theorem complexPositiveMask_expansion (z : ℂ) :
    z = ∑ t : Bool × Bool, complexMaskCoefficient t * (complexPositiveMask t z : ℂ) := by
  apply Complex.ext <;>
    simp [Fintype.sum_prod_type, complexMaskCoefficient,
      complexPositiveMask, complexMaskSign, complexMaskComponent] <;> ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductSumEstimate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_expect_product_sum_le {I J X : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype X]
    (c : I → J → ℂ) (A : I → J → X → ℂ) {error : ℝ}
    (hc : ∀ i j, ‖c i j‖ = 1)
    (hA : ∀ choice : I → J, ‖𝔼 x, ∏ i, A i (choice i) x‖ ≤ error) :
    ‖𝔼 x, ∏ i, ∑ j, c i j * A i j x‖ ≤ (Fintype.card J : ℝ) ^ Fintype.card I * error := by
  have he : (𝔼 x, ∏ i, ∑ j, c i j * A i j x) =
      ∑ choice : I → J, (∏ i, c i (choice i)) * (𝔼 x, ∏ i, A i (choice i) x) := by
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [he]
  calc
    _ ≤ ∑ choice : I → J, ‖(∏ i, c i (choice i)) * (𝔼 x, ∏ i, A i (choice i) x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _choice : I → J, error := by
      apply Finset.sum_le_sum
      intro choice _
      simpa only [norm_mul, norm_prod, hc, Finset.prod_const_one, one_mul] using hA choice
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedCenteredExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weighted_product_count_of_centered {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (F : I → X → ℂ) (W : X → ℂ) {error : ℝ} (herror : 0 ≤ error)
    (hcentered : ∀ U ⊆ S, U.Nonempty →
      ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ ≤ error) :
    ‖(𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x)‖ ≤ (2 : ℝ) ^ S.card * error := by
  have hp (x : X) : (∏ i ∈ S, F i x) =
      ∑ U ∈ S.powerset, ∏ i ∈ U, (F i x - 1) := by
    simpa only [sub_add_cancel] using (Finset.prod_add_one (f := fun i => F i x - 1) S)
  have he : (𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x) =
      ∑ U ∈ S.powerset.erase ∅, 𝔼 x, W x * (∏ i ∈ U, (F i x - 1)) := by
    simp only [hp, Finset.mul_sum, Finset.expect_sum_comm]
    rw [← Finset.sum_erase_add _ _ (show ∅ ∈ S.powerset by simp)]
    simp
  rw [he]
  calc
    _ ≤ ∑ U ∈ S.powerset.erase ∅, ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ S.powerset.erase ∅, error := by
      apply Finset.sum_le_sum
      intro U hU
      exact hcentered U (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU))
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
    _ = ((S.powerset.erase ∅).card : ℝ) * error := by simp
    _ ≤ (S.powerset.card : ℝ) * error := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.erase_subset ∅ S.powerset)) herror
    _ = _ := by simp

theorem norm_expect_finite_weighted_sum_le {J X : Type*} [Fintype J] [Fintype X]
    (c : J → ℂ) (H : J → X → ℂ) (f : X → ℂ) {error : ℝ}
    (h : ∀ j, ‖𝔼 x, H j x * f x‖ ≤ error) :
    ‖𝔼 x, (∑ j, c j * H j x) * f x‖ ≤ (∑ j, ‖c j‖) * error := by
  have he : (𝔼 x, (∑ j, c j * H j x) * f x) = ∑ j, c j * (𝔼 x, H j x * f x) := by
    simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  rw [he]
  calc
    _ ≤ ∑ j, ‖c j * (𝔼 x, H j x * f x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * error := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveWeightContradiction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weighted_comparison_of_uniform_approx {X : Type*} [Fintype X] [Nonempty X]
    (W H : X → ℂ) (F : X → ℝ) {eta B error : ℝ} (heta : 0 ≤ eta)
    (hF : ∀ x, 0 ≤ F x) (hmean : (𝔼 x, F x) ≤ B)
    (happrox : ∀ x, ‖W x - H x‖ ≤ eta)
    (hH : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error) :
    ‖(𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x)‖ ≤ error + eta * (B + 1) := by
  have herror : ‖𝔼 x, (W x - H x) * ((F x : ℂ) - 1)‖ ≤ eta * (B + 1) := by
    calc
      _ ≤ 𝔼 x, ‖(W x - H x) * ((F x : ℂ) - 1)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x, eta * (F x + 1) := by
        apply Finset.expect_le_expect
        intro x _
        have habs : |F x - 1| ≤ F x + 1 := abs_le.mpr ⟨by linarith [hF x], by linarith⟩
        have he : (F x : ℂ) - 1 = ((F x - 1 : ℝ) : ℂ) := by simp
        rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (happrox x) habs (abs_nonneg _) heta
      _ = eta * ((𝔼 x, F x) + 1) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ eta * (B + 1) := mul_le_mul_of_nonneg_left (add_le_add hmean le_rfl) heta
  have heq : (𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x) =
      ((𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)) +
        (𝔼 x, (W x - H x) * ((F x : ℂ) - 1)) := by
    calc
      _ = 𝔼 x, (W x * (F x : ℂ) - W x) := (Finset.expect_sub_distrib ..).symm
      _ = 𝔼 x, ((H x * (F x : ℂ) - H x) + (W x - H x) * ((F x : ℂ) - 1)) := by
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_sub_distrib]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hH herror)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positive_weight_counting_contradiction {X : Type*} [Fintype X] [Nonempty X]
    (W F : X → ℝ) (H : X → ℂ) {beta eta B error : ℝ}
    (hbeta : 0 < beta) (hW : beta ≤ 𝔼 x, W x) (hF : ∀ x, 0 ≤ F x)
    (hmean : (𝔼 x, F x) ≤ B) (hvanish : ∀ x, W x * F x = 0)
    (heta : 0 ≤ eta) (happrox : ∀ x, ‖(W x : ℂ) - H x‖ ≤ eta)
    (hcount : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error)
    (hsmall : error + eta * (B + 1) < beta) : False := by
  have h := weighted_comparison_of_uniform_approx (fun x => (W x : ℂ)) H F
    heta hF hmean happrox hcount
  have hv (x : X) : (W x : ℂ) * (F x : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, hvanish, Complex.ofReal_zero]
  simp only [hv, Fintype.expect_const, zero_sub, norm_neg, ← complex_ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbeta.le.trans hW)] at h
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem density_lower_bound_of_log_inverse {alpha p : ℝ} (halpha : 0 < alpha)
    (hlog : Real.log (1 / alpha) ≤ p) : Real.exp (-p) ≤ alpha := by
  have he : Real.log alpha ≥ -p := by
    rw [Real.log_div (by norm_num) halpha.ne', Real.log_one, zero_sub] at hlog
    linarith
  calc
    _ ≤ Real.exp (Real.log alpha) := Real.exp_le_exp.mpr he
    _ = alpha := Real.exp_log halpha

theorem normalized_density_bounds {X : Type*} (f : X → ℝ) {alpha p : ℝ}
    (halpha : 0 < alpha) (hlower : Real.exp (-p) ≤ alpha)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : X) :
    0 ≤ f x / alpha ∧ f x / alpha ≤ Real.exp p := by
  refine ⟨div_nonneg (hf x).1 halpha.le, ?_⟩
  apply (div_le_iff₀ halpha).mpr
  calc
    f x ≤ 1 := (hf x).2
    _ = Real.exp p * Real.exp (-p) := by rw [← Real.exp_add]; simp
    _ ≤ Real.exp p * alpha := mul_le_mul_of_nonneg_left hlower (Real.exp_pos p).le

theorem normalized_density_mean {X : Type*} [Fintype X] (f : X → ℝ) {alpha : ℝ}
    (halpha : 0 < alpha) (hmean : (𝔼 x, f x) = alpha) :
    (𝔼 x, f x / alpha) = 1 := by
  rw [← Finset.expect_div, hmean, div_self halpha.ne']

theorem support_normalized_density {X : Type*} (f : X → ℝ) {alpha : ℝ}
    (halpha : alpha ≠ 0) : Function.support (fun x => f x / alpha) = Function.support f := by
  ext x
  simp [Function.mem_support, halpha]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteSpatialReferenceMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_spatial_reference_sum_sub {T : Type*} [Fintype T]
    (weight profile : T → ℝ) (a b test : T → ℂ)
    {A E : ℝ} (hA : 0 < A) (hE : 0 ≤ E) (hw : ∀ t, 0 ≤ weight t)
    (htest : ∀ t, ‖test t‖ ≤ 1) (hab : ∀ t, ‖a t - b t‖ ≤ E) :
    ‖(∑ t, (weight t : ℂ) * (a t / (A : ℂ)) * test t * (profile t : ℂ)) -
      (∑ t, (weight t : ℂ) * (b t / (A : ℂ)) * test t * (profile t : ℂ))‖ ≤
      E * ∑ t, weight t * |profile t| / A := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  have hid : (weight t : ℂ) * (a t / (A : ℂ)) * test t * (profile t : ℂ) -
      (weight t : ℂ) * (b t / (A : ℂ)) * test t * (profile t : ℂ) =
        (weight t : ℂ) * ((a t - b t) / (A : ℂ)) * test t * (profile t : ℂ) := by ring
  rw [hid, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (hw t), abs_of_pos hA]
  calc
    _ ≤ weight t * (E / A) * 1 * |profile t| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hab t) hA.le) (hw t))
        (htest t) (norm_nonneg _) (mul_nonneg (hw t) (div_nonneg hE hA.le))
    _ = _ := by ring

theorem norm_nested_spatial_reference_sub {Ω R T : Type*}
    [Fintype Ω] [Fintype R] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights R)
    (weight : T → ℝ) (profile : Ω → R → T → ℝ) (a b test : Ω → R → T → ℂ)
    {A E Z : ℝ} (hA : 0 < A) (hE : 0 ≤ E) (hZ : 0 < Z)
    (hw : ∀ t, 0 ≤ weight t) (htest : ∀ u r t, ‖test u r t‖ ≤ 1)
    (hab : ∀ u r t, ‖a u r t - b u r t‖ ≤ E) :
    ‖p.complexMean (fun u => q.complexMean (fun r =>
        ∑ t, (weight t : ℂ) * (a u r t / (A : ℂ)) * test u r t * (profile u r t : ℂ))) / (Z : ℂ) -
      p.complexMean (fun u => q.complexMean (fun r =>
        ∑ t, (weight t : ℂ) * (b u r t / (A : ℂ)) * test u r t * (profile u r t : ℂ))) / (Z : ℂ)‖ ≤
      E * (p.mean (fun u => q.mean (fun r => ∑ t, weight t * |profile u r t| / A)) / Z) := by
  have hi (u : Ω) :
      ‖q.complexMean (fun r => ∑ t,
          (weight t : ℂ) * (a u r t / (A : ℂ)) * test u r t * (profile u r t : ℂ)) -
        q.complexMean (fun r => ∑ t,
          (weight t : ℂ) * (b u r t / (A : ℂ)) * test u r t * (profile u r t : ℂ))‖ ≤
        E * q.mean (fun r => ∑ t, weight t * |profile u r t| / A) := by
    apply (q.norm_complexMean_sub_le _ _
      (fun r => E * ∑ t, weight t * |profile u r t| / A) ?_).trans_eq
      (q.mean_const_mul E _)
    intro r _
    exact norm_spatial_reference_sum_sub weight (profile u r) (a u r) (b u r) (test u r)
      hA hE hw (htest u r) (hab u r)
  have ho := (p.norm_complexMean_sub_le _ _
    (fun u => E * q.mean (fun r => ∑ t, weight t * |profile u r t| / A))
    (fun u _ => hi u)).trans_eq (p.mean_const_mul E _)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  exact (div_le_div_of_nonneg_right ho hZ.le).trans_eq (by ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NaturalWindowCoordinateBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem naturalScaleIntegerWindow_coordinate_bound {J : Type*} [Fintype J]
    {H : ℝ} (hH : 0 ≤ H) {N : ℕ} (hN : 0 < N)
    {z : J → ℤ} (hz : z ∈ naturalScaleIntegerWindow J H N) (j : J) :
    |(z j : ℝ)| ≤ (H + 1) * N := by
  classical
  have hc := (mem_centeredIntegerBox _ _).mp hz j
  have hc' : |(z j : ℝ)| ≤ (⌈H * (N : ℝ)⌉₊ : ℝ) := by exact_mod_cast hc
  have hr := Nat.ceil_lt_add_one (mul_nonneg hH (Nat.cast_nonneg N))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SeparatedLabelExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_bounded_extension_on_separated_labels
    {A Y X : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]
    (embed : A → Y) (D L B : ℝ≥0)
    (hsep : ∀ a b, a ≠ b → (1 : ℝ) ≤ D * dist (embed a) (embed b))
    (f : A → X → ℂ) (hf : ∀ a, LipschitzWith L (f a))
    (hb : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : Y × X → ℂ, LipschitzWith (2 * max L (2 * B * D)) g ∧
      (∀ a x, g (embed a, x) = f a x) ∧ ∀ z, ‖g z‖ ≤ 2 * B := by
  classical
  let S : Set (Y × X) := {z | z.1 ∈ Set.range embed}
  let label (z : S) : A := Classical.choose z.property
  have hlabel (z : S) : embed (label z) = z.val.1 := Classical.choose_spec z.property
  let F : S → ℂ := fun z => f (label z) z.val.2
  let K : ℝ≥0 := max L (2 * B * D)
  have hLK : (L : ℝ) ≤ K := by exact_mod_cast le_max_left L (2 * B * D)
  have hDK : (2 * B * D : ℝ≥0) ≤ K := le_max_right _ _
  have hF : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hY : dist z.val.1 w.val.1 ≤ dist z w := by
      change dist z.val.1 w.val.1 ≤ max (dist z.val.1 w.val.1) (dist z.val.2 w.val.2)
      exact le_max_left _ _
    have hX : dist z.val.2 w.val.2 ≤ dist z w := by
      change dist z.val.2 w.val.2 ≤ max (dist z.val.1 w.val.1) (dist z.val.2 w.val.2)
      exact le_max_right _ _
    by_cases h : label z = label w
    · have he : dist (F z) (F w) ≤ (L : ℝ) * dist z.val.2 w.val.2 := by
        simpa only [F, h] using (hf (label w)).dist_le_mul z.val.2 w.val.2
      exact he.trans ((mul_le_mul_of_nonneg_left hX L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right hLK dist_nonneg))
    · have hs := hsep (label z) (label w) h
      rw [hlabel z, hlabel w] at hs
      have hs' : (1 : ℝ) ≤ D * dist z w :=
        hs.trans (mul_le_mul_of_nonneg_left hY D.coe_nonneg)
      have hnorm : dist (F z) (F w) ≤ 2 * (B : ℝ) := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hb (label z) z.val.2)
          (hb (label w) w.val.2)).trans_eq (two_mul (B : ℝ)).symm)
      calc
        _ ≤ 2 * (B : ℝ) := hnorm
        _ ≤ (2 * (B : ℝ)) * (D * dist z w) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2 * (B : ℝ))
        _ = ((2 * B * D : ℝ≥0) : ℝ) * dist z w := by
          simp only [NNReal.coe_mul, NNReal.coe_ofNat]
          ring
        _ ≤ (K : ℝ) * dist z w := mul_le_mul_of_nonneg_right (by exact_mod_cast hDK) dist_nonneg
  obtain ⟨g, hg, heq, hgB⟩ := exists_complex_extension_from_subset S F K B hF
    (fun z => hb (label z) z.val.2)
  refine ⟨g, hg, ?_, hgB⟩
  intro a x
  let z : S := ⟨(embed a, x), ⟨a, rfl⟩⟩
  have ha : label z = a := by
    by_contra h
    have hs := hsep (label z) a h
    rw [hlabel z] at hs
    change (1 : ℝ) ≤ D * dist (embed a) (embed a) at hs
    simp only [dist_self, mul_zero] at hs
    norm_num at hs
  simpa only [F, ha, z] using heq z

theorem exists_residue_real_extension {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ → ℂ) (L : ℝ≥0)
    (hf : ∀ r, LipschitzWith L (f r)) (hb : ∀ r x, ‖f r x‖ ≤ 1) :
    ∃ g : AddCircle (1 : ℝ) × ℝ → ℂ,
      LipschitzWith (2 * max L (2 * (q : ℝ≥0))) g ∧
      (∀ r x, g (ZMod.toAddCircle r, x) = f r x) ∧ ∀ z, ‖g z‖ ≤ 2 := by
  simpa using exists_bounded_extension_on_separated_labels
    (fun r : ZMod q => ZMod.toAddCircle r) (q : ℝ≥0) L 1
    (fun r s hrs => by exact_mod_cast CircleFourier.one_le_mul_dist_toAddCircle hrs) f hf hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AmbientL1SamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

noncomputable def ambientL1FourierInput {A : Type*} [Semiring A] (T : A) : A := 2 * T + 1
noncomputable def ambientL1SamplingBudget {A : Type*} [Semiring A] (T : A) : A :=
  let Q := ambientL1FourierInput T
  T + (2 * Q + 1) * (2 * Q + 2) ^ 4 + Q

theorem ambientL1SamplingBudget_bounds {T : ℝ} (hT : 0 ≤ T)
    {Lf Lg Cf Cg Ljet : ℝ≥0} {η : ℝ}
    (hf : (Lf : ℝ) ≤ Real.exp T) (hg : (Lg : ℝ) ≤ Real.exp T)
    (hcf : (Cf : ℝ) ≤ Real.exp T) (hcg : (Cg : ℝ) ≤ Real.exp T)
    (hjet : (Ljet : ℝ) ≤ Real.exp T) (hη : η⁻¹ ≤ Real.exp T) :
    let Q := ambientL1FourierInput T
    let P := ambientL1SamplingBudget T
    0 ≤ Q ∧ T ≤ Q ∧ T ≤ P ∧
      (((Lf + Lg) * Ljet : ℝ≥0) : ℝ) ≤ Real.exp Q ∧ η⁻¹ ≤ Real.exp Q ∧
      Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P ∧
      Real.exp (2 * Q * (2 * Q + 2) ^ 4) * (Cf + Cg : ℝ≥0) ≤ Real.exp P := by
  intro Q P
  have hTQ : T ≤ Q := by dsimp [Q, ambientL1FourierInput]; linarith
  have hQ : 0 ≤ Q := hT.trans hTQ
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum {a b : ℝ≥0} (ha : (a : ℝ) ≤ Real.exp T) (hb : (b : ℝ) ≤ Real.exp T) :
      ((a + b : ℝ≥0) : ℝ) ≤ Real.exp (T + 1) := by
    rw [NNReal.coe_add, Real.exp_add]
    calc
      _ ≤ 2 * Real.exp T := by linarith
      _ ≤ _ := by nlinarith [Real.exp_pos T]
  have hl : (((Lf + Lg) * Ljet : ℝ≥0) : ℝ) ≤ Real.exp Q := by
    rw [NNReal.coe_mul]
    apply (mul_le_mul (hsum hf hg) hjet (NNReal.coe_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    dsimp [Q, ambientL1FourierInput]
    ring
  have hc : ((Cf + Cg : ℝ≥0) : ℝ) ≤ Real.exp Q :=
    (hsum hcf hcg).trans (Real.exp_le_exp.mpr (by dsimp [Q, ambientL1FourierInput]; linarith))
  have hpow : 0 ≤ (2 * Q + 2) ^ 4 := by positivity
  have hprod : 0 ≤ 2 * Q * (2 * Q + 2) ^ 4 := by positivity
  have hTP : T ≤ P := by
    change T ≤ T + (2 * Q + 1) * (2 * Q + 2) ^ 4 + Q
    nlinarith
  have hfreq : (2 * Q + 2) ^ 4 ≤ P := by
    change (2 * Q + 2) ^ 4 ≤ T + (2 * Q + 1) * (2 * Q + 2) ^ 4 + Q
    nlinarith
  have hcoeff : 2 * Q * (2 * Q + 2) ^ 4 + Q ≤ P := by
    change _ ≤ T + (2 * Q + 1) * (2 * Q + 2) ^ 4 + Q
    nlinarith
  refine ⟨hQ, hTQ, hTP, hl, hη.trans (Real.exp_le_exp.mpr hTQ), Real.exp_le_exp.mpr hfreq, ?_⟩
  calc
    _ ≤ Real.exp (2 * Q * (2 * Q + 2) ^ 4) * Real.exp Q :=
      mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hcoeff

theorem exists_ambientL1SamplingThreshold_bound (K : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ T : ℝ, 0 ≤ T →
      (ambientL1SamplingBudget T + K) ^ K ≤ (T + A) ^ A := by
  obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget
    ((ambientL1SamplingBudget Polynomial.X + Polynomial.C K) ^ K)
  refine ⟨A, hA, ?_⟩
  intro T hT
  simpa [ambientL1SamplingBudget, ambientL1FourierInput, Polynomial.eval₂_pow] using hb T hT

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportMaskComplexMean
noncomputable section
namespace OAI

section

namespace Erdos3

variable {A R : Type*} [Fintype A] [Fintype R]

theorem supportMask_complexMean_difference
    (p : FiniteProbabilityWeights A) (q : FiniteProbabilityWeights R)
    (source : A → ℂ) (target : R → ℂ) (c : ℂ)
    (hfix : ∀ a, c * source a = source a) :
    p.complexMean source - q.complexMean (fun r => c * target r) =
      c * (p.complexMean source - q.complexMean target) := by
  have hsource : c * p.complexMean source = p.complexMean source := by
    rw [← p.complexMean_mul_left]
    congr 1
    funext a
    exact hfix a
  rw [q.complexMean_mul_left, mul_sub, hsource]

theorem supportMask_complexMean_difference_norm
    (p : FiniteProbabilityWeights A) (q : FiniteProbabilityWeights R)
    (source : A → ℂ) (target : R → ℂ) (c : ℂ)
    (hfix : ∀ a, c * source a = source a) (hc : ‖c‖ ≤ 1) :
    ‖p.complexMean source - q.complexMean (fun r => c * target r)‖ ≤
      ‖p.complexMean source - q.complexMean target‖ := by
  rw [supportMask_complexMean_difference p q source target c hfix, norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)

theorem supportMask_weighted_complexMean_difference
    (p : FiniteProbabilityWeights A) (q : FiniteProbabilityWeights R)
    (label : A → R) (weight : R → ℂ) (source : A → ℂ) (target : R → ℂ) (c : ℂ)
    (hfix : ∀ a, c * source a = source a) :
    p.complexMean (fun a => weight (label a) * source a) -
        q.complexMean (fun r => weight r * (c * target r)) =
      c * (p.complexMean (fun a => weight (label a) * source a) -
        q.complexMean (fun r => weight r * target r)) := by
  have hs (a : A) : c * (weight (label a) * source a) = weight (label a) * source a := by
    rw [mul_left_comm, hfix a]
  simpa only [mul_left_comm c] using supportMask_complexMean_difference p q
    (fun a => weight (label a) * source a) (fun r => weight r * target r) c hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductWeightL1
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

private theorem abs_sub_min_identity (x y : ℝ) :
    |x - y| = x + y - 2 * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem pi_weight_l1_le_sum {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p q : ∀ j, FiniteProbabilityWeights (Ω j)) :
    (∑ x, |(pi p).weight x - (pi q).weight x|) ≤
      ∑ j, ∑ x, |(p j).weight x - (q j).weight x| := by
  classical
  let h : ∀ j, Ω j → ℝ := fun j x => min ((p j).weight x) ((q j).weight x)
  let a : J → ℝ := fun j => ∑ x, h j x
  have hh (j) (x : Ω j) : 0 ≤ h j x := le_min ((p j).nonneg x) ((q j).nonneg x)
  have ha0 (j) : 0 ≤ a j := Finset.sum_nonneg (fun x _ => hh j x)
  have ha1 (j) : a j ≤ 1 := by
    calc
      a j ≤ ∑ x, (p j).weight x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
      _ = 1 := (p j).total
  have hlower := one_sub_sum_le_positive_prod Finset.univ a (fun j => 1 - a j)
    (fun j _ => ha0 j) (fun j _ => ⟨sub_nonneg.mpr (ha1 j), by linarith [ha0 j]⟩)
    (fun j _ => by simp)
  have hpoint (x : ∀ j, Ω j) :
      |(pi p).weight x - (pi q).weight x| ≤
        (pi p).weight x + (pi q).weight x - 2 * ∏ j, h j (x j) := by
    rw [abs_sub_min_identity]
    have hp : (∏ j, h j (x j)) ≤ (pi p).weight x :=
      Finset.prod_le_prod₀ (fun j _ => hh j (x j)) (fun j _ => min_le_left _ _)
    have hq : (∏ j, h j (x j)) ≤ (pi q).weight x :=
      Finset.prod_le_prod₀ (fun j _ => hh j (x j)) (fun j _ => min_le_right _ _)
    linarith [le_min hp hq]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  have hprod : (∑ x : ∀ j, Ω j, ∏ j, h j (x j)) = ∏ j, a j :=
    (Fintype.prod_sum h).symm
  have hcoord (j) : (∑ x, |(p j).weight x - (q j).weight x|) = 2 * (1 - a j) := by
    simp_rw [abs_sub_min_identity]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      (p j).total, (q j).total]
    change 1 + 1 - 2 * a j = _
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    (pi p).total, (pi q).total, hprod] at hsum
  simp_rw [hcoord]
  rw [← Finset.mul_sum]
  linarith

theorem abs_eventProbability_sub_le_weight_l1 {Ω : Type*} [Fintype Ω]
    (p q : FiniteProbabilityWeights Ω) (E : Ω → Prop) :
    |p.eventProbability E - q.eventProbability E| ≤
      ∑ x, |p.weight x - q.weight x| := by
  classical
  unfold eventProbability mean
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : E x
  · simp [hx]
  · simp [hx, abs_nonneg]

theorem abs_eventProbability_pi_sub_le_sum {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p q : ∀ j, FiniteProbabilityWeights (Ω j)) (E : (∀ j, Ω j) → Prop) :
    |(pi p).eventProbability E - (pi q).eventProbability E| ≤
      ∑ j, ∑ x, |(p j).weight x - (q j).weight x| :=
  (abs_eventProbability_sub_le_weight_l1 (pi p) (pi q) E).trans
    (pi_weight_l1_le_sum p q)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.GenericSampleExpectation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {Ω Z V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace V] [MeasurableSpace Y]

theorem genericSampleDoubleExpectation_measurable
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (f : Ω × V → Y) (hf : Measurable f)
    (φ : Ω × (Z × Y) → ℂ) (hφ : Measurable φ) :
    Measurable (fun s => ∫ z, ∫ x, φ (s, (z, f (s, x))) ∂ν ∂μ) := by
  have hs : Measurable (fun p : (Ω × Z) × V => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hz : Measurable (fun p : (Ω × Z) × V => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hj : Measurable (fun p : (Ω × Z) × V =>
      φ (p.1.1, (p.1.2, f (p.1.1, p.2)))) :=
    hφ.comp (hs.prodMk (hz.prodMk (hf.comp (hs.prodMk measurable_snd))))
  have hi : Measurable (fun p : Ω × Z => ∫ x, φ (p.1, (p.2, f (p.1, x))) ∂ν) :=
    hj.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] [MeasurableSpace Y] in
theorem genericSampleDoubleExpectation_norm_le
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (f : Ω × V → Y) (φ : Ω × (Z × Y) → ℂ)
    (hφ : ∀ p, ‖φ p‖ ≤ 1) (s : Ω) :
    ‖∫ z, ∫ x, φ (s, (z, f (s, x))) ∂ν ∂μ‖ ≤ 1 := by
  have hi (z : Z) : ‖∫ x, φ (s, (z, f (s, x))) ∂ν‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall (fun x => hφ (s, (z, f (s, x)))))
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall hi)

theorem genericSampleFiniteExpectation_measurable
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {T : Type*} [Fintype T] (p : FiniteProbabilityWeights T) (input : T → V)
    (f : Ω × V → Y) (hf : Measurable f)
    (φ : Ω × (Z × Y) → ℂ) (hφ : Measurable φ) :
    Measurable (fun s => ∫ z, p.complexMean
      (fun t => φ (s, (z, f (s, input t)))) ∂μ) := by
  have hj (t : T) : Measurable (fun q : Ω × Z =>
      φ (q.1, (q.2, f (q.1, input t)))) :=
    hφ.comp (measurable_fst.prodMk (measurable_snd.prodMk
      (hf.comp (measurable_fst.prodMk measurable_const))))
  have hi : Measurable (fun q : Ω × Z =>
      p.complexMean (fun t => φ (q.1, (q.2, f (q.1, input t))))) :=
    p.complexMean_measurable _ hj
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y] in
theorem genericSampleFiniteExpectation_norm_le
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {T : Type*} [Fintype T] (p : FiniteProbabilityWeights T) (input : T → V)
    (f : Ω × V → Y) (φ : Ω × (Z × Y) → ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ 1) (s : Ω) :
    ‖∫ z, p.complexMean (fun t => φ (s, (z, f (s, input t)))) ∂μ‖ ≤ 1 := by
  have hi (z : Z) : ‖p.complexMean (fun t => φ (s, (z, f (s, input t))))‖ ≤ 1 :=
    (p.norm_complexMean_le_mean_norm _).trans
      ((p.mean_mono (fun t => hφ (s, (z, f (s, input t))))).trans_eq (p.mean_const 1))
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall hi)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InactiveFiberProductComparison
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {I Z : Type*} [Fintype I]

theorem fiberMean_mul_bounds_of_abs_sub_one_le
    (law : FiniteProbabilityWeights I) (gridPoint : I → Z) (z : Z)
    (V δ : ℝ) (hV : 0 ≤ V) (base omitted : I → ℝ)
    (hbase : ∀ i, 0 ≤ base i) (homitted : ∀ i, |omitted i - 1| ≤ δ) :
    (1 - δ) * (V * law.fiberMean gridPoint z base) ≤
        V * law.fiberMean gridPoint z (fun i => base i * omitted i) ∧
      V * law.fiberMean gridPoint z (fun i => base i * omitted i) ≤
        (1 + δ) * (V * law.fiberMean gridPoint z base) := by
  classical
  have hpoint (i : I) :
      (1 - δ) * base i ≤ base i * omitted i ∧
        base i * omitted i ≤ (1 + δ) * base i := by
    have herr := abs_le.mp (homitted i)
    constructor
    · have hlow : 1 - δ ≤ omitted i := by linarith [herr.1]
      simpa only [mul_comm (base i)] using mul_le_mul_of_nonneg_right hlow (hbase i)
    · have hupp : omitted i ≤ 1 + δ := by linarith [herr.2]
      simpa only [mul_comm (base i)] using mul_le_mul_of_nonneg_right hupp (hbase i)
  have hlower : (1 - δ) * law.fiberMean gridPoint z base ≤
      law.fiberMean gridPoint z (fun i => base i * omitted i) := by
    unfold fiberMean
    rw [← law.mean_const_mul]
    apply law.mean_mono
    intro i
    by_cases hi : gridPoint i = z
    · simpa only [hi, ite_true] using (hpoint i).1
    · simp only [hi, ite_false, mul_zero, le_refl]
  have hupper : law.fiberMean gridPoint z (fun i => base i * omitted i) ≤
      (1 + δ) * law.fiberMean gridPoint z base := by
    unfold fiberMean
    rw [← law.mean_const_mul]
    apply law.mean_mono
    intro i
    by_cases hi : gridPoint i = z
    · simpa only [hi, ite_true] using (hpoint i).2
    · simp only [hi, ite_false, mul_zero, le_refl]
  constructor
  · simpa only [mul_left_comm V (1 - δ)] using
      mul_le_mul_of_nonneg_left hlower hV
  · simpa only [mul_left_comm V (1 + δ)] using
      mul_le_mul_of_nonneg_left hupper hV

theorem fiberMean_prod_bounds_of_omitted_prod_sub_one_le
    {L : Type*} [Fintype L] [DecidableEq L]
    (law : FiniteProbabilityWeights I) (gridPoint : I → Z) (z : Z)
    (V δ : ℝ) (hV : 0 ≤ V) (_hδ : 0 ≤ δ)
    (retained : Finset L) (f : I → L → ℝ)
    (hf : ∀ i l, 0 ≤ f i l)
    (homitted : ∀ i, |(∏ l ∈ Finset.univ \ retained, f i l) - 1| ≤ δ) :
    (1 - δ) * (V * law.fiberMean gridPoint z (fun i => ∏ l ∈ retained, f i l)) ≤
        V * law.fiberMean gridPoint z (fun i => ∏ l, f i l) ∧
      V * law.fiberMean gridPoint z (fun i => ∏ l, f i l) ≤
        (1 + δ) * (V * law.fiberMean gridPoint z (fun i => ∏ l ∈ retained, f i l)) := by
  have hsplit (i : I) : (∏ l ∈ retained, f i l) *
      (∏ l ∈ Finset.univ \ retained, f i l) = ∏ l, f i l := by
    simpa only [Finset.compl_eq_univ_sdiff] using
      Finset.prod_mul_prod_compl retained (f i)
  simpa only [hsplit] using
    law.fiberMean_mul_bounds_of_abs_sub_one_le gridPoint z V δ hV
      (fun i => ∏ l ∈ retained, f i l)
      (fun i => ∏ l ∈ Finset.univ \ retained, f i l)
      (fun i => Finset.prod_nonneg (fun l _ => hf i l)) homitted

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CompactSliceErrorIntegral
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

variable {C J : Type*} [Fintype C] [Fintype J]

theorem compactProductDensity_integrable
    (g : (C → ℝ) × (J → ℝ) → ℝ) (hg : Continuous g) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    Integrable g ((volume : Measure (C → ℝ)).prod (volume : Measure (J → ℝ))) := by
  apply hg.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : (C → ℝ) × (J → ℝ)) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hn
  exact hx (hsupport x hn)

theorem compactSliceError_integral_norm_le
    (g : (C → ℝ) × (J → ℝ) → ℝ) (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) {R A B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (err : (C → ℝ) → ℂ) (herr0 : ∀ c, R < ‖c‖ → err c = 0)
    (herr : ∀ c, ‖c‖ ≤ R → ‖err c‖ ≤ A + B * ∫ x, g (c, x)) :
    (∫ c, ‖err c‖) ≤ A * (2 * R) ^ Fintype.card C +
      B * ∫ x, g x ∂((volume : Measure (C → ℝ)).prod (volume : Measure (J → ℝ))) := by
  let s := Metric.closedBall (0 : C → ℝ) R
  have hs : MeasurableSet s := measurableSet_closedBall
  have hi : Integrable (s.indicator (fun _ : C → ℝ => A)) :=
    (integrableOn_const ((isCompact_closedBall (0 : C → ℝ) R).measure_lt_top.ne)).integrable_indicator hs
  have hgi := compactProductDensity_integrable g hg R hsupport
  have hm : Integrable (fun c : C → ℝ => B * ∫ x, g (c, x)) :=
    hgi.integral_prod_left.const_mul B
  have hb (c : C → ℝ) :
      ‖err c‖ ≤ s.indicator (fun _ : C → ℝ => A) c + B * ∫ x, g (c, x) := by
    by_cases hc : c ∈ s
    · rw [Set.indicator_of_mem hc]
      exact herr c (by simpa only [s, Metric.mem_closedBall, dist_zero_right] using hc)
    · have hc' : R < ‖c‖ := by
        simpa only [s, Metric.mem_closedBall, dist_zero_right, not_le] using hc
      rw [herr0 c hc', norm_zero, Set.indicator_of_notMem hc, zero_add]
      exact mul_nonneg hB (integral_nonneg (fun x => hg0 (c, x)))
  have hv : volume.real s = (2 * R) ^ Fintype.card C := by
    rw [measureReal_def, Real.volume_pi_closedBall 0 hR, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ ∫ c, s.indicator (fun _ : C → ℝ => A) c + B * ∫ x, g (c, x) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun c => norm_nonneg (err c)))
        (hi.add hm) (Filter.Eventually.of_forall hb)
    _ = _ := by
      rw [integral_add hi hm, integral_indicator_const A hs, hv,
        smul_eq_mul, integral_const_mul, ← integral_prod g hgi]
      ring

theorem compactSliceError_norm_integral_le
    (g : (C → ℝ) × (J → ℝ) → ℝ) (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) {R A B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (err : (C → ℝ) → ℂ) (herr0 : ∀ c, R < ‖c‖ → err c = 0)
    (herr : ∀ c, ‖c‖ ≤ R → ‖err c‖ ≤ A + B * ∫ x, g (c, x)) :
    ‖∫ c, err c‖ ≤ A * (2 * R) ^ Fintype.card C +
      B * ∫ x, g x ∂((volume : Measure (C → ℝ)).prod (volume : Measure (J → ℝ))) :=
  (norm_integral_le_integral_norm _).trans
    (compactSliceError_integral_norm_le g hg hg0 hR hB hsupport err herr0 herr)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RetainedCharacterGridSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem retainedCharacterGrid_tsum {K Χ : Type*}
    (S : Finset Χ) (coeff : Χ → ℂ) (g : K → ℂ)
    (phase : Χ → K → ℂ) (φ : K → ℂ) (v : ℂ)
    (hs : ∀ χ ∈ S, Summable (fun k => phase χ k * g k * φ k)) :
    (∑' k, g k * (∑ χ ∈ S, coeff χ * phase χ k) * φ k) / v =
      ∑ χ ∈ S, coeff χ * ((∑' k, phase χ k * g k * φ k) / v) := by
  have he (k : K) : g k * (∑ χ ∈ S, coeff χ * phase χ k) * φ k =
      ∑ χ ∈ S, coeff χ * (phase χ k * g k * φ k) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun χ hχ => (hs χ hχ).mul_left (coeff χ))]
  simp_rw [tsum_mul_left, Finset.sum_div, mul_div_assoc]

theorem retainedCharacterGrid_expect {B Χ : Type*} [Fintype B]
    (S : Finset Χ) (coeff : Χ → ℂ) (phase : Χ → B → ℂ) (φ : B → ℂ) :
    (𝔼 b, (∑ χ ∈ S, coeff χ * phase χ b) * φ b) =
      ∑ χ ∈ S, coeff χ * (𝔼 b, phase χ b * φ b) := by
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem retainedCharacterGrid_complexMean {B Χ : Type*} [Fintype B]
    (p : FiniteProbabilityWeights B) (S : Finset Χ) (coeff : Χ → ℂ)
    (phase : Χ → B → ℂ) (φ : B → ℂ) :
    p.complexMean (fun b => (∑ χ ∈ S, coeff χ * phase χ b) * φ b) =
      ∑ χ ∈ S, coeff χ * p.complexMean (fun b => phase χ b * φ b) := by
  simp only [FiniteProbabilityWeights.complexMean, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem retainedCharacterGrid_norm_sub_le {Χ : Type*}
    (S : Finset Χ) (coeff disc cont : Χ → ℂ) {M E : ℝ}
    (hE : 0 ≤ E) (hcoeff : (∑ χ ∈ S, ‖coeff χ‖) ≤ M)
    (he : ∀ χ ∈ S, ‖disc χ - cont χ‖ ≤ E) :
    ‖(∑ χ ∈ S, coeff χ * disc χ) - (∑ χ ∈ S, coeff χ * cont χ)‖ ≤ M * E := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ χ ∈ S, ‖coeff χ * (disc χ - cont χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ S, ‖coeff χ‖ * E := by
      apply Finset.sum_le_sum
      intro χ hχ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he χ hχ) (norm_nonneg _)
    _ = (∑ χ ∈ S, ‖coeff χ‖) * E := (Finset.sum_mul ..).symm
    _ ≤ M * E := mul_le_mul_of_nonneg_right hcoeff hE

theorem retainedCharacterGrid_tsum_sub_expect_le {K B Χ : Type*} [Fintype B]
    (S : Finset Χ) (coeff : Χ → ℂ) (g : K → ℂ)
    (phase : Χ → K → ℂ) (φ : K → ℂ) (v : ℂ)
    (refPhase : Χ → B → ℂ) (refTest : B → ℂ) {M E : ℝ}
    (hs : ∀ χ ∈ S, Summable (fun k => phase χ k * g k * φ k))
    (hE : 0 ≤ E) (hcoeff : (∑ χ ∈ S, ‖coeff χ‖) ≤ M)
    (he : ∀ χ ∈ S, ‖(∑' k, phase χ k * g k * φ k) / v -
      (𝔼 b, refPhase χ b * refTest b)‖ ≤ E) :
    ‖(∑' k, g k * (∑ χ ∈ S, coeff χ * phase χ k) * φ k) / v -
      (𝔼 b, (∑ χ ∈ S, coeff χ * refPhase χ b) * refTest b)‖ ≤ M * E := by
  rw [retainedCharacterGrid_tsum S coeff g phase φ v hs,
    retainedCharacterGrid_expect S coeff refPhase refTest]
  exact retainedCharacterGrid_norm_sub_le S coeff _ _ hE hcoeff he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFiberTsum
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X R : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

theorem fiberMean_eq_zero_of_not_mem_image (F : X → R) (f : X → ℝ)
    (r : R) (hr : r ∉ Finset.univ.image F) : p.fiberMean F r f = 0 := by
  have hne : ∀ x, F x ≠ r := by
    intro x hx
    exact hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  simp only [fiberMean, hne, ite_false, mean_const]

theorem fiberMean_support_subset_image (F : X → R) (f : X → ℝ) :
    Function.support (fun r => p.fiberMean F r f) ⊆ (Finset.univ.image F : Set R) := by
  intro r hr
  by_contra hn
  exact hr (p.fiberMean_eq_zero_of_not_mem_image F f r hn)

theorem fiberMean_hasFiniteSupport (F : X → R) (f : X → ℝ) :
    Function.HasFiniteSupport (fun r => p.fiberMean F r f) :=
  (Finset.finite_toSet (Finset.univ.image F)).subset (p.fiberMean_support_subset_image F f)

theorem complexMean_fiber_factor_sum_image (F : X → R) (f : X → ℝ) (a : R → ℂ) :
    p.complexMean (fun x => (f x : ℂ) * a (F x)) =
      ∑ r ∈ Finset.univ.image F, (p.fiberMean F r f : ℂ) * a r := by
  unfold complexMean fiberMean mean
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hx : F x ∈ Finset.univ.image F := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have he (r : R) : ((if F x = r then f x else 0 : ℝ) : ℂ) =
      if F x = r then (f x : ℂ) else 0 := by split_ifs <;> rfl
  simp [he, mul_ite, ite_mul, mul_assoc, hx]

theorem complexMean_fiber_factor_summable (F : X → R) (f : X → ℝ) (a : R → ℂ) :
    Summable (fun r => (p.fiberMean F r f : ℂ) * a r) := by
  apply summable_of_ne_finset_zero (s := Finset.univ.image F)
  intro r hr
  rw [p.fiberMean_eq_zero_of_not_mem_image F f r hr, Complex.ofReal_zero, zero_mul]

theorem complexMean_fiber_factor_tsum (F : X → R) (f : X → ℝ) (a : R → ℂ) :
    p.complexMean (fun x => (f x : ℂ) * a (F x)) =
      ∑' r, (p.fiberMean F r f : ℂ) * a r := by
  rw [tsum_eq_sum (s := Finset.univ.image F) (fun r hr => by
    rw [p.fiberMean_eq_zero_of_not_mem_image F f r hr, Complex.ofReal_zero, zero_mul])]
  exact p.complexMean_fiber_factor_sum_image F f a

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteWindowVolumeCancellation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteWindow_norm_sum_cancel_volume {V : Type*} (window : Finset V)
    (F : V → ℂ) (D : V → ℝ) {volume c C A E : ℝ}
    (hvolume : 0 < volume) (hc0 : 0 ≤ c) (hA : 0 ≤ A)
    (hD : ∀ v ∈ window, 0 ≤ D v)
    (hc : c ≤ C / volume) (hmass : (∑ v ∈ window, D v) / volume ≤ E)
    (hpoint : ∀ v ∈ window, ‖F v‖ ≤ c * (A * D v)) :
    (∑ v ∈ window, ‖F v‖) ≤ C * A * E := by
  have hE : 0 ≤ E := (div_nonneg (Finset.sum_nonneg hD) hvolume.le).trans hmass
  calc
    _ ≤ ∑ v ∈ window, c * (A * D v) := Finset.sum_le_sum hpoint
    _ = c * A * ∑ v ∈ window, D v := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ c * A * (E * volume) := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hvolume).mp hmass) (mul_nonneg hc0 hA)
    _ = (c * volume) * (A * E) := by ring
    _ ≤ C * (A * E) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hvolume).mp hc) (mul_nonneg hA hE)
    _ = C * A * E := by ring

theorem finiteProbability_window_error {I V : Type*} [Fintype I]
    (weights : I → ℝ) (hw : ∀ i, 0 ≤ weights i) (hsum : ∑ i, weights i = 1)
    (window : Finset V) (F G : I → V → ℂ) {E : ℝ}
    (herr : ∀ i, (∑ v ∈ window, ‖F i v - G i v‖) ≤ E) :
    ‖(∑ i, (weights i : ℂ) * ∑ v ∈ window, F i v) -
      ∑ i, (weights i : ℂ) * ∑ v ∈ window, G i v‖ ≤ E := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, weights i * E := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (herr i)) (hw i)
    _ = E := by rw [← Finset.sum_mul, hsum, one_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MajorRationalLiftInputScale
noncomputable section
namespace OAI

section

namespace Erdos3

def majorRationalLiftInputScale (d : ℕ) (p : ℝ) : ℝ :=
  ((d + 2 : ℕ) : ℝ) * (p + 1) + 8

theorem majorRationalLiftInputScale_bounds (d : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    0 ≤ majorRationalLiftInputScale d p ∧
      p ≤ majorRationalLiftInputScale d p ∧
      2 * p + 8 ≤ majorRationalLiftInputScale d p := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdp : 0 ≤ (d : ℝ) * p := mul_nonneg hd hp
  dsimp [majorRationalLiftInputScale]
  push_cast
  constructor
  · positivity
  constructor <;> nlinarith

theorem majorRationalLiftInputScale_mass (d : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (n m : ℕ) (hnm : ((n + m : ℕ) : ℝ) ≤ p) :
    ((n + m + 1 : ℕ) : ℝ) ^ d ≤ Real.exp (majorRationalLiftInputScale d p) := by
  have hbase : ((n + m + 1 : ℕ) : ℝ) ≤ p + 1 := by
    push_cast at hnm ⊢
    linarith
  have hexp : p + 1 ≤ Real.exp (p + 1) := by
    linarith [Real.add_one_le_exp (p + 1)]
  have hscale : (d : ℝ) * (p + 1) ≤ majorRationalLiftInputScale d p := by
    dsimp [majorRationalLiftInputScale]
    push_cast
    nlinarith
  calc
    _ ≤ Real.exp (p + 1) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hbase.trans hexp) d
    _ = Real.exp ((d : ℝ) * (p + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hscale

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RealificationRationalDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem realification_rational_denseRange
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] :
    DenseRange (fun v : V => (1 : ℝ) ⊗ₜ[ℚ] v) := by
  let S := (LinearMap.range ((TensorProduct.mk ℚ ℝ V) 1)).toAddSubgroup
  have htmul (r : ℝ) (v : V) : r ⊗ₜ[ℚ] v ∈ S.topologicalClosure := by
    have hc : Continuous (fun r : ℝ => r • ((1 : ℝ) ⊗ₜ[ℚ] v)) :=
      (continuous_id : Continuous (fun r : ℝ => r)).smul
        (continuous_const : Continuous (fun _ : ℝ => ((1 : ℝ) ⊗ₜ[ℚ] v)))
    have hq (q : ℚ) : (q : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] v) ∈ S.topologicalClosure := by
      apply S.le_topologicalClosure
      refine ⟨q • v, ?_⟩
      simp only [TensorProduct.mk_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Rat.smul_def, smul_eq_mul, mul_one]
    have h : r • ((1 : ℝ) ⊗ₜ[ℚ] v) ∈ S.topologicalClosure :=
      (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))).induction_on r
      (S.isClosed_topologicalClosure.preimage hc) hq
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h
  intro x
  change x ∈ S.topologicalClosure
  induction x using TensorProduct.inductionOn with
  | tmul r v => exact htmul r v
  | add x y hx hy => exact S.topologicalClosure.add_mem hx hy

theorem realification_submodule_mem_closure_rational
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] (P : Submodule ℚ V)
    {x : ℝ ⊗[ℚ] V} (hx : x ∈ P.baseChange ℝ) :
    x ∈ closure (Set.range (fun v : P => (1 : ℝ) ⊗ₜ[ℚ] (v : V))) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] P)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] P) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have hc : Continuous (P.subtype.baseChange ℝ) :=
    IsModuleTopology.continuous_of_linearMap (P.subtype.baseChange ℝ)
  obtain ⟨z, rfl⟩ := hx
  have hz := realification_rational_denseRange (V := P) z
  have h := image_closure_subset_closure_image hc ⟨z, hz, rfl⟩
  simpa only [← Set.range_comp, Function.comp_def, LinearMap.baseChange_tmul,
    Submodule.subtype_apply] using h

theorem realification_submodule_property_of_rational
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] (P : Submodule ℚ V)
    {C : Set (ℝ ⊗[ℚ] V)} (hC : IsClosed C)
    (h : ∀ v : P, (1 : ℝ) ⊗ₜ[ℚ] (v : V) ∈ C)
    {x : ℝ ⊗[ℚ] V} (hx : x ∈ P.baseChange ℝ) : x ∈ C := by
  exact closure_minimal (Set.range_subset_iff.mpr h) hC
    (realification_submodule_mem_closure_rational P hx)

theorem realification_submodule_eq_of_rational
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] (P : Submodule ℚ V)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : (ℝ ⊗[ℚ] V) → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : P, f ((1 : ℝ) ⊗ₜ[ℚ] (v : V)) = g ((1 : ℝ) ⊗ₜ[ℚ] (v : V)))
    {x : ℝ ⊗[ℚ] V} (hx : x ∈ P.baseChange ℝ) : f x = g x :=
  realification_submodule_property_of_rational P (isClosed_eq hf hg) h hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorDetectedPotentialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_translationMajor_detected_potential_budget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (p + a) ^ a
      (q + (q + 2)^4 + 1 + c)^c ≤ (p + C)^C ∧ q ≤ (p + C)^C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a
  let R : Polynomial ℕ := (Q + (Q + 2)^4 + 1 + Polynomial.C c)^c
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (Q + R)
  refine ⟨C, hC, fun p hp => ?_⟩
  let q : ℝ := (p + a)^a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hR : 0 ≤ (q + (q + 2)^4 + 1 + c)^c := by positivity
  have hsum : q + (q + (q + 2)^4 + 1 + c)^c ≤ (p + C)^C := by
    simpa [Q, R, q, Polynomial.eval₂_pow] using hbound p hp
  exact ⟨(le_add_of_nonneg_left hq).trans hsum, (le_add_of_nonneg_right hR).trans hsum⟩

theorem translationMajor_initial_budget_bounds (a : ℕ) (ha : 2 ≤ a)
    (p : ℝ) (hp : 0 ≤ p) :
    0 ≤ (p + a)^a ∧ p ≤ (p + a)^a ∧ 1 ≤ (p + a)^a := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbase : (1 : ℝ) ≤ p + a := by linarith
  have hpow : p + a ≤ (p + a)^a := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ a by omega)
  exact ⟨(zero_le_one.trans hbase).trans hpow,
    (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans hpow, hbase.trans hpow⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorSeparatedBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_translationMajorSeparated_budget (a c s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let p1 := (p + a) ^ a
      p1 ≤ (p + C) ^ C ∧
        (p1 + c) ^ c ≤ (p + C) ^ C ∧
        (p1 + s) ^ s ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Q : Polynomial ℕ := (P + Polynomial.C c) ^ c
  let R : Polynomial ℕ := (P + Polynomial.C s) ^ s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + Q + R)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have htotal : (p + a) ^ a + ((p + a) ^ a + c) ^ c +
      ((p + a) ^ a + s) ^ s ≤ (p + C) ^ C := by
    simpa only [P, Q, R, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
      using hbudget p hp
  have hP : 0 ≤ (p + a) ^ a := by positivity
  have hQ : 0 ≤ ((p + a) ^ a + c) ^ c := by positivity
  have hR : 0 ≤ ((p + a) ^ a + s) ^ s := by positivity
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TranslationCoordinateBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_translationCoordinate_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n t q : ℕ) (p M B : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (t : ℝ) ≤ Real.exp p →
      0 ≤ M → M ≤ Real.exp p → 0 ≤ B → B ≤ Real.exp p →
      (q : ℝ) ≤ Real.exp p →
      ((d : ℝ) + 1) * ((t : ℝ) * M * B) *
          (1 + (n : ℝ) * d * ((t : ℝ) * M * B)) ^ d ≤
        Real.exp ((p + C) ^ C) ∧
      (d.factorial * q ^ (d + 1) : ℕ) ≤ Real.exp ((p + C) ^ C) := by
  let Q : Polynomial ℕ :=
    Polynomial.C (5 * d + 4) * Polynomial.X +
      Polynomial.C (d ^ 2 + 2 * d + 1 + d.factorial)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro n t q p M B hp hn ht hM hMp hB hBp hq
  have htotal : (5 * (d : ℝ) + 4) * p +
      ((d : ℝ) ^ 2 + 2 * d + 1 + d.factorial) ≤ (p + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hbudget p hp
  have hmasscost : (4 * (d : ℝ) + 3) * p + d ^ 2 + 2 * d + 1 ≤
      (p + C) ^ C := by
    have h := mul_nonneg ((show (0 : ℝ) ≤ d + 1 by positivity)) hp
    have hf : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
    nlinarith
  have hdenomcost : (d.factorial : ℝ) + ((d : ℝ) + 1) * p ≤ (p + C) ^ C := by
    have h := mul_nonneg ((show (0 : ℝ) ≤ 4 * d + 3 by positivity)) hp
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith [sq_nonneg (d : ℝ)]
  have hnp : (n : ℝ) ≤ Real.exp p := hn.trans (by linarith [Real.add_one_le_exp p])
  have hdp : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have ha : (t : ℝ) * M * B ≤ Real.exp (3 * p) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp p := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hprod : (n : ℝ) * d * ((t : ℝ) * M * B) ≤ Real.exp (4 * p + d) := by
    calc
      _ ≤ Real.exp p * Real.exp d * Real.exp (3 * p) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hplus : 1 + (n : ℝ) * d * ((t : ℝ) * M * B) ≤
      Real.exp (4 * p + d + 1) := one_add_le_exp_succ (by positivity) hprod
  have hfactor : (d : ℝ) + 1 ≤ Real.exp ((d : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((d : ℝ) + 1)]
  constructor
  · calc
      _ ≤ Real.exp ((d : ℝ) + 1) * Real.exp (3 * p) *
          Real.exp (4 * p + d + 1) ^ d := by gcongr
      _ = Real.exp ((4 * (d : ℝ) + 3) * p + d ^ 2 + 2 * d + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hmasscost
  · have hf : (d.factorial : ℝ) ≤ Real.exp d.factorial := by
      linarith [Real.add_one_le_exp (d.factorial : ℝ)]
    push_cast
    calc
      (d.factorial : ℝ) * (q : ℝ) ^ (d + 1) ≤
          Real.exp d.factorial * (Real.exp p) ^ (d + 1) := by gcongr
      _ = Real.exp ((d.factorial : ℝ) + ((d : ℝ) + 1) * p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        rfl
      _ ≤ _ := Real.exp_le_exp.mpr hdenomcost

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PiCoordinatePolynomialCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

@[simp] theorem coefficients_ofCoordinates_pi_apply {X K : Type*} [Fintype K]
    (p : K → MvPolynomial X ℝ) (α : X →₀ ℕ) (i : K) :
    coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ K) p) α i =
      (p i).coeff α := by
  have h := congrArg (fun polynomial : MvPolynomial X ℝ => polynomial.coeff α)
    (coordinate_ofCoordinates (R := ℝ) (Pi.basisFun ℝ K) p i)
  rw [coeff_coordinate] at h
  exact h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedTwistExtractionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_normalizedTwistExtractionBudget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (p + a) ^ a + 3 * p + 16
      q + (q + b) ^ b + 3 * p + 16 ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a + 3 * X + 16
  let P := Q + (Q + Polynomial.C b) ^ b + 3 * X + 16
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, Q, X, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorDecompositionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_translationMajorDecomposition_budget (d a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let P := (p + a) ^ a
      let B := P + (P + c) ^ c + (2 * p + 2) ^ d + 1
      P ≤ (p + C) ^ C ∧
        (P + 2) ^ 4 ≤ (p + C) ^ C ∧
        (((d + 1 : ℕ) : ℝ) ^ 2 + 3) * (B + 2) ≤ (p + C) ^ C ∧
        2 * (((d + 1 : ℕ) : ℝ) ^ 2 + 1) * B ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let B : Polynomial ℕ := P + (P + Polynomial.C c) ^ c +
    (2 * Polynomial.X + 2) ^ d + 1
  let Q : Polynomial ℕ := (P + 2) ^ 4
  let R : Polynomial ℕ := Polynomial.C ((d + 1) ^ 2 + 3) * (B + 2)
  let S : Polynomial ℕ := Polynomial.C (2 * ((d + 1) ^ 2 + 1)) * B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + Q + R + S)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hbound := hbudget p hp
  have hP := natPolynomial_eval_nonneg P hp
  have hQ := natPolynomial_eval_nonneg Q hp
  have hR := natPolynomial_eval_nonneg R hp
  have hS := natPolynomial_eval_nonneg S hp
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add] at hbound
  have hparts : P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C ∧
      Q.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C ∧
      R.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C ∧
      S.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  simpa only [P, B, Q, R, S, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_one, Nat.coe_castRingHom,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hparts

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DisjointPowersetSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

theorem disjoint_powerset_sum (T U : Finset I) (hTU : Disjoint T U) (f : Finset I → ℝ) :
    (∑ C ∈ (T ∪ U).powerset, f C) = ∑ A ∈ T.powerset, ∑ B ∈ U.powerset, f (A ∪ B) := by
  rw [← Finset.sum_product T.powerset U.powerset (fun p : Finset I × Finset I => f (p.1 ∪ p.2))]
  apply Finset.sum_bij' (fun C _ => (C ∩ T, C ∩ U)) (fun p _ => p.1 ∪ p.2)
  · intro C _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  · intro C hC
    have hsub := Finset.mem_powerset.mp hC
    ext i
    have hi : i ∈ C → i ∈ T ∨ i ∈ U := fun h => Finset.mem_union.mp (hsub h)
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  · intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hAsub := Finset.mem_powerset.mp hA
    have hBsub := Finset.mem_powerset.mp hB
    apply Prod.ext <;> ext i
    · have hAi : i ∈ p.1 → i ∈ T := fun h => hAsub h
      have hBi : i ∈ p.2 → i ∈ U := fun h => hBsub h
      have hdis : ¬(i ∈ T ∧ i ∈ U) := fun h => Finset.disjoint_left.mp hTU h.1 h.2
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    · have hAi : i ∈ p.1 → i ∈ T := fun h => hAsub h
      have hBi : i ∈ p.2 → i ∈ U := fun h => hBsub h
      have hdis : ¬(i ∈ T ∧ i ∈ U) := fun h => Finset.disjoint_left.mp hTU h.1 h.2
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  · intro C hC
    congr 1
    have hsub := Finset.mem_powerset.mp hC
    ext i
    have hi : i ∈ C → i ∈ T ∨ i ∈ U := fun h => Finset.mem_union.mp (hsub h)
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SubsetAlternatingInversion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

noncomputable def subsetAlternatingTransform (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * F (S \ U)

theorem subsetAlternatingTransform_insert (F : Finset ι → ℝ) (S : Finset ι)
    {i : ι} (hi : i ∉ S) :
    subsetAlternatingTransform F (insert i S) =
      subsetAlternatingTransform (fun T => F (insert i T)) S - subsetAlternatingTransform F S := by
  unfold subsetAlternatingTransform
  rw [Finset.sum_powerset_insert hi]
  have he₁ (U : Finset ι) (hU : U ∈ S.powerset) : (insert i S) \ U = insert i (S \ U) := by
    have hn : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
    ext j
    by_cases hj : j = i <;> simp [hj, hn]
  have he₂ (U : Finset ι) (hU : U ∈ S.powerset) :
      (-1 : ℝ) ^ (insert i U).card * F ((insert i S) \ insert i U) =
        -((-1 : ℝ) ^ U.card * F (S \ U)) := by
    have hn : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
    have hs : (insert i S) \ insert i U = S \ U := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    rw [hs, Finset.card_insert_of_notMem hn, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun U hU => congrArg (fun z => (-1 : ℝ) ^ U.card * F z) (he₁ U hU)),
    Finset.sum_congr rfl he₂, Finset.sum_neg_distrib]
  rfl

theorem subsetAlternatingTransform_sum (S : Finset ι) (F : Finset ι → ℝ) :
    (∑ T ∈ S.powerset, subsetAlternatingTransform F T) = F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [subsetAlternatingTransform]
  | @insert i S hi ih =>
      rw [Finset.sum_powerset_insert hi]
      have he (T : Finset ι) (hT : T ∈ S.powerset) :
          subsetAlternatingTransform F (insert i T) =
            subsetAlternatingTransform (fun U => F (insert i U)) T - subsetAlternatingTransform F T :=
        subsetAlternatingTransform_insert F T (fun h => hi (Finset.mem_powerset.mp hT h))
      rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ih F, ih (fun U => F (insert i U))]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftDifferenceCount
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem finite_support_shift_sum {V : Type*} [AddCommMonoid V]
    (Q T : Finset G) (f : G → V) (s : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x := by
  have hsub : Q.image (fun x => x + s) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hcover y hy
  calc
    _ = ∑ x ∈ Q.image (fun x => x + s), f (x - s) := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      apply hsupport
      intro hq
      exact hx (Finset.mem_image.mpr ⟨x - s, hq, sub_add_cancel x s⟩)
    _ = ∑ x ∈ Q, f x := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      simp

noncomputable def shiftCorrelation (Q : Finset G) (f : G → ℂ) (h : G) : ℂ :=
  ∑ x ∈ Q, f x * star (f (x + h))

theorem finite_support_shift_pair (Q T : Finset G) (f : G → ℂ) (s t : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s) * star (f (x - t))) = shiftCorrelation Q f (s - t) := by
  have hid (x : G) : x - s + (s - t) = x - t := by abel
  simpa only [shiftCorrelation, hid] using finite_support_shift_sum Q T
    (fun x => f x * star (f (x + (s - t)))) s
    (fun x hx => by rw [hsupport x hx, zero_mul]) hcover

theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ S, f x‖ ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have hnorm := norm_sum_le S f
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa only [mul_comm] using hcs)

theorem finite_shift_energy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, ‖∑ s ∈ S, f (x - s)‖ ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have heq : (∑ x ∈ T, (∑ s ∈ S, f (x - s)) * star (∑ t ∈ S, f (x - t))) =
      ∑ s ∈ S, ∑ t ∈ S, shiftCorrelation Q f (s - t) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact finite_support_shift_pair Q T f t s hsupport (hcover t ht)
  simpa only [Complex.re_sum, mul_star_re_eq_norm_sq] using congrArg Complex.re heq

theorem finite_shift_cauchy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have hsum : (∑ x ∈ T, ∑ s ∈ S, f (x - s)) = (S.card : ℂ) * ∑ x ∈ Q, f x := by
    rw [Finset.sum_comm]
    have hshift : ∀ s ∈ S, (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x :=
      fun s hs => finite_support_shift_sum Q T f s hsupport (hcover s hs)
    rw [Finset.sum_congr rfl hshift]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq T (fun x => ∑ s ∈ S, f (x - s))
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow,
    finite_shift_energy Q T S f hsupport hcover] at hcs
  exact hcs

theorem finite_shift_cauchy_norm (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖ := by
  apply (finite_shift_cauchy Q T S f hsupport hcover).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  exact Finset.sum_le_sum (fun t _ => Complex.re_le_norm _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
theorem shiftCorrelation_zero_norm_le (Q : Finset G) (f : G → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) : ‖shiftCorrelation Q f 0‖ ≤ Q.card := by
  unfold shiftCorrelation
  calc
    _ ≤ ∑ x ∈ Q, ‖f x * star (f (x + 0))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [add_zero, norm_mul, norm_star]
      exact (mul_le_mul (hf x hx) (hf x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp

theorem exists_large_shift_pair (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧
      δ ^ 2 * Q.card / 4 ≤ ‖shiftCorrelation Q f (s - t)‖ := by
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTR : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hT
  by_contra hnone
  push Not at hnone
  have hterm (s : G) (hs : s ∈ S) (t : G) (ht : t ∈ S) :
      ‖shiftCorrelation Q f (s - t)‖ ≤ δ ^ 2 * Q.card / 4 +
        if s = t then (Q.card : ℝ) else 0 := by
    by_cases heq : s = t
    · subst t
      simp only [sub_self, ite_true]
      have hdiag := shiftCorrelation_zero_norm_le Q f hf
      have hnonneg : 0 ≤ δ ^ 2 * Q.card / 4 := by positivity
      linarith
    · simp only [ite_eq_right heq, add_zero]
      exact (hnone s hs t ht heq).le
  have hsum : (∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖) ≤
      (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 4) + S.card * Q.card := by
    calc
      _ ≤ ∑ s ∈ S, ∑ t ∈ S,
          (δ ^ 2 * Q.card / 4 + if s = t then (Q.card : ℝ) else 0) :=
        Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht => hterm s hs t ht))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq]
        rw [Finset.sum_congr rfl (fun s hs => by rw [ite_eq_left hs])]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hupper := (finite_shift_cauchy_norm Q T S f hsupport hcover).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hTR
    (show 0 ≤ (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 4) + S.card * Q.card by positivity))
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) hscore 2) (sq_nonneg (S.card : ℝ))
  have hcombined := hlower.trans hupper'
  have hshift' := mul_le_mul_of_nonneg_right hshift
    (mul_nonneg hH.le (sq_nonneg (Q.card : ℝ)))
  have hpos : 0 < (S.card : ℝ) * (Q.card : ℝ) ^ 2 := mul_pos hH (sq_pos_of_pos hN)
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem shiftCorrelation_norm_le (Q : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0) (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (h : G) :
    ‖shiftCorrelation Q f h‖ ≤ Q.card := by
  have hall (x : G) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ Q
    · exact hf x hx
    · simp only [hsupport x hx, norm_zero, zero_le_one]
  unfold shiftCorrelation
  calc
    _ ≤ ∑ x ∈ Q, ‖f x * star (f (x + h))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hf x hx) (hall (x + h)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp

theorem many_large_shift_pairs (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤
      (((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)).card : ℝ) := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTR : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hT
  have hterm (p : G × G) : ‖shiftCorrelation Q f (p.1 - p.2)‖ ≤
      δ ^ 2 * Q.card / 8 +
        (if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
          then (Q.card : ℝ) else 0) +
        (if p.1 = p.2 then (Q.card : ℝ) else 0) := by
    have hbound := shiftCorrelation_norm_le Q f hsupport hf (p.1 - p.2)
    have hnonneg : 0 ≤ δ ^ 2 * Q.card / 8 := by positivity
    by_cases heq : p.1 = p.2
    · simp only [heq, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
      rw [heq] at hbound
      linarith
    · by_cases hlarge : δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_self, ite_true, ite_false]
        linarith
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_false, ite_false]
        linarith
  have hgood : (∑ p ∈ S ×ˢ S,
      if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
        then (Q.card : ℝ) else 0) = good.card * (Q.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, good]
  have hdiag : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then (Q.card : ℝ) else 0) =
      (S.card : ℝ) * Q.card := by
    rw [Finset.sum_product]
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun s hs => by rw [ite_eq_left hs])]
    simp
  have hsum : (∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖) ≤
      (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) + S.card * Q.card := by
    rw [← Finset.sum_product S S (fun p : G × G => ‖shiftCorrelation Q f (p.1 - p.2)‖)]
    apply (Finset.sum_le_sum (fun p (_ : p ∈ S ×ˢ S) => hterm p)).trans_eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgood, hdiag]
    simp only [Finset.sum_const, Finset.card_product, Nat.cast_mul, nsmul_eq_mul]
    ring
  have hupper := (finite_shift_cauchy_norm Q T S f hsupport hcover).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hTR
    (show 0 ≤ (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) +
      S.card * Q.card by positivity))
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) hscore 2) (sq_nonneg (S.card : ℝ))
  have hcombined := hlower.trans hupper'
  have hshift' := mul_le_mul_of_nonneg_right hshift
    (mul_nonneg hH.le (sq_nonneg (Q.card : ℝ)))
  change δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ)
  by_contra hnone
  have hsmall := mul_lt_mul_of_pos_right (lt_of_not_ge hnone) (sq_pos_of_pos hN)
  have hpos : 0 < (S.card : ℝ) * (Q.card : ℝ) ^ 2 := mul_pos hH (sq_pos_of_pos hN)
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem card_pairs_le_card_differences_mul (S : Finset G) (A : Finset (G × G))
    (hA : A ⊆ S ×ˢ S) :
    A.card ≤ (A.image (fun p => p.1 - p.2)).card * S.card := by
  let f (p : G × G) := (p.1 - p.2, p.2)
  have hf : Function.Injective f := by
    intro p q heq
    have hdiff := congrArg Prod.fst heq
    have hsecond := congrArg Prod.snd heq
    change p.1 - p.2 = q.1 - q.2 at hdiff
    change p.2 = q.2 at hsecond
    apply Prod.ext
    · rw [hsecond] at hdiff
      have := congrArg (fun x : G => x + q.2) hdiff
      simpa only [sub_add_cancel] using this
    · exact hsecond
  have hsub : A.image f ⊆ (A.image (fun p => p.1 - p.2)) ×ˢ S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, (Finset.mem_product.mp (hA hq)).2⟩
  calc
    _ = (A.image f).card := (Finset.card_image_of_injective A hf).symm
    _ ≤ ((A.image (fun p => p.1 - p.2)) ×ˢ S).card := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _

theorem many_large_shift_differences (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    ∃ D : Finset G, δ ^ 2 * S.card / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ (∃ s ∈ S, ∃ t ∈ S, h = s - t) ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f h‖ := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  let D := good.image (fun p => p.1 - p.2)
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpairs : δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ) :=
    many_large_shift_pairs Q T S f hQ hsupport hf hcover hT hδ hshift hscore
  have hcount : (good.card : ℝ) ≤ (D.card : ℝ) * S.card := by
    exact_mod_cast card_pairs_le_card_differences_mul S good (Finset.filter_subset _ _)
  refine ⟨D, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hH).mp
    calc
      _ = δ ^ 2 * (S.card : ℝ) ^ 2 / 8 := by ring
      _ ≤ (D.card : ℝ) * S.card := hpairs.trans hcount
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hpS, hpne, hpbound⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hpt⟩ := Finset.mem_product.mp hpS
    exact ⟨sub_ne_zero.mpr hpne, ⟨p.1, hps, p.2, hpt, rfl⟩, hpbound⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.EpochEventRank
noncomputable section
namespace OAI

section

namespace Erdos3

def epochStackRank (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r * (d + 1) ^ rs.length + epochStackRank d rs

inductive EpochStackEvent (d : ℕ) : List ℕ → List ℕ → Prop
  | head {r r' : ℕ} {xs ys : List ℕ} (drop : r' < r) (length : ys.length = xs.length)
      (bounded : ∀ q ∈ ys, q ≤ d) : EpochStackEvent d (r :: xs) (r' :: ys)
  | tail {r : ℕ} {xs ys : List ℕ} (event : EpochStackEvent d xs ys) :
      EpochStackEvent d (r :: xs) (r :: ys)

theorem EpochStackEvent.length_eq {d : ℕ} {xs ys : List ℕ} (h : EpochStackEvent d xs ys) :
    ys.length = xs.length := by
  induction h with
  | head _ hlen _ => simpa only [List.length_cons] using congrArg Nat.succ hlen
  | tail _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

theorem epochStackRank_lt (d : ℕ) (xs : List ℕ) (hbounded : ∀ q ∈ xs, q ≤ d) :
    epochStackRank d xs < (d + 1) ^ xs.length := by
  revert hbounded
  induction xs with
  | nil => simp [epochStackRank]
  | cons r xs ih =>
    intro hbounded
    have hr : r ≤ d := hbounded r (by simp)
    have ht := ih (fun q hq => hbounded q (by simp [hq]))
    change r * (d + 1) ^ xs.length + epochStackRank d xs < (d + 1) ^ (xs.length + 1)
    calc
      r * (d + 1) ^ xs.length + epochStackRank d xs <
          r * (d + 1) ^ xs.length + (d + 1) ^ xs.length := Nat.add_lt_add_left ht _
      _ = (r + 1) * (d + 1) ^ xs.length := by ring
      _ ≤ (d + 1) * (d + 1) ^ xs.length := Nat.mul_le_mul_right _ (Nat.add_le_add_right hr 1)
      _ = (d + 1) ^ (xs.length + 1) := by rw [pow_succ]; ring

theorem EpochStackEvent.rank_lt {d : ℕ} {xs ys : List ℕ} (h : EpochStackEvent d xs ys) :
    epochStackRank d ys < epochStackRank d xs := by
  induction h with
  | @head r r' xs ys hdrop hlen hbounded =>
    have htail := epochStackRank_lt d ys hbounded
    change r' * (d + 1) ^ ys.length + epochStackRank d ys <
      r * (d + 1) ^ xs.length + epochStackRank d xs
    rw [hlen] at htail ⊢
    calc
      r' * (d + 1) ^ xs.length + epochStackRank d ys <
          r' * (d + 1) ^ xs.length + (d + 1) ^ xs.length := Nat.add_lt_add_left htail _
      _ = (r' + 1) * (d + 1) ^ xs.length := by ring
      _ ≤ r * (d + 1) ^ xs.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdrop)
      _ ≤ r * (d + 1) ^ xs.length + epochStackRank d xs := Nat.le_add_right _ _
  | @tail r xs ys hevent ih =>
    change r * (d + 1) ^ ys.length + epochStackRank d ys <
      r * (d + 1) ^ xs.length + epochStackRank d xs
    rw [hevent.length_eq]
    exact Nat.add_lt_add_left ih _

theorem epochEventChain_length_le_rank (d n : ℕ) (states : ℕ → List ℕ)
    (hsteps : ∀ i, i < n → EpochStackEvent d (states i) (states (i + 1))) :
    n ≤ epochStackRank d (states 0) := by
  induction n generalizing states with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hfirst := (hsteps 0 (by omega)).rank_lt
    have hrest := ih (fun i => states (i + 1)) (fun i hi => hsteps (i + 1) (by omega))
    simp only [Nat.zero_add] at hfirst hrest
    omega

theorem epochEventChain_bound (d n : ℕ) (states : ℕ → List ℕ)
    (hbounded : ∀ q ∈ states 0, q ≤ d)
    (hsteps : ∀ i, i < n → EpochStackEvent d (states i) (states (i + 1))) :
    n ≤ (d + 1) ^ (states 0).length - 1 := by
  have hlength := epochEventChain_length_le_rank d n states hsteps
  have hrank := epochStackRank_lt d (states 0) hbounded
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerIntervalShift
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_interval_shift (f : ℤ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : H ≤ N)
    (hsupport : ∀ x, x ∉ Finset.Ico (0 : ℤ) (N : ℤ) → f x = 0)
    (hf : ∀ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), f x‖) :
    ∃ h : ℤ, h ≠ 0 ∧ |h| < (H : ℤ) ∧
      δ ^ 2 * N / 4 ≤ ‖shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) f h‖ := by
  let Q := Finset.Ico (0 : ℤ) (N : ℤ)
  let S := Finset.Ico (0 : ℤ) (H : ℤ)
  let T := Finset.Ico (0 : ℤ) ((N + H : ℕ) : ℤ)
  have hQ : Q.Nonempty := Finset.nonempty_Ico.mpr (by exact_mod_cast hN)
  have hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T := by
    intro s hs x hx
    simp only [S, Q, T, Finset.mem_Ico, Nat.cast_add] at *
    omega
  have hT : T.card ≤ 2 * Q.card := by
    simp only [T, Q, Int.card_Ico, sub_zero, Int.toNat_natCast]
    omega
  obtain ⟨s, hs, t, ht, hst, hcorr⟩ := exists_large_shift_pair Q T S f hQ hsupport hf hcover hT
    hδ (by simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hshift)
    (by simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hscore)
  refine ⟨s - t, sub_ne_zero.mpr hst, ?_, ?_⟩
  · simp only [S, Finset.mem_Ico] at hs ht
    rw [abs_lt]
    omega
  · simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hcorr

theorem many_large_interval_shifts (f : ℤ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : H ≤ N)
    (hsupport : ∀ x, x ∉ Finset.Ico (0 : ℤ) (N : ℤ) → f x = 0)
    (hf : ∀ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), f x‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        δ ^ 2 * N / 8 ≤ ‖shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) f h‖ := by
  let Q := Finset.Ico (0 : ℤ) (N : ℤ)
  let S := Finset.Ico (0 : ℤ) (H : ℤ)
  let T := Finset.Ico (0 : ℤ) ((N + H : ℕ) : ℤ)
  have hQ : Q.Nonempty := Finset.nonempty_Ico.mpr (by exact_mod_cast hN)
  have hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T := by
    intro s hs x hx
    simp only [S, Q, T, Finset.mem_Ico, Nat.cast_add] at *
    omega
  have hT : T.card ≤ 2 * Q.card := by
    simp only [T, Q, Int.card_Ico, sub_zero, Int.toNat_natCast]
    omega
  obtain ⟨D, hD, hgood⟩ := many_large_shift_differences Q T S f hQ hsupport hf hcover hT
    hδ (by simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hshift)
    (by simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hscore)
  refine ⟨D, ?_, ?_⟩
  · simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hD
  · intro h hh
    obtain ⟨hne, ⟨s, hs, t, ht, rfl⟩, hcorr⟩ := hgood h hh
    refine ⟨hne, ?_, ?_⟩
    · simp only [S, Finset.mem_Ico] at hs ht
      rw [abs_lt]
      omega
    · simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hcorr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EvenMomentChoice
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_even_moment_above (p : ℝ) (hp : 0 ≤ p) :
    ∃ q : ℕ, 2 ≤ q ∧ Even q ∧ p ≤ (q : ℝ) ∧ (q : ℝ) ≤ p + 2 := by
  refine ⟨2 * (Nat.floor (p / 2) + 1), by omega, even_two_mul _, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one (p / 2)
    push_cast
    linarith
  · have h := Nat.floor_le (by positivity : 0 ≤ p / 2)
    push_cast
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SingleParameterPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators fwdDiff

theorem fwdDiff_iter_eq_zero_of_local {V : Type*} [AddCommGroup V]
    (g : ℕ → V) {d N : ℕ}
    (hzero : ∀ x, x + d < N → (fwdDiff 1)^[d] g x = 0)
    (k : ℕ) (hk : d ≤ k) : ∀ x, x + k < N → (fwdDiff 1)^[k] g x = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact hzero
  | succ k hk ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    change (fwdDiff 1)^[k] g (x + 1) - (fwdDiff 1)^[k] g x = 0
    rw [ih (x + 1) (by omega), ih x (by omega), sub_self]

theorem finite_interval_newton_formula (g : ℕ → ℤ) {s N : ℕ}
    (hzero : ∀ x, x + s + 1 < N → (fwdDiff 1)^[s + 1] g x = 0)
    (n : ℕ) (hn : n < N) :
    g n = ∑ k ∈ Finset.range (s + 1), (n.choose k : ℤ) * (fwdDiff 1)^[k] g 0 := by
  have hnewton := shift_eq_sum_fwdDiff_iter 1 g n 0
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add] at hnewton
  rw [hnewton]
  by_cases hns : n ≤ s
  · apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ s + 1))
    intro k _ hk
    have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hnk]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ n + 1))
    intro k hk hks
    have hsk : s + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hks
    have hkN : 0 + k < N := by have := Finset.mem_range.mp hk; omega
    have hz := fwdDiff_iter_eq_zero_of_local g (d := s + 1)
      (fun x hx => hzero x (by omega)) k hsk 0 hkN
    simp [hz]

noncomputable def integerNewtonPolynomial (s : ℕ) (c : ℕ → ℤ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    Polynomial.C ((c k : ℝ) / (k.factorial : ℝ)) * descPochhammer ℝ k

theorem integerNewtonPolynomial_natDegree_le (s : ℕ) (c : ℕ → ℤ) :
    (integerNewtonPolynomial s c).natDegree ≤ s := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)

theorem integerNewtonPolynomial_eval_nat (s n : ℕ) (c : ℕ → ℤ) :
    (integerNewtonPolynomial s c).eval (n : ℝ) =
      ((∑ k ∈ Finset.range (s + 1), (n.choose k : ℤ) * c k : ℤ) : ℝ) := by
  simp only [integerNewtonPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_choose_eq_descPochhammer_div (K := ℝ)]
  ring

theorem integerNewtonPolynomial_integer_valued (s n : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, (integerNewtonPolynomial s c).eval (n : ℝ) = z :=
  ⟨_, integerNewtonPolynomial_eval_nat s n c⟩

theorem exists_integer_polynomial_of_local_differences (g : ℕ → ℤ) {s N : ℕ}
    (hzero : ∀ x, x + s + 1 < N → (fwdDiff 1)^[s + 1] g x = 0) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧
      (∀ n : ℕ, ∃ z : ℤ, Q.eval (n : ℝ) = z) ∧
      ∀ n < N, Q.eval (n : ℝ) = (g n : ℝ) := by
  refine ⟨integerNewtonPolynomial s (fun index => (fwdDiff 1)^[index] g 0),
    integerNewtonPolynomial_natDegree_le _ _,
    fun n => integerNewtonPolynomial_integer_valued _ n _, ?_⟩
  intro n hn
  rw [integerNewtonPolynomial_eval_nat, ← finite_interval_newton_formula g hzero n hn]

theorem exists_integer_polynomial_lift (P : Polynomial ℝ) (g : ℕ → ℤ)
    {s N : ℕ} {ε : ℝ} (hdegree : P.natDegree ≤ s)
    (hsmall : (2 : ℝ) ^ (s + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - P.eval (n : ℝ)‖ ≤ ε) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧
      (∀ n : ℕ, ∃ z : ℤ, Q.eval (n : ℝ) = z) ∧
      (∀ n < N, Q.eval (n : ℝ) = (g n : ℝ)) ∧
      ∀ n < N, ‖Q.eval (n : ℝ) - P.eval (n : ℝ)‖ ≤ ε := by
  obtain ⟨Q, hdeg, hint, heq⟩ := exists_integer_polynomial_of_local_differences g
    (integer_polynomial_lift_differences P g hdegree hsmall happrox)
  refine ⟨Q, hdeg, hint, heq, ?_⟩
  intro n hn
  rw [heq n hn]
  exact happrox n hn

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [Unique σ] [CommRing R]

theorem singleParameter_natDegree_le {p : MvPolynomial σ R} {h : ℕ}
    (hp : p ∈ weightedSupportLE (fun _ : σ => 1) h) :
    (uniqueAlgEquiv R σ p).natDegree ≤ h := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_uniqueAlgEquiv]
  by_contra hne
  have hbound := hp (mem_support_iff.mpr hne)
  change Finsupp.weight (fun _ : σ => 1) (Finsupp.single default n) ≤ h at hbound
  simp only [Finsupp.weight_single, smul_eq_mul, mul_one] at hbound
  omega

theorem singleParameter_symm_degree {p : Polynomial R} {h : ℕ}
    (hp : p.natDegree ≤ h) :
    (uniqueAlgEquiv R σ).symm p ∈ weightedSupportLE (fun _ : σ => 1) h := by
  intro α hα
  have hne := mem_support_iff.mp hα
  change ((uniqueAlgEquiv R σ).symm p).coeff α ≠ 0 at hne
  rw [coeff_uniqueAlgEquiv_symm] at hne
  have hbound := (Polynomial.le_natDegree_of_ne_zero hne).trans hp
  change Finsupp.weight (fun _ : σ => 1) α ≤ h
  rw [Finsupp.unique_single α, Finsupp.weight_single]
  simpa only [smul_eq_mul, mul_one] using hbound

theorem singleParameter_eval (p : MvPolynomial σ R) (x : R) :
    (uniqueAlgEquiv R σ p).eval x = aeval (fun _ : σ => x) p := by
  exact eval₂_const_uniqueAlgEquiv (φ := RingHom.id R)

theorem singleParameter_symm_eval (p : Polynomial R) (x : R) :
    aeval (fun _ : σ => x) ((uniqueAlgEquiv R σ).symm p) = p.eval x := by
  exact eval₂_const_uniqueAlgEquiv_symm (φ := RingHom.id R)

theorem exists_singleParameter_integer_lift (P : MvPolynomial σ ℝ) (g : ℕ → ℤ)
    {h N : ℕ} {ε : ℝ}
    (hdegree : P ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hsmall : (2 : ℝ) ^ (h + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - aeval (fun _ => (n : ℝ)) P‖ ≤ ε) :
    ∃ Q : MvPolynomial σ ℝ,
      Q ∈ weightedSupportLE (fun _ : σ => 1) h ∧
      (∀ n : ℕ, ∃ z : ℤ, aeval (fun _ => (n : ℝ)) Q = z) ∧
      (∀ n < N, aeval (fun _ => (n : ℝ)) Q = (g n : ℝ)) ∧
      ∀ n < N, ‖aeval (fun _ => (n : ℝ)) Q - aeval (fun _ => (n : ℝ)) P‖ ≤ ε := by
  obtain ⟨Q, hQ, hint, heq, hclose⟩ := exists_integer_polynomial_lift
    (uniqueAlgEquiv ℝ σ P) g (singleParameter_natDegree_le hdegree) hsmall
    (by simpa only [singleParameter_eval] using happrox)
  refine ⟨(uniqueAlgEquiv ℝ σ).symm Q, singleParameter_symm_degree hQ, ?_, ?_, ?_⟩
  · simpa only [singleParameter_symm_eval] using hint
  · simpa only [singleParameter_symm_eval] using heq
  · simpa only [singleParameter_symm_eval, singleParameter_eval] using hclose

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteEqualityPatternCard
noncomputable section
namespace OAI

section

namespace Erdos3

variable {N : ℕ}

noncomputable def finitePatternRepresentative (r : Setoid (Fin N)) (i : Fin N) : Fin N := by
  classical
  exact (Finset.univ.filter (fun j => r i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, r.refl' i⟩⟩

theorem finitePatternRepresentative_related (r : Setoid (Fin N)) (i : Fin N) :
    r i (finitePatternRepresentative r i) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem finitePatternRepresentative_le (r : Setoid (Fin N)) (i j : Fin N) (h : r i j) :
    finitePatternRepresentative r i ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

theorem finitePatternRepresentative_eq_iff (r : Setoid (Fin N)) (i j : Fin N) :
    finitePatternRepresentative r i = finitePatternRepresentative r j ↔ r i j := by
  constructor
  · intro h
    have hi := finitePatternRepresentative_related r i
    have hj := finitePatternRepresentative_related r j
    rw [h] at hi
    exact r.trans' hi (r.symm' hj)
  · intro h
    apply le_antisymm
    · exact finitePatternRepresentative_le r i _ (r.trans' h (finitePatternRepresentative_related r j))
    · exact finitePatternRepresentative_le r j _ (r.trans' (r.symm' h) (finitePatternRepresentative_related r i))

theorem finitePatternRepresentative_injective :
    Function.Injective (finitePatternRepresentative (N := N)) := by
  intro r s h
  apply Setoid.ext
  intro i j
  rw [← finitePatternRepresentative_eq_iff r i j, ← finitePatternRepresentative_eq_iff s i j]
  rw [congrFun h i, congrFun h j]

theorem finiteEqualityPatterns_card_le (P : Finset (Setoid (Fin N))) : P.card ≤ N ^ N := by
  classical
  calc
    P.card = (P.image finitePatternRepresentative).card :=
      (Finset.card_image_of_injective P finitePatternRepresentative_injective).symm
    _ ≤ Fintype.card (Fin N → Fin N) := Finset.card_le_univ _
    _ = N ^ N := by simp only [Fintype.card_fun, Fintype.card_fin]

end Erdos3

end

section

namespace Erdos3

variable {S : Type*} [Fintype S]

theorem finiteEqualityPatterns_card_le_card (P : Finset (Setoid S)) :
    P.card ≤ Fintype.card S ^ Fintype.card S := by
  classical
  let e := (Fintype.equivFin S).symm
  calc
    P.card = (P.image (Setoid.comap e)).card :=
      (Finset.card_image_of_injective P (Setoid.comap_injective e e.surjective)).symm
    _ ≤ Fintype.card S ^ Fintype.card S := finiteEqualityPatterns_card_le _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteOrderedSubsetSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem finiteOrderedSubset_sum (k : ℕ) (g : Finset I → ℝ) :
    (∑ a : Fin k → I, if StrictMono a then g (Finset.univ.image a) else 0) =
      ∑ S ∈ Finset.univ.powersetCard k, g S := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun a _ => Finset.univ.image a)
    (fun S hS => S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hm : StrictMono a := (Finset.mem_filter.mp ha).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_of_injective Finset.univ hm.injective⟩
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin _).strictMono⟩
  · intro a ha
    have hm : StrictMono a := (Finset.mem_filter.mp ha).2
    exact (Finset.orderEmbOfFin_unique _ (fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hm).symm
  · intro S hS
    exact Finset.image_orderEmbOfFin_univ S _
  · intro a _
    rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GeometricSpectralBudgets
noncomputable section
namespace OAI

section

namespace Erdos3

theorem geometric_tail_after_cutoff {ε P κ B : ℝ} {r : ℕ}
    (hε : 0 < ε) (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (hB0 : 0 ≤ B) (hB : B ≤ Real.exp P)
    (hr : CyclicCrootSisask.spectralIterations ε P ≤ r) :
    κ ^ r * B ≤ ε / 16 := by
  have hp : κ ^ r ≤ (1 / 2 : ℝ) ^ CyclicCrootSisask.spectralIterations ε P :=
    (pow_le_pow_left₀ hκ0 hκhalf r).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  exact (mul_le_mul hp hB hB0 (by positivity)).trans
    (CyclicCrootSisask.half_pow_spectralIterations_mul_exp_le hε)

theorem geometric_shell_after_cutoff {ε P κ B : ℝ} {i j b : ℕ}
    (hε : 0 < ε) (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (hB0 : 0 ≤ B) (hB : B ≤ Real.exp P) (hij : i ≤ j)
    (hb : j + CyclicCrootSisask.spectralIterations ε P ≤ b) :
    κ ^ (b - i) * B ≤ ε / 16 := by
  apply geometric_tail_after_cutoff hε hκ0 hκhalf hB0 hB
  omega

theorem inverse_power_low_level_bound {t κ A B L : ℝ} {d e : ℕ}
    (ht : 2 ≤ t) (hL : 0 ≤ L)
    (hAB : A ^ 2 * B ^ 2 ≤ L * t ^ d) (hκ : κ ≤ (t ^ (d + e))⁻¹) :
    κ * A ^ 2 * B ^ 2 ≤ (1 / 2 : ℝ) ^ e * L := by
  have ht0 : 0 < t := by linarith
  have hi : t⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) ht
  calc
    κ * A ^ 2 * B ^ 2 = κ * (A ^ 2 * B ^ 2) := by ring
    _ ≤ (t ^ (d + e))⁻¹ * (L * t ^ d) :=
      mul_le_mul hκ hAB (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    _ = L * ((t ^ d)⁻¹ * t ^ d) * (t ^ e)⁻¹ := by rw [pow_add, mul_inv_rev]; ring
    _ = L * (t⁻¹) ^ e := by rw [inv_mul_cancel₀ (pow_ne_zero _ ht0.ne'), mul_one, inv_pow]
    _ ≤ L * (1 / 2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) hi e) hL
    _ = (1 / 2 : ℝ) ^ e * L := mul_comm _ _

theorem low_level_after_power_cutoff {ε P t κ A B L : ℝ} {d e : ℕ}
    (hε : 0 < ε) (ht : 2 ≤ t) (hL0 : 0 ≤ L) (hL : L ≤ Real.exp P)
    (hAB : A ^ 2 * B ^ 2 ≤ L * t ^ d) (hκ : κ ≤ (t ^ (d + e))⁻¹)
    (he : CyclicCrootSisask.spectralIterations ε P ≤ e) :
    κ * A ^ 2 * B ^ 2 ≤ ε / 16 := by
  exact (inverse_power_low_level_bound ht hL0 hAB hκ).trans
    (geometric_tail_after_cutoff hε (by norm_num) (by norm_num) hL0 hL he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AffineDegreeChoice
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineRemovalDepth (T : ℝ) : ℕ := CyclicCrootSisask.spectralIterations 1 T

noncomputable def affineFinalDegree (j r : ℕ) (shell Q : ℝ) : ℕ :=
  j + max r (CyclicCrootSisask.spectralIterations shell Q)

theorem affineRemovalDepth_cutoff (T : ℝ) :
    2 ≤ Real.exp (-T) * (2 : ℝ) ^ (affineRemovalDepth T + 1) := by
  have h := CyclicCrootSisask.half_pow_spectralIterations_mul_exp_le (p := T) (by norm_num : (0 : ℝ) < 1)
  have hp : 0 < (2 : ℝ) ^ affineRemovalDepth T := by positivity
  have hm := mul_le_mul_of_nonneg_right h hp.le
  have he : ((1 / 2 : ℝ) ^ CyclicCrootSisask.spectralIterations 1 T * Real.exp T) *
      (2 : ℝ) ^ affineRemovalDepth T = Real.exp T := by
    unfold affineRemovalDepth
    rw [div_pow, one_pow]
    field_simp
  rw [he] at hm
  have hh := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-T)).le
  have hc : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add]; simp
  rw [hc] at hh
  rw [pow_succ]
  nlinarith

theorem affineRemovalDepth_le {T : ℝ} (hT : 0 ≤ T) :
    (affineRemovalDepth T : ℝ) ≤ CyclicCrootSisask.spectralIterationFactor 1 * (T + 1) :=
  CyclicCrootSisask.spectralIterations_le (by norm_num) le_rfl hT

theorem affineFinalDegree_bounds (j r : ℕ) (shell Q : ℝ) :
    j + r ≤ affineFinalDegree j r shell Q ∧
    j + CyclicCrootSisask.spectralIterations shell Q ≤ affineFinalDegree j r shell Q := by
  unfold affineFinalDegree
  omega

theorem affineFinalDegree_le (j r : ℕ) {shell Q : ℝ}
    (hshell : 0 < shell) (hshell1 : shell ≤ 1) (hQ : 0 ≤ Q) :
    (affineFinalDegree j r shell Q : ℝ) ≤ (j : ℝ) + r +
      CyclicCrootSisask.spectralIterationFactor shell * (Q + 1) := by
  have h := CyclicCrootSisask.spectralIterations_le hshell hshell1 hQ
  have hn : affineFinalDegree j r shell Q ≤ j + r + CyclicCrootSisask.spectralIterations shell Q := by
    unfold affineFinalDegree
    omega
  have hn' : (affineFinalDegree j r shell Q : ℝ) ≤ (j : ℝ) + r +
      (CyclicCrootSisask.spectralIterations shell Q : ℝ) := by exact_mod_cast hn
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UniformSumCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem uniform_complexMean_sum_elim
    {A B R : Type*} [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    (f : ((A ⊕ B) → R) → ℂ) :
    (uniform (A → R)).complexMean (fun a =>
      (uniform (B → R)).complexMean (fun b => f (Sum.elim a b))) =
      (uniform ((A ⊕ B) → R)).complexMean f := by
  simp only [uniform_complexMean]
  calc
    _ = 𝔼 p : (A → R) × (B → R), f (Sum.elim p.1 p.2) := by
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product' (Finset.univ : Finset (A → R))
          (Finset.univ : Finset (B → R)) (fun a b => f (Sum.elim a b))).symm
    _ = _ := by
      apply Fintype.expect_equiv (Equiv.sumPiEquivProdPi (fun _ : A ⊕ B => R)).symm
      intro p
      rfl

theorem uniform_complexMean_sum_elim_retained
    {A B R Ω : Type*} [Fintype A] [Fintype B] [Fintype R] [Nonempty R] [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (f : Ω → ((A ⊕ B) → R) → ℂ) :
    (uniform (A → R)).complexMean (fun a => p.complexMean (fun ω =>
      (uniform (B → R)).complexMean (fun b => f ω (Sum.elim a b)))) =
      p.complexMean (fun ω => (uniform ((A ⊕ B) → R)).complexMean (f ω)) := by
  calc
    _ = p.complexMean (fun ω => (uniform (A → R)).complexMean (fun a =>
        (uniform (B → R)).complexMean (fun b => f ω (Sum.elim a b)))) := by
      simp only [uniform_complexMean]
      exact (p.complexMean_average (fun a ω => 𝔼 b : B → R, f ω (Sum.elim a b))).symm
    _ = _ := by
      congr 1
      funext ω
      exact uniform_complexMean_sum_elim (f ω)

theorem uniform_complexMean_sum_elim_flip
    {A B R : Type*} [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    (f : ((A ⊕ B) → R) → ℂ) :
    (uniform (B → R)).complexMean (fun b =>
      (uniform (A → R)).complexMean (fun a => f (Sum.elim a b))) =
      (uniform ((A ⊕ B) → R)).complexMean f := by
  calc
    _ = (uniform (A → R)).complexMean (fun a =>
        (uniform (B → R)).complexMean (fun b => f (Sum.elim a b))) := by
      simp only [uniform_complexMean]
      exact Finset.expect_comm _ _ _
    _ = _ := uniform_complexMean_sum_elim f

theorem uniform_complexMean_sum_elim_retained_flip
    {A B R Ω : Type*} [Fintype A] [Fintype B] [Fintype R] [Nonempty R] [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (f : Ω → ((A ⊕ B) → R) → ℂ) :
    (uniform (B → R)).complexMean (fun b =>
      (uniform (A → R)).complexMean (fun a => p.complexMean (fun ω =>
        f ω (Sum.elim a b)))) =
      p.complexMean (fun ω => (uniform ((A ⊕ B) → R)).complexMean (f ω)) := by
  calc
    _ = p.complexMean (fun ω => (uniform (B → R)).complexMean (fun b =>
        (uniform (A → R)).complexMean (fun a => f ω (Sum.elim a b)))) := by
      simp only [uniform_complexMean]
      simp_rw [← p.complexMean_average]
    _ = _ := by
      congr 1
      funext ω
      exact uniform_complexMean_sum_elim_flip (f ω)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportCutoffSplit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_support_cutoff_split (I : Finset ι) (b : ℕ) (F : Finset ι → ℝ) :
    (∑ S ∈ lowDegreeCoordinateSets ι b, F S) =
      ∑ A ∈ I.powerset, ∑ B ∈ Iᶜ.powerset, if A.card + B.card ≤ b then F (A ∪ B) else 0 := by
  have he : lowDegreeCoordinateSets ι b = Finset.univ.powerset.filter (fun S => S.card ≤ b) := by
    ext S
    simp only [mem_lowDegreeCoordinateSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
  rw [he, Finset.sum_filter]
  have hu : (Finset.univ : Finset ι) = I ∪ Iᶜ := (Finset.union_compl I).symm
  rw [hu, disjoint_powerset_sum I Iᶜ disjoint_compl_right]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  have hd : Disjoint A B := disjoint_compl_right.mono
    (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)
  rw [Finset.card_union_of_disjoint hd]

theorem sum_cutoff_core_shell (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    (a v : Finset ι → ℝ) :
    (∑ A ∈ I.powerset, ∑ B ∈ Iᶜ.powerset, if A.card + B.card ≤ b then a A * v B else 0) =
      (∑ A ∈ I.powerset, a A) * (∑ B ∈ Iᶜ.powerset, if B.card ≤ b - I.card then v B else 0) +
      ∑ A ∈ I.powerset, a A *
        (∑ B ∈ Iᶜ.powerset, if b - I.card < B.card ∧ A.card + B.card ≤ b then v B else 0) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  have hAcard := Finset.card_le_card (Finset.mem_powerset.mp hA)
  by_cases hc : B.card ≤ b - I.card
  · have hab : A.card + B.card ≤ b := by omega
    have hn : ¬ b - I.card < B.card := by omega
    simp only [hc, hab, hn, false_and, ite_true, ite_false, mul_zero, add_zero]
  · have hgt : b - I.card < B.card := by omega
    by_cases hab : A.card + B.card ≤ b <;>
      simp only [hc, hgt, hab, true_and, ite_true, ite_false, mul_zero, zero_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteKernelSumBound
noncomputable section
namespace OAI

section

namespace Erdos3

variable {S I : Type*}

def kernelFiberEmbeddingEquiv (r : Setoid S) :
    {a : S → I // Setoid.ker a = r} ≃ (Quotient r ↪ I) where
  toFun a := ⟨Quotient.lift a.1 a.2.symm.le,
    (Setoid.lift_injective_iff_ker_eq_of_le a.2.symm.le).mpr a.2⟩
  invFun b := ⟨fun i => b (Quotient.mk'' i), by
    apply Setoid.ext
    intro i j
    change b (Quotient.mk'' i) = b (Quotient.mk'' j) ↔ r i j
    rw [b.injective.eq_iff, Quotient.eq]⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv b := by
    apply Function.Embedding.ext
    intro i
    induction i using Quotient.inductionOn with
    | h i => rfl

theorem kernelFiberEmbeddingEquiv_apply (r : Setoid S)
    (a : {a : S → I // Setoid.ker a = r}) (i : S) :
    kernelFiberEmbeddingEquiv r a (Quotient.mk'' i) = a.1 i := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
  [DecidableEq I] [DecidableEq (Setoid S)]

omit [DecidableEq I] in
theorem finiteKernelFiber_sum (r : Setoid S) [Fintype (Quotient r)]
    (G : (S → I) → ℝ) :
    (∑ a : {a : S → I // Setoid.ker a = r}, G a.1) =
      ∑ b : Quotient r ↪ I, G (fun i => b (Quotient.mk'' i)) := by
  exact Fintype.sum_equiv (kernelFiberEmbeddingEquiv r) _ _ (fun _ => rfl)

omit [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem finiteKernel_sum_grouped (T : Finset (S → I)) (G : (S → I) → ℝ) :
    (∑ a ∈ T, G a) = ∑ r ∈ T.image Setoid.ker, ∑ a ∈ T.filter (fun a => Setoid.ker a = r), G a := by
  exact (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩) G).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
  [DecidableEq I] [DecidableEq (Setoid S)]

omit [DecidableEq I] in
theorem finiteKernel_filter_sum_le (T : Finset (S → I)) (G : (S → I) → ℝ)
    (hG : ∀ a, 0 ≤ G a) (r : Setoid S) :
    (∑ a ∈ T.filter (fun a => Setoid.ker a = r), G a) ≤
      ∑ a : {a : S → I // Setoid.ker a = r}, G a.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun a : S → I => Setoid.ker a = r))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) G]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.subset_univ T))
  intro a _ _
  exact hG a

omit [DecidableEq I] in
theorem finiteKernel_sum_bound (T : Finset (S → I)) (G : (S → I) → ℝ)
    (hG : ∀ a, 0 ≤ G a) (B : ℝ) (hB : 0 ≤ B)
    (hpattern : ∀ r ∈ T.image Setoid.ker,
      (∑ a : {a : S → I // Setoid.ker a = r}, G a.1) ≤ B) :
    (∑ a ∈ T, G a) ≤ (Fintype.card S ^ Fintype.card S : ℕ) * B := by
  rw [finiteKernel_sum_grouped]
  calc
    _ ≤ ∑ r ∈ T.image Setoid.ker, B := by
      apply Finset.sum_le_sum
      intro r hr
      exact (finiteKernel_filter_sum_le T G hG r).trans (hpattern r hr)
    _ = ((T.image Setoid.ker).card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card S ^ Fintype.card S : ℕ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast finiteEqualityPatterns_card_le_card (T.image Setoid.ker)) hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedCoreBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem retained_core_allowance_spec {ε : ℝ} (hε : 0 < ε) :
    0 < ε / (2 + ε) ∧ ε / (2 + ε) ≤ 1 ∧ (ε / (2 + ε)) * (2 + ε) ≤ ε := by
  have hd : 0 < 2 + ε := by linarith
  refine ⟨div_pos hε hd, (div_le_one hd).mpr (by linarith), ?_⟩
  exact le_of_eq (div_mul_cancel₀ ε hd.ne')

theorem normalized_core_error_budget {ξ P κ A B M N : ℝ} {r : ℕ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M * N ≤ Real.exp P)
    (hr : CyclicCrootSisask.spectralIterations ξ P ≤ r)
    (hlow : κ * A ^ 2 * B ^ 2 ≤ ξ / 16) :
    κ * A ^ 2 * B ^ 2 ≤ 1 / 2 ∧
      4 * (2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N) ≤ ξ := by
  have ht := geometric_tail_after_cutoff hξ hκ0 hκhalf (mul_nonneg hM hN) hMN hr
  rw [← mul_assoc] at ht
  constructor <;> nlinarith

theorem normalized_core_error_of_power_cutoff {ξ P Q t κ A B L M N : ℝ} {d e r : ℕ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (ht : 2 ≤ t) (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M * N ≤ Real.exp P)
    (hr : CyclicCrootSisask.spectralIterations ξ P ≤ r)
    (hL0 : 0 ≤ L) (hL : L ≤ Real.exp Q) (hAB : A ^ 2 * B ^ 2 ≤ L * t ^ d)
    (hκ : κ ≤ (t ^ (d + e))⁻¹) (he : CyclicCrootSisask.spectralIterations ξ Q ≤ e) :
    κ * A ^ 2 * B ^ 2 ≤ 1 / 2 ∧
      4 * (2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N) ≤ ξ := by
  exact normalized_core_error_budget hξ hξ1 hκ0 hκhalf hM hN hMN hr
    (low_level_after_power_cutoff hξ ht hL0 hL hAB hκ he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffinePrimitiveLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineComparisonTail (ε L T : ℝ) : ℕ :=
  CyclicCrootSisask.spectralIterations (ε / (2 + ε)) (L + 2 * T + 4)

noncomputable def affineComparisonScale (ε L T C : ℝ) : ℝ :=
  L + T + 2 + (affineRemovalDepth T + affineComparisonTail ε L T : ℕ) + C

noncomputable def affineComparisonMoment (P : ℝ) : ℕ :=
  2 * (Nat.floor (P / 2) + 1)

theorem affineComparisonScale_bounds {ε L T C : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 ≤ affineComparisonScale ε L T C ∧
    L + T + 2 ≤ affineComparisonScale ε L T C ∧
    ((affineRemovalDepth T + affineComparisonTail ε L T : ℕ) : ℝ) ≤ affineComparisonScale ε L T C ∧
    C ≤ affineComparisonScale ε L T C := by
  have hn : (0 : ℝ) ≤ (affineRemovalDepth T + affineComparisonTail ε L T : ℕ) := Nat.cast_nonneg _
  unfold affineComparisonScale
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> linarith

theorem affineComparisonScale_count {ι : Type*} [Fintype ι] {ε L T C : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp C) :
    (Fintype.card ι : ℝ) ≤ Real.exp (affineComparisonScale ε L T C) :=
  hcount.trans (Real.exp_le_exp.mpr (affineComparisonScale_bounds (ε := ε) hL hT hC).2.2.2)

theorem affineComparisonMoment_bounds {P : ℝ} (hP : 0 ≤ P) :
    2 ≤ affineComparisonMoment P ∧ Even (affineComparisonMoment P) ∧
    P ≤ (affineComparisonMoment P : ℝ) ∧ (affineComparisonMoment P : ℝ) ≤ P + 2 := by
  unfold affineComparisonMoment
  refine ⟨by omega, even_two_mul _, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one (P / 2)
    push_cast
    linarith
  · have h := Nat.floor_le (by positivity : 0 ≤ P / 2)
    push_cast
    linarith

end Erdos3

end

section

namespace Erdos3

noncomputable def affinePrimitiveLogBudget (P : ℝ) : ℝ := 16 * (P + 3)

theorem affinePrimitiveLogBudget_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ affinePrimitiveLogBudget P := by unfold affinePrimitiveLogBudget; positivity

theorem affineRemovalDepth_le_logBudget {T P : ℝ} (hT : 0 ≤ T) (hTP : T ≤ P) :
    (affineRemovalDepth T : ℝ) ≤ 2 * P + 10 := by
  have h := CyclicCrootSisask.spectralIterations_le_logBudget (epsilon := 1) (A := 0)
    (by norm_num) hT le_rfl (by simp)
  change (affineRemovalDepth T : ℝ) ≤ _ at h
  linarith

theorem affineComparisonTail_le_logBudget {epsilon L T P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hLP : L ≤ P) (hTP : T ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) :
    (affineComparisonTail epsilon L T : ℝ) ≤ 8 * P + 22 := by
  have h := CyclicCrootSisask.spectralIterations_le_logBudget
    (epsilon := epsilon / (2 + epsilon)) (p := L + 2 * T + 4) (A := P + 2)
    (by positivity) (by positivity) (by positivity)
    (affineAllowance_inverse_le_exp hepsilon hepsilon1 hinverse)
  change (affineComparisonTail epsilon L T : ℝ) ≤ _ at h
  linarith

theorem affineComparisonPrimitive_bounds {epsilon L T C P : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hLP : L ≤ P) (hTP : T ≤ P) (hCP : C ≤ P)
    (hinverse : epsilon⁻¹ ≤ Real.exp P) :
    ((affineRemovalDepth T + affineComparisonTail epsilon L T : ℕ) : ℝ) ≤ affinePrimitiveLogBudget P ∧
      affineComparisonScale epsilon L T C ≤ affinePrimitiveLogBudget P ∧
      (affineComparisonMoment (affineComparisonScale epsilon L T C) : ℝ) ≤ affinePrimitiveLogBudget P + 2 := by
  have hj := affineRemovalDepth_le_logBudget hT hTP
  have ht := affineComparisonTail_le_logBudget hepsilon hepsilon1 hP hL hT hLP hTP hinverse
  have hsum : ((affineRemovalDepth T + affineComparisonTail epsilon L T : ℕ) : ℝ) ≤
      10 * P + 32 := by push_cast; linarith
  have hs : affineComparisonScale epsilon L T C ≤ affinePrimitiveLogBudget P := by
    unfold affineComparisonScale affinePrimitiveLogBudget
    linarith
  refine ⟨?_, hs, ?_⟩
  · unfold affinePrimitiveLogBudget
    linarith
  · have hm := (affineComparisonMoment_bounds (affineComparisonScale_bounds (ε := epsilon) hL hT hC).1).2.2.2
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteNoSingletonRows
noncomputable section
namespace OAI

section

namespace Erdos3

variable {J K I : Type*} [Fintype J] [Fintype K] [DecidableEq I]

theorem finiteRows_two_le_of_no_singletons (a : (J × K) → I)
    (h : ∀ i, (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card ≠ 1) (s : J × K) :
    2 ≤ (Finset.univ.filter (fun j => ∃ l, a (j, l) = a s)).card := by
  have hp : 0 < (Finset.univ.filter (fun j => ∃ l, a (j, l) = a s)).card := by
    apply Finset.card_pos.mpr
    exact ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s.2, rfl⟩⟩⟩
  have hn := h (a s)
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ApproxMomentEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

def approxMomentEnvelope (N r : ℕ) (M : ℝ) : ℝ :=
  (2 : ℝ) ^ (r + 1) * (2 + (N : ℝ)) ^ r * (2 + M)

theorem approxMomentEnvelope_one_le (N r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    1 ≤ approxMomentEnvelope N r M := by
  unfold approxMomentEnvelope
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith))
  · linarith

theorem approxMomentEnvelope_mono (N : ℕ) {s r : ℕ} (hsr : s ≤ r) {M : ℝ} (hM : 0 ≤ M) :
    approxMomentEnvelope N s M ≤ approxMomentEnvelope N r M := by
  unfold approxMomentEnvelope
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hsr 1))
    (pow_le_pow_right₀ (by have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) hsr) (by positivity) (by positivity)

theorem approxMomentEnvelope_bounds_term (N k : ℕ) {M eta : ℝ} (hM : 0 ≤ M) (heta : eta ≤ 1) :
    (2 : ℝ) ^ k * (N : ℝ) ^ k * M * (1 + eta) ≤ approxMomentEnvelope N k M := by
  calc
    _ ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k * M * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (2 : ℝ) ^ k * (2 + (N : ℝ)) ^ k * (2 + M) * 2 := by gcongr <;> linarith
    _ = approxMomentEnvelope N k M := by unfold approxMomentEnvelope; rw [pow_succ]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ApproxMomentCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

theorem approx_section_cutoff {a j r q : ℕ} (haj : a ≤ j) (hjr : j ≤ r) :
    (r - j) * (q + 1) ≤ r * (q + 1) - a := by
  apply Nat.le_sub_of_add_le
  have hmul : a ≤ j * (q + 1) := by nlinarith
  calc
    (r - j) * (q + 1) + a ≤ (r - j) * (q + 1) + j * (q + 1) := Nat.add_le_add_left hmul _
    _ = r * (q + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hjr]

theorem approx_moment_cutoff {k r q : ℕ} (hkr : k ≤ r) : q * k ≤ r * (q + 1) := by
  have h := Nat.mul_le_mul_left q hkr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ANOVABootstrapInequality
noncomputable section
namespace OAI

section

namespace Erdos3

theorem anova_bootstrap_le {U D E : ℝ} (_hU : 0 ≤ U) (hD : 0 ≤ D) (hE : E ≤ D)
    (h : U ^ 2 ≤ D * max U E) : U ≤ D := by
  by_cases hUE : U ≤ E
  · rw [max_eq_right hUE] at h
    have hm := mul_le_mul_of_nonneg_left hE hD
    nlinarith
  · rw [max_eq_left (le_of_not_ge hUE)] at h
    nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ApproxANOVAMomentScale
noncomputable section
namespace OAI

section

namespace Erdos3

theorem anova_moment_coefficient {k : ℕ} (hk : 0 < k) {n R : ℝ}
    (hn : 0 ≤ n) (h : 4 * n ≤ R ^ 2) :
    Real.exp 1 * n ^ k ≤ R ^ (2 * k) := by
  have he : Real.exp 1 ≤ (4 : ℝ) := Real.exp_one_lt_three.le.trans (by norm_num)
  have hpow : (4 : ℝ) ≤ 4 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
  calc
    Real.exp 1 * n ^ k ≤ 4 ^ k * n ^ k :=
      mul_le_mul_of_nonneg_right (he.trans hpow) (pow_nonneg hn _)
    _ = (4 * n) ^ k := (mul_pow _ _ _).symm
    _ ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (mul_nonneg (by norm_num) hn) h k
    _ = R ^ (2 * k) := (pow_mul _ _ _).symm

theorem anova_moment_scale {K p : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ p)
    {q k : ℕ} (hk : 0 < k) (hkP : (k : ℝ) ≤ p) (hqP : (q : ℝ) ≤ p + 2) :
    Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k ≤ (4 * (1 + K) * (p + 2)) ^ (2 * k) := by
  apply anova_moment_coefficient hk (by positivity)
  have hprod : ((q * k : ℕ) : ℝ) ≤ (p + 2) ^ 2 := by
    rw [Nat.cast_mul]
    have h := mul_le_mul hqP (show (k : ℝ) ≤ p + 2 by linarith)
      (by positivity : 0 ≤ (k : ℝ)) (by linarith : 0 ≤ p + 2)
    nlinarith
  have hR : 2 * (p + 2) ≤ 4 * (1 + K) * (p + 2) := by nlinarith
  nlinarith [sq_nonneg (4 * (1 + K) * (p + 2) - 2 * (p + 2))]

end Erdos3

end

section

namespace Erdos3

theorem approx_anova_moment_scale {K p : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ p)
    {q k : ℕ} (hk : 0 < k) (hkP : (k : ℝ) ≤ p) (hqP : (q : ℝ) ≤ p + 2) :
    2 * Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k ≤ (8 * (1 + K) * (p + 2)) ^ (2 * k) := by
  let D := 4 * (1 + K) * (p + 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htwo : (2 : ℝ) ≤ 2 ^ (2 * k) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * k)
  calc
    _ = 2 * (Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k) := by ring
    _ ≤ 2 * D ^ (2 * k) := mul_le_mul_of_nonneg_left (anova_moment_scale hK hp hk hkP hqP) (by norm_num)
    _ ≤ 2 ^ (2 * k) * D ^ (2 * k) := mul_le_mul_of_nonneg_right htwo (pow_nonneg hD _)
    _ = (2 * D) ^ (2 * k) := (mul_pow _ _ _).symm
    _ = _ := by congr 1; dsimp [D]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ApproxMomentBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem approxMomentBudget_eta_le_half (N r q : ℕ) {M eta : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hbudget : eta * approxMomentEnvelope N r M ^ q ≤ 1 / 2) : eta ≤ 1 / 2 := by
  have hpow : 1 ≤ approxMomentEnvelope N r M ^ q := one_le_pow₀ (approxMomentEnvelope_one_le N r hM)
  have h : eta ≤ eta * approxMomentEnvelope N r M ^ q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow heta
  exact h.trans hbudget

theorem approxMomentBudget_mono (N q : ℕ) {s r : ℕ} (hsr : s ≤ r) {M eta : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hbudget : eta * approxMomentEnvelope N r M ^ q ≤ 1 / 2) :
    eta * approxMomentEnvelope N s M ^ q ≤ 1 / 2 := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (approxMomentEnvelope_one_le N s hM))
    (approxMomentEnvelope_mono N hsr hM) q) heta).trans hbudget

theorem approxMomentBudget_error_le_one (N q : ℕ) {k r : ℕ} (hkr : k ≤ r) {M eta : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hbudget : eta * approxMomentEnvelope N r M ^ q ≤ 1 / 2) :
    eta * ((2 : ℝ) ^ k * (N : ℝ) ^ k * M * (1 + eta)) ^ q ≤ 1 := by
  have he := approxMomentBudget_eta_le_half N r q hM heta hbudget
  have hterm := (approxMomentEnvelope_bounds_term N k hM (by linarith : eta ≤ 1)).trans
    (approxMomentEnvelope_mono N hkr hM)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hterm q) heta).trans
    (hbudget.trans (by norm_num))

theorem approxMomentBudget_of_small (N r q : ℕ) {M eta : ℝ} (hM : 0 ≤ M)
    (hsmall : eta ≤ (1 / 2) * (approxMomentEnvelope N r M ^ q)⁻¹) :
    eta * approxMomentEnvelope N r M ^ q ≤ 1 / 2 := by
  have hp : 0 < approxMomentEnvelope N r M := lt_of_lt_of_le zero_lt_one (approxMomentEnvelope_one_le N r hM)
  have h := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hp.le q)
  simpa only [mul_assoc, inv_mul_cancel₀ (pow_pos hp q).ne', mul_one] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.DependentShellBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem list_dependent_shell_sum_le {α : Type*} (xs : List α)
    (β : α → Type*) [∀ x, Fintype (β x)] (size : α → ℕ)
    (E B : ∀ x, β x → ℝ) {κ : ℝ} {j b : ℕ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsize : ∀ x ∈ xs, size x ≤ j) (hB : ∀ x ∈ xs, ∀ y, 0 ≤ B x y)
    (hE : ∀ x ∈ xs, ∀ y, E x y ≤ κ ^ (b - size x) * B x y) :
    (xs.map (fun x => ∑ y, E x y)).sum ≤
      κ ^ (b - j) * (xs.map (fun x => ∑ y, B x y)).sum := by
  have h := list_weighted_error_sum xs (fun x => ∑ y, E x y)
    (fun x => ∑ y, B x y) (fun _ => 0) (κ ^ (b - j)) (by
      intro x hx
      have hp : κ ^ (b - size x) ≤ κ ^ (b - j) :=
        pow_le_pow_of_le_one hκ0 hκ1 (by have := hsize x hx; omega)
      have hs : (∑ y, E x y) ≤ ∑ y, κ ^ (b - j) * B x y :=
        Finset.sum_le_sum (fun y _ => (hE x hx y).trans
          (mul_le_mul_of_nonneg_right hp (hB x hx y)))
      simpa only [← Finset.mul_sum, add_zero] using hs)
  simpa using h

theorem list_dependent_shell_sum_after_cutoff {α : Type*} (xs : List α)
    (β : α → Type*) [∀ x, Fintype (β x)] (size : α → ℕ)
    (E B : ∀ x, β x → ℝ) {ε P κ : ℝ} {j b : ℕ}
    (hε : 0 < ε) (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (hsize : ∀ x ∈ xs, size x ≤ j) (hB : ∀ x ∈ xs, ∀ y, 0 ≤ B x y)
    (hE : ∀ x ∈ xs, ∀ y, E x y ≤ κ ^ (b - size x) * B x y)
    (hbudget : (xs.map (fun x => ∑ y, B x y)).sum ≤ Real.exp P)
    (hb : j + CyclicCrootSisask.spectralIterations ε P ≤ b) :
    (xs.map (fun x => ∑ y, E x y)).sum ≤ ε / 16 := by
  have hs := list_dependent_shell_sum_le xs β size E B hκ0 (by linarith) hsize hB hE
  exact (hs.trans (mul_le_mul_of_nonneg_left hbudget (pow_nonneg hκ0 _))).trans
    (geometric_shell_after_cutoff hε hκ0 hκhalf (Real.exp_pos P).le le_rfl le_rfl hb)

theorem list_dependent_uniform_sum_le {α : Type*} (xs : List α)
    (β : α → Type*) [∀ x, Fintype (β x)] (B : ∀ x, β x → ℝ) {R : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hcard : ∀ x ∈ xs, Fintype.card (β x) ≤ N)
    (hB : ∀ x ∈ xs, ∀ y, B x y ≤ R) :
    (xs.map (fun x => ∑ y, B x y)).sum ≤ (xs.length : ℝ) * N * R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (∑ y, B x y) ≤ (N : ℝ) * R := by
      calc
        _ ≤ ∑ _y : β x, R := Finset.sum_le_sum (fun y _ => hB x (by simp) y)
        _ = (Fintype.card (β x) : ℝ) * R := by simp
        _ ≤ (N : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x (by simp)) hR
    have ht := ih (fun y hy => hcard y (by simp [hy])) (fun y hy => hB y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedCanonicalGeometryBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedCanonicalGeometry_budget (A C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {P : ℝ}, 0 ≤ P →
      let Q := P + (2 * P + A) ^ A + 2
      0 ≤ Q ∧ P ≤ Q ∧ (P + P + A) ^ A ≤ Q ∧
        (Q + C) ^ C ≤ (P + D) ^ D := by
  let X : Polynomial ℕ := Polynomial.X
  let q := X + (2 * X + Polynomial.C A) ^ A + 2
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_eval_budget ((q + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro P hP Q
  have hpow : 0 ≤ (2 * P + A) ^ A := by positivity
  refine ⟨by dsimp only [Q]; positivity, ?_, ?_, ?_⟩
  · dsimp only [Q]
    linarith only [hpow]
  · have heq : P + P + A = 2 * P + A := by ring
    rw [heq]
    dsimp only [Q]
    linarith only [hP]
  · simpa [q, X, Q, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.InitialConditioningBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem initial_conditioning_prefactor_le_exp {sourceRatio siteRatio V W : ℝ} (n : ℕ)
    (hs0 : 0 ≤ sourceRatio) (ht0 : 0 ≤ siteRatio)
    (hs : sourceRatio ≤ Real.exp ((n : ℝ) * V))
    (ht : siteRatio ≤ Real.exp ((n : ℝ) * W)) :
    9 * sourceRatio * siteRatio * (2 : ℝ) ^ n ≤ Real.exp ((n : ℝ) * (V + W + 1) + 4) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) htwo n
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have h9 : (9 : ℝ) ≤ Real.exp 4 := by
    calc
      9 ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) htwo 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp 4 * Real.exp ((n : ℝ) * V) * Real.exp ((n : ℝ) * W) * Real.exp (n : ℝ) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem initial_conditioning_error_small {sourceRatio siteRatio V W κ shell : ℝ} (n B : ℕ)
    (hs0 : 0 ≤ sourceRatio) (ht0 : 0 ≤ siteRatio)
    (hs : sourceRatio ≤ Real.exp ((n : ℝ) * V))
    (ht : siteRatio ≤ Real.exp ((n : ℝ) * W))
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hshell : 0 < shell)
    (hB : n + CyclicCrootSisask.spectralIterations shell ((n : ℝ) * (V + W + 1) + 4) ≤ B) :
    (2 : ℝ) ^ n * (κ ^ (B - n) * (sourceRatio * 3) * (siteRatio * 3)) ≤ shell / 16 := by
  have h := geometric_tail_after_cutoff hshell hκ0 hκhalf
    (by positivity : 0 ≤ 9 * sourceRatio * siteRatio * (2 : ℝ) ^ n)
    (initial_conditioning_prefactor_le_exp n hs0 ht0 hs ht)
    (show CyclicCrootSisask.spectralIterations shell ((n : ℝ) * (V + W + 1) + 4) ≤ B - n by omega)
  calc
    _ = κ ^ (B - n) * (9 * sourceRatio * siteRatio * (2 : ℝ) ^ n) := by ring
    _ ≤ shell / 16 := h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedMarkedCoveredLowerDiagramBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_allocatedMarkedCoveredLowerDiagramBudget (A B T : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 1 ≤ p →
      let nativeCost := (p + A) ^ A
      let inputCost := p + nativeCost
      let recoveryCost := (inputCost + B) ^ B
      let lowerInput := inputCost + recoveryCost
      let finalLower := (lowerInput + T) ^ T
      1 ≤ inputCost ∧ p ≤ inputCost ∧ nativeCost ≤ inputCost ∧
        inputCost ≤ lowerInput ∧ recoveryCost ≤ lowerInput ∧
        lowerInput ≤ (p + C) ^ C ∧ finalLower ≤ (p + C) ^ C := by
  let N : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  let I : Polynomial ℕ := Polynomial.X + N
  let R : Polynomial ℕ := (I + Polynomial.C B) ^ B
  let U : Polynomial ℕ := I + R
  let F : Polynomial ℕ := (U + Polynomial.C T) ^ T
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + F)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  let nativeCost := (p + A) ^ A
  let inputCost := p + nativeCost
  let recoveryCost := (inputCost + B) ^ B
  let lowerInput := inputCost + recoveryCost
  let finalLower := (lowerInput + T) ^ T
  have hnative : 0 ≤ nativeCost := by dsimp [nativeCost]; positivity
  have hinput : 0 ≤ inputCost := add_nonneg hp0 hnative
  have hrecovery : 0 ≤ recoveryCost := by dsimp [recoveryCost]; positivity
  have hlower : 0 ≤ lowerInput := add_nonneg hinput hrecovery
  have hfinal : 0 ≤ finalLower := by dsimp [finalLower]; positivity
  have hsum : lowerInput + finalLower ≤ (p + C) ^ C := by
    simpa only [N, I, R, U, F, nativeCost, inputCost, recoveryCost, lowerInput, finalLower,
      Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Nat.coe_castRingHom] using hbudget p hp0
  exact ⟨hp.trans (le_add_of_nonneg_right hnative), le_add_of_nonneg_right hnative,
    le_add_of_nonneg_left hp0, le_add_of_nonneg_right hrecovery,
    le_add_of_nonneg_left hinput, (le_add_of_nonneg_right hfinal).trans hsum,
    (le_add_of_nonneg_left hlower).trans hsum⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InitialShellFiniteSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem initial_conditioning_shell_sum_small {ι : Type*} (U : Finset ι)
    (n : ι → ℕ) (sourceRatio siteRatio error : ι → ℝ) (A B : ℕ)
    {V W countLog κ shell : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hn : ∀ i ∈ U, n i ≤ A)
    (hs0 : ∀ i ∈ U, 0 ≤ sourceRatio i) (ht0 : ∀ i ∈ U, 0 ≤ siteRatio i)
    (hs : ∀ i ∈ U, sourceRatio i ≤ Real.exp ((n i : ℝ) * V))
    (ht : ∀ i ∈ U, siteRatio i ≤ Real.exp ((n i : ℝ) * W))
    (herror : ∀ i ∈ U, |error i| ≤
      (2 : ℝ) ^ n i * (κ ^ (B - n i) * (sourceRatio i * 3) * (siteRatio i * 3)))
    (hcount : (U.card : ℝ) ≤ Real.exp countLog)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hshell : 0 < shell)
    (hB : A + CyclicCrootSisask.spectralIterations shell
      ((A : ℝ) * (V + W + 1) + 4 + countLog) ≤ B) :
    (∑ i ∈ U, |error i|) ≤ shell / 16 := by
  let P := (A : ℝ) * (V + W + 1) + 4
  have hterm (i : ι) (hi : i ∈ U) : |error i| ≤ κ ^ (B - A) * Real.exp P := by
    have hpref := initial_conditioning_prefactor_le_exp (n i) (hs0 i hi) (ht0 i hi) (hs i hi) (ht i hi)
    have hn' : (n i : ℝ) ≤ A := by exact_mod_cast hn i hi
    have hp : Real.exp ((n i : ℝ) * (V + W + 1) + 4) ≤ Real.exp P := by
      apply Real.exp_le_exp.mpr
      dsimp only [P]
      gcongr
    have hpow : κ ^ (B - n i) ≤ κ ^ (B - A) :=
      pow_le_pow_of_le_one hκ0 (by linarith) (by have hni := hn i hi; omega)
    calc
      |error i| ≤ (2 : ℝ) ^ n i * (κ ^ (B - n i) * (sourceRatio i * 3) * (siteRatio i * 3)) := herror i hi
      _ = κ ^ (B - n i) * (9 * sourceRatio i * siteRatio i * (2 : ℝ) ^ n i) := by ring
      _ ≤ κ ^ (B - A) * Real.exp P :=
        mul_le_mul hpow (hpref.trans hp)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hs0 i hi)) (ht0 i hi)) (by positivity))
          (pow_nonneg hκ0 _)
  have hsum : (∑ i ∈ U, |error i|) ≤ κ ^ (B - A) * ((U.card : ℝ) * Real.exp P) := by
    calc
      _ ≤ ∑ _i ∈ U, κ ^ (B - A) * Real.exp P := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hpref : (U.card : ℝ) * Real.exp P ≤ Real.exp (P + countLog) := by
    calc
      _ ≤ Real.exp countLog * Real.exp P := mul_le_mul_of_nonneg_right hcount (Real.exp_pos P).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  apply hsum.trans
  apply geometric_tail_after_cutoff hshell hκ0 hκhalf (by positivity) hpref
  dsimp only [P]
  omega

end Erdos3

end

end OAI
end

