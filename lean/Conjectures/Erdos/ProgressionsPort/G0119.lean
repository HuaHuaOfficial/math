import Conjectures.Erdos.ProgressionsPort.G0116
import Conjectures.Erdos.ProgressionsPort.G0117

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.NativeMixedFourierProfiles
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def cyclicRealLinearPhase {N : ℕ} (β : ℝ) (n : ZMod N) : ℂ :=
  CircleFourier.character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle)

@[simp] theorem norm_cyclicRealLinearPhase {N : ℕ} (β : ℝ) (n : ZMod N) :
    ‖cyclicRealLinearPhase β n‖ = 1 := CircleFourier.norm_character _

theorem cyclicRealLinearPhase_unit_shift_error {N : ℕ} [NeZero N] (β : ℝ) :
    (𝔼 n : ZMod N, ‖cyclicRealLinearPhase β (n + 1) -
      CircleFourier.character (β : CircleFourier.Circle) * cyclicRealLinearPhase β n‖) ≤ 2 / N := by
  classical
  let b : ZMod N := ((N - 1 : ℕ) : ZMod N)
  have hpoint (n : ZMod N) :
      ‖cyclicRealLinearPhase β (n + 1) -
        CircleFourier.character (β : CircleFourier.Circle) * cyclicRealLinearPhase β n‖ ≤
        if n = b then 2 else 0 := by
    by_cases hn : n = b
    · rw [ite_eq_left hn]
      calc
        _ ≤ ‖cyclicRealLinearPhase β (n + 1)‖ +
            ‖CircleFourier.character (β : CircleFourier.Circle) * cyclicRealLinearPhase β n‖ := norm_sub_le _ _
        _ = 2 := by simp only [norm_mul, norm_cyclicRealLinearPhase, CircleFourier.norm_character]; norm_num
    · rw [ite_eq_right hn]
      have hnlt : n.val + 1 < N := by
        have hv := n.val_lt
        by_contra h
        have he : n.val = N - 1 := by omega
        apply hn
        rw [← ZMod.natCast_zmod_val n, he]
      have hval : (n + 1).val = n.val + 1 := by
        have he : n + 1 = ((n.val + 1 : ℕ) : ZMod N) := by simp
        rw [he, ZMod.val_natCast_of_lt hnlt]
      have heq : cyclicRealLinearPhase β (n + 1) =
          CircleFourier.character (β : CircleFourier.Circle) * cyclicRealLinearPhase β n := by
        simp only [cyclicRealLinearPhase, hval, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul, AddCircle.coe_add, CircleFourier.character_add]
        ring
      rw [heq, sub_self, norm_zero]
  calc
    _ ≤ 𝔼 n : ZMod N, if n = b then (2 : ℝ) else 0 :=
      Finset.expect_le_expect (fun n _ => hpoint n)
    _ = 2 / N := by rw [Fintype.expect_eq_sum_div_card]; simp

theorem mean_twisted_nat_translate_error {N : ℕ} [NeZero N]
    (q : ZMod N → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) {ε : ℝ}
    (hstep : (𝔼 n : ZMod N, ‖q (n + 1) - ζ * q n‖) ≤ ε) (m : ℕ) :
    (𝔼 n : ZMod N, ‖q (n + m) - ζ ^ m * q n‖) ≤ (m : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpoint (n : ZMod N) :
        ‖q (n + (m + 1 : ℕ)) - ζ ^ (m + 1) * q n‖ ≤
          ‖q ((n + m) + 1) - ζ * q (n + m)‖ + ‖q (n + m) - ζ ^ m * q n‖ := by
      calc
        _ = ‖(q ((n + m) + 1) - ζ * q (n + m)) +
            ζ * (q (n + m) - ζ ^ m * q n)‖ := by
          simp only [Nat.cast_add, Nat.cast_one, add_assoc, pow_succ]
          congr 1
          ring
        _ ≤ ‖q ((n + m) + 1) - ζ * q (n + m)‖ +
            ‖ζ * (q (n + m) - ζ ^ m * q n)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hζ)
    have hshift : (𝔼 n : ZMod N, ‖q ((n + m) + 1) - ζ * q (n + m)‖) =
        𝔼 n : ZMod N, ‖q (n + 1) - ζ * q n‖ := by
      exact Fintype.expect_equiv (Equiv.addRight (m : ZMod N)) _ _ (fun _ => rfl)
    calc
      _ ≤ (𝔼 n : ZMod N, ‖q ((n + m) + 1) - ζ * q (n + m)‖) +
          (𝔼 n : ZMod N, ‖q (n + m) - ζ ^ m * q n‖) := by
        rw [← Finset.expect_add_distrib]
        exact Finset.expect_le_expect (fun n _ => hpoint n)
      _ ≤ ε + (m : ℝ) * ε := by rw [hshift]; exact add_le_add hstep ih
      _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring

theorem exists_fourier_of_twisted_unit_shift {N : ℕ} [NeZero N]
    (q f : ZMod N → ℂ) (ζ : ℂ) (hq : ∀ n, ‖q n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hζ : ‖ζ‖ = 1) (hstep : (𝔼 n : ZMod N, ‖q (n + 1) - ζ * q n‖) ≤ 2 / N)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hcorr : ρ ≤ ‖𝔼 n, f n * star (q n)‖) :
    ∃ χ : AddChar (ZMod N) ℂ, ρ ^ 2 / 16 ≤ ‖finiteFourierCoeff f χ‖ := by
  let C (h : ZMod N) := 𝔼 n : ZMod N, q n * star (f (n + h))
  let c := 𝔼 n : ZMod N, q n * star (f n)
  have hc : ρ ≤ ‖c‖ := by
    have heq : c = star (𝔼 n : ZMod N, f n * star (q n)) := by
      rw [← expect_star]
      apply Finset.expect_congr rfl
      intro n _
      simp only [star_mul, star_star]
    rw [heq, norm_star]
    exact hcorr
  have hrow (m : ℕ) : ρ - (m : ℝ) * (2 / N) ≤ ‖C (m : ZMod N)‖ := by
    have hshift : c = 𝔼 n : ZMod N, q (n + m) * star (f (n + m)) :=
      (Fintype.expect_equiv (Equiv.addRight (m : ZMod N)) _ _ (fun _ => rfl)).symm
    have hmul : ζ ^ m * C (m : ZMod N) =
        𝔼 n : ZMod N, (ζ ^ m * q n) * star (f (n + m)) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      ring
    have herr : ‖c - ζ ^ m * C (m : ZMod N)‖ ≤ (m : ℝ) * (2 / N) := by
      rw [hshift, hmul, ← Finset.expect_sub_distrib]
      apply (RCLike.norm_expect_le (K := ℂ)).trans
      apply le_trans _ (mean_twisted_nat_translate_error q ζ hζ.le hstep m)
      apply Finset.expect_le_expect
      intro n _
      rw [← sub_mul, norm_mul, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf _)
    have hnorm : ‖ζ ^ m * C (m : ZMod N)‖ = ‖C (m : ZMod N)‖ := by
      rw [norm_mul, norm_pow, hζ, one_pow, one_mul]
    have htriangle : ‖c‖ ≤ ‖c - ζ ^ m * C (m : ZMod N)‖ + ‖C (m : ZMod N)‖ := by
      rw [← hnorm]
      exact norm_le_norm_sub_add _ _
    linarith
  let δ := ρ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨K, hK, hKN, hsmall, hratio⟩ := exists_smoothing_scale (NeZero.pos N) hδ hδ1
  let H := cyclicInterval (0 : ZMod N) K
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hdense : (ρ / 8) * Fintype.card (ZMod N) ≤ (H.card : ℝ) := by
    have hh := (div_le_div_iff₀ hKpos hδ).mp hratio
    dsimp only [δ] at hh
    rw [show H.card = K from cyclicInterval_card 0 hKN, ZMod.card]
    nlinarith
  have hlarge (h : ZMod N) (hh : h ∈ H) : ρ / 2 ≤ ‖C h‖ := by
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hh
    have hmK : m ≤ K - 1 := by have := Finset.mem_range.mp hm; omega
    have hmreal : (m : ℝ) ≤ δ * N := (Nat.cast_le.mpr hmK).trans hsmall
    have he' : (m : ZMod N) = h := by simpa using he
    have heps : (m : ℝ) * (2 / N) ≤ ρ / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hNpos).mpr
      dsimp only [δ] at hmreal
      nlinarith
    rw [← he']
    linarith [hrow m]
  have hmass := dense_set_mean_lower_bound H (fun h => ‖C h‖) (fun _ => norm_nonneg _)
    (show 0 ≤ ρ / 2 by positivity) hdense hlarge
  obtain ⟨χ, hχ⟩ := exists_large_fourier_of_mean_cross_correlation q f hq
  refine ⟨χ, ?_⟩
  have heq : (ρ / 8) * (ρ / 2) = ρ ^ 2 / 16 := by ring
  rw [heq] at hmass
  exact hmass.trans hχ

theorem exists_fourier_of_real_linear_phase {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (β : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hcorr : ρ ≤ ‖𝔼 n, f n * star (cyclicRealLinearPhase β n)‖) :
    ∃ χ : AddChar (ZMod N) ℂ, ρ ^ 2 / 16 ≤ ‖finiteFourierCoeff f χ‖ :=
  exists_fourier_of_twisted_unit_shift (cyclicRealLinearPhase β) f
    (CircleFourier.character (β : CircleFourier.Circle))
    (fun n => (norm_cyclicRealLinearPhase β n).le) hf (CircleFourier.norm_character _)
    (cyclicRealLinearPhase_unit_shift_error β) hρ hρ1 hcorr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_fourier_of_stepOne_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ {g : (Unit → ℤ) → ℂ} (_E : NativeIntegerExpansion (fun _ : Unit => 1) 1 p g)
        (f : ZMod N → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 n : ZMod N, f n * star (g (fun _ => (n.val : ℤ)))‖ →
      ∃ χ : AddChar (ZMod N) ℂ, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff f χ‖ := by
  obtain ⟨A, _, hphase⟩ := exists_stepOne_scalar_phase_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (2 * (2 * X + Polynomial.C A) ^ A + 16)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp g E f hf hc
  obtain ⟨i, hi⟩ := E.select_sample_correlation Finset.univ
    (fun n : ZMod N => fun _ => (n.val : ℤ)) f hc
  obtain ⟨β, hβ⟩ := hphase (E.model i) (by positivity : 0 ≤ 2 * p) (E.test i)
    ((E.complexity i).mono (by linarith)) f hf (by
      change Real.exp (-(2 * p)) ≤
        ‖𝔼 n : ZMod N, f n * star ((E.test i).eval (fun _ => (n.val : ℤ)))‖
      simpa only [two_mul] using hi)
  let t := (2 * p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨χ, hχ⟩ := exists_fourier_of_real_linear_phase f hf β
    (Real.exp_pos (-t)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hβ
  have hsmall : Real.exp (-(2 * t + 16)) ≤ Real.exp (-t) ^ 2 / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ ≤ Real.exp (-(2 * t + 16)) * Real.exp 16 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; norm_num
  have hcost : 2 * t + 16 ≤ (p + C) ^ C := by
    simpa [X, t, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨χ, (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hsmall.trans hχ)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_fixed_fourier_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ, ∀ h ∈ H,
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖ := by
  obtain ⟨A, _, hphase⟩ := exists_cubic_fixed_phase_correlation
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * Q + 16)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 3 * q + 16 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hcorrC : 2 * q + 16 ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, θ, hcorr⟩ :=
    hphase hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  have hsmall : Real.exp (-(2 * q + 16)) ≤ Real.exp (-q) ^ 2 / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ ≤ Real.exp (-(2 * q + 16)) * Real.exp 16 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        norm_num
  have hcharacter (h : ZMod N) (hh : h ∈ H) : ∃ ψ : AddChar (ZMod N) ℂ,
      Real.exp (-(2 * q + 16)) ≤ ‖finiteFourierCoeff
        (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) ψ‖ := by
    obtain ⟨ψ, hψ⟩ := exists_fourier_of_real_linear_phase
      (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n)))
      (fun n => by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (multiplicativeDerivative_norm_le_one f hf h n)).trans (M.norm_eval _ _))
      (θ h) (Real.exp_pos (-q))
      (Real.exp_le_one_iff.mpr (by linarith)) (hcorr h hh)
    exact ⟨ψ, hsmall.trans hψ⟩
  let χ (h : ZMod N) : AddChar (ZMod N) ℂ :=
    if hh : h ∈ H then Classical.choose (hcharacter h hh) else 1
  refine ⟨H, hH, ?_, M.mono hqC, i, χ, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    dsimp only [χ]
    rw [dite_eq_left hh]
    exact (Real.exp_le_exp.mpr (neg_le_neg hcorrC)).trans (Classical.choose_spec (hcharacter h hh))

theorem exists_cubic_frequency_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∃ ξ : ZMod N → ZMod N, ∀ h ∈ H,
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n)))
              (AddChar.zmodAddEquiv (ξ h))‖ := by
  obtain ⟨C, hC, hfourier⟩ := exists_cubic_fixed_fourier_correlation
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  obtain ⟨H, hH, hdense, M, i, χ, hcorr⟩ := hfourier hp hN f hf hGowers
  let ξ (h : ZMod N) := Classical.choose (AddChar.zmodAddEquiv.surjective (χ h))
  refine ⟨H, hH, hdense, M, i, ξ, ?_⟩
  intro h hh
  have heq : AddChar.zmodAddEquiv (ξ h) = χ h :=
    Classical.choose_spec (AddChar.zmodAddEquiv.surjective (χ h))
  rw [heq]
  exact hcorr h hh

end Erdos3

end

section

namespace Erdos3.NativeMixedCorrelation

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_cube_residual_fourier_profiles (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ M : NativeMixedCorrelation (d + 2) N p f,
      ∃ i : Fin M.mixed.outputDim, ∃ Q : Finset (Fin (d + 1) → ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 1) ≤ (Q.card : ℝ) ∧
        ∃ χ : (Fin (d + 1) → ZMod N) → AddChar (ZMod N) ℂ,
          ∀ u ∈ Q, u 0 ∈ M.shifts ∧ Real.exp (-((p + C) ^ C)) ≤
            ‖finiteFourierCoeff (nativeMixedCubeResidual f M.mixed i u) (χ u)‖ := by
  obtain ⟨a, _, hresidual⟩ := exists_degree_one_cube_residuals d
  obtain ⟨b, _, hfourier⟩ := exists_fourier_of_stepOne_expansion
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf M
  classical
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : q + r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨i, Q, hQ, hdense, hcorr⟩ := hresidual hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf M
  have hchar (u : Fin (d + 1) → ZMod N) (hu : u ∈ Q) :
      ∃ χ : AddChar (ZMod N) ℂ, Real.exp (-r) ≤
        ‖finiteFourierCoeff (nativeMixedCubeResidual f M.mixed i u) χ‖ := by
    obtain ⟨V⟩ := (hcorr u hu).2
    let E := NativeIntegerExpansion.ofTest V.test V.complexity (fun _ => rfl)
    exact hfourier hq E (nativeMixedCubeResidual f M.mixed i u)
      (nativeMixedCubeResidual_norm_le_one f hf M.mixed i u) V.correlation
  let χ (u : Fin (d + 1) → ZMod N) : AddChar (ZMod N) ℂ :=
    if hu : u ∈ Q then Classical.choose (hchar u hu) else 1
  refine ⟨i, Q, hQ, ?_, χ, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro u hu
    refine ⟨(hcorr u hu).1, ?_⟩
    dsimp only [χ]
    rw [dite_eq_left hu]
    exact (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans (Classical.choose_spec (hchar u hu))

end Erdos3.NativeMixedCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRetainedTargetCubeIntervals
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_cyclic_derivative_integer_interval {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (R : ℤ → ℂ) (h : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hcorr : ρ ≤ ‖𝔼 x : ZMod N, f x * star (R x.val * star (R (x + h).val))‖) :
    ∃ (branch : Bool) (a len : ℕ), 0 < len ∧ a + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      ρ / 20 ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        f (n : ZMod N) * star (R n * star (R (n + cyclicBranchOffset h branch)))‖ ∧
      ρ / 20 ≤ (len : ℝ) / N := by
  let shifts : Fin 2 → ZMod N := ![0, h]
  let u : Fin 2 → ℤ → ℂ := ![R, fun n => star (R n)]
  have heval (x : ZMod N) : translatedCyclicProduct shifts u x = R x.val * star (R (x + h).val) := by
    simp only [translatedCyclicProduct, shifts, u, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_comm h x]
  have hcap (x : ZMod N) : ‖translatedCyclicProduct shifts u x‖ ≤ 1 := by
    rw [heval, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _)).trans (hR _)
  have hc : ρ ≤ ‖finiteCorrelation Finset.univ f (translatedCyclicProduct shifts u)‖ := by
    simpa only [finiteCorrelation, heval] using hcorr
  obtain ⟨a, hlen, hN, hshort, hcor, hvol⟩ := exists_correlating_integer_product_interval
    shifts u f hρ (by norm_num : (0 : ℝ) < 1) hf hcap hc
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, mul_one] at hcor hvol
  let len := intervalCutUpper (commonCyclicCuts shifts) N a.val - a.val
  have haN : a.val < N := by omega
  have hoff : cyclicTranslationOffset (shifts 0) a.val = 0 := by
    simp [shifts, cyclicTranslationOffset, Nat.not_le.mpr haN]
  let branch := decide (N - h.val ≤ a.val)
  have hprod (n : ℤ) : (∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) =
      R n * star (R (n + cyclicBranchOffset h branch)) := by
    rw [Fin.prod_univ_two, hoff]
    simp only [u, shifts, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      cyclicTranslationOffset_eq_branch, branch]
  refine ⟨branch, a.val, len, hlen, hN, hshort, ?_, hvol⟩
  simpa only [finiteCorrelation, hprod] using hcor

theorem exists_cyclic_derivative_integer_interval_re {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (R : ℤ → ℂ) (h : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hcorr : ρ ≤ (𝔼 x : ZMod N, f x * star (R x.val * star (R (x + h).val))).re) :
    ∃ (branch : Bool) (a len : ℕ), 0 < len ∧ a + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      ρ / 20 ≤ (𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        f (n : ZMod N) * star (R n * star (R (n + cyclicBranchOffset h branch)))).re ∧
      ρ / 20 ≤ (len : ℝ) / N := by
  let shifts : Fin 2 → ZMod N := ![0, h]
  let u : Fin 2 → ℤ → ℂ := ![R, fun n => star (R n)]
  have heval (x : ZMod N) : translatedCyclicProduct shifts u x = R x.val * star (R (x + h).val) := by
    simp only [translatedCyclicProduct, shifts, u, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_comm h x]
  have hcap (x : ZMod N) : ‖translatedCyclicProduct shifts u x‖ ≤ 1 := by
    rw [heval, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _)).trans (hR _)
  have hc : ρ ≤ (finiteCorrelation Finset.univ f (translatedCyclicProduct shifts u)).re := by
    simpa only [finiteCorrelation, heval] using hcorr
  obtain ⟨a, hlen, hN, hshort, hcor, hvol⟩ := exists_re_correlating_integer_product_interval
    shifts u f hρ (by norm_num : (0 : ℝ) < 1) hf hcap hc
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, mul_one] at hcor hvol
  let len := intervalCutUpper (commonCyclicCuts shifts) N a.val - a.val
  have haN : a.val < N := by omega
  have hoff : cyclicTranslationOffset (shifts 0) a.val = 0 := by
    simp [shifts, cyclicTranslationOffset, Nat.not_le.mpr haN]
  let branch := decide (N - h.val ≤ a.val)
  have hprod (n : ℤ) : (∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) =
      R n * star (R (n + cyclicBranchOffset h branch)) := by
    rw [Fin.prod_univ_two, hoff]
    simp only [u, shifts, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      cyclicTranslationOffset_eq_branch, branch]
  refine ⟨branch, a.val, len, hlen, hN, hshort, ?_, hvol⟩
  simpa only [finiteCorrelation, hprod] using hcor

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_exchanged_intervals :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∀ t ∈ Q,
            ∃ (branch : Bool) (a len : ℕ), 0 < len ∧ a + len ≤ N ∧
              2 * ((len : ℤ) - 1) < N ∧
              Real.exp (-((p + C) ^ C)) ≤
                (𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                  multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                    star (M.eval i (correlationInput (t.2.val : ℤ) n) *
                      star (M.eval i (correlationInput (t.2.val : ℤ) (n + cyclicBranchOffset t.1 branch))))).re ∧
              Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N := by
  obtain ⟨A, _, hexchange⟩ := exists_quadratic_exchanged_correlations
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + 5)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have htotal : q + 5 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have h20 : (20 : ℝ) ≤ Real.exp 5 :=
    (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans (two_pow_le_exp_of_le 5 le_rfl)
  have hsmall : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-q) / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    calc
      _ ≤ Real.exp (-((p + C) ^ C)) * Real.exp 5 :=
        mul_le_mul_of_nonneg_left h20 (Real.exp_nonneg _)
      _ = Real.exp (-((p + C) ^ C) + 5) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨Q, hQ, hdense, M, i, hcorr⟩ := hexchange hp f hf hG
  refine ⟨Q, hQ, ?_, M.mono hqC, i, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (sq_nonneg _)).trans hdense
  · intro t ht
    let R (n : ℤ) := M.eval i (correlationInput (t.2.val : ℤ) n)
    let w (x : ZMod N) := multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 x
    have hRval (x : ZMod N) : R (x.val : ℤ) = M.evalCyclic N i (correlationInput t.2 x) := by
      change M.eval i (correlationInput (t.2.val : ℤ) (x.val : ℤ)) =
        M.eval i (fun j => ((correlationInput t.2 x j).val : ℤ))
      apply congrArg (M.eval i)
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hw (x : ZMod N) : ‖w x‖ ≤ 1 :=
      multiplicativeDerivative_norm_le_one _ (multiplicativeDerivative_norm_le_one f hf t.1) t.2 x
    have hc : Real.exp (-q) ≤
        (𝔼 x : ZMod N, w x * star (R x.val * star (R (x + t.1).val))).re := by
      simpa only [hRval] using hcorr t ht
    obtain ⟨branch, a, len, hlen, hN, hshort, hinterval, hvolume⟩ :=
      exists_cyclic_derivative_integer_interval_re w R t.1 (Real.exp_pos (-q)) hw
        (fun n => M.norm_eval i _) hc
    exact ⟨branch, a, len, hlen, hN, hshort, hsmall.trans hinterval, hsmall.trans hvolume⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_derivative_correlation_mul_addChar {G : Type*} [AddCommGroup G] [Fintype G]
    (f u : G → ℂ) (χ : AddChar G ℂ) (h : G) :
    ‖finiteCorrelation Finset.univ f (multiplicativeDerivative (fun x => u x * χ x) h)‖ =
      ‖finiteCorrelation Finset.univ f (multiplicativeDerivative u h)‖ := by
  have hcancel (x : G) : χ x * star (χ x) = 1 := by
    change χ x * (starRingEnd ℂ) (χ x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    norm_num
  have hder (x : G) : multiplicativeDerivative (fun y => u y * χ y) h x =
      star (χ h) * multiplicativeDerivative u h x := by
    simp only [multiplicativeDerivative, AddChar.map_add_eq_mul, star_mul]
    calc
      _ = (χ x * star (χ x)) * (star (χ h) * (u x * star (u (x + h)))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have heq : finiteCorrelation Finset.univ f (multiplicativeDerivative (fun x => u x * χ x) h) =
      χ h * finiteCorrelation Finset.univ f (multiplicativeDerivative u h) := by
    unfold finiteCorrelation
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    rw [hder, star_mul, star_star]
    ring
  rw [heq, norm_mul, AddChar.norm_apply, one_mul]

theorem exists_cubic_exchanged_correlations :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2 ∈ H ∧ Real.exp (-((p + C) ^ C)) ≤
                ‖finiteCorrelation Finset.univ (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2)
                  (multiplicativeDerivative (fun n => M.evalCyclic N i (correlationInput t.2 n)) t.1)‖ := by
  obtain ⟨A, _, hfixed⟩ := exists_cubic_fixed_fourier_correlation
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 3 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, χ, hcorr⟩ :=
    hfixed hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let g (h n : ZMod N) := if h ∈ H then M.evalCyclic N i (correlationInput h n) * χ h n else 0
  have hg (h n : ZMod N) : ‖g h n‖ ≤ 1 := by
    by_cases hh : h ∈ H
    · simp only [g, ite_eq_left hh, norm_mul, AddChar.norm_apply, mul_one]
      exact M.norm_eval i _
    · simp only [g, ite_eq_right hh, norm_zero, zero_le_one]
  have hzero (h : ZMod N) (hh : h ∉ H) (n : ZMod N) : g h n = 0 := by
    simp only [g, ite_eq_right hh]
  have hc (h : ZMod N) (hh : h ∈ H) : Real.exp (-q) ≤
      ‖finiteCorrelation Finset.univ (multiplicativeDerivative f h) (g h)‖ := by
    simpa only [g, finiteCorrelation, finiteFourierCoeff, ite_eq_left hh, star_mul,
      mul_assoc, mul_comm, mul_left_comm] using hcorr h hh
  obtain ⟨Q, hQ, hQsize, hQcorr⟩ := exists_many_exchanged_derivative_correlations f g H hf hg hzero
    (Real.exp_pos (-q)) (Real.exp_pos (-q)) (by simpa only [ZMod.card] using hdense) hc
  have hprod : Real.exp (-q) * Real.exp (-q) ^ 2 = Real.exp (-(3 * q)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
    ring
  have hsmall : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-q) * Real.exp (-q) ^ 2 / 2 := by
    rw [hprod]
    exact (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -(3 * q) - 1)).trans
      (exp_sub_one_le_half_exp (-(3 * q)))
  refine ⟨H, hH, ?_, M.mono hqC, i, χ, ?_, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · have hsize : Real.exp (-q) * Real.exp (-q) ^ 2 / 2 * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      simpa only [ZMod.card] using hQsize
    exact (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans hsize
  · intro t ht
    obtain ⟨hh, hlarge⟩ := hQcorr t ht
    refine ⟨hh, ?_⟩
    have hn := (hsmall.trans hlarge).trans (Complex.re_le_norm _)
    have heq : g t.2 = fun n => M.evalCyclic N i (correlationInput t.2 n) * χ t.2 n := by
      funext n
      simp only [g, ite_eq_left hh]
    rw [heq, norm_derivative_correlation_mul_addChar] at hn
    exact hn

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_exchanged_intervals :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2 ∈ H ∧ ∃ (branch : Bool) (a len : ℕ),
                0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤
                  ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                    multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                      star (M.eval i (correlationInput (t.2.val : ℤ) n) *
                        star (M.eval i (correlationInput (t.2.val : ℤ)
                          (n + cyclicBranchOffset t.1 branch))))‖ ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N := by
  obtain ⟨A, _, hexchange⟩ := exists_cubic_exchanged_correlations
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + 5)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + A) ^ A
  have htotal : q + 5 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have h20 : (20 : ℝ) ≤ Real.exp 5 :=
    (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans (two_pow_le_exp_of_le 5 le_rfl)
  have hsmall : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-q) / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    calc
      _ ≤ Real.exp (-((p + C) ^ C)) * Real.exp 5 :=
        mul_le_mul_of_nonneg_left h20 (Real.exp_nonneg _)
      _ = Real.exp (-((p + C) ^ C) + 5) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨H, hH, hdense, M, i, χ, hcorr, Q, hQ, hQdense, hQcorr⟩ :=
    hexchange hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  refine ⟨H, hH, ?_, M.mono hqC, i, χ, ?_, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (sq_nonneg _)).trans hQdense
  · intro t ht
    obtain ⟨htH, htcor⟩ := hQcorr t ht
    let R (n : ℤ) := M.eval i (correlationInput (t.2.val : ℤ) n)
    let w (x : ZMod N) := multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 x
    have hRval (x : ZMod N) : R (x.val : ℤ) = M.evalCyclic N i (correlationInput t.2 x) := by
      change M.eval i (correlationInput (t.2.val : ℤ) (x.val : ℤ)) =
        M.eval i (fun j => ((correlationInput t.2 x j).val : ℤ))
      apply congrArg (M.eval i)
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hw (x : ZMod N) : ‖w x‖ ≤ 1 :=
      multiplicativeDerivative_norm_le_one _ (multiplicativeDerivative_norm_le_one f hf t.1) t.2 x
    have hc : Real.exp (-q) ≤
        ‖𝔼 x : ZMod N, w x * star (R x.val * star (R (x + t.1).val))‖ := by
      simpa only [hRval, w, finiteCorrelation, multiplicativeDerivative] using htcor
    obtain ⟨branch, a, len, hlen, hlenN, hshort, hinterval, hvolume⟩ :=
      exists_cyclic_derivative_integer_interval w R t.1 (Real.exp_pos (-q)) hw
        (fun n => M.norm_eval i _) hc
    exact ⟨htH, branch, a, len, hlen, hlenN, hshort, hsmall.trans hinterval, hsmall.trans hvolume⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace NativeMixedCorrelation

theorem exists_full_difference_correlation (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ M : NativeMixedCorrelation (d + 2) N p f,
      ∃ i : Fin M.mixed.outputDim,
      ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
        ∀ u ∈ Q, u.1 0 ∈ M.shifts ∧ Real.exp (-((p + C) ^ C)) ≤
          ‖finiteCorrelation Finset.univ
            (cubeProduct f (u.2 :: List.ofFn u.1))
            (cubeProduct (fun x => M.mixed.evalCyclic N i (correlationInput (u.1 0) x))
              (u.2 :: List.ofFn (Fin.tail u.1)))‖ := by
  obtain ⟨a, _, hfourier⟩ := exists_cube_residual_fourier_profiles d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf M
  classical
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 3 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨i, H, _hH, hdense, χ, hcorr⟩ := hfourier hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf M
  let F (u : Fin (d + 1) → ZMod N) := cubeProduct f (List.ofFn u)
  let V (u : Fin (d + 1) → ZMod N) :=
    cubeProduct (fun x => M.mixed.evalCyclic N i (correlationInput (u 0) x))
      (List.ofFn (Fin.tail u))
  let G (u : Fin (d + 1) → ZMod N) (x : ZMod N) := V u x * χ u x
  have hF (u : Fin (d + 1) → ZMod N) (x : ZMod N) : ‖F u x‖ ≤ 1 :=
    cubeProduct_norm_le_one f hf _ x
  have hV (u : Fin (d + 1) → ZMod N) (x : ZMod N) : ‖V u x‖ ≤ 1 :=
    cubeProduct_norm_le_one _ (fun _ => M.mixed.norm_eval i _) _ x
  have hG (u : Fin (d + 1) → ZMod N) (x : ZMod N) : ‖G u x‖ ≤ 1 := by
    dsimp only [G]
    rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hV u x
  have hc (u : Fin (d + 1) → ZMod N) (hu : u ∈ H) :
      Real.exp (-q) ≤ ‖finiteCorrelation Finset.univ (F u) (G u)‖ := by
    have heq (x : ZMod N) : nativeMixedCubeResidual f M.mixed i u x * star (χ u x) =
        F u x * star (G u x) := by
      rw [nativeMixedCubeResidual_eq]
      dsimp only [F, G, V]
      rw [star_mul]
      ring
    simpa only [finiteFourierCoeff, finiteCorrelation, heq] using (hcorr u hu).2
  obtain ⟨Q, hQ, hQsize, hQcorr⟩ := exists_many_family_derivative_correlations F G H hF hG
    (Real.exp_pos (-q)) (Real.exp_pos (-q))
    (by simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using hdense) hc
  have hprod : Real.exp (-q) * Real.exp (-q) ^ 2 = Real.exp (-(3 * q)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsmall : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-q) * Real.exp (-q) ^ 2 / 2 := by
    rw [hprod]
    exact (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -(3 * q) - 1)).trans
      (exp_sub_one_le_half_exp (-(3 * q)))
  refine ⟨i, Q, hQ, ?_, ?_⟩
  · have hsize : Real.exp (-q) * Real.exp (-q) ^ 2 / 2 * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) := by
      convert hQsize using 1
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
      simp only [pow_succ]
      ring
    exact (mul_le_mul_of_nonneg_right hsmall (pow_nonneg (Nat.cast_nonneg N) _)).trans hsize
  · intro u hu
    obtain ⟨hbase, hder⟩ := hQcorr u hu
    refine ⟨(hcorr u.1 hbase).1, ?_⟩
    have h := hsmall.trans hder
    change Real.exp (-((p + C) ^ C)) ≤
      ‖finiteCorrelation Finset.univ (multiplicativeDerivative (F u.1) u.2)
        (multiplicativeDerivative (fun x => V u.1 x * χ u.1 x) u.2)‖ at h
    rw [norm_derivative_correlation_mul_addChar] at h
    have hFder : multiplicativeDerivative (F u.1) u.2 =
        cubeProduct f (u.2 :: List.ofFn u.1) := by
      funext x
      exact (cubeProduct_cons f u.2 (List.ofFn u.1) x).symm
    have hVder : multiplicativeDerivative (V u.1) u.2 =
        cubeProduct (fun x => M.mixed.evalCyclic N i (correlationInput (u.1 0) x))
          (u.2 :: List.ofFn (Fin.tail u.1)) := by
      funext x
      exact (cubeProduct_cons _ u.2 (List.ofFn (Fin.tail u.1)) x).symm
    rw [hFder, hVder] at h
    exact h

end NativeMixedCorrelation

theorem exists_mixed_full_differences_from_inverse (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ i : Fin M.mixed.outputDim,
      ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
        ∀ u ∈ Q, u.1 0 ∈ M.shifts ∧ Real.exp (-((p + C) ^ C)) ≤
          ‖finiteCorrelation Finset.univ
            (cubeProduct f (u.2 :: List.ofFn u.1))
            (cubeProduct (fun x => M.mixed.evalCyclic N i (correlationInput (u.1 0) x))
              (u.2 :: List.ofFn (Fin.tail u.1)))‖ := by
  obtain ⟨a, _, hmixed⟩ := exists_native_mixed_from_inverse (by omega : 2 ≤ d + 2) hI
  obtain ⟨b, _, hdifference⟩ := NativeMixedCorrelation.exists_full_difference_correlation d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : q + r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨M⟩ := hmixed hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hG
  obtain ⟨i, Q, hQ, hdense, hcorr⟩ := hdifference hq ((Real.exp_le_exp.mpr hrC).trans hN) f hf M
  refine ⟨q, hq, hqC, M, i, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrC))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro u hu
    exact ⟨(hcorr u hu).1, (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans (hcorr u hu).2⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def mixedDifferenceShifts {d N : ℕ} (t : (Fin (d + 1) → ZMod N) × ZMod N) :
    Fin (d + 1) → ZMod N := Fin.cons t.2 (Fin.tail t.1)

def mixedDifferencePoint {d N : ℕ} (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :
    Fin (d + 3) → ℤ :=
  Fin.cons ((t.1 0).val : ℤ) (Fin.cons n (fun j => ((mixedDifferenceShifts t j).val : ℤ)))

namespace NativeMixedCorrelation

theorem exists_cube_carry_intervals (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ M : NativeMixedCorrelation (d + 2) N p f,
      ∃ i : Fin M.mixed.outputDim,
      ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧
          ∃ (b : (Fin (d + 1) → Bool) → Fin (d + 2)) (a len : ℕ),
            0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
            Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
                  star (M.mixed.mixedCubeWithShift (cubeCarryShift (d + 1) N b)
                    (fun _ => i) (mixedDifferencePoint t n))‖ := by
  obtain ⟨A, _, hdifference⟩ := exists_full_difference_correlation d
  let L : ℕ := 2 * (2 ^ (d + 1) + 8)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + Polynomial.C L)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf M
  let q := (p + A) ^ A
  have htotal : q + L ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hLpos : (0 : ℝ) < L := by dsimp [L]; positivity
  have hLexp : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  have hsmall : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-q) / (2 * ((2 : ℝ) ^ (d + 1) + 8)) := by
    have hden : (2 * ((2 : ℝ) ^ (d + 1) + 8)) = L := by simp [L]
    rw [hden]
    apply (le_div_iff₀ hLpos).mpr
    calc
      _ ≤ Real.exp (-((p + C) ^ C)) * Real.exp L :=
        mul_le_mul_of_nonneg_left hLexp (Real.exp_nonneg _)
      _ = Real.exp (-((p + C) ^ C) + L) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨i, Q, hQ, hdense, hcorr⟩ := hdifference hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf M
  refine ⟨i, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    refine ⟨(hcorr t ht).1, ?_⟩
    let R (z : ℤ) := M.mixed.eval i (correlationInput ((t.1 0).val : ℤ) z)
    let g := cubeProduct f (t.2 :: List.ofFn t.1)
    have hg : ∀ x, ‖g x‖ ≤ 1 := cubeProduct_norm_le_one f hf _
    have hR : (fun n : ZMod N => R n.val) =
        (fun x => M.mixed.evalCyclic N i (correlationInput (t.1 0) x)) := by
      funext x
      apply congrArg (M.mixed.eval i)
      funext j
      fin_cases j <;> rfl
    have hc : Real.exp (-q) ≤ ‖finiteCorrelation Finset.univ g
        (cubeProduct (fun n : ZMod N => R n.val) (List.ofFn (mixedDifferenceShifts t)))‖ := by
      rw [hR]
      simpa only [mixedDifferenceShifts, List.ofFn_cons] using (hcorr t ht).2
    obtain ⟨b, a, len, hlen, hend, hshort, hcor, hvol⟩ :=
      exists_cyclic_cube_product_interval g R (mixedDifferenceShifts t) (Real.exp_pos (-q))
        hg (fun _ => M.mixed.norm_eval i _) hc
    refine ⟨b, a, len, hlen, hend, hshort, hsmall.trans hvol, ?_⟩
    simpa only [finiteCorrelation, mixedDifferencePoint, M.mixed.mixedCubeWithShift_diagonal]
      using hsmall.trans hcor

end NativeMixedCorrelation
end Erdos3

end

section

namespace Erdos3.NativeMixedCorrelation

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_cube_unwrapped_intervals (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ M : NativeMixedCorrelation (d + 2) N p f,
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
      ∃ E : ∀ b : (Fin (d + 1) → Bool) → Fin (d + 2),
        NativeIntegerVectorEquivalence (d + 2) r
          (M.mixed.mixedCubeWithShift (cubeCarryShift (d + 1) N b))
          (M.mixed.mixedCubeWithShift 0),
      ∃ i : Fin M.mixed.outputDim,
      ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧
          ∃ (b : (Fin (d + 1) → Bool) → Fin (d + 2)) (a len : ℕ),
            0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
            Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
            ∃ v : (Fin (d + 1) → Bool) → Fin M.mixed.outputDim,
            ∃ l : Fin ((E b).selectedExpansion (fun _ => i) v).count,
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                  cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
                    star (M.mixed.mixedCubeWithShift 0 v (mixedDifferencePoint t n)) *
                    star ((((E b).selectedExpansion (fun _ => i) v).test l).eval (mixedDifferencePoint t n))‖ := by
  obtain ⟨A, _, hinterval⟩ := exists_cube_carry_intervals d
  obtain ⟨B, _, htranslate⟩ := NativeMultidegreeNilcharacter.exists_mixed_cube_translation (d + 2) (d + 1)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  let R := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + 2 * R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf M
  let q := (p + A) ^ A
  let r := (p + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + 2 * r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨i, Q, hQ, hdense, hcorr⟩ := hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf M
  let E (b : (Fin (d + 1) → Bool) → Fin (d + 2)) := htranslate M.mixed (cubeCarryShift (d + 1) N b)
  refine ⟨r, hr, hrC, E, i, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    obtain ⟨hshift, b, a, len, hlen, hend, hshort, hvol, hcor⟩ := hcorr t ht
    obtain ⟨v, l, hc⟩ := (E b).transfer_sample_correlation
      (Finset.Ico (a : ℤ) (a + len)) (mixedDifferencePoint t) (fun _ => i)
      (fun n => cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N))
      (fun n _ => M.mixed.mixedCubeWithShift_unit 0 _) hcor
    exact ⟨hshift, b, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvol,
      v, l, (Real.exp_le_exp.mpr (neg_le_neg htotal)).trans hc⟩

end Erdos3.NativeMixedCorrelation

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

def HasFixedTargetCubeIntervals {J : Type*} [Fintype J] {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMixedCorrelation (d + 2) N p f)
    (η : J → (Fin 2 → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ r u : ℝ, 0 ≤ r ∧ r ≤ q ∧ 0 ≤ u ∧ u ≤ q ∧
    ∃ E : ∀ b : (Fin (d + 1) → Bool) → Fin (d + 2),
      NativeIntegerVectorEquivalence (d + 2) r
        (M.mixed.mixedCubeWithShift (cubeCarryShift (d + 1) N b)) (M.mixed.mixedCubeWithShift 0),
    ∃ F : NativeIntegerVectorEquivalence (d + 2) u (M.mixed.mixedCubeWithShift 0)
      (mixedCubeObservable (d := d + 1) η),
    ∃ (i : Fin M.mixed.outputDim) (b : (Fin (d + 1) → Bool) → Fin (d + 2))
      (v : (Fin (d + 1) → Bool) → Fin M.mixed.outputDim)
      (l : Fin ((E b).selectedExpansion (fun _ => i) v).count),
    ∃ (w : (Fin (d + 1) → Bool) → J) (z : Fin (F.selectedExpansion v w).count),
    ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
      Real.exp (-q) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧ ∃ a len : ℕ,
        0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
        Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
              star (mixedCubeObservable η w (mixedDifferencePoint t n)) *
              star ((((E b).selectedExpansion (fun _ => i) v).test l).eval (mixedDifferencePoint t n)) *
              star (((F.selectedExpansion v w).test z).eval (mixedDifferencePoint t n))‖

theorem HasFixedTargetCubeIntervals.mono {J : Type*} [Fintype J] {d N : ℕ} [NeZero N]
    {p q q' : ℝ} {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin 2 → ℤ) → ℂ} (H : HasFixedTargetCubeIntervals f M η q) (hqq' : q ≤ q') :
    HasFixedTargetCubeIntervals f M η q' := by
  obtain ⟨r, u, hr, hrq, hu, huq, E, F, i, b, v, l, w, z, Q, hQ, hdense, hcorr⟩ := H
  refine ⟨r, u, hr, hrq.trans hqq', hu, huq.trans hqq', E, F, i, b, v, l, w, z, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqq'))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hcorr t ht
    exact ⟨hs, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hc⟩

end Erdos3

end

section

namespace Erdos3.NativeMixedCorrelation

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_fixed_target_cube_intervals (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J : Type*} [Fintype J] {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ (M : NativeMixedCorrelation (d + 2) N p f) (η : J → (Fin 2 → ℤ) → ℂ),
      (∀ x, ∑ j, ‖η j x‖ ^ 2 = 1) → NativeIntegerVectorEquivalence (d + 2) p M.mixed.eval η →
      HasFixedTargetCubeIntervals f M η ((p + C) ^ C) := by
  obtain ⟨A, _, hinterval⟩ := exists_cube_unwrapped_intervals d
  obtain ⟨B, _, hcube⟩ := NativeIntegerVectorEquivalence.exists_mixed_cube_budget (d + 1)
  let L : ℕ := (d + 2) ^ (2 ^ (d + 1))
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  let U := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * P + 2 * U + Polynomial.C L)
  refine ⟨C, hC, ?_⟩
  intro J _ N _ p hp hN f hf M η hη Ediag
  classical
  let q := (p + A) ^ A
  let u := (p + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have htotal : 3 * q + 2 * u + L ≤ (p + C) ^ C := by
    simpa [X, P, U, q, u, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have huC : u ≤ (p + C) ^ C := by linarith
  have htransfer : q + 2 * u ≤ (p + C) ^ C := by linarith
  obtain ⟨r, hr, hrq, E, i, Q, hQ, hdense, hcorr⟩ :=
    hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf M
  have F : NativeIntegerVectorEquivalence (d + 2) u (M.mixed.mixedCubeWithShift 0)
      (mixedCubeObservable (d := d + 1) η) := by
    rw [M.mixed.mixedCubeWithShift_zero_eq]
    exact hcube hp Ediag
  let K := Σ b : (Fin (d + 1) → Bool) → Fin (d + 2),
    Σ v : (Fin (d + 1) → Bool) → Fin M.mixed.outputDim,
      Fin ((E b).selectedExpansion (fun _ => i) v).count ×
        (Σ w : (Fin (d + 1) → Bool) → J, Fin (F.selectedExpansion v w).count)
  let R (t : (Fin (d + 1) → ZMod N) × ZMod N) (_ : Unit) (c : K) : Prop :=
    t.1 0 ∈ M.shifts ∧ ∃ a len : ℕ,
      0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-(q + 2 * u)) ≤
        ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
          cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
            star (mixedCubeObservable η c.2.2.2.1 (mixedDifferencePoint t n)) *
            star ((((E c.1).selectedExpansion (fun _ => i) c.2.1).test c.2.2.1).eval (mixedDifferencePoint t n)) *
            star (((F.selectedExpansion c.2.1 c.2.2.2.1).test c.2.2.2.2).eval (mixedDifferencePoint t n))‖
  have hchoice : ∀ t ∈ Q, ∀ j, ∃ c, R t j c := by
    intro t ht _
    obtain ⟨hshift, b, a, len, hlen, hend, hshort, hvol, v, l, hcor⟩ := hcorr t ht
    let D (n : ℤ) := cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N)
    let T (n : ℤ) := (((E b).selectedExpansion (fun _ => i) v).test l).eval (mixedDifferencePoint t n)
    have hc : Real.exp (-q) ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        (D n * star (T n)) * star (M.mixed.mixedCubeWithShift 0 v (mixedDifferencePoint t n))‖ := by
      have hswap (n : ℤ) : D n * star (M.mixed.mixedCubeWithShift 0 v (mixedDifferencePoint t n)) * star (T n) =
          (D n * star (T n)) * star (M.mixed.mixedCubeWithShift 0 v (mixedDifferencePoint t n)) :=
        mul_right_comm _ _ _
      change Real.exp (-q) ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        D n * star (M.mixed.mixedCubeWithShift 0 v (mixedDifferencePoint t n)) * star (T n)‖ at hcor
      simpa only [hswap] using hcor
    obtain ⟨w, z, hw⟩ := F.transfer_sample_correlation (Finset.Ico (a : ℤ) (a + len))
      (mixedDifferencePoint t) v (fun n => D n * star (T n))
      (fun n _ => mixedCubeObservable_unit η hη _) hc
    have horder (n : ℤ) :
        (D n * star (T n)) * star (mixedCubeObservable η w (mixedDifferencePoint t n)) *
          star (((F.selectedExpansion v w).test z).eval (mixedDifferencePoint t n)) =
        D n * star (mixedCubeObservable η w (mixedDifferencePoint t n)) * star (T n) *
          star (((F.selectedExpansion v w).test z).eval (mixedDifferencePoint t n)) :=
      congrArg (fun c : ℂ => c * star (((F.selectedExpansion v w).test z).eval (mixedDifferencePoint t n)))
        (mul_right_comm _ _ _)
    simp only [horder] at hw
    exact ⟨⟨b, v, l, w, z⟩, hshift, a, len, hlen, hend, hshort, hvol, hw⟩
  have hinner (b : (Fin (d + 1) → Bool) → Fin (d + 2)) :=
    (E b).selectedChainedChoice_card_bound F (fun _ => i)
  have hcount : (Fintype.card K : ℝ) ≤ Real.exp (2 * q + 2 * u + L) := by
    change (Fintype.card (Σ b : (Fin (d + 1) → Bool) → Fin (d + 2),
      Σ v : (Fin (d + 1) → Bool) → Fin M.mixed.outputDim,
        Fin ((E b).selectedExpansion (fun _ => i) v).count ×
          (Σ w : (Fin (d + 1) → Bool) → J, Fin (F.selectedExpansion v w).count)) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _b : (Fin (d + 1) → Bool) → Fin (d + 2), Real.exp (2 * r + 2 * u) :=
        Finset.sum_le_sum (fun b _ => hinner b)
      _ = (L : ℝ) * Real.exp (2 * r + 2 * u) := by simp [L]
      _ ≤ Real.exp L * Real.exp (2 * r + 2 * u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (L : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (L + (2 * r + 2 * u)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨c, S, _, hS, hSdense, hfixed⟩ := exists_large_fixed_choices Q hQ R hchoice hcount
  have hsize : Real.exp (-(2 * q + 2 * u + L)) * (Q.card : ℝ) ≤ (S.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hSdense
  refine ⟨r, u, hr, hrq.trans hqC, hu, huC, E, F, i, (c ()).1, (c ()).2.1,
    (c ()).2.2.1, (c ()).2.2.2.1, (c ()).2.2.2.2, S, hS, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (-(3 * q + 2 * u + L)) * (N : ℝ) ^ (d + 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htotal)) (by positivity)
      _ = Real.exp (-(2 * q + 2 * u + L)) * (Real.exp (-q) * (N : ℝ) ^ (d + 2)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(2 * q + 2 * u + L)) * (Q.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hfixed t ht ()
    exact ⟨hs, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg htransfer)).trans hc⟩

end Erdos3.NativeMixedCorrelation

end

section

namespace Erdos3

open scoped BigOperators

def HasWeightedTargetCubeIntervals {J : Type*} [Fintype J] {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMixedCorrelation (d + 2) N p f)
    (η : J → (Fin 2 → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (w : (Fin (d + 1) → Bool) → J) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
      Real.exp (-q) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧ ∃ a len : ℕ,
        0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
        Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            (cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
              star (mixedCubeObservable η w (mixedDifferencePoint t n))) *
              ∏ i, A i (mixedDifferencePoint t n)‖

theorem HasWeightedTargetCubeIntervals.mono {J : Type*} [Fintype J] {d N : ℕ} [NeZero N]
    {p q q' : ℝ} {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin 2 → ℤ) → ℂ} (H : HasWeightedTargetCubeIntervals f M η q) (hqq' : q ≤ q') :
    HasWeightedTargetCubeIntervals f M η q' := by
  obtain ⟨w, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  refine ⟨w, A, hA, hAi, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqq'))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hcorr t ht
    exact ⟨hs, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hc⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_retained_target_cube_intervals (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter
        (fun _ : ReplicatedIndex (mixedCorrelationDegree (d + 2)) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) e).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        HasFixedTargetCubeIntervals f M (fun k x => W.eval k (fun j => x j.1)) ((p + C) ^ C) := by
  obtain ⟨a, _, hretained⟩ := exists_retained_inverse_intervals (by omega : 2 ≤ d + 2) hI
  obtain ⟨b, _, hfixed⟩ := NativeMixedCorrelation.exists_fixed_target_cube_intervals d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨q₀, hq₀, hq₀q, V, r₀, hr₀, hr₀q, B, M, hshifts, hdimension, E⟩ :=
    hretained hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hG
  let W := B.mixed.mono hr₀q
  have hdiag : NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
      (fun k x => W.eval k (fun j => x j.1)) := E
  have H := hfixed hq ((Real.exp_le_exp.mpr hrC).trans hN) f hf M
    (fun k x => W.eval k (fun j => x j.1)) (fun x => W.unit_eval _) hdiag
  have hdim : W.dim ≤ 2 ^ (d + 3) * M.mixed.dim := by
    change B.mixed.dim ≤ 2 ^ (d + 3) * M.mixed.dim
    rw [hdimension]
    exact B.mixed_dim
  exact ⟨q, hq, hqC, M, W, hdim, B.mixed_symmetric, hdiag, H.mono hrC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubicAntisymmetricModel
noncomputable section
namespace OAI

section

namespace Erdos3

theorem cyclicBranchOffset_zmod {N : ℕ} [NeZero N] (h : ZMod N) (branch : Bool) :
    ((cyclicBranchOffset h branch : ℤ) : ZMod N) = h := by
  cases branch <;> simp [cyclicBranchOffset]

theorem exists_cubic_diagonal_weights {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (A B : ℤ → ℤ → ℂ) (hA : ∀ h n, ‖A h n‖ ≤ 1) (hB : ∀ n k, ‖B n k‖ ≤ 1) :
    ∃ A' B' : ℤ → ℤ → ℂ, (∀ h n, ‖A' h n‖ ≤ 1) ∧ (∀ n k, ‖B' n k‖ ≤ 1) ∧
      ∀ h n k : ℤ, ∀ z : ℂ,
        (multiplicativeDerivative (multiplicativeDerivative f (k : ZMod N)) (h : ZMod N)
          (n : ZMod N) * z) * A h n * B n k =
        f ((n + h + k : ℤ) : ZMod N) * z * A' h n * B' n k := by
  let A' (h n : ℤ) := (A h n * f (n : ZMod N)) * star (f ((n + h : ℤ) : ZMod N))
  let B' (n k : ℤ) := B n k * star (f ((n + k : ℤ) : ZMod N))
  refine ⟨A', B', ?_, ?_, ?_⟩
  · intro h n
    simp only [A', norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hA h n)).trans (hf _))).trans (hf _)
  · intro n k
    simp only [B', norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB n k)).trans (hf _)
  · intro h n k z
    simp only [A', B', multiplicativeDerivative, star_mul, star_star, Int.cast_add]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_absorb_cubic_error :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L 2 d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin 3 => 1)), T.ComplexityLE p →
      ∀ {G : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset ℤ), (∀ t ∈ H, (S t).Nonempty) →
      ∀ (h k : G → ℤ) (f : G → ℤ → ℂ),
      (∀ t ∈ H, ∀ n ∈ S t, ‖f t n‖ ≤ 1) →
      (∀ t ∈ H, Real.exp (-p) ≤ ‖𝔼 n ∈ S t, f t n * star (T.eval ![h t, n, k t])‖) →
      ∃ A B : ℤ → ℤ → ℂ, (∀ h n, ‖A h n‖ ≤ 1) ∧ (∀ n k, ‖B n k‖ ≤ 1) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ t ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 n ∈ S t, f t n * A (h t) n * B n (k t)‖ := by
  obtain ⟨C, hC, habsorb⟩ := exists_absorb_missing_coordinate_error 2
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT G H hH S hS h k f hf hcorr
  obtain ⟨F, hF, hdep, H', hsub, hH', hdense, hfixed⟩ :=
    habsorb T hT H hH S hS (fun t n => ![h t, n, k t]) f hf hcorr
  let A (h n : ℤ) := F 2 ![h, n, 0]
  let B (n k : ℤ) := F 0 ![0, n, k]
  have hzero (h n k : ℤ) : F 0 ![h, n, k] = F 0 ![0, n, k] := by
    apply hdep
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · rfl
  have hone (h n k : ℤ) : F 1 ![h, n, k] = F 1 ![h, 0, k] := by
    apply hdep
    intro i hi
    fin_cases i
    · rfl
    · exact (hi rfl).elim
    · rfl
  have htwo (h n k : ℤ) : F 2 ![h, n, k] = F 2 ![h, n, 0] := by
    apply hdep
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  refine ⟨A, B, (fun h n => hF 2 _), (fun n k => hF 0 _), H', hsub, hH', hdense, ?_⟩
  intro t ht
  have heq : (𝔼 n ∈ S t, f t n * ∏ i, F i ![h t, n, k t]) =
      (𝔼 n ∈ S t, f t n * A (h t) n * B n (k t)) * F 1 ![h t, 0, k t] := by
    rw [Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro n _
    rw [Fin.prod_univ_three, hzero, hone, htwo]
    dsimp only [A, B]
    ring
  have hc := hfixed t ht
  rw [heq, norm_mul] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left (hF 1 _) (norm_nonneg _)).trans_eq (mul_one _))

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_cubic_trilinear_derivative_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) p),
      ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
        V.dim ≤ 8 * W.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) = V.eval k x) ∧
        NativeIntegerVectorEquivalence 2 ((p + C) ^ C) W.eval (fun k x => V.eval k (fun j => x j.1)) ∧
        NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
          (fun a : Fin W.outputDim × Fin W.outputDim => fun x : Fin 3 → ℤ =>
            W.eval a.1 (correlationInput (x 0) (x 1)) *
              star (W.eval a.2 (correlationInput (x 0) (x 1 + x 2))))
          (fun a : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim => fun x : Fin 3 → ℤ =>
            star ((V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 2)) *
              V.eval a.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1))) *
                V.eval a.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2)))) := by
  obtain ⟨A, _, hmulti⟩ := exists_symmetric_multilinearization 2
  obtain ⟨B, _, htranslate⟩ := exists_cubic_translation_equivalence
  obtain ⟨D, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  obtain ⟨F, _, hcancel⟩ := NativeIntegerVectorEquivalence.exists_cancel_left_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let T := (U + Polynomial.C B) ^ B
  let R := U + T + 2
  let S := (R + Polynomial.C D) ^ D
  let P := 3 * U + S + 2
  let G := (P + Polynomial.C F) ^ F
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + T + S + P + G)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let u := (p + A) ^ A
  let t := (u + B) ^ B
  let r := u + t + 2
  let s := (r + D) ^ D
  let v := 3 * u + s + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hG : 0 ≤ (v + F) ^ F := by positivity
  have hsum : u + t + s + v + (v + F) ^ F ≤ (p + C) ^ C := by
    simpa [X, U, T, R, S, P, G, u, t, r, s, v, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u ≤ (p + C) ^ C := by linarith
  have hfinal : (v + F) ^ F ≤ (p + C) ^ C := by linarith
  obtain ⟨V, hdim, hsymm, E⟩ := hmulti (mixedCorrelationDegree 2)
    (by rw [Fin.sum_univ_two]; rfl) W
  let base : Fin 2 → ((Fin 3 → ℤ) →+ ℤ) := fun j => {
    toFun := fun x => correlationInput (x 0) (x 1) j
    map_zero' := by fin_cases j <;> rfl
    map_add' := fun x y => by fin_cases j <;> rfl }
  let shifted : Fin 2 → ((Fin 3 → ℤ) →+ ℤ) := fun j => {
    toFun := fun x => correlationInput (x 0) (x 1 + x 2) j
    map_zero' := by fin_cases j <;> rfl
    map_add' := fun x y => by
      fin_cases j
      · rfl
      · change (x 1 + y 1) + (x 2 + y 2) = (x 1 + x 2) + (y 1 + y 2)
        ring }
  have E₀ : NativeIntegerVectorEquivalence 2 u
      (fun i => fun x : Fin 3 → ℤ => W.eval i (correlationInput (x 0) (x 1)))
      (fun k x => V.eval k (cubicTrilinearInput (x 0) (x 1) (x 1))) := by
    have E' := E.linearPullbackHom base
    change NativeIntegerVectorEquivalence 2 u
      (fun i => fun x : Fin 3 → ℤ => W.eval i (correlationInput (x 0) (x 1)))
      (fun k x => V.eval k (fun j => correlationInput (x 0) (x 1) j.1)) at E'
    simpa only [← cubicTrilinearInput_diagonal] using E'
  have E₁ : NativeIntegerVectorEquivalence 2 u
      (fun i => fun x : Fin 3 → ℤ => W.eval i (correlationInput (x 0) (x 1 + x 2)))
      (fun k x => V.eval k (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2))) := by
    have E' := E.linearPullbackHom shifted
    change NativeIntegerVectorEquivalence 2 u
      (fun i => fun x : Fin 3 → ℤ => W.eval i (correlationInput (x 0) (x 1 + x 2)))
      (fun k x => V.eval k (fun j => correlationInput (x 0) (x 1 + x 2) j.1)) at E'
    simpa only [← cubicTrilinearInput_diagonal] using E'
  have hE := htrans hr (E₁.mono (by dsimp [r]; linarith))
    ((htranslate V).mono (by dsimp [r]; linarith))
    (fun x => V.unit_eval (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2)))
  have hdim₃ : (Fintype.card (Fin V.outputDim × Fin V.outputDim × Fin V.outputDim) : ℝ) ≤ Real.exp v := by
    have heq : (Fintype.card (Fin V.outputDim × Fin V.outputDim × Fin V.outputDim) : ℝ) =
        (V.outputDim : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [heq]
    calc
      _ ≤ Real.exp u ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) V.output_bound 3
      _ = Real.exp (3 * u) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp v := Real.exp_le_exp.mpr (by dsimp [v]; linarith)
  have hderiv := hcancel
    (d := fun a : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim => fun x : Fin 3 → ℤ =>
      (V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 2)) *
        V.eval a.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1))) *
          V.eval a.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2)))
    hv (E₀.mono (by change u ≤ 3 * u + s + 2; linarith))
    (hE.mono (by change s ≤ 3 * u + s + 2; linarith))
    (fun x => V.unit_eval (cubicTrilinearInput (x 0) (x 1) (x 1))) hdim₃
  refine ⟨V.mono huC, ?_, hsymm, E.mono huC, hderiv.mono hfinal⟩
  change V.dim ≤ 8 * W.dim
  exact hdim

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def cubicMixedDerivative {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) p)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 3 → ℤ) : ℂ :=
  W.eval a.1 (correlationInput (x 0) (x 1)) *
    star (W.eval a.2 (correlationInput (x 0) (x 1 + x 2)))

noncomputable def cubicTrilinearTriple {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (a : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim) (x : Fin 3 → ℤ) : ℂ :=
  star ((V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 2)) *
    V.eval a.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1))) *
      V.eval a.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2)))

theorem cubicTrilinearTriple_unit {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (x : Fin 3 → ℤ) : ∑ a, ‖V.cubicTrilinearTriple a x‖ ^ 2 = 1 := by
  simp only [cubicTrilinearTriple, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, V.unit_eval, mul_one]

theorem cubic_trilinear_sample_correlation {p q r v : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) p)
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) q)
    (E : NativeIntegerVectorEquivalence 2 r W.cubicMixedDerivative V.cubicTrilinearTriple)
    (S : Finset ℤ) (h k : ℤ) (i j : Fin W.outputDim) (f : ℤ → ℂ)
    (hcorr : Real.exp (-v) ≤ ‖𝔼 n ∈ S, f n *
      star (W.eval i (correlationInput h n) * star (W.eval j (correlationInput h (n + k))))‖) :
    ∃ (a : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim)
      (l : Fin (E.selectedExpansion (i, j) a).count),
      Real.exp (-(v + 2 * r)) ≤ ‖𝔼 n ∈ S,
        f n * (V.eval a.1 (cubicTrilinearInput h n k) *
          V.eval a.2.1 (cubicTrilinearInput h k n)) *
            star (((E.selectedExpansion (i, j) a).test l).eval ![h, n, k])‖ := by
  obtain ⟨a, l, hal⟩ := E.transfer_sample_correlation S (fun n => ![h, n, k]) (i, j) f
    (fun n _ => V.cubicTrilinearTriple_unit _) (by
      simpa only [cubicMixedDerivative, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hcorr)
  let T := (E.selectedExpansion (i, j) a).test l
  let F (n : ℤ) := f n * (V.eval a.1 (cubicTrilinearInput h n k) *
    V.eval a.2.1 (cubicTrilinearInput h k n)) * star (T.eval ![h, n, k])
  have heq : (𝔼 n ∈ S, f n * star (V.cubicTrilinearTriple a ![h, n, k]) *
      star (T.eval ![h, n, k])) =
      (𝔼 n ∈ S, F n) * V.eval a.2.2 (cubicTrilinearInput h k k) := by
    rw [Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro n _
    simp only [F, cubicTrilinearTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_star]
    ring
  change Real.exp (-(v + 2 * r)) ≤ ‖𝔼 n ∈ S,
    f n * star (V.cubicTrilinearTriple a ![h, n, k]) * star (T.eval ![h, n, k])‖ at hal
  rw [heq, norm_mul] at hal
  refine ⟨a, l, hal.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (V.norm_eval _ _) (norm_nonneg _)).trans_eq (mul_one _)

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_cubic_trilinear_intervals :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
          ∃ E : NativeIntegerVectorEquivalence 2 r M.cubicMixedDerivative V.cubicTrilinearTriple,
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2 ∈ H ∧ ∃ (branch : Bool) (a len : ℕ),
                0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                ∃ (b : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim)
                  (l : Fin (E.selectedExpansion (i, i) b).count),
                  Real.exp (-((p + C) ^ C)) ≤
                    ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                      multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                        (V.eval b.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
                          V.eval b.2.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch))) *
                            star (((E.selectedExpansion (i, i) b).test l).eval
                              ![(t.2.val : ℤ), n, cyclicBranchOffset t.1 branch])‖ := by
  obtain ⟨A, _, hinterval⟩ := exists_cubic_exchanged_intervals
  obtain ⟨B, _, hcompare⟩ := NativeMultidegreeNilcharacter.exists_cubic_trilinear_derivative_equivalence
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  let R := (P + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + 3 * R + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + A) ^ A
  let r := (q + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : q + 3 * r + 2 ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  have htransferC : q + 2 * r ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hHdense, M, i, χ, hcorr, Q, hQ, hQdense, hQcorr⟩ :=
    hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  obtain ⟨V, hdim, hsymm, hdiag, hderiv⟩ := hcompare M
  let E : NativeIntegerVectorEquivalence 2 r M.cubicMixedDerivative V.cubicTrilinearTriple := hderiv
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hrC, ?_, hsymm, hdiag.mono hrC,
    r, hr, hrC, E, i, χ, ?_, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (sq_nonneg _)).trans hQdense
  · intro t ht
    obtain ⟨htH, branch, a, len, hlen, hlenN, hshort, hc, hvolume⟩ := hQcorr t ht
    obtain ⟨b, l, hbl⟩ := M.cubic_trilinear_sample_correlation V E
      (Finset.Ico (a : ℤ) (a + len)) (t.2.val : ℤ) (cyclicBranchOffset t.1 branch) i i
      (fun n => multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N)) hc
    refine ⟨htH, branch, a, len, hlen, hlenN, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvolume, b, l, ?_⟩
    have hswap (n : ℤ) := V.eval_cubicTrilinearInput_swap hsymm b.2.1
      (t.2.val : ℤ) (cyclicBranchOffset t.1 branch) n
    have hfinal := (Real.exp_le_exp.mpr (neg_le_neg htransferC)).trans hbl
    simp_rw [hswap] at hfinal
    exact hfinal

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_cubic_fixed_trilinear_intervals :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
          ∃ E : NativeIntegerVectorEquivalence 2 r M.cubicMixedDerivative V.cubicTrilinearTriple,
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (b : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim)
              (l : Fin (E.selectedExpansion (i, i) b).count),
            ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2 ∈ H ∧ ∃ a len : ℕ,
                0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                Real.exp (-((p + C) ^ C)) ≤
                  ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                    multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                      (V.eval b.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
                        V.eval b.2.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch))) *
                          star (((E.selectedExpansion (i, i) b).test l).eval
                            ![(t.2.val : ℤ), n, cyclicBranchOffset t.1 branch])‖ := by
  obtain ⟨A, _, hinterval⟩ := exists_cubic_trilinear_intervals
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : 3 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, r, hr, hrq, E,
    i, χ, hcorr, Q, hQ, hQdense, hQcorr⟩ :=
    hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let K := Σ b : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim,
    Fin (E.selectedExpansion (i, i) b).count
  let R (t : ZMod N × ZMod N) (_ : Unit) (c : Bool × K) : Prop :=
    t.2 ∈ H ∧ ∃ a len : ℕ,
      0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
        ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
          multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
            (V.eval c.2.1.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 c.1)) *
              V.eval c.2.1.2.1 (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 c.1))) *
                star (((E.selectedExpansion (i, i) c.2.1).test c.2.2).eval
                  ![(t.2.val : ℤ), n, cyclicBranchOffset t.1 c.1])‖
  have hchoice : ∀ t ∈ Q, ∀ u, ∃ c, R t u c := by
    intro t ht _
    obtain ⟨htH, branch, a, len, hlen, hNlen, hshort, hvol, b, l, hcor⟩ := hQcorr t ht
    exact ⟨(branch, ⟨b, l⟩), htH, a, len, hlen, hNlen, hshort, hvol, hcor⟩
  have hK : (Fintype.card K : ℝ) ≤ Real.exp (2 * r) := by
    simp only [K, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      _ ≤ ∑ _b : Fin V.outputDim × Fin V.outputDim × Fin V.outputDim, Real.exp r :=
        Finset.sum_le_sum fun b _ => (E.selectedExpansion (i, i) b).count_bound
      _ = (Fintype.card (Fin V.outputDim × Fin V.outputDim × Fin V.outputDim) : ℝ) * Real.exp r := by simp
      _ ≤ Real.exp r * Real.exp r := mul_le_mul_of_nonneg_right E.right_dimension (Real.exp_nonneg _)
      _ = Real.exp (2 * r) := by rw [← Real.exp_add]; congr 1; ring
  have hcount : (Fintype.card (Bool × K) : ℝ) ≤ Real.exp (2 * q + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ Real.exp 1 * Real.exp (2 * r) := mul_le_mul
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (1 + 2 * r) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨c, S, hSQ, hS, hSdense, hfixed⟩ := exists_large_fixed_choices Q hQ R hchoice hcount
  have hsize : Real.exp (-(2 * q + 1)) * (Q.card : ℝ) ≤ (S.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hSdense
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    r, hr, hrq.trans hqC, E, i, χ, ?_, (c ()).1, (c ()).2.1, (c ()).2.2, S, hS, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · calc
      _ ≤ Real.exp (-(3 * q + 1)) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
      _ = Real.exp (-(2 * q + 1)) * (Real.exp (-q) * (N : ℝ) ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(2 * q + 1)) * (Q.card : ℝ) :=
        mul_le_mul_of_nonneg_left hQdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨htH, a, len, hlen, hNlen, hshort, hvol, hcor⟩ := hfixed t ht ()
    exact ⟨htH, a, len, hlen, hNlen, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hcor⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_cubic_separated_intervals :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (A B : ℤ → ℤ → ℂ),
              (∀ h n, ‖A h n‖ ≤ 1) ∧ (∀ n k, ‖B n k‖ ≤ 1) ∧
              ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
                Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
                ∀ t ∈ Q, t.2 ∈ H ∧ ∃ a len : ℕ,
                  0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                  Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                  Real.exp (-((p + C) ^ C)) ≤
                    ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                      (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                        (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
                          V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)))) *
                            A (t.2.val : ℤ) n * B n (cyclicBranchOffset t.1 branch)‖ := by
  obtain ⟨a, _, hinterval⟩ := exists_cubic_fixed_trilinear_intervals
  obtain ⟨b, _, habsorb⟩ := exists_absorb_cubic_error
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : q + r + 2 ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hr, hsum]
  have hrC : r ≤ (p + C) ^ C := by linarith only [hq, hsum]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, u, hu, huq, E,
    i, χ, hcorr, branch, v, l, Q, hQ, hQdense, hQcorr⟩ :=
    hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let T := (E.selectedExpansion (i, i) v).test l
  have hT : T.ComplexityLE q := ((E.selectedExpansion (i, i) v).complexity l).mono huq
  have hdata (t : Q) := hQcorr t.val t.property
  choose hmem start len hlen hend hshort hvol hcor using hdata
  let I (t : Q) := Finset.Ico (start t : ℤ) (start t + len t)
  let F (t : Q) (n : ℤ) :=
    multiplicativeDerivative (multiplicativeDerivative f t.val.1) t.val.2 (n : ZMod N) *
      (V.eval v.1 (cubicTrilinearInput (t.val.2.val : ℤ) n (cyclicBranchOffset t.val.1 branch)) *
        V.eval v.2.1 (cubicTrilinearInput (t.val.2.val : ℤ) n (cyclicBranchOffset t.val.1 branch)))
  let : Nonempty Q := hQ.to_subtype
  have hI (t : Q) : (I t).Nonempty := Finset.nonempty_Ico.mpr (by
    have hh := hlen t
    change (start t : ℤ) < start t + len t
    omega)
  have hF (t : Q) (n : ℤ) : ‖F t n‖ ≤ 1 := by
    simp only [F, norm_mul]
    exact (mul_le_of_le_one_left (by positivity)
      (multiplicativeDerivative_norm_le_one _ (multiplicativeDerivative_norm_le_one f hf t.val.1)
        t.val.2 _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval _ _)).trans (V.norm_eval _ _))
  obtain ⟨A, B, hA, hB, S, _, hS, hSdense, hScor⟩ :=
    habsorb T hT Finset.univ Finset.univ_nonempty I (fun t _ => hI t)
      (fun t => (t.val.2.val : ℤ)) (fun t => cyclicBranchOffset t.val.1 branch) F
      (fun t _ n _ => hF t n) (fun t _ => hcor t)
  let e : Q ↪ ZMod N × ZMod N := ⟨Subtype.val, Subtype.val_injective⟩
  let Q' := S.map e
  have hQ' : Q'.Nonempty := hS.map
  have hsize : Real.exp (-r) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := by
    simpa only [Q', Finset.card_map, Finset.card_univ, Fintype.card_coe] using hSdense
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono (huq.trans hqC), i, χ, ?_, branch, v.1, v.2.1, A, B, hA, hB, Q', hQ', ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · calc
      _ ≤ Real.exp (-(q + r)) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hsum])) (sq_nonneg _)
      _ = Real.exp (-r) * (Real.exp (-q) * (N : ℝ) ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-r) * (Q.card : ℝ) := mul_le_mul_of_nonneg_left hQdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact ⟨hmem t', start t', len t', hlen t', hend t', hshort t',
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hvol t'),
      (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans (hScor t' ht')⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_common_interval :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (A B : ℤ → ℤ → ℂ),
              (∀ h n, ‖A h n‖ ≤ 1) ∧ (∀ n k, ‖B n k‖ ≤ 1) ∧
              ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
                  Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
                  ∀ t ∈ Q, t.2 ∈ H ∧ Real.exp (-((p + C) ^ C)) ≤
                    ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                      (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
                        (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
                          V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)))) *
                            A (t.2.val : ℤ) n * B n (cyclicBranchOffset t.1 branch)‖ := by
  obtain ⟨c, _, hseparated⟩ := exists_cubic_separated_intervals
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (5 * P + 12)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : 5 * q + 12 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have hgridC : 2 * q + 8 ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have hcC : q + 1 ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have hdC : 5 * q + 10 ≤ (p + C) ^ C := by linarith only [hsum]
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', A, B, hA, hB, Q, hQ, hQdense, hQcorr⟩ :=
    hseparated hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  have hdata (t : Q) := hQcorr t.val t.property
  choose hmem start len hlen hend hshort hvol hcor using hdata
  let F (t : Q) (n : ℤ) :=
    (multiplicativeDerivative (multiplicativeDerivative f t.val.1) t.val.2 (n : ZMod N) *
      (V.eval i' (cubicTrilinearInput (t.val.2.val : ℤ) n (cyclicBranchOffset t.val.1 branch)) *
        V.eval j' (cubicTrilinearInput (t.val.2.val : ℤ) n (cyclicBranchOffset t.val.1 branch)))) *
          A (t.val.2.val : ℤ) n * B n (cyclicBranchOffset t.val.1 branch)
  let : Nonempty Q := hQ.to_subtype
  have hF (t : Q) (n : ℤ) : ‖F t n‖ ≤ 1 := by
    simp only [F, norm_mul]
    have hderiv := multiplicativeDerivative_norm_le_one _
      (multiplicativeDerivative_norm_le_one f hf t.val.1) t.val.2 (n : ZMod N)
    have hv := (mul_le_of_le_one_left (norm_nonneg _)
      (V.norm_eval i' (cubicTrilinearInput (t.val.2.val : ℤ) n
        (cyclicBranchOffset t.val.1 branch)))).trans
        (V.norm_eval j' (cubicTrilinearInput (t.val.2.val : ℤ) n (cyclicBranchOffset t.val.1 branch)))
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (by positivity) hderiv).trans hv)).trans (hA _ _))).trans (hB _ _)
  obtain ⟨S, _, hS, hSdense, a, d, hd, had, hshortd, hvold, hScor⟩ :=
    exists_common_integer_interval hq ((Real.exp_le_exp.mpr hgridC).trans hN)
      Finset.univ Finset.univ_nonempty start len (fun t _ => hend t) (fun t _ => hshort t)
      (fun t _ => (le_div_iff₀ hNpos).mp (hvol t)) F (fun t _ n => hF t n) (fun t _ => hcor t)
  let e : Q ↪ ZMod N × ZMod N := ⟨Subtype.val, Subtype.val_injective⟩
  let Q' := S.map e
  have hQ' : Q'.Nonempty := hS.map
  have hsize : Real.exp (-(4 * q + 10)) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := by
    simpa only [Q', Finset.card_map, Finset.card_univ, Fintype.card_coe] using hSdense
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', A, B, hA, hB, a, d, hd, had, hshortd, ?_, Q', hQ', ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · apply (le_div_iff₀ hNpos).mpr
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcC))
      hNpos.le).trans hvold
  · calc
      _ ≤ Real.exp (-(5 * q + 10)) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hdC)) (sq_nonneg _)
      _ = Real.exp (-(4 * q + 10)) * (Real.exp (-q) * (N : ℝ) ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(4 * q + 10)) * (Q.card : ℝ) :=
        mul_le_mul_of_nonneg_left hQdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact ⟨hmem t', (Real.exp_le_exp.mpr (neg_le_neg hcC)).trans (hScor t' ht')⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_positive_trilinear :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (A B D : ℤ → ℤ → ℂ),
              (∀ h n, ‖A h n‖ ≤ 1) ∧ (∀ n k, ‖B n k‖ ≤ 1) ∧ (∀ h k, ‖D h k‖ ≤ 1) ∧
              ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                Real.exp (-((p + C) ^ C)) ≤
                  (𝔼 t : ZMod N × ZMod N, 𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
                    f ((n + (t.2.val : ℤ) + cyclicBranchOffset t.1 branch : ℤ) : ZMod N) *
                      (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
                        V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch))) *
                          A (t.2.val : ℤ) n * B n (cyclicBranchOffset t.1 branch) *
                            D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch)).re := by
  obtain ⟨c, _, hcommon⟩ := exists_cubic_common_interval
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : 2 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have htwo : 2 * q ≤ (p + C) ^ C := by linarith only [hsum]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', A₀, B₀, hA₀, hB₀, a, len, hlen, hend, hshort, hvol, Q, _, hQdense, hQcorr⟩ :=
    hcommon hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  obtain ⟨A, B, hA, hB, habsorb⟩ := exists_cubic_diagonal_weights f hf A₀ B₀ hA₀ hB₀
  let F (t : ZMod N × ZMod N) (n : ℤ) :=
    f ((n + (t.2.val : ℤ) + cyclicBranchOffset t.1 branch : ℤ) : ZMod N) *
      (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
        V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch))) *
          A (t.2.val : ℤ) n * B n (cyclicBranchOffset t.1 branch)
  have heq (t : ZMod N × ZMod N) (n : ℤ) :
      (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 (n : ZMod N) *
        (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
          V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)))) *
            A₀ (t.2.val : ℤ) n * B₀ n (cyclicBranchOffset t.1 branch) = F t n := by
    simpa only [F, cyclicBranchOffset_zmod, Int.cast_natCast, ZMod.natCast_zmod_val] using
      habsorb (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)
        (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
          V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)))
  have hrow (t : ZMod N × ZMod N) (ht : t ∈ Q) :
      Real.exp (-q) ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F t n‖ := by
    simpa only [heq] using (hQcorr t ht).2
  have hdensity : Real.exp (-q) * Fintype.card (ZMod N × ZMod N) ≤ (Q.card : ℝ) := by
    simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two] using hQdense
  obtain ⟨w, hw, _, hpositive⟩ := exists_dense_row_phase_alignment Q
    (Finset.Ico (a : ℤ) (a + len)) F (Real.exp_nonneg (-q)) hdensity hrow
  let D (h k : ℤ) := w ((k : ZMod N), (h : ZMod N))
  have hD (t : ZMod N × ZMod N) :
      D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch) = w t := by
    simp only [D, cyclicBranchOffset_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hscore : Real.exp (-(2 * q)) ≤
      (𝔼 t, 𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), w t * F t n).re := by
    have hpow : Real.exp (-(2 * q)) = Real.exp (-q) * Real.exp (-q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpow]
    exact hpositive
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', A, B, D, hA, hB, (fun h k => hw _),
    a, len, hlen, hend, hshort, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvol
  · change Real.exp (-((p + C) ^ C)) ≤
      (𝔼 t, 𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        F t n * D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch)).re
    simpa only [hD, mul_comm] using (Real.exp_le_exp.mpr (neg_le_neg htwo)).trans hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_cyclic_positive_trilinear :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (A B D : ℤ → ℤ → ℂ),
              (∀ h n, ‖A h n‖ ≤ 1) ∧ (∀ n k, ‖B n k‖ ≤ 1) ∧ (∀ h k, ‖D h k‖ ≤ 1) ∧
              ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
                Real.exp (-((p + C) ^ C)) ≤ (len : ℝ) / N ∧
                (∀ h n : ℤ, (n : ZMod N) ∉ cyclicInterval (a : ZMod N) len → A h n = 0) ∧
                Real.exp (-((p + C) ^ C)) ≤
                  (𝔼 t : ZMod N × ZMod N, 𝔼 n : ZMod N,
                    f (n + t.2 + t.1) *
                      (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) (n.val : ℤ) (cyclicBranchOffset t.1 branch)) *
                        V.eval j' (cubicTrilinearInput (t.2.val : ℤ) (n.val : ℤ) (cyclicBranchOffset t.1 branch))) *
                          A (t.2.val : ℤ) (n.val : ℤ) * B (n.val : ℤ) (cyclicBranchOffset t.1 branch) *
                            D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch)).re := by
  obtain ⟨c, _, hinterval⟩ := exists_cubic_positive_trilinear
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  classical
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : 2 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have htwo : 2 * q ≤ (p + C) ^ C := by linarith only [hsum]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', A, B, D, hA, hB, hD, a, len, hlen, hend, hshort, hvol, hpositive⟩ :=
    hinterval hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let I := cyclicInterval (a : ZMod N) len
  let A' (h n : ℤ) := A h n * finiteIndicator I (n : ZMod N)
  let F (t : ZMod N × ZMod N) (n : ℤ) :=
    f ((n + (t.2.val : ℤ) + cyclicBranchOffset t.1 branch : ℤ) : ZMod N) *
      (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch)) *
        V.eval j' (cubicTrilinearInput (t.2.val : ℤ) n (cyclicBranchOffset t.1 branch))) *
          A (t.2.val : ℤ) n * B n (cyclicBranchOffset t.1 branch) *
            D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch)
  let G (t : ZMod N × ZMod N) (n : ZMod N) :=
    f (n + t.2 + t.1) *
      (V.eval i' (cubicTrilinearInput (t.2.val : ℤ) (n.val : ℤ) (cyclicBranchOffset t.1 branch)) *
        V.eval j' (cubicTrilinearInput (t.2.val : ℤ) (n.val : ℤ) (cyclicBranchOffset t.1 branch))) *
          A' (t.2.val : ℤ) (n.val : ℤ) * B (n.val : ℤ) (cyclicBranchOffset t.1 branch) *
            D (t.2.val : ℤ) (cyclicBranchOffset t.1 branch)
  have hrow (t : ZMod N × ZMod N) : (𝔼 n, G t n) =
      (((len : ℝ) / N : ℝ) : ℂ) * (𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F t n) := by
    calc
      _ = 𝔼 n : ZMod N, finiteIndicator I n * F t (n.val : ℤ) := by
        apply Finset.expect_congr rfl
        intro n _
        simp only [G, F, A', Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
          cyclicBranchOffset_zmod]
        ring
      _ = _ := cyclicInterval_zeroExtension_average a len hend hshort (F t)
  have hmean : (𝔼 t, 𝔼 n, G t n).re =
      (len : ℝ) / N * (𝔼 t, 𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F t n).re := by
    simp_rw [hrow]
    rw [← Finset.mul_expect]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', A', B, D, ?_, hB, hD,
    a, len, hlen, hend, hshort, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · intro h n
    dsimp only [A']
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA h n)).trans (finiteIndicator_norm_le_one I _)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hvol
  · intro h n hn
    simp only [A', I, finiteIndicator, hn, ite_false, mul_zero]
  · change Real.exp (-((p + C) ^ C)) ≤ (𝔼 t, 𝔼 n, G t n).re
    rw [hmean]
    calc
      _ ≤ Real.exp (-(2 * q)) := Real.exp_le_exp.mpr (neg_le_neg htwo)
      _ = Real.exp (-q) * Real.exp (-q) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hvol hpositive (Real.exp_nonneg _) (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def NativeMultidegreeNilcharacter.cubicCyclicPair {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    {N : ℕ} [NeZero N] (branch : Bool) (i j : Fin V.outputDim) (h n k : ZMod N) : ℂ :=
  V.eval i (cubicTrilinearInput (h.val : ℤ) (n.val : ℤ) (cyclicBranchOffset k branch)) *
    V.eval j (cubicTrilinearInput (h.val : ℤ) (n.val : ℤ) (cyclicBranchOffset k branch))

theorem exists_cubic_reflected_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (z : ZMod N)
              (b : (ZMod N × ZMod N) → ZMod N → ℂ), (∀ t h, ‖b t h‖ ≤ 1) ∧
              let K := V.cubicCyclicPair branch i' j'
              Real.exp (-((p + C) ^ C)) ≤
                (𝔼 t : ZMod N × ZMod N, 𝔼 h, 𝔼 h',
                  (K h (z - h - h') t.1 * star (K h (z - h - h') t.2)) *
                    star (K h' (z - h - h') t.1 * star (K h' (z - h - h') t.2)) *
                      b t h * star (b t h')).re := by
  obtain ⟨c, _, hcyclic⟩ := exists_cubic_cyclic_positive_trilinear
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (4 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hsum : 4 * q + 2 ≤ (p + C) ^ C := by
    simpa [P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have hfour : 4 * q ≤ (p + C) ^ C := by linarith only [hsum]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', A, B, D, hA, hB, hD, a, len, hlen, hend, hshort, hvol,
    hsupport, hpositive⟩ := hcyclic hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let K := V.cubicCyclicPair (N := N) branch i' j'
  let A' (h n : ZMod N) := A (h.val : ℤ) (n.val : ℤ)
  let B' (n k : ZMod N) := B (n.val : ℤ) (cyclicBranchOffset k branch)
  let D' (h k : ZMod N) := D (h.val : ℤ) (cyclicBranchOffset k branch)
  have hinput : Real.exp (-q) ≤
      ‖𝔼 k, 𝔼 h, 𝔼 n, f (n + h + k) * K h n k * A' h n * B' n k * D' h k‖ := by
    simpa only [expect_prod_split, K, NativeMultidegreeNilcharacter.cubicCyclicPair,
      A', B', D'] using hpositive.trans (Complex.re_le_norm _)
  obtain ⟨z, b, hb, hreflect⟩ := exists_cubic_reflected_correlation K f A' B' D' hf
    (fun h n => hA _ _) (fun n k => hB _ _) (fun h k => hD _ _)
  have hbound := (pow_le_pow_left₀ (Real.exp_nonneg (-q)) hinput 4).trans hreflect
  have hpower : Real.exp (-q) ^ 4 = Real.exp (-(4 * q)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpower] at hbound
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', z, b, hb, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hfour)).trans hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def NativeMultidegreeNilcharacter.cubicIntegerPair {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (i j : Fin V.outputDim) (h n k : ℤ) : ℂ :=
  V.eval i (cubicTrilinearInput h n k) * V.eval j (cubicTrilinearInput h n k)

theorem exists_cubic_unwrapped_reflection :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (z : ZMod N) (carry : Fin 3)
              (A B : (ZMod N × ZMod N) → ℤ → ℂ),
              (∀ t h, ‖A t h‖ ≤ 1) ∧ (∀ t h, ‖B t h‖ ≤ 1) ∧
              let K := V.cubicIntegerPair i' j'
              let c : ℤ := z.val + (carry.val : ℤ) * N
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 t : ZMod N × ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
                  (K h.val (c - h.val - h'.val) (cyclicBranchOffset t.1 branch) *
                    star (K h.val (c - h.val - h'.val) (cyclicBranchOffset t.2 branch))) *
                    star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset t.1 branch) *
                      star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset t.2 branch))) *
                        A t h.val * B t h'.val‖ := by
  obtain ⟨c, _, hreflection⟩ := exists_cubic_reflected_model
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * P + 10)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hcost : 2 * q + 10 ≤ (p + C) ^ C := by
    simpa [P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hcost]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', z, b, hb, hreflect⟩ :=
    hreflection hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let K := V.cubicIntegerPair i' j'
  let R (t : ZMod N × ZMod N) (h n : ℤ) :=
    K h n (cyclicBranchOffset t.1 branch) * star (K h n (cyclicBranchOffset t.2 branch))
  have hK (h n k : ℤ) : ‖K h n k‖ ≤ 1 := by
    dsimp only [K, NativeMultidegreeNilcharacter.cubicIntegerPair]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval _ _)).trans (V.norm_eval _ _)
  have hR (t : ZMod N × ZMod N) (h n : ℤ) : ‖R t h n‖ ≤ 1 := by
    dsimp only [R]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hK _ _ _)).trans (hK _ _ _)
  have hc : Real.exp (-q) ≤ ‖𝔼 t, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
      R t h.val (z - h - h').val * star (R t h'.val (z - h - h').val) *
        b t h * star (b t h')‖ := by
    simpa only [R, K, NativeMultidegreeNilcharacter.cubicIntegerPair,
      NativeMultidegreeNilcharacter.cubicCyclicPair] using hreflect.trans (Complex.re_le_norm _)
  obtain ⟨carry, A, B, hA, hB, hunwrapped⟩ :=
    exists_unwrapped_family_reflected_correlation hq R R hR hR z b hb hc
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', z, carry, A, B, hA, hB, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hunwrapped

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_anchored_reflection :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim) (z : ZMod N) (carry : Fin 3)
              (A B : ZMod N → ℤ → ℂ) (D : ℤ → ℤ → ℂ),
              (∀ k h, ‖A k h‖ ≤ 1) ∧ (∀ k h, ‖B k h‖ ≤ 1) ∧ (∀ h h', ‖D h h'‖ ≤ 1) ∧
              let K := V.cubicIntegerPair i' j'
              let c : ℤ := z.val + (carry.val : ℤ) * N
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 k : ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
                  K h.val (c - h.val - h'.val) (cyclicBranchOffset k branch) *
                    star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset k branch)) *
                      A k h.val * B k h'.val * D h.val h'.val‖ := by
  obtain ⟨C, hC, hunwrap⟩ := exists_cubic_unwrapped_reflection
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', z, carry, A, B, hA, hB, hunwrapped⟩ := hunwrap hp hN f hf hGowers
  let K := V.cubicIntegerPair i' j'
  let c : ℤ := z.val + (carry.val : ℤ) * N
  let F (k k' : ZMod N) := 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
    (K h.val (c - h.val - h'.val) (cyclicBranchOffset k branch) *
      star (K h.val (c - h.val - h'.val) (cyclicBranchOffset k' branch))) *
      star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset k branch) *
        star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset k' branch))) *
          A (k, k') h.val * B (k, k') h'.val
  change Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 t : ZMod N × ZMod N, F t.1 t.2‖ at hunwrapped
  rw [expect_prod_split, Finset.expect_comm] at hunwrapped
  have hmean : Real.exp (-((p + C) ^ C)) ≤ 𝔼 k', ‖𝔼 k, F k k'‖ :=
    hunwrapped.trans (RCLike.norm_expect_le (K := ℂ))
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  let A' (k : ZMod N) (h : ℤ) := A (k, k₀) h
  let B' (k : ZMod N) (h : ℤ) := B (k, k₀) h
  let D (h h' : ℤ) := star (K h (c - h - h') (cyclicBranchOffset k₀ branch)) *
    K h' (c - h - h') (cyclicBranchOffset k₀ branch)
  have hK (h n k : ℤ) : ‖K h n k‖ ≤ 1 := by
    dsimp only [K, NativeMultidegreeNilcharacter.cubicIntegerPair]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval _ _)).trans (V.norm_eval _ _)
  have heq : (𝔼 k, F k k₀) =
      𝔼 k : ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
        K h.val (c - h.val - h'.val) (cyclicBranchOffset k branch) *
          star (K h'.val (c - h.val - h'.val) (cyclicBranchOffset k branch)) *
            A' k h.val * B' k h'.val * D h.val h'.val := by
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro h _
    apply Finset.expect_congr rfl
    intro h' _
    simp only [A', B', D, star_mul, star_star]
    ring
  refine ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', z, carry, A', B', D, (fun k h => hA _ _), (fun k h => hB _ _), ?_, ?_⟩
  · intro h h'
    dsimp only [D]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hK _ _ _)).trans (hK _ _ _)
  · rwa [heq] at hk₀

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_antisymmetric_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim × Fin V.outputDim) (A B D : ℤ → ℤ → ℂ),
              (∀ h k, ‖A h k‖ ≤ 1) ∧ (∀ h k, ‖B h k‖ ≤ 1) ∧ (∀ h y, ‖D h y‖ ≤ 1) ∧
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 k : ZMod N, 𝔼 h : ZMod N, 𝔼 y : ZMod N,
                  V.cubicAntisymmetricPair i' j' h.val y.val (cyclicBranchOffset k branch) *
                    A h.val (cyclicBranchOffset k branch) *
                      B y.val (cyclicBranchOffset k branch) * D h.val y.val‖ := by
  obtain ⟨a, _, hanchor⟩ := exists_cubic_anchored_reflection
  obtain ⟨b, _, htransfer⟩ := exists_cubic_antisymmetric_transfer
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hsum : q + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqb : 0 ≤ (q + b) ^ b := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith only [hsum, hqb]
  have hfinal : (q + b) ^ b ≤ (p + C) ^ C := by linarith only [hsum, hq]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i₀, j₀, z₀, carry, A, B, D, hA, hB, hD, hreflection⟩ :=
    hanchor hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let c : ℤ := z₀.val + (carry.val : ℤ) * N
  let x (u : ZMod N × ZMod N × ZMod N) : ℤ := u.2.1.val
  let y (u : ZMod N × ZMod N × ZMod N) : ℤ := u.2.2.val
  let z (u : ZMod N × ZMod N × ZMod N) : ℤ := cyclicBranchOffset u.1 branch
  let A₀ (h k : ℤ) := A (k : ZMod N) h
  let B₀ (h k : ℤ) := B (k : ZMod N) h
  have hsource (h y k : ℤ) :
      V.cubicReflectionSource c (i₀, i₀) ![h, y, k] *
        V.cubicReflectionSource c (j₀, j₀) ![h, y, k] =
      V.cubicIntegerPair i₀ j₀ h (c - h - y) k * star (V.cubicIntegerPair i₀ j₀ y (c - h - y) k) := by
    simp only [NativeMultidegreeNilcharacter.cubicReflectionSource,
      NativeMultidegreeNilcharacter.cubicIntegerPair, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_mul]
    ring
  have hinput : Real.exp (-q) ≤ ‖𝔼 u : ZMod N × ZMod N × ZMod N,
      (V.cubicReflectionSource c (i₀, i₀) ![x u, y u, z u] *
        V.cubicReflectionSource c (j₀, j₀) ![x u, y u, z u]) *
          A₀ (x u) (z u) * B₀ (y u) (z u) * D (x u) (y u)‖ := by
    simpa only [hsource, expect_prod_split, x, y, z, c, A₀, B₀,
      cyclicBranchOffset_zmod] using hreflection
  obtain ⟨i', j', A', B', D', hA', hB', hD', hc⟩ := htransfer V c i₀ j₀
    (Finset.univ : Finset (ZMod N × ZMod N × ZMod N)) Finset.univ_nonempty x y z A₀ B₀ D
    (fun h k => hA _ _) (fun h k => hB _ _) hD hinput
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', A', B', D', hA', hB', hD', ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · simpa only [expect_prod_split, x, y, z,
      NativeMultidegreeNilcharacter.cubicAntisymmetricPair,
      NativeMultidegreeNilcharacter.mono_eval] using
      (Real.exp_le_exp.mpr (neg_le_neg hfinal)).trans hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CubicBoxStepDrop
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicBoxComponent (out : Fin V.outputDim) (h y k : Fin 6) (shift : ℤ) :
    V.model.Niltest (fun _ : Fin 6 => 1) :=
  (V.component out).affinePullback
    (fun j l => if l = (if j.1 = 0 then h else if j.2.val = 0 then y else k) then 1 else 0)
    (fun j => if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift)

theorem cubicBoxComponent_eval (out : Fin V.outputDim) (h y k : Fin 6) (shift : ℤ) (n : Fin 6 → ℤ) :
    (V.cubicBoxComponent out h y k shift).eval n =
      V.eval out (cubicTrilinearInput (n h) (n y) (n k + shift)) := by
  rw [cubicBoxComponent, Niltest.eval_affinePullback, component_eval]
  apply congrArg (V.eval out)
  funext j
  rcases j with ⟨j, a⟩
  fin_cases j <;> fin_cases a <;>
    simp [integerAffineMap, cubicTrilinearInput, ite_mul, add_comm]

theorem cubicBoxComponent_vertical (out : Fin V.outputDim) (h y k : Fin 6) (shift : ℤ)
    (z : V.model.RealGroup)
    (hz : z ∈ V.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : V.model.Space) :
    (V.cubicBoxComponent out h y k shift).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional V.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (V.cubicBoxComponent out h y k shift).observable x := by
  exact V.vertical.vertical out z (by rwa [V.multi.realSubgroup_top]) x

noncomputable def cubicKernelFactors (i j : Fin V.outputDim × Fin V.outputDim)
    (h y k : Fin 6) (shift : ℤ) : Fin 4 → V.model.Niltest (fun _ : Fin 6 => 1) :=
  ![(V.cubicBoxComponent i.1 h y k shift).conjugate, V.cubicBoxComponent j.1 y h k shift,
    (V.cubicBoxComponent i.2 h y k shift).conjugate, V.cubicBoxComponent j.2 y h k shift]

noncomputable def cubicKernelFrequencies : Fin 4 → (V.L →ₗ[ℚ] ℚ) :=
  ![-V.vertical.frequency, V.vertical.frequency, -V.vertical.frequency, V.vertical.frequency]

theorem cubicKernelFactors_complexity (i j : Fin V.outputDim × Fin V.outputDim)
    (h y k : Fin 6) (shift : ℤ) (a : Fin 4) :
    (V.cubicKernelFactors i j h y k shift a).ComplexityLE (p + 32) := by
  have hi₁ := (V.component_complexity i.1).mono (by linarith : p + 4 ≤ p + 32)
  have hj₁ := (V.component_complexity j.1).mono (by linarith : p + 4 ≤ p + 32)
  have hi₂ := (V.component_complexity i.2).mono (by linarith : p + 4 ≤ p + 32)
  have hj₂ := (V.component_complexity j.2).mono (by linarith : p + 4 ≤ p + 32)
  fin_cases a
  · exact hi₁
  · exact hj₁
  · exact hi₂
  · exact hj₂

theorem cubicKernelFactors_eval (i j : Fin V.outputDim × Fin V.outputDim)
    (h y k : Fin 6) (shift : ℤ) (n : Fin 6 → ℤ) :
    (∏ a, (V.cubicKernelFactors i j h y k shift a).eval n) =
      V.cubicAntisymmetricPair i j (n h) (n y) (n k + shift) := by
  simp [cubicKernelFactors, Fin.prod_univ_succ, cubicBoxComponent_eval,
    cubicAntisymmetricPair, mul_assoc]

theorem cubicKernelFactors_vertical (i j : Fin V.outputDim × Fin V.outputDim)
    (h y k : Fin 6) (shift : ℤ) (a : Fin 4) (z : V.model.RealGroup)
    (hz : z ∈ V.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : V.model.Space) :
    (V.cubicKernelFactors i j h y k shift a).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.cubicKernelFrequencies a) z.coord : ℝ) : CircleFourier.Circle) *
          (V.cubicKernelFactors i j h y k shift a).observable x := by
  fin_cases a
  · exact Niltest.conjugate_vertical _ _ (V.cubicBoxComponent_vertical i.1 h y k shift) z hz x
  · exact V.cubicBoxComponent_vertical j.1 y h k shift z hz x
  · exact Niltest.conjugate_vertical _ _ (V.cubicBoxComponent_vertical i.2 h y k shift) z hz x
  · exact V.cubicBoxComponent_vertical j.2 y h k shift z hz x

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

def cubicBoxCorner : Fin 8 → Fin 3 → Fin 6 :=
  ![![2, 4, 0], ![2, 4, 1], ![3, 4, 0], ![3, 4, 1],
    ![2, 5, 0], ![2, 5, 1], ![3, 5, 0], ![3, 5, 1]]

def cubicBoxConjugated : Fin 8 → Bool :=
  ![false, true, true, false, true, false, false, true]

variable {p : ℝ} (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicAntisymmetricBoxValue (i j : Fin V.outputDim × Fin V.outputDim)
    (shift : ℤ) (n : Fin 6 → ℤ) : ℂ :=
  let F := fun k h y => V.cubicAntisymmetricPair i j h y (k + shift)
  let G := fun h y => F (n 0) h y * star (F (n 1) h y)
  G (n 2) (n 4) * star (G (n 3) (n 4)) * star (G (n 2) (n 5)) * G (n 3) (n 5)

noncomputable def cubicAntisymmetricBoxFactors (i j : Fin V.outputDim × Fin V.outputDim)
    (shift : ℤ) (a : Fin 8 × Fin 4) : V.model.Niltest (fun _ : Fin 6 => 1) :=
  let T := V.cubicKernelFactors i j (cubicBoxCorner a.1 0) (cubicBoxCorner a.1 1)
    (cubicBoxCorner a.1 2) shift a.2
  if cubicBoxConjugated a.1 then T.conjugate else T

noncomputable def cubicAntisymmetricBoxFrequencies (a : Fin 8 × Fin 4) : V.L →ₗ[ℚ] ℚ :=
  if cubicBoxConjugated a.1 then -V.cubicKernelFrequencies a.2 else V.cubicKernelFrequencies a.2

theorem cubicAntisymmetricBoxFactors_complexity (i j : Fin V.outputDim × Fin V.outputDim)
    (shift : ℤ) (a : Fin 8 × Fin 4) :
    (V.cubicAntisymmetricBoxFactors i j shift a).ComplexityLE (p + 32) := by
  unfold cubicAntisymmetricBoxFactors
  split <;> exact V.cubicKernelFactors_complexity i j _ _ _ shift a.2

theorem cubicAntisymmetricBoxFactors_eval (i j : Fin V.outputDim × Fin V.outputDim)
    (shift : ℤ) (n : Fin 6 → ℤ) :
    (∏ a, (V.cubicAntisymmetricBoxFactors i j shift a).eval n) =
      V.cubicAntisymmetricBoxValue i j shift n := by
  have hrow (c : Fin 8) : (∏ a : Fin 4, (V.cubicAntisymmetricBoxFactors i j shift (c, a)).eval n) =
      if cubicBoxConjugated c then
        star (V.cubicAntisymmetricPair i j (n (cubicBoxCorner c 0)) (n (cubicBoxCorner c 1))
          (n (cubicBoxCorner c 2) + shift)) else
        V.cubicAntisymmetricPair i j (n (cubicBoxCorner c 0)) (n (cubicBoxCorner c 1))
          (n (cubicBoxCorner c 2) + shift) := by
    cases hsign : cubicBoxConjugated c with
    | false =>
      simpa only [cubicAntisymmetricBoxFactors, hsign, Bool.false_eq_true, ite_false] using
        V.cubicKernelFactors_eval i j (cubicBoxCorner c 0) (cubicBoxCorner c 1)
          (cubicBoxCorner c 2) shift n
    | true =>
      simpa only [cubicAntisymmetricBoxFactors, hsign, ite_true, Niltest.eval_conjugate,
        star_prod] using congrArg star
          (V.cubicKernelFactors_eval i j (cubicBoxCorner c 0) (cubicBoxCorner c 1)
            (cubicBoxCorner c 2) shift n)
  rw [Fintype.prod_prod_type]
  simp_rw [hrow]
  simp [Fin.prod_univ_succ, cubicBoxCorner, cubicBoxConjugated,
    cubicAntisymmetricBoxValue, star_mul, mul_comm, mul_left_comm]

theorem cubicAntisymmetricBoxFactors_vertical (i j : Fin V.outputDim × Fin V.outputDim)
    (shift : ℤ) (a : Fin 8 × Fin 4) (z : V.model.RealGroup)
    (hz : z ∈ V.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : V.model.Space) :
    (V.cubicAntisymmetricBoxFactors i j shift a).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.cubicAntisymmetricBoxFrequencies a) z.coord : ℝ) : CircleFourier.Circle) *
          (V.cubicAntisymmetricBoxFactors i j shift a).observable x := by
  unfold cubicAntisymmetricBoxFactors cubicAntisymmetricBoxFrequencies
  split_ifs
  · exact Niltest.conjugate_vertical _ _ (V.cubicKernelFactors_vertical i j _ _ _ shift a.2) z hz x
  · exact V.cubicKernelFactors_vertical i j _ _ _ shift a.2 z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [T2Space (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]

noncomputable def cubicAntisymmetricBoxNiltest (hp : 0 ≤ p)
    (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ) :
    (pi (fun _ : Fin 8 × Fin 4 => V.model)).Niltest (fun _ : Fin 6 => 1) :=
  piNiltest (fun _ : Fin 8 × Fin 4 => V.model) (V.cubicAntisymmetricBoxFactors i j shift)
    (by linarith) (by simpa using (show (32 : ℝ) ≤ p + 32 by linarith))
    (V.cubicAntisymmetricBoxFactors_complexity i j shift)

theorem cubicAntisymmetricBoxNiltest_complexity (hp : 0 ≤ p)
    (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ) :
    (V.cubicAntisymmetricBoxNiltest hp i j shift).ComplexityLE (productNiltestBudget (p + 32)) :=
  piNiltest_complexity (fun _ : Fin 8 × Fin 4 => V.model) (V.cubicAntisymmetricBoxFactors i j shift)
    (by linarith) (by simpa using (show (32 : ℝ) ≤ p + 32 by linarith))
    (V.cubicAntisymmetricBoxFactors_complexity i j shift)

theorem cubicAntisymmetricBoxNiltest_eval (hp : 0 ≤ p)
    (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ) (n : Fin 6 → ℤ) :
    (V.cubicAntisymmetricBoxNiltest hp i j shift).eval n = V.cubicAntisymmetricBoxValue i j shift n := by
  rw [cubicAntisymmetricBoxNiltest, piNiltest_eval]
  exact V.cubicAntisymmetricBoxFactors_eval i j shift n

theorem cubicAntisymmetricBoxNiltest_vertical (hp : 0 ≤ p)
    (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ)
    (z : (pi (fun _ : Fin 8 × Fin 4 => V.model)).RealGroup)
    (hz : z ∈ (pi (fun _ : Fin 8 × Fin 4 => V.model)).filtration.realification.subgroup
      (∑ _ : CubicReplicatedIndex, 1))
    (x : (pi (fun _ : Fin 8 × Fin 4 => V.model)).Space) :
    (V.cubicAntisymmetricBoxNiltest hp i j shift).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.cubicAntisymmetricBoxFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.cubicAntisymmetricBoxNiltest hp i j shift).observable x :=
  piNiltest_vertical (fun _ : Fin 8 × Fin 4 => V.model) (V.cubicAntisymmetricBoxFactors i j shift)
    V.cubicAntisymmetricBoxFrequencies (by linarith)
    (by simpa using (show (32 : ℝ) ≤ p + 32 by linarith))
    (V.cubicAntisymmetricBoxFactors_complexity i j shift)
    (V.cubicAntisymmetricBoxFactors_vertical i j shift) z hz x

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_antisymmetric_box :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ i : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N i (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i' j' : Fin V.outputDim × Fin V.outputDim),
              Real.exp (-((p + C) ^ C)) ≤
                (finiteTripleBoxCorrelation (fun k h y : ZMod N =>
                  V.cubicAntisymmetricPair i' j' h.val y.val (cyclicBranchOffset k branch))).re := by
  obtain ⟨a, _, hanti⟩ := exists_cubic_antisymmetric_model
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (8 * Q + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hsum : 8 * q + 2 ≤ (p + C) ^ C := by
    simpa [Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hsum]
  have hcost : 8 * q ≤ (p + C) ^ C := by linarith only [hsum]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, i, χ, hcorr,
    branch, i', j', A, B, D, hA, hB, hD, hanti⟩ :=
    hanti hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let F (k h y : ZMod N) := V.cubicAntisymmetricPair i' j' h.val y.val (cyclicBranchOffset k branch)
  have heq (k h y : ZMod N) :
      F k h y * A h.val (cyclicBranchOffset k branch) * D h.val y.val * B y.val (cyclicBranchOffset k branch) =
      F k h y * A h.val (cyclicBranchOffset k branch) * B y.val (cyclicBranchOffset k branch) * D h.val y.val := by
    ring
  have hbox := norm_pairwise_weighted_mean_pow_eight_le_box F
    (fun k h => A h.val (cyclicBranchOffset k branch)) (fun h y => D h.val y.val)
    (fun k y => B y.val (cyclicBranchOffset k branch))
    (fun k h => hA _ _) (fun h y => hD _ _) (fun k y => hB _ _)
  simp only [heq] at hbox
  have hbound := (pow_le_pow_left₀ (Real.exp_nonneg (-q)) hanti 8).trans hbox
  have hpower : Real.exp (-q) ^ 8 = Real.exp (-(8 * q)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpower] at hbound
  have heval : (fun k h y : ZMod N => (V.mono hqC).cubicAntisymmetricPair i' j'
      h.val y.val (cyclicBranchOffset k branch)) = F := by
    funext k h y
    simp only [F, NativeMultidegreeNilcharacter.cubicAntisymmetricPair,
      NativeMultidegreeNilcharacter.mono_eval]
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC,
    E.mono hqC, i, χ, ?_, branch, i', j', ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · rw [heval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hbound

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

theorem cubicAntisymmetricBoxValue_mean (N : ℕ) [NeZero N] (branch : Bool)
    (i j : Fin V.outputDim × Fin V.outputDim) :
    (𝔼 n ∈ integerBox (fun _ : Fin 6 => N),
      V.cubicAntisymmetricBoxValue i j (-(if branch then (N : ℤ) else 0)) n) =
      finiteTripleBoxCorrelation (fun k h y : ZMod N =>
        V.cubicAntisymmetricPair i j h.val y.val (cyclicBranchOffset k branch)) := by
  rw [integerBox_expect_eq_zmod]
  simp_rw [expect_fin_cons]
  unfold finiteTripleBoxCorrelation finiteBoxCorrelation
  apply Finset.expect_congr rfl
  intro k _
  apply Finset.expect_congr rfl
  intro k' _
  apply Finset.expect_congr rfl
  intro h _
  apply Finset.expect_congr rfl
  intro h' _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro y' _
  change (𝔼 _ : Fin 0 → ZMod N,
    V.cubicAntisymmetricBoxValue i j (-(if branch then (N : ℤ) else 0))
      ![(k.val : ℤ), (k'.val : ℤ), (h.val : ℤ), (h'.val : ℤ), (y.val : ℤ), (y'.val : ℤ)]) = _
  rw [Fintype.expect_const]
  simp only [cubicAntisymmetricBoxValue, cyclicBranchOffset, sub_eq_add_neg,
    show (5 : Fin 6) = (4 : Fin 5).succ by rfl, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

variable [TopologicalSpace (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [T2Space (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]

theorem cubicAntisymmetricBoxNiltest_mean (hp : 0 ≤ p) (N : ℕ) [NeZero N] (branch : Bool)
    (i j : Fin V.outputDim × Fin V.outputDim) :
    (𝔼 n ∈ integerBox (fun _ : Fin 6 => N),
      (V.cubicAntisymmetricBoxNiltest hp i j (-(if branch then (N : ℤ) else 0))).eval n) =
      finiteTripleBoxCorrelation (fun k h y : ZMod N =>
        V.cubicAntisymmetricPair i j h.val y.val (cyclicBranchOffset k branch)) := by
  simp_rw [V.cubicAntisymmetricBoxNiltest_eval hp]
  exact V.cubicAntisymmetricBoxValue_mean N branch i j

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

structure NativeCubicBoxFactorization {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (N : ℕ) (q : ℝ) where
  leftIndex : Fin V.outputDim × Fin V.outputDim
  rightIndex : Fin V.outputDim × Fin V.outputDim
  branch : Bool
  nonnegative : 0 ≤ p
  [topology : TopologicalSpace (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  [hausdorff : T2Space (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L))]
  basis : Basis (Fin (finrank ℚ ((Fin 8 × Fin 4) → V.L))) ℚ ((Fin 8 × Fin 4) → V.L)
  weight : Fin (finrank ℚ ((Fin 8 × Fin 4) → V.L)) → ℕ
  adapted : ∀ k, (pi (fun _ : Fin 8 × Fin 4 => V.model)).filtration.layer k =
    Submodule.span ℚ (basis '' {i | k ≤ weight i})
  height : ∀ i j, rationalLogHeight
    ((pi (fun _ : Fin 8 × Fin 4 => V.model)).basis.repr (basis i) j) ≤ q
  factorization : (pi (fun _ : Fin 8 × Fin 4 => V.model)).filtration.ControlledSymbolFactorization
    basis weight adapted (piFrequency V.cubicAntisymmetricBoxFrequencies) (fun _ : Fin 6 => (N : ℝ))
    ((V.cubicAntisymmetricBoxNiltest nonnegative leftIndex rightIndex
      (-(if branch then (N : ℤ) else 0))).symbol basis weight adapted) q

theorem exists_cubic_box_step_drop_indices :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
        {N : ℕ} [NeZero N] (branch : Bool) (i j : Fin V.outputDim × Fin V.outputDim),
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      Real.exp (-p) ≤ (finiteTripleBoxCorrelation (fun k h y : ZMod N =>
        V.cubicAntisymmetricPair i j h.val y.val (cyclicBranchOffset k branch))).re →
      ∃ R : NativeCubicBoxFactorization V N ((p + C) ^ C),
        R.leftIndex = i ∧ R.rightIndex = j ∧ R.branch = branch := by
  have hdegree : (∑ _ : CubicReplicatedIndex, (1 : ℕ)) = 3 := by
    have hc : Fintype.card CubicReplicatedIndex = 3 := by
      calc
        _ = ∑ i : Fin 2, mixedCorrelationDegree 2 i := replicatedIndex_card _
        _ = 3 := by rw [Fin.sum_univ_two]; rfl
    simpa using hc
  obtain ⟨a, _, hstep⟩ := exists_intrinsic_step_drop (∑ _ : CubicReplicatedIndex, 1) (by omega)
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + 32
  let R := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4 + X + 6
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 1 + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p hp V N _ branch i j hN hbox
  let r := productNiltestBudget (p + 32) + p + 6
  have hprod : 0 ≤ productNiltestBudget (p + 32) := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith only [hprod]
  have h6r : 6 ≤ r := by dsimp only [r]; linarith only [hprod, hp]
  have hTr : productNiltestBudget (p + 32) ≤ r := by dsimp only [r]; linarith only [hp]
  have hr : 0 ≤ r := hp.trans hpr
  have hcost : r + 1 + (r + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Q, R, r, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget p hp
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hheight : r + 1 ≤ (p + C) ^ C := by linarith only [hcost, hpow]
  have hfactor : (r + a) ^ a ≤ (p + C) ^ C := by linarith only [hcost, hr]
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology
    (productFinBasis (fun _ : Fin 8 × Fin 4 => V.model))
  let : TopologicalSpace (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L)) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L)) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L)) := htM
  let : T2Space (ℝ ⊗[ℚ] ((Fin 8 × Fin 4) → V.L)) := htT
  let D := pi (fun _ : Fin 8 × Fin 4 => V.model)
  let T := V.cubicAntisymmetricBoxNiltest hp i j (-(if branch then (N : ℤ) else 0))
  obtain ⟨e, ω, hF, he, hconstruct⟩ := hstep D hr T
    ((V.cubicAntisymmetricBoxNiltest_complexity hp i j _).mono hTr)
  have hbias : Real.exp (-r) ≤ ‖𝔼 n ∈ translatedIntegerBox 0 (fun _ : Fin 6 => N), T.eval n‖ := by
    have hzero : translatedIntegerBox 0 (fun _ : Fin 6 => N) = integerBox (fun _ : Fin 6 => N) := by
      ext n
      simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
    rw [hzero, show T = V.cubicAntisymmetricBoxNiltest hp i j (-(if branch then (N : ℤ) else 0)) from rfl,
      V.cubicAntisymmetricBoxNiltest_mean]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans (hbox.trans (Complex.re_le_norm _))
  have hf := hconstruct (piFrequency V.cubicAntisymmetricBoxFrequencies)
    (V.cubicAntisymmetricBoxNiltest_vertical hp i j _) 0 (fun _ : Fin 6 => N)
    (fun _ => NeZero.pos N) (by simpa using h6r)
    (fun _ => (Real.exp_le_exp.mpr hfactor).trans hN) hbias
  exact ⟨{
    leftIndex := i
    rightIndex := j
    branch := branch
    nonnegative := hp
    topology := τ
    topologicalAdd := htA
    continuousSMul := htM
    hausdorff := htT
    basis := e
    weight := ω
    adapted := hF
    height := fun i j => (he i j).trans hheight
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration e ω hF hf hfactor (fun _ => by exact_mod_cast NeZero.pos N) }, rfl, rfl, rfl⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticPairComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

structure NativeQuarticPairFactorization {p q : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
    {i j : Fin W.outputDim}
    (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
      Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))) (r : ℝ) where
  [topology : TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  basis : Basis (Fin (finrank ℚ V.QuarticPairAlgebra)) ℚ V.QuarticPairAlgebra
  weight : Fin (finrank ℚ V.QuarticPairAlgebra) → ℕ
  adapted : ∀ k, (pi V.quarticPairModels).filtration.layer k =
    Submodule.span ℚ (basis '' {l | k ≤ weight l})
  height : ∀ a b, rationalLogHeight ((pi V.quarticPairModels).basis.repr (basis a) b) ≤ r
  factorization : (pi V.quarticPairModels).filtration.ControlledSymbolFactorization
    basis weight adapted (piFrequency V.quarticPairFrequencies) (fun _ : Fin 4 => (N : ℝ))
    (V.quarticPairNiltest.symbol basis weight adapted) r

noncomputable def NativeQuarticPairFactorization.mono {p q r r' : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
    {i j : Fin W.outputDim}
    {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
      Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
    (F : NativeQuarticPairFactorization V r) (hrr' : r ≤ r') : NativeQuarticPairFactorization V r' := by
  letI := F.topology
  letI := F.topologicalAdd
  letI := F.continuousSMul
  letI := F.hausdorff
  exact { F with
    height := fun a b => (F.height a b).trans hrr'
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.quarticPairModels).filtration F.basis F.weight F.adapted F.factorization hrr'
      (fun _ => by exact_mod_cast NeZero.pos N) }

theorem exists_quartic_pair_step_drop :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))),
      Real.exp ((p + q + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeQuarticPairFactorization V ((p + q + C) ^ C)) := by
  obtain ⟨a, _, hstep⟩ := exists_intrinsic_step_drop (∑ _ : QuarticReplicatedIndex, 1) (by decide)
  let X : Polynomial ℕ := Polynomial.X
  let Q := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let R := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4 + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 1 + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ i j V hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let r := productNiltestBudget (quarticPairBudget p q) + (p + q) + 4
  have hprod : 0 ≤ productNiltestBudget (quarticPairBudget p q) := by
    have hbase := V.quarticPairBudget_six_le
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hqr : q ≤ r := by dsimp only [r]; linarith only [hp, hprod]
  have h4r : 4 ≤ r := by dsimp only [r]; linarith only [hp, hq, hprod]
  have hTr : productNiltestBudget (quarticPairBudget p q) ≤ r := by dsimp only [r]; linarith only [hp, hq]
  have hr : 0 ≤ r := hq.trans hqr
  have hcost : r + 1 + (r + a) ^ a ≤ (p + q + C) ^ C := by
    simpa [X, Q, R, r, quarticPairBudget, raisedNiltestBudget,
      productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget (p + q) (add_nonneg hp hq)
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hheight : r + 1 ≤ (p + q + C) ^ C := by linarith only [hcost, hpow]
  have hfactor : (r + a) ^ a ≤ (p + q + C) ^ C := by linarith only [hcost, hr]
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology (productFinBasis V.quarticPairModels)
  let : TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := htM
  let : T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := htT
  let D := pi V.quarticPairModels
  let T := V.quarticPairNiltest
  obtain ⟨e, ω, hF, he, hconstruct⟩ := hstep D hr T (V.quarticPairNiltest_complexity.mono hTr)
  have hbias : Real.exp (-r) ≤ ‖𝔼 n ∈ translatedIntegerBox 0 (fun _ : Fin 4 => N), T.eval n‖ := by
    have hzero : translatedIntegerBox 0 (fun _ : Fin 4 => N) = integerBox (fun _ : Fin 4 => N) := by
      ext n
      simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
    rw [hzero]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans V.quarticPairNiltest_bias
  have hf := hconstruct (piFrequency V.quarticPairFrequencies) V.quarticPairNiltest_vertical
    0 (fun _ : Fin 4 => N) (fun _ => NeZero.pos N) (by simpa using h4r)
    (fun _ => (Real.exp_le_exp.mpr hfactor).trans hN) hbias
  exact ⟨{
    topology := τ
    topologicalAdd := htA
    continuousSMul := htM
    hausdorff := htT
    basis := e
    weight := ω
    adapted := hF
    height := fun a b => (he a b).trans hheight
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration e ω hF hf hfactor (fun _ => by exact_mod_cast NeZero.pos N) }⟩

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_quartic_pair_orbit_factors :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (_F : NativeQuarticPairFactorization V r), 0 ≤ r →
      Real.exp ((p + q + r + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) ((p + q + r + C) ^ C)) := by
  obtain ⟨a, _, hconstruct⟩ := exists_native_polynomial_orbit_factors
    (∑ _ : QuarticReplicatedIndex, 1)
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V F hr hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + 4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have h4t : 4 ≤ t := by dsimp [t]; linarith
  have hBt : quarticPairBudget p q ≤ b := by
    dsimp [quarticPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ quarticPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  have hprodmono : productNiltestBudget (quarticPairBudget p q) ≤ productNiltestBudget b := by
    exact productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (quarticPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  let := F.topology
  let := F.topologicalAdd
  let := F.continuousSMul
  let := F.hausdorff
  let D := pi V.quarticPairModels
  have hfactor : D.filtration.ControlledSymbolFactorization F.basis F.weight F.adapted
      (piFrequency V.quarticPairFrequencies) (fun _ : Fin 4 => (N : ℝ))
      (D.filtration.realPolynomialSymbolHom F.basis F.weight F.adapted
        (fun _ => 1) V.quarticPairPolynomial) t := by
    have h := F.factorization
    rw [V.quarticPairNiltest_symbol] at h
    have H := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.quarticPairModels).filtration F.basis F.weight F.adapted h hrt
      (fun _ => by exact_mod_cast NeZero.pos N)
    dsimp only [D]
    exact H
  obtain ⟨R⟩ := hconstruct D F.basis F.weight F.adapted ht
    (V.quarticPairNiltest_complexity.1.mono D htest) (by simpa using h4t)
    (fun a b => (F.height a b).trans hrt) V.quarticPairPolynomial
    (piFrequency V.quarticPairFrequencies) (fun _ : Fin 4 => (N : ℝ))
    (fun _ => (Real.exp_le_exp.mpr hcost).trans hN) hfactor
  exact ⟨R.mono hcost (fun _ => by exact_mod_cast NeZero.pos N)⟩

end Erdos3

end

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

theorem quartic_pair_top_agreement (x : ℝ ⊗[ℚ] V.QuarticPairAlgebra)
    (hx : x ∈ (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : QuarticReplicatedIndex, 1)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 1) x) := by
  have h := R.kills_top x hx
  rw [V.quarticPairFrequency_real] at h
  linarith

theorem quartic_pair_middle_top_agreement (α : (Fin 4) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ _ : QuarticReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
        (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
        (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α)) := by
  apply R.quartic_pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem quartic_pair_middle_bracket_agreement (α β : (Fin 4) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ _ : QuarticReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.quarticPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α),
        realificationLieHom (V.quarticPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.quarticPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α),
        realificationLieHom (V.quarticPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) β)⁆ := by
  have h := R.middle_bracket_frequency α β hαβ
  rw [V.quarticPairFrequency_real] at h
  simp only [LieHom.map_lie] at h
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

theorem quartic_pair_eval_factors (n : Fin 4 → ℤ) :
    W.quarticAntisymmetric i j n * star (V.test.eval n) =
      V.quarticPairNiltest.observable (QuotientGroup.mk
        ((pi V.quarticPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun k => (n k : ℝ)) R.slow *
          (pi V.quarticPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun k => (n k : ℝ)) R.middle *
          (pi V.quarticPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 4 => 1) (fun k => (n k : ℝ)) R.rational)) := by
  rw [← V.quarticPairNiltest_eval n]
  exact R.eval_niltest V.quarticPairNiltest V.quarticPairPolynomial_eq_test n

theorem quartic_pair_top_layer_invariant (z : (pi V.quarticPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : QuarticReplicatedIndex, 1)) (x : (pi V.quarticPairModels).Space) :
    V.quarticPairNiltest.observable (z • x) = V.quarticPairNiltest.observable x := by
  have htop : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1) :=
    (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.quarticPairNiltest_vertical z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.NativePolynomialOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))

include V in
theorem quarticPairComparison_component_cost : p + 4 ≤ quarticPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hr : 0 ≤ raisedNiltestBudget (p + q) :=
    (add_nonneg hp hq).trans (le_raisedNiltestBudget _)
  unfold quarticPairBudget
  linarith

noncomputable def quarticPairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.quarticPairModels k).Niltest (fun _ : Fin 4 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some k => ![W.quarticPairComponent a id, (W.quarticPairComponent b ![1, 0, 2, 3]).conjugate] k

theorem quarticPairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.quarticPairComparisonTests a b k).ComplexityLE (quarticPairBudget p q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
      (V.quarticPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact (W.quarticPairComponent_complexity a id).mono V.quarticPairComparison_component_cost
    · exact (W.quarticPairComponent_complexity b ![1, 0, 2, 3]).mono V.quarticPairComparison_component_cost

theorem quarticPairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.quarticPairModels k).RealGroup)
    (hz : z ∈ (V.quarticPairModels k).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1)) (x : (V.quarticPairModels k).Space) :
    (V.quarticPairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.quarticPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.quarticPairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact W.quarticPairComponent_vertical a id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.quarticPairComponent_vertical b ![1, 0, 2, 3]) z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

noncomputable def quarticPairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.quarticPairModels).Niltest (fun _ : Fin 4 => 1) :=
  piNiltest V.quarticPairModels (V.quarticPairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ quarticPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le))
    (V.quarticPairComparisonTests_complexity a b)

theorem quarticPairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.quarticPairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (quarticPairBudget p q)) :=
  piNiltest_complexity V.quarticPairModels (V.quarticPairComparisonTests a b) _ _ _

theorem quarticPairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.quarticPairComparisonNiltest a b).orbit = V.quarticPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.quarticPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem quarticPairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.quarticPairModels).Space) :
    (V.quarticPairComparisonNiltest a b).observable x =
      W.vertical.observable a (productProjection V.quarticPairModels (some 0) x) *
        star (W.vertical.observable b (productProjection V.quarticPairModels (some 1) x)) := by
  change (∏ k, (V.quarticPairComparisonTests a b k).observable
    (productProjection V.quarticPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (W.vertical.observable a
    (productProjection V.quarticPairModels (some 0) x) *
      star (W.vertical.observable b (productProjection V.quarticPairModels (some 1) x))) = _
  exact one_mul _

theorem quarticPairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.quarticPairModels).RealGroup)
    (hz : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1)) (x : (pi V.quarticPairModels).Space) :
    (V.quarticPairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.quarticPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.quarticPairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.quarticPairModels (V.quarticPairComparisonTests a b)
    V.quarticPairFrequencies _ _ _ (V.quarticPairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

theorem quartic_pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.quarticPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : QuarticReplicatedIndex, 1)) (x : (pi V.quarticPairModels).Space) :
    (V.quarticPairComparisonNiltest a b).observable (z • x) =
      (V.quarticPairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1) :=
    (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.quarticPairComparisonNiltest_vertical a b z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CubicKernelCorrelatedModel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_kernel_correlated_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) ((p + C) ^ C),
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ out : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N out (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i j : Fin V.outputDim × Fin V.outputDim),
              Nonempty (NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
                Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
                (fun z => V.cubicAntisymmetricPair i j (z 1).val (z 2).val
                  (cyclicBranchOffset (z 0) branch))) := by
  obtain ⟨a, _, hmodel⟩ := exists_cubic_antisymmetric_box
  obtain ⟨b, _, hcorrelate⟩ := exists_cubic_kernel_correlation
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hsum : q + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (q + b) ^ b := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith only [hsum, hpow]
  have hbC : (q + b) ^ b ≤ (p + C) ^ C := by linarith only [hsum, hq]
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, out, χ, hcorr, branch, i, j, hbias⟩ :=
    hmodel hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  let shift : ℤ := -(if branch then (N : ℤ) else 0)
  have hbias' : Real.exp (-q) ≤ (finiteTripleBoxCorrelation (fun k h y : ZMod N =>
      V.cubicAntisymmetricPair i j h.val y.val ((k.val : ℤ) + shift))).re := by
    simpa only [shift, cyclicBranchOffset, sub_eq_add_neg] using hbias
  obtain ⟨W⟩ := hcorrelate hq V i j shift hbias'
  refine ⟨H, hH, ?_, M.mono hqC, V.mono hqC, ?_, hsymm, hdiag.mono hqC, E.mono hqC,
    out, χ, ?_, branch, i, j, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hHdense
  · change V.dim ≤ 8 * M.dim
    exact hdim
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · have hW := W.mono hbC
    exact ⟨by simpa only [NativeMultidegreeNilcharacter.cubicAntisymmetricPair,
      NativeMultidegreeNilcharacter.mono_eval, cyclicBranchOffset, shift, sub_eq_add_neg] using hW⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.MixedOriginalPairFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {n m : ℕ} [NeZero m] {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

variable (V) in
noncomputable def _root_.OAI.Erdos3.NativeSampleCorrelation.mixedOriginalPairProjection (k : Fin 2) :
    V.MixedPairAlgebra →ₗ⁅ℚ⁆ W.L := liePiEval (some k)

theorem mixed_original_pair_top_agreement (x : ℝ ⊗[ℚ] V.MixedPairAlgebra)
    (hx : x ∈ (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : MixedReplicatedIndex (n + 1), 1)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 1) x) := by
  have cancel (a b : ℝ ⊗[ℚ] W.L)
      (h : realifyFunctional (m • W.vertical.frequency) a =
        realifyFunctional (m • W.vertical.frequency) b) :
      realifyFunctional W.vertical.frequency a = realifyFunctional W.vertical.frequency b := by
    rw [realifyFunctional_nsmul, realifyFunctional_nsmul] at h
    simp only [nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m : ℝ) ≠ 0) h
  exact cancel _ _ (R.mixed_pair_top_agreement x hx)

theorem mixed_original_pair_middle_top_agreement (α : (Fin (n + 2)) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ _ : MixedReplicatedIndex (n + 1), 1) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
        (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
        (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α)) := by
  apply R.mixed_original_pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem mixed_original_pair_middle_bracket_agreement (α β : (Fin (n + 2)) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ _ : MixedReplicatedIndex (n + 1), 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.mixedOriginalPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α),
        realificationLieHom (V.mixedOriginalPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.mixedOriginalPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α),
        realificationLieHom (V.mixedOriginalPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) β)⁆ := by
  have cancel (a b : ℝ ⊗[ℚ] W.L)
      (h : realifyFunctional (m • W.vertical.frequency) a =
        realifyFunctional (m • W.vertical.frequency) b) :
      realifyFunctional W.vertical.frequency a = realifyFunctional W.vertical.frequency b := by
    rw [realifyFunctional_nsmul, realifyFunctional_nsmul] at h
    simp only [nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m : ℝ) ≠ 0) h
  exact cancel _ _ (R.mixed_pair_middle_bracket_agreement α β hαβ)

end Erdos3.NativePolynomialOrbitFactors

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.QuarticOriginalPairFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

variable (V) in
noncomputable def _root_.OAI.Erdos3.NativeSampleCorrelation.quarticOriginalPairProjection (k : Fin 2) :
    V.QuarticPairAlgebra →ₗ⁅ℚ⁆ W.L := liePiEval (some k)

theorem quartic_original_pair_top_agreement (x : ℝ ⊗[ℚ] V.QuarticPairAlgebra)
    (hx : x ∈ (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : QuarticReplicatedIndex, 1)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 1) x) := by
  have cancel (a b : ℝ ⊗[ℚ] W.L)
      (h : realifyFunctional ((6 : ℕ) • W.vertical.frequency) a =
        realifyFunctional ((6 : ℕ) • W.vertical.frequency) b) :
      realifyFunctional W.vertical.frequency a = realifyFunctional W.vertical.frequency b := by
    rw [realifyFunctional_nsmul, realifyFunctional_nsmul] at h
    simp only [nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by norm_num : ((6 : ℕ) : ℝ) ≠ 0) h
  exact cancel _ _ (R.quartic_pair_top_agreement x hx)

theorem quartic_original_pair_middle_top_agreement (α : (Fin 4) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ _ : QuarticReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
        (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
        (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α)) := by
  apply R.quartic_original_pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem quartic_original_pair_middle_bracket_agreement (α β : (Fin 4) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ _ : QuarticReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.quarticOriginalPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α),
        realificationLieHom (V.quarticOriginalPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.quarticOriginalPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) α),
        realificationLieHom (V.quarticOriginalPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 4) ℚ
            (ℝ ⊗[ℚ] V.QuarticPairAlgebra)) β)⁆ := by
  have cancel (a b : ℝ ⊗[ℚ] W.L)
      (h : realifyFunctional ((6 : ℕ) • W.vertical.frequency) a =
        realifyFunctional ((6 : ℕ) • W.vertical.frequency) b) :
      realifyFunctional W.vertical.frequency a = realifyFunctional W.vertical.frequency b := by
    rw [realifyFunctional_nsmul, realifyFunctional_nsmul] at h
    simp only [nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by norm_num : ((6 : ℕ) : ℝ) ≠ 0) h
  exact cancel _ _ (R.quartic_pair_middle_bracket_agreement α β hαβ)

end Erdos3.NativePolynomialOrbitFactors

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubicPairFactoredModel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_cubic_pair_orbit_factors :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (_F : NativeCubicPairFactorization V r), 0 ≤ r →
      Real.exp ((p + q + r + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) ((p + q + r + C) ^ C)) := by
  obtain ⟨a, _, hconstruct⟩ := exists_native_polynomial_orbit_factors
    (∑ _ : CubicReplicatedIndex, 1)
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j shift V F hr hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + 3
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have h3t : 3 ≤ t := by dsimp [t]; linarith
  have hBt : cubicPairBudget p q ≤ b := by
    dsimp [cubicPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ cubicPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  have hprodmono : productNiltestBudget (cubicPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (cubicPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  let := F.topology
  let := F.topologicalAdd
  let := F.continuousSMul
  let := F.hausdorff
  let D := pi V.cubicPairModels
  have hfactor : D.filtration.ControlledSymbolFactorization F.basis F.weight F.adapted
      (piFrequency V.cubicPairFrequencies) (fun _ : Fin 3 => (N : ℝ))
      (D.filtration.realPolynomialSymbolHom F.basis F.weight F.adapted
        (fun _ => 1) V.cubicPairPolynomial) t := by
    have h := F.factorization
    rw [V.cubicPairNiltest_symbol] at h
    exact NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration F.basis F.weight F.adapted h hrt (fun _ => by exact_mod_cast NeZero.pos N)
  obtain ⟨R⟩ := hconstruct D F.basis F.weight F.adapted ht
    (V.cubicPairNiltest_complexity.1.mono D htest) (by simpa using h3t)
    (fun a b => (F.height a b).trans hrt) V.cubicPairPolynomial
    (piFrequency V.cubicPairFrequencies) (fun _ : Fin 3 => (N : ℝ))
    (fun _ => (Real.exp_le_exp.mpr hcost).trans hN) hfactor
  exact ⟨R.mono hcost (fun _ => by exact_mod_cast NeZero.pos N)⟩

end Erdos3

end

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)

theorem cubic_pair_top_agreement (x : ℝ ⊗[ℚ] V.CubicPairAlgebra)
    (hx : x ∈ (pi V.cubicPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : CubicReplicatedIndex, 1)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 1) x) := by
  have h := R.kills_top x hx
  rw [V.cubicPairFrequency_real] at h
  linarith

theorem cubic_pair_middle_top_agreement (α : (Fin 3) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ _ : CubicReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
        (ℝ ⊗[ℚ] V.CubicPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
        (ℝ ⊗[ℚ] V.CubicPairAlgebra)) α)) := by
  apply R.cubic_pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem cubic_pair_middle_bracket_agreement (α β : (Fin 3) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ _ : CubicReplicatedIndex, 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.cubicPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
            (ℝ ⊗[ℚ] V.CubicPairAlgebra)) α),
        realificationLieHom (V.cubicPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
            (ℝ ⊗[ℚ] V.CubicPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.cubicPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
            (ℝ ⊗[ℚ] V.CubicPairAlgebra)) α),
        realificationLieHom (V.cubicPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 3) ℚ
            (ℝ ⊗[ℚ] V.CubicPairAlgebra)) β)⁆ := by
  have h := R.middle_bracket_frequency α β hαβ
  rw [V.cubicPairFrequency_real] at h
  simp only [LieHom.map_lie] at h
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

theorem cubic_pair_eval_factors (n : Fin 3 → ℤ) :
    W.cubicAntisymmetricPair i j (n 1) (n 2) (n 0 + shift) * star (V.test.eval n) =
      V.cubicPairNiltest.observable (QuotientGroup.mk
        ((pi V.cubicPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 3 => 1) (fun k => (n k : ℝ)) R.slow *
          (pi V.cubicPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 3 => 1) (fun k => (n k : ℝ)) R.middle *
          (pi V.cubicPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 3 => 1) (fun k => (n k : ℝ)) R.rational)) := by
  rw [← V.cubicPairNiltest_eval n]
  exact R.eval_niltest V.cubicPairNiltest V.cubicPairPolynomial_eq_test n

theorem cubic_pair_top_layer_invariant (z : (pi V.cubicPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.cubicPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : CubicReplicatedIndex, 1)) (x : (pi V.cubicPairModels).Space) :
    V.cubicPairNiltest.observable (z • x) = V.cubicPairNiltest.observable x := by
  have htop : z ∈ (pi V.cubicPairModels).filtration.realification.subgroup
      (∑ _ : CubicReplicatedIndex, 1) :=
    (pi V.cubicPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.cubicPairNiltest_vertical z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.NativePolynomialOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift)))

include V in
theorem cubicOriginalComponent_cost : p + 4 ≤ cubicPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hr : 0 ≤ raisedNiltestBudget (p + q) :=
    (add_nonneg hp hq).trans (le_raisedNiltestBudget _)
  unfold cubicPairBudget
  linarith

noncomputable def cubicComparisonFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![-W.vertical.frequency, W.vertical.frequency] k

theorem cubicComparisonFrequency_apply (x : V.CubicPairAlgebra) :
    piFrequency V.cubicComparisonFrequencies x =
      W.vertical.frequency (V.cubicPairProjection 1 x) -
        W.vertical.frequency (V.cubicPairProjection 0 x) := by
  have h (x₀ x₁ : W.L) :
      0 + ((-W.vertical.frequency) x₀ + W.vertical.frequency x₁) =
        W.vertical.frequency x₁ - W.vertical.frequency x₀ := by
    simp only [LinearMap.neg_apply]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem cubicComparisonFrequency_real (x : ℝ ⊗[ℚ] V.CubicPairAlgebra) :
    realifyFunctional (piFrequency V.cubicComparisonFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 1) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 0) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.cubicComparisonFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

noncomputable def cubicPairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.cubicPairModels k).Niltest (fun _ : Fin 3 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some k => ![(W.cubicOriginalComponent a 1 2 0 shift).conjugate, W.cubicOriginalComponent b 2 1 0 shift] k

theorem cubicPairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.cubicPairComparisonTests a b k).ComplexityLE (cubicPairBudget p q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le)
      (V.cubicPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact (W.cubicOriginalComponent_complexity a 1 2 0 shift).mono V.cubicOriginalComponent_cost
    · exact (W.cubicOriginalComponent_complexity b 2 1 0 shift).mono V.cubicOriginalComponent_cost

theorem cubicPairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.cubicPairModels k).RealGroup)
    (hz : z ∈ (V.cubicPairModels k).filtration.realification.subgroup
      (∑ _ : CubicReplicatedIndex, 1)) (x : (V.cubicPairModels k).Space) :
    (V.cubicPairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.cubicComparisonFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.cubicPairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact Niltest.conjugate_vertical _ _ (W.cubicOriginalComponent_vertical a 1 2 0 shift) z hz x
    · exact W.cubicOriginalComponent_vertical b 2 1 0 shift z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

noncomputable def cubicPairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.cubicPairModels).Niltest (fun _ : Fin 3 => 1) :=
  piNiltest V.cubicPairModels (V.cubicPairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ cubicPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le))
    (V.cubicPairComparisonTests_complexity a b)

theorem cubicPairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.cubicPairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (cubicPairBudget p q)) :=
  piNiltest_complexity V.cubicPairModels (V.cubicPairComparisonTests a b) _ _ _

theorem cubicPairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.cubicPairComparisonNiltest a b).orbit = V.cubicPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.cubicPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem cubicPairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.cubicPairModels).Space) :
    (V.cubicPairComparisonNiltest a b).observable x =
      star (W.vertical.observable a (productProjection V.cubicPairModels (some 0) x)) *
        W.vertical.observable b (productProjection V.cubicPairModels (some 1) x) := by
  change (∏ k, (V.cubicPairComparisonTests a b k).observable
    (productProjection V.cubicPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (star (W.vertical.observable a
    (productProjection V.cubicPairModels (some 0) x)) *
      W.vertical.observable b (productProjection V.cubicPairModels (some 1) x)) = _
  exact one_mul _

theorem cubicPairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.cubicPairModels).RealGroup)
    (hz : z ∈ (pi V.cubicPairModels).filtration.realification.subgroup
      (∑ _ : CubicReplicatedIndex, 1)) (x : (pi V.cubicPairModels).Space) :
    (V.cubicPairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.cubicComparisonFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.cubicPairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.cubicPairModels (V.cubicPairComparisonTests a b)
    V.cubicComparisonFrequencies _ _ _ (V.cubicPairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

theorem cubic_pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.cubicPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.cubicPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : CubicReplicatedIndex, 1)) (x : (pi V.cubicPairModels).Space) :
    (V.cubicPairComparisonNiltest a b).observable (z • x) =
      (V.cubicPairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.cubicPairModels).filtration.realification.subgroup
      (∑ _ : CubicReplicatedIndex, 1) :=
    (pi V.cubicPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.cubicPairComparisonNiltest_vertical a b z htop, V.cubicComparisonFrequency_real,
    ← R.cubic_pair_top_agreement z.coord hz, sub_self]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)

noncomputable def cubicPairFrozenVector (k : Fin 2)
    (a b : (pi V.cubicPairModels).RealGroup) (out : Fin W.outputDim)
    (x : Fin 3 → ℤ) : ℂ :=
  W.vertical.observable out (productProjection V.cubicPairModels (some k)
    (QuotientGroup.mk (R.frozenMiddleValue a b x)))

theorem cubicPairFrozenVector_unit (k : Fin 2)
    (a b : (pi V.cubicPairModels).RealGroup) (x : Fin 3 → ℤ) :
    ∑ out, ‖R.cubicPairFrozenVector k a b out x‖ ^ 2 = 1 :=
  W.vertical.unit _

def HasCubicPairFrozenEquivalence (u b : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp u →
    ∀ a r : (pi V.cubicPairModels).RealGroup,
      (∀ i, |((pi V.cubicPairModels).basis.baseChange ℝ).repr a.coord i| ≤ Real.exp u) →
      ((pi V.cubicPairModels).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
      NativeIntegerVectorEquivalence 2 b (R.cubicPairFrozenVector 0 a r) (R.cubicPairFrozenVector 1 a r)

end NativePolynomialOrbitFactors

theorem exists_cubic_frozen_equivalence_budget (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p q r u : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ u →
      ∃ t : ℝ, 0 ≤ t ∧ r ≤ t ∧ u ≤ t ∧ p ≤ t ∧
        productNiltestBudget (cubicPairBudget p q) ≤ t ∧
        t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r u hp hq hr hu
  let v := p + q + r + u
  let b := 4 * (v + 1) + raisedNiltestBudget v + 6
  let t := productNiltestBudget b + v + 3
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hBt : cubicPairBudget p q ≤ b := by
    dsimp [cubicPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ cubicPairBudget p q := by
    unfold cubicPairBudget raisedNiltestBudget
    positivity
  have hprodmono : productNiltestBudget (cubicPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (cubicPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  exact ⟨t, ht, hrt, hut, hpt, htest, hsum⟩

theorem exists_cubic_pair_frozen_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)],
      0 ≤ r → 0 ≤ u → R.HasCubicPairFrozenEquivalence u ((p + q + r + u + C) ^ C) := by
  obtain ⟨a, _, hfrozen⟩ := exists_native_frozen_middle_expansion 2
  obtain ⟨C, hC, hbudget⟩ := exists_cubic_frozen_equivalence_budget a
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j shift V R _ _ _ _ hr hu m hm hmb left right hleft hright
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  obtain ⟨t, ht, hrt, hut, hpt, htest, hsum⟩ := hbudget p q r u hp hq hr hu
  have htC : t ≤ (p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + a) ^ a ≤ (p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hsum
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + q + r + u + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr (hpt.trans htC))
  refine ⟨hdim, hdim, ?_⟩
  intro out₀ out₁
  have hN : ∀ _k : Fin 3, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨F⟩ := hfrozen (pi V.cubicPairModels) (R.mono hrt hN)
    (V.cubicPairComparisonNiltest out₀ out₁) ht ((V.cubicPairComparisonNiltest_complexity out₀ out₁).mono htest)
    (R.cubic_pair_comparison_invariant out₀ out₁) m hm (hmb.trans (Real.exp_le_exp.mpr hut)) left right
    (fun k => (hleft k).trans (Real.exp_le_exp.mpr hut)) hright
  have hF : Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2
      ((p + q + r + u + C) ^ C) (fun x =>
        star ((V.cubicPairComparisonNiltest out₀ out₁).observable
          (QuotientGroup.mk (R.frozenMiddleValue left right x))))) :=
    ⟨F.conjugate.mono hcost⟩
  have heq : (fun x : Fin 3 → ℤ =>
      star ((V.cubicPairComparisonNiltest out₀ out₁).observable
        (QuotientGroup.mk (R.frozenMiddleValue left right x)))) =
      (fun x => R.cubicPairFrozenVector 0 left right out₀ x *
        star (R.cubicPairFrozenVector 1 left right out₁ x)) := by
    funext x
    rw [V.cubicPairComparisonNiltest_observable, star_mul, star_star]
    exact mul_comm _ _
  exact (congrArg (fun f : (Fin 3 → ℤ) → ℂ =>
    Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2
      ((p + q + r + u + C) ^ C) f)) heq).mp hF

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_cubic_pair_factored_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) q,
        ∃ V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) q,
          V.dim ≤ 8 * M.dim ∧
          (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) k x,
            V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
              V.eval k x) ∧
          NativeIntegerVectorEquivalence 2 q
            M.eval (fun k x => V.eval k (fun j => x j.1)) ∧
          NativeIntegerVectorEquivalence 2 q
            M.cubicMixedDerivative V.cubicTrilinearTriple ∧
          ∃ out : Fin M.outputDim, ∃ χ : ZMod N → AddChar (ZMod N) ℂ,
            (∀ h ∈ H, Real.exp (-q) ≤ ‖finiteFourierCoeff
              (fun n => multiplicativeDerivative f h n * star (M.evalCyclic N out (correlationInput h n))) (χ h)‖) ∧
            ∃ (branch : Bool) (i j : Fin V.outputDim × Fin V.outputDim),
              ∃ S : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
                Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
                (fun z => V.cubicAntisymmetricPair i j (z 1).val (z 2).val
                  (((z 0).val : ℤ) + -(if branch then (N : ℤ) else 0))),
                Nonempty (NativePolynomialOrbitFactors (pi S.cubicPairModels)
                  S.cubicPairPolynomial (piFrequency S.cubicPairFrequencies)
                  (fun _ : Fin 3 => (N : ℝ)) ((p + C) ^ C)) := by
  obtain ⟨a, _, hmodel⟩ := exists_cubic_kernel_correlated_model
  obtain ⟨b, _, hstep⟩ := exists_cubic_pair_step_drop
  obtain ⟨c, _, horbit⟩ := exists_cubic_pair_orbit_factors
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  let U := (Q + Q + Polynomial.C b) ^ b
  let T := (Q + Q + U + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + U + T)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + a) ^ a
  let u := (q + q + b) ^ b
  let t := (q + q + u + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsum : q + u + t ≤ (p + C) ^ C := by
    simpa [X, Q, U, T, q, u, t, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have huC : u ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hHdense, M, V, hdim, hsymm, hdiag, E, out, χ, hcorr,
    branch, i, j, hS⟩ := hmodel hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  have hS' : Nonempty (NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
      Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => V.cubicAntisymmetricPair i j (z 1).val (z 2).val
        (((z 0).val : ℤ) + -(if branch then (N : ℤ) else 0)))) := by
    simpa only [cyclicBranchOffset, sub_eq_add_neg] using hS
  obtain ⟨S⟩ := hS'
  obtain ⟨F⟩ := hstep S ((Real.exp_le_exp.mpr huC).trans hN)
  obtain ⟨R⟩ := horbit F hu ((Real.exp_le_exp.mpr htC).trans hN)
  exact ⟨q, hq, hqC, H, hH, hHdense, M, V, hdim, hsymm, hdiag, E,
    out, χ, hcorr, branch, i, j, S,
    ⟨R.mono htC (fun _ => by exact_mod_cast NeZero.pos N)⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPairFrozenEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeSampleCorrelation

variable {n m : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))

include V in
theorem mixedOriginalPairComparison_component_cost : p + 4 ≤ mixedPairBudget (tensorPowerBudget m p) q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : p ≤ tensorPowerBudget m p := (tensorPowerBudget_bounds m hp).1
  have hcost := V.mixedPairComparison_component_cost
  linarith only [hpow, hcost]

noncomputable def mixedOriginalPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => (W.tensorPower m).L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![W.vertical.frequency, -W.vertical.frequency] k

theorem mixedOriginalPairFrequency_apply (x : V.MixedPairAlgebra) :
    piFrequency V.mixedOriginalPairFrequencies x =
      W.vertical.frequency (V.mixedOriginalPairProjection 0 x) -
        W.vertical.frequency (V.mixedOriginalPairProjection 1 x) := by
  have h (x₀ x₁ : W.L) :
      0 + (W.vertical.frequency x₀ + (-W.vertical.frequency) x₁) =
        W.vertical.frequency x₀ - W.vertical.frequency x₁ := by
    simp only [LinearMap.neg_apply]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem mixedOriginalPairFrequency_real (x : ℝ ⊗[ℚ] V.MixedPairAlgebra) :
    realifyFunctional (piFrequency V.mixedOriginalPairFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 0) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedOriginalPairProjection 1) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.mixedOriginalPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

noncomputable def mixedOriginalPairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.mixedPairModels k).Niltest (fun _ : Fin (n + 2) => 1)
  | none => (V.test.raiseStep (by rw [mixedReplicated_totalDegree]; omega :
      n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)).oneOnOrbit
  | some k => ![W.mixedPairComponent a id, (W.mixedPairComponent b (mixedExchangeCoordinate n)).conjugate] k

theorem mixedOriginalPairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.mixedOriginalPairComparisonTests a b k).ComplexityLE (mixedPairBudget (tensorPowerBudget m p) q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
      (V.mixedPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact (W.mixedPairComponent_complexity a id).mono V.mixedOriginalPairComparison_component_cost
    · exact (W.mixedPairComponent_complexity b (mixedExchangeCoordinate n)).mono V.mixedOriginalPairComparison_component_cost

theorem mixedOriginalPairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.mixedPairModels k).RealGroup)
    (hz : z ∈ (V.mixedPairModels k).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (V.mixedPairModels k).Space) :
    (V.mixedOriginalPairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.mixedOriginalPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.mixedOriginalPairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact W.mixedPairComponent_vertical a id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.mixedPairComponent_vertical b (mixedExchangeCoordinate n)) z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

noncomputable def mixedOriginalPairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.mixedPairModels).Niltest (fun _ : Fin (n + 2) => 1) :=
  piNiltest V.mixedPairModels (V.mixedOriginalPairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ mixedPairBudget (tensorPowerBudget m p) q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le))
    (V.mixedOriginalPairComparisonTests_complexity a b)

theorem mixedOriginalPairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.mixedOriginalPairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q)) :=
  piNiltest_complexity V.mixedPairModels (V.mixedOriginalPairComparisonTests a b) _ _ _

theorem mixedOriginalPairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.mixedOriginalPairComparisonNiltest a b).orbit = V.mixedPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.mixedPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem mixedOriginalPairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.mixedPairModels).Space) :
    (V.mixedOriginalPairComparisonNiltest a b).observable x =
      W.vertical.observable a (productProjection V.mixedPairModels (some 0) x) *
        star (W.vertical.observable b (productProjection V.mixedPairModels (some 1) x)) := by
  change (∏ k, (V.mixedOriginalPairComparisonTests a b k).observable
    (productProjection V.mixedPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (W.vertical.observable a
    (productProjection V.mixedPairModels (some 0) x) *
      star (W.vertical.observable b (productProjection V.mixedPairModels (some 1) x))) = _
  exact one_mul _

theorem mixedOriginalPairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.mixedPairModels).RealGroup)
    (hz : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (pi V.mixedPairModels).Space) :
    (V.mixedOriginalPairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.mixedOriginalPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.mixedOriginalPairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.mixedPairModels (V.mixedOriginalPairComparisonTests a b)
    V.mixedOriginalPairFrequencies _ _ _ (V.mixedOriginalPairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {n m : ℕ} [NeZero m] {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

theorem mixed_original_pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.mixedPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (pi V.mixedPairModels).Space) :
    (V.mixedOriginalPairComparisonNiltest a b).observable (z • x) =
      (V.mixedOriginalPairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1) :=
    (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.mixedOriginalPairComparisonNiltest_vertical a b z htop,
    V.mixedOriginalPairFrequency_real, R.mixed_original_pair_top_agreement z.coord hz,
    sub_self]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

noncomputable def mixedPairFrozenVector (k : Fin 2)
    (a b : (pi V.mixedPairModels).RealGroup) (out : Fin W.outputDim)
    (x : Fin (n + 2) → ℤ) : ℂ :=
  W.vertical.observable out (productProjection V.mixedPairModels (some k)
    (QuotientGroup.mk (R.frozenMiddleValue a b x)))

theorem mixedPairFrozenVector_unit (k : Fin 2)
    (a b : (pi V.mixedPairModels).RealGroup) (x : Fin (n + 2) → ℤ) :
    ∑ out, ‖R.mixedPairFrozenVector k a b out x‖ ^ 2 = 1 :=
  W.vertical.unit _

def HasMixedPairFrozenEquivalence (u b : ℝ) : Prop :=
  ∀ den : ℕ, 0 < den → (den : ℝ) ≤ Real.exp u →
    ∀ a r : (pi V.mixedPairModels).RealGroup,
      (∀ i, |((pi V.mixedPairModels).basis.baseChange ℝ).repr a.coord i| ≤ Real.exp u) →
      ((pi V.mixedPairModels).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid den →
      NativeIntegerVectorEquivalence (n + 1) b (R.mixedPairFrozenVector 0 a r) (R.mixedPairFrozenVector 1 a r)

end NativePolynomialOrbitFactors

theorem exists_mixed_frozen_equivalence_budget (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p q r u : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ u →
      ∃ t : ℝ, 0 ≤ t ∧ r ≤ t ∧ u ≤ t ∧ p ≤ t ∧
        productNiltestBudget (mixedPairBudget p q) ≤ t ∧
        t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r u hp hq hr hu
  let v := p + q + r + u
  let b := 4 * (v + 1) + raisedNiltestBudget v + 6
  let t := productNiltestBudget b + v + 3
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hBt : mixedPairBudget p q ≤ b := by
    dsimp [mixedPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ mixedPairBudget p q := by
    unfold mixedPairBudget raisedNiltestBudget
    positivity
  have hprodmono : productNiltestBudget (mixedPairBudget p q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (mixedPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  exact ⟨t, ht, hrt, hut, hpt, htest, hsum⟩

theorem exists_mixed_pair_frozen_equivalence (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ} {m : ℕ} [NeZero m]
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)],
      0 ≤ r → 0 ≤ u → R.HasMixedPairFrozenEquivalence u ((tensorPowerBudget m p + q + r + u + C) ^ C) := by
  obtain ⟨a, _, hfrozen⟩ := exists_native_frozen_middle_expansion (n + 1)
  have hdegree : n + 1 + 1 = ∑ _ : MixedReplicatedIndex (n + 1), 1 :=
    (mixedReplicated_totalDegree n).symm
  rw [hdegree] at hfrozen
  obtain ⟨C, hC, hbudget⟩ := exists_mixed_frozen_equivalence_budget a
  refine ⟨C, hC, ?_⟩
  intro p q r u m _ W N _ i j V R _ _ _ _ hr hu den hm hmb left right hleft hright
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpk : p ≤ tensorPowerBudget m p := (tensorPowerBudget_bounds m hp).1
  obtain ⟨t, ht, hrt, hut, hpt, htest, hsum⟩ :=
    hbudget (tensorPowerBudget m p) q r u (hp.trans hpk) hq hr hu
  have htC : t ≤ (tensorPowerBudget m p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + a) ^ a ≤ (tensorPowerBudget m p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hsum
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((tensorPowerBudget m p + q + r + u + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr (hpk.trans (hpt.trans htC)))
  refine ⟨hdim, hdim, ?_⟩
  intro out₀ out₁
  have hN : ∀ _k : Fin (n + 2), (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨F⟩ := hfrozen (pi V.mixedPairModels) (R.mono hrt hN)
    (V.mixedOriginalPairComparisonNiltest out₀ out₁) ht ((V.mixedOriginalPairComparisonNiltest_complexity out₀ out₁).mono htest)
    (R.mixed_original_pair_comparison_invariant out₀ out₁) den hm (hmb.trans (Real.exp_le_exp.mpr hut)) left right
    (fun k => (hleft k).trans (Real.exp_le_exp.mpr hut)) hright
  have hF : Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1)
      ((tensorPowerBudget m p + q + r + u + C) ^ C) (fun x =>
        (V.mixedOriginalPairComparisonNiltest out₀ out₁).observable
          (QuotientGroup.mk (R.frozenMiddleValue left right x)))) :=
    ⟨F.mono hcost⟩
  have heq : (fun x : Fin (n + 2) → ℤ =>
      (V.mixedOriginalPairComparisonNiltest out₀ out₁).observable
        (QuotientGroup.mk (R.frozenMiddleValue left right x))) =
      (fun x => R.mixedPairFrozenVector 0 left right out₀ x *
        star (R.mixedPairFrozenVector 1 left right out₁ x)) := by
    funext x
    rw [V.mixedOriginalPairComparisonNiltest_observable]
    rfl
  exact (congrArg (fun f : (Fin (n + 2) → ℤ) → ℂ =>
    Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1)
      ((tensorPowerBudget m p + q + r + u + C) ^ C) f)) heq).mp hF

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticPairFrozenEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))

include V in
theorem quarticOriginalPairComparison_component_cost : p + 4 ≤ quarticPairBudget (tensorPowerBudget 6 p) q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : p ≤ tensorPowerBudget 6 p := (tensorPowerBudget_bounds 6 hp).1
  have hcost := V.quarticPairComparison_component_cost
  linarith only [hpow, hcost]

noncomputable def quarticOriginalPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => (W.tensorPower 6).L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![W.vertical.frequency, -W.vertical.frequency] k

theorem quarticOriginalPairFrequency_apply (x : V.QuarticPairAlgebra) :
    piFrequency V.quarticOriginalPairFrequencies x =
      W.vertical.frequency (V.quarticOriginalPairProjection 0 x) -
        W.vertical.frequency (V.quarticOriginalPairProjection 1 x) := by
  have h (x₀ x₁ : W.L) :
      0 + (W.vertical.frequency x₀ + (-W.vertical.frequency) x₁) =
        W.vertical.frequency x₀ - W.vertical.frequency x₁ := by
    simp only [LinearMap.neg_apply]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem quarticOriginalPairFrequency_real (x : ℝ ⊗[ℚ] V.QuarticPairAlgebra) :
    realifyFunctional (piFrequency V.quarticOriginalPairFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 0) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticOriginalPairProjection 1) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.quarticOriginalPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

noncomputable def quarticOriginalPairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.quarticPairModels k).Niltest (fun _ : Fin 4 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some k => ![W.quarticPairComponent a id, (W.quarticPairComponent b ![1, 0, 2, 3]).conjugate] k

theorem quarticOriginalPairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.quarticOriginalPairComparisonTests a b k).ComplexityLE (quarticPairBudget (tensorPowerBudget 6 p) q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
      (V.quarticPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact (W.quarticPairComponent_complexity a id).mono V.quarticOriginalPairComparison_component_cost
    · exact (W.quarticPairComponent_complexity b ![1, 0, 2, 3]).mono V.quarticOriginalPairComparison_component_cost

theorem quarticOriginalPairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.quarticPairModels k).RealGroup)
    (hz : z ∈ (V.quarticPairModels k).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1)) (x : (V.quarticPairModels k).Space) :
    (V.quarticOriginalPairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.quarticOriginalPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.quarticOriginalPairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact W.quarticPairComponent_vertical a id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.quarticPairComponent_vertical b ![1, 0, 2, 3]) z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

noncomputable def quarticOriginalPairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.quarticPairModels).Niltest (fun _ : Fin 4 => 1) :=
  piNiltest V.quarticPairModels (V.quarticOriginalPairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ quarticPairBudget (tensorPowerBudget 6 p) q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le))
    (V.quarticOriginalPairComparisonTests_complexity a b)

theorem quarticOriginalPairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.quarticOriginalPairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q)) :=
  piNiltest_complexity V.quarticPairModels (V.quarticOriginalPairComparisonTests a b) _ _ _

theorem quarticOriginalPairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.quarticOriginalPairComparisonNiltest a b).orbit = V.quarticPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.quarticPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem quarticOriginalPairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.quarticPairModels).Space) :
    (V.quarticOriginalPairComparisonNiltest a b).observable x =
      W.vertical.observable a (productProjection V.quarticPairModels (some 0) x) *
        star (W.vertical.observable b (productProjection V.quarticPairModels (some 1) x)) := by
  change (∏ k, (V.quarticOriginalPairComparisonTests a b k).observable
    (productProjection V.quarticPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (W.vertical.observable a
    (productProjection V.quarticPairModels (some 0) x) *
      star (W.vertical.observable b (productProjection V.quarticPairModels (some 1) x))) = _
  exact one_mul _

theorem quarticOriginalPairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.quarticPairModels).RealGroup)
    (hz : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1)) (x : (pi V.quarticPairModels).Space) :
    (V.quarticOriginalPairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.quarticOriginalPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.quarticOriginalPairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.quarticPairModels (V.quarticOriginalPairComparisonTests a b)
    V.quarticOriginalPairFrequencies _ _ _ (V.quarticOriginalPairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

theorem quartic_original_pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.quarticPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : QuarticReplicatedIndex, 1)) (x : (pi V.quarticPairModels).Space) :
    (V.quarticOriginalPairComparisonNiltest a b).observable (z • x) =
      (V.quarticOriginalPairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup
      (∑ _ : QuarticReplicatedIndex, 1) :=
    (pi V.quarticPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.quarticOriginalPairComparisonNiltest_vertical a b z htop,
    V.quarticOriginalPairFrequency_real, R.quartic_original_pair_top_agreement z.coord hz,
    sub_self]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

noncomputable def quarticPairFrozenVector (k : Fin 2)
    (a b : (pi V.quarticPairModels).RealGroup) (out : Fin W.outputDim)
    (x : Fin 4 → ℤ) : ℂ :=
  W.vertical.observable out (productProjection V.quarticPairModels (some k)
    (QuotientGroup.mk (R.frozenMiddleValue a b x)))

theorem quarticPairFrozenVector_unit (k : Fin 2)
    (a b : (pi V.quarticPairModels).RealGroup) (x : Fin 4 → ℤ) :
    ∑ out, ‖R.quarticPairFrozenVector k a b out x‖ ^ 2 = 1 :=
  W.vertical.unit _

def HasQuarticPairFrozenEquivalence (u b : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp u →
    ∀ a r : (pi V.quarticPairModels).RealGroup,
      (∀ i, |((pi V.quarticPairModels).basis.baseChange ℝ).repr a.coord i| ≤ Real.exp u) →
      ((pi V.quarticPairModels).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
      NativeIntegerVectorEquivalence 3 b (R.quarticPairFrozenVector 0 a r) (R.quarticPairFrozenVector 1 a r)

end NativePolynomialOrbitFactors

theorem exists_quartic_frozen_equivalence_budget (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p q r u : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ u →
      ∃ t : ℝ, 0 ≤ t ∧ r ≤ t ∧ u ≤ t ∧ p ≤ t ∧
        productNiltestBudget (quarticPairBudget p q) ≤ t ∧
        t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r u hp hq hr hu
  let v := p + q + r + u
  let b := 4 * (v + 1) + raisedNiltestBudget v + 6
  let t := productNiltestBudget b + v + 3
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hBt : quarticPairBudget p q ≤ b := by
    dsimp [quarticPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ quarticPairBudget p q := by
    unfold quarticPairBudget raisedNiltestBudget
    positivity
  have hprodmono : productNiltestBudget (quarticPairBudget p q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (quarticPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  exact ⟨t, ht, hrt, hut, hpt, htest, hsum⟩

theorem exists_quartic_pair_frozen_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)],
      0 ≤ r → 0 ≤ u → R.HasQuarticPairFrozenEquivalence u ((tensorPowerBudget 6 p + q + r + u + C) ^ C) := by
  obtain ⟨a, _, hfrozen⟩ := exists_native_frozen_middle_expansion 3
  obtain ⟨C, hC, hbudget⟩ := exists_quartic_frozen_equivalence_budget a
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j V R _ _ _ _ hr hu m hm hmb left right hleft hright
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpk : p ≤ tensorPowerBudget 6 p := (tensorPowerBudget_bounds 6 hp).1
  obtain ⟨t, ht, hrt, hut, hpt, htest, hsum⟩ :=
    hbudget (tensorPowerBudget 6 p) q r u (hp.trans hpk) hq hr hu
  have htC : t ≤ (tensorPowerBudget 6 p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + a) ^ a ≤ (tensorPowerBudget 6 p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hsum
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((tensorPowerBudget 6 p + q + r + u + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr (hpk.trans (hpt.trans htC)))
  refine ⟨hdim, hdim, ?_⟩
  intro out₀ out₁
  have hN : ∀ _k : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨F⟩ := hfrozen (pi V.quarticPairModels) (R.mono hrt hN)
    (V.quarticOriginalPairComparisonNiltest out₀ out₁) ht ((V.quarticOriginalPairComparisonNiltest_complexity out₀ out₁).mono htest)
    (R.quartic_original_pair_comparison_invariant out₀ out₁) m hm (hmb.trans (Real.exp_le_exp.mpr hut)) left right
    (fun k => (hleft k).trans (Real.exp_le_exp.mpr hut)) hright
  have hF : Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3
      ((tensorPowerBudget 6 p + q + r + u + C) ^ C) (fun x =>
        (V.quarticOriginalPairComparisonNiltest out₀ out₁).observable
          (QuotientGroup.mk (R.frozenMiddleValue left right x)))) :=
    ⟨F.mono hcost⟩
  have heq : (fun x : Fin 4 → ℤ =>
      (V.quarticOriginalPairComparisonNiltest out₀ out₁).observable
        (QuotientGroup.mk (R.frozenMiddleValue left right x))) =
      (fun x => R.quarticPairFrozenVector 0 left right out₀ x *
        star (R.quarticPairFrozenVector 1 left right out₁ x)) := by
    funext x
    rw [V.quarticOriginalPairComparisonNiltest_observable]
    rfl
  exact (congrArg (fun f : (Fin 4 → ℤ) → ℂ =>
    Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3
      ((tensorPowerBudget 6 p + q + r + u + C) ^ C) f)) heq).mp hF

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CubicPairCoordinateTest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift)))

noncomputable def cubicPairCoordinateTests (k : Fin 2) (out : Fin W.outputDim) :
    ∀ l, (V.cubicPairModels l).Niltest (fun _ : Fin 3 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some l =>
      ![![W.cubicOriginalComponent out 1 2 0 shift, (W.cubicOriginalComponent out 2 1 0 shift).oneOnOrbit],
        ![(W.cubicOriginalComponent out 1 2 0 shift).oneOnOrbit, W.cubicOriginalComponent out 2 1 0 shift]] k l

theorem cubicPairCoordinateTests_complexity (k : Fin 2) (out : Fin W.outputDim) (l : Option (Fin 2)) :
    (V.cubicPairCoordinateTests k out l).ComplexityLE (cubicPairBudget p q) := by
  have htwo : 2 ≤ cubicPairBudget p q :=
    (by norm_num : (2 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  cases l with
  | none => exact Niltest.oneOnOrbit_complexity _ htwo (V.cubicPairTests_complexity none).1
  | some l =>
    fin_cases k <;> fin_cases l
    · exact (W.cubicOriginalComponent_complexity out 1 2 0 shift).mono V.cubicOriginalComponent_cost
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.cubicPairTests_complexity (some 1)).1
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.cubicPairTests_complexity (some 0)).1
    · exact (W.cubicOriginalComponent_complexity out 2 1 0 shift).mono V.cubicOriginalComponent_cost

variable [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

noncomputable def cubicPairCoordinateNiltest (k : Fin 2) (out : Fin W.outputDim) :
    (pi V.cubicPairModels).Niltest (fun _ : Fin 3 => 1) :=
  piNiltest V.cubicPairModels (V.cubicPairCoordinateTests k out)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ cubicPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le))
    (V.cubicPairCoordinateTests_complexity k out)

theorem cubicPairCoordinateNiltest_complexity (k : Fin 2) (out : Fin W.outputDim) :
    (V.cubicPairCoordinateNiltest k out).ComplexityLE
      (productNiltestBudget (cubicPairBudget p q)) :=
  piNiltest_complexity V.cubicPairModels (V.cubicPairCoordinateTests k out) _ _ _

theorem cubicPairCoordinateNiltest_observable (k : Fin 2) (out : Fin W.outputDim)
    (x : (pi V.cubicPairModels).Space) :
    (V.cubicPairCoordinateNiltest k out).observable x =
      W.vertical.observable out (productProjection V.cubicPairModels (some k) x) := by
  change (∏ l, (V.cubicPairCoordinateTests k out l).observable
    (productProjection V.cubicPairModels l x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * (W.vertical.observable out
      (productProjection V.cubicPairModels (some 0) x) * 1) = _
    simp only [one_mul, mul_one]
    rfl
  · change 1 * (1 * W.vertical.observable out
      (productProjection V.cubicPairModels (some 1) x)) = _
    simp only [one_mul]
    rfl

theorem cubicPairCoordinateNiltest_orbit (k : Fin 2) (out : Fin W.outputDim) :
    (V.cubicPairCoordinateNiltest k out).orbit = V.cubicPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun l => (V.cubicPairModels l).filtration))
  funext l
  cases l with
  | none => rfl
  | some l => fin_cases k <;> fin_cases l <;> rfl

theorem cubicPairCoordinateNiltest_eval (k : Fin 2) (out : Fin W.outputDim) (n : Fin 3 → ℤ) :
    (V.cubicPairCoordinateNiltest k out).eval n =
      W.eval out (cubicTrilinearInput (n k.succ) (n k.rev.succ) (n 0 + shift)) := by
  rw [cubicPairCoordinateNiltest, piNiltest_eval, Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * ((W.cubicOriginalComponent out 1 2 0 shift).eval n * 1) = _
    rw [one_mul, mul_one, W.cubicOriginalComponent_eval]
    rfl
  · change 1 * (1 * (W.cubicOriginalComponent out 2 1 0 shift).eval n) = _
    rw [one_mul, one_mul, W.cubicOriginalComponent_eval]
    rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedPairCoordinateTest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {n m : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))

noncomputable def mixedPairCoordinateTests (k : Fin 2) (out : Fin W.outputDim) :
    ∀ l, (V.mixedPairModels l).Niltest (fun _ : Fin (n + 2) => 1)
  | none => (V.test.raiseStep (by rw [mixedReplicated_totalDegree]; omega :
      n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)).oneOnOrbit
  | some l =>
      ![![W.mixedPairComponent out id, (W.mixedPairComponent out (mixedExchangeCoordinate n)).oneOnOrbit],
        ![(W.mixedPairComponent out id).oneOnOrbit, W.mixedPairComponent out (mixedExchangeCoordinate n)]] k l

theorem mixedPairCoordinateTests_complexity (k : Fin 2) (out : Fin W.outputDim) (l : Option (Fin 2)) :
    (V.mixedPairCoordinateTests k out l).ComplexityLE (mixedPairBudget (tensorPowerBudget m p) q) := by
  have htwo : 2 ≤ mixedPairBudget (tensorPowerBudget m p) q :=
    (by norm_num : (2 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le
  cases l with
  | none => exact Niltest.oneOnOrbit_complexity _ htwo (V.mixedPairTests_complexity none).1
  | some l =>
    fin_cases k <;> fin_cases l
    · exact (W.mixedPairComponent_complexity out id).mono V.mixedOriginalPairComparison_component_cost
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.mixedPairTests_complexity (some 1)).1
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.mixedPairTests_complexity (some 0)).1
    · exact (W.mixedPairComponent_complexity out (mixedExchangeCoordinate n)).mono V.mixedOriginalPairComparison_component_cost

variable [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

noncomputable def mixedPairCoordinateNiltest (k : Fin 2) (out : Fin W.outputDim) :
    (pi V.mixedPairModels).Niltest (fun _ : Fin (n + 2) => 1) :=
  piNiltest V.mixedPairModels (V.mixedPairCoordinateTests k out)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ mixedPairBudget (tensorPowerBudget m p) q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le))
    (V.mixedPairCoordinateTests_complexity k out)

theorem mixedPairCoordinateNiltest_complexity (k : Fin 2) (out : Fin W.outputDim) :
    (V.mixedPairCoordinateNiltest k out).ComplexityLE
      (productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q)) :=
  piNiltest_complexity V.mixedPairModels (V.mixedPairCoordinateTests k out) _ _ _

theorem mixedPairCoordinateNiltest_observable (k : Fin 2) (out : Fin W.outputDim)
    (x : (pi V.mixedPairModels).Space) :
    (V.mixedPairCoordinateNiltest k out).observable x =
      W.vertical.observable out (productProjection V.mixedPairModels (some k) x) := by
  change (∏ l, (V.mixedPairCoordinateTests k out l).observable
    (productProjection V.mixedPairModels l x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * (W.vertical.observable out
      (productProjection V.mixedPairModels (some 0) x) * 1) = _
    simp only [one_mul, mul_one]
    rfl
  · change 1 * (1 * W.vertical.observable out
      (productProjection V.mixedPairModels (some 1) x)) = _
    simp only [one_mul]
    rfl

theorem mixedPairCoordinateNiltest_orbit (k : Fin 2) (out : Fin W.outputDim) :
    (V.mixedPairCoordinateNiltest k out).orbit = V.mixedPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun l => (V.mixedPairModels l).filtration))
  funext l
  cases l with
  | none => rfl
  | some l => fin_cases k <;> fin_cases l <;> rfl

theorem mixedPairCoordinateNiltest_eval (k : Fin 2) (out : Fin W.outputDim) (x : Fin (n + 2) → ℤ) :
    (V.mixedPairCoordinateNiltest k out).eval x =
      W.eval out (mixedSlotInput (x (![0, 1] k)) (x (![1, 0] k))
        (fun j => x j.succ.succ)) := by
  rw [mixedPairCoordinateNiltest, piNiltest_eval, Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * ((W.mixedPairComponent out id).eval x * 1) = _
    rw [one_mul, mul_one, W.mixedPairComponent_eval]
    rfl
  · change 1 * (1 * (W.mixedPairComponent out (mixedExchangeCoordinate n)).eval x) = _
    rw [one_mul, one_mul, W.mixedPairComponent_eval]
    rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuarticPairCoordinateTest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))

noncomputable def quarticPairCoordinateTests (k : Fin 2) (out : Fin W.outputDim) :
    ∀ l, (V.quarticPairModels l).Niltest (fun _ : Fin 4 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some l =>
      ![![W.quarticPairComponent out id, (W.quarticPairComponent out ![1, 0, 2, 3]).oneOnOrbit],
        ![(W.quarticPairComponent out id).oneOnOrbit, W.quarticPairComponent out ![1, 0, 2, 3]]] k l

theorem quarticPairCoordinateTests_complexity (k : Fin 2) (out : Fin W.outputDim) (l : Option (Fin 2)) :
    (V.quarticPairCoordinateTests k out l).ComplexityLE (quarticPairBudget (tensorPowerBudget 6 p) q) := by
  have htwo : 2 ≤ quarticPairBudget (tensorPowerBudget 6 p) q :=
    (by norm_num : (2 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  cases l with
  | none => exact Niltest.oneOnOrbit_complexity _ htwo (V.quarticPairTests_complexity none).1
  | some l =>
    fin_cases k <;> fin_cases l
    · exact (W.quarticPairComponent_complexity out id).mono V.quarticOriginalPairComparison_component_cost
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.quarticPairTests_complexity (some 1)).1
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.quarticPairTests_complexity (some 0)).1
    · exact (W.quarticPairComponent_complexity out ![1, 0, 2, 3]).mono V.quarticOriginalPairComparison_component_cost

variable [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

noncomputable def quarticPairCoordinateNiltest (k : Fin 2) (out : Fin W.outputDim) :
    (pi V.quarticPairModels).Niltest (fun _ : Fin 4 => 1) :=
  piNiltest V.quarticPairModels (V.quarticPairCoordinateTests k out)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ quarticPairBudget (tensorPowerBudget 6 p) q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le))
    (V.quarticPairCoordinateTests_complexity k out)

theorem quarticPairCoordinateNiltest_complexity (k : Fin 2) (out : Fin W.outputDim) :
    (V.quarticPairCoordinateNiltest k out).ComplexityLE
      (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q)) :=
  piNiltest_complexity V.quarticPairModels (V.quarticPairCoordinateTests k out) _ _ _

theorem quarticPairCoordinateNiltest_observable (k : Fin 2) (out : Fin W.outputDim)
    (x : (pi V.quarticPairModels).Space) :
    (V.quarticPairCoordinateNiltest k out).observable x =
      W.vertical.observable out (productProjection V.quarticPairModels (some k) x) := by
  change (∏ l, (V.quarticPairCoordinateTests k out l).observable
    (productProjection V.quarticPairModels l x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * (W.vertical.observable out
      (productProjection V.quarticPairModels (some 0) x) * 1) = _
    simp only [one_mul, mul_one]
    rfl
  · change 1 * (1 * W.vertical.observable out
      (productProjection V.quarticPairModels (some 1) x)) = _
    simp only [one_mul]
    rfl

theorem quarticPairCoordinateNiltest_orbit (k : Fin 2) (out : Fin W.outputDim) :
    (V.quarticPairCoordinateNiltest k out).orbit = V.quarticPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun l => (V.quarticPairModels l).filtration))
  funext l
  cases l with
  | none => rfl
  | some l => fin_cases k <;> fin_cases l <;> rfl

theorem quarticPairCoordinateNiltest_eval (k : Fin 2) (out : Fin W.outputDim) (n : Fin 4 → ℤ) :
    (V.quarticPairCoordinateNiltest k out).eval n =
      W.eval out (quarticInput (n (![0, 1] k)) ![n (![1, 0] k), n 2, n 3]) := by
  rw [quarticPairCoordinateNiltest, piNiltest_eval, Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * ((W.quarticPairComponent out id).eval n * 1) = _
    rw [one_mul, mul_one, W.quarticPairComponent_eval]
    rfl
  · change 1 * (1 * (W.quarticPairComponent out ![1, 0, 2, 3]).eval n) = _
    rw [one_mul, one_mul, W.quarticPairComponent_eval]
    rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.StepOneFamilyFourier
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff

theorem exists_fourier_of_stepOne_cross_family :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N]
      {p : ℝ}, 0 ≤ p → ∀ (a b : I → ZMod N → ℂ) (K : I → (Fin 2 → ℤ) → ℂ),
      (∀ i n, ‖a i n‖ ≤ 1) → (∀ i n, ‖b i n‖ ≤ 1) →
      (∀ i, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 p (K i))) →
      Real.exp (-p) ≤ (𝔼 i, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        (a i n * star (b i (n + h))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖) →
      ∃ χ : I → AddChar (ZMod N) ℂ,
        Real.exp (-((p + C) ^ C)) ≤ 𝔼 i, ‖finiteFourierCoeff (b i) (χ i)‖ := by
  obtain ⟨A, _, hfourier⟩ := exists_fourier_of_stepOne_cross_correlation
  let X : Polynomial ℕ := Polynomial.X
  let T := 3 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (T + X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro I _ _ N _ p hp a b K ha hb hK hcorr
  classical
  let c (i : I) := 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
    (a i n * star (b i (n + h))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖
  let z (i : I) := Real.exp (-(2 * p)) * c i
  let t := 3 * p + 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hc0 (i : I) : 0 ≤ c i := Finset.expect_nonneg (fun _ _ => norm_nonneg _)
  have hcap (i : I) : c i ≤ Real.exp (2 * p) := by
    apply Finset.expect_le Finset.univ_nonempty
    intro h _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((Classical.choice (hK i)).norm_eval_le _)
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i n)).trans (hb i (n + h))
  have hzcap (i : I) : z i ≤ 1 := by
    calc
      _ ≤ Real.exp (-(2 * p)) * Real.exp (2 * p) :=
        mul_le_mul_of_nonneg_left (hcap i) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hzmean : Real.exp (-(3 * p)) ≤ 𝔼 i, z i := by
    change Real.exp (-(3 * p)) ≤ 𝔼 i, Real.exp (-(2 * p)) * c i
    rw [← Finset.mul_expect]
    have heq : Real.exp (-(3 * p)) = Real.exp (-(2 * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  obtain ⟨S, hS, hlarge⟩ := exists_dense_level_set z (Real.exp_nonneg (-(3 * p))) hzcap hzmean
  have hhalf : Real.exp (-t) ≤ Real.exp (-(3 * p)) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-t) * Real.exp 2 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hzle (i : I) : z i ≤ c i := mul_le_of_le_one_left (hc0 i)
    (Real.exp_le_one_iff.mpr (by linarith))
  have hcharacter (i : I) (hi : i ∈ S) : ∃ χ : AddChar (ZMod N) ℂ,
      Real.exp (-((t + p + A) ^ A)) ≤ ‖finiteFourierCoeff (b i) χ‖ := by
    have hc : Real.exp (-t) ≤ c i := hhalf.trans ((hlarge i hi).trans (hzle i))
    obtain ⟨V⟩ := NativeMeanRowCorrelation.exists_of_expansion
      (Classical.choice (hK i)) ht hc
    exact hfourier V.model (by linarith : 0 ≤ t + p) V.test V.complexity
      (a i) (b i) (ha i) (hb i) V.correlation
  let χ (i : I) : AddChar (ZMod N) ℂ := if hi : i ∈ S then Classical.choose (hcharacter i hi) else 1
  have hmass := dense_set_mean_lower_bound S (fun i => ‖finiteFourierCoeff (b i) (χ i)‖)
    (fun _ => norm_nonneg _) (Real.exp_nonneg (-((t + p + A) ^ A)))
    ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hS)
    (fun i hi => by simpa only [χ, dite_eq_left hi] using Classical.choose_spec (hcharacter i hi))
  have hcost : t + (t + p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨χ, (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans ?_⟩
  have heq : Real.exp (-(t + (t + p + A) ^ A)) =
      Real.exp (-t) * Real.exp (-((t + p + A) ^ A)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [heq]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CubeSignalCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def fullCubeSignal {G : Type*} [AddCommGroup G] {d : ℕ}
    (f : G → ℂ) (x : Fin (d + 3) → G) : ℂ :=
  cubeProduct f (List.ofFn (fun j => x ((1 : Fin (d + 3)).succAbove j))) (x 1)

theorem booleanWeight_true (d : ℕ) : booleanWeight (fun _ : Fin d => true) = d := by
  simp [booleanWeight]

theorem cubeShift_true {G : Type*} [AddCommGroup G] {d : ℕ} (k : Fin d → G) :
    cubeShift k (fun _ => true) = ∑ i, k i := by simp [cubeShift]

theorem exists_false_of_ne_true {d : ℕ} {ω : Fin d → Bool}
    (h : ω ≠ fun _ => true) : ∃ j, ω j = false := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  refine ⟨j, ?_⟩
  cases he : ω j <;> simp_all

theorem cubeShift_congr_selected {G : Type*} [AddCommGroup G] {d : ℕ}
    (k l : Fin d → G) (ω : Fin d → Bool) (h : ∀ i, ω i = true → k i = l i) :
    cubeShift k ω = cubeShift l ω := by
  unfold cubeShift
  apply Finset.sum_congr rfl
  intro i _
  cases hi : ω i with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true => simp only [ite_true]; exact h i hi

theorem fullCube_input_independent {G : Type*} [AddCommGroup G] {d : ℕ}
    (ω : Fin (d + 2) → Bool) (j : Fin (d + 2)) (hj : ω j = false)
    (x y : Fin (d + 3) → G)
    (hxy : ∀ k, k ≠ (1 : Fin (d + 3)).succAbove j → x k = y k) :
    x 1 + cubeShift (fun k => x ((1 : Fin (d + 3)).succAbove k)) ω =
      y 1 + cubeShift (fun k => y ((1 : Fin (d + 3)).succAbove k)) ω := by
  rw [hxy 1 (Fin.ne_succAbove 1 j)]
  congr 1
  apply cubeShift_congr_selected
  intro k hk
  apply hxy
  intro heq
  have hkj : k = j := Fin.succAbove_right_injective heq
  subst k
  simp only [hj, Bool.false_eq_true] at hk

theorem mixedCubeInput_independent {d : ℕ} (ω : Fin d → Bool) (j : Fin d) (hj : ω j = false)
    (x y : Fin (d + 2) → ℤ) (hxy : ∀ k, k ≠ j.succ.succ → x k = y k) :
    mixedCubeInput ω x = mixedCubeInput ω y := by
  have hzero : (0 : Fin (d + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero j.succ).symm
  have hone : (1 : Fin (d + 2)) ≠ j.succ.succ := by
    intro heq
    have h : (0 : Fin (d + 1)) = j.succ := Fin.succ_inj.mp heq
    exact (Fin.succ_ne_zero j).symm h
  unfold mixedCubeInput
  rw [hxy 0 hzero, hxy 1 hone]
  congr 2
  apply cubeShift_congr_selected
  intro k hk
  apply hxy
  intro heq
  have hkj : k = j := Fin.succ_inj.mp (Fin.succ_inj.mp heq)
  subst k
  simp only [hj, Bool.false_eq_true] at hk

theorem mixedCubeInput_true {d : ℕ} (x : Fin (d + 2) → ℤ) :
    mixedCubeInput (fun _ => true) x = correlationInput (x 0) (∑ j : Fin (d + 1), x j.succ) := by
  unfold mixedCubeInput
  rw [cubeShift_true]
  exact congrArg (correlationInput (x 0)) (Fin.sum_univ_succ (fun j : Fin (d + 1) => x j.succ)).symm

theorem fullCubeSignal_profile {d N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :
    fullCubeSignal (fun z : ℤ => f (z : ZMod N)) (mixedDifferencePoint t n) =
      cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) := by
  have htuple : (fun j => ((mixedDifferencePoint t n ((1 : Fin (d + 3)).succAbove j) : ℤ) : ZMod N)) =
      Fin.cons (t.1 0) (mixedDifferenceShifts t) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [mixedDifferencePoint]
    · simp [Fin.one_succAbove_succ, mixedDifferencePoint]
  have hbase : mixedDifferencePoint t n 1 = n := rfl
  have hlist : List.ofFn t.1 = t.1 0 :: List.ofFn (Fin.tail t.1) := by
    rw [List.ofFn_succ]
    rfl
  unfold fullCubeSignal
  have hmap := cubeProduct_comp_addHom (Int.castAddHom (ZMod N)) f
    (List.ofFn (fun j => mixedDifferencePoint t n ((1 : Fin (d + 3)).succAbove j)))
    (mixedDifferencePoint t n 1)
  simp only [Int.coe_castAddHom] at hmap
  rw [hmap, List.map_ofFn]
  change cubeProduct f
    (List.ofFn (fun j => ((mixedDifferencePoint t n ((1 : Fin (d + 3)).succAbove j) : ℤ) : ZMod N)))
    ((mixedDifferencePoint t n 1 : ℤ) : ZMod N) = _
  rw [htuple, hbase, List.ofFn_cons, mixedDifferenceShifts, List.ofFn_cons, hlist]
  exact cubeProduct_swap_head f (t.1 0) t.2 _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedProfileCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def mixedProfileFromCoordinates {d : ℕ} {α : Type*} (x : Fin (d + 3) → α) :
    (Fin (d + 1) → α) × α :=
  (Fin.cons (x 0) (fun j => x j.succ.succ.succ), x 2)

def mixedProfileEquiv (d : ℕ) (α : Type*) :
    (((Fin (d + 1) → α) × α) × α) ≃ (Fin (d + 3) → α) where
  toFun t := Fin.cons (t.1.1 0) (Fin.cons t.2 (Fin.cons t.1.2 (Fin.tail t.1.1)))
  invFun x := (mixedProfileFromCoordinates x, x 1)
  left_inv := by
    rintro ⟨⟨t, u⟩, n⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i
        exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    · rfl
  right_inv := by
    intro x
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    exact Fin.cases rfl (fun _ => rfl) k

theorem mixedProfileFromCoordinates_independent {d : ℕ} {α : Type*}
    (x y : Fin (d + 3) → α) (h : ∀ k, k ≠ 1 → x k = y k) :
    mixedProfileFromCoordinates x = mixedProfileFromCoordinates y := by
  have h1 : (1 : Fin (d + 3)).val = 1 := Fin.val_one (d + 1)
  have h2 : (2 : Fin (d + 3)).val = 2 := by
    change 2 % (d + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h 0 (by
        intro e
        have he := congrArg Fin.val e
        norm_num only [Fin.val_zero, h1] at he)
    · exact h j.succ.succ.succ (by
        intro e
        have he := congrArg Fin.val e
        simp only [Fin.val_succ, h1] at he
        omega)
  · exact h 2 (by
      intro e
      have he := congrArg Fin.val e
      norm_num only [h2, h1] at he)

theorem mixedProfileFromCoordinates_point {d N : ℕ} [NeZero N]
    (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :
    mixedProfileFromCoordinates (fun i => (mixedDifferencePoint t n i : ZMod N)) = t := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [mixedProfileFromCoordinates, mixedDifferencePoint, mixedDifferenceShifts]
  · change ((t.2.val : ℤ) : ZMod N) = t.2
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mixedProfileEquiv_point {d N : ℕ}
    (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ZMod N) :
    (fun i => ((mixedProfileEquiv d (ZMod N) (t, n) i).val : ℤ)) =
      mixedDifferencePoint t (n.val : ℤ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  exact Fin.cases rfl (fun _ => rfl) k

theorem mixedProfile_sum_cast {d N : ℕ} [NeZero N]
    (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ZMod N) :
    ((∑ i, mixedDifferencePoint t (n.val : ℤ) i : ℤ) : ZMod N) =
      ∑ i, mixedProfileEquiv d (ZMod N) (t, n) i := by
  rw [← mixedProfileEquiv_point]
  simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mixedProfile_average {d : ℕ} {α : Type*} [Fintype α]
    (F : (Fin (d + 3) → α) → ℂ) :
    (𝔼 x, F x) = 𝔼 t : (Fin (d + 1) → α) × α, 𝔼 n : α,
      F (mixedProfileEquiv d α (t, n)) := by
  calc
    _ = 𝔼 t : ((Fin (d + 1) → α) × α) × α, F (mixedProfileEquiv d α t) :=
      (Fintype.expect_equiv (mixedProfileEquiv d α) _ F (fun _ => rfl)).symm
    _ = _ := expect_prod_split _

theorem mixedProfile_card (d N : ℕ) [NeZero N] :
    Fintype.card ((Fin (d + 1) → ZMod N) × ZMod N) = N ^ (d + 2) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorDetectedPotentialData
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie
open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_translationMajorDetectedPotentialData (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ B L ι : Type} [Fintype B] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (w : B → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
      {e : ℕ} (D : RationalFilteredNilmanifold L d e),
      let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      ∀ (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : σ => 1))
        (partner : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
        (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
        (η : weightedSubalgebra w d →ₗ[ℚ] ℚ),
        η (centralRationalElement w d hd 1) = 1 →
      ∀ (T : σ → ℝ) (p : ℝ), 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
        (Fintype.card B : ℝ) ≤ p →
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ p) →
        N.filtration.ControlledSymbolFactorization b ω hLayers
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) T
          (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
            D orbit partner b ω hLayers) p →
      ∃ (l : ℕ) (E P R : N.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
        (W : LieSubalgebra ℚ N.filtration.AssociatedGraded)
        (v : ι → N.filtration.AssociatedGraded)
        (U : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial B ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
        E * P * R = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          D orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1) T (Real.exp p) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l R ∧
        (∀ t : σ → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : σ => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : σ => 1))
              P.coord)) ∈ realificationLieSubalgebra U) ∧
        U = W.map (weightedTranslationGradedProjection N.filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered
            (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)) ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (N.filtration.associatedGradedBasis b ω hLayers) ω W.toSubmodule ∧
        (∀ i j, rationalLogHeight ((N.filtration.associatedGradedBasis b ω hLayers).repr (v i) j) ≤ p) ∧
        P.coord ∈ realificationLieSubalgebra
          (N.filtration.symbolPointwiseSubalgebra b ω hLayers (fun _ : σ => 1) W) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤
          Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        ∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) := by
  obtain ⟨C, hC, hpotential⟩ := exists_associatedGraded_controlled_potential d hd
  refine ⟨C, hC, ?_⟩
  intro σ B L ι _ _ _ _ w hw hwd _ M hM e D N orbit partner b ω hLayers η hη
    T p hp hι hB hb hfactor
  obtain ⟨l, E, P, R, W, v, hl, hlp, hprod, hE, hR, hv, hW, hheight, hkill, hP⟩ := hfactor
  let φ : PairAlgebra (weightedSubalgebra w d) L →ₗ⁅ℚ⁆ weightedSubalgebra w d := liePiEval true
  have hφ : ∀ j, ∀ x ∈ N.filtration.layer j, φ x ∈ (weightedFiltration w d hwd).layer j :=
    pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
  let U := W.map (weightedTranslationGradedProjection N.filtration w d hw hwd φ hφ)
  have hentries (i : ι) (j : WeightedBasisIndex w d) :
      rationalLogHeight ((weightedBasis w d hw).repr (φ (b i)) j) ≤ p := by
    have h := productProjection_coordinate_logHeight
      (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      (b i) (hb i) true (weightedIndexOrder w d j)
    change rationalLogHeight ((weightedOrderedBasis w d hw).repr (φ (b i))
      (weightedIndexOrder w d j)) ≤ p at h
    have he := weightedOrderedBasis_repr w d hw (φ (b i)) (weightedIndexOrder w d j)
    have he' : (weightedOrderedBasis w d hw).repr (φ (b i)) (weightedIndexOrder w d j) =
        (weightedBasis w d hw).repr (φ (b i)) j :=
      he.trans (congrArg ((weightedBasis w d hw).repr (φ (b i)))
        ((weightedIndexOrder w d).symm_apply_apply j))
    exact he' ▸ h
  have hkill' : ∀ x ∈ W,
      basisGradeProjection (N.filtration.associatedGradedBasis b ω hLayers) ω d x = x →
      N.filtration.gradedFrequency b ω hLayers (η.comp φ.toLinearMap) x = 0 := by
    simpa only [pairFrequency_zero_comp] using hkill
  obtain ⟨V, q, hV, hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hpotential N.filtration b ω hLayers w hw hwd φ hφ W hW v hv p hp hι hB
      hentries hheight η hη hkill'
  refine ⟨l, E, P, R, W, v, U, V, q, hl, hlp, hprod, hE, hR, ?_, rfl, hv, hW, hheight, hP, hV, hderiv,
    hq, hqp, hgrid, hmass, hcoeff⟩
  intro t
  have hm := N.filtration.projected_realSymbolRepresentative_mem_homogeneous_image
    (weightedFiltration w d hwd) b ω hLayers
    (weightedBasis w d hw) (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ (fun _ : σ => 1) W P.coord hP t
  convert hm using 1
  rfl

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DetectedTranslationMajorBase
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

section General

variable {B ι J L : Type*} [Fintype B] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s)
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra w d)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ (weightedFiltration w d hwd).layer j)

noncomputable def detectedTranslationProjectedGenerators (v : J → F.AssociatedGraded) :
    J → weightedSubalgebra w d :=
  fun j => weightedTranslationGradedProjection F w d hw hwd φ hφ (v j)

noncomputable def detectedTranslationProjectedBaseMatrix (v : J → F.AssociatedGraded) :
    Matrix B J ℚ :=
  fun i j => (detectedTranslationProjectedGenerators F w d hw hwd φ hφ v j).val.base i

theorem detectedTranslationProjectedGenerators_span
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : J → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (detectedTranslationProjectedGenerators F w d hw hwd φ hφ v)) =
      (W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)).toSubmodule :=
  F.homogeneousGradedProjection_span (weightedFiltration w d hwd)
    (weightedBasis w d hw) (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ W v hv

theorem detectedTranslationProjectedBaseMatrix_span
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : J → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (fun j i => detectedTranslationProjectedBaseMatrix F w d hw hwd φ hφ v i j)) =
      (W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)).toSubmodule.map
        (baseLinear.comp (weightedSubalgebra w d).subtype) :=
  (coordinateImage_eq_span _ _ (detectedTranslationProjectedGenerators_span F w d hw hwd φ hφ W v hv)
    (baseLinear.comp (weightedSubalgebra w d).subtype)).symm

theorem detectedTranslationProjectedBaseMatrix_real_image_eq_span
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : J → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    ((W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)).toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) =
      Submodule.span ℝ (Set.range (fun j i =>
        (detectedTranslationProjectedBaseMatrix F w d hw hwd φ hφ v i j : ℝ))) :=
  realifyCoordinateMap_image_eq_span _ _
    (detectedTranslationProjectedGenerators_span F w d hw hwd φ hφ W v hv)
    (baseLinear.comp (weightedSubalgebra w d).subtype)

theorem detectedTranslationProjectedBaseMatrix_real_mem_span
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : J → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {x : ℝ ⊗[ℚ] weightedSubalgebra w d}
    (hx : x ∈ (W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)).toSubmodule.baseChange ℝ) :
    realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype) x ∈
      Submodule.span ℝ (Set.range (fun j i =>
        (detectedTranslationProjectedBaseMatrix F w d hw hwd φ hφ v i j : ℝ))) :=
  realifyCoordinateMap_mem_span _ _ (detectedTranslationProjectedGenerators_span F w d hw hwd φ hφ W v hv)
    (baseLinear.comp (weightedSubalgebra w d).subtype) hx

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ i j, rationalLogHeight ((weightedBasis w d hw).repr (φ (b i)) j) ≤ p)
    (v : J → F.AssociatedGraded)
    (hcoords : ∀ j i, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v j) i) ≤ p)

include b ω hF hp hι hentries hcoords

theorem detectedTranslationProjectedGenerators_coordinate_logHeight (j : J) (i : WeightedBasisIndex w d) :
    rationalLogHeight ((weightedBasis w d hw).repr
      (detectedTranslationProjectedGenerators F w d hw hwd φ hφ v j) i) ≤ (p + 2)^4 :=
  F.homogeneousGradedProjection_coordinate_logHeight (weightedFiltration w d hwd)
    (weightedBasis w d hw) (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF hp hι hentries (v j) (hcoords j) i

theorem detectedTranslationProjectedBaseMatrix_logHeight (i : B) (j : J) :
    rationalLogHeight (detectedTranslationProjectedBaseMatrix F w d hw hwd φ hφ v i j) ≤ (p + 2)^4 :=
  detectedTranslationProjectedGenerators_coordinate_logHeight F w d hw hwd φ hφ b ω hF
    hp hι hentries v hcoords j (Sum.inl i)

theorem detectedTranslationProjectedGenerators_polynomial_logHeight (j : J) (a : B →₀ ℕ) :
    rationalLogHeight
      ((detectedTranslationProjectedGenerators F w d hw hwd φ hφ v j).val.polynomial.coeff a) ≤ (p + 2)^4 := by
  by_cases ha : Finsupp.weight w a < d
  · exact detectedTranslationProjectedGenerators_coordinate_logHeight F w d hw hwd φ hφ b ω hF
      hp hι hentries v hcoords j (Sum.inr ⟨a, ha⟩)
  · have hz : (detectedTranslationProjectedGenerators F w d hw hwd φ hφ v j).val.polynomial.coeff a = 0 := by
      by_contra hne
      have hh := (detectedTranslationProjectedGenerators F w d hw hwd φ hφ v j).property.2
        (MvPolynomial.mem_support_iff.mpr hne)
      change Finsupp.weight w a + 1 ≤ d at hh
      omega
    rw [hz]
    simp only [rationalLogHeight, Rat.num_zero, Int.natAbs_zero, Nat.cast_zero,
      Rat.den_zero, Nat.cast_one, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
    positivity

end General

theorem residuePairProjectedGenerators_data
    {B L ι : Type} [Fintype B] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e) :
    let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    ∀ (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
      (hN : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ N.filtration.AssociatedGraded)
      {n : ℕ} (v : Fin n → N.filtration.AssociatedGraded),
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
      ∀ {p : ℝ}, 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ p) →
      (∀ j i, rationalLogHeight ((N.filtration.associatedGradedBasis b ω hN).repr (v j) i) ≤ p) →
      let φ : PairAlgebra (weightedSubalgebra w d) L →ₗ⁅ℚ⁆ weightedSubalgebra w d := liePiEval true
      let hφ := pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      let U := W.map (weightedTranslationGradedProjection N.filtration w d hw hwd φ hφ)
      let g := detectedTranslationProjectedGenerators N.filtration w d hw hwd φ hφ v
      let C := detectedTranslationProjectedBaseMatrix N.filtration w d hw hwd φ hφ v
      Submodule.span ℚ (Set.range g) = U.toSubmodule ∧
      Submodule.span ℚ (Set.range (fun j i => C i j)) =
        U.toSubmodule.map (baseLinear.comp (weightedSubalgebra w d).subtype) ∧
      (∀ j i, rationalLogHeight ((weightedBasis w d hw).repr (g j) i) ≤ (p + 2)^4) ∧
      (∀ i j, rationalLogHeight (C i j) ≤ (p + 2)^4) ∧
      ∀ j a, rationalLogHeight ((g j).val.polynomial.coeff a) ≤ (p + 2)^4 := by
  intro N b ω hN W n v hv p hp hι hb hcoords φ hφ U g C
  have hentries (i : ι) (j : WeightedBasisIndex w d) :
      rationalLogHeight ((weightedBasis w d hw).repr (φ (b i)) j) ≤ p := by
    have h := productProjection_coordinate_logHeight
      (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      (b i) (hb i) true (weightedIndexOrder w d j)
    change rationalLogHeight ((weightedOrderedBasis w d hw).repr (φ (b i))
      (weightedIndexOrder w d j)) ≤ p at h
    have he := weightedOrderedBasis_repr w d hw (φ (b i)) (weightedIndexOrder w d j)
    have he' : (weightedOrderedBasis w d hw).repr (φ (b i)) (weightedIndexOrder w d j) =
        (weightedBasis w d hw).repr (φ (b i)) j :=
      he.trans (congrArg ((weightedBasis w d hw).repr (φ (b i)))
        ((weightedIndexOrder w d).symm_apply_apply j))
    exact he' ▸ h
  exact ⟨detectedTranslationProjectedGenerators_span N.filtration w d hw hwd φ hφ W v hv,
    detectedTranslationProjectedBaseMatrix_span N.filtration w d hw hwd φ hφ W v hv,
    detectedTranslationProjectedGenerators_coordinate_logHeight N.filtration w d hw hwd φ hφ
      b ω hN hp hι hentries v hcoords,
    detectedTranslationProjectedBaseMatrix_logHeight N.filtration w d hw hwd φ hφ
      b ω hN hp hι hentries v hcoords,
    detectedTranslationProjectedGenerators_polynomial_logHeight N.filtration w d hw hwd φ hφ
      b ω hN hp hι hentries v hcoords⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {B L σ ι : Type} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

 theorem detectedTranslationBasePolynomial_majorOrbitSymbol
    (F : MvPolynomial (σ ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) d)
    (A : B → MvPolynomial σ ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (q : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1)) :
    detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
        (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) q b ω hN) =
      ofCoordinates (R := ℝ) (Pi.basisFun ℝ B)
        (fun i => weightedHomogeneousComponent (fun _ : σ => 1) (w i) (A i)) := by
  apply (coordinatesEquiv (R := ℝ) (Pi.basisFun ℝ B)).injective
  funext i
  change coordinate ((Pi.basisFun ℝ B).coord i).toAddMonoidHom _ =
    coordinate ((Pi.basisFun ℝ B).coord i).toAddMonoidHom
      (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B)
        (fun j => weightedHomogeneousComponent (fun _ : σ => 1) (w j) (A j)))
  rw [coordinate_ofCoordinates]
  exact (detectedTranslationBasePolynomial_coordinate w d hw hwd M hM D b ω hN _ i).trans
    (detectedTranslationBaseFunctional_majorOrbitSymbol w d hw hwd M hM D b ω hN F hF A hA q i)

 theorem detectedTranslationBase_span_eq_real_image {J : Type*}
    (W : LieSubalgebra ℚ
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) =
      (((W.map (weightedTranslationGradedProjection
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))).toSubmodule).baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) := by
  exact (detectedTranslationProjectedBaseMatrix_real_image_eq_span
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
    w d hw hwd (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) W v hv).symm

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationPolynomialSymbolLiftHom
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

private def lieHomSubalgebra {A B : Type*} [LieRing A] [LieAlgebra ℚ A]
    [LieRing B] [LieAlgebra ℚ B] (f : A →ₗ⁅ℚ⁆ B) (K : LieSubalgebra ℚ B)
    (hf : ∀ x, f x ∈ K) : A →ₗ⁅ℚ⁆ K where
  toLinearMap := f.toLinearMap.codRestrict K.toSubmodule hf
  map_lie' {x y} := Subtype.ext (f.map_lie x y)

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (hb : BasisHomogeneousBrackets b ω) (w : σ → ℕ)

include hb in
theorem realSymbolRepresentative_homogeneous_lie (x y : F.RealPolynomialSymbol w) :
    F.realSymbolRepresentative b ω hF w ⁅x, y⁆ =
      ⁅F.realSymbolRepresentative b ω hF w x, F.realSymbolRepresentative b ω hF w y⁆ := by
  let ψ : (ℝ ⊗[ℚ] F.AssociatedGraded) →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L) :=
    { toLinearMap :=
        (realificationLieHom (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom).toLinearMap.restrictScalars ℚ
      map_lie' {x y} := (realificationLieHom
        (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom).map_lie x y }
  let Ψ := LieAlgebra.ExtendScalars.map (AlgHom.id ℚ (MvPolynomial σ ℚ)) ψ
  have hΨ (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
      Ψ p = VectorPolynomial.map ψ.toLinearMap p := rfl
  simp only [F.realSymbolRepresentative_eq_homogeneous_map b ω hF hb w,
    (F.realGradedSymbolPolynomial b ω hF w).map_lie]
  exact Ψ.map_lie _ _

noncomputable def realHomogeneousAssociatedGradedMapQ :
    (ℝ ⊗[ℚ] F.AssociatedGraded) →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L) where
  toLinearMap :=
    (realificationLieHom (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom).toLinearMap.restrictScalars ℚ
  map_lie' {x y} := (realificationLieHom
    (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom).map_lie x y

noncomputable def realHomogeneousSymbolRepresentativeLie :
    F.RealPolynomialSymbol w →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ (MvPolynomial σ ℚ))
    (F.realHomogeneousAssociatedGradedMapQ b ω hF hb)).comp
      (F.realGradedSymbolPolynomial b ω hF w)

@[simp] theorem realHomogeneousSymbolRepresentativeLie_apply (x : F.RealPolynomialSymbol w) :
    F.realHomogeneousSymbolRepresentativeLie b ω hF hb w x =
      F.realSymbolRepresentative b ω hF w x := by
  exact (F.realSymbolRepresentative_eq_homogeneous_map b ω hF hb w x).symm

noncomputable def realHomogeneousAdaptedSymbolRepresentativeLie :
    F.RealPolynomialSymbol w →ₗ⁅ℚ⁆ F.realification.adaptedLieSubalgebra w :=
  lieHomSubalgebra (F.realHomogeneousSymbolRepresentativeLie b ω hF hb w)
    (F.realification.adaptedLieSubalgebra w) (fun x => by
      rw [F.realHomogeneousSymbolRepresentativeLie_apply]
      exact (F.realification.mem_adaptedSubmodule w _).mpr
        (F.realSymbolRepresentative_adapted b ω hF w x))

noncomputable def realHomogeneousPolynomialSymbolLiftHom :
    F.RealPolynomialSymbolGroup w →* (F.realification.adaptedPolynomialFiltration w).Group :=
  NilpotentLieBCHGroup.map (F.realHomogeneousAdaptedSymbolRepresentativeLie b ω hF hb w)

@[simp] theorem realHomogeneousPolynomialSymbolLiftHom_apply (g : F.RealPolynomialSymbolGroup w) :
    F.realHomogeneousPolynomialSymbolLiftHom b ω hF hb w g =
      F.realPolynomialSymbolLift b ω hF w g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact F.realHomogeneousSymbolRepresentativeLie_apply b ω hF hb w g.coord

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialTranslationLie

open NilpotentLieFiltration

variable {U B : Type*} [Fintype B]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)

noncomputable def translationPolynomialSymbolLiftHom :
    (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1) →*
      (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) :=
  ((weightedFiltration w d hwd).realification.polynomialOrbitCoordinates
    (fun _ : U => 1)).symm.toMonoidHom.comp
      ((weightedFiltration w d hwd).realHomogeneousPolynomialSymbolLiftHom
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd)
        (weightedBasis_homogeneous_brackets w d hw) (fun _ : U => 1))

@[simp] theorem translationPolynomialSymbolLiftHom_apply
    (g : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) :
    translationPolynomialSymbolLiftHom w d hw hwd g =
      translationPolynomialSymbolLift w d hw hwd g := by
  unfold translationPolynomialSymbolLiftHom translationPolynomialSymbolLift
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    realHomogeneousPolynomialSymbolLiftHom_apply]

@[simp] theorem translationPolynomialSymbolLift_one :
    translationPolynomialSymbolLift w d hw hwd
      (1 : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) = 1 := by
  simpa only [translationPolynomialSymbolLiftHom_apply] using
    (translationPolynomialSymbolLiftHom (U := U) w d hw hwd).map_one

@[simp] theorem translationPolynomialSymbolLift_mul
    (g h : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) :
    translationPolynomialSymbolLift w d hw hwd (g * h) =
      translationPolynomialSymbolLift w d hw hwd g * translationPolynomialSymbolLift w d hw hwd h := by
  simpa only [translationPolynomialSymbolLiftHom_apply] using
    (translationPolynomialSymbolLiftHom w d hw hwd).map_mul g h

theorem translationPolynomialSymbolLift_factorization
    (E P R X : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1))
    (h : E * P * R = X) :
    translationPolynomialSymbolLift w d hw hwd E *
      translationPolynomialSymbolLift w d hw hwd P *
        translationPolynomialSymbolLift w d hw hwd R =
          translationPolynomialSymbolLift w d hw hwd X := by
  rw [← translationPolynomialSymbolLift_mul, ← translationPolynomialSymbolLift_mul, h]

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.JoinedPairProjection
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L M W : Type u} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] [LieRing W] [LieAlgebra ℚ W]

def joinedPairProjection (ρ : W →ₗ⁅ℚ⁆ M) : (L × W) →ₗ⁅ℚ⁆ PairAlgebra L M :=
  liePiMap (fun i => by
    cases i
    · exact ρ.comp (LieHom.snd ℚ L W)
    · exact LieHom.fst ℚ L W)

@[simp] theorem joinedPairProjection_true (ρ : W →ₗ⁅ℚ⁆ M) (x : L × W) :
    joinedPairProjection ρ x true = x.1 := rfl

@[simp] theorem joinedPairProjection_false (ρ : W →ₗ⁅ℚ⁆ M) (x : L × W) :
    joinedPairProjection ρ x false = ρ x.2 := rfl

@[simp] theorem pairFrequency_joinedPairProjection (ρ : W →ₗ⁅ℚ⁆ M)
    (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ) (x : L × W) :
    pairFrequency η θ (joinedPairProjection ρ x) = η x.1 + θ (ρ x.2) := by
  rw [pairFrequency_apply, joinedPairProjection_true, joinedPairProjection_false]

theorem joinedPairProjection_mem_layer {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (H : NilpotentLieFiltration (L × W) s) (ρ : W →ₗ⁅ℚ⁆ M)
    (hfirst : ∀ j, ∀ x ∈ H.layer j, x.1 ∈ D.filtration.layer j)
    (hpartner : ∀ j, ∀ x ∈ H.layer j, ρ x.2 ∈ E.filtration.layer j)
    (j : ℕ) (x : L × W) (hx : x ∈ H.layer j) :
    joinedPairProjection ρ x ∈ (pi (pairModels D E)).filtration.layer j := by
  change joinedPairProjection ρ x ∈
    (NilpotentLieFiltration.pi (fun i => (pairModels D E i).filtration)).layer j
  rw [NilpotentLieFiltration.mem_pi_layer]
  intro i
  cases i
  · exact hpartner j x hx
  · exact hfirst j x hx

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

