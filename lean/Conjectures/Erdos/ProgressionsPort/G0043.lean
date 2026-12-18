import Conjectures.Erdos.ProgressionsPort.G0038
import Conjectures.Erdos.ProgressionsPort.G0039
import Conjectures.Erdos.ProgressionsPort.G0040

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CocycleHorizontalNormalization
noncomputable section
namespace OAI

section

open scoped Matrix NNReal

namespace Erdos3

theorem real_matrix_image_section_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (S : Matrix κ ι ℚ) (hS : A * S * A = A)
    (y : ι → ℝ) (hy : y ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ)))) :
    (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ y) = y := by
  obtain ⟨x, rfl⟩ := hy
  change Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
    (Matrix.of (fun i j => (S i j : ℝ)) *ᵥ
      (Matrix.of (fun i j => (A i j : ℝ)) *ᵥ x)) =
    Matrix.of (fun i j => (A i j : ℝ)) *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, real_matrix_image_section A S hS]

theorem norm_matrix_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι κ ℝ) (H : ℝ≥0) (hQ : ∀ i j, |Q i j| ≤ H) (x : κ → ℝ) :
    ‖Q *ᵥ x‖ ≤ ((Fintype.card κ : ℝ) + 1) * (H + 1) * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using abs_matrix_mulVec_le Q H hQ x i

theorem real_image_section_norm_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix κ ι ℚ) (H : ℕ)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (x : ι → ℝ) :
    ‖(fun i j => (S i j : ℝ)) *ᵥ x‖ ≤ Real.exp ((p + 2) ^ 18) * ‖x‖ := by
  have hnorm := norm_matrix_mulVec_le (fun i j => (S i j : ℝ))
    (rationalKernelHeight (Fintype.card ι) H : ℝ≥0) (fun i j => (hS i j).abs_real_le) x
  have hfac : ((Fintype.card ι : ℝ) + 1) *
      ((rationalKernelHeight (Fintype.card ι) H : ℝ) + 1) ≤
      (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι)
        (rationalKernelHeight (Fintype.card ι) H) : ℝ) := by
    change _ ≤ ((Fintype.card κ : ℝ) + Fintype.card ι + 1) *
      ((rationalKernelHeight (Fintype.card ι) H : ℝ) + 1)
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact hnorm.trans (mul_le_mul_of_nonneg_right
    (hfac.trans (imageSection_bound_le_exp (Fintype.card κ) (Fintype.card ι) H hp hκ hι hH))
    (norm_nonneg _))

theorem real_image_section_denominator_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix κ ι ℚ) (H l : ℕ)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((matrixDenominator S * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 36) := by
  have hpq : p ≤ (p + 2) ^ 7 := le_power_budget hp (by decide)
  have h := matrixDenominator_allowance_le_exp S l (rationalKernelHeight (Fintype.card ι) H)
    hS (by positivity : 0 ≤ (p + 2) ^ 7) (hκ.trans hpq) (hι.trans hpq)
    (rationalKernelHeight_le_budget (Fintype.card ι) H hp hι hH)
    (hl.trans (Real.exp_le_exp.mpr hpq))
  rw [Nat.mul_comm] at h
  exact h.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 7 4))

end Erdos3

end

section

open scoped Matrix NNReal

namespace Erdos3

theorem controlled_real_column_span_separation
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    {α : σ →₀ ℕ} (hα : α ≠ 0) (a b : ι → ℝ)
    (ha : ‖a‖ ≤ Real.exp p / monomialScale T α)
    (hb : b ∈ realDenominatorGrid l)
    (hsum : a + b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ)))) :
    a ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) ∧
      b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) := by
  obtain ⟨Q, hQ, hker⟩ := exists_real_span_defining_matrix A hH hA
  have hscale : Real.exp (separationBudget p) ≤ monomialScale T α :=
    le_monomialScale_of_ne_zero T (Real.one_le_exp (separationBudget_nonneg hp)) hT hα
  have hasmall : ‖a‖ ≤ Real.exp p / Real.exp (separationBudget p) :=
    ha.trans (div_le_div_of_nonneg_left (Real.exp_nonneg p) (Real.exp_pos _) hscale)
  have hden := imageDefiningDenominator_le_exp Q (Fintype.card κ) H l hQ hp hκ hι hHp hlp
  have hrow := imageDefiningRow_bound_le_exp (Fintype.card κ) (Fintype.card ι) H hp hκ hι hHp
  have hnear : ((matrixDenominator Q * l : ℕ) : ℝ) *
      (((Fintype.card ι : ℝ) + 1) *
        ((imageDefiningHeight (Fintype.card κ) (Fintype.card ι) H : ℝ) + 1)) *
      dist b (a + b) < 1 := by
    have he : b - (a + b) = -a := by abel
    rw [dist_eq_norm, he, norm_neg]
    exact separationBudget_small hden hrow (by positivity) (norm_nonneg _) hasmall
  have hsumker : (fun i j => (Q i j : ℝ)) *ᵥ (a + b) = 0 := by
    have h := (real_column_span_mem_iff A (a + b)).mp hsum
    rw [← hker] at h
    exact h
  have hbker := rational_matrix_kernel_separation Q
    (imageDefiningHeight (Fintype.card κ) (Fintype.card ι) H : ℝ≥0)
    (fun i j => (hQ i j).abs_real_le) l hl b (a + b) hb hsumker hnear
  have hbrange : b ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
    rw [← hker]
    exact hbker
  have hbspan := (real_column_span_mem_iff A b).mpr hbrange
  refine ⟨?_, hbspan⟩
  simpa only [add_sub_cancel_right] using
    (Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ)))).sub_mem hsum hbspan

end Erdos3

end

section

namespace Erdos3

open Polynomial
open scoped Matrix BigOperators

theorem exists_common_site_denominator :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I S : Type*}
    [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    (E : Matrix S I ℚ) {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ s i, RationalHeightLE (E s i) H)
    {P : ℝ} (_hP : 0 ≤ P) (_hI : (Fintype.card I : ℝ) ≤ P)
    (_hS : (Fintype.card S : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Type*} [Fintype J] (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ i a, |(frequency i a : ℝ)| ≤ C)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (_hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)),
    ∃ b : Matrix S J ℤ, (∀ s a, |(b s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ x : I → U, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
        subspaceArrayFunctional U (fun s a => (b s a : ℝ))
          (matrixModuleAction (fun s i => (E s i : ℝ)) ((q : ℝ)⁻¹ • x)) := by
  obtain ⟨A, hA, hpoly⟩ := exists_natPolynomial_eval_budget
    (2 * X + (X + 2) ^ 36 + (X + 2) ^ 7)
  refine ⟨A, hA, ?_⟩
  intro I S _ _ _ _ E H hH hE P hP hI hS hHP
  obtain ⟨T, hT, hTH⟩ := exists_bounded_rational_image_section E hH hE
  have hq : (matrixDenominator T : ℝ) ≤ Real.exp ((P + 2) ^ 36) := by
    simpa only [Nat.mul_one] using real_image_section_denominator_bound T H 1 hTH hP hS hI hHP
      (by simpa using Real.one_le_exp hP)
  have hK := rationalKernelHeight_le_budget (Fintype.card S) H hP hS hHP
  have hb : 2 * P + (P + 2) ^ 36 + (P + 2) ^ 7 ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hpoly P hP
  have hseven : 0 ≤ (P + 2) ^ 7 := by positivity
  refine ⟨matrixDenominator T, matrixDenominator_pos T,
    hq.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  intro J _ U frequency C hC hCP hfrequency M hfactor
  refine ⟨sectionIntegerFrequency T frequency, ?_, ?_⟩
  · intro s a
    apply (sectionIntegerFrequency_bound T frequency (Nat.cast_nonneg _) hfrequency
      (fun i s => (hTH i s).abs_real_le) s a).trans
    have hIP : (Fintype.card I : ℝ) ≤ Real.exp P := hI.trans (by linarith [Real.add_one_le_exp P])
    calc
      _ ≤ Real.exp P * Real.exp P * Real.exp ((P + 2) ^ 36) * Real.exp ((P + 2) ^ 7) := by
        gcongr
      _ = Real.exp (2 * P + (P + 2) ^ 36 + (P + 2) ^ 7) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((P + A) ^ A) := Real.exp_le_exp.mpr hb
  · exact subspaceArrayFunctional_integer_section U E T hT frequency M hfactor

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

theorem weighted_matrix_mulVec_bound {ι κ δ : Type*} [Fintype κ]
    (r : ι → δ) (c : κ → δ) (A : Matrix ι κ ℝ)
    (hblock : ∀ i j, r i ≠ c j → A i j = 0)
    (H : ℝ≥0) (hA : ∀ i j, |A i j| ≤ H)
    (W : δ → ℝ) (hW : ∀ d, 0 < W d) {M : ℝ} (hM : 0 ≤ M)
    (x : κ → ℝ) (hx : ∀ j, |x j| ≤ M / W (c j)) (i : ι) :
    |(A *ᵥ x) i| ≤ ((Fintype.card κ : ℝ) + 1) * (H + 1) * M / W (r i) := by
  classical
  have hdiv : 0 ≤ M / W (r i) := div_nonneg hM (hW _).le
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, (H : ℝ) * (M / W (r i)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : r i = c j
      · rw [abs_mul]
        exact mul_le_mul (hA i j) (by simpa only [h] using hx j) (abs_nonneg _) H.coe_nonneg
      · rw [hblock i j h, zero_mul, abs_zero]
        exact mul_nonneg H.coe_nonneg hdiv
    _ = (Fintype.card κ : ℝ) * H * (M / W (r i)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ ((Fintype.card κ : ℝ) + 1) * (H + 1) * (M / W (r i)) := by
      gcongr <;> linarith
    _ = _ := by ring

theorem real_image_section_weighted_bound {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → δ) (c : κ → δ) (S : Matrix κ ι ℚ) (H : ℕ)
    (hblock : ∀ i j, c i ≠ r j → S i j = 0)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (W : δ → ℝ) (hW : ∀ d, 0 < W d) {M : ℝ} (hM : 0 ≤ M)
    (x : ι → ℝ) (hx : ∀ j, |x j| ≤ M / W (r j)) (i : κ) :
    |((fun i j => (S i j : ℝ)) *ᵥ x) i| ≤
      Real.exp ((p + 2) ^ 18) * M / W (c i) := by
  have hbound := weighted_matrix_mulVec_bound c r (fun i j => (S i j : ℝ))
    (fun i j h => by rw [hblock i j h, Rat.cast_zero])
    (rationalKernelHeight (Fintype.card ι) H : ℝ≥0) (fun i j => (hS i j).abs_real_le)
    W hW hM x hx i
  have hfac : ((Fintype.card ι : ℝ) + 1) *
      ((rationalKernelHeight (Fintype.card ι) H : ℝ) + 1) ≤
      (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι)
        (rationalKernelHeight (Fintype.card ι) H) : ℝ) := by
    change _ ≤ ((Fintype.card κ : ℝ) + Fintype.card ι + 1) *
      ((rationalKernelHeight (Fintype.card ι) H : ℝ) + 1)
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (hW _).le
  exact mul_le_mul_of_nonneg_right
    (hfac.trans (imageSection_bound_le_exp (Fintype.card κ) (Fintype.card ι) H hp hκ hι hH)) hM

end Erdos3

end

section

open scoped Matrix

namespace Erdos3

theorem exists_controlled_linear_splitting
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ (S : Matrix κ ι ℚ) (m : ℕ), 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (a b : ι → ℝ) (v : κ → ℝ),
      ‖a‖ ≤ Real.exp p / monomialScale T α → b ∈ realDenominatorGrid l →
      (fun i j => (A i j : ℝ)) *ᵥ v = a + b →
      (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ a) = a ∧
      (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ b) = b ∧
      ‖(fun i j => (S i j : ℝ)) *ᵥ a‖ ≤
        Real.exp ((p + 2) ^ 18 + p) / monomialScale T α ∧
      (fun i j => (S i j : ℝ)) *ᵥ b ∈ realDenominatorGrid m ∧
      (fun i j => (A i j : ℝ)) *ᵥ
        (v - (fun i j => (S i j : ℝ)) *ᵥ a - (fun i j => (S i j : ℝ)) *ᵥ b) = 0 := by
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  refine ⟨S, matrixDenominator S * l, Nat.mul_pos (matrixDenominator_pos S) hl,
    real_image_section_denominator_bound S H l hSH hp hι hκ hHp hlp, ?_⟩
  intro α hα a b v ha hb hv
  have hsum : a + b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) :=
    (real_column_span_mem_iff A (a + b)).mpr ⟨v, hv⟩
  obtain ⟨haspan, hbspan⟩ := controlled_real_column_span_separation A hH hl hA hp hι hκ
    hHp hlp T hT hα a b ha hb hsum
  have hSa := real_matrix_image_section_apply A S hS a ((real_column_span_mem_iff A a).mp haspan)
  have hSb := real_matrix_image_section_apply A S hS b ((real_column_span_mem_iff A b).mp hbspan)
  refine ⟨hSa, hSb, ?_, real_matrix_denominator_grid S l b hb, ?_⟩
  · calc
      _ ≤ Real.exp ((p + 2) ^ 18) * ‖a‖ := real_image_section_norm_bound S H hSH hp hι hκ hHp a
      _ ≤ Real.exp ((p + 2) ^ 18) * (Real.exp p / monomialScale T α) :=
        mul_le_mul_of_nonneg_left ha (Real.exp_nonneg _)
      _ = _ := by rw [← mul_div_assoc, ← Real.exp_add]
  · change Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
      (v - Matrix.of (fun i j => (S i j : ℝ)) *ᵥ a -
        Matrix.of (fun i j => (S i j : ℝ)) *ᵥ b) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    exact (congrArg₂ (fun x y : ι → ℝ => x - y)
      (congrArg₂ (fun x y : ι → ℝ => x - y) hv hSa) hSb).trans (by abel)

end Erdos3

end

section

namespace Erdos3

section Algebra

variable {R E H : Type*} [Field R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

theorem horizontal_parts_mem_sum (U K : Submodule R H) (P : E →ₗ[R] H)
    (f : E →ₗ[R] E) (hf : P.comp f = P) (S : K →ₗ[R] E)
    (hS : P.comp S = K.subtype) (y s r : E) (k : K)
    (hsystem : y = s + f r + S k) (hy : P y ∈ U) : P s + P r ∈ U ⊔ K := by
  have he : P y = P s + P r + k.val := by
    rw [hsystem, map_add, map_add]
    rw [show P (f r) = P r from DFunLike.congr_fun hf r,
      show P (S k) = k.val from DFunLike.congr_fun hS k]
  have hmem := (U ⊔ K).sub_mem ((show U ≤ U ⊔ K from le_sup_left) hy)
    ((show K ≤ U ⊔ K from le_sup_right) k.property)
  simpa only [he, add_sub_cancel_right] using hmem

theorem horizontal_absorption_into_subspace (U K : Submodule R H) (P : E →ₗ[R] H)
    (f : E →ₗ[R] E) (hf : P.comp f = P) (S T : K →ₗ[R] E)
    (hST : S = f.comp T) (hS : P.comp S = K.subtype) (hT : P.comp T = K.subtype)
    (y s r : E) (k : K) (hsystem : y = s + f r + S k) (hy : P y ∈ U)
    (hs : P s ∈ U ⊔ K) (hr : P r ∈ U ⊔ K) :
    ∃ ks kr : K,
      P (s - S ks) ∈ U ∧ P (r - T kr) ∈ U ∧ (k + ks + kr).val ∈ U ∧
      y = (s - S ks) + f (r - T kr) + S (k + ks + kr) := by
  obtain ⟨u, hu, ks, hks, hes⟩ := Submodule.mem_sup.mp hs
  obtain ⟨v, hv, kr, hkr, her⟩ := Submodule.mem_sup.mp hr
  let ks' : K := ⟨ks, hks⟩
  let kr' : K := ⟨kr, hkr⟩
  have hparts := horizontal_derivative_absorb P S T K.subtype hS hT s r ks' kr' u v hes.symm her.symm
  have hnew := linear_derivative_absorb f S T hST y s r k ks' kr' hsystem
  refine ⟨ks', kr', hparts.1.symm ▸ hu, hparts.2.symm ▸ hv, ?_, hnew⟩
  have he : P y = u + v + (k + ks' + kr').val := by
    rw [hnew, map_add, map_add,
      show P (f (r - T kr')) = P (r - T kr') from DFunLike.congr_fun hf _,
      hparts.1, hparts.2,
      show P (S (k + ks' + kr')) = (k + ks' + kr').val from DFunLike.congr_fun hS _]
  have hmem := U.sub_mem (U.sub_mem hy hu) hv
  have he' : P y - u - v = (k + ks' + kr').val := by rw [he]; abel
  exact he' ▸ hmem

theorem horizontal_remove_zero (P : E →ₗ[R] H) (a b : E ≃ₗ[R] E)
    (ha : ∀ x, P (a x) = P x) (hb : ∀ x, P (b x) = P x)
    (s r ya yb : E) (hya : P ya = P s) (hyb : P yb = P r) :
    P (a.symm (s - ya)) = 0 ∧ P (b r - yb) = 0 := by
  constructor
  · have he := ha (a.symm (s - ya))
    rw [LinearEquiv.apply_symm_apply] at he
    rw [← he, map_sub, hya, sub_self]
  · rw [map_sub, hb, hyb, sub_self]

theorem horizontal_derivative_of_zero_parts (U K : Submodule R H) (P : E →ₗ[R] H)
    (f : E →ₗ[R] E) (hf : P.comp f = P) (S : K →ₗ[R] E)
    (hS : P.comp S = K.subtype) (y s r : E) (k : K)
    (hsystem : y = s + f r + S k) (hs : P s = 0) (hr : P r = 0) (hk : k.val ∈ U) :
    P y = k.val ∧ P y ∈ U ⊓ K := by
  have he : P y = k.val := by
    rw [hsystem, map_add, map_add, hs,
      show P (f r) = P r from DFunLike.congr_fun hf r, hr,
      show P (S k) = k.val from DFunLike.congr_fun hS k, zero_add, zero_add]
  exact ⟨he, he.symm ▸ ⟨hk, k.property⟩⟩

end Algebra

theorem horizontal_parts_separation {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (U K : Submodule ℝ (ι → ℝ)) (A : Matrix ι κ ℚ)
    (hspan : Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) = U ⊔ K)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l) (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    {α : σ →₀ ℕ} (hα : α ≠ 0) (y s r k : ι → ℝ)
    (hsystem : y = s + r + k) (hy : y ∈ U) (hk : k ∈ K)
    (hs : ‖s‖ ≤ Real.exp p / monomialScale T α) (hr : r ∈ realDenominatorGrid l) :
    s ∈ U ⊔ K ∧ r ∈ U ⊔ K := by
  have hsum : s + r ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) := by
    rw [hspan]
    have hmem := (U ⊔ K).sub_mem ((show U ≤ U ⊔ K from le_sup_left) hy)
      ((show K ≤ U ⊔ K from le_sup_right) hk)
    simpa only [hsystem, add_sub_cancel_right] using hmem
  have he := controlled_real_column_span_separation A hH hl hA hp hι hκ hHp hlp T hT hα s r hs hr hsum
  simpa only [hspan] using he

end Erdos3

end

section

namespace Erdos3

theorem controlled_small_vector_separation
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) (a b : ι → ℝ)
    (ha : ‖a‖ ≤ Real.exp p / Real.exp (separationBudget p))
    (hb : b ∈ realDenominatorGrid l)
    (hsum : a + b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ)))) :
    a ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) ∧
      b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) := by
  apply controlled_real_column_span_separation A hH hl hA hp hι hκ hHp hlp
    (fun _ : Unit => Real.exp (separationBudget p)) (fun _ => le_rfl)
    (α := Finsupp.single () 1) (by simp) a b
  · simpa only [monomialScale, Finsupp.prod_single_index, pow_zero, pow_one] using ha
  · exact hb
  · exact hsum

end Erdos3

end

section

namespace Erdos3

variable {σ G E H R : Type*} [Group G] [Field R]
  [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H]

theorem cocycle_horizontal_normalization
    (ρ : G →* (E ≃ₗ[R] E)) (Y : G → σ → E)
    (hY : ∀ g h i, Y (g * h) i = Y g i + ρ g (Y h i))
    (P : E →ₗ[R] H) (hρ : ∀ g x, P (ρ g x) = P x)
    (U K : Submodule R H) (B a c : G) (S T : K →ₗ[R] E)
    (hST : S = (ρ B).toLinearMap.comp T)
    (hS : P.comp S = K.subtype) (hT : P.comp T = K.subtype)
    (small rational : σ → E) (k : σ → K)
    (hsystem : ∀ i, Y B i = small i + ρ B (rational i) + S (k i))
    (ha : ∀ i, P (Y a i) = P (small i)) (hc : ∀ i, P (Y c i) = P (rational i))
    (hk : ∀ i, (k i).val ∈ U) :
    let B' := a⁻¹ * B * c⁻¹
    let S' := (ρ a).symm.toLinearMap.comp S
    let T' := (ρ c).toLinearMap.comp T
    let small' := fun i => (ρ a).symm (small i - Y a i)
    let rational' := fun i => ρ c (rational i) - Y c i
    a * B' * c = B ∧ S' = (ρ B').toLinearMap.comp T' ∧
      P.comp S' = K.subtype ∧ P.comp T' = K.subtype ∧
      ∀ i, Y B' i = small' i + ρ B' (rational' i) + S' (k i) ∧
        P (small' i) = 0 ∧ P (rational' i) = 0 ∧ P (Y B' i) = (k i).val ∧
        P (Y B' i) ∈ U ⊓ K := by
  let B' := a⁻¹ * B * c⁻¹
  let S' := (ρ a).symm.toLinearMap.comp S
  let T' := (ρ c).toLinearMap.comp T
  let small' := fun i => (ρ a).symm (small i - Y a i)
  let rational' := fun i => ρ c (rational i) - Y c i
  have hprod : a * B' * c = B := by dsimp [B']; group
  have haction (x : E) : ρ B x = ρ a (ρ B' (ρ c x)) := by
    rw [← hprod]
    exact linear_action_triple ρ a B' c x
  have hfac : S' = (ρ B').toLinearMap.comp T' :=
    linear_lift_remove (ρ a) (ρ c) (ρ B) (ρ B') haction S T hST
  have hhor := horizontal_lift_remove P (ρ a) (ρ c) (hρ a) (hρ c) S T K.subtype hS hT
  refine ⟨hprod, hfac, hhor.1, hhor.2, fun i => ?_⟩
  have htriple := linear_cocycle_triple ρ (fun g => Y g i)
    (fun g h => hY g h i) a B' c
  rw [hprod] at htriple
  have hnew : Y B' i = small' i + ρ B' (rational' i) + S' (k i) :=
    linear_derivative_remove (ρ a) (ρ c) (ρ B) (ρ B') haction
      (Y B i) (Y a i) (Y B' i) (Y c i) (small i) (rational i) (S (k i)) htriple (hsystem i)
  have hzero := horizontal_remove_zero P (ρ a) (ρ c) (hρ a) (hρ c)
    (small i) (rational i) (Y a i) (Y c i) (ha i) (hc i)
  have hPB : P.comp (ρ B').toLinearMap = P := by
    ext x
    exact hρ B' x
  have hfinal := horizontal_derivative_of_zero_parts U K P (ρ B').toLinearMap hPB S'
    hhor.1 (Y B' i) (small' i) (rational' i) (k i) hnew hzero.1 hzero.2 (hk i)
  exact ⟨hnew, hzero.1, hzero.2, hfinal.1, hfinal.2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AugmentedMatrixSection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

variable {ι κ μ R : Type*} [CommRing R]

def constraintProjectionMatrix (Q : Matrix ι κ R) (P : Matrix μ κ R) :
    Matrix (ι ⊕ μ) κ R := fun i j => Sum.elim (fun k => Q k j) (fun k => P k j) i

def constraintProjectionInput (y : μ → R) : (ι ⊕ μ) → R := Sum.elim (fun _ => 0) y

theorem constraintProjectionMatrix_mulVec [Fintype κ]
    (Q : Matrix ι κ R) (P : Matrix μ κ R) (x : κ → R) :
    constraintProjectionMatrix Q P *ᵥ x = Sum.elim (Q *ᵥ x) (P *ᵥ x) := by
  funext i
  cases i <;> rfl

theorem mulVec_constraintProjectionInput [Fintype ι] [Fintype μ]
    (S : Matrix κ (ι ⊕ μ) R) (y : μ → R) :
    S *ᵥ constraintProjectionInput (ι := ι) y = (fun i j => S i (Sum.inr j)) *ᵥ y := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, constraintProjectionInput]

theorem constraintProjectionInput_grid [Fintype ι] [Fintype μ]
    (l : ℕ) (y : μ → ℝ) (hy : y ∈ realDenominatorGrid l) :
    constraintProjectionInput (ι := ι) y ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hy
  refine ⟨Sum.elim (fun _ => (0 : ℤ)) z, ?_⟩
  funext i
  cases i with
  | inl i => simp [constraintProjectionInput]
  | inr i => exact congrFun hz i

theorem constraintProjectionInput_weighted {δ : Type*}
    (r : ι → δ) (c : μ → δ) (W : δ → ℝ) (hW : ∀ d, 0 < W d)
    {M : ℝ} (hM : 0 ≤ M) (y : μ → ℝ) (hy : ∀ i, |y i| ≤ M / W (c i)) :
    ∀ i, |constraintProjectionInput (ι := ι) y i| ≤ M / W (Sum.elim r c i) := by
  intro i
  cases i with
  | inl i =>
    change |(0 : ℝ)| ≤ M / W (r i)
    rw [abs_zero]
    exact div_nonneg hM (hW _).le
  | inr i => exact hy i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CommonCorrectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_common_correction_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (p + (s + 2)) ^ (s + 2) * (p + 1) + (p + 2) ^ a + p + 2
      let t := ((q + 2) ^ 10 + 2) ^ 4
      separationBudget t + (t + 2) ^ 36 + ((t + 2) ^ 18 + t) ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) * (Polynomial.X + 1) +
    (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let J : Polynomial ℕ := ((P + 2) ^ 10 + 2) ^ 4
  let B : Polynomial ℕ := (J + 2) ^ 48 + (J + 2) ^ 24 + J + 1 +
    (J + 2) ^ 36 + ((J + 2) ^ 18 + J)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [B, J, P, separationBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledLinearSubspaceLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem exists_block_subspace_defining_matrix
    {ι κ δ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (b : Basis ι ℚ L) (c : ι → δ) (U : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U) (hU : BasisBlockInvariant b c U)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H) :
    ∃ Q : Matrix ι ι ℚ,
      (∀ i j, RationalHeightLE (Q i j)
        (imageDefiningHeight (Fintype.card ι * Fintype.card κ) (Fintype.card ι) H)) ∧
      (∀ i j, c i ≠ c j → Q i j = 0) ∧
      ∀ x : ℝ ⊗[ℚ] L,
        (fun i j => (Q i j : ℝ)) *ᵥ (b.baseChange ℝ).equivFun x = 0 ↔ x ∈ U.baseChange ℝ := by
  classical
  let v' := blockSpanningFamily b c v
  let A : Matrix ι (ι × κ) ℚ := fun i z => b.repr (v' z) i
  have hA : ∀ i z, RationalHeightLE (A i z) H :=
    fun i z => blockSpanningFamily_height b c v hH hv z i
  have hAb : ∀ i z, c i ≠ c z.1 → A i z = 0 := by
    intro i z hz
    change b.repr (blockSpanningFamily b c v z) i = 0
    rw [blockSpanningFamily_repr, ite_eq_right hz]
  obtain ⟨Q, hQ, hQb, hker⟩ := exists_real_block_span_defining_matrix c (fun z : ι × κ => c z.1) A hAb hH hA
  refine ⟨Q, ?_, hQb, ?_⟩
  · simpa only [Fintype.card_prod] using hQ
  · intro x
    have hsp := blockSpanningFamily_span b c U v hspan hU
    rw [← real_span_rational_family U v' hsp, real_span_family_mem_iff_coordinates b v' x,
      real_column_span_mem_iff A]
    change (b.baseChange ℝ).equivFun x ∈ LinearMap.ker (Matrix.mulVecLin (fun i j => (Q i j : ℝ))) ↔ _
    rw [hker]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem exists_controlled_weighted_linear_splitting
    {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → δ) (c : κ → δ) (A : Matrix ι κ ℚ)
    (hblock : ∀ i j, r i ≠ c j → A i j = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (S : Matrix κ ι ℚ) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧ l ∣ m ∧
      (∀ i j, c i ≠ r j → S i j = 0) ∧
      ∀ (W : δ → ℝ), (∀ d, 0 < W d) → (∀ i, Real.exp (separationBudget p) ≤ W (r i)) →
      ∀ (a b : ι → ℝ) (v : κ → ℝ),
      (∀ i, |a i| ≤ Real.exp p / W (r i)) → b ∈ realDenominatorGrid l →
      (fun i j => (A i j : ℝ)) *ᵥ v = a + b →
      (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ a) = a ∧
      (fun i j => (A i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ b) = b ∧
      (∀ i, |((fun i j => (S i j : ℝ)) *ᵥ a) i| ≤
        Real.exp ((p + 2) ^ 18 + p) / W (c i)) ∧
      (fun i j => (S i j : ℝ)) *ᵥ b ∈ realDenominatorGrid m ∧
      (fun i j => (A i j : ℝ)) *ᵥ
        (v - (fun i j => (S i j : ℝ)) *ᵥ a - (fun i j => (S i j : ℝ)) *ᵥ b) = 0 := by
  obtain ⟨S, hS, hSb, hSH⟩ := exists_bounded_block_image_section r c A hblock hH hA
  refine ⟨S, matrixDenominator S * l, Nat.mul_pos (matrixDenominator_pos S) hl,
    real_image_section_denominator_bound S H l hSH hp hι hκ hHp hlp,
    ⟨matrixDenominator S, Nat.mul_comm _ _⟩, hSb, ?_⟩
  intro W hW hWmin a b v ha hb hv
  have hanorm : ‖a‖ ≤ Real.exp p / Real.exp (separationBudget p) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (show ‖a i‖ ≤ Real.exp p / W (r i) by simpa only [Real.norm_eq_abs] using ha i).trans
    exact div_le_div_of_nonneg_left (Real.exp_nonneg p) (Real.exp_pos _) (hWmin i)
  have hsum : a + b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) :=
    (real_column_span_mem_iff A (a + b)).mpr ⟨v, hv⟩
  obtain ⟨haspan, hbspan⟩ := controlled_small_vector_separation A hH hl hA hp hι hκ hHp hlp a b hanorm hb hsum
  have hSa := real_matrix_image_section_apply A S hS a ((real_column_span_mem_iff A a).mp haspan)
  have hSb' := real_matrix_image_section_apply A S hS b ((real_column_span_mem_iff A b).mp hbspan)
  refine ⟨hSa, hSb', ?_, real_matrix_denominator_grid S l b hb, ?_⟩
  · intro i
    simpa only [← Real.exp_add] using
      real_image_section_weighted_bound r c S H hSb hSH hp hι hκ hHp W hW (Real.exp_nonneg p) a ha i
  · change Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
      (v - Matrix.of (fun i j => (S i j : ℝ)) *ᵥ a - Matrix.of (fun i j => (S i j : ℝ)) *ᵥ b) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    exact (congrArg₂ (fun x y : ι → ℝ => x - y)
      (congrArg₂ (fun x y : ι → ℝ => x - y) hv hSa) hSb').trans (by abel)

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem exists_controlled_constraint_section
    {ι κ μ δ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (r : ι → δ) (c : κ → δ) (t : μ → δ)
    (Q : Matrix ι κ ℚ) (P : Matrix μ κ ℚ)
    (hQblock : ∀ i j, r i ≠ c j → Q i j = 0)
    (hPblock : ∀ i j, t i ≠ c j → P i j = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hQ : ∀ i j, RationalHeightLE (Q i j) H)
    (hP : ∀ i j, RationalHeightLE (P i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (ι ⊕ μ) : ℝ) ≤ p)
    (hcols : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (T : Matrix κ μ ℚ) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧ l ∣ m ∧
      (∀ i j, c i ≠ t j → T i j = 0) ∧
      (∀ i j, RationalHeightLE (T i j) (rationalKernelHeight (Fintype.card (ι ⊕ μ)) H)) ∧
      (∀ y : μ → ℝ,
        (∃ x : κ → ℝ, (fun i j => (Q i j : ℝ)) *ᵥ x = 0 ∧
          (fun i j => (P i j : ℝ)) *ᵥ x = y) →
        (fun i j => (Q i j : ℝ)) *ᵥ ((fun i j => (T i j : ℝ)) *ᵥ y) = 0 ∧
          (fun i j => (P i j : ℝ)) *ᵥ ((fun i j => (T i j : ℝ)) *ᵥ y) = y) ∧
      (∀ (W : δ → ℝ), (∀ d, 0 < W d) → ∀ (M : ℝ), 0 ≤ M →
        ∀ y : μ → ℝ, (∀ i, |y i| ≤ M / W (t i)) →
          ∀ i, |((fun i j => (T i j : ℝ)) *ᵥ y) i| ≤
            Real.exp ((p + 2) ^ 18) * M / W (c i)) ∧
      (∀ y : μ → ℝ, y ∈ realDenominatorGrid l →
        (fun i j => (T i j : ℝ)) *ᵥ y ∈ realDenominatorGrid m) := by
  let A := constraintProjectionMatrix Q P
  have hAblock : ∀ i j, Sum.elim r t i ≠ c j → A i j = 0 := by
    intro i j hij
    cases i with
    | inl i => exact hQblock i j hij
    | inr i => exact hPblock i j hij
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    cases i with
    | inl i => exact hQ i j
    | inr i => exact hP i j
  obtain ⟨S, hS, hSblock, hSH⟩ :=
    exists_bounded_block_image_section (Sum.elim r t) c A hAblock hH hA
  let T : Matrix κ μ ℚ := fun i j => S i (Sum.inr j)
  have hTS (y : μ → ℝ) :
      (fun i j => (S i j : ℝ)) *ᵥ constraintProjectionInput (ι := ι) y =
        (fun i j => (T i j : ℝ)) *ᵥ y :=
    mulVec_constraintProjectionInput _ y
  refine ⟨T, matrixDenominator S * l, Nat.mul_pos (matrixDenominator_pos S) hl,
    real_image_section_denominator_bound S H l hSH hp hrows hcols hHp hlp,
    ⟨matrixDenominator S, Nat.mul_comm _ _⟩,
    (fun i j hij => hSblock i (Sum.inr j) hij), (fun i j => hSH i (Sum.inr j)), ?_, ?_, ?_⟩
  · intro y hy
    have hAy : constraintProjectionInput (ι := ι) y ∈
        LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
      obtain ⟨x, hxQ, hxP⟩ := hy
      refine ⟨x, ?_⟩
      funext i
      cases i with
      | inl i => exact congrFun hxQ i
      | inr i => exact congrFun hxP i
    have he := real_matrix_image_section_apply A S hS _ hAy
    rw [hTS] at he
    constructor
    · funext i
      exact congrFun he (Sum.inl i)
    · funext i
      exact congrFun he (Sum.inr i)
  · intro W hW M hM y hy i
    have hh := real_image_section_weighted_bound (Sum.elim r t) c S H hSblock hSH
      hp hrows hcols hHp W hW hM (constraintProjectionInput (ι := ι) y)
      (constraintProjectionInput_weighted r t W hW hM y hy) i
    rwa [hTS] at hh
  · intro y hy
    have hh := real_matrix_denominator_grid S l (constraintProjectionInput (ι := ι) y)
      (constraintProjectionInput_grid l y hy)
    rwa [hTS] at hh

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

variable {η ι δ : Type*} [Fintype ι]

noncomputable def jointMatrixImages (Q : η → Matrix ι ι ℚ) (x : η → ι → ℝ) : (Σ _ : η, ι) → ℝ :=
  fun bi => ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ x bi.1) bi.2

theorem jointMatrixImages_grid [Fintype η] (Q : η → Matrix ι ι ℚ) (l : ℕ)
    (x : η → ι → ℝ) (hx : ∀ b, x b ∈ realDenominatorGrid l) :
    jointMatrixImages Q x ∈ realDenominatorGrid (matrixDenominator (jointMatrix Q) * l) := by
  classical
  choose z hz using hx
  let A := jointMatrix Q
  have hcoef (bi : Σ _ : η, ι) (j : ι) :
      ((clearedMatrix A bi j : ℤ) : ℝ) = (matrixDenominator A : ℝ) * (Q bi.1 bi.2 j : ℝ) := by
    have h := congrFun (congrFun (clearedMatrix_cast A) bi) j
    change ((clearedMatrix A bi j : ℤ) : ℚ) = (matrixDenominator A : ℚ) * Q bi.1 bi.2 j at h
    exact_mod_cast h
  refine ⟨fun bi => ∑ j, clearedMatrix A bi j * z bi.1 j, ?_⟩
  funext bi
  change ((∑ j, clearedMatrix A bi j * z bi.1 j : ℤ) : ℝ) =
    ((matrixDenominator A * l : ℕ) : ℝ) * ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ x bi.1) bi.2
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (z bi.1 j : ℝ) = (l : ℝ) * x bi.1 j := congrFun (hz bi.1) j
  rw [hcoef, hj]
  ring

theorem jointMatrixImages_equation (Q : η → Matrix ι ι ℚ) (e r : η → ι → ℝ) (v : ι → ℝ)
    (h : ∀ b, (fun i j => (Q b i j : ℝ)) *ᵥ (v - e b - r b) = 0) :
    (fun bi j => (jointMatrix Q bi j : ℝ)) *ᵥ v = jointMatrixImages Q e + jointMatrixImages Q r := by
  funext bi
  have hb := h bi.1
  change Matrix.of (fun i j => (Q bi.1 i j : ℝ)) *ᵥ (v - e bi.1 - r bi.1) = 0 at hb
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub] at hb
  have hb' := congrFun hb bi.2
  change ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ v) bi.2 -
    ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ e bi.1) bi.2 -
    ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ r bi.1) bi.2 = 0 at hb'
  change ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ v) bi.2 =
    ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ e bi.1) bi.2 +
    ((fun i j => (Q bi.1 i j : ℝ)) *ᵥ r bi.1) bi.2
  linarith

theorem exists_joint_weighted_corrections [Fintype η]
    (c : ι → δ) (Q : η → Matrix ι ι ℚ)
    (hblock : ∀ b i j, c i ≠ c j → Q b i j = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hQ : ∀ b i j, RationalHeightLE (Q b i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hrows : (Fintype.card (Σ _ : η, ι) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (((p + 2) ^ 4 + 2) ^ 36) ∧ l ∣ m ∧
      ∀ (W : δ → ℝ), (∀ d, 0 < W d) →
      (∀ i, Real.exp (separationBudget ((p + 2) ^ 4)) ≤ W (c i)) →
      ∀ (e r : η → ι → ℝ) (v : ι → ℝ),
      (∀ b i, |e b i| ≤ Real.exp p / W (c i)) →
      (∀ b, r b ∈ realDenominatorGrid l) →
      (∀ b, (fun i j => (Q b i j : ℝ)) *ᵥ (v - e b - r b) = 0) →
      ∃ u d : ι → ℝ,
        (∀ i, |u i| ≤ Real.exp (((p + 2) ^ 4 + 2) ^ 18 + (p + 2) ^ 4) / W (c i)) ∧
        d ∈ realDenominatorGrid m ∧
        ∀ b, (fun i j => (Q b i j : ℝ)) *ᵥ (v - u - d) = 0 := by
  let A := jointMatrix Q
  let q : ℝ := (p + 2) ^ 4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 4)
  have hAh : ∀ bi j, RationalHeightLE (A bi j) H := fun bi j => hQ bi.1 bi.2 j
  have hAb : ∀ bi j, c bi.2 ≠ c j → A bi j = 0 := fun bi j h => hblock bi.1 bi.2 j h
  have hDen : ((matrixDenominator A * l : ℕ) : ℝ) ≤ Real.exp q := by
    simpa only [Nat.mul_comm] using matrixDenominator_allowance_le_exp A l H hAh hp hrows hι hHp hlp
  obtain ⟨S, m, hm, hmp, hdm, _, hsplit⟩ := exists_controlled_weighted_linear_splitting
    (fun bi : Σ _ : η, ι => c bi.2) c A hAb hH
    (Nat.mul_pos (matrixDenominator_pos A) hl) hAh hq (hrows.trans hpq) (hι.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hDen
  refine ⟨m, hm, hmp, dvd_trans ⟨matrixDenominator A, Nat.mul_comm _ _⟩ hdm, ?_⟩
  intro W hW hWmin e r v he hr hres
  have hfac : ((Fintype.card ι : ℝ) + 1) * ((H : ℝ) + 1) ≤ Real.exp ((p + 2) ^ 2) := by
    apply le_trans _ (coordinateLipschitzBound_le_exp (Fintype.card ι) (Fintype.card ι)
      (H : ℝ≥0) hp hι hι hHp)
    change _ ≤ ((Fintype.card ι : ℝ) + Fintype.card ι + 1) * ((H : ℝ) + 1)
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hcost : (p + 2) ^ 2 + p ≤ q := by
    have hp2 : p ≤ (p + 2) ^ 2 := le_power_budget hp (by decide : 1 ≤ 2)
    calc
      _ ≤ 2 * (p + 2) ^ 2 := by linarith
      _ ≤ (p + 2) ^ 2 * (p + 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg p]
      _ = q := by dsimp [q]; ring
  have hslow : ∀ bi, |jointMatrixImages Q e bi| ≤ Real.exp q / W (c bi.2) := by
    intro bi
    have h := weighted_matrix_mulVec_bound c c (fun i j => (Q bi.1 i j : ℝ))
      (fun i j hij => by rw [hblock bi.1 i j hij, Rat.cast_zero])
      (H : ℝ≥0) (fun i j => (hQ bi.1 i j).abs_real_le) W hW (Real.exp_nonneg p) (e bi.1) (he bi.1) bi.2
    apply h.trans
    apply div_le_div_of_nonneg_right _ (hW _).le
    calc
      _ ≤ Real.exp ((p + 2) ^ 2) * Real.exp p := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg p)
      _ = Real.exp ((p + 2) ^ 2 + p) := (Real.exp_add _ _).symm
      _ ≤ Real.exp q := Real.exp_le_exp.mpr hcost
  obtain ⟨_, _, hu, hd, hker⟩ := hsplit W hW (fun bi => hWmin bi.2)
    (jointMatrixImages Q e) (jointMatrixImages Q r) v hslow (jointMatrixImages_grid Q l r hr)
    (jointMatrixImages_equation Q e r v hres)
  refine ⟨(fun i j => (S i j : ℝ)) *ᵥ jointMatrixImages Q e,
    (fun i j => (S i j : ℝ)) *ᵥ jointMatrixImages Q r, hu, hd, ?_⟩
  intro b
  funext i
  exact congrFun hker ⟨b, i⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem exists_controlled_block_subspace_lift
    {ι κ μ δ L : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [LieRing L] [LieAlgebra ℚ L]
    (b : Basis ι ℚ L) (c : ι → δ) (r : μ → δ) (U : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U) (hU : BasisBlockInvariant b c U)
    (P : Matrix μ ι ℚ) (hPblock : ∀ i j, r i ≠ c j → P i j = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H)
    (hP : ∀ i j, RationalHeightLE (P i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (ι ⊕ μ) : ℝ) ≤ p)
    (hcols : ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := (p + 2) ^ 10
    ∃ (T : Matrix ι μ ℚ) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((q + 2) ^ 36) ∧ l ∣ m ∧
      (∀ i j, c i ≠ r j → T i j = 0) ∧
      (∀ y : μ → ℝ,
        (∃ x ∈ U.baseChange ℝ, (fun i j => (P i j : ℝ)) *ᵥ (b.baseChange ℝ).equivFun x = y) →
        (b.baseChange ℝ).equivFun.symm ((fun i j => (T i j : ℝ)) *ᵥ y) ∈ U.baseChange ℝ ∧
          (fun i j => (P i j : ℝ)) *ᵥ ((fun i j => (T i j : ℝ)) *ᵥ y) = y) ∧
      (∀ (W : δ → ℝ), (∀ d, 0 < W d) → ∀ (M : ℝ), 0 ≤ M →
        ∀ y : μ → ℝ, (∀ i, |y i| ≤ M / W (r i)) →
          ∀ i, |((fun i j => (T i j : ℝ)) *ᵥ y) i| ≤
            Real.exp ((q + 2) ^ 18) * M / W (c i)) ∧
      (∀ y : μ → ℝ, y ∈ realDenominatorGrid l →
        (fun i j => (T i j : ℝ)) *ᵥ y ∈ realDenominatorGrid m) := by
  let q : ℝ := (p + 2) ^ 10
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 10)
  have hι : (Fintype.card ι : ℝ) ≤ p := by
    have hsum : (Fintype.card ι : ℝ) + Fintype.card μ ≤ p := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hrows
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
  let H' := max (imageDefiningHeight (Fintype.card ι * Fintype.card κ) (Fintype.card ι) H) H
  have hH' : 1 ≤ H' := hH.trans (Nat.le_max_right _ _)
  have hH'q : (H' : ℝ) ≤ Real.exp q := by
    dsimp only [H']
    rw [Nat.cast_max]
    exact max_le (imageDefiningHeight_le_exp _ _ _ hp hcols hι hHp)
      (hHp.trans (Real.exp_le_exp.mpr hpq))
  obtain ⟨Q, hQ, hQblock, hQker⟩ :=
    exists_block_subspace_defining_matrix b c U v hspan hU hH hv
  obtain ⟨T, m, hm, hmp, hlm, hTblock, _, hsolve, hslow, hgrid⟩ :=
    exists_controlled_constraint_section c c r Q P hQblock hPblock hH' hl
      (fun i j => (hQ i j).mono (Nat.le_max_left _ _))
      (fun i j => (hP i j).mono (Nat.le_max_right _ _))
      hq (hrows.trans hpq) (hι.trans hpq) hH'q (hlp.trans (Real.exp_le_exp.mpr hpq))
  refine ⟨T, m, hm, hmp, hlm, hTblock, ?_, hslow, hgrid⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨hzero, hright⟩ := hsolve y
    ⟨(b.baseChange ℝ).equivFun x, (hQker x).mpr hx, hxy⟩
  refine ⟨(hQker _).mp ?_, hright⟩
  simpa only [LinearEquiv.apply_symm_apply] using hzero

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem exists_block_subspace_corrections
    {η ι κ δ L : Type*} [Fintype η] [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L]
    (b : Basis ι ℚ L) (c : ι → δ) (U : η → Submodule ℚ L) (v : η → κ → L)
    (hspan : ∀ j, Submodule.span ℚ (Set.range (v j)) = U j)
    (hU : ∀ j, BasisBlockInvariant b c (U j))
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ j z i, RationalHeightLE (b.repr (v j z) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hrows : (Fintype.card (Σ _ : η, ι) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := (p + 2) ^ 10
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (((q + 2) ^ 4 + 2) ^ 36) ∧ l ∣ m ∧
      ∀ (W : δ → ℝ), (∀ d, 0 < W d) →
      (∀ i, Real.exp (separationBudget ((q + 2) ^ 4)) ≤ W (c i)) →
      ∀ (e r : η → ℝ ⊗[ℚ] L) (x : ℝ ⊗[ℚ] L),
      (∀ j i, |(b.baseChange ℝ).equivFun (e j) i| ≤ Real.exp p / W (c i)) →
      (∀ j, (b.baseChange ℝ).equivFun (r j) ∈ realDenominatorGrid l) →
      (∀ j, x - e j - r j ∈ (U j).baseChange ℝ) →
      ∃ u d : ℝ ⊗[ℚ] L,
        (∀ i, |(b.baseChange ℝ).equivFun u i| ≤ Real.exp (((q + 2) ^ 4 + 2) ^ 18 + (q + 2) ^ 4) / W (c i)) ∧
        (b.baseChange ℝ).equivFun d ∈ realDenominatorGrid m ∧
        ∀ j, x - u - d ∈ (U j).baseChange ℝ := by
  classical
  let H' := imageDefiningHeight (Fintype.card ι * Fintype.card κ) (Fintype.card ι) H
  let q : ℝ := (p + 2) ^ 10
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 10)
  have hH' : 1 ≤ H' := by
    have hk := rationalKernelHeight_pos (Fintype.card ι) hH
    have hHpos : 0 < H := hH
    have hpos : 0 < H' := by
      dsimp [H', imageDefiningHeight]
      positivity
    exact hpos
  have hH'p : (H' : ℝ) ≤ Real.exp q := imageDefiningHeight_le_exp _ _ _ hp hcols hι hHp
  choose Q hQ hQb hQker using fun j =>
    exists_block_subspace_defining_matrix b c (U j) (v j) (hspan j) (hU j) hH (hv j)
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_joint_weighted_corrections c Q hQb hH' hl hQ hq
    (hι.trans hpq) (hrows.trans hpq) hH'p (hlp.trans (Real.exp_le_exp.mpr hpq))
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro W hW hWmin e r x he hr hres
  have he' : ∀ j i, |(b.baseChange ℝ).equivFun (e j) i| ≤ Real.exp q / W (c i) := by
    intro j i
    exact (he j i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hpq) (hW _).le)
  have hsys : ∀ j, (fun i k => (Q j i k : ℝ)) *ᵥ
      ((b.baseChange ℝ).equivFun x - (b.baseChange ℝ).equivFun (e j) - (b.baseChange ℝ).equivFun (r j)) = 0 := by
    intro j
    simpa only [map_sub] using (hQker j (x - e j - r j)).mpr (hres j)
  obtain ⟨u, d, hu, hd, hker⟩ := hsolve W hW hWmin
    (fun j => (b.baseChange ℝ).equivFun (e j)) (fun j => (b.baseChange ℝ).equivFun (r j))
    ((b.baseChange ℝ).equivFun x) he' hr hsys
  refine ⟨(b.baseChange ℝ).equivFun.symm u, (b.baseChange ℝ).equivFun.symm d, ?_, ?_, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hu
  · simpa only [LinearEquiv.apply_symm_apply] using hd
  · intro j
    apply (hQker j _).mp
    simpa only [map_sub, LinearEquiv.apply_symm_apply] using hker j

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem exists_controlled_linear_subspace_lift
    {ι κ μ δ L M : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (e : Basis ι ℚ L) (f : Basis μ ℚ M) (c : ι → δ) (r : μ → δ)
    (U : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U) (hU : BasisBlockInvariant e c U)
    (φ : L →ₗ[ℚ] M) (hblock : ∀ i j, r i ≠ c j → f.repr (φ (e j)) i = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ j i, RationalHeightLE (e.repr (v j) i) H)
    (hφ : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (ι ⊕ μ) : ℝ) ≤ p)
    (hcols : ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := (p + 2) ^ 10
    ∃ (σ : M →ₗ[ℚ] L) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((q + 2) ^ 36) ∧ l ∣ m ∧
      (∀ i j, c i ≠ r j → e.repr (σ (f j)) i = 0) ∧
      (∀ y ∈ (U.map φ).baseChange ℝ,
        σ.baseChange ℝ y ∈ U.baseChange ℝ ∧ φ.baseChange ℝ (σ.baseChange ℝ y) = y) ∧
      (∀ (W : δ → ℝ), (∀ d, 0 < W d) → ∀ (B : ℝ), 0 ≤ B →
        ∀ y : ℝ ⊗[ℚ] M, (∀ i, |(f.baseChange ℝ).equivFun y i| ≤ B / W (r i)) →
          ∀ i, |(e.baseChange ℝ).equivFun (σ.baseChange ℝ y) i| ≤
            Real.exp ((q + 2) ^ 18) * B / W (c i)) ∧
      (∀ y : ℝ ⊗[ℚ] M, (f.baseChange ℝ).equivFun y ∈ realDenominatorGrid l →
        (e.baseChange ℝ).equivFun (σ.baseChange ℝ y) ∈ realDenominatorGrid m) := by
  classical
  let P := LinearMap.toMatrix e f φ
  obtain ⟨T, m, hm, hmp, hlm, hTblock, hsolve, hslow, hgrid⟩ :=
    exists_controlled_block_subspace_lift e c r U v hspan hU P
      (by intro i j hij; simpa only [P, LinearMap.toMatrix_apply] using hblock i j hij) hH hl hv
      (by intro i j; simpa only [P, LinearMap.toMatrix_apply] using hφ i j) hp hrows hcols hHp hlp
  let σ := Matrix.toLin f e T
  have hcoord (y : ℝ ⊗[ℚ] M) :
      (e.baseChange ℝ).equivFun (σ.baseChange ℝ y) =
        (fun i j => (T i j : ℝ)) *ᵥ (f.baseChange ℝ).equivFun y :=
    toLin_baseChange_coordinates e f T y
  have hlift (y : ℝ ⊗[ℚ] M) : σ.baseChange ℝ y =
      (e.baseChange ℝ).equivFun.symm ((fun i j => (T i j : ℝ)) *ᵥ (f.baseChange ℝ).equivFun y) := by
    apply (e.baseChange ℝ).equivFun.injective
    rw [hcoord, LinearEquiv.apply_symm_apply]
  refine ⟨σ, m, hm, hmp, hlm, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have he := LinearMap.toMatrix_apply f e σ i j
    rw [LinearMap.toMatrix_toLin] at he
    exact he.symm.trans (hTblock i j hij)
  · intro y hy
    rw [realification_map] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨hmem, hright⟩ := hsolve ((f.baseChange ℝ).equivFun y)
      ⟨x, hx, (baseChange_matrix_apply e f φ x).trans (congrArg (f.baseChange ℝ).equivFun hxy)⟩
    constructor
    · rwa [hlift]
    · apply (f.baseChange ℝ).equivFun.injective
      rw [← baseChange_matrix_apply e f φ, hcoord]
      exact hright
  · intro W hW B hB y hy i
    rw [hcoord]
    exact hslow W hW B hB ((f.baseChange ℝ).equivFun y) hy i
  · intro y hy
    rw [hcoord]
    exact hgrid ((f.baseChange ℝ).equivFun y) hy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AmbientBracketCorrectionPolynomials
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

variable {L ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype ι] [Fintype κ] [Fintype ν] {E V : Submodule ℚ L}

theorem exists_controlled_bracket_corrections
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (κ × ι) : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ (Q : Matrix ν (κ × ι) ℚ) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      let C := Matrix.mulVecLin (fun i j => (Q i j : ℝ))
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (small rational : κ × ι → ℝ) (v : ν → ℝ),
        ‖small‖ ≤ Real.exp p / monomialScale T α → rational ∈ realDenominatorGrid l →
        realBracketSystem f k (bracketSystemLift e v) = small + rational →
        bracketSystemLift e (C small) ∈ E.baseChange ℝ ∧
        bracketSystemLift e (C rational) ∈ E.baseChange ℝ ∧
        realBracketSystem f k (bracketSystemLift e (C small)) = small ∧
        realBracketSystem f k (bracketSystemLift e (C rational)) = rational ∧
        ‖C small‖ ≤ Real.exp ((p + 2) ^ 18 + p) / monomialScale T α ∧
        C rational ∈ realDenominatorGrid m ∧
        ∀ b, ⁅bracketSystemLift e v - bracketSystemLift e (C small) -
          bracketSystemLift e (C rational), (1 : ℝ) ⊗ₜ[ℚ] k b⁆ ∈ V.baseChange ℝ := by
  have hsplit := exists_controlled_linear_splitting (bracketSystemMatrix e f k)
    hH hl hA hp hrows hcols hHp hlp T hT
  obtain ⟨Q, m, hm, hmp, hQ⟩ := hsplit
  refine ⟨Q, m, hm, hmp, ?_⟩
  intro C α hα small rational v hsmall hrational heq
  have heq' := (bracketSystemMatrix_real_apply e f k v).trans heq
  obtain ⟨hsmallQ, hratQ, hnorm, hgrid, hzero⟩ :=
    hQ α hα small rational v hsmall hrational heq'
  refine ⟨bracketSystemLift_mem e _, bracketSystemLift_mem e _,
    (bracketSystemMatrix_real_apply e f k (C small)).symm.trans hsmallQ,
    (bracketSystemMatrix_real_apply e f k (C rational)).symm.trans hratQ,
    hnorm, hgrid, ?_⟩
  apply (realBracketSystem_eq_zero_iff f k _).mp
  have h := (bracketSystemMatrix_real_apply e f k (v - C small - C rational)).symm.trans hzero
  simpa only [map_sub] using h

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {L μ ν : Type*} [LieRing L] [LieAlgebra ℚ L] {E : Submodule ℚ L}

noncomputable def bracketLiftMatrix (b : Basis μ ℚ L) (e : Basis ν ℚ E) : Matrix μ ν ℚ :=
  fun i j => b.repr (e j : L) i

theorem bracketSystemLift_coordinates [Fintype μ] [Fintype ν]
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) (x : ν → ℝ) :
    (b.baseChange ℝ).equivFun (bracketSystemLift e x) =
      (fun i j => (bracketLiftMatrix b e i j : ℝ)) *ᵥ x := by
  classical
  have h : (b.baseChange ℝ).equivFun.toLinearMap.comp (bracketSystemLift e) =
      Matrix.mulVecLin (fun i j => (bracketLiftMatrix b e i j : ℝ)) := by
    apply (Pi.basisFun ℝ ν).ext
    intro j
    change (b.baseChange ℝ).equivFun (bracketSystemLift e (Pi.single j 1)) =
      Matrix.of (fun i n => (bracketLiftMatrix b e i n : ℝ)) *ᵥ Pi.single j 1
    rw [bracketSystemLift_single, Matrix.mulVec_single_one]
    funext i
    simp only [Basis.equivFun_apply, Basis.baseChange_repr_tmul, Matrix.col_apply,
      Matrix.of_apply, bracketLiftMatrix]
    simp [Algebra.smul_def]
  exact DFunLike.congr_fun h x

theorem bracketSystemLift_norm_bound [Fintype μ] [Fintype ν]
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) {H : ℕ}
    (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) H) (x : ν → ℝ) :
    ‖(b.baseChange ℝ).equivFun (bracketSystemLift e x)‖ ≤
      ((Fintype.card ν : ℝ) + 1) * (H + 1) * ‖x‖ := by
  rw [bracketSystemLift_coordinates]
  exact norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (he i j).abs_real_le) x

theorem bracketSystemLift_grid [Fintype μ] [Fintype ν]
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) (m : ℕ) (x : ν → ℝ)
    (hx : x ∈ realDenominatorGrid m) :
    (b.baseChange ℝ).equivFun (bracketSystemLift e x) ∈
      realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m) := by
  rw [bracketSystemLift_coordinates]
  exact real_matrix_denominator_grid (bracketLiftMatrix b e) m x hx

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {L ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype ι] [Fintype κ] [Fintype ν] {E V : Submodule ℚ L}

theorem exists_bracket_correction_polynomials
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (κ × ι) : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P : VectorPolynomial σ ℚ (ν → ℝ))
    (small rational : VectorPolynomial σ ℚ (κ × ι → ℝ))
    (hP0 : coefficients P 0 = 0) (hsmall0 : coefficients small 0 = 0)
    (hrational0 : coefficients rational 0 = 0)
    (hsmall : ∀ α, ‖coefficients small α‖ ≤ Real.exp p / monomialScale T α)
    (hrational : ∀ α, coefficients rational α ∈ realDenominatorGrid l)
    (heq : ∀ α, realBracketSystem f k (bracketSystemLift e (coefficients P α)) =
      coefficients small α + coefficients rational α) :
    ∃ (m : ℕ) (A B : VectorPolynomial σ ℚ (ν → ℝ)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      map (((realBracketSystem f k).comp (bracketSystemLift e)).restrictScalars ℚ) A = small ∧
      map (((realBracketSystem f k).comp (bracketSystemLift e)).restrictScalars ℚ) B = rational ∧
      (∀ α, coefficients small α = 0 → coefficients A α = 0) ∧
      (∀ α, coefficients rational α = 0 → coefficients B α = 0) ∧
      (∀ α, ‖coefficients A α‖ ≤ Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, coefficients B α ∈ realDenominatorGrid m) ∧
      ∀ α b, ⁅bracketSystemLift e (coefficients (P - A - B) α),
        (1 : ℝ) ⊗ₜ[ℚ] k b⁆ ∈ V.baseChange ℝ := by
  have h := exists_controlled_bracket_corrections e f k hH hl hA hp hrows hcols hHp hlp T hT
  obtain ⟨Q, m, hm, hmp, hQ⟩ := h
  let C : (κ × ι → ℝ) →ₗ[ℝ] (ν → ℝ) := Matrix.mulVecLin (fun i j => (Q i j : ℝ))
  let A := map (C.restrictScalars ℚ) small
  let B := map (C.restrictScalars ℚ) rational
  have hAc (α : σ →₀ ℕ) : coefficients A α = C (coefficients small α) :=
    coefficients_map _ _ _
  have hBc (α : σ →₀ ℕ) : coefficients B α = C (coefficients rational α) :=
    coefficients_map _ _ _
  have hcoeff (α : σ →₀ ℕ) (hα : α ≠ 0) :=
    hQ α hα (coefficients small α) (coefficients rational α) (coefficients P α)
      (hsmall α) (hrational α) (heq α)
  refine ⟨m, A, B, hm, hmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map, hAc]
    change realBracketSystem f k (bracketSystemLift e (C (coefficients small α))) = _
    by_cases hα : α = 0
    · simp only [hα, hsmall0, map_zero]
    · exact (hcoeff α hα).2.2.1
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map, hBc]
    change realBracketSystem f k (bracketSystemLift e (C (coefficients rational α))) = _
    by_cases hα : α = 0
    · simp only [hα, hrational0, map_zero]
    · exact (hcoeff α hα).2.2.2.1
  · intro α hα
    rw [hAc, hα, map_zero]
  · intro α hα
    rw [hBc, hα, map_zero]
  · intro α
    rw [hAc]
    by_cases hα : α = 0
    · simp only [hα, hsmall0, map_zero, norm_zero, monomialScale_zero, div_one]
      exact Real.exp_nonneg _
    · exact (hcoeff α hα).2.2.2.2.1
  · intro α
    rw [hBc]
    by_cases hα : α = 0
    · rw [hα, hrational0, map_zero]
      exact ⟨0, by ext i; simp⟩
    · exact (hcoeff α hα).2.2.2.2.2.1
  · intro α b
    simp only [map_sub, Finsupp.sub_apply, hAc, hBc]
    by_cases hα : α = 0
    · simp only [hα, hP0, hsmall0, hrational0, map_zero, sub_zero, zero_lie]
      exact (V.baseChange ℝ).zero_mem
    · simpa only [map_sub] using (hcoeff α hα).2.2.2.2.2.2 b

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {L μ ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] {E V : Submodule ℚ L}

theorem exists_ambient_bracket_correction_polynomials
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    {H J l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) J)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (κ × ι) : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P : VectorPolynomial σ ℚ (ν → ℝ))
    (small rational : VectorPolynomial σ ℚ (κ × ι → ℝ))
    (hP0 : coefficients P 0 = 0) (hsmall0 : coefficients small 0 = 0)
    (hrational0 : coefficients rational 0 = 0)
    (hsmall : ∀ α, ‖coefficients small α‖ ≤ Real.exp p / monomialScale T α)
    (hrational : ∀ α, coefficients rational α ∈ realDenominatorGrid l)
    (heq : ∀ α, realBracketSystem f k (bracketSystemLift e (coefficients P α)) =
      coefficients small α + coefficients rational α) :
    ∃ (m : ℕ) (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      map ((realBracketSystem f k).restrictScalars ℚ) A = small ∧
      map ((realBracketSystem f k).restrictScalars ℚ) B = rational ∧
      (∀ α, coefficients A α ∈ E.baseChange ℝ ∧ coefficients B α ∈ E.baseChange ℝ) ∧
      (∀ α, coefficients small α = 0 → coefficients A α = 0) ∧
      (∀ α, coefficients rational α = 0 → coefficients B α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) *
          Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      ∀ α t, ⁅coefficients (map ((bracketSystemLift e).restrictScalars ℚ) P - A - B) α,
        (1 : ℝ) ⊗ₜ[ℚ] k t⁆ ∈ V.baseChange ℝ := by
  have h := exists_bracket_correction_polynomials e f k hH hl hA hp hrows hcols hHp hlp
    T hT P small rational hP0 hsmall0 hrational0 hsmall hrational heq
  obtain ⟨m, A₀, B₀, hm, hmp, hAQ, hBQ, hAzero, hBzero, hAnorm, hBgrid, hres⟩ := h
  let A := map ((bracketSystemLift e).restrictScalars ℚ) A₀
  let B := map ((bracketSystemLift e).restrictScalars ℚ) B₀
  have hAc (α : σ →₀ ℕ) : coefficients A α = bracketSystemLift e (coefficients A₀ α) :=
    coefficients_map _ _ _
  have hBc (α : σ →₀ ℕ) : coefficients B α = bracketSystemLift e (coefficients B₀ α) :=
    coefficients_map _ _ _
  refine ⟨m, A, B, hm, hmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map, hAc]
    simpa only [coefficients_map, LinearMap.restrictScalars_apply, LinearMap.comp_apply]
      using congrArg (fun q => coefficients q α) hAQ
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map, hBc]
    simpa only [coefficients_map, LinearMap.restrictScalars_apply, LinearMap.comp_apply]
      using congrArg (fun q => coefficients q α) hBQ
  · intro α
    rw [hAc, hBc]
    exact ⟨bracketSystemLift_mem e _, bracketSystemLift_mem e _⟩
  · intro α hα
    rw [hAc, hAzero α hα, map_zero]
  · intro α hα
    rw [hBc, hBzero α hα, map_zero]
  · intro α
    rw [hAc]
    apply (bracketSystemLift_norm_bound b e he _).trans
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hAnorm α)
      (by positivity : 0 ≤ ((Fintype.card ν : ℝ) + 1) * (J + 1))
  · intro α
    rw [hBc]
    exact bracketSystemLift_grid b e m _ (hBgrid α)
  · intro α t
    simp only [map_sub, Finsupp.sub_apply, coefficients_map, hAc, hBc]
    simpa only [map_sub, Finsupp.sub_apply, LinearMap.restrictScalars_apply] using hres α t

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ControlledSumCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem real_column_span_fromCols {ι κ ν : Type*}
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) :
    Submodule.span ℝ (Set.range ((Matrix.fromCols A B).map (Rat.castHom ℝ)).col) =
      Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) ⊔
        Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) := by
  rw [Matrix.fromCols_map]
  have hr : Set.range (Matrix.fromCols (A.map (Rat.castHom ℝ)) (B.map (Rat.castHom ℝ))).col =
      Set.range (A.map (Rat.castHom ℝ)).col ∪ Set.range (B.map (Rat.castHom ℝ)).col := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      cases j with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [hr, Submodule.span_union]

theorem exists_rational_sum_coordinates {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hB : ∀ i j, RationalHeightLE (B i j) H) :
    ∃ S : Matrix (κ ⊕ ν) ι ℚ,
      (∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H)) ∧
      ∀ x, x ∈ Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) ⊔
        Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) →
        A.map (Rat.castHom ℝ) *ᵥ ((S.map (Rat.castHom ℝ) *ᵥ x) ∘ Sum.inl) +
          B.map (Rat.castHom ℝ) *ᵥ ((S.map (Rat.castHom ℝ) *ᵥ x) ∘ Sum.inr) = x := by
  let C := Matrix.fromCols A B
  have hC : ∀ i j, RationalHeightLE (C i j) H := by
    intro i j
    cases j with
    | inl j => exact hA i j
    | inr j => exact hB i j
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section C hH hC
  refine ⟨S, hSH, fun x hx => ?_⟩
  have hx' : x ∈ LinearMap.range (C.map (Rat.castHom ℝ)).mulVecLin := by
    apply (real_column_span_mem_iff C x).mp
    change x ∈ Submodule.span ℝ (Set.range ((Matrix.fromCols A B).map (Rat.castHom ℝ)).col)
    rw [real_column_span_fromCols]
    exact hx
  have he := real_matrix_image_section_apply C S hS x hx'
  change C.map (Rat.castHom ℝ) *ᵥ (S.map (Rat.castHom ℝ) *ᵥ x) = x at he
  dsimp only [C] at he
  rw [Matrix.fromCols_map, Matrix.fromCols_mulVec] at he
  exact he

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem pi_norm_restriction_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (f : κ → ι) : ‖x ∘ f‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  exact norm_le_pi_norm x (f i)

theorem exists_controlled_sum_coordinates {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ u : (ι → ℝ) →ₗ[ℝ] (κ → ℝ), ∃ v : (ι → ℝ) →ₗ[ℝ] (ν → ℝ),
        (∀ x, x ∈ Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) ⊔
          Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) →
          A.map (Rat.castHom ℝ) *ᵥ u x + B.map (Rat.castHom ℝ) *ᵥ v x = x) ∧
        (∀ x, ‖u x‖ ≤ Real.exp ((p + 2) ^ 18) * ‖x‖ ∧
          ‖v x‖ ≤ Real.exp ((p + 2) ^ 18) * ‖x‖) ∧
        ∀ x, x ∈ realDenominatorGrid l →
          u x ∈ realDenominatorGrid m ∧ v x ∈ realDenominatorGrid m := by
  classical
  obtain ⟨S, hS, hdecomp⟩ := exists_rational_sum_coordinates A B hH hA hB
  let m := matrixDenominator S * l
  let u : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Sum.inl).comp (S.map (Rat.castHom ℝ)).mulVecLin
  let v : (ι → ℝ) →ₗ[ℝ] (ν → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Sum.inr).comp (S.map (Rat.castHom ℝ)).mulVecLin
  have hnorm (x : ι → ℝ) := real_image_section_norm_bound S H hS hp hι hcols hHp x
  have hgrid (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) := real_matrix_denominator_grid S l x hx
  refine ⟨m, Nat.mul_pos (matrixDenominator_pos S) hl,
    real_image_section_denominator_bound S H l hS hp hι hcols hHp hlp, u, v, hdecomp, ?_, ?_⟩
  · intro x
    exact ⟨(pi_norm_restriction_le (S.map (Rat.castHom ℝ) *ᵥ x) Sum.inl).trans (hnorm x),
      (pi_norm_restriction_le (S.map (Rat.castHom ℝ) *ᵥ x) Sum.inr).trans (hnorm x)⟩
  · intro x hx
    exact ⟨realDenominatorGrid_comp m _ (hgrid x hx) Sum.inl,
      realDenominatorGrid_comp m _ (hgrid x hx) Sum.inr⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SupportedQuotientExactGrid
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
  (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
  (S : Set ι) [DecidablePred (· ∈ S)]
  (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))

theorem quotientStep_inner_grid_supported (Γ : Subgroup F.Group) {N : ℕ}
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ) :
    scaledIntegerGrid N ⊆ bchSubgroupCoordinates (supportedQuotientBasis b I.toSubmodule S hspan)
      (Γ.map (F.quotientStepHom I hI)) := by
  classical
  rintro x ⟨z, rfl⟩
  let y : ι → ℚ := fun i => if hi : i ∈ S then 0 else (N : ℚ) * (z ⟨i, hi⟩ : ℚ)
  have hy : y ∈ scaledIntegerGrid N := by
    refine ⟨fun i => if hi : i ∈ S then 0 else z ⟨i, hi⟩, ?_⟩
    funext i
    dsimp [y]
    split_ifs <;> simp
  have hg : (⟨b.equivFun.symm y⟩ : F.Group) ∈ Γ := hin hy
  apply Subgroup.mem_map.mpr
  refine ⟨⟨b.equivFun.symm y⟩, hg, ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply (supportedQuotientBasis b I.toSubmodule S hspan).equivFun.injective
  funext i
  rw [LinearEquiv.apply_symm_apply]
  change (supportedQuotientBasis b I.toSubmodule S hspan).repr
    (I.toSubmodule.mkQ (b.equivFun.symm y)) i = _
  rw [supportedQuotientBasis_repr_mk, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [y, i.property, dite_false, Pi.smul_apply, smul_eq_mul]

theorem quotientStep_outer_grid_supported (Γ : Subgroup F.Group) {N : ℕ}
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    bchSubgroupCoordinates (supportedQuotientBasis b I.toSubmodule S hspan)
      (Γ.map (F.quotientStepHom I hI)) ⊆ denominatorGrid N := by
  classical
  intro x hx
  obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp hx
  have hgc : b.equivFun g.coord ∈ bchSubgroupCoordinates b Γ := by
    change (⟨b.equivFun.symm (b.equivFun g.coord)⟩ : F.Group) ∈ Γ
    simpa only [LinearEquiv.symm_apply_apply] using hg
  obtain ⟨z, hz⟩ := hout hgc
  have hxrepr (i : {i // i ∉ S}) : x i = b.equivFun g.coord i := by
    have hec := congrArg NilpotentLieBCHGroup.coord he
    have hr := congrArg (fun v => (supportedQuotientBasis b I.toSubmodule S hspan).equivFun v i) hec
    rw [LinearEquiv.apply_symm_apply] at hr
    change (supportedQuotientBasis b I.toSubmodule S hspan).repr
      (I.toSubmodule.mkQ g.coord) i = x i at hr
    rw [supportedQuotientBasis_repr_mk] at hr
    exact hr.symm
  refine ⟨fun i => z i, fun i => ?_⟩
  change (N : ℚ) * x i = (z i : ℚ)
  rw [hxrepr]
  exact hz i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
  (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
  (S : Set ι) [DecidablePred (· ∈ S)]
  (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))

theorem quotientStep_exact_grid_supported (Γ : Subgroup F.Group) (N : ℕ)
    (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N) :
    bchSubgroupCoordinates (supportedQuotientBasis b I.toSubmodule S hspan)
      (Γ.map (F.quotientStepHom I hI)) = scaledIntegerGrid N := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp hx
    have hgc := (bchSubgroupCoordinates_repr b Γ g).mpr hg
    rw [hgrid] at hgc
    obtain ⟨z, hz⟩ := hgc
    refine ⟨fun i => z i, ?_⟩
    funext i
    have hr := congrArg
      (fun v : (F.quotientLie I hI).Group =>
        (supportedQuotientBasis b I.toSubmodule S hspan).equivFun v.coord i) he
    rw [LinearEquiv.apply_symm_apply] at hr
    change (supportedQuotientBasis b I.toSubmodule S hspan).repr
      (I.toSubmodule.mkQ g.coord) i = x i at hr
    rw [supportedQuotientBasis_repr_mk] at hr
    exact hr.symm.trans (congrFun hz i)
  · exact F.quotientStep_inner_grid_supported b I hI S hspan Γ
      (by rw [hgrid])

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.StepOneCoordinateMetric
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module Manifold NilpotentLieBCHGroup
open scoped Manifold ContDiff Bundle NNReal ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  (F : NilpotentLieFiltration L 1) (e : Basis ι ℝ L)

omit [IsScalarTower ℚ ℝ L] in
theorem stepOne_rightTranslate (g : F.Group) (x : ι → ℝ) :
    rightTranslate e g x = x + e.equivFun g.coord := by
  simp only [rightTranslate, basisHomeomorph_apply, F.stepOne_coord_mul, map_add]
  rw [← basisHomeomorph_apply, Homeomorph.apply_symm_apply]

omit [IsScalarTower ℚ ℝ L] in
theorem stepOne_rightVelocity (g : F.Group) :
    rightVelocity e g = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  unfold rightVelocity
  have heq : rightTranslate e g⁻¹ = fun x => x + e.equivFun (g⁻¹).coord :=
    funext (F.stepOne_rightTranslate e g⁻¹)
  rw [heq]
  simp

theorem stepOne_norm_mfderiv_coordinates_le (g : F.Group) :
    letI := basisChartedSpace (hnil := F.lowerCentralSeries_eq_bot) e
    letI := rightRiemannianBundle (hnil := F.lowerCentralSeries_eq_bot) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖tangentModelVector (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v)‖ ≤ ‖v‖ := by
  let := basisChartedSpace (hnil := F.lowerCentralSeries_eq_bot) e
  let := rightRiemannianBundle (hnil := F.lowerCentralSeries_eq_bot) e
  intro v
  calc
    _ = ‖tangentModelVector v‖ := congrArg (fun w => ‖tangentModelVector w‖)
      (mfderiv_basisHomeomorph_coordinates e g v)
    _ ≤ coordinateL2Norm v := norm_le_coordinateL2Norm _
    _ = ‖v‖ := by
      rw [norm_tangent_eq_coordinateL2Norm, F.stepOne_rightVelocity]
      rfl

theorem stepOne_coordinates_lipschitz :
    letI := rightMetricSpace (hnil := F.lowerCentralSeries_eq_bot) e
    LipschitzWith 1 (basisHomeomorph (hnil := F.lowerCentralSeries_eq_bot) e) := by
  let := basisChartedSpace (hnil := F.lowerCentralSeries_eq_bot) e
  let := rightRiemannianBundle (hnil := F.lowerCentralSeries_eq_bot) e
  let := rightMetricSpace (hnil := F.lowerCentralSeries_eq_bot) e
  intro x y
  let r : ℝ≥0 := ⟨dist x y + 1, by positivity⟩
  have hnear : (1 : ℝ≥0∞) * riemannianEDist 𝓘(ℝ, ι → ℝ) x y < r := by
    change (1 : ℝ≥0∞) * edist x y < r
    rw [one_mul, edist_dist]
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (dist x y) < ENNReal.ofReal (dist x y + 1)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hbound : ∀ z : F.Group, basisHomeomorph e z ∈ Metric.closedBall (basisHomeomorph e x) r →
      ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) z,
        ‖tangentModelVector (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) z v)‖ₑ ≤
          (1 : ℝ≥0∞) * ‖v‖ₑ := by
    intro z _ v
    simpa only [one_mul, ofReal_norm] using
      ENNReal.ofReal_le_ofReal (F.stepOne_norm_mfderiv_coordinates_le e z v)
  exact coordinate_edist_le_of_riemannianEDist_lt (C := 1) (r := r) (by norm_num)
    (contMDiff_basisHomeomorph e 1) x y hbound hnear

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductOrbitCongruence
noncomputable section
namespace OAI

section

open scoped TensorProduct BigOperators

namespace Erdos3

theorem baseChange_mem_of_mapsTo {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (P : Submodule ℚ V) (Q : Submodule ℚ W)
    (f : V →ₗ[ℚ] W) (hf : ∀ x ∈ P, f x ∈ Q) {x : ℝ ⊗[ℚ] V}
    (hx : x ∈ P.baseChange ℝ) : f.baseChange ℝ x ∈ Q.baseChange ℝ := by
  have hm : P.baseChange ℝ ≤ (Q.baseChange ℝ).comap (f.baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hf a ha)
  exact hm hx

variable {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

noncomputable def realProductSingle (i : ι) :
    (ℝ ⊗[ℚ] L i) →ₗ[ℝ] (ℝ ⊗[ℚ] (∀ j, L j)) := by
  classical
  exact (LinearMap.single ℚ L i).baseChange ℝ

theorem realProductSingle_projection (i : ι) (x : ℝ ⊗[ℚ] L i) :
    realificationLieHom (liePiEval i) (realProductSingle i x) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] (Pi.single i x i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realProductSingle_projection_ne {i j : ι} (hij : j ≠ i) (x : ℝ ⊗[ℚ] L i) :
    realificationLieHom (liePiEval j) (realProductSingle i x) = 0 := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] (Pi.single i x j) = 0
    rw [Pi.single_eq_of_ne hij, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem realProductSingle_mem_layer {s : ℕ} (F : ∀ i, NilpotentLieFiltration (L i) s)
    (i : ι) (n : ℕ) {x : ℝ ⊗[ℚ] L i} (hx : x ∈ (F i).realification.layer n) :
    realProductSingle i x ∈ (NilpotentLieFiltration.pi F).realification.layer n := by
  classical
  apply baseChange_mem_of_mapsTo ((F i).layer n) ((NilpotentLieFiltration.pi F).layer n)
    (LinearMap.single ℚ L i) _ hx
  intro a ha
  apply (NilpotentLieFiltration.mem_pi_layer F n _).mpr
  intro j
  change Pi.single i a j ∈ (F j).layer n
  by_cases hji : j = i
  · subst j
    simpa only [Pi.single_eq_same] using ha
  · rw [Pi.single_eq_of_ne hji]
    exact Submodule.zero_mem _

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {bound : σ → ℕ}
  (F : ∀ i, MultidegreeLieFiltration σ (L i) s bound)

theorem realProductSingle_mem_layer (i : ι) (a : σ → ℕ) {x : ℝ ⊗[ℚ] L i}
    (hx : x ∈ (F i).realification.layer a) :
    realProductSingle i x ∈ (pi F).realification.layer a := by
  classical
  apply baseChange_mem_of_mapsTo ((F i).layer a) ((pi F).layer a)
    (LinearMap.single ℚ L i) _ hx
  intro y hy
  apply (mem_pi_layer F a _).mpr
  intro j
  change Pi.single i y j ∈ (F j).layer a
  by_cases hji : j = i
  · subst j
    simpa only [Pi.single_eq_same] using hy
  · rw [Pi.single_eq_of_ne hji]
    exact Submodule.zero_mem _

noncomputable def piRealOrbit (g : ∀ i, (F i).realification.PolynomialOrbit) :
    (pi F).realification.PolynomialOrbit :=
  (pi F).realification.polynomialOrbitOfLog
    (∑ i, VectorPolynomial.map ((realProductSingle i).restrictScalars ℚ)
      ((g i).log (F i).realification)) (by
      intro a
      simp only [map_sum, Finsupp.finsetSum_apply, VectorPolynomial.coefficients_map]
      apply Submodule.sum_mem
      intro i _
      exact realProductSingle_mem_layer F i _ ((g i).adapted (F i).realification a))

theorem piRealOrbit_eval (g : ∀ i, (F i).realification.PolynomialOrbit) (x : σ → ℤ) (i : ι) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (pi F).ordinary.lowerCentralSeries_eq_bot)
      (hM := (F i).ordinary.lowerCentralSeries_eq_bot) (liePiEval i)
      ((pi F).realification.polynomialOrbitEval x (piRealOrbit F g)) =
        (F i).realification.polynomialOrbitEval x (g i) := by
  classical
  apply NilpotentLieBCHGroup.ext
  simp only [NilpotentLieBCHGroup.realificationMap_coord, polynomialOrbitEval_coord,
    piRealOrbit, polynomialOrbitOfLog, PolynomialOrbit.log, map_sum, VectorPolynomial.eval_map]
  rw [Finset.sum_eq_single i]
  · exact realProductSingle_projection i _
  · intro j _ hji
    exact realProductSingle_projection_ne (Ne.symm hji) _
  · simp

end Erdos3.MultidegreeLieFiltration

end

section

open scoped TensorProduct BigOperators

namespace Erdos3.NilpotentLieFiltration

variable {ι σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
  (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}

noncomputable def piRealOrbit (p : ∀ i, (F i).realification.PolynomialOrbit w) :
    (pi F).realification.PolynomialOrbit w :=
  polynomialOrbitOfLog
    (∑ i, VectorPolynomial.map ((realProductSingle i).restrictScalars ℚ) (p i).log) (by
      apply ((pi F).realification.adapted_iff_coefficients w _).mpr
      intro α
      simp only [map_sum, Finsupp.finsetSum_apply, VectorPolynomial.coefficients_map]
      apply Submodule.sum_mem
      intro i _
      exact realProductSingle_mem_layer F i _
        (((F i).realification.adapted_iff_coefficients w _).mp (p i).adapted α))

theorem piRealOrbit_eval (p : ∀ i, (F i).realification.PolynomialOrbit w)
    (x : σ → ℤ) (i : ι) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (pi F).lowerCentralSeries_eq_bot) (hM := (F i).lowerCentralSeries_eq_bot) (liePiEval i)
      ((pi F).realification.polynomialOrbitEval w x (piRealOrbit F p)) =
        (F i).realification.polynomialOrbitEval w x (p i) := by
  classical
  apply NilpotentLieBCHGroup.ext
  simp only [NilpotentLieBCHGroup.realificationMap_coord, polynomialOrbitEval_coord,
    piRealOrbit, polynomialOrbitOfLog_log, map_sum, VectorPolynomial.eval_map]
  rw [Finset.sum_eq_single i]
  · exact realProductSingle_projection i _
  · intro j _ hji
    exact realProductSingle_projection_ne (Ne.symm hji) _
  · simp

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
  (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}

theorem piRealOrbit_coefficient (p : ∀ i, (F i).realification.PolynomialOrbit w)
    (α : σ →₀ ℕ) (i : ι) :
    realificationLieHom (liePiEval i) (coefficients (piRealOrbit F p).log α) =
      coefficients (p i).log α := by
  classical
  simp only [piRealOrbit, polynomialOrbitOfLog_log, map_sum,
    Finsupp.finsetSum_apply, coefficients_map]
  rw [Finset.sum_eq_single i]
  · exact realProductSingle_projection i _
  · intro j _ hji
    exact realProductSingle_projection_ne (Ne.symm hji) _
  · simp

theorem piRealOrbit_project_log (p : ∀ i, (F i).realification.PolynomialOrbit w) (i : ι) :
    VectorPolynomial.map ((realificationLieHom (liePiEval i)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit F p).log = (p i).log := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  exact piRealOrbit_coefficient F p α i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open scoped TensorProduct

theorem exists_real_firstProjection_lift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (J : Submodule ℚ (Fin 4 → V)) (x : ℝ ⊗[ℚ] V)
    (hx : x ∈ (fourFirstProjection J).baseChange ℝ) :
    ∃ z ∈ J.baseChange ℝ, (LinearMap.proj (0 : Fin 4)).baseChange ℝ z = x := by
  rwa [fourFirstProjection, realification_map] at hx

theorem exists_real_sparseProjection_lift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (J : Submodule ℚ (Fin 4 → V)) (S : Finset (Fin 4)) (x : ℝ ⊗[ℚ] V)
    (hx : x ∈ (fourSparseFirstProjection J S).baseChange ℝ) :
    ∃ z ∈ J.baseChange ℝ, (LinearMap.proj (0 : Fin 4)).baseChange ℝ z = x ∧
      ∀ k ∈ S, (LinearMap.proj k).baseChange ℝ z = 0 := by
  rw [fourSparseFirstProjection, realification_map, realification_inf] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  refine ⟨z, hz.1, hzx, ?_⟩
  intro k hk
  have h := baseChange_mem_of_mapsTo (fourCoordinateKernel (V := V) S)
    (⊥ : Submodule ℚ V) (LinearMap.proj k)
    (fun v hv => (mem_fourCoordinateKernel S v).mp hv k hk) hz.2
  simpa only [Submodule.baseChange_bot, Submodule.mem_bot] using h

theorem real_four_sparse_lifts_vanish {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {M A : Type*} [Zero M] [AddCommGroup A]
    (S : Set I) (B : (∀ i, ℝ ⊗[ℚ] V i) → M)
    (hzero : ∀ v i, i ∈ S → v i = 0 → B v = 0)
    (η : M → A) (hη : η 0 = 0) (J : ∀ i, Submodule ℚ (Fin 4 → V i))
    (hJ : ∀ v : ∀ i, ℝ ⊗[ℚ] (Fin 4 → V i), (∀ i, v i ∈ (J i).baseChange ℝ) →
      η (B (fun i => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (v i))) +
      η (B (fun i => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (v i))) -
      η (B (fun i => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (v i))) -
      η (B (fun i => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (v i))) = 0)
    (v : ∀ i, ℝ ⊗[ℚ] V i) (hv : ∀ i, v i ∈ (fourFirstProjection (J i)).baseChange ℝ)
    (a b : I) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hva : v a ∈ (fourSparseFirstProjection (J a) {1, 2}).baseChange ℝ)
    (hvb : v b ∈ (fourSparseFirstProjection (J b) {1, 3}).baseChange ℝ) : η (B v) = 0 := by
  classical
  choose w hwJ hw0 using (fun i => exists_real_firstProjection_lift (J i) (v i) (hv i))
  obtain ⟨xa, hxa, hxa0, hxaz⟩ := exists_real_sparseProjection_lift (J a) {1, 2} (v a) hva
  obtain ⟨xb, hxb, hxb0, hxbz⟩ := exists_real_sparseProjection_lift (J b) {1, 3} (v b) hvb
  let z := Function.update (Function.update w a xa) b xb
  have hza : z a = xa := by simp [z, hab]
  have hzb : z b = xb := by simp [z]
  have hzJ (i : I) : z i ∈ (J i).baseChange ℝ := by
    by_cases hib : i = b
    · subst i; rw [hzb]; exact hxb
    by_cases hia : i = a
    · subst i; rw [hza]; exact hxa
    simpa only [z, Function.update_of_ne hib, Function.update_of_ne hia] using hwJ i
  have hzfirst : (fun i => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (z i)) = v := by
    funext i
    by_cases hib : i = b
    · subst i; rw [hzb]; exact hxb0
    by_cases hia : i = a
    · subst i; rw [hza]; exact hxa0
    simpa only [z, Function.update_of_ne hib, Function.update_of_ne hia] using hw0 i
  have hz1 : B (fun i => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (z i)) = 0 :=
    hzero _ a ha (by rw [hza]; exact hxaz 1 (by simp))
  have hz2 : B (fun i => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (z i)) = 0 :=
    hzero _ a ha (by rw [hza]; exact hxaz 2 (by simp))
  have hz3 : B (fun i => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (z i)) = 0 :=
    hzero _ b hb (by rw [hzb]; exact hxbz 3 (by simp))
  have h := hJ z hzJ
  simpa only [hzfirst, hz1, hz2, hz3, hη, add_zero, sub_zero] using h

theorem real_four_dependent_inputs_vanish {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {M A : Type*} [Zero M] [AddCommGroup A]
    (S : Set I) (B : (∀ i, ℝ ⊗[ℚ] V i) → M)
    (hzero : ∀ v i, i ∈ S → v i = 0 → B v = 0)
    (η : M → A) (hη : η 0 = 0) (J : ∀ i, Submodule ℚ (Fin 4 → V i))
    (hJ : ∀ v : ∀ i, ℝ ⊗[ℚ] (Fin 4 → V i), (∀ i, v i ∈ (J i).baseChange ℝ) →
      η (B (fun i => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (v i))) +
      η (B (fun i => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (v i))) -
      η (B (fun i => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (v i))) -
      η (B (fun i => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (v i))) = 0)
    (v : ∀ i, ℝ ⊗[ℚ] V i) (hv : ∀ i, v i ∈ (fourFirstProjection (J i)).baseChange ℝ)
    (a b : I) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hva : v a ∈ (fourDependentProjection (J a)).baseChange ℝ)
    (hvb : v b ∈ (fourDependentProjection (J b)).baseChange ℝ) : η (B v) = 0 := by
  rw [fourDependentProjection, realification_inf] at hva hvb
  exact real_four_sparse_lifts_vanish S B hzero η hη J hJ v hv a b hab ha hb hva.1 hvb.2

end Erdos3

end

section

open scoped TensorProduct BigOperators

namespace Erdos3.NilpotentLieFiltration

theorem piRealOrbit_eval_eq_of_log_eq
    {ι σ : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F G : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}
    (p : ∀ i, (F i).realification.PolynomialOrbit w)
    (q : ∀ i, (G i).realification.PolynomialOrbit w)
    (hlog : ∀ i, (p i).log = (q i).log) (x : σ → ℤ) :
    (pi F).realification.polynomialOrbitEval w x (piRealOrbit F p) =
      (pi G).realification.polynomialOrbitEval w x (piRealOrbit G q) := by
  apply NilpotentLieBCHGroup.ext
  simp only [polynomialOrbitEval_coord, piRealOrbit, polynomialOrbitOfLog_log]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => congrArg _ (hlog i))

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

theorem pi_basis_eq_of_basis_eq {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D E : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (h : ∀ i, (D i).basis = (E i).basis) : (pi D).basis = (pi E).basis := by
  change (Pi.basis (fun i => (D i).basis)).reindex (Fintype.equivFin _) =
    (Pi.basis (fun i => (E i).basis)).reindex (Fintype.equivFin _)
  rw [show (fun i => (D i).basis) = (fun i => (E i).basis) from funext h]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.TripleProductBasisBounds
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def productBasisWeight (weight : ∀ i, Fin (d i) → ℕ)
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) : ℕ :=
  let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
  weight z.1 z.2

theorem productFinBasis_repr (x : ∀ i, L i) (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
    (pi D).basis.repr x k = (D z.1).basis.repr (x z.1) z.2 := by
  change (productFinBasis D).repr x k = _
  rw [productFinBasis, Basis.repr_reindex_apply, Pi.basis_repr]

theorem pi_layer_span (weight : ∀ i, Fin (d i) → ℕ)
    (hF : ∀ i n, (D i).filtration.layer n =
      Submodule.span ℚ ((D i).basis '' {k | n ≤ weight i k})) (n : ℕ) :
    (pi D).filtration.layer n =
      Submodule.span ℚ ((pi D).basis '' {k | n ≤ productBasisWeight weight k}) := by
  classical
  ext x
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer n ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  constructor
  · intro hx
    apply (pi D).basis.mem_span_image.mpr
    intro k hk
    have hcoeff : (pi D).basis.repr x k ≠ 0 := Finsupp.mem_support_iff.mp hk
    rw [productFinBasis_repr D] at hcoeff
    let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
    have hm := hx z.1
    rw [hF z.1 n] at hm
    exact (D z.1).basis.mem_span_image.mp hm (Finsupp.mem_support_iff.mpr hcoeff)
  · intro hx i
    rw [hF i n]
    apply (D i).basis.mem_span_image.mpr
    intro k hk
    let q := (Fintype.equivFin (Σ i, Fin (d i))) ⟨i, k⟩
    have hq : (Fintype.equivFin (Σ i, Fin (d i))).symm q = ⟨i, k⟩ :=
      Equiv.symm_apply_apply _ _
    have hrepr : (pi D).basis.repr x q = (D i).basis.repr (x i) k :=
      (productFinBasis_repr D x q).trans
        (congrArg (fun z : Σ i, Fin (d i) => (D z.1).basis.repr (x z.1) z.2) hq)
    have hcoeff : (pi D).basis.repr x q ≠ 0 := by
      rw [hrepr]
      exact Finsupp.mem_support_iff.mp hk
    have hw := (pi D).basis.mem_span_image.mp hx (Finsupp.mem_support_iff.mpr hcoeff)
    change n ≤ productBasisWeight weight q at hw
    have hweight : productBasisWeight weight q = weight i k :=
      congrArg (fun z : Σ i, Fin (d i) => weight z.1 z.2) hq
    exact hw.trans_eq hweight

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem triple_product_basis_logHeight (x : L × L × L) {p : ℝ}
    (hx : ∀ k, rationalLogHeight (D.basis.repr x.1 k) ≤ p ∧
      rationalLogHeight (D.basis.repr x.2.1 k) ≤ p ∧
      rationalLogHeight (D.basis.repr x.2.2 k) ≤ p)
    (k : Fin (Fintype.card (Σ _ : Fin 3, Fin d))) :
    rationalLogHeight ((pi (fun _ : Fin 3 => D)).basis.repr (tripleToPi x) k) ≤ p := by
  have h (j : Fin 3) (l : Fin d) :
      rationalLogHeight (D.basis.repr (tripleToPi x j) l) ≤ p := by
    fin_cases j
    · exact (hx l).1
    · exact (hx l).2.1
    · exact (hx l).2.2
  rw [productFinBasis_repr]
  exact h _ _

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealifiedBCHProductEquiv
noncomputable section
namespace OAI

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}

theorem realification_piRight_apply (x : ℝ ⊗[ℚ] (∀ i, L i)) (i : ι) :
    TensorProduct.piRight ℚ ℝ ℝ L x i = realificationLieHom (liePiEval i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

noncomputable def realBCHPiEquiv (F : ∀ i, NilpotentLieFiltration (L i) s) :
    (NilpotentLieFiltration.pi F).realification.Group ≃* (∀ i, (F i).realification.Group) where
  toFun g i := realificationMap (hnil := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot)
    (hM := (F i).lowerCentralSeries_eq_bot) (liePiEval i) g
  invFun g := ⟨(TensorProduct.piRight ℚ ℝ ℝ L).symm (fun i => (g i).coord)⟩
  left_inv g := by
    apply NilpotentLieBCHGroup.ext
    change (TensorProduct.piRight ℚ ℝ ℝ L).symm
      (fun i => realificationLieHom (liePiEval i) g.coord) = g.coord
    have h : (fun i => realificationLieHom (liePiEval i) g.coord) =
        TensorProduct.piRight ℚ ℝ ℝ L g.coord := funext (fun i => (realification_piRight_apply g.coord i).symm)
    rw [h, LinearEquiv.symm_apply_apply]
  right_inv g := by
    funext i
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom (liePiEval i)
      ((TensorProduct.piRight ℚ ℝ ℝ L).symm (fun i => (g i).coord)) = (g i).coord
    rw [← realification_piRight_apply, LinearEquiv.apply_symm_apply]
  map_mul' g h := by
    funext i
    exact (realificationMap (hnil := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot)
      (hM := (F i).lowerCentralSeries_eq_bot) (liePiEval i)).map_mul g h

theorem realBCHPiEquiv_mem_lattice (F : ∀ i, NilpotentLieFiltration (L i) s)
    (Γ : ∀ i, Subgroup (F i).Group) (g : (NilpotentLieFiltration.pi F).realification.Group) :
    g ∈ (piBCHSubgroup F Γ).map realificationHom ↔
      ∀ i, realBCHPiEquiv F g i ∈ (Γ i).map realificationHom := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨⟨x.coord i⟩, (mem_piBCHSubgroup F Γ x).mp hx i, rfl⟩
  · intro h
    choose x hx heq using h
    let y : (NilpotentLieFiltration.pi F).Group := ⟨fun i => (x i).coord⟩
    refine Subgroup.mem_map.mpr ⟨y, (mem_piBCHSubgroup F Γ y).mpr hx, ?_⟩
    apply (realBCHPiEquiv F).injective
    funext i
    exact heq i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeNilsequenceExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def conjugate (T : D.Niltest w) : D.Niltest w where
  orbit := T.orbit
  observable := fun x => star (T.observable x)
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le x := by simpa only [norm_star] using T.norm_le x
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← star_sub, norm_star] using T.lipschitz.dist_le_mul x y

@[simp] theorem eval_conjugate (T : D.Niltest w) (x : σ → ℤ) :
    T.conjugate.eval x = star (T.eval x) := rfl

@[simp] theorem conjugate_complexityLE (T : D.Niltest w) (p : ℝ) :
    T.conjugate.ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeNilsequenceExpansion (s N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  count : ℕ
  count_bound : (count : ℝ) ≤ Real.exp p
  L : Fin count → Type
  [lie : ∀ i, LieRing (L i)]
  [algebra : ∀ i, LieAlgebra ℚ (L i)]
  dim : Fin count → ℕ
  [topology : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
  [topologicalAdd : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [continuousSMul : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)]
  [hausdorff : ∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  model : ∀ i, RationalFilteredNilmanifold (L i) s (dim i)
  test : ∀ i, (model i).Niltest (fun _ : Unit => 1)
  complexity : ∀ i, (test i).ComplexityLE p
  coefficient : Fin count → ℂ
  cost : (∑ i, ‖coefficient i‖) ≤ Real.exp p
  eval : ∀ x, f x = ∑ i, coefficient i * (test i).evalCyclic N (fun _ => x)

attribute [local instance] NativeNilsequenceExpansion.lie NativeNilsequenceExpansion.algebra
  NativeNilsequenceExpansion.topology NativeNilsequenceExpansion.topologicalAdd
  NativeNilsequenceExpansion.continuousSMul NativeNilsequenceExpansion.hausdorff

namespace NativeNilsequenceExpansion

variable {s N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}

noncomputable def mono (E : NativeNilsequenceExpansion s N p f) (hpq : p ≤ q) :
    NativeNilsequenceExpansion s N q f :=
  { E with
    count_bound := E.count_bound.trans (Real.exp_le_exp.mpr hpq)
    complexity := fun i => (E.complexity i).mono hpq
    cost := E.cost.trans (Real.exp_le_exp.mpr hpq) }

noncomputable def conjugate (E : NativeNilsequenceExpansion s N p f) :
    NativeNilsequenceExpansion s N p (fun x => star (f x)) :=
  { E with
    test := fun i => (E.test i).conjugate
    complexity := E.complexity
    coefficient := fun i => star (E.coefficient i)
    cost := by simpa only [norm_star] using E.cost
    eval := by
      intro x
      have h := congrArg star (E.eval x)
      simpa only [star_sum, star_mul, mul_comm, RationalFilteredNilmanifold.Niltest.evalCyclic,
        RationalFilteredNilmanifold.Niltest.eval_conjugate] using h }

end NativeNilsequenceExpansion

structure NativeVectorEquivalence {J K : Type*} [Fintype J] [Fintype K]
    (s N : ℕ) [NeZero N] (p : ℝ) (chi : J → ZMod N → ℂ) (chi' : K → ZMod N → ℂ) : Prop where
  left_dimension : (Fintype.card J : ℝ) ≤ Real.exp p
  right_dimension : (Fintype.card K : ℝ) ≤ Real.exp p
  expansion : ∀ j k, Nonempty (NativeNilsequenceExpansion s N p
    (fun x => chi j x * star (chi' k x)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductComponentCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem productFinBasis_repr_component (x : ∀ i, L i) (a : ι) (k : Fin (d a)) :
    (D a).basis.repr (x a) k =
      (pi D).basis.repr x (Fintype.equivFin (Σ i, Fin (d i)) ⟨a, k⟩) := by
  symm
  exact (productFinBasis_repr D x _).trans
    (congrArg (fun z : Σ i, Fin (d i) => (D z.1).basis.repr (x z.1) z.2)
      (Equiv.symm_apply_apply _ _))

theorem product_componentMap_logHeight {H κ : Type*} [LieRing H] [LieAlgebra ℚ H]
    (b : Basis κ ℚ H) (φ : H →ₗ⁅ℚ⁆ (∀ i, L i)) {p : ℝ}
    (hφ : ∀ i j, rationalLogHeight ((pi D).basis.repr (φ (b j)) i) ≤ p) :
    ∀ a i j, rationalLogHeight ((D a).basis.repr (((liePiEval a).comp φ) (b j)) i) ≤ p := by
  intro a i j
  change rationalLogHeight ((D a).basis.repr ((φ (b j)) a) i) ≤ p
  rw [productFinBasis_repr_component D]
  exact hφ _ j

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealImageFactorCorrection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}
    (φ : L →ₗ⁅ℚ⁆ M) (U : LieSubalgebra ℚ L)

theorem realificationSubgroup_map :
    (realificationSubgroup (hnil := hL) U).map
      (realificationMap (hnil := hL) (hM := hM) φ) =
        realificationSubgroup (hnil := hM) (U.map φ) := by
  ext g
  change (∃ x, x.coord ∈ realificationLieSubalgebra U ∧
    realificationMap (hnil := hL) (hM := hM) φ x = g) ↔
      g.coord ∈ realificationLieSubalgebra (U.map φ)
  have hreal : (U.map φ).toSubmodule.baseChange ℝ =
      (U.toSubmodule.baseChange ℝ).map (φ.toLinearMap.baseChange ℝ) :=
    realification_map U.toSubmodule φ.toLinearMap
  change _ ↔ g.coord ∈ (U.map φ).toSubmodule.baseChange ℝ
  rw [hreal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.coord, hx, rfl⟩
  · rintro ⟨x, hx, hφx⟩
    exact ⟨⟨x⟩, hx, ext hφx⟩

theorem exists_real_prescribed_image_factors
    (E P R : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hL))
    (EF RF : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t
      (realification_lowerCentralSeries_eq_bot hM))
    (hP : P ∈ realificationSubgroup (hnil := hL) U)
    (hleft : ((realificationMap (hnil := hL) (hM := hM) φ E)⁻¹ * EF) ∈
      realificationSubgroup (hnil := hM) (U.map φ))
    (hright : (RF * (realificationMap (hnil := hL) (hM := hM) φ R)⁻¹) ∈
      realificationSubgroup (hnil := hM) (U.map φ)) :
    ∃ A D : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hL),
      A ∈ realificationSubgroup (hnil := hL) U ∧
      D ∈ realificationSubgroup (hnil := hL) U ∧
      (E * A) * (A⁻¹ * P * D⁻¹) * (D * R) = E * P * R ∧
      A⁻¹ * P * D⁻¹ ∈ realificationSubgroup (hnil := hL) U ∧
      realificationMap (hnil := hL) (hM := hM) φ (E * A) = EF ∧
      realificationMap (hnil := hL) (hM := hM) φ (D * R) = RF := by
  rw [← realificationSubgroup_map (hL := hL) (hM := hM) φ U] at hleft hright
  obtain ⟨A, hA, hAE⟩ := hleft
  obtain ⟨D, hD, hDR⟩ := hright
  refine ⟨A, D, hA, hD, by group, ?_, ?_, ?_⟩
  · exact (realificationSubgroup U).mul_mem
      ((realificationSubgroup U).mul_mem ((realificationSubgroup U).inv_mem hA) hP)
      ((realificationSubgroup U).inv_mem hD)
  · rw [map_mul, hAE, mul_inv_cancel_left]
  · rw [map_mul, hDR, inv_mul_cancel_right]

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.LieKernelRealificationMark
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem mem_realificationLieKernel_iff (φ : L →ₗ⁅ℚ⁆ M) (x : ℝ ⊗[ℚ] L) :
    x ∈ (LinearMap.ker φ.toLinearMap).baseChange ℝ ↔ realificationLieHom φ x = 0 := by
  rw [real_baseChange_ker]
  rfl

theorem realificationLieSubalgebra_ker (φ : L →ₗ⁅ℚ⁆ M) :
    realificationLieSubalgebra φ.ker.toLieSubalgebra =
      (realificationLieHom φ).ker.toLieSubalgebra := by
  ext x
  change x ∈ (LinearMap.ker φ.toLinearMap).baseChange ℝ ↔ realificationLieHom φ x = 0
  exact mem_realificationLieKernel_iff φ x

namespace NilpotentLieBCHGroup

variable {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

theorem coord_mem_realificationKernel_iff (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    g.coord ∈ (LinearMap.ker φ.toLinearMap).baseChange ℝ ↔
      realificationMap (hnil := hnil) (hM := hM) φ g = 1 := by
  rw [mem_realificationLieKernel_iff]
  constructor
  · intro h
    exact ext h
  · intro h
    exact congrArg coord h

theorem mem_realificationSubgroup_ker_iff (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    g ∈ realificationSubgroup (hnil := hnil) φ.ker.toLieSubalgebra ↔
      realificationMap (hnil := hnil) (hM := hM) φ g = 1 := by
  change g.coord ∈ (LinearMap.ker φ.toLinearMap).baseChange ℝ ↔ _
  exact coord_mem_realificationKernel_iff φ g

theorem realificationSubgroup_ker (φ : L →ₗ⁅ℚ⁆ M) :
    realificationSubgroup (hnil := hnil) φ.ker.toLieSubalgebra =
      (realificationMap (hnil := hnil) (hM := hM) φ).ker := by
  ext g
  exact mem_realificationSubgroup_ker_iff φ g

theorem exists_realificationKernel_lift (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (hg : realificationMap (hnil := hnil) (hM := hM) φ g = 1) :
    ∃ x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] φ.ker.toLieSubalgebra) s
        (realification_lowerCentralSeries_eq_bot
          (lie_subalgebra_lowerCentralSeries_eq_bot hnil φ.ker.toLieSubalgebra)),
      realificationMap
        (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil φ.ker.toLieSubalgebra)
        (hM := hnil) φ.ker.toLieSubalgebra.incl x = g := by
  have hm := (mem_realificationSubgroup_ker_iff φ g).mpr hg
  rw [← realificationMap_incl_range] at hm
  exact hm

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealifiedDilationMultidegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

theorem scaledPairLayer_eq_inf (P Q : Submodule ℚ L) (q : ℚ) :
    scaledPairLayer P Q q = P.comap (LinearMap.fst ℚ L L) ⊓
      (P.comap (LinearMap.snd ℚ L L) ⊓ Q.comap (scaledPairDifference q)) := by
  ext x
  rfl

theorem realPairEquiv_mem_scaledPairLayer (P Q : Submodule ℚ L) (q : ℚ)
    (x : ℝ ⊗[ℚ] (L × L)) :
    realPairEquiv x ∈ scaledPairLayer ((P.baseChange ℝ).restrictScalars ℚ)
        ((Q.baseChange ℝ).restrictScalars ℚ) q ↔
      x ∈ (scaledPairLayer P Q q).baseChange ℝ := by
  change ((realPairEquiv x).1 ∈ P.baseChange ℝ ∧
    (realPairEquiv x).2 ∈ P.baseChange ℝ ∧
    scaledPairDifference q (realPairEquiv x) ∈ Q.baseChange ℝ) ↔ _
  rw [realPairEquiv_difference, realPairEquiv_first, realPairEquiv_second]
  simp only [scaledPairLayer_eq_inf, realification_inf, realification_comap,
    Submodule.mem_inf, Submodule.mem_comap]

noncomputable def realifiedScaledPairLayerEquiv (P Q : Submodule ℚ L) (q : ℚ) :
    ((scaledPairLayer P Q q).baseChange ℝ) ≃ₗ[ℚ]
      scaledPairLayer ((P.baseChange ℝ).restrictScalars ℚ)
        ((Q.baseChange ℝ).restrictScalars ℚ) q where
  toFun x := ⟨realPairEquiv x.val, (realPairEquiv_mem_scaledPairLayer P Q q x.val).mpr x.property⟩
  invFun x := ⟨realPairEquiv.symm x.val, (realPairEquiv_mem_scaledPairLayer P Q q _).mp (by
    simpa only [LinearEquiv.apply_symm_apply] using x.property)⟩
  left_inv x := Subtype.ext (realPairEquiv.symm_apply_apply x.val)
  right_inv x := Subtype.ext (realPairEquiv.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (realPairEquiv.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((realPairEquiv.restrictScalars ℚ).map_smul r x.val)

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realPairEquiv_mem_dilationPairLayer (q : ℚ) (n : ℕ)
    (x : ℝ ⊗[ℚ] (L × L)) :
    realPairEquiv x ∈ F.realification.dilationPairLayer q n ↔
      x ∈ (F.dilationPairLayer q n).baseChange ℝ :=
  realPairEquiv_mem_scaledPairLayer (F.layer n) (F.layer (n + 1)) (q ^ n) x

noncomputable def realifiedDilationPairLayerEquiv (q : ℚ) (n : ℕ) :
    ((F.dilationPairLayer q n).baseChange ℝ) ≃ₗ[ℚ]
      F.realification.dilationPairLayer q n :=
  realifiedScaledPairLayerEquiv (F.layer n) (F.layer (n + 1)) (q ^ n)

noncomputable def realifiedDilationPairEquiv (q : ℚ) :
    (ℝ ⊗[ℚ] F.dilationPairSubalgebra q) ≃ₗ[ℚ]
      F.realification.dilationPairSubalgebra q :=
  ((realificationSubmoduleEquiv (F.dilationPairLayer q 1)).restrictScalars ℚ).trans
    (F.realifiedDilationPairLayerEquiv q 1)

theorem realifiedDilationPairEquiv_coe (q : ℚ)
    (x : ℝ ⊗[ℚ] F.dilationPairSubalgebra q) :
    (F.realifiedDilationPairEquiv q x : (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) =
      realPairEquiv (realificationLieHom (F.dilationPairSubalgebra q).incl x) := rfl

theorem realifiedDilationPairEquiv_mem_layer (q : ℚ) (n : ℕ)
    (x : ℝ ⊗[ℚ] F.dilationPairSubalgebra q) :
    x ∈ (F.dilationPairFiltration q).realification.layer n ↔
      F.realifiedDilationPairEquiv q x ∈ (F.realification.dilationPairFiltration q).layer n := by
  change x ∈ ((F.dilationPairLayer q n).comap
    (F.dilationPairSubalgebra q).incl.toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  change realificationLieHom (F.dilationPairSubalgebra q).incl x ∈
    (F.dilationPairLayer q n).baseChange ℝ ↔
      (F.realifiedDilationPairEquiv q x : (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) ∈
        F.realification.dilationPairLayer q n
  rw [F.realifiedDilationPairEquiv_coe, F.realPairEquiv_mem_dilationPairLayer]

theorem realifiedDilationPairEquiv_symm_mem_layer (q : ℚ) (n : ℕ)
    (x : F.realification.dilationPairSubalgebra q) :
    (F.realifiedDilationPairEquiv q).symm x ∈ (F.dilationPairFiltration q).realification.layer n ↔
      x ∈ (F.realification.dilationPairFiltration q).layer n := by
  rw [F.realifiedDilationPairEquiv_mem_layer, LinearEquiv.apply_symm_apply]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem strictUpperLayer_realification (a : σ → ℕ) :
    (F.realification.strictUpperLayer a).toSubmodule =
      ((F.strictUpperLayer a).toSubmodule.baseChange ℝ).restrictScalars ℚ := by
  simp only [strictUpperLayer, LieSubmodule.iSup_toSubmodule,
    real_baseChange_iSup, real_restrictScalars_iSup]
  rfl

theorem realPairEquiv_mem_dilationPairLayer (q : ℚ) (a : σ → ℕ)
    (x : ℝ ⊗[ℚ] (L × L)) :
    realPairEquiv x ∈ F.realification.dilationPairLayer q a ↔
      x ∈ (F.dilationPairLayer q a).baseChange ℝ := by
  change realPairEquiv x ∈ scaledPairLayer (F.realification.layer a)
    (F.realification.strictUpperLayer a).toSubmodule (q ^ ∑ i, a i) ↔ _
  rw [F.strictUpperLayer_realification]
  exact realPairEquiv_mem_scaledPairLayer (F.layer a) (F.strictUpperLayer a).toSubmodule _ x

theorem realifiedDilationPairEquiv_mem_multidegree (q : ℚ) (a : σ → ℕ)
    (x : ℝ ⊗[ℚ] F.ordinary.dilationPairSubalgebra q) :
    x ∈ (F.dilationPairMultidegree q).realification.layer a ↔
      F.ordinary.realifiedDilationPairEquiv q x ∈ (F.realification.dilationPairMultidegree q).layer a := by
  change x ∈ ((F.dilationPairLayer q a).comap
    (F.ordinary.dilationPairSubalgebra q).incl.toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  change realificationLieHom (F.ordinary.dilationPairSubalgebra q).incl x ∈
    (F.dilationPairLayer q a).baseChange ℝ ↔
      (F.ordinary.realifiedDilationPairEquiv q x : (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) ∈
        F.realification.dilationPairLayer q a
  rw [F.ordinary.realifiedDilationPairEquiv_coe, F.realPairEquiv_mem_dilationPairLayer]

theorem realifiedDilationPairEquiv_symm_mem_multidegree (q : ℚ) (a : σ → ℕ)
    (x : F.ordinary.realification.dilationPairSubalgebra q) :
    (F.ordinary.realifiedDilationPairEquiv q).symm x ∈
        (F.dilationPairMultidegree q).realification.layer a ↔
      x ∈ (F.realification.dilationPairMultidegree q).layer a := by
  rw [F.realifiedDilationPairEquiv_mem_multidegree, LinearEquiv.apply_symm_apply]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SupportedQuotientLatticeFaithful
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem mem_realification_integral_lattice_iff (b : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (N : ℕ)
    (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    g ∈ Γ.map realificationHom ↔
      ∃ z : ι → ℤ, ∀ i, (b.baseChange ℝ).repr g.coord i = (N : ℝ) * (z i : ℝ) := by
  constructor
  · intro hg
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
    have hc := (bchSubgroupCoordinates_repr b Γ a).mpr ha
    rw [hgrid] at hc
    obtain ⟨z, hz⟩ := hc
    refine ⟨z, fun i => ?_⟩
    rw [← Basis.equivFun_apply, realificationHom_coordinates]
    have hi := congrFun hz i
    change b.repr a.coord i = (N : ℚ) * (z i : ℚ) at hi
    change (b.repr a.coord i : ℝ) = _
    rw [hi]
    push_cast
    rfl
  · rintro ⟨z, hz⟩
    let a : NilpotentLieBCHGroup L s hnil :=
      ⟨b.equivFun.symm (fun i => (N : ℚ) * (z i : ℚ))⟩
    have ha : a ∈ Γ := by
      apply (bchSubgroupCoordinates_repr b Γ a).mp
      rw [hgrid]
      change b.equivFun (b.equivFun.symm _) ∈ scaledIntegerGrid N
      rw [LinearEquiv.apply_symm_apply]
      exact ⟨z, rfl⟩
    refine Subgroup.mem_map.mpr ⟨a, ha, ?_⟩
    apply NilpotentLieBCHGroup.ext
    apply (b.baseChange ℝ).equivFun.injective
    rw [realificationHom_coordinates]
    funext i
    change (b.equivFun (b.equivFun.symm _) i : ℝ) = _
    rw [LinearEquiv.apply_symm_apply]
    push_cast
    exact (hz i).symm

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t u : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
  (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
  (S : Set ι) [DecidablePred (· ∈ S)]
  (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))

include hspan in
theorem realQuotientStep_integral_coordinates (Γ : Subgroup F.Group) (N : ℕ)
    (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N)
    (g : F.realification.Group)
    (hg : F.realQuotientStepHom I hI g ∈
      (Γ.map (F.quotientStepHom I hI)).map realificationHom) :
    ∃ z : {i // i ∉ S} → ℤ, ∀ i : {i // i ∉ S},
      (b.baseChange ℝ).repr g.coord i = (N : ℝ) * (z i : ℝ) := by
  let bq : Basis {i // i ∉ S} ℚ (L ⧸ I) := supportedQuotientBasis b I.toSubmodule S hspan
  have hq : bchSubgroupCoordinates bq (Γ.map (F.quotientStepHom I hI)) = scaledIntegerGrid N :=
    F.quotientStep_exact_grid_supported b I hI S hspan Γ N hgrid
  obtain ⟨z, hz⟩ := (mem_realification_integral_lattice_iff (L := L ⧸ I)
    (hnil := (F.quotientLie I hI).lowerCentralSeries_eq_bot) bq
    (Γ.map (F.quotientStepHom I hI)) N hq (F.realQuotientStepHom I hI g)).mp hg
  refine ⟨z, fun i => ?_⟩
  have hi := hz i
  change ((supportedQuotientBasis b I.toSubmodule S hspan).baseChange ℝ).repr
    (I.toSubmodule.mkQ.baseChange ℝ g.coord) i = _ at hi
  rwa [realSupportedQuotientBasis_repr_mk] at hi

theorem realQuotientStep_lattice_le (Γ : Subgroup F.Group) :
    Γ.map realificationHom ≤
      ((Γ.map (F.quotientStepHom I hI)).map realificationHom).comap
        (F.realQuotientStepHom I hI) := by
  rw [F.realQuotientStepHom_lattice]
  exact Subgroup.le_comap_map (F.realQuotientStepHom I hI) (Γ.map realificationHom)

noncomputable def realQuotientCosetMap (Γ : Subgroup F.Group) :
    (F.realification.Group ⧸ Γ.map realificationHom) →
      ((F.quotientLie I hI).realification.Group ⧸
        (Γ.map (F.quotientStepHom I hI)).map realificationHom) :=
  cosetMap _ _ (F.realQuotientStepHom I hI) (F.realQuotientStep_lattice_le I hI Γ)

include hspan in
theorem realQuotientPair_lattice_detect
    (J : LieIdeal ℚ L) (hJ : F.layer (u + 1) ≤ J.toSubmodule)
    (T : Set ι) [DecidablePred (· ∈ T)]
    (hspanT : J.toSubmodule = Submodule.span ℚ (b '' T))
    (hcover : ∀ i : ι, i ∉ S ∨ i ∉ T)
    (Γ : Subgroup F.Group) (N : ℕ)
    (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N)
    (g : F.realification.Group)
    (hgI : F.realQuotientStepHom I hI g ∈
      (Γ.map (F.quotientStepHom I hI)).map realificationHom)
    (hgJ : F.realQuotientStepHom J hJ g ∈
      (Γ.map (F.quotientStepHom J hJ)).map realificationHom) :
    g ∈ Γ.map realificationHom := by
  classical
  obtain ⟨zI, hzI⟩ := F.realQuotientStep_integral_coordinates b I hI S hspan Γ N hgrid g hgI
  obtain ⟨zJ, hzJ⟩ := F.realQuotientStep_integral_coordinates b J hJ T hspanT Γ N hgrid g hgJ
  apply (mem_realification_integral_lattice_iff b Γ N hgrid g).mpr
  let z : ι → ℤ := fun i => if hi : i ∉ S then zI ⟨i, hi⟩
    else zJ ⟨i, (hcover i).resolve_left hi⟩
  refine ⟨z, fun i => ?_⟩
  by_cases hi : i ∉ S
  · simpa only [z, dite_eq_left hi] using hzI ⟨i, hi⟩
  · simpa only [z, dite_eq_right hi] using hzJ ⟨i, (hcover i).resolve_left hi⟩

include hspan in
theorem realQuotientCosetPair_injective
    (J : LieIdeal ℚ L) (hJ : F.layer (u + 1) ≤ J.toSubmodule)
    (T : Set ι) [DecidablePred (· ∈ T)]
    (hspanT : J.toSubmodule = Submodule.span ℚ (b '' T))
    (hcover : ∀ i : ι, i ∉ S ∨ i ∉ T)
    (Γ : Subgroup F.Group) (N : ℕ)
    (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N) :
    Function.Injective (fun x =>
      (F.realQuotientCosetMap I hI Γ x, F.realQuotientCosetMap J hJ Γ x)) :=
  cosetPairMap_injective _ _ _ _ _ _ _
    (F.realQuotientPair_lattice_detect b I hI S hspan J hJ T hspanT hcover Γ N hgrid)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealPositivePolynomialEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialAlgebra : LieSubalgebra ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | F.Adapted p ∧ coefficients p 0 = 0}
  zero_mem' := by constructor <;> simp [Adapted]
  add_mem' hp hq := ⟨F.adaptedSubmodule.add_mem hp.1 hq.1, by simp [hp.2, hq.2]⟩
  smul_mem' c p hp := ⟨F.adaptedSubmodule.smul_mem c hp.1, by simp [hp.2]⟩
  lie_mem' hp hq := by
    refine ⟨F.lie_mem_adaptedSubmodule hp.1 hq.1, ?_⟩
    rw [← eval_zero_eq_coefficient]
    change evalLie (fun _ : σ => (0 : ℚ)) ⁅_, _⁆ = 0
    rw [LieHom.map_lie]
    simp only [evalLie_apply, eval_zero_eq_coefficient, hp.2, zero_lie]

@[simp] theorem mem_positivePolynomialAlgebra (p : VectorPolynomial σ ℚ L) :
    p ∈ F.positivePolynomialAlgebra ↔ F.Adapted p ∧ coefficients p 0 = 0 := Iff.rfl

theorem positivePolynomial_coefficient_mem (p : F.positivePolynomialAlgebra) (a : σ →₀ ℕ) :
    coefficients p.val a ∈ F.layer (fun i => a i) := p.property.1 a

@[simp] theorem positivePolynomial_constant (p : F.positivePolynomialAlgebra) :
    coefficients p.val 0 = 0 := p.property.2

theorem positivePolynomial_support (p : F.positivePolynomialAlgebra) :
    p.val ∈ coefficientSupport {a : σ →₀ ℕ | a ≠ 0 ∧ (fun i => a i) ≤ bound} := by
  intro a ha
  by_cases hz : a = 0
  · subst a
    exact p.property.2
  · have hb : ¬(fun i => a i) ≤ bound := fun hb => ha ⟨hz, hb⟩
    simpa only [F.terminal _ hb, Submodule.mem_bot] using p.property.1 a

noncomputable def positivePolynomialEvaluation : F.positivePolynomialAlgebra →ₗ⁅ℚ⁆ L :=
  (evalLie (fun _ : σ => (1 : ℚ))).comp F.positivePolynomialAlgebra.incl

theorem positivePolynomialEvaluation_apply (p : F.positivePolynomialAlgebra) :
    F.positivePolynomialEvaluation p = eval (fun _ : σ => (1 : ℚ)) p.val := rfl

theorem positivePolynomial_lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ F.positivePolynomialAlgebra F.positivePolynomialAlgebra s = ⊥ :=
  lie_subalgebra_lowerCentralSeries_eq_bot
    (VectorPolynomial.lowerCentralSeries_eq_bot F.ordinary.lowerCentralSeries_eq_bot)
    F.positivePolynomialAlgebra

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialComponent (a : σ →₀ ℕ) :
    F.positivePolynomialAlgebra →ₗ[ℚ] F.positivePolynomialAlgebra where
  toFun p := ⟨monomial a (coefficients p.val a),
    F.monomial_mem_adaptedSubmodule a (p.property.1 a), by
      classical
      by_cases ha : a = 0
      · subst a
        simp only [coefficients_monomial, Finsupp.single_eq_same, F.positivePolynomial_constant]
      · simp [ha]⟩
  map_add' p q := by
    apply Subtype.ext
    change monomial a (coefficients (p.val + q.val) a) =
      monomial a (coefficients p.val a) + monomial a (coefficients q.val a)
    simp [monomial, TensorProduct.tmul_add]
  map_smul' c p := by
    apply Subtype.ext
    change monomial a (coefficients (c • p.val) a) = c • monomial a (coefficients p.val a)
    simp [monomial]

theorem positivePolynomialComponent_coe (a : σ →₀ ℕ) (p : F.positivePolynomialAlgebra) :
    (F.positivePolynomialComponent a p).val = monomial a (coefficients p.val a) := rfl

theorem sum_positivePolynomialComponent (p : F.positivePolynomialAlgebra) :
    ∑ a ∈ (coefficients p.val).support, F.positivePolynomialComponent a p = p := by
  classical
  apply Subtype.ext
  change F.positivePolynomialAlgebra.incl
    (∑ a ∈ (coefficients p.val).support, F.positivePolynomialComponent a p) = p.val
  rw [map_sum]
  exact sum_monomial_coefficients p.val

theorem positivePolynomialComponent_support (a : σ →₀ ℕ) (p : F.positivePolynomialAlgebra) :
    (F.positivePolynomialComponent a p).val ∈ coefficientSupport ({a} : Set (σ →₀ ℕ)) :=
  monomial_mem_coefficientSupport (Set.mem_singleton a) _

theorem positivePolynomialEvaluation_component (a : σ →₀ ℕ) (p : F.positivePolynomialAlgebra) :
    F.positivePolynomialEvaluation (F.positivePolynomialComponent a p) = coefficients p.val a := by
  change eval (fun _ : σ => (1 : ℚ)) (monomial a (coefficients p.val a)) = _
  simp [eval_monomial, Finsupp.prod]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialDegreeLayer (n : ℕ) :
    Submodule ℚ F.positivePolynomialAlgebra :=
  (coefficientSupport {a : σ →₀ ℕ | n ≤ ∑ i, a i}).comap
    F.positivePolynomialAlgebra.incl.toLinearMap

theorem positivePolynomialDegreeLayer_antitone : Antitone F.positivePolynomialDegreeLayer := by
  intro n m hnm p hp a ha
  exact hp a (fun hm => ha (hnm.trans hm))

theorem positivePolynomialDegreeLayer_one : F.positivePolynomialDegreeLayer 1 = ⊤ := by
  classical
  apply top_unique
  intro p _ a ha
  change ¬1 ≤ ∑ i, a i at ha
  have hs : (∑ i, a i) = 0 := by omega
  have hz : a = 0 := by
    ext i
    have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    simpa only [hs, Nat.le_zero_eq, Finsupp.zero_apply] using hi
  subst a
  exact p.property.2

theorem positivePolynomialDegreeLayer_lie {n m : ℕ} {p q : F.positivePolynomialAlgebra}
    (hp : p ∈ F.positivePolynomialDegreeLayer n) (hq : q ∈ F.positivePolynomialDegreeLayer m) :
    ⁅p, q⁆ ∈ F.positivePolynomialDegreeLayer (n + m) := by
  change ⁅p.val, q.val⁆ ∈ coefficientSupport _
  apply coefficientSupport_lie (S := {a : σ →₀ ℕ | n ≤ ∑ i, a i})
    (T := {a : σ →₀ ℕ | m ≤ ∑ i, a i}) _ hp hq
  intro a ha b hb
  change n + m ≤ ∑ i, (a + b) i
  simpa only [Finsupp.add_apply, Finset.sum_add_distrib] using add_le_add ha hb

theorem positivePolynomialDegreeLayer_terminal :
    F.positivePolynomialDegreeLayer ((∑ i, bound i) + 1) = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply Subtype.ext
  apply coefficients.injective
  ext a
  change coefficients p.val a = 0
  by_cases ha : (fun i => a i) ≤ bound
  · apply hp a
    have hsum : (∑ i, a i) ≤ ∑ i, bound i := Finset.sum_le_sum (fun i _ => ha i)
    change ¬(∑ i, bound i) + 1 ≤ ∑ i, a i
    omega
  · simpa only [F.terminal _ ha, Submodule.mem_bot] using p.property.1 a

noncomputable def positivePolynomialDegreeFiltration :
    NilpotentLieFiltration F.positivePolynomialAlgebra (∑ i, bound i) where
  layer := F.positivePolynomialDegreeLayer
  antitone := F.positivePolynomialDegreeLayer_antitone
  one_eq_top := F.positivePolynomialDegreeLayer_one
  lie_mem := F.positivePolynomialDegreeLayer_lie
  terminal := F.positivePolynomialDegreeLayer_terminal

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ}

abbrev BoxedDegreeIndex (bound : σ → ℕ) := ∀ i, Fin (bound i + 1)

noncomputable def boxedDegreeMonomial (a : BoxedDegreeIndex bound) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

@[simp] theorem boxedDegreeMonomial_apply (a : BoxedDegreeIndex bound) (i : σ) :
    boxedDegreeMonomial a i = (a i).val := by
  classical
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => (a i).val)) i

variable (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialCoordinates :
    F.positivePolynomialAlgebra →ₗ[ℚ] (BoxedDegreeIndex bound → L) where
  toFun p a := coefficients p.val (boxedDegreeMonomial a)
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; simp

theorem positivePolynomialCoordinates_injective : Function.Injective F.positivePolynomialCoordinates := by
  classical
  intro p q hpq
  apply Subtype.ext
  apply coefficients.injective
  ext a
  by_cases ha : (fun i => a i) ≤ bound
  · let b : BoxedDegreeIndex bound := fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩
    have hb : boxedDegreeMonomial b = a := by ext i; simp [b]
    have h := congrFun hpq b
    change coefficients p.val (boxedDegreeMonomial b) = coefficients q.val (boxedDegreeMonomial b) at h
    simpa only [hb] using h
  · have hp : coefficients p.val a = 0 := by
      simpa only [F.terminal _ ha, Submodule.mem_bot] using p.property.1 a
    have hq : coefficients q.val a = 0 := by
      simpa only [F.terminal _ ha, Submodule.mem_bot] using q.property.1 a
    rw [hp, hq]

instance positivePolynomialFiniteDimensional [FiniteDimensional ℚ L] :
    FiniteDimensional ℚ F.positivePolynomialAlgebra :=
  FiniteDimensional.of_injective F.positivePolynomialCoordinates F.positivePolynomialCoordinates_injective

theorem positivePolynomial_finrank_le [FiniteDimensional ℚ L] :
    finrank ℚ F.positivePolynomialAlgebra ≤ (∏ i, (bound i + 1)) * finrank ℚ L := by
  classical
  calc
    _ ≤ finrank ℚ (BoxedDegreeIndex bound → L) :=
      LinearMap.finrank_le_finrank_of_injective F.positivePolynomialCoordinates_injective
    _ = ∑ _ : BoxedDegreeIndex bound, finrank ℚ L := Module.finrank_pi_fintype ℚ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_pi, Fintype.card_fin, Nat.cast_id]

theorem positivePolynomial_finrank_le_total [FiniteDimensional ℚ L] :
    finrank ℚ F.positivePolynomialAlgebra ≤ 2 ^ (∑ i, bound i) * finrank ℚ L := by
  classical
  have h : (∏ i, (bound i + 1)) ≤ 2 ^ (∑ i, bound i) := by
    calc
      _ ≤ ∏ i, 2 ^ bound i := Finset.prod_le_prod (fun i _ => Nat.succ_le_of_lt (Nat.lt_two_pow_self))
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  exact F.positivePolynomial_finrank_le.trans (Nat.mul_le_mul_right _ h)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def realPositivePolynomialMap :
    (ℝ ⊗[ℚ] F.positivePolynomialAlgebra) →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  VectorPolynomial.realificationLieEquiv.toLieHom.comp
    (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) F.positivePolynomialAlgebra.incl)

theorem realPositivePolynomialMap_coefficient_tmul
    (r : ℝ) (p : F.positivePolynomialAlgebra) (a : σ →₀ ℕ) :
    coefficients (F.realPositivePolynomialMap (r ⊗ₜ[ℚ] p)) a = r ⊗ₜ[ℚ] coefficients p.val a := by
  change coefficients (VectorPolynomial.realificationLieEquiv (r ⊗ₜ[ℚ] p.val)) a = _
  exact coefficients_realificationLieEquiv_tmul r p.val a

theorem realPositivePolynomialMap_adapted (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    F.realification.Adapted (F.realPositivePolynomialMap x) := by
  intro a
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    rw [F.realPositivePolynomialMap_coefficient_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem r (p.property.1 a)
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ hx hy

theorem realPositivePolynomialMap_constant (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    coefficients (F.realPositivePolynomialMap x) 0 = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    rw [F.realPositivePolynomialMap_coefficient_tmul, p.property.2, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]

noncomputable def realPositivePolynomialTensor :
    (ℝ ⊗[ℚ] F.positivePolynomialAlgebra) →ₗ⁅ℚ⁆ F.realification.positivePolynomialAlgebra where
  toLinearMap := F.realPositivePolynomialMap.toLinearMap.codRestrict
    F.realification.positivePolynomialAlgebra.toSubmodule
    (fun x => ⟨F.realPositivePolynomialMap_adapted x, F.realPositivePolynomialMap_constant x⟩)
  map_lie' {x y} := by
    apply Subtype.ext
    exact F.realPositivePolynomialMap.map_lie x y

theorem realPositivePolynomialTensor_coe (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    (F.realPositivePolynomialTensor x).val = F.realPositivePolynomialMap x := rfl

theorem realPositivePolynomialTensor_injective : Function.Injective F.realPositivePolynomialTensor := by
  intro x y h
  apply realification_subtype_injective F.positivePolynomialAlgebra.toSubmodule
  apply VectorPolynomial.realificationLieEquiv.injective
  exact congrArg Subtype.val h

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialMultidegreeLayer (a : σ → ℕ) :
    Submodule ℚ F.positivePolynomialAlgebra :=
  (coefficientSupport {b : σ →₀ ℕ | a ≤ fun i => b i}).comap
    F.positivePolynomialAlgebra.incl.toLinearMap

theorem positivePolynomialMultidegreeLayer_antitone :
    Antitone F.positivePolynomialMultidegreeLayer := by
  intro a b hab p hp c hc
  exact hp c (fun hbc => hc (hab.trans hbc))

theorem positivePolynomialMultidegreeLayer_zero : F.positivePolynomialMultidegreeLayer 0 = ⊤ := by
  apply top_unique
  intro p _ a ha
  exact False.elim (ha (fun i => Nat.zero_le (a i)))

theorem positivePolynomialMultidegreeLayer_lie {a b : σ → ℕ} {p q : F.positivePolynomialAlgebra}
    (hp : p ∈ F.positivePolynomialMultidegreeLayer a)
    (hq : q ∈ F.positivePolynomialMultidegreeLayer b) :
    ⁅p, q⁆ ∈ F.positivePolynomialMultidegreeLayer (a + b) := by
  change ⁅p.val, q.val⁆ ∈ coefficientSupport _
  apply coefficientSupport_lie (S := {c : σ →₀ ℕ | a ≤ fun i => c i})
    (T := {c : σ →₀ ℕ | b ≤ fun i => c i}) _ hp hq
  intro c hc d hd i
  exact add_le_add (hc i) (hd i)

theorem positivePolynomialMultidegreeLayer_terminal (a : σ → ℕ) (ha : ¬a ≤ bound) :
    F.positivePolynomialMultidegreeLayer a = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply Subtype.ext
  apply coefficients.injective
  ext b
  change coefficients p.val b = 0
  by_cases hab : a ≤ fun i => b i
  · have hb : ¬(fun i => b i) ≤ bound := fun hb => ha (hab.trans hb)
    simpa only [F.terminal _ hb, Submodule.mem_bot] using p.property.1 b
  · exact hp b hab

theorem positivePolynomialComponent_mem_layer (a : σ →₀ ℕ) (p : F.positivePolynomialAlgebra) :
    F.positivePolynomialComponent a p ∈ F.positivePolynomialMultidegreeLayer (fun i => a i) := by
  change monomial a (coefficients p.val a) ∈
    coefficientSupport {b : σ →₀ ℕ | (fun i => a i) ≤ fun i => b i}
  apply monomial_mem_coefficientSupport
  exact fun i => le_rfl

theorem positivePolynomialDegreeLayer_eq (n : ℕ) :
    F.positivePolynomialDegreeLayer n =
      ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), F.positivePolynomialMultidegreeLayer a := by
  classical
  apply le_antisymm
  · intro p hp
    rw [← F.sum_positivePolynomialComponent p]
    apply Submodule.sum_mem
    intro a ha
    have hn : n ≤ ∑ i, a i := by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp ha) (hp a hn)
    have hle : F.positivePolynomialMultidegreeLayer (fun i => a i) ≤
        ⨆ (b : σ → ℕ) (_hb : n ≤ ∑ i, b i), F.positivePolynomialMultidegreeLayer b :=
      le_iSup_of_le (fun i => a i) (le_iSup_of_le hn le_rfl)
    exact hle (F.positivePolynomialComponent_mem_layer a p)
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha p hp b hb
    apply hp b
    intro hab
    exact hb (ha.trans (Finset.sum_le_sum (fun i _ => hab i)))

noncomputable def positivePolynomialMultidegree :
    MultidegreeLieFiltration σ F.positivePolynomialAlgebra (∑ i, bound i) bound where
  ordinary := F.positivePolynomialDegreeFiltration
  layer := F.positivePolynomialMultidegreeLayer
  antitone := F.positivePolynomialMultidegreeLayer_antitone
  zero_eq_top := F.positivePolynomialMultidegreeLayer_zero
  lie_mem := F.positivePolynomialMultidegreeLayer_lie
  terminal := F.positivePolynomialMultidegreeLayer_terminal
  degree_eq := F.positivePolynomialDegreeLayer_eq

theorem positivePolynomialEvaluation_mem_layer (a : σ → ℕ)
    {p : F.positivePolynomialAlgebra} (hp : p ∈ (F.positivePolynomialMultidegree).layer a) :
    F.positivePolynomialEvaluation p ∈ F.layer a := by
  classical
  rw [F.positivePolynomialEvaluation_apply, ← sum_monomial_coefficients p.val]
  simp only [Finsupp.sum, map_sum, eval_monomial, one_pow, Finsupp.prod,
    Finset.prod_const_one, one_smul]
  apply (F.layer a).sum_mem
  intro b _
  by_cases hab : a ≤ fun i => b i
  · exact F.antitone hab (p.property.1 b)
  · have hz : coefficients p.val b = 0 := hp b hab
    rw [hz]
    exact Submodule.zero_mem _

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {bound : σ → ℕ}

theorem boxedDegreeMonomial_injective : Function.Injective (@boxedDegreeMonomial σ _ bound) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [boxedDegreeMonomial_apply] using congrArg (fun c : σ →₀ ℕ => c i) h

theorem boxedDegreeMonomial_le (a : BoxedDegreeIndex bound) :
    (fun i => boxedDegreeMonomial a i) ≤ bound := by
  intro i
  change boxedDegreeMonomial a i ≤ bound i
  rw [boxedDegreeMonomial_apply]
  exact Nat.le_of_lt_succ (a i).isLt

theorem exists_boxedDegreeMonomial (a : σ →₀ ℕ) (ha : (fun i => a i) ≤ bound) :
    ∃ b : BoxedDegreeIndex bound, boxedDegreeMonomial b = a := by
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, ?_⟩
  ext i
  exact boxedDegreeMonomial_apply _ i

noncomputable def boxedPolynomial (f : BoxedDegreeIndex bound → L) : VectorPolynomial σ ℚ L := by
  classical
  exact ∑ a, monomial (boxedDegreeMonomial a) (f a)

theorem boxedPolynomial_coefficient (f : BoxedDegreeIndex bound → L) (a : BoxedDegreeIndex bound) :
    coefficients (boxedPolynomial f) (boxedDegreeMonomial a) = f a := by
  classical
  simp [boxedPolynomial, Finsupp.single_apply, boxedDegreeMonomial_injective.eq_iff]

theorem boxedPolynomial_coefficient_outside (f : BoxedDegreeIndex bound → L) (a : σ →₀ ℕ)
    (ha : ¬(fun i => a i) ≤ bound) : coefficients (boxedPolynomial f) a = 0 := by
  classical
  have hne (b : BoxedDegreeIndex bound) : boxedDegreeMonomial b ≠ a := by
    intro h
    apply ha
    simpa only [h] using boxedDegreeMonomial_le b
  simp [boxedPolynomial, hne]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem positivePolynomialComponent_eq_zero (a : σ →₀ ℕ) (p : F.positivePolynomialAlgebra) :
    F.positivePolynomialComponent a p = 0 ↔ coefficients p.val a = 0 := by
  constructor
  · intro h
    have he := congrArg (fun q : F.positivePolynomialAlgebra => coefficients q.val a) h
    change coefficients (monomial a (coefficients p.val a)) a =
      coefficients (0 : VectorPolynomial σ ℚ L) a at he
    simpa only [coefficients_monomial,
      Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] using he
  · intro h
    apply Subtype.ext
    change monomial a (coefficients p.val a) = 0
    simp [h, monomial]

noncomputable def positivePolynomialDiagonal (p : F.positivePolynomialAlgebra) :
    VectorPolynomial σ ℚ F.positivePolynomialAlgebra :=
  (coefficients p.val).sum (fun a _ => monomial a (F.positivePolynomialComponent a p))

theorem positivePolynomialDiagonal_coefficient (p : F.positivePolynomialAlgebra) (a : σ →₀ ℕ) :
    coefficients (F.positivePolynomialDiagonal p) a = F.positivePolynomialComponent a p := by
  classical
  by_cases ha : a ∈ (coefficients p.val).support
  · simp [positivePolynomialDiagonal, Finsupp.sum, Finsupp.single_apply, ha]
  · have hz : F.positivePolynomialComponent a p = 0 :=
      (F.positivePolynomialComponent_eq_zero a p).mpr (Finsupp.notMem_support_iff.mp ha)
    simp [positivePolynomialDiagonal, Finsupp.sum, Finsupp.single_apply, ha, hz]

theorem positivePolynomialDiagonal_adapted (p : F.positivePolynomialAlgebra) :
    F.positivePolynomialMultidegree.Adapted (F.positivePolynomialDiagonal p) := by
  intro a
  rw [F.positivePolynomialDiagonal_coefficient]
  exact F.positivePolynomialComponent_mem_layer a p

theorem positivePolynomialDiagonal_constant (p : F.positivePolynomialAlgebra) :
    coefficients (F.positivePolynomialDiagonal p) 0 = 0 := by
  rw [F.positivePolynomialDiagonal_coefficient, F.positivePolynomialComponent_eq_zero]
  exact p.property.2

theorem positivePolynomialDiagonal_projection (p : F.positivePolynomialAlgebra) :
    VectorPolynomial.map F.positivePolynomialEvaluation.toLinearMap
      (F.positivePolynomialDiagonal p) = p.val := by
  apply coefficients.injective
  ext a
  rw [coefficients_map, F.positivePolynomialDiagonal_coefficient]
  exact F.positivePolynomialEvaluation_component a p

theorem positivePolynomialDiagonal_eval (p : F.positivePolynomialAlgebra) (x : σ → ℚ) :
    F.positivePolynomialEvaluation (eval x (F.positivePolynomialDiagonal p)) = eval x p.val := by
  change F.positivePolynomialEvaluation.toLinearMap (eval x (F.positivePolynomialDiagonal p)) = _
  rw [← eval_map, F.positivePolynomialDiagonal_projection]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem positivePolynomial_support_of_layers (S : Set (σ →₀ ℕ))
    (hS : ∀ a, a ≠ 0 → a ∉ S → F.layer (fun i => a i) = ⊥)
    (p : F.positivePolynomialAlgebra) : p.val ∈ coefficientSupport S := by
  intro a ha
  by_cases hz : a = 0
  · subst a
    exact p.property.2
  · simpa only [hS a hz ha, Submodule.mem_bot] using p.property.1 a

theorem positivePolynomialLayer_le_outsideDownset
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (a : σ →₀ ℕ) (ha : a ∉ J) :
    F.positivePolynomialMultidegreeLayer (fun i => a i) ≤
      (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ).toSubmodule := by
  intro p hp
  apply (mem_restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ p).mpr
  intro b hb
  apply hp b
  intro hab
  exact ha (hJ hab hb)

noncomputable def positivePolynomialDownsetQuotient
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) :=
  F.positivePolynomialMultidegree.quotientMultidegree
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ)

theorem positivePolynomialDownsetQuotient_terminal
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (a : σ →₀ ℕ) (ha : a ∉ J) :
    (F.positivePolynomialDownsetQuotient J hJ).layer (fun i => a i) = ⊥ :=
  F.positivePolynomialMultidegree.quotientMultidegree_layer_eq_bot _ _
    (F.positivePolynomialLayer_le_outsideDownset J hJ a ha)

theorem positivePolynomial_downset_pair_injective
    (J K : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (hK : IsLowerSet K)
    (hcover : ∀ a, a ≠ 0 → a ∉ J ∪ K → F.layer (fun i => a i) = ⊥) :
    Function.Injective (downsetPairQuotientMap F.positivePolynomialAlgebra J K hJ hK) :=
  downsetPairQuotientMap_injective F.positivePolynomialAlgebra J K hJ hK
    (F.positivePolynomial_support_of_layers (J ∪ K) hcover)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem exists_positivePolynomial_orbit (g : F.PolynomialOrbit)
    (hg : F.polynomialOrbitEval 0 g = 1) :
    ∃ h : F.positivePolynomialMultidegree.PolynomialOrbit,
      F.positivePolynomialMultidegree.polynomialOrbitEval 0 h = 1 ∧
      ∀ x, NilpotentLieBCHGroup.mapOfSteps F.positivePolynomialEvaluation
          (F.positivePolynomialMultidegree.polynomialOrbitEval x h) =
        F.polynomialOrbitEval x g := by
  have hzero : coefficients (PolynomialOrbit.log F g) 0 = 0 := by
    have hcoord := congrArg NilpotentLieBCHGroup.coord hg
    change eval (fun i => ((0 : σ → ℤ) i : ℚ)) (PolynomialOrbit.log F g) = 0 at hcoord
    simpa only [Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using hcoord
  let p : F.positivePolynomialAlgebra := ⟨PolynomialOrbit.log F g, PolynomialOrbit.adapted F g, hzero⟩
  let h := F.positivePolynomialMultidegree.polynomialOrbitOfLog
    (F.positivePolynomialDiagonal p) (F.positivePolynomialDiagonal_adapted p)
  refine ⟨h, ?_, ?_⟩
  · apply NilpotentLieBCHGroup.ext
    change eval (fun i => ((0 : σ → ℤ) i : ℚ)) (F.positivePolynomialDiagonal p) = 0
    simpa only [Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using
      F.positivePolynomialDiagonal_constant p
  · intro x
    apply NilpotentLieBCHGroup.ext
    exact F.positivePolynomialDiagonal_eval p (fun i => (x i : ℚ))

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realPositivePolynomialEvaluation_commute (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    F.realification.positivePolynomialEvaluation (F.realPositivePolynomialTensor x) =
      realificationLieHom F.positivePolynomialEvaluation x := by
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    change eval (fun _ : σ => (1 : ℚ))
      (VectorPolynomial.realificationLieEquiv (r ⊗ₜ[ℚ] p.val)) =
        r ⊗ₜ[ℚ] eval (fun _ : σ => (1 : ℚ)) p.val
    exact eval_realificationLieEquiv_tmul r p.val _
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedQuotientFamilyFaithful
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {α ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)

theorem realQuotientFamily_lattice_detect
    (I : α → LieIdeal ℚ L) (hI : ∀ a, F.layer (t + 1) ≤ (I a).toSubmodule)
    (S : α → Set ι) (hspan : ∀ a, (I a).toSubmodule = Submodule.span ℚ (b '' S a))
    (hcover : ∀ i, ∃ a, i ∉ S a)
    (Γ : Subgroup F.Group) (N : ℕ) (hgrid : bchSubgroupCoordinates b Γ = scaledIntegerGrid N)
    (g : F.realification.Group)
    (hg : ∀ a, F.realQuotientStepHom (I a) (hI a) g ∈
      (Γ.map (F.quotientStepHom (I a) (hI a))).map realificationHom) :
    g ∈ Γ.map realificationHom := by
  classical
  have hcoords (a : α) := F.realQuotientStep_integral_coordinates b (I a) (hI a)
    (S a) (hspan a) Γ N hgrid g (hg a)
  choose z hz using hcoords
  choose a ha using hcover
  apply (mem_realification_integral_lattice_iff b Γ N hgrid g).mpr
  exact ⟨fun i => z (a i) ⟨i, ha i⟩, fun i => hz (a i) ⟨i, ha i⟩⟩

omit [Fintype ι] in
theorem realQuotientFamily_joint_injective
    (I : α → LieIdeal ℚ L) (hI : ∀ a, F.layer (t + 1) ≤ (I a).toSubmodule)
    (S : α → Set ι) (hspan : ∀ a, (I a).toSubmodule = Submodule.span ℚ (b '' S a))
    (hcover : ∀ i, ∃ a, i ∉ S a) :
    Function.Injective (fun g : F.realification.Group => fun a => F.realQuotientStepHom (I a) (hI a) g) := by
  intro g h heq
  apply NilpotentLieBCHGroup.ext
  apply (b.baseChange ℝ).repr.injective
  ext i
  obtain ⟨a, ha⟩ := hcover i
  have hc := congrArg (fun v : (F.quotientLie (I a) (hI a)).realification.Group =>
    ((supportedQuotientBasis b (I a).toSubmodule (S a) (hspan a)).baseChange ℝ).repr
      v.coord ⟨i, ha⟩) (congrFun heq a)
  change ((supportedQuotientBasis b (I a).toSubmodule (S a) (hspan a)).baseChange ℝ).repr
    ((I a).toSubmodule.mkQ.baseChange ℝ g.coord) ⟨i, ha⟩ =
    ((supportedQuotientBasis b (I a).toSubmodule (S a) (hspan a)).baseChange ℝ).repr
      ((I a).toSubmodule.mkQ.baseChange ℝ h.coord) ⟨i, ha⟩ at hc
  simpa only [realSupportedQuotientBasis_repr_mk] using hc

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealMultidegreeQuotientOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (I : LieIdeal ℚ L)

theorem realQuotientMultidegree_mem_layer (a : σ → ℕ) {x : ℝ ⊗[ℚ] L}
    (hx : x ∈ F.realification.layer a) :
    realificationLieHom (lieQuotientMap I) x ∈ (F.quotientMultidegree I).realification.layer a := by
  change realificationLieHom (lieQuotientMap I) x ∈
    ((F.layer a).map (lieQuotientMap I).toLinearMap).baseChange ℝ
  rw [realification_map]
  exact ⟨x, hx, rfl⟩

noncomputable def realQuotientMultidegreeMap :
    F.realification.Group →* (F.quotientMultidegree I).realification.Group :=
  realificationMap (hnil := F.ordinary.lowerCentralSeries_eq_bot)
    (hM := (F.quotientMultidegree I).ordinary.lowerCentralSeries_eq_bot) (lieQuotientMap I)

noncomputable def realQuotientMultidegreeOrbit (g : F.realification.PolynomialOrbit) :
    (F.quotientMultidegree I).realification.PolynomialOrbit :=
  (F.quotientMultidegree I).realification.polynomialOrbitOfLog
    (VectorPolynomial.map (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap
      (PolynomialOrbit.log F.realification g)) (by
        intro a
        rw [coefficients_map]
        exact F.realQuotientMultidegree_mem_layer I (fun i => a i)
          (PolynomialOrbit.adapted F.realification g a))

theorem realQuotientMultidegreeOrbit_eval (g : F.realification.PolynomialOrbit) (x : σ → ℤ) :
    (F.quotientMultidegree I).realification.polynomialOrbitEval x (F.realQuotientMultidegreeOrbit I g) =
      F.realQuotientMultidegreeMap I (F.realification.polynomialOrbitEval x g) := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ))
    (VectorPolynomial.map (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap
      (PolynomialOrbit.log F.realification g)) = _
  rw [eval_map]
  rfl

theorem realQuotientMultidegreeOrbit_zero (g : F.realification.PolynomialOrbit)
    (hg : F.realification.polynomialOrbitEval 0 g = 1) :
    (F.quotientMultidegree I).realification.polynomialOrbitEval 0 (F.realQuotientMultidegreeOrbit I g) = 1 := by
  rw [F.realQuotientMultidegreeOrbit_eval, hg, map_one]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ZeroDegreeCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace VectorPolynomial

theorem eval_eq_of_zero_coordinate {σ R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (p : VectorPolynomial σ R V) (i : σ)
    (hp : ∀ a, a i ≠ 0 → coefficients p a = 0)
    (x y : σ → R) (hxy : ∀ j, j ≠ i → x j = y j) : eval x p = eval y p := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients p]
  conv_rhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, eval_monomial, Finsupp.prod]
  apply Finset.sum_congr rfl
  intro a ha
  have hi : a i = 0 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ha) (hp a h)
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [hi, pow_zero]
  · rw [hxy j hj]

end VectorPolynomial

namespace MultidegreeLieFiltration

open VectorPolynomial

theorem polynomialOrbitEval_eq_of_zero_coordinate {σ L : Type*} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {bound : σ → ℕ}
    (F : MultidegreeLieFiltration σ L s bound) (i : σ) (hi : bound i = 0)
    (g : F.PolynomialOrbit) (x y : σ → ℤ)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    F.polynomialOrbitEval x g = F.polynomialOrbitEval y g := by
  apply NilpotentLieBCHGroup.ext
  apply VectorPolynomial.eval_eq_of_zero_coordinate (g.log F) i
  · intro a ha
    have hn : ¬(fun j => a j) ≤ bound := by
      intro h
      exact ha (Nat.eq_zero_of_le_zero (by simpa only [hi] using h i))
    have h := g.adapted F a
    simpa only [F.terminal _ hn, Submodule.mem_bot] using h
  · intro j hj
    exact congrArg (fun z : ℤ => (z : ℚ)) (hxy j hj)

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BoxNiltestDetection
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct BigOperators

variable {σ L Ω : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L 0 d) {w : σ → ℕ}

theorem norm_correlation_step_zero_sample (T : D.Niltest w)
    (Q : Finset Ω) (x : Ω → (σ → ℤ)) (f : Ω → ℂ) :
    ‖finiteCorrelation Q f (fun a => T.eval (x a))‖ ≤
      (T.normBound : ℝ) * ‖𝔼 a ∈ Q, f a‖ := by
  calc
    _ = ‖𝔼 a ∈ Q, f a‖ * ‖T.observable (QuotientGroup.mk (1 : D.RealGroup))‖ := by
      simp only [finiteCorrelation, eval_step_zero D, ← Finset.expect_mul, norm_mul, norm_star]
    _ ≤ _ := by
      rw [mul_comm (T.normBound : ℝ)]
      exact mul_le_mul_of_nonneg_left (T.norm_le _) (norm_nonneg _)

theorem detection_step_zero_sample (T : D.Niltest w) {p ρ : ℝ}
    (hT : T.ComplexityLE p) (Q : Finset Ω) (x : Ω → (σ → ℤ)) (f : Ω → ℂ)
    (hcorr : ρ ≤ ‖finiteCorrelation Q f (fun a => T.eval (x a))‖) :
    ρ / Real.exp p ≤ ‖𝔼 a ∈ Q, f a‖ := by
  apply (div_le_iff₀ (Real.exp_pos p)).mpr
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    have hh := T.observable_budget hT
    linarith [T.lipBound.coe_nonneg]
  have hc := hcorr.trans (norm_correlation_step_zero_sample D T Q x f)
  exact hc.trans (by nlinarith [norm_nonneg (𝔼 a ∈ Q, f a)])

theorem detection_step_zero_box [Fintype σ] [DecidableEq σ]
    (T : D.Niltest w) {p ρ : ℝ} (hT : T.ComplexityLE p)
    (lengths : σ → ℕ) [∀ i, NeZero (lengths i)] (f : (σ → ℤ) → ℂ)
    (hcorr : ρ ≤ ‖finiteCorrelation (integerBox lengths) f T.eval‖) :
    ρ / Real.exp p ≤ integerBoxGowersNorm lengths 1 f := by
  rw [integerBoxGowersNorm_degree_one]
  exact detection_step_zero_sample D T hT (integerBox lengths) id f hcorr

theorem detection_step_zero_cyclic [Fintype σ] [DecidableEq σ] (T : D.Niltest w)
    {p ρ : ℝ} (hT : T.ComplexityLE p) (N : ℕ) [NeZero N]
    (f : (σ → ZMod N) → ℂ)
    (hcorr : ρ ≤ ‖finiteCorrelation Finset.univ f (T.evalCyclic N)‖) :
    ρ / Real.exp p ≤ gowersNorm 1 f := by
  rw [gowersNorm_one]
  let points : (σ → ZMod N) → (σ → ℤ) := fun x i => ((x i).val : ℤ)
  have hc : ρ ≤ ‖finiteCorrelation Finset.univ f (fun x => T.eval (points x))‖ := hcorr
  exact detection_step_zero_sample D T hT Finset.univ points f hc

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped TensorProduct

def BoxNiltestDetection.{u,v} (s : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ {σ : Type v} [Fintype σ] [DecidableEq σ] {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (p : ℝ),
    0 ≤ p → (Fintype.card σ : ℝ) ≤ p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
    ∀ (T : D.Niltest w), T.ComplexityLE p →
    ∀ (a : σ → ℤ) (lengths : σ → ℕ) [∀ i, NeZero (lengths i)] (f : (σ → ℤ) → ℂ),
    (∀ x ∈ translatedIntegerBox a lengths, ‖f x‖ ≤ 1) →
    Real.exp (-p) ≤ ‖finiteCorrelation (translatedIntegerBox a lengths) f T.eval‖ →
    Real.exp (-F p) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a lengths) f

theorem BoxNiltestDetection.mono.{u,v} {s : ℕ} {F G : ℝ → ℝ}
    (hF : BoxNiltestDetection.{u,v} s F) (hFG : ∀ p, 0 ≤ p → F p ≤ G p) :
    BoxNiltestDetection.{u,v} s G := by
  intro σ _ _ L _ _ d _ _ _ _ D p hp hσ w hw T hT a lengths _ f hf hc
  exact (Real.exp_le_exp.mpr (neg_le_neg (hFG p hp))).trans
    (hF D p hp hσ w hw T hT a lengths f hf hc)

theorem boxNiltestDetection_zero.{u,v} : BoxNiltestDetection.{u,v} 0 (fun p => 2 * p) := by
  intro σ _ _ L _ _ d _ _ _ _ D p hp hσ w hw T hT a lengths _ f hf hc
  have hb := RationalFilteredNilmanifold.Niltest.detection_step_zero_sample
    D T hT (translatedIntegerBox a lengths) id f hc
  have he : Real.exp (-p) / Real.exp p = Real.exp (-(2 * p)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [he] at hb
  rw [translatedIntegerBox_norm_degree_one]
  exact hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.SumNilmanifoldFactors
noncomputable section
namespace OAI

section

universe u

namespace Erdos3

open scoped TensorProduct

def sumLieSpace {ι κ : Type*} (L : ι → Type u) (M : κ → Type u) : ι ⊕ κ → Type u
  | .inl i => L i
  | .inr j => M j

instance sumLieRing {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)] (k : ι ⊕ κ) : LieRing (sumLieSpace L M k) := by
  cases k <;> dsimp [sumLieSpace] <;> infer_instance

instance sumLieAlgebra {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
    [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)] (k : ι ⊕ κ) :
    LieAlgebra ℚ (sumLieSpace L M k) := by
  cases k <;> dsimp [sumLieSpace] <;> infer_instance

instance sumRealificationTopology {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
    [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] (k : ι ⊕ κ) :
    TopologicalSpace (ℝ ⊗[ℚ] sumLieSpace L M k) := by
  cases k with
  | inl i => exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] L i))
  | inr j => exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] M j))

instance sumRealificationTopologicalAddGroup {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
    [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)]
    [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
    (k : ι ⊕ κ) : IsTopologicalAddGroup (ℝ ⊗[ℚ] sumLieSpace L M k) := by
  cases k with
  | inl i => exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] L i))
  | inr j => exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] M j))

instance sumRealificationContinuousSMul {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
    [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)]
    (k : ι ⊕ κ) : ContinuousSMul ℝ (ℝ ⊗[ℚ] sumLieSpace L M k) := by
  cases k with
  | inl i => exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] L i))
  | inr j => exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] M j))

instance sumRealificationT2Space {ι κ : Type*} {L : ι → Type u} {M : κ → Type u}
    [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
    [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)]
    [∀ i, T2Space (ℝ ⊗[ℚ] L i)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
    (k : ι ⊕ κ) : T2Space (ℝ ⊗[ℚ] sumLieSpace L M k) := by
  cases k with
  | inl i => exact (inferInstance : T2Space (ℝ ⊗[ℚ] L i))
  | inr j => exact (inferInstance : T2Space (ℝ ⊗[ℚ] M j))

namespace RationalFilteredNilmanifold

variable {ι κ σ : Type*} {L : ι → Type u} {M : κ → Type u}
  [∀ i, LieRing (L i)] [∀ j, LieRing (M j)]
  [∀ i, LieAlgebra ℚ (L i)] [∀ j, LieAlgebra ℚ (M j)] {s : ℕ} {d : ι → ℕ} {e : κ → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (e j))

noncomputable def sumFactors : ∀ k : ι ⊕ κ,
    RationalFilteredNilmanifold (sumLieSpace L M k) s (Sum.elim d e k)
  | .inl i => D i
  | .inr j => E j

noncomputable def sumOrbits {w : σ → ℕ}
    (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w)
    (h : ∀ j, (E j).filtration.realification.PolynomialOrbit w) :
    ∀ k : ι ⊕ κ, (sumFactors D E k).filtration.realification.PolynomialOrbit w
  | .inl i => g i
  | .inr j => h j

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MissingCoordinateDownsets
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def missingCoordinateBound (s : ℕ) (i j : Fin (s + 1)) : ℕ :=
  if j = i then 0 else s

def missingCoordinateDownset (s : ℕ) (i : Fin (s + 1)) : Set (Fin (s + 1) →₀ ℕ) :=
  {a | ∀ j, a j ≤ missingCoordinateBound s i j}

theorem missingCoordinateBound_le (s : ℕ) (i : Fin (s + 1)) :
    missingCoordinateBound s i ≤ fun _ => s := by
  intro j
  by_cases h : j = i <;> simp [missingCoordinateBound, h]

theorem missingCoordinateDownset_lower (s : ℕ) (i : Fin (s + 1)) :
    IsLowerSet (missingCoordinateDownset s i) :=
  fun _ _ hab hb j => (hab j).trans (hb j)

theorem missingCoordinateDownset_covers (s : ℕ) (a : Fin (s + 1) →₀ ℕ)
    (ha : (∑ j, a j) ≤ s) : ∃ i, a ∈ missingCoordinateDownset s i := by
  classical
  have hall (j : Fin (s + 1)) : a j ≤ s :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) (Finset.mem_univ j)).trans ha
  have hz : ∃ i, a i = 0 := by
    by_contra hn
    push Not at hn
    have hsum : s + 1 ≤ ∑ i, a i := by
      calc
        _ = ∑ _i : Fin (s + 1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i)
    omega
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simp [missingCoordinateBound, hi]
  · simpa [missingCoordinateBound, hji] using hall j

theorem missingCoordinateDownset_terminal {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s) (a : Fin (s + 1) →₀ ℕ)
    (ha : ∀ i, a ∉ missingCoordinateDownset s i) :
    (F.totalDegreeMultifiltration (Fin (s + 1))).layer (fun j => a j) = ⊥ := by
  apply F.layer_eq_bot_above_step
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨i, hi⟩ := missingCoordinateDownset_covers s a h
  exact ha i hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LieSubalgebraLatticeInnerGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators Matrix TensorProduct

theorem integralVector_mulVec_of_column_denominators
    {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℚ) (q : ℕ)
    (hB : ∀ j, B.col j ∈ denominatorGrid q) (z : κ → ℤ) :
    IntegralVector (B *ᵥ ((q : ℚ) • (fun j => (z j : ℚ)))) := by
  classical
  choose c hc using hB
  refine ⟨fun i => ∑ j, c j i * z j, fun i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h : (q : ℚ) * B i j = (c j i : ℚ) := hc j i
  rw [← h]
  ring

theorem scaledIntegerGrid_mulVec_of_column_denominators
    {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℚ) (l q : ℕ)
    (hB : ∀ j, B.col j ∈ denominatorGrid q) :
    scaledIntegerGrid (l * q) ⊆ B.mulVec ⁻¹' scaledIntegerGrid l := by
  rintro x ⟨z, rfl⟩
  have h := scaled_grid_mulVec B l _ (integralVector_mulVec_of_column_denominators B q hB z)
  simpa only [Set.mem_preimage, smul_smul, Nat.cast_mul] using h

theorem bchSubgroup_comap_inner_grid_of_columns
    {ι κ L M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}
    (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ⁅ℚ⁆ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (l q : ℕ)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (hcolumns : ∀ j, e.equivFun (φ (b j)) ∈ denominatorGrid q) :
    scaledIntegerGrid (l * q) ⊆ bchSubgroupCoordinates b
      (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) := by
  rw [bchSubgroupCoordinates_comap b e φ Γ]
  have hB : ∀ j, (LinearMap.toMatrix b e φ.toLinearMap).col j ∈ denominatorGrid q := by
    intro j
    have he : (LinearMap.toMatrix b e φ.toLinearMap).col j =
        e.equivFun (φ (b j)) := by
      funext i
      exact LinearMap.toMatrix_apply b e φ.toLinearMap i j
    rw [he]
    exact hcolumns j
  intro x hx
  exact hinner (scaledIntegerGrid_mulVec_of_column_denominators _ l q hB hx)

theorem lieSubalgebra_comap_inner_grid_of_columns
    {ι κ L : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (K : LieSubalgebra ℚ L) (bk : Basis κ ℚ K) (b : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l q : ℕ)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates b Γ)
    (hcolumns : ∀ j, b.equivFun (bk j : L) ∈ denominatorGrid q) :
    scaledIntegerGrid (l * q) ⊆ bchSubgroupCoordinates bk
      (Γ.comap (NilpotentLieBCHGroup.map
        (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)) :=
  bchSubgroup_comap_inner_grid_of_columns bk b K.incl Γ l q hinner hcolumns

namespace NilpotentLieBCHGroup

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realification_comap_incl_mem (K : LieSubalgebra ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] K) s
      (realification_lowerCentralSeries_eq_bot (lie_subalgebra_lowerCentralSeries_eq_bot hnil K)))
    (hx : x ∈ (Γ.comap
      (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)).map
      (realificationHom (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K))) :
    realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
      (hM := hnil) K.incl x ∈ Γ.map realificationHom := by
  change x ∈ (Γ.map realificationHom).comap
    (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
      (hM := hnil) K.incl)
  rw [realification_subgroup_comap_incl]
  exact hx

theorem realification_comap_incl_map_le (K : LieSubalgebra ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) :
    ((Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)).map
      (realificationHom (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K))).map
      (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
        (hM := hnil) K.incl) ≤ Γ.map realificationHom := by
  rw [← realification_subgroup_comap_incl]
  exact Subgroup.map_comap_le _ _

end NilpotentLieBCHGroup

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.UnitComparisonNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (T U : D.Niltest w) (hT : ∀ x, ‖T.observable x‖ ≤ 1)
  (hU : ∀ x, ‖U.observable x‖ ≤ 1)

noncomputable def unitComparison : D.Niltest w where
  orbit := T.orbit
  observable x := T.observable x * star (U.observable x)
  normBound := 1
  lipBound := U.lipBound + T.lipBound
  norm_le x := by
    change ‖T.observable x * star (U.observable x)‖ ≤ (1 : ℝ)
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hT x)).trans (hU x)
  lipschitz := by
    let := D.metricSpace
    simpa only [one_mul] using lipschitz_mul_star_of_bounds T.observable U.observable
      (Bf := 1) (Bg := 1) T.lipschitz U.lipschitz hT hU

theorem unitComparison_eval (horbit : T.orbit = U.orbit) (x : σ → ℤ) :
    (T.unitComparison U hT hU).eval x = T.eval x * star (U.eval x) := by
  change T.eval x * star (U.observable (QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval w x T.orbit))) = _
  rw [horbit]
  rfl

theorem unitComparison_complexity {p : ℝ}
    (hTc : T.ComplexityLE p) (hUc : U.ComplexityLE p) :
    (T.unitComparison U hT hU).ComplexityLE (p + 4) := by
  refine ⟨hTc.1.mono D (by linarith), ?_⟩
  change Real.log (2 + 1 + ((U.lipBound + T.lipBound : ℝ≥0) : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have hT' := T.observable_budget hTc
  have hU' := U.observable_budget hUc
  calc
    _ ≤ 5 * Real.exp p := by
      simp only [NNReal.coe_add]
      linarith [T.normBound.coe_nonneg, U.normBound.coe_nonneg, Real.exp_nonneg p]
    _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (p + 4) := by rw [← Real.exp_add, add_comm]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealifiedBCHSmoothPartition
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_quotient_chart_metric_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : G,
            (∀ i, |(e.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
              let q := fun u => (QuotientGroup.mk
                (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm u) : G ⧸ ΓR)
              dist (q v) (q w) ≤ K * dist v w ∧ dist v w ≤ K * dist (q v) (q w) := by
  obtain ⟨D, hD, hchart⟩ := NilpotentLieBCHGroup.exists_uniform_quotient_chart_metric_exp_bound s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl houter hc hp hd hH hlp
  exact hchart (e.baseChange ℝ) (lieStructureConstants e) H p
    (realification_lowerCentralSeries_eq_bot hnil) (Γ.map NilpotentLieBCHGroup.realificationHom)
    (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1 l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc hp hd hH hlp

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_bilipschitz_charts_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : G, (∀ i, |(e.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∃ φ : OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
              (∀ v, φ v = (QuotientGroup.mk
                (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
              φ.source = {v | ∀ i, |v i| < r} ∧
              LipschitzOnWith K φ φ.source ∧ LipschitzOnWith K φ.symm φ.target := by
  obtain ⟨D, hD, hmetric⟩ := exists_realification_quotient_chart_metric_exp_bound s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  obtain ⟨r, hr, hr1, hrp, K, hK, hcharts⟩ := hmetric e hnil Γ l H p hl houter hc hp hd hH hlp
  refine ⟨r, hr, hr1, hrp, K, hK, ?_⟩
  intro z hz
  let q := fun v : ι → ℝ => (QuotientGroup.mk
    (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) :
      _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom)
  have hq : Continuous q := QuotientGroup.continuous_mk.comp
    (continuous_const.mul (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm.continuous)
  have hqo : IsOpenMap q := QuotientGroup.isOpenMap_coe.comp
    ((Homeomorph.mulLeft z).isOpenMap.comp (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm.isOpenMap)
  have hU : IsOpen {v : ι → ℝ | ∀ i, |v i| < r} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  obtain ⟨φ, hφ, hsource, _, hLip, hInv⟩ := exists_openPartialHomeomorph_of_metric_bounds q hq hqo
    {v : ι → ℝ | ∀ i, |v i| < r} hU K
    (fun v hv w hw => (hcharts z hz v w (fun i => (hv i).le) (fun i => (hw i).le)).1)
    (fun v hv w hw => (hcharts z hz v w (fun i => (hv i).le) (fun i => (hw i).le)).2)
  exact ⟨φ, hφ, hsource, hLip, hInv⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_finite_bilipschitz_atlas_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (_hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ centers : Fin n → G, ∃ φ : Fin n → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ j i, |(e.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + D) ^ D)) ∧
          (∀ j v, φ j v = (QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ j, (φ j).source = {v | ∀ i, |v i| < r}) ∧
          (∀ j, LipschitzOnWith K (φ j) (φ j).source) ∧
          (∀ j, LipschitzOnWith K (φ j).symm (φ j).target) ∧
          (∀ x : G ⧸ ΓR, ∃ j, ∃ u : ι → ℝ, (∀ i, |u i| ≤ r / 2) ∧ φ j u = x) := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C₁, hC₁, hcharts⟩ := exists_realification_bilipschitz_charts_exp_bound s C₀
  let Cᵣ := C₀ + C₁ + 2
  have hCᵣ : 2 ≤ Cᵣ := by dsimp [Cᵣ]; omega
  obtain ⟨C₂, hC₂, hcount⟩ := exists_bch_flexible_cover_exp_bound s C₀ Cᵣ hC₀ hCᵣ
  let D := Cᵣ + C₂ + 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  have hpq : 0 ≤ p + C₀ := by positivity
  have hdq : (Fintype.card ι : ℝ) ≤ p + C₀ := hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) C₀])
  have hep : Real.exp p ≤ Real.exp (p + C₀) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₀])
  obtain ⟨r, hr, hr1, hrp, K, hKp, hcharts⟩ :=
    hcharts e hnil Γ l H (p + C₀) hl houter hc hpq hdq (hH.trans hep) (hlp.trans hep)
  have hshift : Real.exp (((p + C₀) + C₁) ^ C₁) ≤ Real.exp ((p + Cᵣ) ^ Cᵣ) :=
    Real.exp_le_exp.mpr (shifted_center_power_bound C₀ C₁ hp)
  have hrC := hrp.trans hshift
  have hKC := hKp.trans hshift
  have hRD := Real.exp_le_exp.mpr (shifted_power_self_mono (C := Cᵣ) (D := D)
    hp (by omega) (by dsimp [D]; omega))
  let B := Real.exp ((p + C₀) ^ C₀)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hBD : B ≤ Real.exp ((p + D) ^ D) := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₀) (D := D) hp (by omega) (by dsimp [D, Cᵣ]; omega))
  have hBZ : B ≤ Real.exp (((p + C₀) + 2) ^ C₀) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) C₀)
  obtain ⟨centers, hcenters, hcover⟩ := NilpotentLieBCHGroup.finite_quotient_coordinate_cover
    (e.baseChange ℝ) (lieStructureConstants e) (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) B hB
    (hrep e hnil Γ l H p hl hinner hc hp hd hH hlp) r hr
  choose φ hφ hsource hLip hInv using fun j => hcharts (centers j) (fun i => (hcenters j i).trans hBZ)
  have hn := (hcount (Fintype.card ι) H p r hp hd hH hr hrC).trans
    (Real.exp_le_exp.mpr (shifted_power_self_mono (C := C₂) (D := D)
      hp (by omega) (by dsimp [D]; omega)))
  refine ⟨r, hr, hr1, hrC.trans hRD, K, hKC.trans hRD, _, by positivity, hn,
    centers, φ, fun j i => (hcenters j i).trans hBD, hφ, hsource, hLip, hInv, ?_⟩
  intro x
  obtain ⟨j, u, hu, heq⟩ := hcover x
  exact ⟨j, u, hu, (hφ j u).trans heq⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal Manifold ContDiff

theorem exists_realification_smooth_partition_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (_hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
      (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      letI := realificationQuotientChartedSpace e Γ l hl houter hc
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ centers : Fin n → G, ∃ φ : Fin n → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ j i, |(e.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + D) ^ D)) ∧
          (∀ j v, φ j v = (QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ j, (φ j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          (∀ j, (φ j).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) ∞ (G ⧸ ΓR)) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∃ f : Fin n → (G ⧸ ΓR) → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target) ∧
            (∀ j, ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞ (f j)) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ φ j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
              ∀ j, LipschitzOnWith K (φ j) (φ j).source := by
  obtain ⟨D₀, hD₀, hatlas⟩ := exists_realification_finite_bilipschitz_atlas_exp_bound s
  obtain ⟨D₁, hD₁, hleft⟩ := NilpotentLieBCHGroup.exists_uniform_left_lipschitz_exp_bound s D₀
  obtain ⟨D₂, hD₂, hinverse⟩ := exists_bchInverseBoxConstant_exp_bound s 0
  obtain ⟨A, _, hcutoff⟩ := exists_smooth_box_cutoffs
  obtain ⟨N, hN⟩ := exists_nat_ge (A : ℝ)
  let T := D₀ + D₁ + D₂ + N + 5
  let D := T + 21
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  let := realificationQuotientChartedSpace e Γ l hl houter hc
  let := NilpotentLieBCHGroup.basisChartedSpace
    (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let := NilpotentLieBCHGroup.rightMetricSpace
    (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  obtain ⟨r, hr, hr1, hri, K, hK, n, hn, hnb, centers, φ,
    hcenters, hφ, hsource, hForward, hInv, hcover⟩ :=
    hatlas e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hstructure := fun i j k => (realLieBasis_structure e i j k).symm
  have hpq : 0 ≤ p + D₀ := by positivity
  have hdq : (Fintype.card ι : ℝ) ≤ p + D₀ := hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) D₀])
  have hHq : (H : ℝ) ≤ Real.exp (p + D₀) :=
    hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) D₀]))
  obtain ⟨C, hC, hCb, hleft⟩ := hleft (e.baseChange ℝ) (lieStructureConstants e) H (p + D₀)
    (realification_lowerCentralSeries_eq_bot hnil) hstructure hpq hdq hHq hc
  have hcenterInv (j) : LipschitzWith C (fun x => (centers j)⁻¹ * x) := by
    apply hleft
    intro i
    have hi := (hcenters j i).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity) (show p + D₀ ≤ (p + D₀) + 2 by linarith) D₀))
    simpa only [NilpotentLieBCHGroup.coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hi
  have hclosed := (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1
  obtain ⟨ψ, hsmooth, _, hrange, hone, hzero, hLip⟩ := hcutoff (ι := ι) rN hr
  obtain ⟨f, hfrange, hfsum, hfsupport, hfsmooth, hfLip, hfInner⟩ :=
    NilpotentLieBCHGroup.exists_smooth_quotient_chart_partition (e.baseChange ℝ) (lieStructureConstants e)
      hstructure hc (Γ.map NilpotentLieBCHGroup.realificationHom) hclosed C hC centers hcenterInv
      rN hr hr1 φ K hφ hsource hInv hcover ψ (Fintype.card ι * A / rN) hsmooth hrange hone hzero hLip
  have hmono (B : ℕ) (hB : 2 ≤ B) (hBT : B ≤ T) :
      Real.exp ((p + B) ^ B) ≤ Real.exp ((p + T) ^ T) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp (by omega) hBT)
  have hDT : D₀ ≤ T := by dsimp [T]; omega
  have h0T := hmono D₀ hD₀ hDT
  have hshift := shifted_center_power_bound D₀ D₁ hp
  have hCT : (C : ℝ) ≤ Real.exp ((p + T) ^ T) :=
    (hCb.trans (Real.exp_le_exp.mpr hshift)).trans
      (hmono (D₀ + D₁ + 2) (by omega) (by dsimp [T]; omega))
  have hBunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hBT : (bchLogMetricConstant s (Fintype.card ι) H 1 : ℝ) ≤ Real.exp ((p + T) ^ T) :=
    (NNReal.coe_le_coe.mpr (bchLogMetricConstant_le_inverseBoxConstant _ _ _)).trans
      ((hinverse _ H 1 p hp hd hH hBunit).trans (hmono D₂ hD₂ (by dsimp [T]; omega)))
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hbase : p + T ≤ (p + T) ^ T := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + T) (by omega : 1 ≤ T)
  have hdT : (Fintype.card ι : ℝ) ≤ Real.exp ((p + T) ^ T) := by
    linarith [Real.add_one_le_exp ((p + T) ^ T)]
  have hAT : (A : ℝ) ≤ Real.exp ((p + T) ^ T) := by
    have hNT : (N : ℝ) ≤ T := by exact_mod_cast (show N ≤ T by dsimp [T]; omega)
    linarith [Real.add_one_le_exp ((p + T) ^ T)]
  let P : ℝ≥0 := (n + 1) * ((Fintype.card ι * A / rN) * K +
    1 / (rN / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
  have hP : (P : ℝ) ≤ Real.exp ((p + D) ^ D) :=
    smooth_partition_power_budget T n (Fintype.card ι) hT A K C _ rN hp
      (hnb.trans h0T) hdT hAT (hK.trans h0T) hCT hBT (hri.trans h0T)
  have h0D : Real.exp ((p + D₀) ^ D₀) ≤ Real.exp ((p + D) ^ D) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp (by omega) (by dsimp [D]; omega))
  refine ⟨rN, hr, hr1, hri.trans h0D, n, hn, hnb.trans h0D, centers, φ,
    fun j i => (hcenters j i).trans h0D, hφ, hsource, ?_, P, hP, f,
    hfrange, hfsum, hfsupport, ?_, ?_, hfInner, K, hK.trans h0D, hForward⟩
  · exact fun j => realification_quotient_chart_mem_maximalAtlas e Γ l hl houter hc
      (centers j) (φ j) (hφ j) ∞
  · exact fun j => (contMDiff_realification_quotient_iff e Γ l hl houter hc ∞ (f j)).mpr (hfsmooth j)
  · simpa only [Fintype.card_fin] using hfLip

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialSubspaceSeparation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_polynomial_subspace_separation (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {ι κ σ : Type*} [Fintype ι] [Fintype κ]
      (A : Matrix ι κ ℚ) (H l : ℕ), 1 ≤ H → 0 < l →
      (∀ i j, RationalHeightLE (A i j) H) →
      ∀ p : ℝ, 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) p →
      (Fintype.card κ : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) p →
      (H : ℝ) ≤ Real.exp (P.eval₂ (Nat.castRingHom ℝ) p) →
      (l : ℝ) ≤ Real.exp (P.eval₂ (Nat.castRingHom ℝ) p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∀ α : σ →₀ ℕ, α ≠ 0 → ∀ a b : ι → ℝ,
      ‖a‖ ≤ Real.exp (P.eval₂ (Nat.castRingHom ℝ) p) / monomialScale T α →
      b ∈ realDenominatorGrid l →
      a + b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) →
      a ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) ∧
        b ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) := by
  let R := (P + 2) ^ 48 + (P + 2) ^ 24 + P + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro ι κ σ _ _ A H l hH hl hA p hp hι hκ hHp hlp T hT α hα a b ha hb hsum
  have hbudget : separationBudget (P.eval₂ (Nat.castRingHom ℝ) p) ≤ (p + C) ^ C := by
    simpa [R, separationBudget, Polynomial.eval₂_pow] using hbound p hp
  exact controlled_real_column_span_separation A hH hl hA (natPolynomial_eval_nonneg P hp)
    hι hκ hHp hlp T (fun i => (Real.exp_le_exp.mpr hbudget).trans (hT i)) hα a b ha hb hsum

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

theorem exists_vectorPolynomial_subspace_separation (budget : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {J I σ : Type*} [Fintype J] [Fintype I]
      (B : Matrix J I ℚ) (H q : ℕ), 1 ≤ H → 0 < q →
      (∀ j i, RationalHeightLE (B j i) H) →
      ∀ p : ℝ, 0 ≤ p →
      (Fintype.card J : ℝ) ≤ budget.eval₂ (Nat.castRingHom ℝ) p →
      (Fintype.card I : ℝ) ≤ budget.eval₂ (Nat.castRingHom ℝ) p →
      (H : ℝ) ≤ Real.exp (budget.eval₂ (Nat.castRingHom ℝ) p) →
      (q : ℝ) ≤ Real.exp (budget.eval₂ (Nat.castRingHom ℝ) p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∀ A E P Q : VectorPolynomial σ ℝ (J → ℝ),
      A = E + P + Q →
      (∀ α, coefficients A α ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) →
      (∀ α, coefficients P α ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) →
      coefficients E 0 = 0 → coefficients Q 0 = 0 →
      (∀ α j, |coefficients E α j| ≤
        Real.exp (budget.eval₂ (Nat.castRingHom ℝ) p) / monomialScale T α) →
      (∀ α, coefficients Q α ∈ realDenominatorGrid q) →
      (∀ α, coefficients E α ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) ∧
      (∀ α, coefficients Q α ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) ∧
      (∀ x, eval x E ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) ∧
      (∀ x, eval x Q ∈
        Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))) := by
  obtain ⟨C, hC, hsep⟩ := exists_polynomial_subspace_separation budget
  refine ⟨C, hC, ?_⟩
  intro J I σ _ _ B H q hH hq hB p hp hJ hI hHp hqp T hT A E P Q
    hdecomp hA hP hE0 hQ0 hE hQ
  let K := Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ)))
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hcoeff (α : σ →₀ ℕ) : coefficients E α ∈ K ∧ coefficients Q α ∈ K := by
    by_cases hα : α = 0
    · subst α
      rw [hE0, hQ0]
      exact ⟨K.zero_mem, K.zero_mem⟩
    · have hsum : coefficients E α + coefficients Q α ∈ K := by
        have hm := K.sub_mem (hA α) (hP α)
        have heq : coefficients A α - coefficients P α =
            coefficients E α + coefficients Q α := by
          rw [hdecomp]
          simp only [map_add, Finsupp.add_apply]
          abel
        rwa [heq] at hm
      have hnorm : ‖coefficients E α‖ ≤
          Real.exp (budget.eval₂ (Nat.castRingHom ℝ) p) / monomialScale T α := by
        apply (pi_norm_le_iff_of_nonneg (div_nonneg (Real.exp_nonneg _)
          (monomialScale_pos T hTpos α).le)).mpr
        intro j
        simpa only [Real.norm_eq_abs] using hE α j
      exact hsep B H q hH hq hB p hp hJ hI hHp hqp T hT α hα
        (coefficients E α) (coefficients Q α) hnorm (hQ α) hsum
  have hEK : ∀ α, coefficients E α ∈ K := fun α => (hcoeff α).1
  have hQK : ∀ α, coefficients Q α ∈ K := fun α => (hcoeff α).2
  refine ⟨hEK, hQK, ?_, ?_⟩
  · intro x
    rw [← eval_restrictCoefficients K E hEK x]
    exact (eval (V := K) x (restrictCoefficients K E hEK)).property
  · intro x
    rw [← eval_restrictCoefficients K Q hQK x]
    exact (eval (V := K) x (restrictCoefficients K Q hQK)).property

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PhysicalBadProductErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_residue_error_le_of_common_gap {ι : Type*} [Fintype ι]
    (width : ι → ℝ) {A cap W κ : ℝ} (hA : 0 < A) (hcap : 0 ≤ cap)
    (hW : 0 < W) (hwidth : ∀ i, 8 * A * W ≤ width i)
    (hbudget : 2 * (Fintype.card ι : ℝ) * cap ≤ κ * W) :
    (∑ i, 16 * A * cap / width i) ≤ κ := by
  have hterm (i : ι) : 16 * A * cap / width i ≤ 2 * cap / W := by
    calc
      _ ≤ 16 * A * cap / (8 * A * W) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hwidth i)
      _ = 2 * cap / W := by field_simp; ring
  calc
    _ ≤ ∑ _i : ι, 2 * cap / W := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (2 * (Fintype.card ι : ℝ) * cap) / W := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ κ := (div_le_iff₀ hW).mpr hbudget

theorem finite_residue_error_common_gap_budget {ι : Type*} [Fintype ι]
    (width : ι → ℝ) {A cap W κ : ℝ} (hA : 0 < A) (hcap : 0 < cap)
    (hκ : 0 < κ) (hcapW : cap ≤ W) (hwidth : ∀ i, 8 * A * W ≤ width i)
    (hWbudget : 2 * (Fintype.card ι : ℝ) * cap / κ ≤ W) :
    (∀ i, 8 * A * cap ≤ width i) ∧ (∑ i, 16 * A * cap / width i) ≤ κ := by
  refine ⟨fun i => (mul_le_mul_of_nonneg_left hcapW (by positivity)).trans (hwidth i), ?_⟩
  apply finite_residue_error_le_of_common_gap width hA hcap.le (hcap.trans_le hcapW) hwidth
  have h := (div_le_iff₀ hκ).mp hWbudget
  simpa only [mul_comm] using h

noncomputable def physicalBadProductAccuracy (E Vlog : ℝ) : ℝ :=
  Real.exp (-(Vlog + 3 * E + 16))

theorem physicalBadProductAccuracy_pos (E Vlog : ℝ) :
    0 < physicalBadProductAccuracy E Vlog := Real.exp_pos _

theorem physicalBadProductAccuracy_inv (E Vlog : ℝ) :
    (physicalBadProductAccuracy E Vlog)⁻¹ = Real.exp (Vlog + 3 * E + 16) := by
  unfold physicalBadProductAccuracy
  rw [Real.exp_neg, inv_inv]

private theorem exp_eight_ge : (128 : ℝ) ≤ Real.exp 8 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 8
  have he : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
    simp
  rw [he]
  norm_num at hpow ⊢
  linarith

theorem physicalBadProductAccuracy_budget {E Vlog : ℝ}
    (hE : 0 ≤ E) (hVlog : 0 ≤ Vlog) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog) :
    let κ := physicalBadProductAccuracy E Vlog
    let R := quantitativeBadPrimeRadius E
    let η := Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))
    0 < κ ∧ κ⁻¹ = Real.exp (Vlog + 3 * E + 16) ∧
      2 * κ + κ ≤ 1 / 2 ∧ 128 * κ ≤ η ∧
      12 * (2 * κ + κ) + κ ≤ η := by
  dsimp only
  let T := Vlog + 3 * E + 8
  let η := Real.exp (-E) / (2 * ((Q : ℝ) + (quantitativeBadPrimeRadius E : ℝ) ^ 2))
  have hη : 0 < η := (quantitativeBadPrimeRadius_error hE Q hQ).1
  have hi : 1 / η ≤ Real.exp T :=
    (quantitativeBadPrimeRadius_witness_budget hE hVlog Q hQexp).2
  have hlo : Real.exp (-T) ≤ η := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos T)).mpr
    have hh := (div_le_iff₀ hη).mp hi
    simpa only [mul_comm] using hh
  have heq : physicalBadProductAccuracy E Vlog = Real.exp (-T) / Real.exp 8 := by
    rw [physicalBadProductAccuracy, ← Real.exp_sub]
    congr 1
    dsimp [T]
    ring
  have h128 : 128 * physicalBadProductAccuracy E Vlog ≤ η := by
    rw [heq]
    apply le_trans _ hlo
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (Real.exp_pos 8)).mpr
    have h := mul_le_mul_of_nonneg_left exp_eight_ge (Real.exp_pos (-T)).le
    nlinarith
  have hκ := physicalBadProductAccuracy_pos E Vlog
  have hκsmall : physicalBadProductAccuracy E Vlog ≤ 1 / 128 := by
    have hT : 0 ≤ T := by dsimp [T]; linarith
    have hl : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
    have hh : physicalBadProductAccuracy E Vlog * Real.exp 8 = Real.exp (-T) := by
      rw [heq, div_mul_cancel₀ _ (Real.exp_pos 8).ne']
    have h := mul_le_mul_of_nonneg_left exp_eight_ge hκ.le
    nlinarith
  refine ⟨hκ, physicalBadProductAccuracy_inv E Vlog, ?_, h128, ?_⟩
  · linarith
  · linarith

noncomputable def physicalBadProductGap (N : ℕ) (E Vlog : ℝ) (Q : ℕ) : ℝ :=
  (2 * (N : ℝ) + 1) * (max Q ((quantitativeBadPrimeRadius E) ^ 2) : ℕ) /
    physicalBadProductAccuracy E Vlog

theorem physicalBadProductGap_budget (N : ℕ) {E Vlog : ℝ}
    (hE : 0 ≤ E) (hVlog : 0 ≤ Vlog) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog) :
    1 ≤ physicalBadProductGap N E Vlog Q ∧
    (max Q ((quantitativeBadPrimeRadius E) ^ 2) : ℕ) ≤ physicalBadProductGap N E Vlog Q ∧
    2 * (N : ℝ) * (max Q ((quantitativeBadPrimeRadius E) ^ 2) : ℕ) /
      physicalBadProductAccuracy E Vlog ≤ physicalBadProductGap N E Vlog Q := by
  have hb := physicalBadProductAccuracy_budget hE hVlog Q hQ hQexp
  have hκ := hb.1
  have hκ1 : physicalBadProductAccuracy E Vlog ≤ 1 := by linarith [hb.2.2.1]
  have hc : (1 : ℝ) ≤ (max Q ((quantitativeBadPrimeRadius E) ^ 2) : ℕ) := by
    exact_mod_cast hQ.trans (le_max_left _ _)
  have hW : (max Q ((quantitativeBadPrimeRadius E) ^ 2) : ℕ) ≤ physicalBadProductGap N E Vlog Q := by
    unfold physicalBadProductGap
    apply (le_div_iff₀ hκ).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨hc.trans hW, hW, ?_⟩
  unfold physicalBadProductGap
  exact div_le_div_of_nonneg_right (by nlinarith) hκ.le

theorem physicalBadProductGap_exp_bound (N : ℕ) {E Vlog F : ℝ}
    (hE : 0 ≤ E) (hVlog : 0 ≤ Vlog) (hF : 0 ≤ F) (Q : ℕ)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog) (hN : (N : ℝ) ≤ Real.exp F) :
    physicalBadProductGap N E Vlog Q ≤ Real.exp (F + 2 * Vlog + 5 * E + 24) := by
  have hcap := (quantitativeBadPrimeRadius_witness_budget hE hVlog Q hQexp).1
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hh := mul_le_mul he1 he1 (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos 1).le
    have hid : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hid]
    nlinarith
  have hn : 2 * (N : ℝ) + 1 ≤ Real.exp (F + 2) := by
    rw [Real.exp_add]
    have hf := Real.one_le_exp hF
    have hh := mul_le_mul_of_nonneg_left he2 (Real.exp_pos F).le
    nlinarith
  unfold physicalBadProductGap
  rw [div_eq_mul_inv, physicalBadProductAccuracy_inv]
  calc
    _ ≤ Real.exp (F + 2) * Real.exp (Vlog + 2 * E + 6) * Real.exp (Vlog + 3 * E + 16) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductTensorSectionPointwise
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I : Type*} [DecidableEq I] {X : I → Type*}

def finiteFixedTagSet (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X) : Finset I :=
  Finset.univ.image (fun i : {i : Fin n // s i = true} => (z i).1)

theorem finiteSectionFill_tagSet (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (v : Fin (n - finiteSectionCount s) → Sigma X) :
    Finset.univ.image (fun i => (finiteSectionFill n s z v i).1) =
      finiteFixedTagSet n s z ∪ Finset.univ.image (fun i => (v i).1) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hi : s i = true
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, by rw [finiteSectionFill_fixed n s z v i hi]⟩
    · apply Finset.mem_union_right
      let j := (finiteSectionFreeOrder n s).symm ⟨i, hi⟩
      have he : (finiteSectionFreeOrder n s j : Fin n) = i :=
        congrArg Subtype.val ((finiteSectionFreeOrder n s).apply_symm_apply ⟨i, hi⟩)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← he, finiteSectionFill_free]⟩
  · intro ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [finiteSectionFill_fixed n s z v i i.property]⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨finiteSectionFreeOrder n s j, Finset.mem_univ _, by rw [finiteSectionFill_free]⟩

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [LinearOrder I] {X : I → Type*}

theorem finiteSectionFill_free_strictMono (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (v : Fin (n - finiteSectionCount s) → Sigma X)
    (h : StrictMono (fun i => (finiteSectionFill n s z v i).1)) :
    StrictMono (fun i => (v i).1) := by
  intro i j hij
  have he : (finiteSectionFreeOrder n s i : Fin n) < finiteSectionFreeOrder n s j :=
    (finiteSectionFreeOrder n s).strictMono hij
  simpa only [finiteSectionFill_free] using h he

theorem finiteSectionFill_fixed_injective (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (v : Fin (n - finiteSectionCount s) → Sigma X)
    (h : StrictMono (fun i => (finiteSectionFill n s z v i).1)) :
    Function.Injective (fun i : {i : Fin n // s i = true} => (z i).1) := by
  intro i j hij
  apply Subtype.ext
  apply h.injective
  simpa only [finiteSectionFill_fixed n s z v i i.property,
    finiteSectionFill_fixed n s z v j j.property] using hij

theorem finiteSectionFill_tags_disjoint (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (v : Fin (n - finiteSectionCount s) → Sigma X)
    (h : StrictMono (fun i => (finiteSectionFill n s z v i).1)) :
    Disjoint (finiteFixedTagSet n s z) (Finset.univ.image (fun i => (v i).1)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  have he : (i : Fin n) = finiteSectionFreeOrder n s j := by
    apply h.injective
    simpa only [finiteSectionFill_fixed n s z v i i.property, finiteSectionFill_free] using hi.trans hj.symm
  exact (finiteSectionFreeOrder n s j).property (he ▸ i.property)

theorem finiteFixedTagSet_card (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (hinj : Function.Injective (fun i : {i : Fin n // s i = true} => (z i).1)) :
    (finiteFixedTagSet n s z).card = finiteSectionCount s := by
  rw [finiteFixedTagSet, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    finiteSectionCount_eq_card]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)]

theorem exists_positive_sectionAnchor (μ : ∀ i, FiniteProbabilityWeights (X i))
    (n : ℕ) (s : Fin n → Bool) (z : Fin n → Sigma X)
    (hinj : Function.Injective (fun i : {i : Fin n // s i = true} => (z i).1))
    (hz : ∀ i, s i = true → coordinateUnionWeight μ (z i) ≠ 0) :
    ∃ a : ∀ i, X i, (FiniteProbabilityWeights.pi μ).weight a ≠ 0 ∧
      ∀ i : {i : Fin n // s i = true}, a (z i).1 = (z i).2 := by
  apply exists_positive_productTuplePoint μ _ hinj (fun i => (z i).2)
  change (∏ i : {i : Fin n // s i = true}, coordinateUnionWeight μ (z i)) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hz i i.property)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_filled_sq_le (n : ℕ) (s : Fin n → Bool)
    (z : Fin n → Sigma X) (base a : ∀ i, X i) (f : (∀ i, X i) → ℝ)
    (ha : ∀ i : {i : Fin n // s i = true}, a (z i).1 = (z i).2)
    (v : Fin (n - finiteSectionCount s) → Sigma X) :
    productANOVATensor μ n base f (finiteSectionFill n s z v) ^ 2 ≤
      productANOVASectionTensor μ (finiteFixedTagSet n s z) (n - finiteSectionCount s) a base f v ^ 2 := by
  classical
  have transport (x : ∀ i, X i) (u w : Sigma X) (h : u = w)
      (hu : x u.1 = u.2) : x w.1 = w.2 := by
    cases h
    exact hu
  by_cases ho : StrictMono (fun i => (finiteSectionFill n s z v i).1)
  · have hv := finiteSectionFill_free_strictMono n s z v ho
    have hd := finiteSectionFill_tags_disjoint n s z v ho
    by_cases hw : (∏ i, coordinateUnionWeight μ (finiteSectionFill n s z v i)) = 0
    · have he : productANOVATensor μ n base f (finiteSectionFill n s z v) = 0 := by
        simp only [productANOVATensor, ho, dite_true, hw, ite_true]
      rw [he, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · have he : productANOVATensor μ n base f (finiteSectionFill n s z v) =
          productANOVASectionTensor μ (finiteFixedTagSet n s z) (n - finiteSectionCount s) a base f v := by
        simp only [productANOVATensor, ho, dite_true, hw, ite_false,
          productANOVASectionTensor, orderedFamilyTensor, hv, hd, ite_true]
        rw [finiteSectionFill_tagSet]
        apply productANOVA_depends μ _ f
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
          have hj : (z j).1 ∈ finiteFixedTagSet n s z :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [productCoordinateMix, hj, ite_true]
          have he := productTuplePoint_apply (fun i => (finiteSectionFill n s z v i).1)
            ho.injective (fun i => (finiteSectionFill n s z v i).2) base j
          have he' : productTuplePoint (fun i => (finiteSectionFill n s z v i).1)
              ho.injective (fun i => (finiteSectionFill n s z v i).2) base (z j).1 = (z j).2 := by
            exact transport _ _ _ (finiteSectionFill_fixed n s z v j j.property) he
          exact he'.trans (ha j).symm
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
          have hj : (v j).1 ∉ finiteFixedTagSet n s z := fun h =>
            Finset.disjoint_left.mp hd h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          simp only [productCoordinateMix, hj, ite_false]
          have he := productTuplePoint_apply (fun i => (finiteSectionFill n s z v i).1)
            ho.injective (fun i => (finiteSectionFill n s z v i).2) base (finiteSectionFreeOrder n s j)
          have he' : productTuplePoint (fun i => (finiteSectionFill n s z v i).1)
              ho.injective (fun i => (finiteSectionFill n s z v i).2) base (v j).1 = (v j).2 := by
            exact transport _ _ _ (finiteSectionFill_free n s z v j) he
          exact he'.trans (productTuplePoint_apply _ hv.injective (fun i => (v i).2) base j).symm
      exact le_of_eq (congrArg (fun x : ℝ => x ^ 2) he)
  · rw [productANOVATensor_zero_of_not_ordered μ n base f _ ho, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVALpBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_energy (k : ℕ) (base : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    finiteProductIntegral (fun _ : Fin k => coordinateUnionWeight μ)
      (fun z => productANOVATensor μ k base f z ^ 2) =
        productANOVAEnergy μ (Finset.univ.powersetCard k) f := by
  classical
  unfold finiteProductIntegral
  rw [finiteTaggedTuple_sum]
  calc
    _ = ∑ a : Fin k → I, if StrictMono a then
        (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ (Finset.univ.image a) f x ^ 2)
      else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      change (∑ v, (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v *
        productANOVATensor μ k base f (fun j => ⟨a j, v j⟩) ^ 2) = _
      simp_rw [productANOVATensor_weighted_sq]
      by_cases ha : StrictMono a
      · simp only [ha, dite_true, ite_true]
        refine productMean_tuple μ a ha.injective
          (fun x => productANOVA μ (Finset.univ.image a) f x ^ 2) ?_ base
        intro x y hxy
        exact congrArg (fun t : ℝ => t ^ 2) (productANOVA_depends μ (Finset.univ.image a) f x y hxy)
      · simp only [ha, dite_false, ite_false, Finset.sum_const_zero]
    _ = _ := finiteOrderedSubset_sum k
      (fun S => (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x ^ 2))

theorem productANOVATensor_l2 (k : ℕ) (base : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    finiteWeightedLp (fun z : Fin k → Sigma X => ∏ j, coordinateUnionWeight μ (z j)) 2
      (productANOVATensor μ k base f) =
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f) := by
  rw [finiteWeightedLp_two]
  exact congrArg Real.sqrt (productANOVATensor_energy μ k base f)

theorem productANOVATensor_unfixed_section (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k (fun _ => false)
      (productANOVATensor μ k base f) z =
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f) := by
  rw [finiteSectionL2Norm, finiteSectionIntegral_eq_product]
  change Real.sqrt (finiteProductIntegral (fun _ : Fin k => coordinateUnionWeight μ)
    (fun v => productANOVATensor μ k base f v ^ 2)) = _
  rw [productANOVATensor_energy]

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_section_bound (n r : ℕ) (s : Fin n → Bool)
    (hsr : finiteSectionCount s ≤ r) (z : Fin n → Sigma X) (base : ∀ i, X i)
    {K M B : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - finiteSectionCount s) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (n - finiteSectionCount s)) g) ≤ B) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) n s (productANOVATensor μ n base f) z ≤
      (1 + K) ^ finiteSectionCount s * B := by
  classical
  have hbound : 0 ≤ (1 + K) ^ finiteSectionCount s * B :=
    mul_nonneg (pow_nonneg (by linarith) _) hB
  by_cases hn : ∃ i, s i = true ∧ coordinateUnionWeight μ (z i) = 0
  · obtain ⟨i, hi, hz⟩ := hn
    rw [productANOVATensor_null_section μ n base f s z i hi hz]
    exact hbound
  · have hz : ∀ i, s i = true → coordinateUnionWeight μ (z i) ≠ 0 :=
      fun i hi he => hn ⟨i, hi, he⟩
    by_cases ho : ∃ v : Fin (n - finiteSectionCount s) → Sigma X,
        StrictMono (fun i => (finiteSectionFill n s z v i).1)
    · obtain ⟨v, hv⟩ := ho
      have hinj := finiteSectionFill_fixed_injective n s z v hv
      have hcard := finiteFixedTagSet_card n s z hinj
      obtain ⟨a, ha, haz⟩ := exists_positive_sectionAnchor μ n s z hinj hz
      rw [finiteSectionL2Norm_orderedFree]
      apply (Real.sqrt_le_sqrt (finiteProductIntegral_mono
        (fun _ : Fin (n - finiteSectionCount s) => coordinateUnionWeight μ)
        (fun _ x => coordinateUnionWeight_nonneg μ x) _ _
        (productANOVATensor_filled_sq_le μ n s z base a f haz))).trans
      have h := productANOVASectionTensor_bound_of_lower_degree μ (finiteFixedTagSet n s z)
        (n - finiteSectionCount s) r (by simpa only [hcard] using hsr) a base ha hK hM f hf0 hfM hf
        (by simpa only [hcard] using hLower)
      simpa only [hcard] using h
    · rw [finiteSectionL2Norm_orderedFree]
      have he (v : Fin (n - finiteSectionCount s) → Sigma X) :
          productANOVATensor μ n base f (finiteSectionFill n s z v) = 0 :=
        productANOVATensor_zero_of_not_ordered μ n base f _ (fun hv => ho ⟨v, hv⟩)
      simp only [he, zero_pow (by decide : 2 ≠ 0), finiteProductIntegral, mul_zero,
        Finset.sum_const_zero, Real.sqrt_zero]
      exact hbound

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_uniform_sections (n r : ℕ) (hnr : n ≤ r) (base : ∀ i, X i)
    {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (hR : 1 + K ≤ R)
    (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ n → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (n - j)) g) ≤ R ^ (2 * (n - j)))
    (s : Fin n → Bool) (z : Fin n → Sigma X) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) n s (productANOVATensor μ n base f) z ≤
      max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard n) f)) (R ^ (2 * n - 1)) := by
  by_cases hs : finiteSectionCount s = 0
  · have he : s = fun _ => false := funext ((finiteSectionCount_eq_zero_iff n s).mp hs)
    rw [he, productANOVATensor_unfixed_section]
    exact le_max_left _ _
  · have hj : 0 < finiteSectionCount s := Nat.pos_of_ne_zero hs
    have hjn := finiteSectionCount_le n s
    have hb := productANOVATensor_section_bound μ n r s (hjn.trans hnr) z base hK hM
      (pow_nonneg (by linarith : 0 ≤ R) _) f hf0 hfM hf (hLower _ hj hjn)
    exact (hb.trans (anovaSection_power_bound_positive hj hjn hK hR)).trans (le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_hypergraph_bound (k r : ℕ) (hkr : k ≤ r)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j)))
    (n : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i : Fin n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i)) :
    finiteProductIntegral (fun _ : Fin n => coordinateUnionWeight μ)
      (fun v => ∏ j, |productANOVATensor μ k base f (fun l => v (a j l))|) ≤
        (max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
          (R ^ (2 * k - 1))) ^ Fintype.card J := by
  have hc : 0 ≤ max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
      (R ^ (2 * k - 1)) := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have h := finiteHypergraph_unordered_bound (coordinateUnionWeight μ) (coordinateUnionWeight_nonneg μ)
    x₀ n k a ha hdeg (fun _ => productANOVATensor μ k base f)
    (fun _ => max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f)) (R ^ (2 * k - 1)))
    (fun _ => hc) (fun _ t z => productANOVATensor_uniform_sections μ k r hkr base hK hM hR f hf0 hfM hf hLower t z)
  simpa only [Finset.prod_const, Finset.card_univ] using h

theorem productANOVATensor_abs_hypergraph_bound (k r : ℕ) (hkr : k ≤ r)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j)))
    (n : ℕ) (a : J → Fin k → Fin n) (ha : ∀ j, Function.Injective (a j))
    (hdeg : ∀ i : Fin n, 2 ≤ finiteFactorMultiplicity (fun j => finiteSlotMask (a j) i)) :
    |finiteProductIntegral (fun _ : Fin n => coordinateUnionWeight μ)
      (fun v => ∏ j, productANOVATensor μ k base f (fun l => v (a j l)))| ≤
        (max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
          (R ^ (2 * k - 1))) ^ Fintype.card J := by
  have hc : 0 ≤ max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
      (R ^ (2 * k - 1)) := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have h := finiteHypergraph_abs_unordered_bound (coordinateUnionWeight μ) (coordinateUnionWeight_nonneg μ)
    x₀ n k a ha hdeg (fun _ => productANOVATensor μ k base f)
    (fun _ => max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f)) (R ^ (2 * k - 1)))
    (fun _ => hc) (fun _ t z => productANOVATensor_uniform_sections μ k r hkr base hK hM hR f hf0 hfM hf hLower t z)
  simpa only [Finset.prod_const, Finset.card_univ] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_grouped_bound (k r : ℕ) (hkr : k ≤ r)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j)))
    (T : Finset ((J × Fin k) → I))
    (horder : ∀ a ∈ T, ∀ j, StrictMono (fun l => a (j, l)))
    (hsingle : ∀ a ∈ T, ∀ i,
      (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card ≠ 1) :
    (∑ a ∈ T, (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ j, |productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)|)) ≤
        ((Fintype.card J * k) ^ (Fintype.card J * k) : ℕ) *
          (max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
            (R ^ (2 * k - 1))) ^ Fintype.card J := by
  have hc : 0 ≤ max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
      (R ^ (2 * k - 1)) := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have h := productTensor_grouped_bound μ base x₀ T
    (fun a ha j => (horder a ha j).injective)
    (fun a ha s => by
      have h := finiteRows_two_le_of_no_singletons a (by
        intro i
        convert hsingle a ha i using 1
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]) s
      convert h using 1
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun _ => productANOVATensor μ k base f)
    (fun _ => max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f)) (R ^ (2 * k - 1)))
    (fun _ => hc) (fun _ t z => productANOVATensor_uniform_sections μ k r hkr base hK hM hR f hf0 hfM hf hLower t z)
  simpa only [Finset.prod_const, Finset.card_univ] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_moment_bound (k r q : ℕ) (hkr : k ≤ r)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j))) :
    |(FiniteProbabilityWeights.pi μ).mean
      (fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q)| ≤
        ((q * k) ^ (q * k) : ℕ) *
          (max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
            (R ^ (2 * k - 1))) ^ q := by
  apply (productANOVATensor_abs_moment_le μ k q base f).trans
  have h := productANOVATensor_grouped_bound μ k r hkr base x₀ hK hM hR f hf0 hfM hf hLower
    (productANOVATensorChoices k q)
    (fun a ha => ((mem_productANOVATensorChoices k q a).mp ha).1)
    (fun a ha => ((mem_productANOVATensorChoices k q a).mp ha).2)
  simpa only [Fintype.card_fin] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_lp_bound (k r q : ℕ) (hkr : k ≤ r) (hq : 0 < q) (heven : Even q)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j))) :
    finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight (q : ℝ)
      (fun x => ∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ≤
        ((q * k : ℕ) : ℝ) ^ k *
          max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f))
            (R ^ (2 * k - 1)) := by
  let C := max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f)) (R ^ (2 * k - 1))
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  apply (FiniteProbabilityWeights.pi μ).even_moment_lp_le q hq heven _ _
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC)
  have h := productANOVA_moment_bound μ k r q hkr base x₀ hK hM hR f hf0 hfM hf hLower
  apply h.trans_eq
  change ((q * k) ^ (q * k) : ℕ) * C ^ q = (((q * k : ℕ) : ℝ) ^ k * C) ^ q
  rw [Nat.cast_pow, mul_pow (((q * k : ℕ) : ℝ) ^ k) C q, ← pow_mul, Nat.mul_comm k q]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductTensorNormalizedUniform
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_section_bound_of_normalized (n : ℕ) (s : Fin n → Bool)
    (z : Fin n → Sigma X) (base : ∀ i, X i) {K B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B)
    (f : (∀ i, X i) → ℝ)
    (hLower : ∀ T : Finset I, T.card = finiteSectionCount s → ∀ a : ∀ i, X i,
      (FiniteProbabilityWeights.pi μ).weight a ≠ 0 → ∀ A ⊆ T,
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (n - finiteSectionCount s))
          (productNormalizedSection μ T A a K f)) ≤ B) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) n s (productANOVATensor μ n base f) z ≤
      (1 + K) ^ finiteSectionCount s * B := by
  classical
  have hbound : 0 ≤ (1 + K) ^ finiteSectionCount s * B :=
    mul_nonneg (pow_nonneg (by linarith) _) hB
  by_cases hn : ∃ i, s i = true ∧ coordinateUnionWeight μ (z i) = 0
  · obtain ⟨i, hi, hz⟩ := hn
    rw [productANOVATensor_null_section μ n base f s z i hi hz]
    exact hbound
  · have hz : ∀ i, s i = true → coordinateUnionWeight μ (z i) ≠ 0 :=
      fun i hi he => hn ⟨i, hi, he⟩
    by_cases ho : ∃ v : Fin (n - finiteSectionCount s) → Sigma X,
        StrictMono (fun i => (finiteSectionFill n s z v i).1)
    · obtain ⟨v, hv⟩ := ho
      have hinj := finiteSectionFill_fixed_injective n s z v hv
      have hcard := finiteFixedTagSet_card n s z hinj
      obtain ⟨a, ha, haz⟩ := exists_positive_sectionAnchor μ n s z hinj hz
      rw [finiteSectionL2Norm_orderedFree]
      apply (Real.sqrt_le_sqrt (finiteProductIntegral_mono
        (fun _ : Fin (n - finiteSectionCount s) => coordinateUnionWeight μ)
        (fun _ x => coordinateUnionWeight_nonneg μ x) _ _
        (productANOVATensor_filled_sq_le μ n s z base a f haz))).trans
      have h := productANOVASectionTensor_bound_of_normalized μ (finiteFixedTagSet n s z)
        (n - finiteSectionCount s) a base (by linarith : 0 < K) f
        (hLower _ hcard a ha)
      simpa only [hcard] using h
    · rw [finiteSectionL2Norm_orderedFree]
      have he (v : Fin (n - finiteSectionCount s) → Sigma X) :
          productANOVATensor μ n base f (finiteSectionFill n s z v) = 0 :=
        productANOVATensor_zero_of_not_ordered μ n base f _ (fun hv => ho ⟨v, hv⟩)
      simp only [he, zero_pow (by decide : 2 ≠ 0), finiteProductIntegral, mul_zero,
        Finset.sum_const_zero, Real.sqrt_zero]
      exact hbound

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_uniform_of_normalized (n : ℕ) (base : ∀ i, X i)
    {K R : ℝ} (hK : 1 ≤ K) (hR : 1 + K ≤ R) (f : (∀ i, X i) → ℝ)
    (hLower : ∀ T : Finset I, 0 < T.card → T.card ≤ n → ∀ a : ∀ i, X i,
      (FiniteProbabilityWeights.pi μ).weight a ≠ 0 → ∀ A ⊆ T,
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (n - T.card))
          (productNormalizedSection μ T A a K f)) ≤ R ^ (2 * (n - T.card)))
    (s : Fin n → Bool) (z : Fin n → Sigma X) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) n s (productANOVATensor μ n base f) z ≤
      max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard n) f)) (R ^ (2 * n - 1)) := by
  by_cases hs : finiteSectionCount s = 0
  · have he : s = fun _ => false := funext ((finiteSectionCount_eq_zero_iff n s).mp hs)
    rw [he, productANOVATensor_unfixed_section]
    exact le_max_left _ _
  · have hj : 0 < finiteSectionCount s := Nat.pos_of_ne_zero hs
    have hjn := finiteSectionCount_le n s
    have hb := productANOVATensor_section_bound_of_normalized μ n s z base hK
      (pow_nonneg (by linarith : 0 ≤ R) _) f (by
        intro T hT a ha A hAT
        simpa only [hT] using hLower T (by omega) (by omega) a ha A hAT)
    exact (hb.trans (anovaSection_power_bound_positive hj hjn hK hR)).trans (le_max_right _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineBooleanCubeComparison
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I O : Type*} [Fintype I] [fintypeO : Fintype O]

noncomputable def affineSelectedInjection (L : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) (δ : ℝ) : (O → ℝ) →L[ℝ] (I → ℝ) :=
  δ • (L.symm.toContinuousLinearMap.comp J)

theorem affineSelectedInjection_norm_le (L : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hL : δ * ‖L.symm.toContinuousLinearMap‖ ≤ 1) (hJ : ‖J‖ ≤ 1) :
    ‖affineSelectedInjection L J δ‖ ≤ 1 := by
  unfold affineSelectedInjection
  rw [norm_smul, Real.norm_of_nonneg hδ]
  calc
    _ ≤ δ * (‖L.symm.toContinuousLinearMap‖ * ‖J‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hδ
    _ = (δ * ‖L.symm.toContinuousLinearMap‖) * ‖J‖ := by ring
    _ ≤ 1 * 1 := mul_le_mul hL hJ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

theorem selectedDerivative_affine (U : (I → ℝ) → (O → ℝ))
    (L : (I → ℝ) ≃L[ℝ] (I → ℝ)) (b : I → ℝ)
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) (δ : ℝ) (x : I → ℝ)
    (hU : DifferentiableAt ℝ U (b + L x)) :
    selectedDerivative (fun y => U (b + L y)) (affineSelectedInjection L J δ) x =
      δ • selectedDerivative U J (b + L x) := by
  unfold selectedDerivative
  change (fderiv ℝ (fun y => U (b + L.toContinuousLinearMap y)) x).comp _ = _
  rw [affineSlice_fderiv U b L.toContinuousLinearMap x hU]
  ext y i
  simp [affineSelectedInjection]

omit fintypeO in
theorem invertible_smul_inverse [Fintype O] {A : (O → ℝ) →L[ℝ] (O → ℝ)}
    (hA : A.IsInvertible) {δ : ℝ} (hδ : δ ≠ 0) :
    (δ • A).IsInvertible ∧ (δ • A).inverse = δ⁻¹ • A.inverse := by
  have hr : (δ • A).comp (δ⁻¹ • A.inverse) = ContinuousLinearMap.id ℝ (O → ℝ) := by
    ext x i
    simp [smul_smul, hA.self_apply_inverse, hδ]
  have hl : (δ⁻¹ • A.inverse).comp (δ • A) = ContinuousLinearMap.id ℝ (O → ℝ) := by
    ext x i
    simp [smul_smul, hA.inverse_apply_self, hδ]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hr hl, ContinuousLinearMap.inverse_eq hr hl⟩

theorem selectedDerivative_affine_inverse_bound (U : (I → ℝ) → (O → ℝ))
    (L : (I → ℝ) ≃L[ℝ] (I → ℝ)) (b : I → ℝ)
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) {δ K : ℝ} (hδ : 0 < δ) (x : I → ℝ)
    (hU : DifferentiableAt ℝ U (b + L x))
    (hinv : (selectedDerivative U J (b + L x)).IsInvertible)
    (hK : ‖(selectedDerivative U J (b + L x)).inverse‖ ≤ K) :
    (selectedDerivative (fun y => U (b + L y)) (affineSelectedInjection L J δ) x).IsInvertible ∧
      ‖(selectedDerivative (fun y => U (b + L y))
        (affineSelectedInjection L J δ) x).inverse‖ ≤ δ⁻¹ * K := by
  rw [selectedDerivative_affine U L b J δ x hU]
  obtain ⟨hi, he⟩ := invertible_smul_inverse hinv hδ.ne'
  refine ⟨hi, ?_⟩
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hδ.le)

theorem selectedDerivative_affine_derivative_bound (U : (I → ℝ) → (O → ℝ))
    (hU : ContDiff ℝ 2 U) (L : (I → ℝ) ≃L[ℝ] (I → ℝ)) (b : I → ℝ)
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) {δ H : ℝ} (hδ : 0 ≤ δ) (x : I → ℝ)
    (hH : ‖fderiv ℝ (selectedDerivative U J) (b + L x)‖ ≤ H) :
    ‖fderiv ℝ (selectedDerivative (fun y => U (b + L y))
      (affineSelectedInjection L J δ)) x‖ ≤ δ * H * ‖L.toContinuousLinearMap‖ := by
  let : NormedSpace ℝ ((O → ℝ) →L[ℝ] (O → ℝ)) := ContinuousLinearMap.toNormedSpace
  let : NormedSpace ℝ ((I → ℝ) →L[ℝ] ((O → ℝ) →L[ℝ] (O → ℝ))) :=
    ContinuousLinearMap.toNormedSpace
  have hA : ContDiff ℝ 1 (selectedDerivative U J) :=
    (hU.fderiv_right (by norm_num)).clm_comp contDiff_const
  have he : selectedDerivative (fun y => U (b + L y)) (affineSelectedInjection L J δ) =
      fun y => δ • selectedDerivative U J (b + L y) := by
    funext y
    exact selectedDerivative_affine U L b J δ y (hU.differentiable (by norm_num) _)
  rw [he]
  have hd := ((hA.differentiable one_ne_zero (b + L x)).hasFDerivAt.comp x
    (L.toContinuousLinearMap.hasFDerivAt.const_add b)).const_smul δ
  change ‖fderiv ℝ (δ • selectedDerivative U J ∘
    (fun y => b + L.toContinuousLinearMap y)) x‖ ≤ _
  rw [hd.fderiv]
  calc
    _ ≤ δ * ‖(fderiv ℝ (selectedDerivative U J) (b + L x)).comp L.toContinuousLinearMap‖ := by
      simpa only [Real.norm_of_nonneg hδ] using norm_smul_le δ
        ((fderiv ℝ (selectedDerivative U J) (b + L x)).comp L.toContinuousLinearMap)
    _ ≤ δ * (‖fderiv ℝ (selectedDerivative U J) (b + L x)‖ * ‖L.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hδ
    _ ≤ δ * (H * ‖L.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (norm_nonneg _)) hδ
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [decidableEqB : ∀ d, DecidableEq (B d)] [decidableEqO : ∀ d, DecidableEq (O d)] {h : D → ℕ}

noncomputable def jointAffineBooleanSampler (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ) :
    (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ) :=
  sigmaAxisSampler (fun d x => booleanSamplerMap (c d) (sets d) (b d + L d x))

noncomputable def jointAffineBooleanInjection
    (block : ∀ d, O d → B d) (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ)) (δ : D → ℝ) :
    ((Σ d, O d) → ℝ) →L[ℝ] (JointBlockParameter B h α → ℝ) :=
  sigmaAxisOperator (fun d => affineSelectedInjection (L d)
    (booleanSelectedInjection (block d) (v d) (sel d)) (δ d))

variable (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
  (block : ∀ d, O d → B d) (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
  (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
    (BlockParameter (B d) (Fin (h d)) α → ℝ))
  (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ) (δ : D → ℝ)

omit decidableEqB decidableEqO in
theorem jointAffineBooleanSampler_contDiff
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] :
    ContDiff ℝ ∞ (jointAffineBooleanSampler c sets L b) :=
  sigmaAxisSampler_contDiff _ (fun d =>
    (booleanSamplerMap_contDiff (c d) (sets d)).comp (contDiff_const.add (L d).contDiff))

omit decidableEqO in
theorem jointAffineBooleanInjection_norm_le [∀ d, DecidableEq (O d)]
    (hblock : ∀ d, Function.Injective (block d)) (hδ : ∀ d, 0 ≤ δ d)
    (hL : ∀ d, δ d * ‖(L d).symm.toContinuousLinearMap‖ ≤ 1) :
    ‖jointAffineBooleanInjection block v sel L δ‖ ≤ 1 :=
  sigmaAxisOperator_norm_le _ zero_le_one (fun d => affineSelectedInjection_norm_le
    (L d) _ (hδ d) (hL d) (booleanSelectedInjection_norm_le (block d) (hblock d) (v d) (sel d)))

theorem jointAffineBoolean_selected_inverse_bound
    (hcard : ∀ d o, (sets d o).card ≤ h d) (x : JointBlockParameter B h α → ℝ)
    (C κ : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hκ : ∀ d, 0 < κ d) (hδ : ∀ d, 0 < δ d)
    (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (hx : ∀ d z, |(b d + L d (fun i => x ⟨d, i⟩)) z| ≤ 1)
    (hdet : ∀ d, κ d ≤ |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d)
      (b d + L d (fun i => x ⟨d, i⟩))|)
    {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ d, (δ d)⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K) :
    (selectedDerivative (jointAffineBooleanSampler c sets L b)
      (jointAffineBooleanInjection block v sel L δ) x).IsInvertible ∧
    ‖(selectedDerivative (jointAffineBooleanSampler c sets L b)
      (jointAffineBooleanInjection block v sel L δ) x).inverse‖ ≤ K := by
  have haxis (d) := boolean_selected_inverse_bound (c d) (sets d) (block d) (v d) (sel d)
    (hcard d) (b d + L d (fun i => x ⟨d, i⟩)) (hC d) zero_le_one (hc d) (hx d) (hκ d) (hdet d)
  have hi (d) := selectedDerivative_affine_inverse_bound (booleanSamplerMap (c d) (sets d))
    (L d) (b d) (booleanSelectedInjection (block d) (v d) (sel d)) (hδ d) (fun i => x ⟨d, i⟩)
    ((booleanSamplerMap_contDiff (c d) (sets d)).differentiable (by norm_num) _) (haxis d).1 (haxis d).2
  exact sigmaAxisSampler_inverse_bound _ _ x
    (fun d => ((booleanSamplerMap_contDiff (c d) (sets d)).comp
      (contDiff_const.add (L d).contDiff)).differentiable (by norm_num) _)
    (fun d => (hi d).1) hK (fun d => (hi d).2.trans (hcap d))

theorem jointAffineBoolean_selected_derivative_bound
    (hcard : ∀ d o, (sets d o).card ≤ h d) (x : JointBlockParameter B h α → ℝ)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hδ : ∀ d, 0 ≤ δ d) (hδone : ∀ d, δ d ≤ 1)
    (hL : ∀ d, ‖(L d).toContinuousLinearMap‖ ≤ 1)
    (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (hx : ∀ d z, |(b d + L d (fun i => x ⟨d, i⟩)) z| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H)
    (hcap : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H) :
    ‖fderiv ℝ (selectedDerivative (jointAffineBooleanSampler c sets L b)
      (jointAffineBooleanInjection block v sel L δ)) x‖ ≤ H := by
  apply sigmaAxisSampler_selected_fderiv_norm_le _
    (fun d => ((booleanSamplerMap_contDiff (c d) (sets d)).comp
      (contDiff_const.add (L d).contDiff)).of_le (by norm_num)) _ x hH
  intro d
  have hd := selectedDerivative_affine_derivative_bound (booleanSamplerMap (c d) (sets d))
    ((booleanSamplerMap_contDiff (c d) (sets d)).of_le (by norm_num)) (L d) (b d)
    (booleanSelectedInjection (block d) (v d) (sel d)) (hδ d) (fun i => x ⟨d, i⟩)
    ((boolean_selected_derivative_bound (c d) (sets d) (block d) (v d) (sel d)
      (hcard d) (b d + L d (fun i => x ⟨d, i⟩)) (hC d) le_rfl (hc d) (hx d)).trans (hcap d))
  exact hd.trans ((mul_le_mul (mul_le_of_le_one_left hH (hδone d)) (hL d)
    (norm_nonneg _) hH).trans_eq (mul_one _))

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [decidableEqB : ∀ d, DecidableEq (B d)] [decidableEqO : ∀ d, DecidableEq (O d)] {h : D → ℕ}

omit decidableEqB decidableEqO in
theorem jointAffineBoolean_c2_error_transport
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (hL : ∀ d, ‖(L d).toContinuousLinearMap‖ ≤ 1)
    (hbox : ∀ d x, (∀ z, |x z| ≤ 1) → ∀ z, |(b d + L d x) z| ≤ 1)
    (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)) (hV : ContDiff ℝ 2 V)
    {ε : ℝ} (herr : ∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - jointBooleanSampler h c sets x‖ ≤ ε ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointBooleanSampler h c sets)) x‖ ≤ ε) :
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => b s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    ∀ x, (∀ z, |x z| ≤ 1) →
      ‖V (slice x) - jointAffineBooleanSampler c sets L b x‖ ≤ ε ∧
      ‖fderiv ℝ (V ∘ slice) x - fderiv ℝ (jointAffineBooleanSampler c sets L b) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (V ∘ slice)) x -
        fderiv ℝ (fderiv ℝ (jointAffineBooleanSampler c sets L b)) x‖ ≤ ε := by
  intro slice x hx
  let b₀ : JointBlockParameter B h α → ℝ := fun s => b s.1 s.2
  let L₀ := sigmaAxisOperator (fun d => (L d).toContinuousLinearMap)
  have hnorm : ‖L₀‖ ≤ 1 := sigmaAxisOperator_norm_le _ zero_le_one hL
  have hbx (s : JointBlockParameter B h α) : |(b₀ + L₀ x) s| ≤ 1 :=
    hbox s.1 (fun i => x ⟨s.1, i⟩) (fun i => hx ⟨s.1, i⟩) s.2
  have ht := affineSlice_c2_difference_bound V (jointBooleanSampler h c sets) hV
    ((jointBooleanSampler_contDiff h c sets).of_le (by norm_num)) b₀ L₀ hnorm x (herr _ hbx)
  have he : (fun y => jointBooleanSampler h c sets (b₀ + L₀ y)) =
      jointAffineBooleanSampler c sets L b := rfl
  rw [he] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators NNReal

variable {B O α : Type*} [Fintype B] [Fintype O] [Fintype α]
  [DecidableEq B] [DecidableEq O] [DecidableEq α] {h : ℕ}

theorem affineBooleanCube_comparison
    (c : B → ℝ) (sets : O → Finset α) (block : O → B)
    (hblock : Function.Injective block) (v : Fin h) (sel : O → Option α)
    (hcard : ∀ o, (sets o).card ≤ h)
    (L : (BlockParameter B (Fin h) α → ℝ) ≃L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ) (hL : ‖L.toContinuousLinearMap‖ ≤ 1)
    (hbox : ∀ x : BlockParameter B (Fin h) α → ℝ, (∀ z, |x z| ≤ 1) →
      ∀ z, |(b + L x) z| ≤ 1)
    {δ C κ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hLinv : δ * ‖L.symm.toContinuousLinearMap‖ ≤ 1)
    (hC : 0 ≤ C) (hc : ∀ o, |c (block o)| ≤ C) (hκ : 0 < κ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i)
    (K H S : ℝ≥0)
    (hK : δ⁻¹ * productMinorInverseBound (Fintype.card O) (Fintype.card α) h C 1 κ ≤ K)
    (hH : productMinorDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
      (Fintype.card O) (Fintype.card α) h C 1 + 1 ≤ H)
    (hS : (∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * T / r i) +
      (Fintype.card (B × Fin h) : ℝ) * ((Fintype.card α : ℝ) + 1) *
        ((A : ℝ) / κ * productMinorDeterminantDerivativeBound
          (Fintype.card (BlockParameter B (Fin h) α)) (Fintype.card O) (Fintype.card α) h C 1) ≤ S)
    (V : (BlockParameter B (Fin h) α → ℝ) → (O → ℝ)) (hV : ContDiff ℝ 2 V)
    (hε : 0 < ε) (hεone : ε ≤ 1) (hsmall : (K : ℝ) * ε ≤ 1 / 2)
    (herr : ∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - booleanSamplerMap c sets (b + L x)‖ ≤ ε ∧
      ‖fderiv ℝ V x - fderiv ℝ (fun y => booleanSamplerMap c sets (b + L y)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ V) x -
        fderiv ℝ (fderiv ℝ (fun y => booleanSamplerMap c sets (b + L y))) x‖ ≤ ε)
    (φ : (O → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    let η := scalarCubeBoundaryConstant α * ∑ i, r i +
      (blockCubeMeasure B (Fin h) α).real
        {x | |booleanMinorDeterminant c sets block v sel (b + L x)| < 2 * κ}
    let Q := 1 + 2 * (K : ℝ) * S +
      (Fintype.card (BlockParameter B (Fin h) α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * H)
    |mappedTest (blockCubeMeasure B (Fin h) α) (fun x => booleanSamplerMap c sets (b + L x)) φ -
      mappedTest (blockCubeMeasure B (Fin h) α) V φ| ≤
      2 * η + 4 * (Fintype.card O : ℝ) * Real.sqrt (Q * ε) := by
  let U := booleanSamplerMap (F := Fin h) c sets
  let Us := fun x => U (b + L x)
  let J := booleanSelectedInjection block v sel
  let Js := affineSelectedInjection L J δ
  let w := affineBooleanCubeGoodWeight (fun _ : Unit => c) sets (fun _ => block) v
    (fun _ => sel) L.toContinuousLinearMap b ψ r (fun _ => κ)
  let χ := affineBooleanCubeCutoff (fun _ : Unit => c) sets (fun _ => block) v
    (fun _ => sel) L.toContinuousLinearMap b ψ r (fun _ => κ)
  let H₀ := productMinorDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
    (Fintype.card O) (Fintype.card α) h C 1
  have hH₀ : 0 ≤ H₀ := productMinorDerivativeBound_nonneg _ _ _ _ hC zero_le_one
  have hU : ContDiff ℝ 2 U := (booleanSamplerMap_contDiff c sets).of_le (by norm_num)
  have hUs : ContDiff ℝ 2 Us := hU.comp (contDiff_const.add L.contDiff)
  have hJs : ‖Js‖ ≤ 1 := affineSelectedInjection_norm_le L J hδ.le hLinv
    (booleanSelectedInjection_norm_le block hblock v sel)
  have hw := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c) sets (fun _ => block) v
    (fun _ => sel) L.toContinuousLinearMap b ψ r (fun _ => κ) hψ hrange hzero hr (fun _ => hκ)
  have hb (x) (hx : x ∈ tsupport w) : ∀ z, |x z| ≤ 1 := (hw.2.2.2.2 x hx).1
  have hi (x) (hx : x ∈ tsupport w) :
      (selectedDerivative Us Js x).IsInvertible ∧ ‖(selectedDerivative Us Js x).inverse‖ ≤ K := by
    have hi₀ := boolean_selected_inverse_bound c sets block v sel hcard (b + L x)
      hC zero_le_one hc (hbox x (hb x hx)) hκ ((hw.2.2.2.2 x hx).2 ())
    have hi₁ := selectedDerivative_affine_inverse_bound U L b J hδ x
      (hU.differentiable (by norm_num) _) hi₀.1 hi₀.2
    exact ⟨hi₁.1, hi₁.2.trans hK⟩
  have hHU₀ (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative Us Js) x‖ ≤ H₀ := by
    have hd := selectedDerivative_affine_derivative_bound U hU L b J hδ.le x
      (boolean_selected_derivative_bound c sets block v sel hcard (b + L x)
        hC le_rfl hc (hbox x (hb x hx)))
    exact hd.trans ((mul_le_mul
      (mul_le_of_le_one_left hH₀ hδone) hL (norm_nonneg _) hH₀).trans_eq (mul_one _))
  have hHU (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative Us Js) x‖ ≤ H :=
    (hHU₀ x hx).trans ((le_add_of_nonneg_right zero_le_one).trans hH)
  have hHV (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative V Js) x‖ ≤ H :=
    (selectedDerivative_bound_of_second_error Us V hUs hV Js hJs x (hHU₀ x hx)
      (herr x (hb x hx)).2.2).trans ((add_le_add le_rfl hεone).trans hH)
  have hder : (∑ z, ∫ x, |fderiv ℝ w x (Pi.single z 1)|) ≤ S := by
    have hd := affineBooleanCubeGoodWeight_derivative_budget (fun _ : Unit => c) sets (fun _ => block)
      v (fun _ => sel) hcard L.toContinuousLinearMap b hL
      (fun x hx => hbox _ (blockCubeFlatten_box hx)) (fun _ => C) (fun _ => hC) (fun _ => hc)
      ψ hψ hrange A T hLip hTransition r hr (fun _ => κ) (fun _ => hκ)
    simp only [Fintype.sum_unique] at hd
    exact hd.trans hS
  have hmass := affineBooleanCubeGoodWeight_mass_lower (fun _ : Unit => c) sets (fun _ => block) v
    (fun _ => sel) L.toContinuousLinearMap b ψ r (fun _ => κ) hψ hrange hone hr (fun _ => hκ)
  simp only [Fintype.sum_unique] at hmass
  apply selected_cutoff_comparison_of_close_derivatives (blockCubeMeasure B (Fin h) α) χ w
    (affineBooleanCubeCutoff_contDiff _ _ _ _ _ _ _ _ _ _ hψ).continuous.measurable
    (affineBooleanCubeCutoff_range _ _ _ _ _ _ _ _ _ _ hrange) hw.1 hw.2.1 hw.2.2.1
    (affineBooleanCubeGoodWeight_measure _ _ _ _ _ _ _ _ _ _ hψ hrange hzero hr (fun _ => hκ))
    Us V hUs hV Js hJs K H S (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
    (fun x hx => (mul_le_mul_of_nonneg_left (herr x (hb x hx)).2.1 K.coe_nonneg).trans hsmall)
    hHU hHV hder hε _ _ φ hφ hbound
  · simpa only [sub_add_eq_sub_sub, w, ContinuousLinearEquiv.coe_coe] using hmass
  · intro x hx
    rw [dist_comm, dist_eq_norm]
    exact (herr x (hb x (subset_tsupport w hx))).1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FiniteMarginalLowDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem ProductBoundedMarginals.mean_le_one {f : (∀ i, X i) → ℝ} {K : ℝ} {r : ℕ}
    (hf : ProductBoundedMarginals μ f K r) : (FiniteProbabilityWeights.pi μ).mean f ≤ 1 := by
  obtain ⟨x, hx⟩ := (FiniteProbabilityWeights.pi μ).exists_weight_ne_zero
  simpa only [Finset.card_empty, pow_zero, productConditionalMean_empty] using
    hf ∅ (Nat.zero_le r) x hx

theorem productANOVAEnergy_level_zero (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ (Finset.univ.powersetCard 0) f =
      ((FiniteProbabilityWeights.pi μ).mean f) ^ 2 := by
  rw [Finset.powersetCard_zero]
  simp only [productANOVAEnergy, Finset.sum_singleton, productANOVA_empty,
    FiniteProbabilityWeights.mean_const]

theorem sqrt_productANOVAEnergy_level_zero (f : (∀ i, X i) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard 0) f) =
      (FiniteProbabilityWeights.pi μ).mean f := by
  rw [productANOVAEnergy_level_zero, Real.sqrt_sq ((FiniteProbabilityWeights.pi μ).mean_nonneg hf)]

theorem productANOVAEnergy_level_of_card_lt (k : ℕ) (hk : Fintype.card I < k)
    (f : (∀ i, X i) → ℝ) : productANOVAEnergy μ (Finset.univ.powersetCard k) f = 0 := by
  rw [Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_univ] using hk)]
  exact Finset.sum_empty

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem approxProduct_low_degree_step (k r q : ℕ) (hk : 0 < k) (hkr : k ≤ r)
    (hq : 2 ≤ q) (heven : Even q) (base : ∀ i, X i) (x₀ : Sigma X)
    {K M R eta : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta) (hR : 1 + K ≤ R)
    (hlog : Real.log (2 + M) ≤ (q : ℝ))
    (hcoeff : 2 * Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k ≤ R ^ (2 * k))
    (hbudget : eta * approxMomentEnvelope (Fintype.card I) r M ^ q ≤ 1 / 2)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hclose : ProductMarginalsClose μ rho eta (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (fun x => rho x * F x) K r)
    (hLower : ∀ T : Finset I, 0 < T.card → T.card ≤ k → ∀ a : ∀ i, X i,
      (FiniteProbabilityWeights.pi μ).weight a ≠ 0 → ∀ A ⊆ T,
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - T.card))
          (productNormalizedSection μ T A a K (fun x => rho x * F x))) ≤ R ^ (2 * (k - T.card))) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) (fun x => rho x * F x)) ≤ R ^ (2 * k) := by
  let w := fun x => (FiniteProbabilityWeights.pi μ).weight x * rho x
  let P := productANOVATruncation μ (Finset.univ.powersetCard k) (fun x => rho x * F x)
  let C := max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) (fun x => rho x * F x)))
    (R ^ (2 * k - 1))
  have hw : ∀ x, 0 ≤ w x := fun x => mul_nonneg ((FiniteProbabilityWeights.pi μ).nonneg x) (hrho x)
  have hq0 : 0 < q := by omega
  have hqr : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hqR : 0 < (q : ℝ) := by linarith
  have hp : 0 < (q : ℝ) / ((q : ℝ) - 1) := div_pos hqR (by linarith)
  have hpq : 1 / ((q : ℝ) / ((q : ℝ) - 1)) + 1 / (q : ℝ) = 1 := by field_simp; ring
  have hm : (∑ x, w x * F x) ≤ 1 := by
    simpa only [w, FiniteProbabilityWeights.mean, mul_assoc] using ProductBoundedMarginals.mean_le_one μ hbound
  have hfcap : ∀ x, F x ≤ Real.exp (q : ℝ) := fun x =>
    (hF x).2.trans ((show M ≤ 2 + M by linarith).trans (Real.le_exp_of_log_le hlog))
  have hFnorm := finiteWeighted_conjugate_lp_exp_bound w hw (q : ℝ) hqr F (fun x => (hF x).1) hfcap hm
  have hR1 : 1 ≤ R := by linarith
  have hC1 : 1 ≤ C := (one_le_pow₀ hR1).trans (le_max_right _ _)
  have hC : 0 ≤ C := zero_le_one.trans hC1
  have hn : 1 ≤ ((q * k : ℕ) : ℝ) ^ k := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ q * k by nlinarith)
  have hBC : 1 ≤ ((q * k : ℕ) : ℝ) ^ k * C := one_le_mul_of_one_le_of_one_le hn hC1
  have hP := productANOVA_weighted_lp_of_sections μ rho F hrho hM heta hF k q hq0 heven base x₀ C hC
    (ProductMarginalsClose.mono μ hclose (approx_moment_cutoff hkr))
    (approxMomentBudget_error_le_one (Fintype.card I) q hkr hM heta hbudget)
    (productANOVATensor_uniform_of_normalized μ k base hK hR _ hLower)
  have hE : productANOVAEnergy μ (Finset.univ.powersetCard k) (fun x => rho x * F x) ≤ R ^ (2 * k) * C := by
    calc
      _ ≤ finiteWeightedLp w ((q : ℝ) / ((q : ℝ) - 1)) F * finiteWeightedLp w (q : ℝ) P :=
        productANOVA_weighted_energy_le_lp μ rho F hrho _ _ _ hp hqR hpq
      _ ≤ Real.exp 1 * finiteWeightedLp w (q : ℝ) P :=
        mul_le_mul_of_nonneg_right hFnorm (finiteWeightedLp_nonneg w hw _ P)
      _ ≤ Real.exp 1 * (((q * k : ℕ) : ℝ) ^ k * C + 1) := mul_le_mul_of_nonneg_left hP (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * (2 * (((q * k : ℕ) : ℝ) ^ k * C)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
      _ = (2 * Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k) * C := by ring
      _ ≤ R ^ (2 * k) * C := mul_le_mul_of_nonneg_right hcoeff hC
  apply anova_bootstrap_le (E := R ^ (2 * k - 1)) (Real.sqrt_nonneg _)
    (pow_nonneg (zero_le_one.trans hR1) _) (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
  simpa only [Real.sq_sqrt (productANOVAEnergy_nonneg μ _ _)] using hE

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem approxProduct_low_degree_bound_of_budget (k r q : ℕ) (hkr : k ≤ r)
    (hq : 2 ≤ q) (heven : Even q) {K M p eta : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p)
    (hpq : p ≤ (q : ℝ)) (hqp : (q : ℝ) ≤ p + 2)
    (hbudget : eta * approxMomentEnvelope (Fintype.card I) r M ^ q ≤ 1 / 2)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hclose : ProductMarginalsClose μ rho eta (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (fun x => rho x * F x) K r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) (fun x => rho x * F x)) ≤
      (8 * (1 + K) * (p + 2)) ^ (2 * k) := by
  classical
  let R := 8 * (1 + K) * (p + 2)
  have hp : 0 ≤ p := (Nat.cast_nonneg r).trans hrp
  have hR : 1 + K ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg (show 0 ≤ 1 + K by linarith) hp]
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨base, _⟩ := (FiniteProbabilityWeights.pi μ).exists_weight_ne_zero
  have main (n : ℕ) : ∀ s : ℕ, n ≤ s → (s : ℝ) ≤ p →
      eta * approxMomentEnvelope (Fintype.card I) s M ^ q ≤ 1 / 2 →
      ∀ rho F : (∀ i, X i) → ℝ, (∀ x, 0 ≤ rho x) → (∀ x, 0 ≤ F x ∧ F x ≤ M) →
      ProductMarginalsClose μ rho eta (s * (q + 1)) →
      ProductBoundedMarginals μ (fun x => rho x * F x) K s →
      Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard n) (fun x => rho x * F x)) ≤ R ^ (2 * n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hns hsp hbs rho F hrho hF hclose hbound
      by_cases hn : n = 0
      · subst n
        rw [Nat.mul_zero, pow_zero, sqrt_productANOVAEnergy_level_zero μ _ (fun x => mul_nonneg (hrho x) (hF x).1)]
        exact ProductBoundedMarginals.mean_le_one μ hbound
      · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
        by_cases hc : Fintype.card I < n
        · rw [productANOVAEnergy_level_of_card_lt μ n hc, Real.sqrt_zero]
          exact pow_nonneg hR0 _
        · have hncard : n ≤ Fintype.card I := Nat.le_of_not_gt hc
          have hI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le hn0 hncard)
          let i := Classical.choice hI
          apply approxProduct_low_degree_step μ n s q hn0 hns hq heven base ⟨i, base i⟩ hK hM heta hR
            (hlog.trans hpq) (approx_anova_moment_scale hK hp hn0 ((Nat.cast_le.mpr hns).trans hsp) hqp)
            hbs rho F hrho hF hclose hbound
          intro T hT0 hTn z hz A hAT
          have hATc : A.card ≤ T.card := Finset.card_le_card hAT
          have hTs : T.card ≤ s := hTn.trans hns
          have hAs : A.card ≤ s := hATc.trans hTs
          have hAc : A.card ≤ s * (q + 1) := hAs.trans (by nlinarith)
          obtain ⟨rho', F', hrho', hF', he, hc', hb'⟩ :=
            productNormalizedSection_density_data μ T A hAT z hz hK hM hAs hAc rho F hrho hF hclose hbound
          rw [he]
          exact ih (n - T.card) (Nat.sub_lt hn0 hT0) (s - T.card) (Nat.sub_le_sub_right hns T.card)
            ((Nat.cast_le.mpr (Nat.sub_le s T.card)).trans hsp)
            (approxMomentBudget_mono (Fintype.card I) q (Nat.sub_le s T.card) hM heta hbs)
            rho' F' hrho' hF'
            (ProductMarginalsClose.mono μ hc' (approx_section_cutoff (q := q) hATc hTs))
            (ProductBoundedMarginals.mono μ hb' (by omega))
  exact main k r hkr hrp hbudget rho F hrho hF hclose hbound

theorem approxProduct_low_degree_bound (k r q : ℕ) (hkr : k ≤ r)
    (hq : 2 ≤ q) (heven : Even q) {K M p eta : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p)
    (hpq : p ≤ (q : ℝ)) (hqp : (q : ℝ) ≤ p + 2)
    (hsmall : eta ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card I : ℝ)) ^ r * (2 + M)) ^ q)⁻¹)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hclose : ProductMarginalsClose μ rho eta (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (fun x => rho x * F x) K r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) (fun x => rho x * F x)) ≤
      (8 * (1 + K) * (p + 2)) ^ (2 * k) :=
  approxProduct_low_degree_bound_of_budget μ k r q hkr hq heven hK hM heta hrp hlog hpq hqp
    (approxMomentBudget_of_small (Fintype.card I) r q hM hsmall) rho F hrho hF hclose hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_low_degree_step (k r q : ℕ) (hkr : k ≤ r) (hq : 2 ≤ q) (heven : Even q)
    (base : ∀ i, X i) (x₀ : Sigma X) {K M R : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hR : 1 + K ≤ R) (hlog : Real.log (2 + M) ≤ (q : ℝ))
    (hcoeff : Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k ≤ R ^ (2 * k))
    (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ j : ℕ, 0 < j → j ≤ k → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - j) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard (k - j)) g) ≤ R ^ (2 * (k - j))) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f) ≤ R ^ (2 * k) := by
  have hq0 : 0 < q := by omega
  have hqr : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hqR : 0 < (q : ℝ) := by linarith
  have hqm : 0 < (q : ℝ) - 1 := by linarith
  have hp : 0 < (q : ℝ) / ((q : ℝ) - 1) := div_pos hqR hqm
  have hpq : 1 / ((q : ℝ) / ((q : ℝ) - 1)) + 1 / (q : ℝ) = 1 := by
    field_simp
    ring
  have hfcap : ∀ x, f x ≤ Real.exp (q : ℝ) := by
    intro x
    exact (hfM x).trans ((show M ≤ 2 + M by linarith).trans (Real.le_exp_of_log_le hlog))
  have hF := (FiniteProbabilityWeights.pi μ).conjugate_lp_exp_bound (q : ℝ) hqr f hf0 hfcap
    (ProductBoundedMarginals.mean_le_one μ hf)
  have hP := productANOVA_lp_bound μ k r q hkr hq0 heven base x₀ hK hM hR f hf0 hfM hf hLower
  let C := max (Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f)) (R ^ (2 * k - 1))
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hE : productANOVAEnergy μ (Finset.univ.powersetCard k) f ≤ R ^ (2 * k) * C := by
    calc
      _ ≤ finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight ((q : ℝ) / ((q : ℝ) - 1)) f *
          finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight (q : ℝ)
            (productANOVATruncation μ (Finset.univ.powersetCard k) f) :=
        productANOVA_energy_le_lp μ _ f _ _ hp hqR hpq
      _ ≤ Real.exp 1 * finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight (q : ℝ)
          (productANOVATruncation μ (Finset.univ.powersetCard k) f) :=
        mul_le_mul_of_nonneg_right hF (finiteWeightedLp_nonneg _ (FiniteProbabilityWeights.pi μ).nonneg _ _)
      _ ≤ Real.exp 1 * (((q * k : ℕ) : ℝ) ^ k * C) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos 1).le
      _ = (Real.exp 1 * ((q * k : ℕ) : ℝ) ^ k) * C := by ring
      _ ≤ R ^ (2 * k) * C := mul_le_mul_of_nonneg_right hcoeff hC
  have hR1 : 1 ≤ R := by linarith
  apply anova_bootstrap_le (E := R ^ (2 * k - 1)) (Real.sqrt_nonneg _)
    (pow_nonneg (zero_le_one.trans hR1) _)
    (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
  simpa only [Real.sq_sqrt (productANOVAEnergy_nonneg μ _ f)] using hE

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem approxProduct_low_degree_normalized_section (r q d : ℕ) (hq : 2 ≤ q) (heven : Even q)
    (T A : Finset I) (hAT : A ⊆ T) (hAr : A.card ≤ r) (hd : d ≤ r - A.card)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {K M p eta : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p) (hpq : p ≤ (q : ℝ)) (hqp : (q : ℝ) ≤ p + 2)
    (hsmall : eta ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card I : ℝ)) ^ r * (2 + M)) ^ q)⁻¹)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hclose : ProductMarginalsClose μ rho eta (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (fun x => rho x * F x) K r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard d)
      (productNormalizedSection μ T A z K (fun x => rho x * F x))) ≤
        (8 * (1 + K) * (p + 2)) ^ (2 * d) := by
  have hAc : A.card ≤ r * (q + 1) := hAr.trans (by nlinarith)
  obtain ⟨rho', F', hrho', hF', he, hc', hb'⟩ :=
    productNormalizedSection_density_data μ T A hAT z hz hK hM hAr hAc rho F hrho hF hclose hbound
  rw [he]
  apply approxProduct_low_degree_bound_of_budget μ d (r - A.card) q hd hq heven hK hM heta
    ((Nat.cast_le.mpr (Nat.sub_le r A.card)).trans hrp) hlog hpq hqp
    (approxMomentBudget_mono (Fintype.card I) q (Nat.sub_le r A.card) hM heta
      (approxMomentBudget_of_small (Fintype.card I) r q hM hsmall)) rho' F' hrho' hF'
  · exact ProductMarginalsClose.mono μ hc' (approx_section_cutoff (q := q) (le_refl A.card) hAr)
  · exact hb'

end Erdos3

end

section

namespace Erdos3.ProductCylinder

open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [LinearOrder ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
  (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)

include hμ

theorem normalized_low_degree_bound (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (c : ProductCylinder X) {j k r q : ℕ} (hc : c.1.card ≤ j) (hkr : k ≤ r)
    (hq : 2 ≤ q) (heven : Even q) {K τ η P : ℝ}
    (hK : 1 ≤ K) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + τ⁻¹) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + τ⁻¹)) ^ q)⁻¹)
    (hm : τ ≤ c.mass μ base (observedProductDensity μ p F w))
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (j + r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (normalizedSection μ base (observedProductDensity μ p F w) c) K r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (normalizedSection μ base (observedProductDensity μ p F w) c)) ≤
        (8 * (1 + K) * (P + 2)) ^ (2 * k) := by
  have hcs : c.1.card ≤ j + r * (q + 1) := by omega
  obtain ⟨rho', f', hrho', hf', he, hc'⟩ := normalized_density_data μ hμ base p F w hw c hτ hm hcs hclose
  have horder : r * (q + 1) ≤ j + r * (q + 1) - c.1.card := by omega
  have hclose' := ProductMarginalsClose.mono μ hc' horder
  have hbound' : ProductBoundedMarginals μ (fun x => rho' x * f' x) K r := by
    rw [← he]
    exact hbound
  rw [he]
  exact approxProduct_low_degree_bound μ k r q hkr hq heven hK (inv_nonneg.mpr hτ.le) hη
    hrP hlog hPq hqP hsmall rho' f' hrho' hf' hclose' hbound'

end Erdos3.ProductCylinder

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem finiteLaw_approx_low_degree (k r q : ℕ) (hkr : k ≤ r) (hq : 2 ≤ q) (heven : Even q)
    {K M p eta : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p) (hpq : p ≤ (q : ℝ)) (hqp : (q : ℝ) ≤ p + 2)
    (hsmall : eta ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card I : ℝ)) ^ r * (2 + M)) ^ q)⁻¹)
    (w F h : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hdensity : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * h x = w x * F x)
    (hbound : ProductBoundedMarginals μ h K r)
    (hclose : ∀ S : Finset I, S.card ≤ r * (q + 1) → ∀ x,
      |productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x| ≤
        eta * productFiberMass (FiniteProbabilityWeights.pi μ).weight S x) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) h) ≤
      (8 * (1 + K) * (p + 2)) ^ (2 * k) := by
  by_cases hr : r = 0
  · subst r
    have hk : k = 0 := by omega
    subst k
    have hm : 0 ≤ (FiniteProbabilityWeights.pi μ).mean h := by
      unfold FiniteProbabilityWeights.mean
      apply Finset.sum_nonneg
      intro x _
      rw [hdensity]
      exact mul_nonneg (hw x) (hF x).1
    rw [productANOVAEnergy_level_zero, Real.sqrt_sq hm, Nat.mul_zero, pow_zero]
    exact ProductBoundedMarginals.mean_le_one μ hbound
  · have hr0 : 0 < r := Nat.pos_of_ne_zero hr
    let rho := finiteWeightDensity (FiniteProbabilityWeights.pi μ) w
    have hs : ∀ x, (FiniteProbabilityWeights.pi μ).weight x = 0 → w x = 0 :=
      productLaw_supported_of_singleton_marginals μ w hw (fun i => hclose {i} (by
        simp only [Finset.card_singleton]
        have hpos := Nat.mul_pos hr0 (Nat.succ_pos q)
        exact Nat.succ_le_iff.mpr (by simpa only [Nat.succ_eq_add_one] using hpos)))
    have hd : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * rho x = w x :=
      finiteWeightDensity_mul (FiniteProbabilityWeights.pi μ) w hs
    have he : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * h x =
        (FiniteProbabilityWeights.pi μ).weight x * (rho x * F x) := by
      intro x
      rw [hdensity, ← mul_assoc, hd]
    rw [productANOVAEnergy_of_weighted_eq μ h _ he]
    apply approxProduct_low_degree_bound μ k r q hkr hq heven hK hM heta hrp hlog hpq hqp hsmall
      rho F (finiteWeightDensity_nonneg (FiniteProbabilityWeights.pi μ) w hw) hF
    · intro S hS
      exact productConditionalMean_close_of_marginal μ S rho w hd (hclose S hS)
    · intro S hS x hx
      rw [← productConditionalMean_of_weighted_eq μ h _ he S x hx]
      exact hbound S hS x hx

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [LinearOrder ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem normalizedObservedDensity_low_degree (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (scale : ℝ) (hscale : 0 < scale) {M η P : ℝ} (hM : 0 ≤ M) (hinv : scale⁻¹ ≤ M)
    {k r q : ℕ} (hkr : k ≤ r) (hq : 2 ≤ q) (heven : Even q) (hη : 0 ≤ η)
    (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + M) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + M)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (normalizedObservedDensity μ p F w scale) 1 r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (normalizedObservedDensity μ p F w scale)) ≤ (16 * (P + 2)) ^ (2 * k) := by
  obtain ⟨f, hf, he⟩ := normalizedObservedDensity_factor μ p F w hw scale hscale
  have hF : ∀ x, 0 ≤ f x ∧ f x ≤ M := fun x => ⟨(hf x).1, (hf x).2.trans hinv⟩
  have hb : ProductBoundedMarginals μ
      (fun x => observedProductDensity μ p F (fun _ => 1) x * f x) 1 r := by
    rw [← he]
    exact hbound
  rw [he]
  have h := approxProduct_low_degree_bound μ k r q hkr hq heven (by norm_num : (1 : ℝ) ≤ 1)
    hM hη hrP hlog hPq hqP hsmall (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (fun _ => zero_le_one)) hF hclose hb
  convert h using 1; norm_num

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_low_degree_bound (k r : ℕ) (hkr : k ≤ r) {K M p : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p)
    (f : (∀ i, X i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M)
    (hf : ProductBoundedMarginals μ f K r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) f) ≤
      (4 * (1 + K) * (p + 2)) ^ (2 * k) := by
  classical
  let R := 4 * (1 + K) * (p + 2)
  have hp : 0 ≤ p := (Nat.cast_nonneg r).trans hrp
  have hR : 1 + K ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg (show 0 ≤ 1 + K by linarith) hp]
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨base, _⟩ := (FiniteProbabilityWeights.pi μ).exists_weight_ne_zero
  obtain ⟨q, hq, heven, hpq, hqp⟩ := exists_even_moment_above p hp
  have main (n : ℕ) : ∀ s : ℕ, n ≤ s → (s : ℝ) ≤ p → ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K s →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard n) g) ≤ R ^ (2 * n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hns hsp g hg0 hgM hg
      by_cases hn : n = 0
      · subst n
        rw [Nat.mul_zero, pow_zero, sqrt_productANOVAEnergy_level_zero μ g hg0]
        exact ProductBoundedMarginals.mean_le_one μ hg
      · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
        by_cases hc : Fintype.card I < n
        · rw [productANOVAEnergy_level_of_card_lt μ n hc g, Real.sqrt_zero]
          exact pow_nonneg hR0 _
        · have hncard : n ≤ Fintype.card I := Nat.le_of_not_gt hc
          have hI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le hn0 hncard)
          let i := Classical.choice hI
          apply productANOVA_low_degree_step μ n s q hns hq heven base ⟨i, base i⟩ hK hM hR
            (hlog.trans hpq) (anova_moment_scale hK hp hn0 ((Nat.cast_le.mpr hns).trans hsp) hqp)
            g hg0 hgM hg
          intro j hj _ u hu0 huM hu
          exact ih (n - j) (Nat.sub_lt hn0 hj) (s - j) (Nat.sub_le_sub_right hns j)
            ((Nat.cast_le.mpr (Nat.sub_le s j)).trans hsp) u hu0 huM hu
  exact main k r hkr hrp f hf0 hfM hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [LinearOrder ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
  {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
  {K τ η P : ℝ} {j r q : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}

theorem CylinderRemovalChain.low_degree_bounds
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hK : 1 ≤ K) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hq : 2 ≤ q) (heven : Even q) (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + τ⁻¹) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + τ⁻¹)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (j + r * (q + 1)))
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), ∀ k : ℕ, k ≤ r →
      Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
        (ProductCylinder.normalizedSection μ base (observedProductDensity μ p F cf.2) cf.1)) ≤
          (8 * (1 + K) * (P + 2)) ^ (2 * k) := by
  revert hw
  induction hchain with
  | nil =>
    intro hw cf hcf
    simp only [removedCylinderWeights, List.zip_nil_left, List.not_mem_nil] at hcf
  | @cons w v cs c hsize hmass hbounded rest ih =>
    intro hw cf hcf k hk
    change cf ∈ (c, c.cut F w) :: cs.zip (removedCylinderWeights F (c.erase F w) cs) at hcf
    rcases List.mem_cons.mp hcf with hcf | hcf
    · subst cf
      rw [c.normalizedSection_cut μ base p F w]
      exact ProductCylinder.normalized_low_degree_bound μ hμ base p F w hw c hsize hk hq heven
        hK hτ hη hrP hlog hPq hqP hsmall hmass.le hclose hbounded
    · exact ih (fun z => ⟨c.erase_nonneg F w (fun x => (hw x).1) z,
        (c.erase_le F w (fun x => (hw x).1) z).trans (hw z).2⟩) cf hcf k hk

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem finiteLaw_approx_low_degree_of_marginals (k r q : ℕ) (hkr : k ≤ r)
    (hq : 2 ≤ q) (heven : Even q) {K M p eta : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hrp : (r : ℝ) ≤ p) (hlog : Real.log (2 + M) ≤ p) (hpq : p ≤ (q : ℝ)) (hqp : (q : ℝ) ≤ p + 2)
    (hsmall : eta ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card I : ℝ)) ^ r * (2 + M)) ^ q)⁻¹)
    (w F h : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hdensity : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * h x = w x * F x)
    (hbound : ProductBoundedMarginals μ h K r)
    (hzero : ∀ S : Finset I, S.card ≤ r * (q + 1) → ∀ x,
      productFiberMass (FiniteProbabilityWeights.pi μ).weight S x = 0 → productFiberMass w S x = 0)
    (hclose : ∀ S : Finset I, S.card ≤ r * (q + 1) → ∀ x,
      0 < productFiberMass (FiniteProbabilityWeights.pi μ).weight S x →
        |productFiberMass w S x / productFiberMass (FiniteProbabilityWeights.pi μ).weight S x - 1| ≤ eta) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) h) ≤
      (8 * (1 + K) * (p + 2)) ^ (2 * k) := by
  apply finiteLaw_approx_low_degree μ k r q hkr hq heven hK hM heta hrp hlog hpq hqp hsmall
    w F h hw hF hdensity hbound
  intro S hS x
  exact marginal_mass_error_of_density
    (productFiberMass_nonneg _ (FiniteProbabilityWeights.pi μ).nonneg S x)
    (hzero S hS x) (hclose S hS x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedToleranceMonotonicity
noncomputable section
namespace OAI

section

namespace Erdos3

theorem slicedPrincipalBoundaryRadius_antitone {N N' : ℕ} (hN : N ≤ N')
    {η : ℝ} (hη : 0 ≤ η) :
    slicedPrincipalBoundaryRadius N' η ≤ slicedPrincipalBoundaryRadius N η := by
  unfold slicedPrincipalBoundaryRadius
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_left hη (by positivity)
  gcongr

theorem slicedPrincipalComparisonBudget_mono {N N' m : ℕ} (hN : N ≤ N')
    {C A r r' κ κ' : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hr' : 0 < r') (hr : r' ≤ r) (hκ' : 0 < κ') (hκ : κ' ≤ κ) :
    slicedPrincipalComparisonBudget N m C A r κ ≤
      slicedPrincipalComparisonBudget N' m C A r' κ' := by
  have hri : 0 < r := hr'.trans_le hr
  have hκi : 0 < κ := hκ'.trans_le hκ
  have hi : κ⁻¹ ≤ κ'⁻¹ := inv_anti₀ hκ' hκ
  unfold slicedPrincipalComparisonBudget
  gcongr

theorem polynomialPerturbationScale_antitone {K K' M Q Q' τ : ℝ} {O O' : ℕ}
    (hK : 0 ≤ K) (hKK : K ≤ K') (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hQQ : Q ≤ Q')
    (hO : O ≤ O') :
    polynomialPerturbationScale K' M Q' τ O' ≤ polynomialPerturbationScale K M Q τ O := by
  unfold polynomialPerturbationScale
  apply min_le_min le_rfl
  apply min_le_min
  · apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    gcongr
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    gcongr

theorem slicedPrincipalC2Tolerance_antitone {N N' O O' m : ℕ} (hN : N ≤ N') (hO : O ≤ O')
    {C a δ A η : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) :
    slicedPrincipalC2Tolerance N' O' m C a δ A η ≤ slicedPrincipalC2Tolerance N O m C a δ A η := by
  let r := slicedPrincipalBoundaryRadius N η
  let r' := slicedPrincipalBoundaryRadius N' η
  have hr : 0 < r := (slicedPrincipalBoundaryRadius_spec N hη).1
  have hr' : 0 < r' := (slicedPrincipalBoundaryRadius_spec N' hη).1
  have hrr : r' ≤ r := slicedPrincipalBoundaryRadius_antitone hN hη.le
  let κ := a * δ * (δ * r) ^ m
  let κ' := a * δ * (δ * r') ^ m
  have hκ : 0 < κ := mul_pos (mul_pos ha hδ) (pow_pos (mul_pos hδ hr) _)
  have hκ' : 0 < κ' := mul_pos (mul_pos ha hδ) (pow_pos (mul_pos hδ hr') _)
  have hκκ : κ' ≤ κ := by
    dsimp only [κ, κ']
    gcongr
  exact polynomialPerturbationScale_antitone (inv_nonneg.mpr hκ.le) (inv_anti₀ hκ' hκκ)
    zero_le_one (slicedPrincipalComparisonBudget_nonneg N m hC hA hr hκ)
    (slicedPrincipalComparisonBudget_mono hN hC hA hr' hrr hκ' hκκ) hO

theorem slicedPrincipalC2Tolerance_pos_le_one (N O m : ℕ)
    {C a δ A η : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) :
    0 < slicedPrincipalC2Tolerance N O m C a δ A η ∧
      slicedPrincipalC2Tolerance N O m C a δ A η ≤ 1 := by
  let r := slicedPrincipalBoundaryRadius N η
  have hr : 0 < r := (slicedPrincipalBoundaryRadius_spec N hη).1
  have hκ : 0 < a * δ * (δ * r) ^ m := mul_pos (mul_pos ha hδ) (pow_pos (mul_pos hδ hr) _)
  have ht := polynomialPerturbationScale_spec (inv_nonneg.mpr hκ.le) zero_le_one
    (slicedPrincipalComparisonBudget_nonneg N m hC hA hr hκ) (half_pos hη) O
  exact ⟨ht.1, ht.2.1⟩

theorem slicedEndpointUniformScale_spec (N O m : ℕ)
    {a δ A η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) :
    let t := slicedPolynomialScale N O N m m 1 1 a δ A η
    0 < t ∧ t ≤ 1 ∧
      ∀ (N' O' : ℕ), N' ≤ N → O' ≤ O → ∀ s : ℝ, |s| ≤ t →
        |s| * polynomialMassC2Budget N' m 1 ≤ slicedPrincipalC2Tolerance N' O' m 1 a δ A η := by
  let ε := slicedPrincipalC2Tolerance N O m 1 a δ A η
  have hε := slicedPrincipalC2Tolerance_pos_le_one N O m zero_le_one ha hδ hA hη
  have hM : 0 ≤ polynomialMassC2Budget N m 1 := polynomialMassC2Budget_nonneg N m zero_le_one
  have ht : 0 < ε / (1 + polynomialMassC2Budget N m 1) := div_pos hε.1 (by positivity)
  have htε : ε / (1 + polynomialMassC2Budget N m 1) ≤ ε := div_le_self hε.1.le (by linarith)
  refine ⟨ht, htε.trans hε.2, ?_⟩
  intro N' O' hN hO s hs
  have hMN : polynomialMassC2Budget N' m 1 ≤ polynomialMassC2Budget N m 1 := by
    unfold polynomialMassC2Budget
    gcongr
  have hh := (le_div_iff₀ (by positivity : 0 < 1 + polynomialMassC2Budget N m 1)).mp hs
  have hsmall : |s| * polynomialMassC2Budget N m 1 ≤ ε := by nlinarith [abs_nonneg s]
  exact ((mul_le_mul_of_nonneg_left hMN (abs_nonneg s)).trans hsmall).trans
    (slicedPrincipalC2Tolerance_antitone hN hO zero_le_one ha hδ hA hη)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedSiteSections
noncomputable section
namespace OAI

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [LinearOrder ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem normalizedObservedDensity_section_low_degree (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) {scale : ℝ} (hscale : 0 < scale)
    (r q k : ℕ) (hq : 2 ≤ q) (heven : Even q)
    (T A : Finset ι) (hAT : A ⊆ T) (hAr : A.card ≤ r) (hk : k ≤ r - A.card)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {P η : ℝ} (hη : 0 ≤ η) (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + scale⁻¹) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + scale⁻¹)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (normalizedObservedDensity μ p F w scale) 1 r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (productSectionAverage μ T A z (normalizedObservedDensity μ p F w scale))) ≤
        (16 * (P + 2)) ^ (2 * k) := by
  obtain ⟨f, hf, he⟩ := normalizedObservedDensity_factor μ p F w hw scale hscale
  have hb : ProductBoundedMarginals μ
      (fun x => observedProductDensity μ p F (fun _ => 1) x * f x) 1 r := by
    rw [← he]
    exact hbound
  have h := approxProduct_low_degree_normalized_section μ r q k hq heven T A hAT hAr hk z hz
    (K := 1) le_rfl (inv_nonneg.mpr hscale.le) hη hrP hlog hPq hqP hsmall
    (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (by intro x; norm_num)) hf hclose hb
  rw [← he] at h
  have hn : productNormalizedSection μ T A z (1 : ℝ) (normalizedObservedDensity μ p F w scale) =
      productSectionAverage μ T A z (normalizedObservedDensity μ p F w scale) := by
    funext x
    simp only [productNormalizedSection, one_pow, inv_one, one_mul]
  rw [hn] at h
  have hc : (8 : ℝ) * (1 + 1) * (P + 2) = 16 * (P + 2) := by ring
  rw [hc] at h
  exact h

theorem normalizedObservedDensity_section_norm (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) {scale : ℝ} (hscale : 0 < scale)
    (T A : Finset ι) (hAT : A ⊆ T) (z : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0) {η : ℝ} (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b + A.card)) :
    Real.sqrt (productANOVAEnergy μ D
      (productSectionAverage μ T A z (normalizedObservedDensity μ p F w scale))) ≤
      scale⁻¹ * Real.sqrt (2 * (1 + η) + 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2) := by
  have he : productSectionAverage μ T A z (normalizedObservedDensity μ p F w scale) =
      (fun x => scale⁻¹ * productSectionAverage μ T A z (observedProductDensity μ p F w) x) :=
    funext (productSectionAverage_smul μ T A z scale⁻¹ (observedProductDensity μ p F w))
  rw [he, sqrt_productANOVAEnergy_smul, abs_of_nonneg (inv_nonneg.mpr hscale.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hscale.le)
  simpa only [one_pow, mul_one] using observedProductDensity_section_norm_uniform μ p F T A hAT z hz
    w zero_le_one hw hη D hcard hclose

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CappedSectionLowDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem observedProductDensity_scaled_section_low_degree {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [LinearOrder ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    {scale cap η P : ℝ} (hscale : 0 < scale) (hcap : 0 ≤ cap) (hinv : scale⁻¹ ≤ cap)
    {r q k : ℕ} (hq : 2 ≤ q) (heven : Even q)
    (T A : Finset ι) (hAT : A ⊆ T) (hAr : A.card ≤ r) (hk : k ≤ r - A.card)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (hη : 0 ≤ η) (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + cap) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + cap)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (r * (q + 1)))
    (hbound : ProductBoundedMarginals μ (normalizedObservedDensity μ p F w scale) 1 r) :
    Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (fun y => scale⁻¹ * productSectionAverage μ T A z (observedProductDensity μ p F w) y)) ≤
        (16 * (P + 2)) ^ (2 * k) := by
  obtain ⟨f, hf, he⟩ := normalizedObservedDensity_factor μ p F w hw scale hscale
  have hF : ∀ x, 0 ≤ f x ∧ f x ≤ cap := fun x => ⟨(hf x).1, (hf x).2.trans hinv⟩
  have hb : ProductBoundedMarginals μ
      (fun x => observedProductDensity μ p F (fun _ => 1) x * f x) 1 r := by
    rw [← he]
    exact hbound
  have h := approxProduct_low_degree_normalized_section μ r q k hq heven T A hAT hAr hk z hz
    (K := 1) le_rfl hcap hη hrP hlog hPq hqP hsmall
    (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (fun _ => zero_le_one)) hF hclose hb
  rw [← he] at h
  have hn : productNormalizedSection μ T A z (1 : ℝ) (normalizedObservedDensity μ p F w scale) =
      (fun y => scale⁻¹ * productSectionAverage μ T A z (observedProductDensity μ p F w) y) := by
    funext y
    simp only [productNormalizedSection, one_pow, inv_one, one_mul]
    exact productSectionAverage_smul μ T A z scale⁻¹ (observedProductDensity μ p F w) y
  rw [hn] at h
  have hc : (8 : ℝ) * (1 + 1) * (P + 2) = 16 * (P + 2) := by ring
  rw [hc] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CylinderUniformSections
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem CylinderRemovalChain.uniform_section_bounds {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [LinearOrder ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ η P : ℝ} {j r q b : ℕ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hK : 1 ≤ K) (hτ : 0 < τ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hq : 2 ≤ q) (heven : Even q)
    (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + τ⁻¹) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + τ⁻¹)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η
      (max (j + r * (q + 1)) (2 * b + j)))
    (herr : 2 * η * ((lowDegreeCoordinateSets ι b).card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    ∀ cf ∈ cs.zip (removedCylinderWeights F w cs),
      (∀ k, k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
        (ProductCylinder.normalizedSection μ base (observedProductDensity μ p F cf.2) cf.1)) ≤
          (8 * (1 + K) * (P + 2)) ^ (2 * k)) ∧
      Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b)
        (ProductCylinder.normalizedSection μ base (observedProductDensity μ p F cf.2) cf.1)) ≤ 3 * τ⁻¹ := by
  have hlo := hchain.low_degree_bounds hμ hK hτ hη0 hq heven hrP hlog hPq hqP hsmall
    (ProductMarginalsClose.mono μ hclose (le_max_left _ _)) hw
  intro cf hcf
  refine ⟨hlo cf hcf, ?_⟩
  obtain ⟨hsize, hmass⟩ := hchain.removed_size_mass cf hcf
  have hweight : ∀ z, 0 ≤ cf.2 z ∧ cf.2 z ≤ 1 :=
    removedCylinderWeights_bounds F w cs (fun z => (hw z).1) (fun z => (hw z).2)
      (List.of_mem_zip hcf).2
  have hz : (FiniteProbabilityWeights.pi μ).weight (cf.1.assignment base) ≠ 0 :=
    (Finset.prod_pos (fun i _ => hμ i (cf.1.assignment base i))).ne'
  have hinv : (cf.1.mass μ base (observedProductDensity μ p F cf.2))⁻¹ ≤ τ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hτ hmass.le
  exact observedProductDensity_scaled_section_norm μ p F cf.2 hweight (hτ.trans hmass) hinv
    cf.1.1 cf.1.1 le_rfl (cf.1.assignment base) hz hη0 hη1 _
    (fun S hS => (mem_lowDegreeCoordinateSets ι b S).mp hS)
    (ProductMarginalsClose.mono μ hclose (by omega)) herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedSpatialWitnessWidth
noncomputable section
namespace OAI

section

namespace Erdos3

private theorem witness_width_power_lower {P : ℝ} (hP : 0 ≤ P) {C : ℕ} (hC : 2 ≤ C) :
    4 * P + 3 ≤ (P + C) ^ C := by
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hbase : 1 ≤ P + C := by linarith
  calc
    _ ≤ (P + 2) ^ 2 := by nlinarith [sq_nonneg P]
    _ ≤ (P + C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ hbase hC

private theorem eight_le_exp_three : (8 : ℝ) ≤ Real.exp 3 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 3
  have he : Real.exp (3 : ℝ) = Real.exp (1 : ℝ) ^ 3 := by
    simp
  rw [he]
  norm_num at h3 ⊢
  exact h3

theorem spatial_witness_width_of_exp_size
    {P ρ H V d W : ℝ} {C : ℕ} (hP : 0 ≤ P) (hC : 2 ≤ C)
    (hρ : 0 < ρ) (hρinv : 1 / ρ ≤ Real.exp P)
    (hH : Real.exp ((P + C) ^ C) ≤ H) (hV : ρ * H ≤ V)
    (hd : 0 < d) (hdexp : d ≤ Real.exp P)
    (hLip : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hW : 0 ≤ W) (hWexp : W ≤ Real.exp P) :
    8 * (probabilityProfileLipschitz : ℝ) * W ≤ V / d := by
  have hquot : (8 * (probabilityProfileLipschitz : ℝ) * W * d) / ρ ≤ H := by
    calc
      _ = 8 * (probabilityProfileLipschitz : ℝ) * W * d * (1 / ρ) := by ring
      _ ≤ 8 * Real.exp P * Real.exp P * Real.exp P * Real.exp P := by
        gcongr
      _ = 8 * Real.exp (4 * P) := by
        have he : Real.exp (4 * P) = Real.exp P ^ 4 := by
          simpa using Real.exp_nat_mul P 4
        rw [he]
        ring
      _ ≤ Real.exp 3 * Real.exp (4 * P) :=
        mul_le_mul_of_nonneg_right eight_le_exp_three (Real.exp_nonneg _)
      _ = Real.exp (4 * P + 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((P + C) ^ C) := Real.exp_le_exp.mpr (witness_width_power_lower hP hC)
      _ ≤ H := hH
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ H * ρ := (div_le_iff₀ hρ).mp hquot
    _ = ρ * H := mul_comm _ _
    _ ≤ V := hV

theorem residueProfileWidth_witness_floor_of_exp_size {K X : Type*}
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x) (V : K × X → ℝ)
    {P ρ H W : ℝ} {C : ℕ} (hP : 0 ≤ P) (hC : 2 ≤ C)
    (hρ : 0 < ρ) (hρinv : 1 / ρ ≤ Real.exp P)
    (hH : Real.exp ((P + C) ^ C) ≤ H) (hV : ∀ z, ρ * H ≤ V z)
    (hstrideExp : ∀ x, (stride x : ℝ) ≤ Real.exp P)
    (hLip : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hW : 0 ≤ W) (hWexp : W ≤ Real.exp P) :
    ∀ z, 8 * (probabilityProfileLipschitz : ℝ) * W ≤ residueProfileWidth stride V z := by
  intro z
  exact spatial_witness_width_of_exp_size hP hC hρ hρinv hH (hV z)
    (by exact_mod_cast hstride z.2) (hstrideExp z.2) hLip hW hWexp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ArbitraryStepPrescribedBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem arbitraryStep_prescribed_product_dvd (Pr : Finset ℕ)
    (hprime : ∀ p ∈ Pr, p.Prime) (step : ℕ) :
    (∏ p : Pr, p.val ^ padicValNat p.val step) ∣ step := by
  rw [Finset.prod_coe_sort Pr (fun p : ℕ => p ^ padicValNat p step)]
  have hprod : (∏ p ∈ Pr, p ^ padicValNat p step) =
      ∏ p ∈ Pr, p ^ step.factorization p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_def step (hprime p hp), Nat.padicValNat_def]
  rw [hprod]
  exact selected_factorization_product_dvd Pr step

theorem arbitraryStep_prescribed_product_le (Pr : Finset ℕ)
    (hprime : ∀ p ∈ Pr, p.Prime) {step : ℕ} (hstep : 0 < step) :
    (∏ p : Pr, p.val ^ padicValNat p.val step) ≤ step :=
  Nat.le_of_dvd hstep (arbitraryStep_prescribed_product_dvd Pr hprime step)

theorem arbitraryStep_prescribed_product_cast_le (Pr : Finset ℕ)
    (hprime : ∀ p ∈ Pr, p.Prime) {step : ℕ} (hstep : 0 < step) :
    ((∏ p : Pr, p.val ^ padicValNat p.val step : ℕ) : ℝ) ≤ step := by
  exact_mod_cast arbitraryStep_prescribed_product_le Pr hprime hstep

theorem arbitraryStep_prescribed_product_exp_le (Pr : Finset ℕ)
    (hprime : ∀ p ∈ Pr, p.Prime) {step : ℕ} (hstep : 0 < step)
    {cost : ℝ} (hcost : (step : ℝ) ≤ 2 * Real.exp cost) :
    ((∏ p : Pr, p.val ^ padicValNat p.val step : ℕ) : ℝ) ≤
      Real.exp (cost + 1) := by
  calc
    _ ≤ (step : ℝ) := arbitraryStep_prescribed_product_cast_le Pr hprime hstep
    _ ≤ 2 * Real.exp cost := hcost
    _ ≤ Real.exp 1 * Real.exp cost :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
        (Real.exp_pos cost).le
    _ = Real.exp (cost + 1) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.OutsideProductTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem conditioningCoreSupports_map_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (B : ℕ) :
    conditioningCoreSupports K B =
      (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card)).map
        (Finset.mapEmbedding (Function.Embedding.subtype (fun i => i ∉ K))).toEmbedding := by
  classical
  ext S
  constructor
  · intro hS
    have hs : S ⊆ Kᶜ ∧ S.card ≤ B - K.card := by
      simpa only [conditioningCoreSupports, Finset.mem_filter, Finset.mem_powerset] using hS
    let U := S.subtype (fun i => i ∉ K)
    have hu : U.map (Function.Embedding.subtype (fun i => i ∉ K)) = S :=
      Finset.subtype_map_of_mem (fun i hi => Finset.mem_compl.mp (hs.1 hi))
    have hc : U.card = S.card := by rw [← hu, Finset.card_map]
    apply Finset.mem_map.mpr
    refine ⟨U, (mem_lowDegreeCoordinateSets _ _ U).mpr (by rw [hc]; exact hs.2), ?_⟩
    exact hu
  · intro hS
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hS
    change U.map (Function.Embedding.subtype (fun i => i ∉ K)) ∈ conditioningCoreSupports K B
    simp only [conditioningCoreSupports, Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
    refine ⟨?_, (mem_lowDegreeCoordinateSets _ _ U).mp hU⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_compl.mpr j.property

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem lowDegreeCoordinateSets_filter_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (b : ℕ) :
    (lowDegreeCoordinateSets ι b).filter (fun S => S ⊆ Kᶜ) = conditioningCoreSupports K (b + K.card) := by
  ext S
  have hb : b + K.card - K.card = b := by omega
  simp only [Finset.mem_filter, mem_lowDegreeCoordinateSets, conditioningCoreSupports,
    Finset.mem_powerset, hb]
  exact and_comm

theorem productANOVAEnergy_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (K : Finset ι) (base : ∀ i, X i) (b : ℕ) (f : (∀ i : {i // i ∉ K}, X i.val) → ℝ) :
    productANOVAEnergy μ (lowDegreeCoordinateSets ι b) (fun x => f (fun i => x i.val)) =
      productANOVAEnergy (fun i : {i // i ∉ K} => μ i.val)
        (lowDegreeCoordinateSets {i // i ∉ K} b) f := by
  have hd : ProductDependsOn Kᶜ (fun x => f (fun i : {i // i ∉ K} => x i.val)) := by
    intro x y hxy
    exact congrArg f (funext (fun i => hxy i.val (Finset.mem_compl.mpr i.property)))
  rw [productANOVAEnergy_of_depends_filter μ Kᶜ _ hd, lowDegreeCoordinateSets_filter_outside,
    conditioningCoreSupports_map_outside]
  have hb : b + K.card - K.card = b := by omega
  rw [hb]
  exact productANOVAEnergy_embedding μ (Function.Embedding.subtype (fun i => i ∉ K)) base _ f

theorem productTruncatedPairing_outside_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
    (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i)) (K : Finset ι)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i) (B : ℕ)
    (f : (∀ i : {i // i ∉ K}, X i.val) → ℝ) (g : (∀ i : {i // i ∉ K}, Y i.val) → ℝ) :
    productTruncatedPairing c (conditioningCoreSupports K B)
      (fun x => f (fun i => x i.val)) (fun y => g (fun i => y i.val)) =
      productTruncatedPairing (fun i : {i // i ∉ K} => c i.val)
        (lowDegreeCoordinateSets {i // i ∉ K} (B - K.card)) f g := by
  rw [conditioningCoreSupports_map_outside]
  exact productTruncatedPairing_embedding c (Function.Embedding.subtype (fun i => i ∉ K)) baseX baseY _ f g

end Erdos3

end

end OAI
end

