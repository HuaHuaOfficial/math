import ResearchSupport.GRHSource.Lib.General.LinearAlgebra.SmoothMatrices
import ResearchSupport.GRHSource.Lib.Weil.Fock.MixedFockModel

set_option maxHeartbeats 8000000

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: for ξ rapid, τ smooth of compact support and u smooth with unitary values, the vectors
τ(x)ω₀(u(x))ξ are the slices of one rapid vector. -/

open Continuous Complex ContDiff ContinuousLinearMap ENNReal Finset Matrix MeasureTheory Real
  Heisenberg.IsVacuum Norms.Elementwise

private lemma compact_real_exponent {ι ι' p : Type} [Fintype ι] [Fintype ι'] [Fintype p]
    (ε' : ι' → ℤˣ) {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) :
    ∃ q : ((ι → ℂ) × (ι' → ℂ)) × EuclideanSpace ℂ p → ℂ,
      (∀ z, cexp (q z) = (realHeisOp (A z.2 z.1.1) vacVector : fockSpace ε') z.1.2) ∧
      ContDiff ℝ ∞ q ∧ ∀ (r : ℝ) t x, q (r • t, x) = q (t, x) * .ofReal r ^ 2 := by
  let e (a w : ι' → ℂ) : ℂ := (star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2 +
    -(star (w - a) ⬝ᵥ (w - a)) / 2
  refine ⟨fun z ↦ e (A z.2 z.1.1) z.1.2, ?_, ?_, ?_⟩
  · intro z
    unfold e
    rw [Complex.exp_add, heisOp_apply] <;> rfl
  · simp only [e, dotProduct, Pi.star_apply, RCLike.star_def, mulVec, Pi.sub_apply, star_sub]
    fun_prop
  · intro r t x
    simp [e, mulVec_smul, star_trivial, field]

private lemma compact_rapid_fourier {ι ι' p : Type} [Fintype ι] [Fintype ι'] [Fintype p]
    {ε : ι → ℤˣ} (ε' : ι' → ℤˣ) {d : EuclideanSpace ℂ p → ℂ} (hd : ContDiff ℝ ∞ d)
    (hc : HasCompactSupport d)
    {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ} (hA : ContDiff ℝ ∞ A)
    {ξ : fockSpace ε} (hξ : IsRapidDatum ξ) (k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ))
    (N : ℕ) :
    ∫⁻ z : (ι → ℂ) × EuclideanSpace ℂ p,
      weightedNorm N (realHeisOp (k z.2) (FourierTransform.fourier
        (fun x : EuclideanSpace ℂ p ↦ d x • ξ z.1 •
          (realHeisOp (A x z.1) vacVector : fockSpace ε')) z.2))
      ∂(realMeasure ι).prod volume ≠ ⊤ := by
  have ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (continuousOn (f := A) (by fun_prop))
  let G y x : fockSpace ε' := d x • ξ y • realHeisOp (A x y) vacVector
  have iG y : Integrable (G y) := hc.smul_right.integrable
  obtain ⟨q, eq, hq, hr⟩ := compact_real_exponent ε' hA
  have ⟨r', J'⟩ : (@volume (EuclideanSpace ℂ p)).HasTemperateGrowth := inferInstance
  have ⟨C, H⟩ :=
    exists_pow_mul_norm_fourier_le hc (r' + ⌈‖k‖⌉₊ * N) (c := fun z ↦ d z.2) (by fun_prop) hq fun _ ↦
    image_eq_zero_of_notMem_tsupport
  let m := 2 * (r' + ⌈‖k‖⌉₊ * N) + (realMeasure ι').integrablePower + N
  have K := ((((integrable_toReal_of_lintegral_ne_top (by fun_prop) (hξ m)).const_mul (rexp (m ^ 2)
    * (1 + |B|) ^ m)).const_mul C).mul_prod J').mul_prod
    (realMeasure ι').integrable_pow_neg_integrablePower
  apply (K.2.trans_le' _).ne
  grw [lintegral_prod _ K.1.enorm, weightedNorm_realHeisOp_le, (weightedNorm_eq ..).le,
    lintegral_const_mul_le]
  gcongr with ⟨y, b⟩ w
  simp (disch := finiteness) [↓← toReal_le_toReal, toReal_add, abs_of_pos, ← mul_assoc _ _ ‖_‖]
  let ρ := 1 + ‖y‖ + ‖w‖
  have o : ρ ≠ 0 := by positivity
  grw [le_opNorm, Nat.le_ceil ‖k‖, one_add_le_pow_of_two_add_nonneg (by bound), (by bound : 1 +
    ‖w‖ ≤ ρ), ← le_abs_self, ← div_mul_cancel₀ (C * _) (pow_ne_zero m o), ← mul_div,
    ← H b (ρ⁻¹ • (y, w)) (ρ⁻¹ ^ 2) _ ?_ (by simpa) fun x h ↦ (le_div_iff₀' (by positivity)).2 ?_]
  erw [← valueAt_apply, ← integral_comp_comm _ (by simp [*] <;> exact iG y)]
  simp [G, ↓hr, o, eq, fourier_eq, Circle.smul_def, m, field, pow_add,
    pow_mul, mul_left_comm _ (ξ _), mul_pow]
  simp [norm_smul, field]; clear * -; grind [norm_nonneg]
  simpa [↓hr, eq, mul_assoc, ← mul_pow, o] using
    pow_mul_realVac_le m (by unfold ρ; grw [← sub_nonneg,
    norm_le_norm_sub_add w (A x y), le_opNorm, hB x h, le_abs_self B]; ring; bound)

private lemma compact_slice_char {p : Type} [Fintype p] (x : p → ℂ) (b : EuclideanSpace ℂ p) :
    ((realHeis 1).β (x + x) ((-↑π * Complex.I) • b.ofLp) : ℂ) =
      (fourierChar (inner ℝ b (.toLp 2 x)) : ℂ) := by
  simp [realHeis, fourierChar, PiLp.inner_apply, -neg_mul, dotProduct, mul_sum,
    ← sum_sub_distrib, -mul_re, re_eq_add_conj]
  simp only [Finset.sum_div, Finset.sum_mul]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)

private lemma compact_inverse_slice {ι ι' p : Type} [Fintype ι] [Fintype ι'] [Fintype p]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} (h : MixedModel ε' ε p) (x : p → ℂ)
    {k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ)}
    (hk : ∀ b, (k b).ofLp = h.K *ᵥ ((-↑π * Complex.I) • b.ofLp))
    (G : EuclideanSpace ℂ p → fockSpace ε') (hG : Continuous G) (iG : Integrable G)
    (hm : AEStronglyMeasurable (FourierTransform.fourier G) volume)
    (hy : Integrable fun b ↦ realHeisOp (k b) (FourierTransform.fourier G b)) :
    (∫ b, h.slice x (realHeisOp (k b) (FourierTransform.fourier G b))) =
      h.slice x (G (.toLp 2 x)) := by
  let χ (b : EuclideanSpace ℂ p) : Circle := fourierChar (inner ℝ b (.toLp 2 x))
  have iF : Integrable (FourierTransform.fourier G) := hy.mono hm (by simp)
  have hK (c : p → ℂ) (v : fockSpace ε') :
      h.slice x (realHeisOp (h.K *ᵥ c) v) =
        (realHeis 1).β (x + x) c • h.slice x v := by
    simpa [two_mul] using h.slice_realHeisOp x 0 0 c v
  calc
    _ = ∫ b, h.slice x (χ b • FourierTransform.fourier G b) := by
      congr 1 with b : 1
      simp only [χ, hk, hK, Circle.smul_def, map_smul, compact_slice_char]
    _ = h.slice x (∫ b, χ b • FourierTransform.fourier G b) :=
      (h.slice x).integral_comp_comm (iF.mono (by unfold χ; fun_prop) (by simp [χ]))
    _ = _ := by
      change h.slice x (∫ b, fourierChar (inner ℝ b (.toLp 2 x)) • FourierTransform.fourier G b) = _
      rw [← fourierInv_eq, fourierInv_fourier_eq hG iG iF]

private lemma compact_general_slice {ι ι' p : Type} [Fintype ι] [Fintype ι'] [Fintype p]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} (h : MixedModel ε' ε p)
    {d : EuclideanSpace ℂ p → ℂ} (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d)
    {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ} (hA : ContDiff ℝ ∞ A)
    {ξ : fockSpace ε} (hξ : IsRapidDatum ξ) (k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ))
    (hk : ∀ b, (k b).ofLp = h.K *ᵥ ((-↑π * Complex.I) • b.ofLp)) :
    ∃ Φ, IsRapidDatum Φ ∧ ∀ x, h.slice x Φ =
      ∫ y, h.slice x (d (.toLp 2 x) • ξ y • realHeisOp (A (.toLp 2 x) y) vacVector)
        ∂realMeasure ι := by
  let G y x : fockSpace ε' := d x • ξ y • realHeisOp (A x y) vacVector
  have iG y : Integrable (G y) := hc.smul_right.integrable
  have mF : StronglyMeasurable (Function.uncurry (FourierTransform.fourier <| G ·)) :=
    .integral_prod_right (stronglyMeasurable (by simp; fun_prop))
  let F (z : (ι → ℂ) × EuclideanSpace ℂ p) : fockSpace ε' :=
    realHeisOp (k z.2) (FourierTransform.fourier (G z.1) z.2)
  have hm (N : ℕ) : ∫⁻ z, weightedNorm N (F z) ∂(realMeasure ι).prod volume ≠ ⊤ :=
    compact_rapid_fourier ε' hd hc hA hξ k N
  have hF : AEStronglyMeasurable F ((realMeasure ι).prod volume) :=
    comp_aestronglyMeasurable₂ (g := (realHeisOp <| k ·.2)) (by fun_prop)
      aestronglyMeasurable_id mF.aestronglyMeasurable
  obtain ⟨hI, hR⟩ := isRapidDatum_integral hF hm
  refine ⟨∫ z, F z ∂(realMeasure ι).prod volume, hR, fun x ↦ ?_⟩
  have h_inv (y : ι → ℂ) (hy : Integrable fun b ↦ F (y, b)) :
      (∫ b, h.slice x (F (y, b))) = h.slice x (G y (.toLp 2 x)) :=
    compact_inverse_slice h x hk (G y) (by fun_prop) (iG y)
      mF.of_uncurry_left.aestronglyMeasurable hy
  rw [← integral_comp_comm _ hI, integral_prod _ (by fun_prop),
    integral_congr_ae (hI.prod_right_ae.mono h_inv)]

/-- For τ smooth of compact support, unitary u(x) depending smoothly on x, and ξ rapid, some
rapid vector Φ has value τ(x)ω₀(u(x))ξ at every x in the mixed model. -/
lemma MixedModel.exists_section {ι ι'} [Fintype ι] [Fintype ι'] {ε : ι → _} {ε' : ι' → _}
    {p : Type} [Fintype p] (h : MixedModel ε' ε p) {τ : _ → ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hc : HasCompactSupport τ) {u : _ → _} (hu : ContDiff ℝ ∞ fun x ↦ (u x).1.1) {ξ}
    (hξ : IsRapidDatum ξ) : ∃ Φ, IsRapidDatum Φ ∧ ∀ x, h.slice x Φ = τ x • realWeil (u x) ξ := by
  set S : (p → ℂ) → Matrix ι ι ℂ := fun x ↦ (u x).1.1
  let k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ) := ((-π * Complex.I) • h.K.toLpLin 2 ⊤).toContinuousLinearMap
  let d (x : EuclideanSpace ℂ p) : ℂ :=
    τ x * (star (principalMinor (S x) (ε · = -1)) * (star x ⬝ᵥ x).exp)
  have hc : HasCompactSupport d := (hc.comp_homeomorph (PiLp.homeomorph ..)).mul_right
  let A (x : EuclideanSpace ℂ p) : (ι → ℂ) →L[ℝ] ι' → ℂ := (mulVecBilin ℝ ℝ).toContinuousBilinearMap (h.I * S x)
  have hd : ContDiff ℝ ∞ d := by
    simp [d, principalMinor, dotProduct, det_apply, toSquareBlockProp]; fun_prop
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hk (b : EuclideanSpace ℂ p) : (k b).ofLp = h.K *ᵥ ((-↑π * Complex.I) • b.ofLp) := by
    simp [k, ← mulVec_smul, mulVec_neg]
  obtain ⟨Φ, hΦ, eq⟩ := compact_general_slice h hd hc hA hξ k hk
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  rw [eq]
  have hI' (w : ι → ℂ) (v : fockSpace ε') :
      h.slice x (realHeisOp (h.I *ᵥ w) v) = realHeisOp w (h.slice x v) := by
    simpa using h.slice_realHeisOp x 0 w 0 v
  simp [d, A, ← integral_smul, weilRep, Heisenberg.Rep.integrated_apply,
    hI', h.slice_vac, smul_smul, ← mulVec_mulVec, mul_assoc, Complex.exp_neg, mul_left_comm]
  rfl

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
