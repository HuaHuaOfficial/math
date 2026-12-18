import PageLandau
-- Adapted sections of lixiang90/AnalyticNumberTheory-Lean.
namespace AnalyticNumberTheory.RiemannZeta
theorem riemannZeta_ne_zero_of_one_le_re_bridge {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  _root_.riemannZeta_ne_zero_of_one_le_re hs

end AnalyticNumberTheory.RiemannZeta
open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions

section
variable {q : ℕ}
def IsPrincipal (χ : DirichletCharacter ℂ q) : Prop :=
  χ = 1

/-- Equivalence between `IsPrincipal χ` and `χ = 1`. -/
@[simp]
theorem isPrincipal_iff {χ : DirichletCharacter ℂ q} : IsPrincipal χ ↔ χ = 1 :=
  Iff.rfl
theorem char_nat_ne_zero_iff_coprime (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ n ≠ 0 ↔ Nat.Coprime n q := by
  rw [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime]

/-- `χ (n : ℕ) = 0` if and only if `¬ Nat.Coprime n q`. -/
theorem char_nat_eq_zero_iff_not_coprime (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ n = 0 ↔ ¬ Nat.Coprime n q := by
  rw [← (char_nat_ne_zero_iff_coprime χ n).not, ne_eq, not_not]

/-- Norm of `χ a` equals `1` whenever `a : ZMod q` is a unit. -/
theorem norm_char_eq_one_of_isUnit (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    ‖χ a‖ = 1 := by
  simpa using χ.unit_norm_eq_one ha.unit

/-- Norm of `χ n` equals `1` whenever `Nat.Coprime n q`. -/
theorem norm_char_eq_one_of_coprime (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : Nat.Coprime n q) :
    ‖χ n‖ = 1 :=
  norm_char_eq_one_of_isUnit χ ((ZMod.isUnit_iff_coprime n q).mpr hn)
theorem star_char_apply (χ : DirichletCharacter ℂ q) (a : ZMod q) : star (χ a) = χ⁻¹ a :=
  MulChar.star_apply' χ a
theorem isComplexChar_iff_not_isReal (χ : DirichletCharacter ℂ q) :
    IsComplexChar χ ↔ ¬ IsReal χ := by
  rw [IsComplexChar, isReal_iff_sq_eq_one]
theorem trichotomy (χ : DirichletCharacter ℂ q) :
    IsPrincipal χ ∨ IsQuadratic χ ∨ IsComplexChar χ := by
  by_cases h1 : χ = 1
  · exact Or.inl h1
  · by_cases h2 : χ ^ 2 = 1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)

end
theorem LFunction_one_eq_mul_riemannZeta {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
  DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
private lemma term_three_four_one_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (_hσ : 1 < σ) (t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re +
        4 * (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re +
        (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow_re : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
  have hterm_zeta : (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re = Λ n * (n : ℝ) ^ (-σ) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsplit1 : (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℂ)) + (-(t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hnc, hpow_re]
  have hsplit2 : (n : ℂ) ^ (-((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ 2 := by
    have h2 : -((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
        (-(σ : ℂ)) + ((-(t : ℂ) * I) + (-(t : ℂ) * I)) := by push_cast; ring
    rw [h2, Complex.cpow_add _ _ hnc, Complex.cpow_add _ _ hnc, hpow_re, sq]
  let u : ℂ := χ n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hterm_chi : (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re =
      Λ n * (n : ℝ) ^ (-σ) * u.re := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hsplit1]
    have heq : χ n * (Λ n : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * u := by
      dsimp only [u]
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
  have hterm_chi2 : (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (u ^ 2).re := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hsplit2]
    have hsq : (χ ^ 2) n = (χ n) ^ 2 := by simp [sq]
    have heq : (χ ^ 2) n * (Λ n : ℂ) *
        ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ 2) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (u ^ 2) := by
      rw [hsq]
      dsimp only [u]
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
  rw [hterm_zeta, hterm_chi, hterm_chi2]
  have hfac_nn : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
  have htrig : 0 ≤ 3 + 4 * u.re + (u ^ 2).re := by
    by_cases hcop : Nat.Coprime n q
    · have h1 : ‖χ n‖ = 1 := norm_char_eq_one_of_coprime χ hcop
      have h2 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
        rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
      have h2' : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by simpa [neg_mul] using h2
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_mul, h1, h2, mul_one]
      have hsq_sum : u.re ^ 2 + u.im ^ 2 = 1 := by
        have hns : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
        rw [Complex.normSq_apply, hu, one_pow, ← sq, ← sq] at hns
        exact hns
      have hu2_re : (u ^ 2).re = 2 * u.re ^ 2 - 1 := by
        rw [sq, Complex.mul_re]
        linarith
      rw [hu2_re]
      nlinarith
    · have h0 : χ n = 0 := (char_nat_eq_zero_iff_not_coprime χ n).2 hcop
      simp [u, h0]
  have hcombine : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * u.re) +
      Λ n * (n : ℝ) ^ (-σ) * (u ^ 2).re =
      (Λ n * (n : ℝ) ^ (-σ)) * (3 + 4 * u.re + (u ^ 2).re) := by ring
  rw [hcombine]
  exact mul_nonneg hfac_nn htrig

/-- The classical 3-4-1 trigonometric inequality for logarithmic derivatives on `1 < σ`:
`0 ≤ 3 Re(-ζ'/ζ(σ)) + 4 Re(-L'/L(σ + i t, χ)) + Re(-L'/L(σ + 2 i t, χ²))`. -/
theorem three_four_one_neg_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta σ / riemannZeta σ).re +
        4 * (-deriv (DirichletCharacter.LFunction χ) (σ + t * I) /
          DirichletCharacter.LFunction χ (σ + t * I)).re +
        (-deriv (DirichletCharacter.LFunction (χ ^ 2)) (σ + (2 * t : ℝ) * I) /
          DirichletCharacter.LFunction (χ ^ 2) (σ + (2 * t : ℝ) * I)).re := by
  have h0 := neg_logDeriv_riemannZeta_eq_LSeries (s := (σ : ℂ)) (by simpa using hσ)
  have h1 := neg_logDeriv_LFunction_eq_LSeries χ (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  have h2 := neg_logDeriv_LFunction_eq_LSeries (χ ^ 2) (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)
    (by simpa using hσ)
  rw [h0.2, h1.2, h2.2]
  have hs0 : Summable (fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re) :=
    (Complex.reCLM.summable h0.1)
  have hs1 : Summable (fun n ↦ (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re) :=
    (Complex.reCLM.summable h1.1)
  have hs2 : Summable (fun n ↦ (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ))
      (σ + (2 * t : ℝ) * I) n).re) :=
    (Complex.reCLM.summable h2.1)
  have hre0 : (LSeries (fun k ↦ (Λ k : ℂ)) σ).re =
      ∑' n, (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h0.1
  have hre1 : (LSeries (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I)).re =
      ∑' n, (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h1.1
  have hre2 : (LSeries (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I)).re =
      ∑' n, (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h2.1
  rw [hre0, hre1, hre2, ← hs0.tsum_mul_left 3, ← hs1.tsum_mul_left 4,
    ← (hs0.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  exact tsum_nonneg fun n ↦ term_three_four_one_nonneg χ hσ t n

private lemma differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z : ℂ ↦ star (f (star z))) := by
  intro z
  have hfz : HasDerivAt f (deriv f (star z)) (star z) := (hf (star z)).hasDerivAt
  have ho_star : (fun w : ℂ ↦ star (f (star w)) - star (f (star z)) -
      (w - z) • star (deriv f (star z))) =o[𝓝 z] (fun w : ℂ ↦ w - z) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' := Asymptotics.isLittleO_iff.mp hfz.isLittleO hc
    filter_upwards [(continuous_star.continuousAt.tendsto : Tendsto star (𝓝 z) (𝓝 (star z))).eventually hc'] with w hw
    have h1 : ‖star (f (star w)) - star (f (star z)) - (w - z) • star (deriv f (star z))‖ =
        ‖f (star w) - f (star z) - (star w - star z) • deriv f (star z)‖ := by
      rw [show star (f (star w)) - star (f (star z)) - (w - z) • star (deriv f (star z)) =
          star (f (star w) - f (star z) - (star w - star z) • deriv f (star z)) by
        simp [smul_eq_mul, star_sub, star_mul, mul_comm]]
      exact norm_star _
    have h2 : ‖star w - star z‖ = ‖w - z‖ := by
      rw [← star_sub, norm_star]
    rwa [h1, ← h2]
  exact ((hasDerivAt_iff_isLittleO).2 ho_star).differentiableAt

/-- Conjugation symmetry `L(s̄, χ) = conj (L(s, χ))` for every real non-principal
Dirichlet character `χ`. -/
theorem LFunction_conj_of_isReal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal : IsReal χ) (s : ℂ) :
    DirichletCharacter.LFunction χ (star s) = star (DirichletCharacter.LFunction χ s) := by
  have hstar_eq : star χ = χ := (isReal_iff_star_eq χ).mp hreal
  have hf1 : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hf2 : Differentiable ℂ (fun z : ℂ ↦ star (DirichletCharacter.LFunction χ (star z))) :=
    differentiable_conj_conj hf1
  have hagree : ∀ w ∈ {z : ℂ | 1 < z.re},
      DirichletCharacter.LFunction χ w = star (DirichletCharacter.LFunction χ (star w)) := by
    intro w hw
    have hw' : 1 < (star w).re := by simpa using hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw,
      DirichletCharacter.LFunction_eq_LSeries χ hw']
    have hconj : star (∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ n) (star w) n) =
        ∑' n : ℕ, star (LSeries.term (fun n : ℕ ↦ χ n) (star w) n) := by
      simpa using Complex.conjCLE.map_tsum (f := fun n : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) (star w) n)
    rw [LSeries, LSeries, hconj]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have harg : Complex.arg (n : ℂ) ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn_pos.le]
      exact Real.pi_ne_zero.symm
    have hcpow : star ((n : ℂ) ^ (star w)) = (n : ℂ) ^ w := by
      have hc := Complex.cpow_conj (n : ℂ) (star w) harg
      simpa using hc.symm
    have hchi : star (χ n) = χ n := by
      have := congr_arg (fun ψ : DirichletCharacter ℂ q ↦ ψ n) hstar_eq
      simpa [star_char_apply] using this
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, star_div₀, hchi, hcpow]
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ star (DirichletCharacter.LFunction χ (star z)) := by
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact hagree w hw
  have heq := (hf1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf2.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  simpa using (congr_arg star (heq (Set.mem_univ s))).symm


open OAI.LargePrimeGaps in
theorem norm_zetaOne_re_ge_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → ‖zetaOne s‖ ≤ C * (|s.im| + 3) ^ 2 := by

  refine ⟨4,by norm_num,fun s hs hs' => ?_⟩
  by_cases h : s = 1
  · subst s
    norm_num
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at hb
  rw [norm_one,mul_one] at hb
  have hn : ‖s‖ ≤ |s.im| + 2 := by
    have ht := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hp] at ht
    linarith
  have hd : ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    rw [div_le_iff₀ hp]
    nlinarith [abs_nonneg s.im]
  have ht : ‖s-1‖ ≤ |s.im|+3 := by linarith [norm_sub_le s 1,norm_one (α:=ℂ)]
  have hreg : riemannZeta₀ s = zetaRegular s :=
    (AnalyticNumberTheory.RiemannZeta.riemannZeta_sub_one_div_eq_riemannZeta₀ h).symm.trans
      (zetaRegular_eq hp h).symm
  unfold zetaOne
  rw [hreg]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul]
  have hm := mul_le_mul ht (hb.trans (add_le_add_right hd 1)) (norm_nonneg _) (by positivity)
  nlinarith [abs_nonneg s.im]

private lemma logDeriv_eulerFinset_le (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p)
    {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ p ∈ F, (1 - (p : ℂ) ^ (-w))) s ∧
      (∏ p ∈ F, (1 - (p : ℂ) ^ (-s))) ≠ 0 ∧
      ‖logDeriv (fun w : ℂ ↦ ∏ p ∈ F, (1 - (p : ℂ) ^ (-w))) s‖ ≤ ∑ p ∈ F, Real.log p := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨differentiableAt_const 1, by simp, ?_⟩
    simp [logDeriv_const]
  | @insert p F hpF ih =>
    have hp : Nat.Prime p := hF p (Finset.mem_insert_self p F)
    have ih' := ih (fun q hq ↦ hF q (Finset.mem_insert_of_mem hq))
    let fp : ℂ → ℂ := fun w ↦ 1 - (p : ℂ) ^ (-w)
    let PF : ℂ → ℂ := fun w ↦ ∏ q ∈ F, (1 - (q : ℂ) ^ (-w))
    have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfp_eq : fp = fun w ↦ 1 - Complex.exp (Complex.log (p : ℂ) * (-w)) := by
      ext w
      simp [fp, Complex.cpow_def_of_ne_zero hp_ne0]
    have hfp_deriv : HasDerivAt fp (Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) s := by
      rw [hfp_eq]
      have harg : HasDerivAt (fun w : ℂ ↦ Complex.log (p : ℂ) * (-w)) (-Complex.log (p : ℂ)) s := by
        simpa using (hasDerivAt_id s).neg.const_mul (Complex.log (p : ℂ))
      have hexp := harg.cexp
      have hsub := (hasDerivAt_const s (1 : ℂ)).sub hexp
      convert hsub using 1
      rw [Complex.cpow_def_of_ne_zero hp_ne0]
      ring
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpow_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg hp_pos.le]
      have hp_le : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
        calc
          (2 : ℝ) ≤ (p : ℝ) := hp_two
          _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hfp_norm : 1 / 2 ≤ ‖fp s‖ := by
      have hrev : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ :=
        norm_sub_norm_le 1 ((p : ℂ) ^ (-s))
      rw [norm_one] at hrev
      exact le_trans (by linarith) hrev
    have hfp_ne : fp s ≠ 0 := norm_pos_iff.mp (by linarith)
    have hlog_p : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    have hfp_ld : ‖logDeriv fp s‖ ≤ Real.log p := by
      rw [logDeriv_apply, hfp_deriv.deriv, norm_div, norm_mul, hlog_p, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      have hnum : Real.log p * ‖(p : ℂ) ^ (-s)‖ ≤ Real.log p * (1 / 2) :=
        mul_le_mul_of_nonneg_left hpow_norm (Real.log_nonneg (by linarith))
      have hquot : (Real.log p * (1 / 2)) / ‖fp s‖ ≤ (Real.log p * (1 / 2)) / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
          (by norm_num) hfp_norm
      have h1 : (Real.log p * (1 / 2)) / (1 / 2 : ℝ) = Real.log p := by ring
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans (hquot.trans_eq h1)
    have hprod_eq : (fun w : ℂ ↦ ∏ q ∈ insert p F, (1 - (q : ℂ) ^ (-w))) =
        fun w : ℂ ↦ fp w * PF w := by
      ext w
      exact Finset.prod_insert hpF
    have hprod_s : (∏ q ∈ insert p F, (1 - (q : ℂ) ^ (-s))) = fp s * PF s :=
      Finset.prod_insert hpF
    rw [hprod_eq, hprod_s]
    refine ⟨hfp_deriv.differentiableAt.mul ih'.1, mul_ne_zero hfp_ne ih'.2.1, ?_⟩
    change ‖logDeriv (fp * PF) s‖ ≤ _
    rw [logDeriv_mul s hfp_ne ih'.2.1 hfp_deriv.differentiableAt ih'.1, Finset.sum_insert hpF]
    exact (norm_add_le _ _).trans (add_le_add hfp_ld ih'.2.2)

/-- For `1 < Re s` and `[NeZero q]`, the logarithmic derivative of `L(s, 1_q)` differs from
that of `riemannZeta` by at most `Real.log q`. -/
theorem norm_logDeriv_LFunction_one_sub_riemannZeta_le {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s -
      logDeriv riemannZeta s‖ ≤ Real.log q := by
  let P : ℂ → ℂ := fun w ↦ ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))
  have hP := logDeriv_eulerFinset_le q.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hs
  have hloc : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
      P * riemannZeta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hw
    exact LFunction_one_eq_mul_riemannZeta hw1
  have hz_ne : riemannZeta s ≠ 0 :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hs
  have hz_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta (fun h ↦ by subst h; simp at hs)
  have hld_eq : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s =
      logDeriv (P * riemannZeta) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  rw [hld_eq, logDeriv_mul s hP.2.1 hz_ne hP.1 hz_diff, add_sub_cancel_right]
  have hsum_log : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    have hprod_ne : ∀ p ∈ q.primeFactors, (p : ℝ) ≠ 0 :=
      fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hprod_ne]
    have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
    have hle : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hdvd
    have hle' : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
      simpa [Nat.cast_prod] using hle
    have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log hpos hle'
  exact hP.2.2.trans hsum_log

/-- For `1 < σ` (real), the real part of `logDeriv (LFunction χ) σ` (and the norm of its
real part) is bounded above by `Re (-ζ'/ζ(σ))`. -/
theorem norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    |((logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re)| ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have hL := neg_logDeriv_LFunction_eq_LSeries χ (s := (σ : ℂ)) (by simpa using hσ)
  have hZ := neg_logDeriv_riemannZeta_eq_LSeries (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm_le : ‖-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
      DirichletCharacter.LFunction χ (σ : ℂ)‖ ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
    rw [hL.2, hZ.2]
    have hre_eq : (LSeries (fun n ↦ (Λ n : ℂ)) σ).re =
        ∑' n : ℕ, (LSeries.term (fun n ↦ (Λ n : ℂ)) σ n).re := by
      simpa [LSeries] using Complex.reCLM.map_tsum hZ.1
    have hsum_re : Summable (fun n ↦ (LSeries.term (fun n ↦ (Λ n : ℂ)) σ n).re) :=
      Complex.reCLM.summable hZ.1
    rw [hre_eq]
    refine (norm_tsum_le_tsum_norm hL.1.norm).trans ?_
    refine hL.1.norm.tsum_le_tsum (fun n ↦ ?_) hsum_re
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    have hterm_chi : ‖LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) σ n‖ =
        ‖χ n‖ * (Λ n * (n : ℝ) ^ (-σ)) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow,
        mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg hn_pos.le _))]
    have hterm_zeta : (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re = Λ n * (n : ℝ) ^ (-σ) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hterm_chi, hterm_zeta]
    exact mul_le_of_le_one_left
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
      (norm_char_le_one χ (n : ZMod q))
  have hneg_eq : (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re =
      -(-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
        DirichletCharacter.LFunction χ (σ : ℂ)).re := by
    simp [logDeriv_apply, neg_div]
  rw [hneg_eq, abs_neg]
  exact (Complex.abs_re_le_norm _).trans hnorm_le

lemma exists_small_delta (a B C ε : ℝ) (ha : 0 < a) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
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

lemma landau_LFunction_sphere_bound {q : ℕ} [NeZero q]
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

lemma landau_LFunction_center_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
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


end AnalyticNumberTheory.DirichletLFunctions

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
