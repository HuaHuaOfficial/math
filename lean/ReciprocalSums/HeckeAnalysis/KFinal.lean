import ReciprocalSums.HeckeAnalysis.KLeft
import ReciprocalSums.HeckeAnalysis.KRight
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Basic

set_option maxHeartbeats 1000000

-- KaiSunRange
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Character ReciprocalSums.Diophantine.Window ReciprocalSums.LogDisc
variable {T : Finset (Ideal (𝓞 E))} {a y A B c b : ℝ} {j k : ℕ}

theorem sunRange_scale (ha : 0 < a) (ha' : a ≤ 1/128) :
    ∀ᶠ H : ℕ in atTop, Scale H a ∧ 5 ≤ height (root H) := by
  filter_upwards [ReciprocalSums.CramerModel.large_width 1, root_large ha,
      log_exp_growth (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ)<5) 0]
      with H hw he ht
  have h₁ := hw H le_rfl
  have h₂ : 1 ≤ root H := by rw [width_five]; exact one_le_pow₀ h₁
  refine ⟨⟨h₂,ha,(div_le_self ha.le h₂).trans ha',(one_le_pow₀ h₁).trans he⟩,?_⟩
  simpa only [height,root,Real.sqrt_eq_rpow,pow_zero,mul_one] using ht

def sunLoss (j : ℕ) : ℝ := 1/(2*((j:ℝ)+1))

theorem sunLoss_pos (j : ℕ) : 0 < sunLoss j := by unfold sunLoss; positivity

theorem sunLoss_le (hl : 1 ≤ Real.log H)
    (hc : (m:ℝ) ≤ Real.log H ^ j) :
    (m:ℝ) ^ (sunLoss j) ≤ root H := by
  have hh := Real.log_natCast_nonneg H
  have hm₀ : 0 ≤ (m:ℝ) := by positivity
  refine (Real.rpow_le_rpow hm₀ hc (sunLoss_pos j).le).trans ?_
  rw [←Real.rpow_natCast_mul hh,root,Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hl
  unfold sunLoss
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem sunHeight_bound (hh : 5 ≤ height y) (hr : |r| ≤ height y)
    {t : ℝ} (ht : |t| ≤ height y + 1) :
    3+2*|r|+2*|t| ≤ Real.exp (2*y) := by
  rw [two_mul y,Real.exp_add]
  unfold height at *
  nlinarith

theorem SunCover.far_windows (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (j k : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ a≤1/128 ∧ ∀ᶠ H : ℕ in atTop,
      Scale H a ∧ ∀ {m : ℕ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ}
        {r : ℝ}, 0 < m → (m:ℝ) ≤ Real.log H ^ j → |r| ≤ B * Real.log H ^ k →
        HasRayType σ τ m Ψ χ r →
        Windows (sunComplete σ τ P T m Ψ r) (root H) (2*sunWindowRate σ τ P T) ∧
        Far (sunComplete σ τ P T m Ψ r) (root H) a := by
  obtain ⟨b,c,hb,_,hc,hf⟩ := hT.siegel_strip hE hp hu _ (sunLoss_pos j)
  let a := min (1/128) (min (b/64) (c/4))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/128 := min_le_left _ _
  have hab : a ≤ b/64 := min_le_of_right_le (min_le_left _ _)
  have hac : a ≤ c/4 := min_le_of_right_le (min_le_right _ _)
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [sunRange_scale ha ha',log_eventually 1,
    log_exp_growth (by norm_num : (0:ℝ)<1/2) hB k,
    log_exp_growth (by norm_num : (0:ℝ)<1/2) zero_lt_one j] with H hs hl hr hm
  refine ⟨hs.1,?_⟩
  intro m Ψ χ r hp₀ hm₀ hr₀ hΨ
  have hy : 0 < root H := zero_lt_one.trans_le hs.1.large
  have hrr : |r| ≤ height (root H) := hr₀.trans (by
    rw [height,root,Real.sqrt_eq_rpow]; exact hr)
  have hmm : (m:ℝ) ≤ Real.exp (2*root H) := by
    refine hm₀.trans ?_
    rw [one_mul] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    rw [←Real.sqrt_eq_rpow]
    change root H ≤ _
    linarith
  constructor
  · intro t ht
    have hz := sunHeight_bound hs.2 hrr (t:=t) (by linarith)
    have hw := hT.controlled hE hp hu hp₀ hΨ hmm (t:=t)
      (by linarith [abs_nonneg r,abs_nonneg t])
    rwa [Real.log_exp,show sunWindowRate σ τ P T * (2*root H) =
        2*sunWindowRate σ τ P T * root H by ring] at hw
  intro z hz
  have h₁ : 4*radius (root H) a ≤ b / Real.log (Real.exp (2*root H)) / 8 := by
    rw [Real.log_exp,radius]
    field_simp
    linarith
  have h₂ : 4*radius (root H) a ≤ c*(m:ℝ)^(-sunLoss j) := by
    rw [Real.rpow_neg (by positivity), ←div_eq_mul_inv, radius,←mul_div_assoc]
    exact div_le_div₀ hc.le (by linarith) (by positivity) (sunLoss_le hl.le hm₀)
  exact hf hp₀ hΨ hmm (sunHeight_bound hs.2 hrr hz.2)
    ((sub_le_sub_left h₁ _).trans hz.1) ((sub_le_sub_left h₂ _).trans hz.1)


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiPerron
section


/-! # From actual prime-ideal powers to ordinary Perron coefficients

The coefficient is the original prime-power weight, including the exact
`primeTo m` cut; it is not a sum over all ideals of the given norm.
The estimate is valid in every number field.  Only the last normalization
by 2 and the contour theorem use quadratic degree.
-/
noncomputable section
open scoped Classical NumberField ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries
namespace ReciprocalSums.PrimesInNumberFields
set_option autoImplicit false

variable {E : Type} [Field E] [NumberField E]

def idealNat (z : IP E × ℕ) : ℕ := Ideal.absNorm z.1.val ^ (z.2+1)

theorem heightP_nat (z : IP E × ℕ) : heightP z = (idealNat z : ℝ) := by
  simp only [heightP,idealNat,Nat.cast_pow]

def idealCoeff (m : ℕ) (Ψ : IFI E →* Circle) (n : ℕ) : ℂ :=
  ∑' z : (idealNat (E:=E)) ⁻¹' {n}, ampP m Ψ z.val

private theorem prime_under_height (z : IP E × ℕ) :
    (Ideal.absNorm (z.1.val.under ℤ)).Prime ∧
    (idealNat z).minFac = Ideal.absNorm (z.1.val.under ℤ) := by
  let I := z.1.val
  let _ : I.IsPrime := Ideal.isPrime_of_prime z.1.property
  let _ : NeZero I := ⟨z.1.property.ne_zero⟩
  have hp := Nat.absNorm_under_prime I
  refine ⟨hp, ?_⟩
  change (I.absNorm ^ (z.2+1)).minFac = (I.under ℤ).absNorm
  rw [Nat.pow_minFac (Nat.succ_ne_zero _),
      ← Ideal.pow_inertiaDeg (I.under ℤ).absNorm I,
      hp.pow_minFac (I.inertiaDeg_pos ℤ).ne']

private theorem ampP_le_inertia (m : ℕ) (Ψ : IFI E →* Circle) (z : IP E × ℕ) :
    ‖ampP m Ψ z‖ ≤ (z.1.val.inertiaDeg ℤ : ℝ) * Λ (idealNat z) := by
  let I := z.1.val
  let _ : I.IsPrime := Ideal.isPrime_of_prime z.1.property
  have hp := (prime_under_height z).1
  have he : Real.log (I.absNorm : ℝ) = (I.inertiaDeg ℤ : ℝ) * Λ (idealNat z) := by
    change Real.log (I.absNorm : ℝ) = (I.inertiaDeg ℤ : ℝ) * Λ (I.absNorm ^ (z.2+1))
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ← Ideal.pow_inertiaDeg (I.under ℤ).absNorm I, Nat.cast_pow, Real.log_pow,
      ArithmeticFunction.vonMangoldt_apply_pow (I.inertiaDeg_pos ℤ).ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [← he, ampP, ppWeight]
  split
  · rw [norm_mul, norm_pow, lifted_norm Ψ z.1.property.ne_zero, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
  · rw [norm_zero]
    exact Real.log_natCast_nonneg _

/-- For a fixed norm, an ideal determines the exponent.  Moreover every such
ideal is over the **same** rational prime.  Summing inertia degrees gives the
sharper majorant `[E:ℚ] Λ(n)` even at inert and ramified primes. -/
theorem idealCoeff_le_mangoldt (m : ℕ) (Ψ : IFI E →* Circle) (n : ℕ) :
    ‖idealCoeff m Ψ n‖ ≤ (Module.finrank ℚ E : ℝ) * Λ n := by
  let S := (idealNat (E:=E)) ⁻¹' ({n} : Set ℕ)
  by_cases hS : Nonempty S
  · have atN : ∀ z : S, idealNat z.val = n := fun z => z.property
    have hmin : ∀ z : S, n.minFac = (z.val.1.val.under ℤ).absNorm :=
      fun z => (congrArg Nat.minFac (atN z).symm).trans (prime_under_height z.val).2
    let _ : Fact n.minFac.Prime := ⟨by
      rw [hmin hS.some]; exact (prime_under_height hS.some.val).1⟩
    let p := Ideal.span {(n.minFac : ℤ)}
    let Q := p.primesOver (𝓞 E)
    have hOver : ∀ z : S, z.val.1.val.LiesOver p := by
      intro z
      unfold p
      rw [hmin z]
      exact Int.liesOver_span_absNorm _
    let j : S → Q := fun z => ⟨z.val.1.val, Ideal.isPrime_of_prime z.val.1.property, hOver z⟩
    have hj : Function.Injective j := by
      intro z w he
      have hi : z.val.1.val = w.val.1.val := congrArg (fun q : Q => q.val) he
      refine Subtype.ext (Prod.ext (Subtype.ext hi) (Nat.succ.inj ?_))
      have h2 : 2 ≤ w.val.1.val.absNorm := by exact_mod_cast norm_prime w.val.1.property
      apply Nat.pow_right_injective h2
      have hx := (atN z).trans (atN w).symm
      unfold idealNat at hx
      rw [hi] at hx
      exact hx
    let _ : Fintype S := Fintype.ofInjective j hj
    have hdeg : (∑ z : S, z.val.1.val.inertiaDeg ℤ) ≤ Module.finrank ℚ E := by
      rw [← NumberField.RingOfIntegers.rank E, ← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)]
      refine Finset.sum_le_sum_of_injOn j hj.injOn (Finset.subset_univ _) ?_ ?_
      · intro z _
        exact Nat.le_mul_of_pos_left _ ((j z).val.ramificationIdx_pos ℤ)
      · intro _ _ _
        exact Nat.zero_le _
    have hr : (∑ z : S, (z.val.1.val.inertiaDeg ℤ : ℝ)) ≤ (Module.finrank ℚ E : ℝ) :=
      by exact_mod_cast hdeg
    change ‖∑' z : S, ampP m Ψ z.val‖ ≤ _
    rw [tsum_fintype]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr ArithmeticFunction.vonMangoldt_nonneg)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    simpa only [atN z] using ampP_le_inertia m Ψ z.val
  · have _ : IsEmpty S := not_nonempty_iff.mp hS
    change ‖∑' z : S, ampP m Ψ z.val‖ ≤ _
    rw [tsum_empty, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

theorem idealCoeff_le_log (hE : Module.finrank ℚ E = 2)
    (m : ℕ) (Ψ : IFI E →* Circle) (n : ℕ) :
    ‖idealCoeff m Ψ n‖ ≤ 2 * Real.log n := by
  have h := idealCoeff_le_mangoldt m Ψ n
  rw [hE, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by norm_num))

private theorem idealNat_two (z : IP E × ℕ) : 2 ≤ idealNat z := by
  have h := heightP_ge z
  rw [heightP_nat] at h
  exact_mod_cast h

/-- The full logarithmic derivative, with absolute convergence. -/
theorem ideal_series (m : ℕ) (Ψ : IFI E →* Circle) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (idealCoeff m Ψ) s (-logDeriv (HL m Ψ) s) := by
  refine ((ideal_laplace m Ψ hs).tsum_fiberwise idealNat).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    symm
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro z
    have hh : idealNat z.val = 0 := z.property
    have hz := idealNat_two z.val
    omega
  have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, idealCoeff, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr ?_
  intro z
  have hh : idealNat z.val = n := z.property
  rw [heightP_nat, hh, Complex.cpow_def_of_ne_zero hc,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,
    neg_mul, Complex.exp_neg]

private theorem cutoff_summable (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) :
    Summable (fun z : IP E × ℕ => if heightP z < Y then ampP m Ψ z else 0) := by
  let f : IP E × ℕ → Ideal (𝓞 E) × ℕ := fun z => (z.1.val,z.2)
  have hf : Function.Injective f := fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg (fun y : Ideal (𝓞 E) × ℕ => y.1) he)) (congrArg (fun y : Ideal (𝓞 E) × ℕ => y.2) he)
  refine summable_of_hasFiniteSupport (((ppRange E Y).finite_toSet.preimage hf.injOn).subset ?_)
  intro z hz
  have hne : (if heightP z < Y then ampP m Ψ z else 0) ≠ 0 := hz
  change (z.1.val,z.2) ∈ ppRange E Y
  exact (ppRange_iff _ _ _).mpr ⟨z.1.property, of_not_not (fun h => hne (ite_eq_right h))⟩

/-- The endpoint is strictly below Y; in particular, an integral Y excludes
the entire norm-Y fibre. -/
theorem ideal_cutoff_nat (m : ℕ) (Ψ : IFI E →* Circle) {N : ℕ} {Y : ℝ}
    (hY : (N:ℝ) < Y) (hY' : Y ≤ (N:ℝ)+1) :
    (∑ n ∈ Finset.Icc 1 N, idealCoeff m Ψ n) = mangoldtSum m Ψ Y := by
  have hh := ((cutoff_summable m Ψ Y).hasSum.tsum_fiberwise idealNat).tsum_eq
  rw [← ideal_cutoff, ← hh, tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl ?_
    intro n hn
    have hne : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    unfold idealCoeff
    refine tsum_congr ?_
    intro z
    have he : idealNat z.val = n := z.property
    rw [heightP_nat, he, ite_eq_left (lt_of_le_of_lt hne hY)]
  · intro n hn
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro z
    have he : idealNat z.val = n := z.property
    have h2 : 2 ≤ n := he ▸ idealNat_two z.val
    have hu : N+1 ≤ n := by
      by_contra h
      exact hn (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have hu' : (N:ℝ)+1 ≤ n := by exact_mod_cast hu
    rw [heightP_nat, he, ite_eq_right (not_lt.mpr (hY'.trans hu'))]

open ReciprocalSums.Diophantine.Contour

/-- Normalization is internal to the Perron estimate. -/
private def halfIdeal (m : ℕ) (Ψ : IFI E →* Circle) : ℕ → ℂ :=
  (2⁻¹ : ℂ) • idealCoeff m Ψ

private theorem half_le (hE : Module.finrank ℚ E = 2)
    (m : ℕ) (Ψ : IFI E →* Circle) (n : ℕ) : ‖halfIdeal m Ψ n‖ ≤ Λ n := by
  have h := idealCoeff_le_mangoldt m Ψ n
  rw [hE, Nat.cast_ofNat] at h
  rw [halfIdeal, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_two]
  linarith

private theorem half_series (m : ℕ) (Ψ : IFI E →* Circle) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (halfIdeal m Ψ) s (2⁻¹ * -logDeriv (HL m Ψ) s) :=
  (ideal_series m Ψ hs).smul _

private theorem half_tail (hE : Module.finrank ℚ E = 2)
    (m : ℕ) (Ψ : IFI E →* Circle) {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, ‖LSeries.term (halfIdeal m Ψ) (c:ℂ) n‖ ≤ 4 / (c - 1)^2 := by
  let χ : DirichletCharacter ℂ 1 := 1
  have h := (half_series m Ψ (s := (c:ℂ)) hc).LSeriesSummable.norm
  refine le_trans ?_ (tsum_norm_LSeries_term_twist_le χ hc)
  refine h.tsum_le_tsum ?_ (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hc).norm
  intro n
  apply LSeries.norm_term_le
  rw [DirichletCharacter.modOne_eq_one', one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact half_le hE m Ψ n

variable {N m : ℕ} {Ψ : IFI E →* Circle} {Y σ c T B b : ℝ} {w : ℂ}

/-- Perron before moving the line. -/
private theorem half_perron (hE : Module.finrank ℚ E = 2)
    (m : ℕ) (Ψ : IFI E →* Circle) (hN : 2 ≤ N)
    (hY : (N:ℝ)<Y) (hY' : Y ≤ (N:ℝ)+1) (hc : 1 < c) (hc' : c ≤ 2) (hT : 2 ≤ T) :
    let x := (N:ℝ)+1/2
    ‖2⁻¹ * mangoldtSum m Ψ Y - dirichletContourIntegral (halfIdeal m Ψ) x c T‖ ≤
      (4 / (Real.pi * Real.log 2)) * (x ^ c / (T * (c - 1)^2)) +
      (64 / Real.pi) * (x * (Real.log (2*x))^2 / T) := by
  intro x
  have hcf : ∀ n ∈ Finset.Icc 1 (2 * N + 1), ‖halfIdeal m Ψ n‖ ≤ Real.log (2*x) := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast hn₁
    have hl : (n:ℝ) ≤ 2*x := by
      rw [show 2*x = ((2*N+1:ℕ):ℝ) by unfold x; push_cast; ring]
      exact_mod_cast hn₂
    exact (half_le hE m Ψ n).trans (ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnp hl))
  have h := perron_halfInteger_log_error_le hN hc hc' hT
    (half_series m Ψ (s := (c:ℂ)) hc).LSeriesSummable (half_tail hE m Ψ hc) hcf
  dsimp only at h
  rw [floor_half, norm_sub_rev] at h
  have he : (∑ n ∈ Finset.Icc 1 N, halfIdeal m Ψ n) = 2⁻¹ * mangoldtSum m Ψ Y := by
    rw [←ideal_cutoff_nat m Ψ hY hY', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [he] at h
  exact h

open Complex Set

/-- Analytic input in the original normalization. The Hecke character and
deleted primes are exactly the ones in `HL` and `mangoldtSum`. -/
def idealTag (m : ℕ) (Ψ : IFI E →* Circle) (σ c T B b : ℝ) (w : ℂ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc σ c ×ℂ Icc (-T) T) ∧
    (∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖F s‖ ≤ B) ∧
    ∀ t : ℝ, F (point c t) =
      -logDeriv (HL m Ψ) (point c t) + w * pole b (point c t)

/-- Full-weight sharp cutoff.  Both the analytic function and its pole
correction are divided by two for the scalar contour lemma and restored
together. No splitting of primes or range of Y is involved. -/
theorem ideal_joined (hE : Module.finrank ℚ E = 2)
    (hN : 2 ≤ N) (hY : (N:ℝ) < Y) (hY' : Y ≤ (N:ℝ)+1) (hc : 1 < c) (hc' : c ≤ 2)
    (hσ : 0 < σ) (hσ' : σ ≤ c) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hw : ‖w‖ ≤ 1)
    (ht : idealTag m Ψ σ c T B b w) :
    ‖mangoldtSum m Ψ Y + w * ReciprocalSums.Diophantine.Contour.core N b‖ ≤ 2 * charge ((N:ℝ)+1/2) c T σ B := by
  let x := (N:ℝ)+1/2
  let a := halfIdeal m Ψ
  let v : ℂ := 2⁻¹ * w
  have hx : 1 ≤ x := by
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    unfold x; linarith
  have hT' : 0 < T := by linarith
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = (2⁻¹:ℂ) * w by rfl, norm_mul, norm_inv, Complex.norm_two]
    linarith
  obtain ⟨F,hf,hf',hr⟩ := ht
  let G := fun z : ℂ => (2⁻¹:ℂ)*F z
  have hg : DifferentiableOn ℂ G (Icc σ c ×ℂ Icc (-T) T) := hf.const_mul _
  have hg' : ∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖G s‖ ≤ B := by
    intro s hs
    unfold G
    rw [norm_mul, norm_inv, Complex.norm_two]
    linarith [hf' s hs]
  have h₁ := half_perron hE m Ψ hN hY hY' hc hc' hT
  have h₂ := rectangle_shift hx hσ hσ' hT' hB hg hg'
  have he : dirichletContourIntegral a x c T = line G x c T - v * line (pole b) x c T := by
    apply line_recover (by linarith) (by linarith) (by linarith) hσ' hT' hg.continuousOn
    intro t
    have hs : 1 < (point c t).re := by simpa [point] using hc
    unfold G a v
    rw [hr, (half_series m Ψ hs).LSeries_eq]
    ring
  have h₃ := charge_half (by omega : 1 ≤ N) hb hb' hc hT'
  have hv' : ‖v * (ReciprocalSums.Diophantine.Contour.core N b - line (pole b) x c T)‖ ≤ 4*(x^c/(Real.pi*T*Real.log x))+1 := by
    rw [norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans h₃
  have hhalf : ‖(2⁻¹:ℂ) * (mangoldtSum m Ψ Y + w * ReciprocalSums.Diophantine.Contour.core N b)‖ ≤ charge x c T σ B := by
    rw [show (2⁻¹:ℂ) * (mangoldtSum m Ψ Y + w * ReciprocalSums.Diophantine.Contour.core N b) = line G x c T +
      (2⁻¹ * mangoldtSum m Ψ Y - dirichletContourIntegral a x c T) +
      v*(ReciprocalSums.Diophantine.Contour.core N b-line (pole b) x c T) by rw [he]; unfold v; ring]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₁)) hv')
  rw [norm_mul,norm_inv,Complex.norm_two] at hhalf
  change ‖_‖ ≤ 2 * charge x c T σ B
  linarith


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiSunContour
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open ReciprocalSums.Diophantine.Character ReciprocalSums.Diophantine.Window ReciprocalSums.LogDisc
variable {T : Finset (Ideal (𝓞 E))} {a A : ℝ} {F : ℂ → ℂ}

theorem sunBounded (hs : Scale H a) (hA : 0 < A)
    (hw : Windows F (root H) A) (hz : Far F (root H) a)
    (h₁ : 1-radius (root H) a ≤ s.re) (h₂ : s.re ≤ 1+radius (root H) a)
    (ht : |s.im| ≤ height (root H)) :
    ‖logDeriv F s‖ ≤ price A a * (root H)^2 := by
  have hn : ‖s-line (1/16) s.im‖ ≤ 3*(1/8)/4 :=
    (center_dist h₁ h₂ hs.guard).trans (by norm_num)
  refine ((hw _ ht).upper hn hs.width_pos (fun w _ h =>
    le_of_not_gt fun hd => hz w (in_band h₁ ht hs.guard hd) h)).trans ?_
  refine le_trans ?_ (ReciprocalSums.Diophantine.Window.budget hs.large hs.pos hA)
  have h₀ : 0 < root H := zero_lt_one.trans_le hs.large
  refine add_le_add ?_ ?_
  · exact div_le_div₀ (by positivity) (by linarith) (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith) (Real.log_pos (by norm_num : (1:ℝ)<2)).le) hs.width_pos.le

theorem SunCover.contour_right (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : 1 < s.re) :
    -logDeriv (sunComplete σ τ P T m Ψ r) s = -logDeriv (HL m Ψ) s +
      (if IsNormType m Ψ 0 then (-1:ℂ) else 0) * ReciprocalSums.Diophantine.Contour.pole 1 s := by
  rw [hT.log_hl hE hp hu hm hΨ hs]
  by_cases h : IsNormType m Ψ 0
  · have hh : sunFactor m Ψ = fun z => z-1 := funext fun _ => ite_eq_left h
    rw [hh,ite_eq_left h,logDeriv_apply,((hasDerivAt_id' s).sub_const 1).deriv,
      ReciprocalSums.Diophantine.Contour.pole, Complex.ofReal_one]
    ring
  have hh : sunFactor m Ψ = fun _ => 1 := funext fun _ => ite_eq_right h
  simp [hh,h,logDeriv]

open Set Complex in
theorem SunCover.contour_tag (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) (hm : 0 < m)
    (hΨ : HasRayType σ τ m Ψ χ r) (hs : Scale H a) (hA : 0 < A)
    (hw : Windows (sunComplete σ τ P T m Ψ r) (root H) A)
    (hz : Far (sunComplete σ τ P T m Ψ r) (root H) a) :
    idealTag m Ψ (1-a/root H) (1+1/Real.log H) (Real.exp (root H))
      (price A a*Real.log H) 1 (if IsNormType m Ψ 0 then -1 else 0) := by
  refine ⟨fun z => -logDeriv (sunComplete σ τ P T m Ψ r) z,?_,?_,?_⟩
  · rintro z ⟨⟨hl,hu'⟩,ht⟩
    change 1-radius (root H) a ≤ z.re at hl
    change z.re ≤ 1+1/Real.log H at hu'
    have hi : |z.im| ≤ height (root H) := abs_le.mpr ht
    have he : z ∈ band (root H) a := ⟨by linarith [hs.width_pos],by linarith⟩
    have hm' : z ∈ sunStrip :=
      ⟨by linarith [hs.guard],by linarith [hs.width,hs.guard]⟩
    have hf := (hT.regular_complete hp hu hm Ψ r).analyticOnNhd sunStrip_open z hm'
    exact ((hf.deriv.differentiableAt.div hf.differentiableAt
      (hz z he)).neg).differentiableWithinAt
  · rintro z ⟨⟨hl,hu'⟩,ht⟩
    change z.re ≤ 1+1/Real.log H at hu'
    rw [norm_neg,←root_squared]
    exact sunBounded hs hA hw hz hl
      (hu'.trans (add_le_add_right hs.width _)) (abs_le.mpr ht)
  · intro t
    apply hT.contour_right hE hp hu hm hΨ
    have hx := hs.log_pos
    rw [ReciprocalSums.Diophantine.Contour.point,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    exact lt_add_of_pos_right _ (by positivity)


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiPerronSW
section


/-!
# From the actual ray-character rectangle to the original LambdaSW

There is only one rectangle for the whole sum: for scale X it is the given
rectangle at H = (ceil B + 3) * X^2. In particular no contour, no threshold
for the modulus and no implied constant depends on the endpoint Y, the
character or its archimedean parameter. The predicate LambdaTags is an
explicit input. This file does not assert its proof.
-/
noncomputable section
open scoped Classical NumberField
open Filter ReciprocalSums.Diophantine.Contour ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Row ReciprocalSums.Diophantine.Character ReciprocalSums.Diophantine.PrimePower ReciprocalSums.CramerModel
open ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity

namespace ReciprocalSums.PrimesInNumberFields
set_option autoImplicit false

def LambdaTags (E : Type) [Field E] [NumberField E] (σ τ : E →+* ℂ) : Prop :=
  ∀ j k : ℕ, ∀ B : ℝ, 0 < B → ∃ a D : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 1 ≤ D ∧
  ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r : ℝ},
    0 < m → (m:ℝ) ≤ Real.log H ^ j → |r| ≤ B * Real.log H ^ k →
    HasRayType σ τ m Ψ χ r →
    idealTag m Ψ (1-a/ReciprocalSums.Diophantine.Character.root H) (1+1/Real.log H)
      (Real.exp (ReciprocalSums.Diophantine.Character.root H)) (D*Real.log H) 1
      (if IsNormType m Ψ 0 then -1 else 0)

variable {E : Type} [Field E] [NumberField E]
variable {σ τ : E →+* ℂ} {m H : ℕ} {Ψ : IFI E →* Circle} {Y a D : ℝ}

private theorem unit_mask {p : Prop} [Decidable p] {x y : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖if p then x else y‖ ≤ 1 := by
  split <;> assumption

private theorem cutoff_inside (m : ℕ) (Ψ : IFI E →* Circle) {T U : ℝ} (h : T ≤ U) :
    mangoldtSum m Ψ T = ∑ z ∈ ppRange E U,
      if (Ideal.absNorm z.1:ℝ)^(z.2+1) < T then ppWeight m Ψ z else 0 := by
  rw [← Finset.sum_filter, mangoldtSum]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ⟨I,k⟩
  rw [Finset.mem_filter, ppRange_iff, ppRange_iff]
  exact ⟨fun hu => ⟨⟨hu.1,hu.2.trans_le h⟩,hu.2⟩,fun hu => ⟨hu.1.1,hu.2⟩⟩

/-- A single endpoint identity for all real Y. The only potentially added
fibre has norm two. Its entire contribution still has the original weight. -/
private theorem padded_cutoff (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) :
    mangoldtSum m Ψ (max 3 Y) - mangoldtSum m Ψ Y =
      (if (2:ℝ) < Y then (0:ℂ) else 1) * mangoldtSum m Ψ 3 := by
  rw [cutoff_inside m Ψ (le_max_right 3 Y),cutoff_inside m Ψ (le_max_left 3 Y),
      mangoldtSum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨I,k⟩ h
  obtain ⟨hp,hu⟩ := (ppRange_iff I k _).mp h
  have h₀ := norm_prime hp
  have h₂ : (2:ℝ) ≤ (I.absNorm:ℝ)^(k+1) :=
    h₀.trans (le_self_pow₀ (by linarith) (by omega))
  simp only [← Nat.cast_pow] at hu h₂ ⊢
  by_cases he : I.absNorm^(k+1) = 2
  · rw [he,Nat.cast_ofNat,if_pos (by norm_num : (2:ℝ)<3)]
    simp only [ite_mul,zero_mul,one_mul]
    split <;> simp
  · have hl : 2 ≤ I.absNorm^(k+1) := by exact_mod_cast h₂
    have hg : (3:ℝ) ≤ ((I.absNorm^(k+1):ℕ):ℝ) := by
      exact_mod_cast (by omega : 3 ≤ I.absNorm^(k+1))
    have hy := (lt_max_iff.mp hu).resolve_left (not_lt.mpr hg)
    rw [if_pos hy,if_neg (not_lt.mpr hg),sub_self,mul_zero]

private theorem pad_price (hE : Module.finrank ℚ E = 2)
    (m : ℕ) (Ψ : IFI E →* Circle) (Y : ℝ) :
    ‖mangoldtSum m Ψ (max 3 Y) - mangoldtSum m Ψ Y‖ ≤ 2 := by
  have ha : ‖idealCoeff m Ψ 1‖ ≤ 0 := by simpa using idealCoeff_le_log hE m Ψ 1
  have hb : ‖idealCoeff m Ψ 2‖ ≤ 2 := by
    have h := idealCoeff_le_log hE m Ψ 2
    rw [Nat.cast_ofNat] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [padded_cutoff,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (unit_mask (by simp) (by simp))).trans ?_
  rw [← ideal_cutoff_nat m Ψ (N:=2) (by norm_num) (by norm_num),
    show Finset.Icc 1 2 = ({1,2}:Finset ℕ) by decide,
    Finset.sum_pair (by decide : (1:ℕ) ≠ 2)]
  exact (norm_add_le _ _).trans (by linarith only [ha,hb])

private theorem price_main {N : ℕ} (hY : 0 ≤ Y)
    (hn : (N:ℝ) < max 3 Y) (hu : max 3 Y ≤ (N:ℝ)+1)
    (P : Prop) [Decidable P] :
    ‖(if P then (-1:ℂ) else 0) * ReciprocalSums.Diophantine.Contour.core N 1 + (if P then (Y:ℂ) else 0)‖ ≤ 2 := by
  have h₁ : max 3 Y ≤ Y+3 := max_le (by linarith) (by linarith)
  have h₂ : Y ≤ max 3 Y := le_max_right _ _
  have h₃ : |Y-((N:ℝ)-1)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  split
  · rw [show (-1:ℂ) * ReciprocalSums.Diophantine.Contour.core N 1 + (Y:ℂ) =
        ((Y-((N:ℝ)-1):ℝ):ℂ) by simp [ReciprocalSums.Diophantine.Contour.core];ring,
      Complex.norm_real,Real.norm_eq_abs]
    exact h₃
  · norm_num

/-- Uniform from zero to the largest admissible real cutoff. -/
theorem ideal_priced (hE : Module.finrank ℚ E = 2)
    (hh : safe H a D) (ha : 0<a) (ha' : a≤1/2) (hD : 1≤D)
    (hY : 0 ≤ Y) (hY' : max 3 Y ≤ (H:ℝ))
    (ht : idealTag m Ψ (1-a/ReciprocalSums.Diophantine.Character.root H) (1+1/Real.log H)
      (Real.exp (ReciprocalSums.Diophantine.Character.root H)) (D*Real.log H) 1
      (if IsNormType m Ψ 0 then -1 else 0)) :
    ‖mangoldtSum m Ψ Y - (if IsNormType m Ψ 0 then (Y:ℂ) else 0)‖ ≤
      4 * ReciprocalSums.Diophantine.Character.small H := by
  have hp : 0 < max (3:ℝ) Y := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hp).ne'
  have hx := Nat.ceil_lt_add_one hp.le
  have hu := Nat.le_ceil (max 3 Y)
  rw [hN,Nat.cast_succ] at hx hu
  have hn : (N:ℝ) < max 3 Y := by linarith
  have h₂ : (2:ℝ) ≤ N := by linarith [le_max_left (3:ℝ) Y]
  have hg := geom (by linarith : (2:ℝ) ≤ (N:ℝ)+1/2)
    (by linarith : (N:ℝ)+1/2 ≤ 2*H) rfl hh.1 hh.2.1 (root_squared H) ha ha'
  have hc : 0 ≤ D*Real.log H := mul_nonneg (by linarith) (Real.log_natCast_nonneg _)
  let w : ℂ := if IsNormType m Ψ 0 then -1 else 0
  have hw : ‖w‖ ≤ 1 := unit_mask (by simp) (by simp)
  have hj := ideal_joined hE (by exact_mod_cast h₂ : 2 ≤ N) hn hu hg.clo hg.chi
    (by linarith [hg.σlo]) (hg.σhi.trans hg.clo.le) hg.Tlarge hc (by norm_num : (1:ℝ)/2≤1)
    le_rfl hw ht
  have hg' := (charge_geometry hg hD).trans hh.2.2.2
  have hi := pad_price hE m Ψ Y
  have hb : ‖w * ReciprocalSums.Diophantine.Contour.core N 1 + (if IsNormType m Ψ 0 then (Y:ℂ) else 0)‖ ≤ 2 :=
    price_main hY hn hu (IsNormType m Ψ 0)
  let U := mangoldtSum m Ψ (max 3 Y)
  let s := if IsNormType m Ψ 0 then (Y:ℂ) else 0
  change ‖mangoldtSum m Ψ Y - s‖ ≤ _
  rw [show mangoldtSum m Ψ Y - s =
      U + w * ReciprocalSums.Diophantine.Contour.core N 1 - (U - mangoldtSum m Ψ Y) -
      (w * ReciprocalSums.Diophantine.Contour.core N 1 + s) by ring]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hj hi)) hb) ?_)
  linarith only [hg',hh.2.2.1]

private theorem price_polylog (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H →
      ReciprocalSums.Diophantine.Character.small H * Real.log X ^ n ≤ H := by
  filter_upwards [level_large (show (0:ℝ)<1 by norm_num) n, large_width 1] with X hs hw
  intro H h
  have hp : 1 ≤ width H := hw H h
  have hu : Real.log X ^ n ≤ Real.exp (width H) := by
    simpa only [one_mul] using (hs H h).trans (upper_le H)
  rw [ReciprocalSums.Diophantine.Character.small,mul_assoc]
  apply mul_le_of_le_one_right (Nat.cast_nonneg H)
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  nlinarith

/-- The analytic rectangular estimate implies the original unmodified
Hecke–Mangoldt bound, at one common scale for the complete family. -/
theorem lambda_of_tags (hE : Module.finrank ℚ E = 2)
    (h : LambdaTags E σ τ) : LambdaSW E σ τ := by
  intro j k n _ B hB
  obtain ⟨a,D,ha,ha',hD,hrect⟩ := h j k B hB
  let M := ⌈B⌉₊ + 3
  have hM : 3 ≤ M := by unfold M; omega
  have h₃ : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hmB : B ≤ M := (Nat.le_ceil B).trans (by unfold M; push_cast; linarith)
  let height := fun X : ℕ => M * X^2
  have hle (X : ℕ) : X ≤ height X :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) X).trans (Nat.le_mul_of_pos_left _ (by omega))
  have ht : Tendsto height atTop atTop := tendsto_atTop_mono hle tendsto_id
  refine ⟨4 * M,by positivity,?_⟩
  filter_upwards [ht.eventually hrect,ht.eventually (saving ha hD),price_polylog n,
    eventually_ge_atTop 2] with X hx hs hp hX
  intro m hm hnorm Y hY hY' χ r hr Ψ hψ
  have h₀ : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hl : Real.log X ≤ Real.log (height X) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hle X)
  rw [rational_norm hE,Nat.cast_pow] at hnorm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmod : (m:ℝ) ≤ Real.log (height X)^j :=
    ((le_self_pow₀ hm' (by decide : 2 ≠ 0)).trans hnorm).trans
      (pow_le_pow_left₀ hpos.le hl _)
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hl k) hB.le)
  have ht' := hx (Ψ := Ψ) (χ := χ) hm hmod hr' hψ
  have hy : max 3 Y ≤ (height X:ℝ) := by
    unfold height; rw [Nat.cast_mul,Nat.cast_pow]
    exact max_le (h₃.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)))
      (hY'.trans (mul_le_mul_of_nonneg_right hmB (sq_nonneg _)))
  refine (ideal_priced hE hs ha ha' hD hY hy ht').trans ?_
  rw [le_div_iff₀ (pow_pos hpos _),mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  simpa only [height,Nat.cast_mul,Nat.cast_pow] using hp (height X) (hle X)


end ReciprocalSums.PrimesInNumberFields

end

end

-- KaiSunAll
section


open scoped Classical NumberField ComplexConjugate nonZeroDivisors
open Filter Topology Finset ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {m H : ℕ} {σ τ : E →+* ℂ} {Ψ : IFI E →* Circle} {χ : MulChar (Fibre E m) ℂ} {r P : ℝ}
variable {I J c : Ideal (𝓞 E)} {α β : 𝓞 E} {s : ℂ} {u : (𝓞 E)ˣ}

open ReciprocalSums.Diophantine.Window
variable {T : Finset (Ideal (𝓞 E))}

/-- The two positive constants may depend on the fixed chart, the exponent
of the modulus, and the frequency budget, not on the varying character. -/
theorem SunCover.tags (hT : SunCover σ τ T) (hE : Module.finrank ℚ E = 2)
    (hp : PlacePair σ τ) (hu : Period σ τ u P) : LambdaTags E σ τ := by
  intro j k B hB
  obtain ⟨a,ha,ha',hf⟩ := hT.far_windows hE hp hu j k B hB
  let A := 2*sunWindowRate σ τ P T
  have hA : 0 < A := mul_pos (by norm_num) (sunWindowRate_pos σ τ P T)
  have hD : 1 ≤ price A a := by
    unfold price
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨a,price A a,ha,ha'.trans (by norm_num),hD,?_⟩
  filter_upwards [hf] with H hs
  intro m Ψ χ r hm hm' hr hΨ
  obtain ⟨hw,hz⟩ := hs.2 hm hm' hr hΨ
  exact hT.contour_tag hE hp hu hm hΨ hs.1 hA hw hz

/-- Full-weight prime powers and all sharp cutoffs. No paper theorem
about Mitsui, Siegel, or Hecke L-functions is an argument. -/
theorem sunLambda : LambdaInput := by
  intro E _ _ hE σ τ hp
  obtain ⟨u,P,hu⟩ := hp.period
  obtain ⟨T,hT⟩ := suncover_exists hp
  exact lambda_of_tags hE (hT.tags hE hp hu)

/-- The remaining high-order Gowers input concerns rational primes,
not the field or ideal prime main term. -/
theorem sunSelections (h : HighTail) : ReciprocalSums.Diophantine.Terminal.AllPrimeSelections :=
  selection_of_lambda sunLambda h


end ReciprocalSums.PrimesInNumberFields

end

end


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
