import Conjectures.Erdos.ProgressionsPort.G0037
import Conjectures.Erdos.ProgressionsPort.G0042
import Conjectures.Erdos.ProgressionsPort.G0043

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.DetectedTranslationCoordinateBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem detectedTranslationCoordinate_denominator_le_exp (n k m q : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ Real.exp p)
    (hq : q ≤ ⌈Real.exp p⌉₊ ^ (n * k) * m) :
    (q : ℝ) ≤ Real.exp ((p + 3) ^ 3) := by
  have hnk : (n : ℝ) * k ≤ p * p :=
    mul_le_mul hn hk (Nat.cast_nonneg _) hp
  have hnk' := mul_le_mul_of_nonneg_right hnk (show 0 ≤ p + 1 by positivity)
  have hlog : ((n * k : ℕ) : ℝ) * (p + 1) + p ≤ (p + 3) ^ 3 := by
    rw [Nat.cast_mul]
    nlinarith [sq_nonneg p]
  calc
    (q : ℝ) ≤ ((⌈Real.exp p⌉₊ ^ (n * k) * m : ℕ) : ℝ) := Nat.cast_le.mpr hq
    _ ≤ Real.exp (((n * k : ℕ) : ℝ) * (p + 1)) * Real.exp p := by
      rw [Nat.cast_mul]
      exact mul_le_mul (ceil_exp_power_le_exp hp (n * k)) hm
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (((n * k : ℕ) : ℝ) * (p + 1) + p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem detectedTranslationCoordinate_slow_factor_le_exp (k : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p) :
    (k : ℝ) * (⌈Real.exp p⌉₊ : ℝ) * Real.exp p ≤ Real.exp ((p + 3) ^ 3) := by
  have hkexp : (k : ℝ) ≤ Real.exp p :=
    hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  calc
    _ ≤ Real.exp p * Real.exp (p + 1) * Real.exp p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hkexp (ceil_exp_le_exp_add_one hp) (Nat.cast_nonneg _) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = Real.exp (3 * p + 1) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p, pow_nonneg hp 3])

theorem detectedTranslationCoordinate_bounds (n k m q : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ Real.exp p)
    (hq : q ≤ ⌈Real.exp p⌉₊ ^ (n * k) * m) :
    (q : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      (k : ℝ) * (⌈Real.exp p⌉₊ : ℝ) * Real.exp p ≤ Real.exp ((p + 3) ^ 3) :=
  ⟨detectedTranslationCoordinate_denominator_le_exp n k m q hp hn hk hm hq,
    detectedTranslationCoordinate_slow_factor_le_exp k hp hk⟩

theorem detectedTranslationCoordinate_logcost {p : ℝ} (hp : 0 ≤ p) :
    p + (p + 3) ^ 3 ≤ (p + 3) ^ 4 := by
  have hp3 : p ≤ (p + 3) ^ 3 := by
    have h := le_power_budget (show 0 ≤ p + 1 by positivity) (by decide : 1 ≤ 3)
    have he : p + 1 + 2 = p + 3 := by ring
    rw [he] at h
    linarith
  calc
    _ ≤ 2 * (p + 3) ^ 3 := by linarith
    _ ≤ (p + 3) * (p + 3) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.JointRationalSpaceDefiningMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

namespace VectorPolynomial

theorem exists_jointRationalSpace_defining_matrix {J C V : Type*}
    [Fintype J] [Fintype C] [Fintype V]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) {H R : ℕ}
    (hH : 1 ≤ H)
    (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ v j, RationalHeightLE (A v j) R) :
    ∃ Q : Matrix (J ⊕ V) J ℚ,
      (∀ v j, RationalHeightLE (Q v j)
        (max (imageDefiningHeight (Fintype.card C) (Fintype.card J) H) R)) ∧
      LinearMap.ker (Matrix.of (fun v j => (Q v j : ℝ))).mulVecLin =
        jointRationalSpace B A := by
  obtain ⟨Q, hQ, hQker⟩ := exists_real_span_defining_matrix B hH hB
  let A' : Matrix (J ⊕ V) J ℚ :=
    Matrix.of (fun v j => Sum.elim (fun i => Q i j) (fun v => A v j) v)
  refine ⟨A', ?_, ?_⟩
  · intro v j
    cases v with
    | inl i => exact (hQ i j).mono (le_max_left _ _)
    | inr v => exact (hA v j).mono (le_max_right _ _)
  · ext x
    change LinearMap.ker (Matrix.of (fun i j => (Q i j : ℝ))).mulVecLin =
      LinearMap.range (Matrix.of (fun i j => (B i j : ℝ))).mulVecLin at hQker
    change (Matrix.of (fun v j => (A' v j : ℝ)) *ᵥ x = 0) ↔
      x ∈ LinearMap.range (Matrix.of (fun i j => (B i j : ℝ))).mulVecLin ∧
      Matrix.of (fun v j => (A v j : ℝ)) *ᵥ x = 0
    rw [← hQker]
    change (Matrix.of (fun v j => (A' v j : ℝ)) *ᵥ x = 0) ↔
      (Matrix.of (fun i j => (Q i j : ℝ)) *ᵥ x = 0) ∧
      Matrix.of (fun v j => (A v j : ℝ)) *ᵥ x = 0
    constructor
    · intro hx
      exact ⟨funext (fun i => congrFun hx (.inl i)),
        funext (fun v => congrFun hx (.inr v))⟩
    · rintro ⟨hQx, hAx⟩
      ext v
      cases v with
      | inl i => exact congrFun hQx i
      | inr v => exact congrFun hAx v

end VectorPolynomial

theorem jointSpaceDefiningHeight_le_exp (ambient columns H R : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (ha : (ambient : ℝ) ≤ p) (hc : (columns : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hR : (R : ℝ) ≤ Real.exp p) :
    ((max (imageDefiningHeight columns ambient H) R : ℕ) : ℝ) ≤
      Real.exp ((p+2)^10) := by
  rw [Nat.cast_max]
  exact max_le (imageDefiningHeight_le_exp columns ambient H hp hc ha hH)
    (hR.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 10))))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.DetectedTranslationSeparationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem detectedTranslationSeparation_budget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ (p + 3) ^ 5 ∧
      (p + 3) ^ 3 ≤ (p + 3) ^ 5 ∧
      (⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp ((p + 3) ^ 5) := by
  have hbase : 1 ≤ p + 3 := by linarith
  have hlinear : p + 3 ≤ (p + 3) ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 5)
  refine ⟨(by linarith), pow_le_pow_right₀ hbase (by decide : 3 ≤ 5), ?_⟩
  apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 4)).trans
  apply Real.exp_le_exp.mpr
  have hfour : (p + 2) ^ 4 ≤ (p + 3) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hone : 1 ≤ (p + 3) ^ 4 := one_le_pow₀ hbase
  calc
    (p + 2) ^ 4 + 1 ≤ 2 * (p + 3) ^ 4 := by linarith
    _ ≤ (p + 3) * (p + 3) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (p + 3) ^ 5 := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DetectedTranslationPhaseBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_detectedTranslationPhase_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n t k b m q : ℕ) (p H A : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (t : ℝ) ≤ p → (k : ℝ) ≤ p →
      (b : ℝ) ≤ p → 0 ≤ H → H ≤ Real.exp p →
      0 ≤ A → A ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      q ≤ ⌈Real.exp p⌉₊ ^ (t * k) * m →
      let Z : ℝ := ((n : ℝ) + 1) ^ d * k * H * A
      Z ≤ Real.exp ((p + C) ^ C) ∧
      ((d : ℝ) + 1) * ((t : ℝ) * Z) *
          (1 + (b : ℝ) * d * t * Z) ^ d ≤ Real.exp ((p + C) ^ C) ∧
      (d.factorial * q ^ (d + 1) : ℕ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨a, _, hcoordinate⟩ := exists_translationCoordinate_budget d
  let S : Polynomial ℕ :=
    Polynomial.C (d + 3) * (Polynomial.X + 1) + (Polynomial.X + 3) ^ 3
  let Q : Polynomial ℕ := S + (S + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro n t k b m q p H A hp hn ht hk hb hH hHp hA hAp hm hq
  let Z : ℝ := ((n : ℝ) + 1) ^ d * k * H * A
  let s : ℝ := ((d : ℝ) + 3) * (p + 1) + (p + 3) ^ 3
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsbudget : s + (s + a) ^ a ≤ (p + C) ^ C := by
    simpa [Q, S, s, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  have hsp : p ≤ s := by
    dsimp [s]
    have hdp := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hp
    have hc : 0 ≤ (p + 3) ^ 3 := by positivity
    nlinarith
  have hsZ : ((d : ℝ) + 3) * p + d ≤ s := by
    dsimp [s]
    have hc : 0 ≤ (p + 3) ^ 3 := by positivity
    nlinarith
  have hsq : (p + 3) ^ 3 ≤ s := by
    exact le_add_of_nonneg_left (by positivity)
  have hnp : (n : ℝ) + 1 ≤ Real.exp (p + 1) := by
    linarith [Real.add_one_le_exp (p + 1)]
  have hkp : (k : ℝ) ≤ Real.exp p := hk.trans (by linarith [Real.add_one_le_exp p])
  have hZ : Z ≤ Real.exp s := by
    apply le_trans _ (Real.exp_le_exp.mpr hsZ)
    calc
      Z ≤ Real.exp (p + 1) ^ d * Real.exp p * Real.exp p * Real.exp p := by
        dsimp [Z]
        gcongr
      _ = Real.exp (((d : ℝ) + 3) * p + d) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hqexp : (q : ℝ) ≤ Real.exp s :=
    (detectedTranslationCoordinate_denominator_le_exp t k m q hp ht hk hm hq).trans
      (Real.exp_le_exp.mpr hsq)
  have hts : (t : ℝ) ≤ Real.exp s :=
    (ht.trans hsp).trans (by linarith [Real.add_one_le_exp s])
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  obtain ⟨hmass, hdenom⟩ := hcoordinate b t q s Z 1 hs (hb.trans hsp) hts
    hZ0 hZ zero_le_one (Real.one_le_exp_iff.mpr hs) hqexp
  have hpow : (s + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left hs).trans hsbudget
  have hsle : s ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) a)).trans hsbudget
  refine ⟨hZ.trans (Real.exp_le_exp.mpr hsle), ?_, hdenom.trans (Real.exp_le_exp.mpr hpow)⟩
  have hmass' := hmass.trans (Real.exp_le_exp.mpr hpow)
  simpa only [Z, mul_one, mul_assoc] using hmass'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialAffineSubspace
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {I K R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem coefficients_substitute_nonzero_mem (W : Submodule R V)
    (f : I → MvPolynomial K R) (P : VectorPolynomial I R V)
    (hP : ∀ β, β ≠ 0 → coefficients P β ∈ W)
    (α : K →₀ ℕ) (hα : α ≠ 0) :
    coefficients (substitute f P) α ∈ W := by
  classical
  rw [coefficients_substitute]
  apply Submodule.sum_mem
  intro β hβ
  by_cases hβ0 : β = 0
  · subst β
    simp [MvPolynomial.coeff_one, Ne.symm hα]
  · exact W.smul_mem _ (hP β hβ0)

theorem coefficients_residueAffine_nonzero_mem {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (q : ℕ) (r : I → ℤ) (P : VectorPolynomial I ℝ V)
    (hP : ∀ β, β ≠ 0 → coefficients P β ∈ W)
    (α : I →₀ ℕ) (hα : α ≠ 0) :
    coefficients (residueAffine q r P) α ∈ W :=
  coefficients_substitute_nonzero_mem W _ P hP α hα

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.JointAffineBooleanSource
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}
  (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
  (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
  (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) →L[ℝ]
    (BlockParameter (B d) (Fin (h d)) α → ℝ))
  (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
  (ψ : ℝ → ℝ) (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ)

noncomputable def jointAffineBooleanGoodWeight : (JointBlockParameter B h α → ℝ) → ℝ :=
  sigmaAxisWeight (fun d => affineBooleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d))

noncomputable def jointAffineBooleanCutoff : (JointBlockParameter B h α → ℝ) → ℝ :=
  sigmaAxisWeight (fun d => affineBooleanCubeCutoff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d))

theorem jointAffineBooleanCutoff_contDiff (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ 1 (jointAffineBooleanCutoff c sets block v sel L b ψ r κ) :=
  sigmaAxisWeight_contDiff _ (fun d =>
    (affineBooleanCubeCutoff_contDiff (fun _ : Unit => c d) (sets d)
      (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d) hψ).of_le
        (by norm_num))

theorem jointAffineBooleanCutoff_range (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (x : JointBlockParameter B h α → ℝ) :
    jointAffineBooleanCutoff c sets block v sel L b ψ r κ x ∈ Set.Icc (0 : ℝ) 1 :=
  product_cutoff_range _ (fun d => affineBooleanCubeCutoff_range (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d) hrange _)

theorem jointAffineBooleanGoodWeight_spec
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hr : ∀ d i, 0 < r d i) (hκ : ∀ d, 0 < κ d) :
    let w := jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∫ x, |w x|) ≤ 1 ∧
      ∀ x ∈ tsupport w, (∀ s, |x s| ≤ 1) ∧ ∀ d, κ d ≤
        |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d)
          (b d + L d (fun i => x ⟨d, i⟩))| := by
  have hs (d) := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
    hψ hrange hzero (hr d) (fun _ => hκ d)
  refine ⟨sigmaAxisWeight_contDiff _ (fun d => (hs d).1),
    sigmaAxisWeight_compact _ (fun d => (hs d).2.1),
    sigmaAxisWeight_nonneg _ (fun d => (hs d).2.2.1),
    sigmaAxisWeight_abs_mass_le_one _ (fun d => (hs d).2.2.2.1), ?_⟩
  intro x hx
  have hp (d) := (hs d).2.2.2.2 _ (sigmaAxisWeight_tsupport _ hx d)
  exact ⟨fun s => (hp s.1).1 s.2, fun d => (hp d).2 ()⟩

theorem jointAffineBooleanGoodWeight_measure
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hr : ∀ d i, 0 < r d i) (hκ : ∀ d, 0 < κ d) :
    realDensityMeasure volume (jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ) =
      realDensityMeasure (jointBooleanSource h) (jointAffineBooleanCutoff c sets block v sel L b ψ r κ) := by
  let w := fun d => affineBooleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
  let χ := fun d => affineBooleanCubeCutoff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
  have hw (d) := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
    hψ hrange hzero (hr d) (fun _ => hκ d)
  have hm (d) : Measurable (χ d) := (affineBooleanCubeCutoff_contDiff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d) hψ).continuous.measurable
  have h01 (d) := affineBooleanCubeCutoff_range (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d) hrange
  change realDensityMeasure volume (sigmaAxisWeight w) =
    realDensityMeasure (sigmaAxisMeasure _) (sigmaAxisWeight χ)
  rw [← sigmaAxisMeasure_density w (fun d =>
    (hw d).1.continuous.integrable_of_hasCompactSupport (hw d).2.1) (fun d => (hw d).2.2.1)]
  have hlaw (d) : realDensityMeasure volume (w d) =
      realDensityMeasure (blockCubeMeasure (B d) (Fin (h d)) α) (χ d) :=
    affineBooleanCubeGoodWeight_measure (fun _ : Unit => c d) (sets d)
      (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
      hψ hrange hzero (hr d) (fun _ => hκ d)
  simp_rw [hlaw]
  exact sigmaAxisMeasure_withDensity _ χ (fun d => cutoff_integrable _ _ (hm d) (h01 d))
    (fun d x => (h01 d x).1)

theorem jointAffineBooleanGoodWeight_mass_lower
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (hr : ∀ d i, 0 < r d i) (hκ : ∀ d, 0 < κ d) :
    1 - ∑ d, (scalarCubeBoundaryConstant α * ∑ i, r d i +
      (blockCubeMeasure (B d) (Fin (h d)) α).real
        {a | |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d) (b d + L d a)| < 2 * κ d}) ≤
      ∫ x, jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ x := by
  let w := fun d => affineBooleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
  have hs (d) := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
    hψ hrange hzero (hr d) (fun _ => hκ d)
  have hm (d) : (∫ y, w d y) ≤ 1 := by
    have he : (fun y => |w d y|) = w d := funext (fun y => abs_of_nonneg ((hs d).2.2.1 y))
    have hm := (hs d).2.2.2.1
    change (∫ y, |w d y|) ≤ 1 at hm
    rw [he] at hm
    exact hm
  apply sigmaAxisWeight_mass_loss w (fun d => (hs d).2.2.1) hm
  intro d
  have hd := affineBooleanCubeGoodWeight_mass_lower (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
    hψ hrange hone (hr d) (fun _ => hκ d)
  simpa only [Fintype.sum_unique, sub_add_eq_sub_sub] using hd

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem exists_joint_affine_boolean_good_mass
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (N : D → ℕ) (e : ∀ d, BlockParameter (O d) (Fin (h d)) α ≃ Fin (N d))
    (hN : ∀ d, 0 < N d) (degree : D → ℕ) (hdegree : ∀ d, 0 < degree d)
    (hdeg : ∀ d, Fintype.card (O d) * (h d - 1) ≤ degree d)
    (c₀ : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hc : ∀ d o, c₀ d ≤ |c d (block d o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : ∀ d, O d → Option α, ∀ (δ : ℝ) (η : D → ℝ), 0 < δ → (∀ d, 0 < η d) →
      ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
        (hw : ∀ d z, width d z ≠ 0),
      (∀ d z, δ ≤ |restrictBlockParameters (block d) (width d) z|) →
      (∀ d z, |restrictBlockParameters (block d) (center d) z| +
        |restrictBlockParameters (block d) (width d) z| ≤ 1) →
      1 - ∑ d, η d ≤ ∫ x, jointAffineBooleanGoodWeight c sets block
        (fun d => (⟨0, hh d⟩ : Fin (h d))) sel
        (fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv.toContinuousLinearMap)
        center ψ (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2))
        (fun d => affineCubeMinorThreshold Unit (O d) α (h d) (N d) (degree d) (c₀ d) δ (η d)) x := by
  choose sel hs using fun d => exists_affine_cube_good_mass (fun _ : Unit => c d) (sets d) (hsets d)
    (h d) (hh d) (hcard d) (fun _ => block d) (fun _ => hblock d) (e d) (hN d)
    (degree d) (hdegree d) (hdeg d) (hc₀ d) (fun _ => hc d) ψ hψ hrange hone
  refine ⟨fun d => sel d (), ?_⟩
  intro δ η hδ hη center width hw hwidth hbox
  let κ := fun d => affineCubeMinorThreshold Unit (O d) α (h d) (N d) (degree d) (c₀ d) δ (η d)
  let r := fun d (_ : B d × Fin (h d)) => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  let w := fun d => affineBooleanCubeGoodWeight (fun _ : Unit => c d) (sets d) (fun _ => block d)
    (⟨0, hh d⟩ : Fin (h d)) (fun _ => sel d ())
    (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv.toContinuousLinearMap
    (center d) ψ (r d) (fun _ => κ d)
  have hspec (d) := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d) (fun _ => block d)
    (⟨0, hh d⟩ : Fin (h d)) (fun _ => sel d ())
    (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv.toContinuousLinearMap
    (center d) ψ (r d) (fun _ => κ d) hψ hrange hzero
    (fun _ => scalarCubeProductBoundaryRadius_pos _ _ (half_pos (hη d)))
    (fun _ => affineCubeMinorThreshold_pos Unit (O d) α (h d) (hN d) (degree d) (hc₀ d) hδ (hη d))
  have hu (d) : (∫ y, w d y) ≤ 1 := by
    have he : (fun y => |w d y|) = w d := funext (fun y => abs_of_nonneg ((hspec d).2.2.1 y))
    have hu := (hspec d).2.2.2.1
    change (∫ y, |w d y|) ≤ 1 at hu
    rw [he] at hu
    exact hu
  apply sigmaAxisWeight_mass_loss w (fun d => (hspec d).2.2.1) hu η
  intro d
  have he : (fun _ : Unit => sel d ()) = sel d := funext (fun j => by cases j; rfl)
  change 1 - η d ≤ ∫ a, affineBooleanCubeGoodWeight _ _ _ _ (fun _ : Unit => sel d ()) _ _ _ _ _ a
  rw [he]
  exact hs d δ (η d) hδ (hη d) (center d) (width d) (hw d) (fun _ => hwidth d) (fun _ => hbox d)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointAffineBooleanGoodWeight_derivative_budget {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) →L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (hL : ∀ d, ‖L d‖ ≤ 1)
    (hbox : ∀ d x, x ∈ scalarCubeProductDomain (B d × Fin (h d)) α →
      ∀ z, |(b d + L d (blockCubeFlatten (B d) (Fin (h d)) α x)) z| ≤ 1)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) :
    (∑ s : JointBlockParameter B h α, ∫ x,
      |fderiv ℝ (jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ) x (Pi.single s 1)|) ≤
      jointBooleanWeightBudget (O := O) (α := α) h C A T r κ := by
  have hs (d) := affineBooleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (L d) (b d) ψ (r d) (fun _ => κ d)
    hψ hrange hzero (hr d) (fun _ => hκ d)
  apply (sigmaAxisWeight_derivative_sum_le _ (fun d => (hs d).1)
    (fun d => (hs d).2.2.2.1)).trans
  unfold jointBooleanWeightBudget
  apply Finset.sum_le_sum
  intro d _
  have hb := affineBooleanCubeGoodWeight_derivative_budget (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (hcard d) (L d) (b d) (hL d) (hbox d)
    (fun _ => C d) (fun _ => hC d) (fun _ => hc d) ψ hψ hrange A T hLip hTransition
    (r d) (hr d) (fun _ => κ d) (fun _ => hκ d)
  simpa only [Fintype.sum_unique, BlockParameter, Fintype.card_prod, Fintype.card_option,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using hb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}

theorem jointAffineBoolean_good_weight_comparison
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (δ : D → ℝ) (hδ : ∀ d, 0 < δ d) (hδone : ∀ d, δ d ≤ 1)
    (hL : ∀ d, ‖(L d).toContinuousLinearMap‖ ≤ 1)
    (hLinv : ∀ d, δ d * ‖(L d).symm.toContinuousLinearMap‖ ≤ 1)
    (hbox : ∀ d x, (∀ z, |x z| ≤ 1) → ∀ z, |(b d + L d x) z| ≤ 1)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H₀ : ℝ≥0)
    (hK : ∀ d, (δ d)⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H₀)
    (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)) (hV : ContDiff ℝ 2 V)
    {ε η : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) (hsmall : (K : ℝ) * ε ≤ 1 / 2)
    (hmass : 1 - η ≤ ∫ x, jointAffineBooleanGoodWeight c sets block v sel
      (fun d => (L d).toContinuousLinearMap) b ψ r κ x)
    (herr : ∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - jointAffineBooleanSampler c sets L b x‖ ≤ ε ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointAffineBooleanSampler c sets L b) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointAffineBooleanSampler c sets L b)) x‖ ≤ ε)
    (φ : ((Σ d, O d) → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
    let Q := 1 + 2 * (K : ℝ) * S +
      (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * ((H₀ : ℝ) + 1))
    |mappedTest (jointBooleanSource h) (jointAffineBooleanSampler c sets L b) φ -
      mappedTest (jointBooleanSource h) V φ| ≤
      2 * η + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * ε) := by
  let w := jointAffineBooleanGoodWeight c sets block v sel (fun d => (L d).toContinuousLinearMap) b ψ r κ
  let χ := jointAffineBooleanCutoff c sets block v sel (fun d => (L d).toContinuousLinearMap) b ψ r κ
  let U := jointAffineBooleanSampler c sets L b
  let J := jointAffineBooleanInjection block v sel L δ
  let S : ℝ≥0 := ⟨jointBooleanWeightBudget (O := O) (α := α) h C A T r κ,
    jointBooleanWeightBudget_nonneg h C hC A T r (fun d i => (hr d i).le) κ (fun d => (hκ d).le)⟩
  have hU : ContDiff ℝ 2 U := (jointAffineBooleanSampler_contDiff c sets L b).of_le (by norm_num)
  have hJ : ‖J‖ ≤ 1 := jointAffineBooleanInjection_norm_le block v sel L δ hblock
    (fun d => (hδ d).le) hLinv
  have hw := jointAffineBooleanGoodWeight_spec c sets block v sel (fun d => (L d).toContinuousLinearMap)
    b ψ r κ hψ hrange hzero hr hκ
  have hb (x) (hx : x ∈ tsupport w) : ∀ z, |x z| ≤ 1 := (hw.2.2.2.2 x hx).1
  have hbx (x) (hx : x ∈ tsupport w) (d) (z) :
      |(b d + L d (fun i => x ⟨d, i⟩)) z| ≤ 1 := hbox d _ (fun i => hb x hx ⟨d, i⟩) z
  have hi (x) (hx : x ∈ tsupport w) := jointAffineBoolean_selected_inverse_bound c sets block v sel L b δ
    hcard x C κ hC hκ hδ hc (hbx x hx) ((hw.2.2.2.2 x hx).2) K.coe_nonneg hK
  have hHU₀ (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H₀ :=
    jointAffineBoolean_selected_derivative_bound c sets block v sel L b δ hcard x C hC
      (fun d => (hδ d).le) hδone hL hc (hbx x hx) H₀.coe_nonneg hH
  have hHU (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ (H₀ + 1 : ℝ≥0) :=
    (hHU₀ x hx).trans (by simp only [NNReal.coe_add, NNReal.coe_one]; linarith)
  have hHV (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ (H₀ + 1 : ℝ≥0) :=
    (selectedDerivative_bound_of_second_error U V hU hV J hJ x (hHU₀ x hx)
      (herr x (hb x hx)).2.2).trans (by exact add_le_add le_rfl hεone)
  have ht := selected_cutoff_comparison_of_close_derivatives (jointBooleanSource h) χ w
    (jointAffineBooleanCutoff_contDiff _ _ _ _ _ _ _ _ _ _ hψ).continuous.measurable
    (jointAffineBooleanCutoff_range _ _ _ _ _ _ _ _ _ _ hrange) hw.1 hw.2.1 hw.2.2.1
    (jointAffineBooleanGoodWeight_measure _ _ _ _ _ _ _ _ _ _ hψ hrange hzero hr hκ)
    U V hU hV J hJ K (H₀ + 1) S (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
    (fun x hx => (mul_le_mul_of_nonneg_left (herr x (hb x hx)).2.1 K.coe_nonneg).trans hsmall)
    hHU hHV (jointAffineBooleanGoodWeight_derivative_budget c sets block v sel hcard
      (fun d => (L d).toContinuousLinearMap) b hL
      (fun d x hx => hbox d _ (blockCubeFlatten_box hx)) C hC hc ψ hψ hrange hzero A T hLip hTransition r hr κ hκ)
    hε hmass (fun x hx => by
      rw [dist_comm, dist_eq_norm]
      exact (herr x (hb x (subset_tsupport w hx))).1) φ hφ hbound
  have hScoe : (S : ℝ) = jointBooleanWeightBudget (O := O) (α := α) h C A T r κ := rfl
  simp only [NNReal.coe_add, NNReal.coe_one, hScoe] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}

noncomputable def jointAffineBooleanTranslationBudget
    (C : D → ℝ) (A T : ℝ≥0) (r : ∀ d, B d × Fin (h d) → ℝ)
    (κ : D → ℝ) (K H : ℝ≥0) : ℝ≥0 :=
  (Fintype.card (Σ d, O d) : ℝ≥0) *
    (K * Real.toNNReal (jointBooleanWeightBudget (O := O) (α := α) h C A T r κ) +
      (Fintype.card (JointBlockParameter B h α) : ℝ≥0) * (K ^ 2 * H))

theorem jointAffineBoolean_translation_bound
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (δ : D → ℝ) (hδ : ∀ d, 0 < δ d) (hδone : ∀ d, δ d ≤ 1)
    (hL : ∀ d, ‖(L d).toContinuousLinearMap‖ ≤ 1)
    (hLinv : ∀ d, δ d * ‖(L d).symm.toContinuousLinearMap‖ ≤ 1)
    (hbox : ∀ d x, (∀ z, |x z| ≤ 1) → ∀ z, |(b d + L d x) z| ≤ 1)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, (δ d)⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H)
    : ImageTranslationBound
      (realDensityMeasure (jointBooleanSource h)
        (jointAffineBooleanCutoff c sets block v sel (fun d => (L d).toContinuousLinearMap) b ψ r κ))
      (jointAffineBooleanSampler c sets L b)
      (jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H) := by
  let w := jointAffineBooleanGoodWeight c sets block v sel (fun d => (L d).toContinuousLinearMap) b ψ r κ
  let U := jointAffineBooleanSampler c sets L b
  let J := jointAffineBooleanInjection block v sel L δ
  let S : ℝ≥0 := ⟨jointBooleanWeightBudget (O := O) (α := α) h C A T r κ,
    jointBooleanWeightBudget_nonneg h C hC A T r (fun d i => (hr d i).le) κ (fun d => (hκ d).le)⟩
  have hU : ContDiff ℝ 2 U := (jointAffineBooleanSampler_contDiff c sets L b).of_le (by norm_num)
  have hJ : ‖J‖ ≤ 1 := jointAffineBooleanInjection_norm_le block v sel L δ hblock
    (fun d => (hδ d).le) hLinv
  have hw := jointAffineBooleanGoodWeight_spec c sets block v sel (fun d => (L d).toContinuousLinearMap)
    b ψ r κ hψ hrange hzero hr hκ
  have hb (x) (hx : x ∈ tsupport w) : ∀ z, |x z| ≤ 1 := (hw.2.2.2.2 x hx).1
  have hbx (x) (hx : x ∈ tsupport w) (d) (z) :
      |(b d + L d (fun i => x ⟨d, i⟩)) z| ≤ 1 := hbox d _ (fun i => hb x hx ⟨d, i⟩) z
  have hi (x) (hx : x ∈ tsupport w) := jointAffineBoolean_selected_inverse_bound c sets block v sel L b δ
    hcard x C κ hC hκ hδ hc (hbx x hx) ((hw.2.2.2.2 x hx).2) K.coe_nonneg hK
  have hHU₀ (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H :=
    jointAffineBoolean_selected_derivative_bound c sets block v sel L b δ hcard x C hC
      (fun d => (hδ d).le) hδone hL hc (hbx x hx) H.coe_nonneg hH
  have hS := jointAffineBooleanGoodWeight_derivative_budget c sets block v sel hcard
    (fun d => (L d).toContinuousLinearMap) b hL
    (fun d x hx => hbox d _ (blockCubeFlatten_box hx)) C hC hc ψ hψ hrange hzero
    A T hLip hTransition r hr κ hκ
  let Q : ℝ≥0 := K * S + (Fintype.card (JointBlockParameter B h α) : ℝ≥0) * (K ^ 2 * H)
  have ht := imageTranslationBound_of_inverse_budget U hU J hJ w hw.1 hw.2.1 hw.2.2.1
    hw.2.2.2.1 K H S Q (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
    hHU₀ hS (by simp only [Q, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]; exact le_rfl)
  have hSdef : S = Real.toNNReal (jointBooleanWeightBudget (O := O) (α := α) h C A T r κ) := by
    ext
    exact (Real.coe_toNNReal _ S.coe_nonneg).symm
  rw [jointAffineBooleanGoodWeight_measure c sets block v sel
    (fun d => (L d).toContinuousLinearMap) b ψ r κ hψ hrange hzero hr hκ] at ht
  simpa only [Q, hSdef, jointAffineBooleanTranslationBudget] using ht

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

noncomputable def canonicalAffineCubeMinorThreshold (O α : Type*) [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) (c₀ δ η : ℝ) : ℝ :=
  affineCubeMinorThreshold Unit O α h (cubeMinorVariableCount O α h) (cubeMinorDegree O h) c₀ δ η

theorem canonicalAffineCubeMinorThreshold_pos (O α : Type*) [Fintype O] [Nonempty O]
    [Fintype α] [DecidableEq α] {h : ℕ} (hh : 0 < h) {c₀ δ η : ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hη : 0 < η) :
    0 < canonicalAffineCubeMinorThreshold O α h c₀ δ η :=
  affineCubeMinorThreshold_pos Unit O α h (boolean_minor_parameter_count_pos O α hh) _ hc₀ hδ hη

variable {D α : Type*} [Fintype D] [Fintype α] [decidableEqAlpha : DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointAffineBooleanInverseBudget (h : D → ℕ) (C κ : D → ℝ) (δ : ℝ) : ℝ≥0 :=
  ∑ d, Real.toNNReal (δ⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
    (h d) (C d) 1 (κ d))

omit decidableEqAlpha in
theorem jointAffineBooleanInverseBudget_le [DecidableEq α]
    (h : D → ℕ) (C κ : D → ℝ) (δ : ℝ) (d : D) :
    δ⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 (κ d) ≤
      jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ := by
  classical
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast Finset.single_le_sum (f := fun e => Real.toNNReal
    (δ⁻¹ * productMinorInverseBound (Fintype.card (O e)) (Fintype.card α) (h e) (C e) 1 (κ e)))
    (fun _ _ => zero_le) (Finset.mem_univ d)

noncomputable def jointAffineBooleanErrorBudget (h : D → ℕ) (C κ : D → ℝ) (A T : ℝ≥0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (δ : ℝ) : ℝ :=
  let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  1 + 2 * (K : ℝ) * jointBooleanWeightBudget (O := O) (α := α) h C A T r κ +
    (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * ((H : ℝ) + 1))

theorem exists_canonical_joint_affine_good_mass
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hc : ∀ d o, c₀ d ≤ |c d (block d o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : ∀ d, O d → Option α, ∀ (δ : ℝ) (η : D → ℝ), 0 < δ → (∀ d, 0 < η d) →
      ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
        (hw : ∀ d z, width d z ≠ 0),
      (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
      1 - ∑ d, η d ≤ ∫ x, jointAffineBooleanGoodWeight c sets block
        (fun d => (⟨0, hh d⟩ : Fin (h d))) sel
        (fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv.toContinuousLinearMap)
        center ψ (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2))
        (fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)) x := by
  obtain ⟨sel, hs⟩ := exists_joint_affine_boolean_good_mass h hh c sets hsets hcard block hblock
    (fun d => cubeMinorVariableCount (O d) α (h d)) (fun d => booleanBlockParameterEquiv (O d) α (h d))
    (fun d => boolean_minor_parameter_count_pos (O d) α (hh d))
    (fun d => cubeMinorDegree (O d) (h d)) (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (fun _ => le_max_right _ _) c₀ hc₀ hc ψ hψ hrange hzero hone
  refine ⟨sel, ?_⟩
  intro δ η hδ hη center width hw hwidth hbox
  exact hs δ η hδ hη center width hw
    (fun d z => hwidth d ((block d z.1, z.2.1, z.2.2)))
    (fun d z => hbox d ((block d z.1, z.2.1, z.2.2)))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem jointAffineBooleanCutoff_loss {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) →L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) {η : ℝ}
    (hmass : 1-η ≤ ∫ x, jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ x) :
    (∫ x, 1-jointAffineBooleanCutoff c sets block v sel L b ψ r κ x ∂jointBooleanSource h) ≤ η := by
  let : IsProbabilityMeasure (jointBooleanSource (B := B) (α := α) h) := jointBooleanSource_probability h
  have hs := jointAffineBooleanGoodWeight_spec c sets block v sel L b ψ r κ hψ hrange hzero hr hκ
  have hwi : Integrable (jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ) :=
    hs.1.continuous.integrable_of_hasCompactSupport hs.2.1
  have hw0 : ∀ x, 0 ≤ jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ x := hs.2.2.1
  have hχ : Measurable (jointAffineBooleanCutoff c sets block v sel L b ψ r κ) :=
    (jointAffineBooleanCutoff_contDiff c sets block v sel L b ψ r κ hψ).continuous.measurable
  have hχ01 : ∀ x, jointAffineBooleanCutoff c sets block v sel L b ψ r κ x ∈ Set.Icc (0 : ℝ) 1 :=
    jointAffineBooleanCutoff_range c sets block v sel L b ψ r κ hrange
  have hlaw : realDensityMeasure volume (jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ) =
      realDensityMeasure (jointBooleanSource (B := B) (α := α) h) (jointAffineBooleanCutoff c sets block v sel L b ψ r κ) :=
    jointAffineBooleanGoodWeight_measure c sets block v sel L b ψ r κ hψ hrange hzero hr hκ
  exact cutoff_loss_of_density_mass (X := JointBlockParameter B h α → ℝ)
    (jointBooleanSource (B := B) (α := α) h) volume
    (jointAffineBooleanCutoff c sets block v sel L b ψ r κ) (jointAffineBooleanGoodWeight c sets block v sel L b ψ r κ)
    hχ hχ01 hwi hw0 hlaw hmass

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}

theorem jointAffineBoolean_regularization_error
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (L : ∀ d, (BlockParameter (B d) (Fin (h d)) α → ℝ) ≃L[ℝ]
      (BlockParameter (B d) (Fin (h d)) α → ℝ))
    (b : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (δ : D → ℝ) (hδ : ∀ d, 0 < δ d) (hδone : ∀ d, δ d ≤ 1)
    (hL : ∀ d, ‖(L d).toContinuousLinearMap‖ ≤ 1)
    (hLinv : ∀ d, δ d * ‖(L d).symm.toContinuousLinearMap‖ ≤ 1)
    (hbox : ∀ d x, (∀ z, |x z| ≤ 1) → ∀ z, |(b d + L d x) z| ≤ 1)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, (δ d)⁻¹ * productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H)
    {η : ℝ}
    (hmass : 1 - η ≤ ∫ x, jointAffineBooleanGoodWeight c sets block v sel
      (fun d => (L d).toContinuousLinearMap) b ψ r κ x)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (φ : ((Σ d, O d) → ℝ) → ℝ)
    (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, regularizedImageDensity (jointBooleanSource h)
        (jointAffineBooleanSampler c sets L b) ρ x * φ x) -
      mappedTest (jointBooleanSource h) (jointAffineBooleanSampler c sets L b) φ| ≤
      2 * η + jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H * ρ := by
  have htrans := jointAffineBoolean_translation_bound c sets block hblock v sel hcard L b δ
    hδ hδone hL hLinv hbox C hC hc ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K H hK hH
  have hcut := jointAffineBooleanCutoff_loss c sets block v sel (fun d => (L d).toContinuousLinearMap)
    b ψ hψ hrange hzero r hr κ hκ hmass
  exact regularizedImageDensity_cutoff_error (jointBooleanSource h)
    (jointAffineBooleanCutoff c sets block v sel (fun d => (L d).toContinuousLinearMap) b ψ r κ)
    (jointAffineBooleanCutoff_contDiff _ _ _ _ _ _ _ _ _ _ hψ).continuous.measurable
    (jointAffineBooleanCutoff_range _ _ _ _ _ _ _ _ _ _ hrange)
    (jointAffineBooleanSampler c sets L b) (jointAffineBooleanSampler_contDiff c sets L b).continuous.measurable
    (jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H) htrans hcut ρ hρ φ hφ hbound

end Erdos3

end

section

namespace Erdos3

 theorem affineCubeMinorThreshold_log_inv_relative (J O α : Type*) [Fintype J] [Fintype O]
    [Fintype α] [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ δ η : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    Real.log (affineCubeMinorThreshold J O α h N d c₀ δ η)⁻¹ ≤
      Real.log (affineCubeMinorThreshold J O α h N d c₀ 1 η)⁻¹ +
        (N * d : ℕ) * (N : ℝ) * Real.log δ⁻¹ := by
  have he := affineCubeMinorThreshold_log_inv_slice_bound J O α h hN d hc₀ hδ hδone hη
  have hb := affineCubeMinorThreshold_log_inv J O α h hN d hc₀ zero_lt_one hη
  simp only [inv_one, one_pow, mul_one] at hb
  rw [hb]
  calc
    _ ≤ _ := he
    _ = _ := by ring

 theorem canonicalAffineCubeMinorThreshold_log_inv_relative (O α : Type*) [Fintype O]
    [Nonempty O] [Fintype α] [DecidableEq α] {h : ℕ} (hh : 0 < h)
    {c₀ δ η : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    Real.log (canonicalAffineCubeMinorThreshold O α h c₀ δ η)⁻¹ ≤
      Real.log (canonicalAffineCubeMinorThreshold O α h c₀ 1 η)⁻¹ +
        (cubeMinorVariableCount O α h * cubeMinorDegree O h : ℕ) *
          (cubeMinorVariableCount O α h : ℝ) * Real.log δ⁻¹ :=
  affineCubeMinorThreshold_log_inv_relative Unit O α h
    (boolean_minor_parameter_count_pos O α hh) (cubeMinorDegree O h) hc₀ hδ hδone hη

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

theorem jointAffineBoolean_source_density_comparison
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|) (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (η : D → ℝ) (hη : ∀ d, 0 < η d)
    (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (hw : ∀ d z, width d z ≠ 0) (hwidth : ∀ d z, δ ≤ |width d z|)
    (hbox : ∀ d z, |center d z| + |width d z| ≤ 1)
    (ρ : ℝ≥0) (hρ : 0 < ρ) :
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let U := jointAffineBooleanSampler c sets L center
    let f := regularizedImageDensity (jointBooleanSource h) U ρ
    let r := fun d (_ : B d × Fin (h d)) => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
    let κ := fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)
    let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
    let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)), ContDiff ℝ 2 V →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (K : ℝ) * ε ≤ 1 / 2 →
    (∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - jointBooleanSampler h c sets x‖ ≤ ε ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointBooleanSampler h c sets)) x‖ ≤ ε) →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) (V ∘ slice) φ| ≤
        4 * (∑ d, η d) + jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H * ρ +
          4 * (Fintype.card (Σ d, O d) : ℝ) *
            Real.sqrt (jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ * ε) := by
  intro L slice U f r κ K H
  let : IsProbabilityMeasure (jointBooleanSource (B := B) (α := α) h) := jointBooleanSource_probability h
  have hUm : Measurable U := (jointAffineBooleanSampler_contDiff c sets L center).continuous.measurable
  have hp := regularizedImageDensity_probability (jointBooleanSource h) U hUm ρ hρ
  have hb := regularizedImageDensity_bounds (jointBooleanSource h) U hUm ρ hρ
  refine ⟨hb.1, hp.2.1, hp.2.2, hb.2, ?_⟩
  intro V hV ε hε hεone hsmall herr φ hφ hbound
  obtain ⟨sel, hs⟩ := exists_canonical_joint_affine_good_mass h hh c sets hsets hcard block hblock
    c₀ hc₀ hclow ψ hψ hrange hzero hone
  have hmass := hs δ η hδ hη center width hw hwidth hbox
  have hr (d) (i : B d × Fin (h d)) : 0 < r d i :=
    scalarCubeProductBoundaryRadius_pos _ _ (half_pos (hη d))
  have hκ (d) : 0 < κ d := canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)
  have hL (d) : ‖(L d).toContinuousLinearMap‖ ≤ 1 :=
    coordinateScaleEquiv_norm_le (width d) (hw d) zero_le_one
      (fun z => (le_add_of_nonneg_left (abs_nonneg (center d z))).trans (hbox d z))
  have hLinv (d) : δ * ‖(L d).symm.toContinuousLinearMap‖ ≤ 1 :=
    coordinateScaleEquiv_scaled_inverse_norm_le (width d) (hw d) hδ (hwidth d)
  have hbx (d) (x : BlockParameter (B d) (Fin (h d)) α → ℝ) (hx : ∀ z, |x z| ≤ 1) :
      ∀ z, |(center d + L d x) z| ≤ 1 := coordinateScaleEquiv_affine_box _ _ _ (hbox d) x hx
  have hK := jointAffineBooleanInverseBudget_le (O := O) (α := α) h C κ δ
  have hH := jointBooleanDerivativeBudget_le (B := B) (O := O) (α := α) h C
  have hreg := jointAffineBoolean_regularization_error c sets block hblock
    (fun d => ⟨0, hh d⟩) sel hcard L center (fun _ => δ) (fun _ => hδ) (fun _ => hδone)
    hL hLinv hbx C hC hcup ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K H hK hH
    hmass ρ hρ φ hφ hbound
  have hsmooth : ContDiff ℝ 2 (V ∘ slice) := hV.comp
    (contDiff_const.add (sigmaAxisOperator (fun d => (L d).toContinuousLinearMap)).contDiff)
  have he := jointAffineBoolean_c2_error_transport c sets L center hL hbx V hV herr
  have hcomp := jointAffineBoolean_good_weight_comparison c sets block hblock
    (fun d => ⟨0, hh d⟩) sel hcard L center (fun _ => δ) (fun _ => hδ) (fun _ => hδone)
    hL hLinv hbx C hC hcup ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K H hK hH
    (V ∘ slice) hsmooth hε hεone hsmall hmass he φ hφ hbound
  calc
    _ ≤ |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) U φ| +
        |mappedTest (jointBooleanSource h) U φ - mappedTest (jointBooleanSource h) (V ∘ slice) φ| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      have ht := add_le_add hreg hcomp
      dsimp only [jointAffineBooleanErrorBudget]
      linarith only [ht]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.JointAffineBooleanTolerance
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators NNReal

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

noncomputable def jointAffineSourceBoundaryRadius (h : D → ℕ) (E : ℝ)
    (d : D) (_ : B d × Fin (h d)) : ℝ :=
  scalarCubeProductBoundaryRadius (B d × Fin (h d)) α
    ((E / (12 * ((Fintype.card D : ℝ) + 1))) / 2)

noncomputable def jointAffineSourceMinorThreshold (h : D → ℕ) (c₀ : D → ℝ) (δ E : ℝ)
    (d : D) : ℝ :=
  canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ
    (E / (12 * ((Fintype.card D : ℝ) + 1)))

noncomputable def jointAffineSourceRadius (h : D → ℕ) (c₀ C : D → ℝ)
    (A T : ℝ≥0) (δ E : ℝ) : ℝ :=
  let r := jointAffineSourceBoundaryRadius (B := B) (α := α) h E
  let κ := jointAffineSourceMinorThreshold (O := O) (α := α) h c₀ δ E
  let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let L := jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H
  min 1 (E / (3 * (1 + (L : ℝ))))

noncomputable def jointAffineSourceTolerance (h : D → ℕ) (c₀ C : D → ℝ)
    (A T : ℝ≥0) (δ E : ℝ) : ℝ :=
  let r := jointAffineSourceBoundaryRadius (B := B) (α := α) h E
  let κ := jointAffineSourceMinorThreshold (O := O) (α := α) h c₀ δ E
  let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
  let Q := jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ
  polynomialPerturbationScale K 1 Q (E / 3) (Fintype.card (Σ d, O d))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

theorem exists_uniform_joint_affine_source_tolerance_with_scales
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = jointAffineSourceTolerance (B := B) (O := O) (α := α) h c₀ C A T δ E ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)), ContDiff ℝ 2 V →
    (∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - jointBooleanSampler h c sets x‖ ≤ t ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ t ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointBooleanSampler h c sets)) x‖ ≤ t) →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) (V ∘ slice) φ| ≤ E := by
  let η : D → ℝ := fun _ => E / (12 * ((Fintype.card D : ℝ) + 1))
  have hη : ∀ d, 0 < η d := fun _ => div_pos hE (by positivity)
  have hmass : 4 * (∑ d, η d) ≤ E / 3 := by
    have hn : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
    have hv : 0 ≤ E / (12 * ((Fintype.card D : ℝ) + 1)) := (div_pos hE (by positivity)).le
    have he : ((Fintype.card D : ℝ) + 1) * (E / (12 * ((Fintype.card D : ℝ) + 1))) = E / 12 := by
      field_simp
    have hm := mul_le_mul_of_nonneg_right (show (Fintype.card D : ℝ) ≤ (Fintype.card D : ℝ) + 1 by linarith) hv
    rw [he] at hm
    simp only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  let r := fun d (_ : B d × Fin (h d)) => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  let κ := fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)
  let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let Q := jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ
  let L := jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H
  have hr : ∀ d i, 0 ≤ r d i := fun d _ => (scalarCubeProductBoundaryRadius_pos _ _ (half_pos (hη d))).le
  have hκ : ∀ d, 0 ≤ κ d := fun d => (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)).le
  have hQ : 0 ≤ Q := by
    have hS := jointBooleanWeightBudget_nonneg (O := O) (α := α) h C hC A T r hr κ hκ
    dsimp only [Q, jointAffineBooleanErrorBudget]
    positivity
  let ρ : ℝ≥0 := ⟨min 1 (E / (3 * (1 + (L : ℝ)))), by positivity⟩
  have hρ : 0 < ρ := by
    change 0 < min (1 : ℝ) (E / (3 * (1 + (L : ℝ))))
    exact lt_min zero_lt_one (div_pos hE (show 0 < 3 * (1 + (L : ℝ)) by positivity))
  have hρone : ρ ≤ 1 := by
    change min (1 : ℝ) (E / (3 * (1 + (L : ℝ)))) ≤ 1
    exact min_le_left _ _
  have hnoise : (L : ℝ) * ρ ≤ E / 3 := by
    have hd : (ρ : ℝ) ≤ E / (3 * (1 + (L : ℝ))) := min_le_right _ _
    have he := (le_div_iff₀ (show 0 < 3 * (1 + (L : ℝ)) by positivity)).mp hd
    nlinarith [ρ.coe_nonneg]
  let t := polynomialPerturbationScale K 1 Q (E / 3) (Fintype.card (Σ d, O d))
  have ht := polynomialPerturbationScale_spec K.coe_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    hQ (show 0 < E / 3 by positivity) (Fintype.card (Σ d, O d))
  have hsmall : (K : ℝ) * t ≤ 1 / 2 := by simpa only [mul_one] using ht.2.2.1
  have hroot : 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * t) ≤ E / 3 := by
    apply le_trans _ ht.2.2.2.2
    gcongr
    nlinarith [ht.1]
  refine ⟨ρ, hρ, hρone, rfl, t, ht.1, ht.2.1, rfl, ?_⟩
  intro c hclow hcup center width hw hwidth hbox
  have hs := jointAffineBoolean_source_density_comparison h hh c sets hsets hcard block hblock
    c₀ C hc₀ hC hclow hcup ψ hψ hrange hzero hone A T hLip hTransition δ hδ hδone η hη
    center width hw hwidth hbox ρ hρ
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
  intro V hV herr φ hφ hbound
  have he := hs.2.2.2.2 V hV t ht.1 ht.2.1 hsmall herr φ hφ hbound
  exact he.trans (by change 4 * (∑ d, η d) + (L : ℝ) * ρ +
    4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * t) ≤ E; linarith only [hmass, hnoise, hroot])

theorem exists_uniform_joint_affine_source_tolerance
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)), ContDiff ℝ 2 V →
    (∀ x, (∀ z, |x z| ≤ 1) →
      ‖V x - jointBooleanSampler h c sets x‖ ≤ t ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ t ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointBooleanSampler h c sets)) x‖ ≤ t) →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) (V ∘ slice) φ| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_uniform_joint_affine_source_tolerance_with_scales h hh sets hsets hcard block hblock
      c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition δ hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.JointAffinePolynomialSource
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {D α Z : Type*} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

noncomputable def jointAffinePolynomialTolerance (h : D → ℕ) (c₀ C : D → ℝ)
    (A T : ℝ≥0) (degree : ℕ) (Cp δ E : ℝ) : ℝ :=
  jointAffineSourceTolerance (B := B) (O := O) (α := α) h c₀ C A T δ E /
    (1 + polynomialC2BoxBudget
      (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp)

theorem exists_uniform_joint_affine_polynomial_source_with_scales
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (Cp : ℝ) (hCp : 0 ≤ Cp)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = jointAffinePolynomialTolerance (Z := Z) (B := B) (O := O) (α := α)
      h c₀ C A T degree Cp δ E ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ p : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ,
    (∀ o i, (p o).degreeOf i ≤ degree) → (∀ o m, |(p o).coeff m| ≤ Cp) →
    ∀ z : Z → ℝ, (∀ i, |z i| ≤ 1) →
    parameterPolynomialMap p 0 z = jointBooleanSampler h c sets →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) ((parameterPolynomialMap p t z) ∘ slice) φ| ≤ E := by
  obtain ⟨ρ, hρ, hρone, hρeq, ε, hε, hεone, hεeq, hs⟩ := exists_uniform_joint_affine_source_tolerance_with_scales
    h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition δ hδ hδone hE
  let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp
  have hM : 0 ≤ M := polynomialC2BoxBudget_nonneg _ _ hCp
  let t := ε / (1 + M)
  have ht : 0 < t := div_pos hε (by positivity)
  have hte : t ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have htone : t ≤ 1 := hte.trans hεone
  have htM : t * M ≤ ε := by
    have he : t * (1 + M) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, ?_, ?_⟩
  · change ε / (1 + M) = _
    rw [hεeq]
    rfl
  intro c hclow hcup center width hw hwidth hbox
  have hd := hs c hclow hcup center width hw hwidth hbox
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, ?_⟩
  intro p hpdeg hpcoeff z hz hpzero φ hφ hbound
  apply hd.2.2.2.2 (parameterPolynomialMap p t z)
    ((parameterPolynomialMap_contDiff p t z).of_le (by norm_num)) _ φ hφ hbound
  intro x hx
  have he := parameterPolynomialMap_uniform_c2_error p hpdeg hCp hpcoeff
    (show |t| ≤ 1 by rwa [abs_of_pos ht]) z hz x hx
  rw [hpzero, abs_of_pos ht] at he
  exact ⟨he.1.trans htM, he.2.1.trans htM, he.2.2.trans htM⟩

theorem exists_uniform_joint_affine_polynomial_source
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (Cp : ℝ) (hCp : 0 ≤ Cp)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ p : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ,
    (∀ o i, (p o).degreeOf i ≤ degree) → (∀ o m, |(p o).coeff m| ≤ Cp) →
    ∀ z : Z → ℝ, (∀ i, |z i| ≤ 1) →
    parameterPolynomialMap p 0 z = jointBooleanSampler h c sets →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) ((parameterPolynomialMap p t z) ∘ slice) φ| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_uniform_joint_affine_polynomial_source_with_scales (Z := Z)
      h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
      degree Cp hCp δ hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalPairPointLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def fullSmoothPairError {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ δ : ℝ) : ℝ :=
  n * smoothPairProbabilityError k Q C κ δ *
    (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ δ) ^ n

noncomputable def shiftedPairLocationKernel {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    (b : Option J × I → ℤ) (x y : I → ℤ) : ℝ :=
  smoothPairProductDensity t u k hne H L hH hL
    (fun i j => ((affinePairRowsOfLocations (x, y) i j - smoothAffinePairRows t u b i j : ℤ) : ℝ) / H i)

theorem canonical_pair_point_error {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (b : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (x y : I → ℤ)
    (hxy : integerVectorResidue (affinePairModulus t u) x = integerVectorResidue (affinePairModulus t u) y) :
    |(∏ i, H i ^ 2) *
        ((shiftedSmoothProductPMF (fun z => (b z : ℝ))
          (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
          (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).map
          (smoothAffinePairRows t u) (affinePairRowsOfLocations (x, y))).toReal -
      (affinePairModulus t u : ℝ) ^ Fintype.card I *
        shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) b x y| ≤
      (affinePairModulus t u : ℝ) ^ Fintype.card I * fullSmoothPairError (Fintype.card I) k Q C κ δ := by
  have hraw := shifted_anisotropic_smooth_pair_product_probability_law t u k hne H Q hH hL hC hκ
    hδ hδ1 ht hu hgap hQ hmesh hsmall b hZ (affinePairRowsOfLocations (x, y))
  have hmask : ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣
      affinePairRowsOfLocations (x, y) i 1 - affinePairRowsOfLocations (x, y) i 0 :=
    (affinePairModulus_residue_iff t u x y).mp hxy
  rw [ite_eq_left hmask] at hraw
  have h : |(∏ i, H i ^ 2) *
        ((shiftedSmoothProductPMF (fun z => (b z : ℝ))
          (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
          (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).map
          (smoothAffinePairRows t u) (affinePairRowsOfLocations (x, y))).toReal -
      (affinePairModulus t u : ℝ) ^ Fintype.card I *
        shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) b x y| ≤
      fullSmoothPairError (Fintype.card I) k Q C κ δ := by
    simpa only [fullSmoothPairError, affinePairModulus, shiftedPairLocationKernel, smoothPairProductDensity] using hraw
  have hE : 0 ≤ fullSmoothPairError (Fintype.card I) k Q C κ δ := (abs_nonneg _).trans h
  have hbase : (1 : ℝ) ≤ affinePairModulus t u := by
    exact_mod_cast Nat.succ_le_of_lt (affinePairModulus_pos t u k hne)
  have hN : (1 : ℝ) ≤ (affinePairModulus t u : ℝ) ^ Fintype.card I := one_le_pow₀ hbase
  apply h.trans
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) hE]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RetainedSlicedCoefficientSource
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {D α Z K₀ : Type*} [Fintype Z] [DecidableEq Z]
  [fintypeD : Fintype D] [decidableEqD : DecidableEq D] [Fintype α]
  [decidableEqAlpha : DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [fintypeO : ∀ d, Fintype (O d)]
  [decidableEqB : ∀ d, DecidableEq (B d)] [decidableEqO : ∀ d, DecidableEq (O d)]
  [nonemptyO : ∀ d, Nonempty (O d)]

omit fintypeD decidableEqD fintypeO decidableEqB decidableEqO nonemptyO in
theorem jointAffineBooleanSampler_coordinateScale
    [Fintype D] [DecidableEq D] [∀ d, Fintype (O d)]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (hw : ∀ d i, width d i ≠ 0) :
    jointAffineBooleanSampler c sets
      (fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv) center =
      fun x => jointBooleanSampler h c sets (fun s => center s.1 s.2 + width s.1 s.2 * x s) := rfl

omit fintypeD decidableEqD decidableEqAlpha decidableEqB in
theorem sigmaAxisOperator_coordinateScale
    [Fintype D] [DecidableEq D] [DecidableEq α] [∀ d, DecidableEq (B d)] {h : D → ℕ}
    (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
    (hw : ∀ d i, width d i ≠ 0) :
    (fun x : JointBlockParameter B h α → ℝ => (fun s => center s.1 s.2) +
      sigmaAxisOperator (fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv.toContinuousLinearMap) x) =
      (fun x s => center s.1 s.2 + width s.1 s.2 * x s) := rfl

noncomputable def jointAffineCoefficientTolerance (h : D → ℕ) (c₀ C : D → ℝ)
    (A T : ℝ≥0) (degree : ℕ) (Csum Wsum δ E : ℝ) : ℝ :=
  jointAffinePolynomialTolerance (Z := Z) (B := B) (O := O) (α := α) h c₀ C A T
    (degree + 2) (booleanJetMassBudget (Fintype.card α) degree Csum +
      booleanJetMassBudget (Fintype.card α) degree Wsum) δ E

theorem exists_uniform_sliced_coefficient_array_source_with_scales
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (hdegree : ∀ d, h d ≤ degree)
    (Csum Wsum : ℝ) (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = jointAffineCoefficientTolerance (Z := Z) (B := B) (O := O) (α := α)
      h c₀ C A T degree Csum Wsum δ E ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) → (∀ d, (∑ b, |c d b|) ≤ Csum) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ (Terms : D → Type*) (terms : ∀ d, Finset (Terms d)) (weight : ∀ d, Terms d → ℝ)
      (exponent : ∀ d, Terms d → K₀ →₀ ℕ) (coefficientIndex : ∀ d, Terms d → Z)
      (inputIndex : K₀ → Option α → Z ⊕ JointBlockParameter B h α),
    (∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree) →
    (∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) →
    ∀ z : Z → ℝ, (∀ i, |z i| ≤ 1) →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) (coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z ∘ slice) φ| ≤ E := by
  let Cp := booleanJetMassBudget (Fintype.card α) degree Csum +
    booleanJetMassBudget (Fintype.card α) degree Wsum
  have hCp : 0 ≤ Cp := add_nonneg (booleanJetMassBudget_nonneg _ _ hCsum)
    (booleanJetMassBudget_nonneg _ _ hWsum)
  obtain ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, hs⟩ := exists_uniform_joint_affine_polynomial_source_with_scales (Z := Z)
    h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
    (degree + 2) Cp hCp δ hδ hδone hE
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, ?_⟩
  intro c hclow hcup hcsum center width hw hwidth hbox
  have hd := hs c hclow hcup center width hw hwidth hbox
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, ?_⟩
  intro Terms terms weight exponent coefficientIndex inputIndex hdeg hweight z hz φ hφ hbound
  have hp := coefficientArraySampler_polynomial_bounds h c sets terms weight exponent coefficientIndex
    inputIndex hdegree hdeg hcsum hweight
  rw [coefficientArraySampler_polynomial]
  exact hd.2.2.2.2 _ hp.1 hp.2 z hz (jointBooleanPerturbedPolynomial_zero _ _ _ _ _) φ hφ hbound

theorem exists_uniform_sliced_coefficient_array_source
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (hdegree : ∀ d, h d ≤ degree)
    (Csum Wsum : ℝ) (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (c : ∀ d, B d → ℝ), (∀ d o, c₀ d ≤ |c d (block d o)|) →
    (∀ d o, |c d (block d o)| ≤ C d) → (∀ d, (∑ b, |c d b|) ≤ Csum) →
    ∀ (center width : ∀ d, BlockParameter (B d) (Fin (h d)) α → ℝ)
      (hw : ∀ d z, width d z ≠ 0),
    (∀ d z, δ ≤ |width d z|) → (∀ d z, |center d z| + |width d z| ≤ 1) →
    let L := fun d => (coordinateScaleEquiv (width d) (hw d)).toContinuousLinearEquiv
    let slice := fun x : JointBlockParameter B h α → ℝ =>
      (fun s => center s.1 s.2) + sigmaAxisOperator (fun d => (L d).toContinuousLinearMap) x
    let f := regularizedImageDensity (jointBooleanSource h) (jointAffineBooleanSampler c sets L center) ρ
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    Integrable f ∧ (∫ x, f x) = 1 ∧ LipschitzWith (affineProductProfileLip (Σ d, O d) ρ) f ∧
    ∀ (Terms : D → Type*) (terms : ∀ d, Finset (Terms d)) (weight : ∀ d, Terms d → ℝ)
      (exponent : ∀ d, Terms d → K₀ →₀ ℕ) (coefficientIndex : ∀ d, Terms d → Z)
      (inputIndex : K₀ → Option α → Z ⊕ JointBlockParameter B h α),
    (∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree) →
    (∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) →
    ∀ z : Z → ℝ, (∀ i, |z i| ≤ 1) →
    ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ y, f y * φ y) - mappedTest (jointBooleanSource h) (coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z ∘ slice) φ| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_uniform_sliced_coefficient_array_source_with_scales (Z := Z) (K₀ := K₀)
      h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
      degree hdegree Csum Wsum hCsum hWsum δ hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {Ω D α Z K₀ : Type*} [MeasurableSpace Ω] [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

theorem exists_retained_sliced_coefficient_source_with_scales
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (hdegree : ∀ d, h d ≤ degree)
    (Csum Wsum : ℝ) (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = jointAffineCoefficientTolerance (Z := Z) (B := B) (O := O) (α := α)
      h c₀ C A T degree Csum Wsum δ E ∧
    ∀ (Terms : D → Type*) (terms : ∀ d, Finset (Terms d)) (weight : ∀ d, Terms d → ℝ)
      (exponent : ∀ d, Terms d → K₀ →₀ ℕ) (coefficientIndex : ∀ d, Terms d → Z)
      (inputIndex : K₀ → Option α → Z ⊕ JointBlockParameter B h α),
    (∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree) →
    (∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) →
    ∀ (c : Ω → ∀ d, B d → ℝ) (center width : Ω → JointBlockParameter B h α → ℝ)
      (z : Ω → Z → ℝ),
    (∀ d b, Measurable (fun a => c a d b)) →
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    (∀ i, Measurable (fun a => z a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ d o, c₀ d ≤ |c a d (block d o)|) ∧
      (∀ d o, |c a d (block d o)| ≤ C d) ∧ (∀ d, (∑ b, |c a d b|) ≤ Csum) ∧
      (∀ i, δ ≤ |width a i|) ∧ (∀ i, |center a i| + |width a i| ≤ 1) ∧
      (∀ i, |z a i| ≤ 1)) →
    let slice := fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      fun i => center p.1 i + width p.1 i * p.2 i
    let U := fun p : Ω × (JointBlockParameter B h α → ℝ) => jointBooleanSampler h (c p.1) sets (slice p)
    let V := fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex inputIndex t (z p.1) (slice p)
    ∀ φ : Ω × ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ p, regularizedImageDensity (jointBooleanSource (B := B) (α := α) h) (fun x => U (p.1, x)) ρ p.2 * φ p
          ∂μ.prod volume) - ∫ p, φ (p.1, V p) ∂μ.prod (jointBooleanSource (B := B) (α := α) h)| ≤ E := by
  obtain ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, hs⟩ := exists_uniform_sliced_coefficient_array_source_with_scales (Z := Z) (K₀ := K₀)
    h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
    degree hdegree Csum Wsum hCsum hWsum δ hδ hδone hE
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, ?_⟩
  intro Terms terms weight exponent coefficientIndex inputIndex hdeg hweight c center width z hc hb hw hz μ hμ
    hgood slice U V φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  have hx (i) : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) => slice p i) :=
    ((hb i).comp measurable_fst).add (((hw i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd))
  have hU : Measurable U := jointBooleanSampler_measurable_comp (Ω := Ω × (JointBlockParameter B h α → ℝ)) h sets (fun p => c p.1)
    (fun d b => (hc d b).comp measurable_fst) slice hx
  have hV : Measurable V := coefficientArraySampler_measurable_comp (Ω := Ω × (JointBlockParameter B h α → ℝ)) h sets terms weight exponent
    coefficientIndex inputIndex t (fun p => c p.1) (fun d b => (hc d b).comp measurable_fst)
    (fun p => z p.1) (fun i => (hz i).comp measurable_fst) slice hx
  apply conditionalRegularizedDensity_comparison μ (jointBooleanSource (B := B) (α := α) h) U V hU hV ρ hρ _ φ hφ hbound
  filter_upwards [hgood] with a ha
  let wa := fun d (i : BlockParameter (B d) (Fin (h d)) α) => width a ⟨d, i⟩
  have hwa (d) (i : BlockParameter (B d) (Fin (h d)) α) : wa d i ≠ 0 :=
    abs_pos.mp (hδ.trans_le (ha.2.2.2.1 ⟨d, i⟩))
  have hd := hs (c a) ha.1 ha.2.1 ha.2.2.1
    (fun d i => center a ⟨d, i⟩) wa hwa
    (fun d i => ha.2.2.2.1 ⟨d, i⟩) (fun d i => ha.2.2.2.2.1 ⟨d, i⟩)
  intro f hf hboundf
  have he := hd.2.2.2.2 Terms terms weight exponent coefficientIndex inputIndex hdeg hweight
    (z a) ha.2.2.2.2.2 f hf hboundf
  dsimp only at he
  rw [jointAffineBooleanSampler_coordinateScale,
    sigmaAxisOperator_coordinateScale (fun d i => center a ⟨d, i⟩) wa hwa] at he
  exact he

theorem exists_retained_sliced_coefficient_source
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (degree : ℕ) (hdegree : ∀ d, h d ≤ degree)
    (Csum Wsum : ℝ) (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) {E : ℝ} (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (Terms : D → Type*) (terms : ∀ d, Finset (Terms d)) (weight : ∀ d, Terms d → ℝ)
      (exponent : ∀ d, Terms d → K₀ →₀ ℕ) (coefficientIndex : ∀ d, Terms d → Z)
      (inputIndex : K₀ → Option α → Z ⊕ JointBlockParameter B h α),
    (∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree) →
    (∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) →
    ∀ (c : Ω → ∀ d, B d → ℝ) (center width : Ω → JointBlockParameter B h α → ℝ)
      (z : Ω → Z → ℝ),
    (∀ d b, Measurable (fun a => c a d b)) →
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    (∀ i, Measurable (fun a => z a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ d o, c₀ d ≤ |c a d (block d o)|) ∧
      (∀ d o, |c a d (block d o)| ≤ C d) ∧ (∀ d, (∑ b, |c a d b|) ≤ Csum) ∧
      (∀ i, δ ≤ |width a i|) ∧ (∀ i, |center a i| + |width a i| ≤ 1) ∧
      (∀ i, |z a i| ≤ 1)) →
    let slice := fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      fun i => center p.1 i + width p.1 i * p.2 i
    let U := fun p : Ω × (JointBlockParameter B h α → ℝ) => jointBooleanSampler h (c p.1) sets (slice p)
    let V := fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex inputIndex t (z p.1) (slice p)
    ∀ φ : Ω × ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ p, regularizedImageDensity (jointBooleanSource (B := B) (α := α) h) (fun x => U (p.1, x)) ρ p.2 * φ p
          ∂μ.prod volume) - ∫ p, φ (p.1, V p) ∂μ.prod (jointBooleanSource (B := B) (α := α) h)| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_retained_sliced_coefficient_source_with_scales (Ω := Ω) (Z := Z) (K₀ := K₀)
      h hh sets hsets hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
      degree hdegree Csum Wsum hCsum hWsum δ hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SmoothPairPhysicalGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def smoothPairKernelBaseCap {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (C κ : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 + 2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k})

noncomputable def smoothPairKernelBaseLip {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (C κ : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * (4 * C / κ) ^ 3 * (smoothPairRowLipschitz k : ℝ) *
    2 ^ Fintype.card {j : J // j ≠ k})

noncomputable def smoothPairKernelCap {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (C κ : ℝ) : ℝ≥0 := (smoothPairKernelBaseCap k C κ) ^ n

noncomputable def smoothPairKernelLip {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (C κ : ℝ) : ℝ≥0 :=
  n * smoothPairKernelBaseLip k C κ * smoothPairKernelCap n k C κ

theorem normalized_integer_pair_dist {I : Type*} [Fintype I]
    (H : I → ℝ) (hH : ∀ i, 0 < H i) (v w c : I → Fin 2 → ℤ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i j, |(v i j : ℝ) - (w i j : ℝ)| ≤ ρ * H i) :
    dist (fun i j => ((v i j - c i j : ℤ) : ℝ) / H i)
      (fun i j => ((w i j - c i j : ℤ) : ℝ) / H i) ≤ ρ := by
  apply (dist_pi_le_iff hρ).mpr
  intro i
  apply (dist_pi_le_iff hρ).mpr
  intro j
  rw [Real.dist_eq]
  have heq : ((v i j - c i j : ℤ) : ℝ) / H i -
      ((w i j - c i j : ℤ) : ℝ) / H i = ((v i j : ℝ) - (w i j : ℝ)) / H i := by
    push_cast
    ring
  rw [heq, abs_div, abs_of_pos (hH i)]
  exact (div_le_iff₀ (hH i)).mpr (h i j)

theorem shiftedPairLocationKernel_cap {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (b : Option J × I → ℤ) (x y : I → ℤ) :
    |shiftedPairLocationKernel t u k hne H L hH hL b x y| ≤
      smoothPairKernelCap (Fintype.card I) k C κ := by
  exact (smoothPairProductDensity_regularity t u k hne H L hH hL hC hκ ht hu hgap).1 _

theorem shiftedPairLocationKernel_grid_error {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    {C κ ρ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (b : Option J × I → ℤ) (x y x' y' : I → ℤ)
    (hx : ∀ i, |(x i : ℝ) - (x' i : ℝ)| ≤ ρ * H i)
    (hy : ∀ i, |(y i : ℝ) - (y' i : ℝ)| ≤ ρ * H i) :
    |shiftedPairLocationKernel t u k hne H L hH hL b x y -
      shiftedPairLocationKernel t u k hne H L hH hL b x' y'| ≤
      (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ := by
  have hd := normalized_integer_pair_dist H hH (affinePairRowsOfLocations (x, y))
    (affinePairRowsOfLocations (x', y')) (smoothAffinePairRows t u b) hρ (fun i j => by
      fin_cases j
      · exact hx i
      · exact hy i)
  have hlip : LipschitzWith (smoothPairKernelLip (Fintype.card I) k C κ)
      (smoothPairProductDensity t u k hne H L hH hL) :=
    (smoothPairProductDensity_regularity t u k hne H L hH hL hC hκ ht hu hgap).2
  exact (hlip.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothPairErrorLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem uniform_pair_sum {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) :
    (Fintype.card X : ℝ) * Fintype.card Y *
        (FiniteProbabilityWeights.uniform X).mean
          (fun x => (FiniteProbabilityWeights.uniform Y).mean (f x)) = ∑ x, ∑ y, f x y := by
  simp_rw [FiniteProbabilityWeights.uniform_mean, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hX, hY]

theorem uniform_joint_residual_bound {X Y A B R : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (C : X → A) (D : Y → B) (F : X → R) (G : Y → R)
    (e : X → ℝ) (d : Y → ℝ) (joint k : X → Y → ℝ) (cell : A → B → R → ℝ)
    {V delta gamma L K epsilon zeta : ℝ} (hV : 0 < V)
    (hdelta : 0 ≤ delta) (hL : 0 ≤ L) (hepsilon : 0 ≤ epsilon) (hzeta : 0 ≤ zeta)
    (hp : ∀ r, (FiniteProbabilityWeights.uniform X).eventProbability (fun x => F x = r) ≤
      K / Fintype.card R)
    (hq : ∀ r, (FiniteProbabilityWeights.uniform Y).eventProbability (fun y => G y = r) ≤
      K / Fintype.card R)
    (he : ∀ a r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform X) C F e a r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a * delta / Fintype.card R)
    (hd : ∀ b r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform Y) D G d b r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform Y) D).weight b * gamma / Fintype.card R)
    (hcell : ∀ a b r, |cell a b r| ≤ L)
    (hoff : ∀ x y, F x ≠ G y → joint x y = 0)
    (hpoint : ∀ x y, F x = G y →
      |V * joint x y - (Fintype.card R : ℝ) * k x y| ≤ Fintype.card R * epsilon)
    (hgrid : ∀ x y, F x = G y → |k x y - cell (C x) (D y) (F x)| ≤ zeta) :
    |∑ x, ∑ y, joint x y * e x * d y| ≤
      ((Fintype.card X : ℝ) * Fintype.card Y / V) *
        (L * delta * gamma + (epsilon + zeta) * (K / 2 *
          ((FiniteProbabilityWeights.uniform X).mean (fun x => e x ^ 2) +
           (FiniteProbabilityWeights.uniform Y).mean (fun y => d y ^ 2)))) := by
  let p := FiniteProbabilityWeights.uniform X
  let q := FiniteProbabilityWeights.uniform Y
  let N : ℝ := Fintype.card R
  let a : X → Y → ℝ := fun x y => V * joint x y / N
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos
  have hnear (x : X) (y : Y) (h : F x = G y) : |a x y - k x y| ≤ epsilon := by
    have hid : a x y - k x y = (V * joint x y - N * k x y) / N := by
      dsimp only [a]
      field_simp [hN.ne']
    rw [hid, abs_div, abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    exact (hpoint x y h).trans_eq (mul_comm _ _)
  have happrox (x : X) (y : Y) (h : F x = G y) :
      |a x y - cell (C x) (D y) (F x)| ≤ epsilon + zeta :=
    (abs_sub_le (a x y) (k x y) (cell (C x) (D y) (F x))).trans
      (add_le_add (hnear x y h) (hgrid x y h))
  have hmain := finite_cell_kernel_correlation p q C D F G e d a cell
    hdelta hL (add_nonneg hepsilon hzeta) hp hq he hd hcell happrox
  have hpoint' (x : X) (y : Y) :
      N * (if F x = G y then a x y * e x * d y else 0) = V * (joint x y * e x * d y) := by
    by_cases h : F x = G y
    · simp only [h, ite_true, a]
      field_simp
    · simp [h, hoff x y h]
  have hscaled : N * p.mean (fun x => q.mean (fun y => if F x = G y then a x y * e x * d y else 0)) =
      V * p.mean (fun x => q.mean (fun y => joint x y * e x * d y)) := by
    calc
      _ = p.mean (fun x => q.mean (fun y => N *
          (if F x = G y then a x y * e x * d y else 0))) := by
        simp only [q.mean_const_mul, p.mean_const_mul]
      _ = _ := by simp only [hpoint', q.mean_const_mul, p.mean_const_mul]
  have hsum := uniform_pair_sum (fun x y => joint x y * e x * d y)
  have hid : (∑ x, ∑ y, joint x y * e x * d y) =
      ((Fintype.card X : ℝ) * Fintype.card Y / V) *
        (N * p.mean (fun x => q.mean (fun y => if F x = G y then a x y * e x * d y else 0))) := by
    rw [hscaled]
    change _ = _ * (V * (FiniteProbabilityWeights.uniform X).mean
      (fun x => (FiniteProbabilityWeights.uniform Y).mean (fun y => joint x y * e x * d y)))
    rw [← mul_assoc, div_mul_cancel₀ _ hV.ne']
    exact hsum.symm
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card X : ℝ) * Fintype.card Y / V)]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothSource_pair_kernel_reduction {J I A B R : Type*}
    [Fintype J] [Fintype I] [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (a S : Option J × I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (t u : J → ℤ) (T U : Finset (I → ℤ)) [Nonempty T] [Nonempty U]
    (e d : (I → ℤ) → ℝ) (heoff : ∀ x ∉ T, e x = 0) (hdoff : ∀ y ∉ U, d y = 0)
    (C : T → A) (D : U → B) (F : T → R) (G : U → R)
    (k : T → U → ℝ) (cell : A → B → R → ℝ)
    {V delta gamma L K epsilon zeta : ℝ} (hV : 0 < V)
    (hdelta : 0 ≤ delta) (hL : 0 ≤ L) (hepsilon : 0 ≤ epsilon) (hzeta : 0 ≤ zeta)
    (hp : ∀ r, (FiniteProbabilityWeights.uniform T).eventProbability (fun x => F x = r) ≤
      K / Fintype.card R)
    (hq : ∀ r, (FiniteProbabilityWeights.uniform U).eventProbability (fun y => G y = r) ≤
      K / Fintype.card R)
    (he : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform T) C F (fun x => e x.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform T) C).weight c * delta / Fintype.card R)
    (hd : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform U) D G (fun y => d y.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform U) D).weight c * gamma / Fintype.card R)
    (hcell : ∀ c c' r, |cell c c' r| ≤ L)
    (hoff : ∀ x : T, ∀ y : U, F x ≠ G y →
      ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u)
        (affinePairRowsOfLocations (x.val, y.val))).toReal = 0)
    (hpoint : ∀ x : T, ∀ y : U, F x = G y →
      |V * ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u)
        (affinePairRowsOfLocations (x.val, y.val))).toReal -
          (Fintype.card R : ℝ) * k x y| ≤ Fintype.card R * epsilon)
    (hgrid : ∀ x y, F x = G y → |k x y - cell (C x) (D y) (F x)| ≤ zeta) :
    |(smoothSourceFiniteWeights a S hS hZ).mean
      (fun z => e (smoothAffineSample t z.val) * d (smoothAffineSample u z.val))| ≤
      ((T.card : ℝ) * U.card / V) *
        (L * delta * gamma + (epsilon + zeta) * (K / 2 *
          ((FiniteProbabilityWeights.uniform T).mean (fun x => e x.val ^ 2) +
           (FiniteProbabilityWeights.uniform U).mean (fun y => d y.val ^ 2)))) := by
  rw [smoothSource_pair_correlation a S hS hZ t u T U e d heoff hdoff]
  have h := uniform_joint_residual_bound C D F G (fun x => e x.val) (fun y => d y.val)
    (fun x y => ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u)
      (affinePairRowsOfLocations (x.val, y.val))).toReal) k cell
    hV hdelta hL hepsilon hzeta hp hq he hd hcell hoff hpoint hgrid
  have hsum (f : (I → ℤ) → (I → ℤ) → ℝ) :
      (∑ x : T, ∑ y : U, f x.val y.val) = ∑ x ∈ T, ∑ y ∈ U, f x y := by
    have hi (x : I → ℤ) : (∑ y : U, f x y.val) = ∑ y ∈ U, f x y :=
      Finset.sum_coe_sort U (f x)
    simp_rw [hi]
    exact Finset.sum_coe_sort T (fun x => ∑ y ∈ U, f x y)
  rw [hsum (fun x y => ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u)
    (affinePairRowsOfLocations (x, y))).toReal * e x * d y)] at h
  simpa only [Fintype.card_coe, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem fullSmoothPairError_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ fullSmoothPairError n k Q C κ δ := by
  have he := smoothPairProbabilityError_nonneg k Q C κ δ hδ
  have hc : 0 ≤ smoothPairProbabilityCap k Q C κ := by
    unfold smoothPairProbabilityCap
    positivity
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he)
    (pow_nonneg (add_nonneg hc he) _)

theorem canonical_smooth_pair_correlation {J I A B : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (b : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (T U : Finset (I → ℤ)) [Nonempty T] [Nonempty U]
    (e d : (I → ℤ) → ℝ) (heoff : ∀ x ∉ T, e x = 0) (hdoff : ∀ y ∉ U, d y = 0)
    (P : T → A) (R : U → B) (cell : A → B → (I → ZMod (affinePairModulus t u)) → ℝ)
    {alpha beta cap mass zeta : ℝ} (halpha : 0 ≤ alpha) (hcap : 0 ≤ cap) (hzeta : 0 ≤ zeta)
    (hp : ∀ r, (FiniteProbabilityWeights.uniform T).eventProbability
      (fun x => integerVectorResidue (affinePairModulus t u) x.val = r) ≤
      mass / (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (hq : ∀ r, (FiniteProbabilityWeights.uniform U).eventProbability
      (fun y => integerVectorResidue (affinePairModulus t u) y.val = r) ≤
      mass / (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (he : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform T) P
      (fun x => integerVectorResidue (affinePairModulus t u) x.val) (fun x => e x.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform T) P).weight c * alpha /
        (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (hd : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform U) R
      (fun y => integerVectorResidue (affinePairModulus t u) y.val) (fun y => d y.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform U) R).weight c * beta /
        (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (hcell : ∀ c c' r, |cell c c' r| ≤ cap)
    (hgrid : ∀ x : T, ∀ y : U,
      integerVectorResidue (affinePairModulus t u) x.val = integerVectorResidue (affinePairModulus t u) y.val →
      |shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) b x.val y.val -
        cell (P x) (R y) (integerVectorResidue (affinePairModulus t u) x.val)| ≤ zeta) :
    |(smoothSourceFiniteWeights (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => e (smoothAffineSample t z.val) * d (smoothAffineSample u z.val))| ≤
      ((T.card : ℝ) * U.card / ∏ i, H i ^ 2) *
        (cap * alpha * beta + (fullSmoothPairError (Fintype.card I) k Q C κ δ + zeta) * (mass / 2 *
          ((FiniteProbabilityWeights.uniform T).mean (fun x => e x.val ^ 2) +
           (FiniteProbabilityWeights.uniform U).mean (fun y => d y.val ^ 2)))) := by
  let : NeZero (affinePairModulus t u) := ⟨(affinePairModulus_pos t u k hne).ne'⟩
  have hV : (0 : ℝ) < ∏ i, H i ^ 2 :=
    Finset.prod_pos (fun i _ => pow_pos (hH i) _)
  refine smoothSource_pair_kernel_reduction
    (fun z => (b z : ℝ)) (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
    (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ
    t u T U e d heoff hdoff P R
    (fun x => integerVectorResidue (affinePairModulus t u) x.val)
    (fun y => integerVectorResidue (affinePairModulus t u) y.val)
    (fun x y => shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) b x.val y.val)
    cell hV halpha hcap (fullSmoothPairError_nonneg _ k Q C κ δ hδ) hzeta
    ?_ ?_ ?_ ?_ hcell ?_ ?_ hgrid
  · simpa only [integerVectorResidue_card, Nat.cast_pow] using hp
  · simpa only [integerVectorResidue_card, Nat.cast_pow] using hq
  · simpa only [integerVectorResidue_card, Nat.cast_pow] using he
  · simpa only [integerVectorResidue_card, Nat.cast_pow] using hd
  · intro x y hxy
    rw [affinePairPMF_zero_off_residue _ t u x.val y.val hxy, ENNReal.toReal_zero]
  · intro x y hxy
    simpa only [integerVectorResidue_card, Nat.cast_pow] using
      canonical_pair_point_error t u k hne H Q hH hL hC hκ hδ hδ1 ht hu hgap hQ hmesh hsmall
        b hZ x.val y.val hxy

end Erdos3

end

section

namespace Erdos3

noncomputable def smoothPairErrorCoefficient {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) : ℝ := fullSmoothPairError n k Q C κ 1

theorem smoothPairErrorCoefficient_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) : 0 ≤ smoothPairErrorCoefficient n k Q C κ :=
  fullSmoothPairError_nonneg n k Q C κ 1 zero_le_one

theorem smoothPairProbabilityError_mul {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (Q : ℕ) (C κ δ : ℝ) :
    smoothPairProbabilityError k Q C κ δ = smoothPairProbabilityError k Q C κ 1 * δ := by
  simp only [smoothPairProbabilityError, mul_one]

theorem fullSmoothPairError_le_linear {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    fullSmoothPairError n k Q C κ δ ≤ smoothPairErrorCoefficient n k Q C κ * δ := by
  have hE := smoothPairProbabilityError_nonneg k Q C κ 1 zero_le_one
  have hcap : 0 ≤ smoothPairProbabilityCap k Q C κ := by unfold smoothPairProbabilityCap; positivity
  have hEd : 0 ≤ smoothPairProbabilityError k Q C κ 1 * δ := mul_nonneg hE hδ
  have hle : smoothPairProbabilityError k Q C κ 1 * δ ≤ smoothPairProbabilityError k Q C κ 1 := by
    nlinarith
  unfold fullSmoothPairError smoothPairErrorCoefficient
  rw [smoothPairProbabilityError_mul k Q C κ δ]
  calc
    _ ≤ n * (smoothPairProbabilityError k Q C κ 1 * δ) *
        (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ 1) ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg hcap hEd) (add_le_add le_rfl hle) n)
        (mul_nonneg (Nat.cast_nonneg _) hEd)
    _ = _ := by unfold fullSmoothPairError; ring

end Erdos3

end

section

namespace Erdos3

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem smoothPairRowLipschitz_le_exp (k : J) {P : ℝ} (hP : 0 ≤ P)
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    (smoothPairRowLipschitz k : ℝ) ≤ Real.exp (2 * P + 3) := by
  have hd : (Fintype.card {j : J // j ≠ k} : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_subtype_le (fun j : J => j ≠ k)
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hsum : (Fintype.card {j : J // j ≠ k} : ℝ) + 2 ≤ Real.exp (P + 3) := by
    rw [Real.exp_add]
    nlinarith
  simp only [smoothPairRowLipschitz, NNReal.coe_mul, Nat.cast_add, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (P + 3) * Real.exp P := mul_le_mul hsum hprofile (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem smoothPairScaleRatio_le_exp {C κ P : ℝ}
    (hC0 : 0 ≤ C) (hκ0 : 0 < κ) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P) :
    4 * C / κ ≤ Real.exp (2 * P + 4) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  rw [div_eq_mul_inv]
  calc
    _ ≤ Real.exp 4 * Real.exp P * Real.exp P := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

theorem smoothPairQuadraticFactor_le_exp (k : J) {C κ P : ℝ}
    (hC0 : 0 ≤ C) (hκ0 : 0 < κ) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp (5 * P + 10) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hU := smoothPairScaleRatio_le_exp hC0 hκ0 hC hκ
  calc
    _ ≤ Real.exp 2 * (Real.exp (2 * P + 4)) ^ 2 * Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; ring

theorem smoothPairProbabilityCap_le_exp (k : J) (Q : ℕ) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hQ : (Q : ℝ) ≤ Real.exp P) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    smoothPairProbabilityCap k Q C κ ≤ Real.exp (6 * P + 11) := by
  have hfactor := smoothPairQuadraticFactor_le_exp k hC0 hκ0 hC hκ hpow
  have hproduct : (Q : ℝ) * (2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k}) ≤
      Real.exp (6 * P + 10) := by
    calc
      _ ≤ Real.exp P * Real.exp (5 * P + 10) := mul_le_mul hQ hfactor (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp ((6 * P + 10) + 1) := one_add_le_exp_succ (by linarith) hproduct
    _ = _ := by congr 1; ring

theorem smoothPairKernelBaseCap_le_exp (k : J) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (smoothPairKernelBaseCap k C κ : ℝ) ≤ Real.exp (5 * P + 11) := by
  apply coe_toNNReal_le_exp
  calc
    _ ≤ Real.exp ((5 * P + 10) + 1) := one_add_le_exp_succ (by linarith)
      (smoothPairQuadraticFactor_le_exp k hC0 hκ0 hC hκ hpow)
    _ = _ := by congr 1; ring

theorem smoothPairKernelBaseLip_le_exp (k : J) {C κ P : ℝ}
    (hC0 : 0 ≤ C) (hκ0 : 0 < κ) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (smoothPairKernelBaseLip k C κ : ℝ) ≤ Real.exp (8 * P + 14) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hU := smoothPairScaleRatio_le_exp hC0 hκ0 hC hκ
  apply coe_toNNReal_le_exp
  calc
    _ ≤ Real.exp 2 * (Real.exp (2 * P + 4)) ^ 3 * Real.exp P * Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; ring

theorem smoothPairKernelCap_le_exp (n : ℕ) (k : J) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (smoothPairKernelCap n k C κ : ℝ) ≤ Real.exp ((n : ℝ) * (5 * P + 11)) := by
  simpa only [smoothPairKernelCap, NNReal.coe_pow, Real.exp_nat_mul] using
    pow_le_pow_left₀ (NNReal.coe_nonneg (smoothPairKernelBaseCap k C κ))
      (smoothPairKernelBaseCap_le_exp k hP hC0 hκ0 hC hκ hpow) n

theorem smoothPairKernelLip_le_exp (n : ℕ) (k : J) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hn : (n : ℝ) ≤ Real.exp P) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (smoothPairKernelLip n k C κ : ℝ) ≤ Real.exp ((n : ℝ) * (5 * P + 11) + 9 * P + 14) := by
  have hbase := smoothPairKernelBaseLip_le_exp k hC0 hκ0 hC hκ hrow hpow
  have hcap := smoothPairKernelCap_le_exp n k hP hC0 hκ0 hC hκ hpow
  simp only [smoothPairKernelLip, NNReal.coe_mul, NNReal.coe_natCast]
  calc
    _ ≤ Real.exp P * Real.exp (8 * P + 14) * Real.exp ((n : ℝ) * (5 * P + 11)) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem smoothPair_pivot_card (k : J) : Fintype.card {j : J // j ≠ k} = Fintype.card J - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem smoothPairRowLipschitz_pivot (k l : J) : smoothPairRowLipschitz k = smoothPairRowLipschitz l := by
  simp only [smoothPairRowLipschitz, smoothPair_pivot_card]

theorem smoothPairProbabilityError_pivot (k l : J) (Q : ℕ) (C κ δ : ℝ) :
    smoothPairProbabilityError k Q C κ δ = smoothPairProbabilityError l Q C κ δ := by
  simp only [smoothPairProbabilityError, smoothPair_pivot_card, smoothPairRowLipschitz_pivot k l]

theorem smoothPairProbabilityCap_pivot (k l : J) (Q : ℕ) (C κ : ℝ) :
    smoothPairProbabilityCap k Q C κ = smoothPairProbabilityCap l Q C κ := by
  simp only [smoothPairProbabilityCap, smoothPair_pivot_card]

theorem fullSmoothPairError_pivot (n : ℕ) (k l : J) (Q : ℕ) (C κ δ : ℝ) :
    fullSmoothPairError n k Q C κ δ = fullSmoothPairError n l Q C κ δ := by
  simp only [fullSmoothPairError, smoothPairProbabilityCap_pivot k l, smoothPairProbabilityError_pivot k l]

theorem smoothPairKernelCap_pivot (n : ℕ) (k l : J) (C κ : ℝ) :
    smoothPairKernelCap n k C κ = smoothPairKernelCap n l C κ := by
  simp only [smoothPairKernelCap, smoothPairKernelBaseCap, smoothPair_pivot_card]

theorem smoothPairKernelLip_pivot (n : ℕ) (k l : J) (C κ : ℝ) :
    smoothPairKernelLip n k C κ = smoothPairKernelLip n l C κ := by
  simp only [smoothPairKernelLip, smoothPairKernelCap_pivot n k l, smoothPairKernelBaseLip,
    smoothPair_pivot_card, smoothPairRowLipschitz_pivot k l]

end Erdos3

end

section

namespace Erdos3

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def smoothPairRowErrorLog (d : ℕ) (P : ℝ) : ℝ :=
  (16 + 4 * d) * P + 16 * d + 48

theorem smoothPairRowErrorLog_nonneg (d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ smoothPairRowErrorLog d P := by
  unfold smoothPairRowErrorLog
  positivity

theorem smoothPairProbabilityError_one_le_exp (k : J) (Q : ℕ) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hQ : (Q : ℝ) ≤ Real.exp P) (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P) :
    smoothPairProbabilityError k Q C κ 1 ≤
      Real.exp (smoothPairRowErrorLog (Fintype.card {j : J // j ≠ k}) P) := by
  have hlift : Real.exp P ≤ Real.exp (2 * P + 4) := Real.exp_le_exp.mpr (by linarith)
  have hV : (Fintype.card J : ℝ) * C ≤ Real.exp (2 * P + 4) := by
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hcard hC hC0 (Real.exp_nonneg _)
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h1 : (1 : ℝ) ≤ Real.exp (2 * P + 4) := Real.one_le_exp_iff.mpr (by linarith)
  have h := normalizedFiberErrorConstant_le_exp 2 (Fintype.card {j : J // j ≠ k})
    (smoothPairRowLipschitz k) (by linarith : 0 ≤ 2 * P + 4)
    (Nat.cast_nonneg Q) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (hQ.trans hlift) (smoothPairScaleRatio_le_exp hC0 hκ0 hC hκ) hV h1 h1 (hrow.trans hlift)
  simp only [smoothPairProbabilityError, mul_one]
  apply h.trans_eq
  congr 1
  unfold smoothPairRowErrorLog
  ring

noncomputable def smoothPairErrorLog (n d : ℕ) (P : ℝ) : ℝ :=
  P + smoothPairRowErrorLog d P + n * (smoothPairRowErrorLog d P + 6 * P + 12)

theorem smoothPairErrorLog_nonneg (n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ smoothPairErrorLog n d P := by
  have hr := smoothPairRowErrorLog_nonneg d hP
  unfold smoothPairErrorLog
  positivity

theorem smoothPairErrorCoefficient_le_exp (n : ℕ) (k : J) (Q : ℕ) {C κ P : ℝ}
    (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hn : (n : ℝ) ≤ Real.exp P) (hQ : (Q : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P)
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    smoothPairErrorCoefficient n k Q C κ ≤
      Real.exp (smoothPairErrorLog n (Fintype.card {j : J // j ≠ k}) P) := by
  let d := Fintype.card {j : J // j ≠ k}
  have hr := smoothPairProbabilityError_one_le_exp k Q hP hC0 hκ0 hQ hC hκ hcard hrow
  have hc := smoothPairProbabilityCap_le_exp k Q hP hC0 hκ0 hQ hC hκ hpow
  have hsum : smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ 1 ≤
      Real.exp (smoothPairRowErrorLog d P + 6 * P + 12) := by
    have hh := add_le_exp_add_one (by linarith : 0 ≤ 6 * P + 11)
      (smoothPairRowErrorLog_nonneg d hP) hc hr
    apply hh.trans_eq
    congr 1
    ring
  have hr0 := smoothPairProbabilityError_nonneg k Q C κ 1 zero_le_one
  have hc0 : 0 ≤ smoothPairProbabilityCap k Q C κ := by unfold smoothPairProbabilityCap; positivity
  unfold smoothPairErrorCoefficient fullSmoothPairError
  calc
    _ ≤ Real.exp P * Real.exp (smoothPairRowErrorLog d P) *
        (Real.exp (smoothPairRowErrorLog d P + 6 * P + 12)) ^ n := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1

theorem smoothPairMeshCoefficient_le_exp (k : J) {P : ℝ}
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P) :
    (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k ≤
      Real.exp (4 * (2 + (Fintype.card {j : J // j ≠ k} : ℝ)) + P) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ (Real.exp 4) ^ (2 + Fintype.card {j : J // j ≠ k}) * Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PhysicalBoxKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem physicalBox_pair_kernel_grid_error {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    {C κ ρ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) (b : Option J × I → ℤ)
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1)
    (hlength : ∀ i c, ((P i).length c : ℝ) ≤ ρ * H i)
    (x y : translatedIntegerBox lo N) :
    |shiftedPairLocationKernel t u k hne H L hH hL b x.val y.val -
      shiftedPairLocationKernel t u k hne H L hH hL b
        (fun i => intervalCellLower (lo i) (P i) (physicalBoxCell lo N P x i))
        (fun i => intervalCellLower (lo i) (P i) (physicalBoxCell lo N P y i))| ≤
      (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ := by
  exact shiftedPairLocationKernel_grid_error t u k hne H L hH hL hC hκ hρ ht hu hgap b _ _ _ _
    (fun i => (physicalBoxCell_distance_lower lo N P hstep x i).trans (hlength i _))
    (fun i => (physicalBoxCell_distance_lower lo N P hstep y i).trans (hlength i _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxPairCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem box_smooth_pair_correlation {J I A B : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (b : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (loT hiT loU hiU : I → ℤ)
    (hlenT : ∀ i, loT i < hiT i) (hlenU : ∀ i, loU i < hiU i)
    (hwidthT : ∀ i, (affinePairModulus t u : ℝ) ≤ ((hiT i - loT i : ℤ) : ℝ))
    (hwidthU : ∀ i, (affinePairModulus t u : ℝ) ≤ ((hiU i - loU i : ℤ) : ℝ))
    (T U : Finset (I → ℤ)) [Nonempty T] [Nonempty U]
    (hT : T = Fintype.piFinset (fun i => Finset.Ico (loT i) (hiT i)))
    (hU : U = Fintype.piFinset (fun i => Finset.Ico (loU i) (hiU i)))
    (e d : (I → ℤ) → ℝ) (heoff : ∀ x ∉ T, e x = 0) (hdoff : ∀ y ∉ U, d y = 0)
    (P : T → A) (R : U → B) (cell : A → B → (I → ZMod (affinePairModulus t u)) → ℝ)
    {alpha beta cap zeta : ℝ} (halpha : 0 ≤ alpha) (hcap : 0 ≤ cap) (hzeta : 0 ≤ zeta)
    (he : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform T) P
      (fun x => integerVectorResidue (affinePairModulus t u) x.val) (fun x => e x.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform T) P).weight c * alpha /
        (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (hd : ∀ c r, |finiteCellResidueMean (FiniteProbabilityWeights.uniform U) R
      (fun y => integerVectorResidue (affinePairModulus t u) y.val) (fun y => d y.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform U) R).weight c * beta /
        (affinePairModulus t u : ℝ) ^ Fintype.card I)
    (hcell : ∀ c c' r, |cell c c' r| ≤ cap)
    (hgrid : ∀ x : T, ∀ y : U,
      integerVectorResidue (affinePairModulus t u) x.val = integerVectorResidue (affinePairModulus t u) y.val →
      |shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) b x.val y.val -
        cell (P x) (R y) (integerVectorResidue (affinePairModulus t u) x.val)| ≤ zeta) :
    |(smoothSourceFiniteWeights (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => e (smoothAffineSample t z.val) * d (smoothAffineSample u z.val))| ≤
      ((T.card : ℝ) * U.card / ∏ i, H i ^ 2) *
        (cap * alpha * beta + (fullSmoothPairError (Fintype.card I) k Q C κ δ + zeta) * ((2 : ℝ) ^ Fintype.card I / 2 *
          ((FiniteProbabilityWeights.uniform T).mean (fun x => e x.val ^ 2) +
           (FiniteProbabilityWeights.uniform U).mean (fun y => d y.val ^ 2)))) := by
  subst T
  subst U
  refine canonical_smooth_pair_correlation t u k hne H Q hH hL hC hκ hδ hδ1
    ht hu hgap hQ hmesh hsmall b hZ _ _ e d heoff hdoff P R cell halpha hcap hzeta
    ?_ ?_ he hd hcell hgrid
  · exact uniform_interval_box_residue_bound loT hiT hlenT (affinePairModulus t u)
      (affinePairModulus_pos t u k hne) hwidthT
  · exact uniform_interval_box_residue_bound loU hiU hlenU (affinePairModulus t u)
      (affinePairModulus_pos t u k hne) hwidthU

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerBoxCutoffLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerBoxGcdCutoff (d : ℕ) (C epsilon : ℝ) : ℕ :=
  ⌈2 * (2 : ℝ) ^ (d - 1) * (1 + C) / epsilon⌉₊ + 1

noncomputable def integerBoxNearRatio (d : ℕ) (epsilon : ℝ) : ℝ :=
  replacementAccuracy (2 * (3 : ℝ) ^ d) epsilon

noncomputable def integerBoxPairScale (d : ℕ) (C epsilon : ℝ) : ℝ :=
  max (integerBoxGcdCutoff d C epsilon : ℝ) (1 / integerBoxNearRatio d epsilon)

noncomputable def integerBoxRetainedGap (d D : ℕ) (c epsilon : ℝ) : ℝ :=
  (D : ℝ) * integerBoxNearRatio d epsilon * c

theorem integerBoxGcdCutoff_spec (d : ℕ) {C epsilon : ℝ}
    (heps : 0 < epsilon) :
    0 < integerBoxGcdCutoff d C epsilon ∧
      (2 : ℝ) ^ (d - 1) * (1 + C) / integerBoxGcdCutoff d C epsilon ≤ epsilon / 2 := by
  have hp : 0 < integerBoxGcdCutoff d C epsilon := by
    unfold integerBoxGcdCutoff
    omega
  refine ⟨hp, ?_⟩
  have hpr : (0 : ℝ) < integerBoxGcdCutoff d C epsilon := by exact_mod_cast hp
  have hceil : 2 * (2 : ℝ) ^ (d - 1) * (1 + C) / epsilon ≤
      (integerBoxGcdCutoff d C epsilon : ℝ) := by
    unfold integerBoxGcdCutoff
    push_cast
    linarith [Nat.le_ceil (2 * (2 : ℝ) ^ (d - 1) * (1 + C) / epsilon)]
  have hh := (div_le_iff₀ heps).mp hceil
  apply (div_le_iff₀ hpr).mpr
  nlinarith

theorem integerBoxNearRatio_spec (d : ℕ) {epsilon : ℝ} (heps : 0 < epsilon) :
    0 < integerBoxNearRatio d epsilon ∧ integerBoxNearRatio d epsilon ≤ 1 ∧
      (3 : ℝ) ^ d * integerBoxNearRatio d epsilon ≤ epsilon / 2 := by
  have h := replacementAccuracy_spec (by positivity : 0 ≤ 2 * (3 : ℝ) ^ d) heps
  change 0 < integerBoxNearRatio d epsilon ∧ integerBoxNearRatio d epsilon ≤ 1 ∧
    2 * (3 : ℝ) ^ d * integerBoxNearRatio d epsilon ≤ epsilon at h
  exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩

theorem integerBoxBadPairBudget_of_cutoffs (d R : ℕ) {C epsilon M : ℝ}
    (hd : 2 ≤ d) (hC : 0 ≤ C) (heps : 0 < epsilon)
    (hscale : integerBoxPairScale d C epsilon ≤ M) (hR : (R : ℝ) ≤ C * M) :
    integerBoxBadPairBudget d (integerBoxGcdCutoff d C epsilon) R
      ⌊integerBoxNearRatio d epsilon * M⌋₊ M ≤ epsilon := by
  have hB := integerBoxGcdCutoff_spec d (C := C) heps
  have hnu := integerBoxNearRatio_spec d heps
  have hBM : (integerBoxGcdCutoff d C epsilon : ℝ) ≤ M := (le_max_left _ _).trans hscale
  have hM : 0 < M := (by exact_mod_cast hB.1 : (0 : ℝ) < integerBoxGcdCutoff d C epsilon).trans_le hBM
  have hinv : 1 / M ≤ integerBoxNearRatio d epsilon := by
    have h := (le_max_right (integerBoxGcdCutoff d C epsilon : ℝ)
      (1 / integerBoxNearRatio d epsilon)).trans hscale
    have hh := (div_le_iff₀ hnu.1).mp h
    apply (div_le_iff₀ hM).mpr
    nlinarith
  have h := integerBoxBadPairBudget_le_linear d (integerBoxGcdCutoff d C epsilon) R
    ⌊integerBoxNearRatio d epsilon * M⌋₊ hd hB.1 hBM hC hR
    (Nat.floor_le (mul_nonneg hnu.1.le hM.le)) hinv hnu.2.1
  linarith [hB.2, hnu.2.2]

theorem integerBoxRetainedGap_spec (d D : ℕ) {c epsilon L M : ℝ}
    (hD : 0 < D) (hc : 0 < c) (heps : 0 < epsilon) (hside : c * L ≤ M) :
    0 < integerBoxRetainedGap d D c epsilon ∧
      integerBoxRetainedGap d D c epsilon * L ≤
        (D : ℝ) * (⌊integerBoxNearRatio d epsilon * M⌋₊ + 1 : ℕ) := by
  have hnu := (integerBoxNearRatio_spec d heps).1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · unfold integerBoxRetainedGap
    positivity
  · unfold integerBoxRetainedGap
    push_cast
    calc
      _ = (D : ℝ) * (integerBoxNearRatio d epsilon * (c * L)) := by ring
      _ ≤ (D : ℝ) * (integerBoxNearRatio d epsilon * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hside hnu.le) hDr.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hDr.le

end Erdos3

end

section

namespace Erdos3

theorem integerBoxGcdCutoff_le_exp (d : ℕ) {C epsilon P : ℝ}
    (hC0 : 0 ≤ C) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hpow : (2 : ℝ) ^ (d - 1) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (integerBoxGcdCutoff d C epsilon : ℝ) ≤ Real.exp (3 * P + 6) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hsum := one_add_le_exp_succ hP hC
  have hx : 2 * (2 : ℝ) ^ (d - 1) * (1 + C) / epsilon ≤ Real.exp (3 * P + 3) := by
    calc
      _ = 2 * (2 : ℝ) ^ (d - 1) * (1 + C) * epsilon⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ Real.exp 2 * Real.exp P * Real.exp (P + 1) * Real.exp P := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hceil := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (d - 1) * (1 + C) / epsilon)).le
  have hbase : 1 ≤ Real.exp (3 * P + 3) := Real.one_le_exp_iff.mpr (by linarith)
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    (integerBoxGcdCutoff d C epsilon : ℝ) ≤ Real.exp (3 * P + 3) + 2 := by
      unfold integerBoxGcdCutoff
      push_cast
      linarith
    _ ≤ 3 * Real.exp (3 * P + 3) := by linarith
    _ ≤ Real.exp 3 * Real.exp (3 * P + 3) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem integerBoxNearRatio_inverse_le_exp (d : ℕ) {epsilon P : ℝ}
    (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hpow : 2 * (3 : ℝ) ^ d ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (integerBoxNearRatio d epsilon)⁻¹ ≤ Real.exp (2 * P + 2) :=
  replacementAccuracy_inverse_le_exp (by positivity) heps0 hP hpow heps

theorem integerBoxPairScale_le_exp (d : ℕ) {C epsilon P : ℝ}
    (hC0 : 0 ≤ C) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hpow2 : (2 : ℝ) ^ (d - 1) ≤ Real.exp P)
    (hpow3 : 2 * (3 : ℝ) ^ d ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    integerBoxPairScale d C epsilon ≤ Real.exp (3 * P + 6) := by
  apply max_le (integerBoxGcdCutoff_le_exp d hC0 heps0 hP hpow2 hC heps)
  rw [one_div]
  exact (integerBoxNearRatio_inverse_le_exp d heps0 hP hpow3 heps).trans
    (Real.exp_le_exp.mpr (by linarith))

theorem integerBoxRetainedGap_inverse_le_exp (d D : ℕ) {c epsilon P : ℝ}
    (hD : 0 < D) (hc0 : 0 < c) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hpow : 2 * (3 : ℝ) ^ d ≤ Real.exp P)
    (hc : c⁻¹ ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    (integerBoxRetainedGap d D c epsilon)⁻¹ ≤ Real.exp (3 * P + 2) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDinv : (D : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hD1
  have hnu0 := (integerBoxNearRatio_spec d heps0).1
  have hnu := integerBoxNearRatio_inverse_le_exp d heps0 hP hpow heps
  calc
    _ = (D : ℝ)⁻¹ * (integerBoxNearRatio d epsilon)⁻¹ * c⁻¹ := by
      simp only [integerBoxRetainedGap, mul_inv_rev]
      ring
    _ ≤ 1 * Real.exp (2 * P + 2) * Real.exp P := by gcongr
    _ = _ := by rw [one_mul, ← Real.exp_add]; congr 1; ring

theorem integerBoxGcdModulus_le_exp (d D : ℕ) {C epsilon P : ℝ}
    (hC0 : 0 ≤ C) (heps0 : 0 < epsilon) (hP : 0 ≤ P)
    (hpow : (2 : ℝ) ^ (d - 1) ≤ Real.exp P)
    (hD : (D : ℝ) ≤ Real.exp P) (hC : C ≤ Real.exp P) (heps : epsilon⁻¹ ≤ Real.exp P) :
    ((D * integerBoxGcdCutoff d C epsilon : ℕ) : ℝ) ≤ Real.exp (4 * P + 6) := by
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp P * Real.exp (3 * P + 6) :=
      mul_le_mul hD (integerBoxGcdCutoff_le_exp d hC0 heps0 hP hpow hC heps)
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedSourceSideBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem prepared_slice_length_fraction {cost N length : ℝ}
    (hloss : N ≤ Real.exp cost * length) :
    Real.exp (-cost) * N ≤ length := by
  calc
    _ ≤ Real.exp (-cost) * (Real.exp cost * length) :=
      mul_le_mul_of_nonneg_left hloss (Real.exp_nonneg _)
    _ = length := by rw [← mul_assoc, ← Real.exp_add]; simp

theorem prepared_source_cost_add_required {p required : ℝ} {c e : ℕ}
    (hp : 2 ≤ p) (hrequired : required ≤ (p + 2) ^ e) :
    (p + 2) ^ c + required ≤ (p + 2) ^ (max c e + 1) := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hc : (p + 2) ^ c ≤ (p + 2) ^ max c e :=
    pow_le_pow_right₀ hbase (Nat.le_max_left _ _)
  have he : (p + 2) ^ e ≤ (p + 2) ^ max c e :=
    pow_le_pow_right₀ hbase (Nat.le_max_right _ _)
  rw [pow_succ]
  have hpow : 0 ≤ (p + 2) ^ max c e := by positivity
  nlinarith

theorem prepared_source_side_budget {p required N length : ℝ} {c e : ℕ}
    (hp : 2 ≤ p) (hrequired : required ≤ (p + 2) ^ e)
    (hlarge : Real.exp ((p + 2) ^ (max c e + 1)) ≤ N)
    (hloss : N ≤ Real.exp ((p + 2) ^ c) * length) :
    Real.exp required ≤ length ∧
      Real.exp (-((p + 2) ^ c)) * N ≤ length := by
  refine ⟨?_, prepared_slice_length_fraction hloss⟩
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((p + 2) ^ c))
  calc
    Real.exp ((p + 2) ^ c) * Real.exp required =
        Real.exp ((p + 2) ^ c + required) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + 2) ^ (max c e + 1)) :=
      Real.exp_le_exp.mpr (prepared_source_cost_add_required hp hrequired)
    _ ≤ N := hlarge
    _ ≤ Real.exp ((p + 2) ^ c) * length := hloss

theorem prepared_source_side_budgets {X : Type*} {p required : ℝ} {c e : ℕ}
    (hp : 2 ≤ p) (hrequired : required ≤ (p + 2) ^ e)
    (N length : X → ℕ)
    (hlarge : ∀ i, Real.exp ((p + 2) ^ (max c e + 1)) ≤ N i)
    (hloss : ∀ i, (N i : ℝ) ≤ Real.exp ((p + 2) ^ c) * length i) :
    (∀ i, Real.exp required ≤ (length i : ℝ)) ∧
      (∀ i, Real.exp (-((p + 2) ^ c)) * N i ≤ (length i : ℝ)) := by
  have h i := prepared_source_side_budget hp hrequired (hlarge i) (hloss i)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.DenseResidueScalarRectangleGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped Classical
variable {J : Type*} {N : J → ℕ} {q : ℕ}

theorem length_le_parent (S : ResidueBoxSlice N q) (hq : 0 < q) (j : J) :
    S.length j ≤ N j := by
  by_cases hl : 0 < S.length j
  · have hi := S.inside j (S.length j - 1) (by omega)
    have hm : S.length j - 1 ≤ q * (S.length j - 1) := by
      exact Nat.le_mul_of_pos_left _ hq
    omega
  · omega

theorem scalarRectangle_geometry (S : ResidueBoxSlice N q) (hq : 0 < q)
    {L density ratio : ℝ} (hL : 1 ≤ L) (hdensity : 0 < density)
    (hratio : 1 ≤ ratio) (hlong : 4 ≤ density * L)
    (hN : ∀ j, (N j : ℝ) ≤ ratio * L)
    (hlength : ∀ j, density * L / 2 ≤ (S.length j : ℝ)) :
    (∀ j, 2 ≤ S.length j) ∧
    (∀ j, S.length j ≤ ⌈ratio * L⌉₊) ∧
    (⌈ratio * L⌉₊ : ℝ) ≤ (4 * ratio / density) * (density * L / 2) ∧
    (∀ j, |(S.start j : ℝ) / L| ≤ 2 * ratio) ∧
    (∀ j, |((S.start j : ℝ) + (q : ℝ) * S.length j) / L| ≤ 2 * ratio) := by
  have hLpos : 0 < L := by linarith
  have hratio0 : 0 ≤ ratio := by linarith
  have hlen2 (j) : 2 ≤ S.length j := by
    exact_mod_cast (show (2 : ℝ) ≤ S.length j by linarith [hlength j])
  refine ⟨hlen2, ?_, ?_, ?_, ?_⟩
  · intro j
    exact_mod_cast ((Nat.cast_le.mpr (S.length_le_parent hq j) :
      (S.length j : ℝ) ≤ N j).trans (hN j)).trans (Nat.le_ceil _)
  · have hc : (⌈ratio * L⌉₊ : ℝ) ≤ ratio * L + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hratio0 hLpos.le)).le
    have hprod : 1 ≤ ratio * L := one_le_mul_of_one_le_of_one_le hratio hL
    have he : (4 * ratio / density) * (density * L / 2) = 2 * ratio * L := by
      field_simp
      ring
    rw [he]
    linarith
  · intro j
    exact (S.fullSliceRectangle_endpoint_bounds_two hlen2 hLpos hN j).1.trans
      (by linarith)
  · intro j
    exact (S.fullSliceRectangle_endpoint_bounds_two hlen2 hLpos hN j).2

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ComparableScalarSliceParameterBox
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

variable {J : Type*} {P : J → ℕ} {q : ℕ}

theorem comparableScalarSliceParameterBox_bounds (S : ResidueBoxSlice P q) (hq : 0 < q)
    {L density ratio : ℝ} (hL : 1 ≤ L) (hdensity : 0 < density)
    (hratio : 1 ≤ ratio) (hlong : 4 ≤ density * L)
    (hP : ∀ j, (P j : ℝ) ≤ ratio * L)
    (hlen : ∀ j, density * L / 2 ≤ (S.length j : ℝ)) :
    (∀ j, (0 : ℤ) < (S.length j : ℤ)) ∧
    0 < density * L / 2 ∧
    (∀ j, density * L / 2 ≤ (((S.length j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (S.length j : ℤ) - 0 ≤ (⌈ratio * L⌉₊ : ℤ)) ∧
    (⌈ratio * L⌉₊ : ℝ) ≤ (4 * ratio / density) * (density * L / 2) ∧
    (density / 2) * L ≤ density * L / 2 ∧
    (∀ j, |(((S.start j : ℤ) + (q : ℤ) * 0 : ℤ) : ℝ) / L| ≤ 2 * ratio) ∧
    (∀ j, |(((S.start j : ℤ) + (q : ℤ) * (S.length j : ℤ) : ℤ) : ℝ) / L| ≤
      2 * ratio) := by
  obtain ⟨hlen2, hwidth, hwidthRatio, hleft, hright⟩ :=
    S.scalarRectangle_geometry hq hL hdensity hratio hlong hP hlen
  refine ⟨?_, by positivity, ?_, ?_, hwidthRatio, ?_, ?_, ?_⟩
  · intro j
    exact_mod_cast (show 0 < S.length j by have := hlen2 j; omega)
  · intro j
    simpa only [sub_zero, Int.cast_natCast] using hlen j
  · intro j
    simpa only [sub_zero] using (show (S.length j : ℤ) ≤ (⌈ratio * L⌉₊ : ℤ) by
      exact_mod_cast hwidth j)
  · apply le_of_eq
    ring
  · intro j
    simpa only [mul_zero, add_zero, Int.cast_natCast] using hleft j
  · intro j
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hright j

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RelativePatchRankTightening
noncomputable section
namespace OAI

section

namespace Erdos3

theorem RelativePatchSliceConclusion.tighten_rank
    {X : Type*} [Fintype X] {s : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ}
    {target cost : ℝ} {rankBound : ℕ}
    (h : RelativePatchSliceConclusion s N f target rankBound cost) :
    RelativePatchSliceConclusion s N f target (min rankBound ⌊cost⌋₊) cost := by
  obtain ⟨q,hq,S,d,A,hlength,hd,hcomplexity,hscore⟩ := h
  have hdp : d ≤ ⌊cost⌋₊ := Nat.le_floor ((relativePatchComplexity_rank_le A).trans hcomplexity)
  exact ⟨q,hq,S,d,A,hlength,le_min hd hdp,hcomplexity,hscore⟩

theorem RelativePatchAbsoluteRule.tighten_rank {s n₀ d₀ : ℕ} {p a Λ : ℝ}
    (h : RelativePatchAbsoluteRule s n₀ p a Λ d₀) :
    RelativePatchAbsoluteRule s n₀ p a Λ (min d₀ ⌊p⌋₊) := by
  intro N hprime hinj hratio hsize f hf hfree hmean
  exact (h N hprime hinj hratio hsize f hf hfree hmean).tighten_rank

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RelativePatchStageTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem relativePatchSliceScore_antitone {X : Type*} [Fintype X] {s d q : ℕ}
    {N : X → ℕ} (S : ResidueBoxSlice N q) (f : (X → ℤ) → ℝ)
    (A : PolynomialPatch X s d) {target target' : ℝ} (h : target' ≤ target) :
    relativePatchSliceScore S f target A ≤ relativePatchSliceScore S f target' A := by
  apply Finset.expect_le_expect
  intro x _
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left h _)
    (A.value_mem_Icc (fun i => ((x i).val : ℝ))).1

theorem RelativePatchSliceConclusion.target_mono {X : Type*} [Fintype X]
    {s : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {target target' cost : ℝ} {D : ℕ}
    (h : RelativePatchSliceConclusion s N f target D cost) (htarget : target' ≤ target) :
    RelativePatchSliceConclusion s N f target' D cost := by
  obtain ⟨q, hq, S, d, A, hlength, hd, hcomplexity, hscore⟩ := h
  exact ⟨q, hq, S, d, A, hlength, hd, hcomplexity,
    hscore.trans (relativePatchSliceScore_antitone S f A htarget)⟩

theorem RelativePatchSliceConclusion.later_stage_target {X : Type*} [Fintype X]
    {s stage stage' D : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {τ Λ cost : ℝ}
    (h : RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage + 1) * Λ) D cost)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hΛ : 0 ≤ Λ) (hstage : stage ≤ stage') :
    RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage' + 1) * Λ) D cost := by
  apply h.target_mono
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (sub_nonneg.mpr hτ.2) (by linarith [hτ.1])
      (Nat.add_le_add_right hstage 1)) hΛ

theorem RelativePatchSliceConclusion.prescribed_discount {X : Type*} [Fintype X]
    {s stage D : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {τ ε Λ cost : ℝ}
    (h : RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage + 1) * Λ) D cost)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hΛ : 0 ≤ Λ) (hstage : stage ≤ s)
    (hbudget : ((s + 1 : ℕ) : ℝ) * τ ≤ ε) :
    RelativePatchSliceConclusion s N f ((1 - ε) * Λ) D cost :=
  h.target_mono (recursive_density_discount_scaled hΛ hτ
    (Nat.add_le_add_right hstage 1) hbudget)

theorem RelativePatchInductionRule.apply_later_discount
    {s n₀ stage stage' : ℕ} {τ : ℝ} {cutoff cost : ℝ → ℝ}
    (h : RelativePatchInductionRule s n₀ stage τ cutoff cost)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hstages : stage ≤ stage')
    (p a Λ : ℝ) (d₀ : ℕ) (hp : 2 ≤ p) (ha : Real.exp (-p) ≤ a)
    (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hX : (Fintype.card X : ℝ) ≤ p) (N : X → ℕ)
    (hN : ∀ i, Real.exp (cutoff p) ≤ (N i : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (d : ℕ) (A : PolynomialPatch X s d) (hA : relativePatchComplexity A ≤ p)
    (hstage : relativePatchDistinctWeights A ≤ stage)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a A) :
    RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage' + 1) * Λ)
      (d₀ + s * d) (cost p) :=
  (h p a Λ d₀ hp ha haΛ hΛ habsolute X hX N hN f hf hfree d A hA hstage hscore).later_stage_target
    hτ (((Real.exp_pos (-p)).le.trans ha).trans haΛ) hstages

theorem RelativePatchInductionRule.apply_all_weights_discount
    {s n₀ : ℕ} {τ ε : ℝ} {cutoff cost : ℝ → ℝ}
    (h : RelativePatchInductionRule s n₀ s τ cutoff cost)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hbudget : ((s + 1 : ℕ) : ℝ) * τ ≤ ε)
    (p a Λ : ℝ) (d₀ : ℕ) (hp : 2 ≤ p) (ha : Real.exp (-p) ≤ a)
    (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hX : (Fintype.card X : ℝ) ≤ p) (N : X → ℕ)
    (hN : ∀ i, Real.exp (cutoff p) ≤ (N i : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (d : ℕ) (A : PolynomialPatch X s d) (hA : relativePatchComplexity A ≤ p)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a A) :
    RelativePatchSliceConclusion s N f ((1 - ε) * Λ) (d₀ + s * d) (cost p) :=
  (h p a Λ d₀ hp ha haΛ hΛ habsolute X hX N hN f hf hfree d A hA
    (relativePatchDistinctWeights_le_degree A) hscore).prescribed_discount
      hτ (((Real.exp_pos (-p)).le.trans ha).trans haΛ) (le_refl s) hbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CeilingExponentialTreeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem ceil_exp_branch_count {n : ℕ} {B : ℝ}
    (hn : (n : ℝ) ≤ Real.exp B) : n ≤ ⌈Real.exp B⌉₊ :=
  Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

theorem ceiling_exp_tree_vertices_le (depth : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (((depth + 1) * (max 1 ⌈Real.exp B⌉₊) ^ depth : ℕ) : ℝ) ≤
      Real.exp (((depth : ℝ) + 1) + (depth : ℝ) * (B + 1)) := by
  have hceil : 1 ≤ ⌈Real.exp B⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos B)
  have hdepth : (depth : ℝ) + 1 ≤ Real.exp ((depth : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((depth : ℝ) + 1)]
  rw [max_eq_right hceil, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  calc
    _ ≤ Real.exp ((depth : ℝ) + 1) * (Real.exp (B + 1)) ^ depth :=
      mul_le_mul hdepth
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_exp_le_exp_add_one hB) depth)
        (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CandidateFrontFactorMassBlockBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem candidateFrontFactor_block_le_power (s m Ctotal : ℕ)
    {p markInput ci : ℝ} (hp : 0 ≤ p) (hmark : markInput ≤ ci)
    (hci : ci ≤ (p + 2) ^ Ctotal) :
    (s : ℝ) * (markInput * m) ≤ (p + 2) ^ (Ctotal + s * m) := by
  have hbase : 0 ≤ p + 2 := by linarith only [hp]
  have htwo : ((s * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s * m) := by
    exact_mod_cast (show s * m < 2 ^ (s * m) from Nat.lt_two_pow_self).le
  have hcoefficient : ((s * m : ℕ) : ℝ) ≤ (p + 2) ^ (s * m) :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [hp]) (s * m))
  calc
    _ = ((s * m : ℕ) : ℝ) * markInput := by simp only [Nat.cast_mul]; ring
    _ ≤ ((s * m : ℕ) : ℝ) * (p + 2) ^ Ctotal :=
      mul_le_mul_of_nonneg_left (hmark.trans hci) (Nat.cast_nonneg _)
    _ ≤ (p + 2) ^ (s * m) * (p + 2) ^ Ctotal :=
      mul_le_mul_of_nonneg_right hcoefficient (pow_nonneg hbase _)
    _ = (p + 2) ^ (Ctotal + s * m) := by rw [← pow_add, Nat.add_comm]

theorem exists_candidateFrontFactor_block_power_budget (s m Ctotal : ℕ) :
    ∃ Cblock : ℕ, Ctotal ≤ Cblock ∧
      ∀ p : ℝ, 0 ≤ p → ∀ markInput ci : ℝ,
        markInput ≤ ci → ci ≤ (p + 2) ^ Ctotal →
        (s : ℝ) * (markInput * m) ≤ (p + 2) ^ Cblock := by
  refine ⟨Ctotal + s * m, Nat.le_add_right _ _, ?_⟩
  intro p hp markInput ci hmark hci
  exact candidateFrontFactor_block_le_power s m Ctotal hp hmark hci

theorem candidateFrontFactor_uniform_block_le_power (s Ctotal : ℕ)
    {m : ℕ} {p markInput ci : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hmark : markInput ≤ ci) (hci : ci ≤ (p + 2) ^ Ctotal) :
    (s : ℝ) * (markInput * m) ≤ (p + 2) ^ (Ctotal + s + 1) := by
  have hbase : 0 ≤ p + 2 := by linarith only [hp]
  have htwo : (s : ℝ) ≤ (2 : ℝ) ^ s := by
    exact_mod_cast (show s < 2 ^ s from Nat.lt_two_pow_self).le
  have hs : (s : ℝ) ≤ (p + 2) ^ s :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [hp]) s)
  have hcoefficient : (s : ℝ) * m ≤ (p + 2) ^ s * (p + 2) :=
    mul_le_mul hs (by linarith only [hm]) (Nat.cast_nonneg _) (pow_nonneg hbase _)
  calc
    _ = ((s : ℝ) * m) * markInput := by ring
    _ ≤ ((s : ℝ) * m) * (p + 2) ^ Ctotal :=
      mul_le_mul_of_nonneg_left (hmark.trans hci) (by positivity)
    _ ≤ ((p + 2) ^ s * (p + 2)) * (p + 2) ^ Ctotal :=
      mul_le_mul_of_nonneg_right hcoefficient (pow_nonneg hbase _)
    _ = (p + 2) ^ (Ctotal + s + 1) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega

theorem candidateFrontFactor_massLog_le
    {v V n p qCommon common mass0 : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ V) (hn0 : 0 ≤ n) (hn : n ≤ p)
    (hq0 : 0 ≤ qCommon) (hq : qCommon ≤ common) (hmass : mass0 ≤ p) :
    v * n + ((qCommon + 2) ^ 5 + qCommon) + mass0 ≤
      p + V * p + ((common + 2) ^ 5 + common) := by
  have hproduct : v * n ≤ V * p := mul_le_mul hv hn hn0 (hv0.trans hv)
  have hpower : (qCommon + 2) ^ 5 ≤ (common + 2) ^ 5 :=
    pow_le_pow_left₀ (by linarith only [hq0]) (by linarith only [hq]) 5
  linarith only [hproduct, hpower, hq, hmass]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ScalarLatePrimeCutoffPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_scalarLatePrimeCutoff_power_budget (d r E C F A : ℕ) :
    ∃ G : ℕ, 2 ≤ G ∧ ∀ b : ℝ, 0 ≤ b →
      let p := (b + 2) ^ E
      let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
      let t := (target + 2) ^ C
      (p + F) ^ F ≤ (b + 2) ^ G ∧ (t + 2) ^ A ≤ (b + 2) ^ G := by
  let Pscalar : Polynomial ℕ := ((Polynomial.X + 2) ^ E + Polynomial.C F) ^ F
  let Psample : Polynomial ℕ :=
    ((Polynomial.C (8 * (r * d + 1)) * ((Polynomial.X + 2) ^ E + 1) + 2) ^ C + 2) ^ A
  obtain ⟨G, hG, hbound⟩ := exists_natPolynomial_fixed_power_budget (Pscalar + Psample)
  refine ⟨G, hG, ?_⟩
  intro b hb p target t
  have hsum : (p + F) ^ F + (t + 2) ^ A ≤ (b + 2) ^ G := by
    simpa [Pscalar, Psample, p, target, t, Polynomial.eval₂_pow] using hbound b hb
  have hscalar : 0 ≤ (p + F) ^ F := by dsimp only [p]; positivity
  have hsample : 0 ≤ (t + 2) ^ A := by dsimp only [t, target, p]; positivity
  exact ⟨(le_add_of_nonneg_right hsample).trans hsum,
    (le_add_of_nonneg_left hscalar).trans hsum⟩

theorem exists_scalarLatePrimeCutoff_composite_power_budget (d r E C F A H : ℕ) :
    ∃ G : ℕ, 2 ≤ G ∧ ∀ p : ℝ, 2 ≤ p →
      let b := (p + 2) ^ H
      let scalarInput := (b + 2) ^ E
      let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (scalarInput + 1)
      let t := (target + 2) ^ C
      (scalarInput + F) ^ F ≤ (p + 2) ^ G ∧ (t + 2) ^ A ≤ (p + 2) ^ G := by
  obtain ⟨G, hG, hbudget⟩ := exists_scalarLatePrimeCutoff_power_budget d r E C F A
  refine ⟨(H + 1) * G, by nlinarith, ?_⟩
  intro p hp b scalarInput target t
  have hbase : 1 ≤ p + 2 := by linarith
  have hb : 1 ≤ b := one_le_pow₀ hbase
  have hshift : b + 2 ≤ (p + 2) ^ (H + 1) := by
    rw [pow_succ']
    change b + 2 ≤ (p + 2) * b
    nlinarith
  have hcompose : (b + 2) ^ G ≤ (p + 2) ^ ((H + 1) * G) := by
    calc
      _ ≤ ((p + 2) ^ (H + 1)) ^ G := pow_le_pow_left₀ (by linarith) hshift G
      _ = _ := (pow_mul _ _ _).symm
  have h := hbudget b (by linarith)
  exact ⟨h.1.trans hcompose, h.2.trans hcompose⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RelativeActualRankBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem relative_actual_rank_reconstruction_le
    {s d d₀ old removed : ℕ} (hremoved : removed ≤ old)
    (hreturned : d ≤ d₀ + s * (old - removed)) :
    d + s * removed ≤ d₀ + s * old := by
  calc
    d + s * removed ≤ d₀ + s * (old - removed) + s * removed :=
      Nat.add_le_add_right hreturned _
    _ = d₀ + s * old := by
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hremoved]

theorem relative_actual_rank_reconstruction_budget
    {s d removed bound : ℕ} {childCost p : ℝ}
    (hchild : 0 ≤ childCost) (hd : d ≤ min bound ⌊childCost⌋₊)
    (hremoved : (removed : ℝ) ≤ p) :
    ((d + s * removed : ℕ) : ℝ) ≤ childCost + (s : ℝ) * p := by
  have hdim : (d : ℝ) ≤ childCost :=
    (Nat.cast_le.mpr (hd.trans (min_le_right _ _))).trans (Nat.floor_le hchild)
  simpa only [Nat.cast_add, Nat.cast_mul] using
    add_le_add hdim (mul_le_mul_of_nonneg_left hremoved (Nat.cast_nonneg s))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarEndpointScalePowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_scalarEndpointScale_power_budget
    (n r E C H early : ℕ) (hE : 2 ≤ E) (hC : 2 ≤ C)
    (hH : max 1 early ≤ H) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ p : ℝ, 2 ≤ p →
      let b := (p + 2) ^ H
      let scalarInput := (b + 2) ^ E
      let target := 8 * ((r * n : ℕ) + 1 : ℝ) * (scalarInput + 1)
      let t := (target + 2) ^ C
      p ≤ t ∧ (p + 2) ^ early ≤ t ∧
        (r : ℝ) * Real.exp t ≤ Real.exp ((p + 2) ^ L) := by
  let tPoly : Polynomial ℕ :=
    (Polynomial.C (8 * (r * n + 1)) *
      ((((Polynomial.X + 2) ^ H + 2) ^ E) + 1) + 2) ^ C
  obtain ⟨L, hL, hbound⟩ :=
    exists_natPolynomial_fixed_power_budget (tPoly + Polynomial.C r)
  refine ⟨L, hL, ?_⟩
  intro p hp b scalarInput target t
  have hp0 : 0 ≤ p := by linarith
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hscalar0 : 0 ≤ scalarInput := by dsimp only [scalarInput]; positivity
  have htarget0 : 0 ≤ target := by dsimp only [target]; positivity
  have hpB : p ≤ b := le_power_budget hp0 ((le_max_left 1 early).trans hH)
  have hBscalar : b ≤ scalarInput := le_power_budget hb0 (by omega)
  have hcoefficient : (1 : ℝ) ≤ 8 * ((r * n : ℕ) + 1 : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (r * n)
    linarith
  have hscalarTarget : scalarInput ≤ target := by
    calc
      _ ≤ scalarInput + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hcoefficient
  have hTargetT : target ≤ t := le_power_budget htarget0 (by omega)
  have hBT : b ≤ t := hBscalar.trans (hscalarTarget.trans hTargetT)
  have hearlyB : (p + 2) ^ early ≤ b :=
    pow_le_pow_right₀ (by linarith) ((le_max_right 1 early).trans hH)
  refine ⟨hpB.trans hBT, hearlyB.trans hBT, ?_⟩
  have hmajor : t + (r : ℝ) ≤ (p + 2) ^ L := by
    simpa [tPoly, b, scalarInput, target, t, Polynomial.eval₂_pow] using hbound p hp0
  have hr : (r : ℝ) ≤ Real.exp (r : ℝ) := by
    linarith [Real.add_one_le_exp (r : ℝ)]
  calc
    _ ≤ Real.exp (r : ℝ) * Real.exp t :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ = Real.exp (t + r) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hmajor

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RelativeRankZeroSource
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem RelativePatchPowerInductionRule.of_mean_increment
    {s n₀ E d₀ : ℕ} {τ p a Λ : ℝ}
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hp : 2 ≤ p) (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hX : (Fintype.card X : ℝ) ≤ p)
    (N : X → ℕ) (hN : ∀ i, Real.exp ((p + 2) ^ E) ≤ (N i : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hmean : 2 * a ≤ 𝔼 x ∈ integerBox N, f x) :
    RelativePatchSliceConclusion s N f ((1 - τ) ^ (s + 1) * Λ) d₀ ((p + 2) ^ E) := by
  let A := PolynomialPatch.constant X s 1 (by constructor <;> norm_num)
  have hval (t : X → ℝ) : A.value t = 1 := PolynomialPatch.constant_value _ _ t
  have hbox : (integerBox N).Nonempty := by
    refine ⟨0, (mem_integerBox N _).mpr (fun i => ⟨le_rfl, ?_⟩)⟩
    have hi : (0 : ℝ) < N i := (Real.exp_pos _).trans_le (hN i)
    change (0 : ℤ) < N i
    exact_mod_cast hi
  have hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a A := by
    simp only [relativePatchBoxScore, hval, mul_one,
      Finset.expect_sub_distrib, Finset.expect_const hbox]
    linarith
  have hcomp : relativePatchComplexity A ≤ p := by
    have hlip : A.kernel.lip = 0 := PolynomialPatch.constant_lip _ _
    rw [relativePatchComplexity, hlip]
    norm_num only [NNReal.coe_zero, Nat.cast_zero, add_zero, zero_add, Real.log_one]
    linarith
  have hstage : relativePatchDistinctWeights A ≤ s := by
    rw [(relativePatchDistinctWeights_eq_zero_iff A).mpr rfl]
    exact Nat.zero_le _
  simpa only [Nat.mul_zero, Nat.add_zero] using hrelative p a Λ d₀ hp ha haΛ hΛ habsolute
    X hX N hN f hf hfree 0 A hcomp hstage hscore

end Erdos3

end

end OAI
end

