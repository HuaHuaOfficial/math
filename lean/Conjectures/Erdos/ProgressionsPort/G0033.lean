import Conjectures.Erdos.ProgressionsPort.G0028
import Conjectures.Erdos.ProgressionsPort.G0029

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.TranslationShearExponentialOver
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {R σ : Type*} [CommRing R] [Algebra ℚ R]
  {w : σ ⊕ Unit → ℕ}

omit [Algebra ℚ R] in
theorem translationShear_derivation_rename
    (D : PolynomialShearLieAlgebra w R) (b : σ → R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i)) (P : MvPolynomial σ R) :
    ∃ Q : MvPolynomial σ R, D.val (rename Sum.inl P) = rename Sum.inl Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
      obtain ⟨P', hP'⟩ := hP
      obtain ⟨Q', hQ'⟩ := hQ
      exact ⟨P' + Q', by simp only [map_add, hP', hQ']⟩
  | mul_X P i hP =>
      obtain ⟨P', hP'⟩ := hP
      refine ⟨P * C (b i) + X i * P', ?_⟩
      simp only [map_mul, rename_X, D.val.leibniz, hb, hP', smul_eq_mul,
        map_add, rename_C]

theorem translationShear_exp_extra_coordinate
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    ∃ Q : MvPolynomial σ R,
      polynomialShearExp D (X (Sum.inr ())) = X (Sum.inr ()) + rename Sum.inl Q := by
  classical
  let S : Submodule R (MvPolynomial (σ ⊕ Unit) R) :=
    LinearMap.range (rename (R := R) (Sum.inl : σ → σ ⊕ Unit)).toLinearMap
  have hpow (k : ℕ) : (D.val.toLinearMap ^ (k + 1)) (X (Sum.inr ())) ∈ S := by
    induction k with
    | zero => exact ⟨P, by simpa using hP.symm⟩
    | succ k ih =>
        obtain ⟨Q, hQ⟩ := ih
        obtain ⟨Q', hQ'⟩ := translationShear_derivation_rename D b hb Q
        refine ⟨Q', ?_⟩
        rw [pow_succ', Module.End.mul_apply, ← hQ]
        exact hQ'.symm
  have hmem : polynomialShearExp D (X (Sum.inr ())) - X (Sum.inr ()) ∈ S := by
    rw [polynomialShearExp_eq_sum D (weightedSupportLE_X w (Sum.inr ())),
      Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Module.End.one_apply,
      one_smul, add_sub_cancel_right]
    apply (S.restrictScalars ℚ).sum_mem
    intro k hk
    exact (S.restrictScalars ℚ).smul_mem _ (hpow k)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨Q, ?_⟩
  change rename Sum.inl Q = polynomialShearExp D (X (Sum.inr ())) - X (Sum.inr ()) at hQ
  rw [hQ]
  abel

theorem existsUnique_translation_of_shear_exp
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    ∃! g : PolynomialTranslationGroupOver R σ,
      PolynomialTranslationGroupOver.actionMonoidHom g = (polynomialShearExpAut D).val := by
  obtain ⟨Q, hQ⟩ := translationShear_exp_extra_coordinate D b P hb hP
  apply PolynomialTranslationGroupOver.existsUnique_action_of_shape
    (polynomialShearExpAut D).val b Q
  · intro i
    exact polynomialShearExp_X_of_derivation_eq_C D (Sum.inl i) (b i) (hb i)
  · exact hQ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.TranslationPhaseCharacterBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {B : Type*} [Fintype B]

theorem translationPhaseCharacter_left_increment_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε) (hmass : realPolynomialMass z.polynomial ≤ ε) :
    ‖(Real.fourierChar (translationPhaseArgument D₀ (z * g) β) : ℂ) -
      (Real.fourierChar (translationPhaseArgument D₀ g β) : ℂ)‖ ≤
      (2 * Real.pi) * (1 + realPolynomialMass D₀ * Fintype.card B * d) * ε := by
  have hphase := translationPhaseArgument_left_increment_bound D₀ z g β
    hε hdegree hres hnew hbase hmass
  exact (real_fourierChar_norm_sub_le _ _).trans
    ((mul_le_mul_of_nonneg_left hphase (by positivity)).trans_eq (by ring))

theorem translationPhaseCharacter_left_increment_mass_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε) (hmass : realPolynomialMass z.polynomial ≤ ε) :
    ‖(Real.fourierChar (translationPhaseArgument D₀ (z * g) β) : ℂ) -
      (Real.fourierChar (translationPhaseArgument D₀ g β) : ℂ)‖ ≤
      (2 * Real.pi) * (1 + M * Fintype.card B * d) * ε := by
  apply (translationPhaseCharacter_left_increment_bound D₀ z g β hε hdegree
    hres hnew hbase hmass).trans
  gcongr

theorem translationPhaseFunction_left_increment_on_chart_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℤ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hchart : ∀ i, |g.base i - (β i : ℝ)| < 1 / 2)
    (hchart' : ∀ i, |(z * g).base i - (β i : ℝ)| < 1 / 2)
    (hbase : ∀ i, |z.base i| ≤ ε) (hmass : realPolynomialMass z.polynomial ≤ ε) :
    ‖translationPhaseFunction D₀ (z * g) - translationPhaseFunction D₀ g‖ ≤
      (2 * Real.pi) * (1 + M * Fintype.card B * d) * ε := by
  rw [translationPhaseFunction_on_chart D₀ (z * g) β hchart',
    translationPhaseFunction_on_chart D₀ g β hchart]
  apply translationPhaseCharacter_left_increment_mass_bound D₀ z g
    (fun i => (β i : ℝ)) hε hdegree hD ?_ ?_ hbase hmass
  · intro i
    rw [abs_sub_comm]
    exact (hchart i).le.trans (by norm_num)
  · intro i
    have he : (β i : ℝ) - g.base i - z.base i =
        -((z * g).base i - (β i : ℝ)) := by
      simp only [PolynomialTranslationGroupOver.base_mul, Pi.add_apply]
      ring
    rw [he, abs_neg]
    exact (hchart' i).le.trans (by norm_num)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationPhasePointBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {B : Type*} [Fintype B]

theorem translationPhaseArgument_left_increment_point_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (hp : |eval (β - g.base) z.polynomial| ≤ ε) :
    |translationPhaseArgument D₀ (z * g) β - translationPhaseArgument D₀ g β| ≤
      (1 + realPolynomialMass D₀ * Fintype.card B * d) * ε := by
  rw [translationPhaseArgument_left_increment]
  have hdiff (i : B) : |(β - g.base - z.base) i - (β - g.base) i| ≤ ε := by
    change |β i - g.base i - z.base i - (β i - g.base i)| ≤ ε
    rw [show β i - g.base i - z.base i - (β i - g.base i) = -z.base i by ring,
      abs_neg]
    exact hbase i
  have hD : |eval (β - g.base - z.base) D₀ - eval (β - g.base) D₀| ≤
      realPolynomialMass D₀ * Fintype.card B * d * ε := by
    have h := abs_aeval_sub_aeval_mass_box_bound D₀
      (β - g.base - z.base) (β - g.base) (B := 1)
      le_rfl hε hnew hres hdiff hdegree
    simpa only [MvPolynomial.aeval_eq_eval, one_pow, mul_one] using h
  calc
    _ ≤ |eval (β - g.base) z.polynomial| +
      |eval (β - g.base - z.base) D₀ - eval (β - g.base) D₀| := abs_add_le _ _
    _ ≤ ε + realPolynomialMass D₀ * Fintype.card B * d * ε := add_le_add hp hD
    _ = _ := by ring

theorem translationPhaseArgument_left_increment_point_mass_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (hp : |eval (β - g.base) z.polynomial| ≤ ε) :
    |translationPhaseArgument D₀ (z * g) β - translationPhaseArgument D₀ g β| ≤
      (1 + M * Fintype.card B * d) * ε := by
  apply (translationPhaseArgument_left_increment_point_bound D₀ z g β hε hdegree
    hres hnew hbase hp).trans
  gcongr

theorem translationPhaseCharacter_left_increment_point_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hres : ∀ i, |β i - g.base i| ≤ 1)
    (hnew : ∀ i, |β i - g.base i - z.base i| ≤ 1)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (hp : |eval (β - g.base) z.polynomial| ≤ ε) :
    ‖(Real.fourierChar (translationPhaseArgument D₀ (z * g) β) : ℂ) -
      (Real.fourierChar (translationPhaseArgument D₀ g β) : ℂ)‖ ≤
      (2 * Real.pi) * (1 + M * Fintype.card B * d) * ε := by
  have hphase := translationPhaseArgument_left_increment_point_mass_bound D₀ z g β
    hε hdegree hD hres hnew hbase hp
  exact (real_fourierChar_norm_sub_le _ _).trans
    ((mul_le_mul_of_nonneg_left hphase (by positivity)).trans_eq (by ring))

omit [Fintype B] in

theorem translation_residual_unit_boxes_of_quarter
    (z g : PolynomialTranslationGroupOver ℝ B) (β : B → ℝ) {ε : ℝ}
    (hε : ε ≤ 1 / 4) (hres : ∀ i, |β i - g.base i| ≤ 1 / 4)
    (hbase : ∀ i, |z.base i| ≤ ε) :
    (∀ i, |β i - g.base i| ≤ 1) ∧
      ∀ i, |β i - g.base i - z.base i| ≤ 1 := by
  constructor
  · intro i
    exact (hres i).trans (by norm_num)
  · intro i
    apply (abs_sub _ _).trans
    have hr := hres i
    have hz := hbase i
    linarith

theorem translationPhaseArgument_left_increment_quarter_point_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε) (hεquarter : ε ≤ 1 / 4)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hres : ∀ i, |β i - g.base i| ≤ 1 / 4)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (hp : |eval (β - g.base) z.polynomial| ≤ ε) :
    |translationPhaseArgument D₀ (z * g) β - translationPhaseArgument D₀ g β| ≤
      (1 + M * Fintype.card B * d) * ε := by
  obtain ⟨hres', hnew⟩ := translation_residual_unit_boxes_of_quarter z g β hεquarter hres hbase
  exact translationPhaseArgument_left_increment_point_mass_bound D₀ z g β
    hε hdegree hD hres' hnew hbase hp

theorem translationPhaseCharacter_left_increment_quarter_point_bound
    (D₀ : MvPolynomial B ℝ) (z g : PolynomialTranslationGroupOver ℝ B)
    (β : B → ℝ) {d : ℕ} {ε M : ℝ} (hε : 0 ≤ ε) (hεquarter : ε ≤ 1 / 4)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hres : ∀ i, |β i - g.base i| ≤ 1 / 4)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (hp : |eval (β - g.base) z.polynomial| ≤ ε) :
    ‖(Real.fourierChar (translationPhaseArgument D₀ (z * g) β) : ℂ) -
      (Real.fourierChar (translationPhaseArgument D₀ g β) : ℂ)‖ ≤
      (2 * Real.pi) * (1 + M * Fintype.card B * d) * ε := by
  obtain ⟨hres', hnew⟩ := translation_residual_unit_boxes_of_quarter z g β hεquarter hres hbase
  exact translationPhaseCharacter_left_increment_point_bound D₀ z g β
    hε hdegree hD hres' hnew hbase hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AlgebraicMajorIntegerRestoration
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*}

theorem weightedHomogeneousComponent_fractional_restoration
    (F : MvPolynomial σ ℝ) (w : σ → ℕ) (d : ℕ) :
    weightedHomogeneousComponent w d F =
      weightedHomogeneousComponent w d (fractionalCoefficientPolynomial F) +
        MvPolynomial.map (Int.castRingHom ℝ)
          (weightedHomogeneousComponent w d (floorIntegerPolynomial F)) := by
  classical
  conv_lhs => rw [← floorIntegerPolynomial_add_fractionalCoefficientPolynomial F]
  rw [map_add, add_comm]
  congr 1
  ext a
  simp only [coeff_weightedHomogeneousComponent, coeff_map]
  split_ifs <;> simp

noncomputable def restoredMajorRemainder (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (R : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  R + MvPolynomial.map (Int.castRingHom ℚ)
    (weightedHomogeneousComponent w d (floorIntegerPolynomial F))

theorem restoredMajorRemainder_coefficientGrid (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (R : MvPolynomial σ ℚ) (q : ℕ)
    (hR : (fun a => R.coeff a) ∈ denominatorGrid q) :
    (fun a => (restoredMajorRemainder F w d R).coeff a) ∈ denominatorGrid q :=
  add_integerPolynomial_coefficientGrid R
    (weightedHomogeneousComponent w d (floorIntegerPolynomial F)) q hR

theorem integerPolynomial_map_rat_real (I : MvPolynomial σ ℤ) :
    MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.map (Int.castRingHom ℚ) I) =
      MvPolynomial.map (Int.castRingHom ℝ) I := by
  ext a
  simp only [coeff_map]
  simp

theorem restoredMajorRemainder_eval (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (R : MvPolynomial σ ℚ) (z : σ → ℝ) :
    eval₂ (algebraMap ℚ ℝ) z (restoredMajorRemainder F w d R) =
      eval₂ (algebraMap ℚ ℝ) z R +
        eval z (MvPolynomial.map (Int.castRingHom ℝ)
          (weightedHomogeneousComponent w d (floorIntegerPolynomial F))) := by
  rw [restoredMajorRemainder, eval₂_add]
  congr 1
  rw [← eval_map, integerPolynomial_map_rat_real]

theorem restoredMajorRemainder_isWeightedHomogeneous (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (R : MvPolynomial σ ℚ)
    (hR : R.IsWeightedHomogeneous w d) :
    (restoredMajorRemainder F w d R).IsWeightedHomogeneous w d := by
  apply hR.add
  intro a ha
  apply weightedHomogeneousComponent_isWeightedHomogeneous
    (w := w) d (floorIntegerPolynomial F)
  intro hz
  apply ha
  simp only [coeff_map, hz, map_zero]

theorem restoredMajorRemainder_degree (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (d : ℕ) (R : MvPolynomial σ ℚ)
    (hR : R ∈ weightedSupportLE w d) :
    restoredMajorRemainder F w d R ∈ weightedSupportLE w d := by
  apply (weightedSupportLE w d).add_mem hR
  intro a ha
  have hi : (MvPolynomial.map (Int.castRingHom ℚ)
      (weightedHomogeneousComponent w d (floorIntegerPolynomial F))).IsWeightedHomogeneous w d := by
    intro a ha
    apply weightedHomogeneousComponent_isWeightedHomogeneous
      (w := w) d (floorIntegerPolynomial F)
    intro hz
    apply ha
    simp only [coeff_map, hz, map_zero]
  exact (hi (mem_support_iff.mp ha)).le

theorem restoredMajorRemainder_totalDegree_le (F : MvPolynomial σ ℝ)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) (R : MvPolynomial σ ℚ)
    {r : ℕ} (hR : R.totalDegree ≤ r) (hdr : d ≤ r) :
    (restoredMajorRemainder F w d R).totalDegree ≤ r := by
  have hI : MvPolynomial.map (Int.castRingHom ℚ)
      (weightedHomogeneousComponent w d (floorIntegerPolynomial F)) ∈
        weightedSupportLE w d := by
    simpa only [restoredMajorRemainder, zero_add] using
      restoredMajorRemainder_degree F w d 0 (Submodule.zero_mem _)
  have hdeg : (MvPolynomial.map (Int.castRingHom ℚ)
      (weightedHomogeneousComponent w d (floorIntegerPolynomial F))).totalDegree ≤ d := by
    unfold totalDegree
    apply Finset.sup_le
    intro a ha
    exact (exponentSum_le_positive_weight w hw a).trans (hI ha)
  exact (totalDegree_add _ _).trans (max_le hR (hdeg.trans hdr))

theorem algebraic_major_integer_restoration_identity
    (F : MvPolynomial σ ℝ) (w : σ → ℕ) (d : ℕ)
    (S : MvPolynomial τ ℝ) (R : MvPolynomial σ ℚ)
    (chart : (σ → ℝ) → (τ → ℝ)) (Ω : Set (σ → ℝ))
    (hidentity : ∀ z ∈ Ω,
      eval z (weightedHomogeneousComponent w d (fractionalCoefficientPolynomial F)) =
        eval (chart z) S + eval₂ (algebraMap ℚ ℝ) z R)
    (z : σ → ℝ) (hz : z ∈ Ω) :
    eval z (weightedHomogeneousComponent w d F) =
      eval (chart z) S + eval₂ (algebraMap ℚ ℝ) z (restoredMajorRemainder F w d R) := by
  rw [weightedHomogeneousComponent_fractional_restoration, map_add, hidentity z hz,
    restoredMajorRemainder_eval, add_assoc]

theorem algebraic_major_restore_integer_coefficients
    {U B : Type*} (F : MvPolynomial (U ⊕ B) ℝ)
    (w : U ⊕ B → ℕ) (d : ℕ) (K : Submodule ℝ (B → ℝ))
    (A : B → MvPolynomial U ℝ) (H : U → ℝ)
    (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ) (q : ℕ)
    (hgrid : (fun a => R.coeff a) ∈ denominatorGrid q)
    (hdegree : R ∈ weightedSupportLE w d)
    (hidentity : ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b)
          (weightedHomogeneousComponent w d (fractionalCoefficientPolynomial F)) =
        eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R) :
    let R' := restoredMajorRemainder F w d R
    (fun a => R'.coeff a) ∈ denominatorGrid q ∧ R' ∈ weightedSupportLE w d ∧
      ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b) (weightedHomogeneousComponent w d F) =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
            eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R' := by
  refine ⟨restoredMajorRemainder_coefficientGrid F w d R q hgrid,
    restoredMajorRemainder_degree F w d R hdegree, ?_⟩
  intro u b hb
  rw [weightedHomogeneousComponent_fractional_restoration, map_add, hidentity u b hb,
    restoredMajorRemainder_eval, add_assoc]

theorem algebraic_major_restore_integer_coefficients_totalDegree
    {U B : Type*} (F : MvPolynomial (U ⊕ B) ℝ)
    (w : U ⊕ B → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (K : Submodule ℝ (B → ℝ)) (A : B → MvPolynomial U ℝ) (H : U → ℝ)
    (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ) (q r : ℕ)
    (hgrid : (fun a => R.coeff a) ∈ denominatorGrid q)
    (hdegree : R.totalDegree ≤ r) (hdr : d ≤ r)
    (hidentity : ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b)
          (weightedHomogeneousComponent w d (fractionalCoefficientPolynomial F)) =
        eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R) :
    let R' := restoredMajorRemainder F w d R
    (fun a => R'.coeff a) ∈ denominatorGrid q ∧ R'.totalDegree ≤ r ∧
      ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b) (weightedHomogeneousComponent w d F) =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
            eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R' := by
  refine ⟨restoredMajorRemainder_coefficientGrid F w d R q hgrid,
    restoredMajorRemainder_totalDegree_le F w hw d R hdegree hdr, ?_⟩
  intro u b hb
  rw [weightedHomogeneousComponent_fractional_restoration, map_add, hidentity u b hb,
    restoredMajorRemainder_eval, add_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SmoothPairKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def smoothPairProductDensity {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    (y : I → Fin 2 → ℝ) : ℝ :=
  ∏ i, affinePairRowDensity t u k hne (H i) L (hH i) hL
    (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) (y i)

theorem smoothPairProductDensity_regularity {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) (L : ℝ) (hH : ∀ i, 0 < H i) (hL : 0 < L)
    {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) :
    let B : ℝ≥0 := Real.toNNReal (1 + 2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k})
    let K : ℝ≥0 := Real.toNNReal (2 * (4 * C / κ) ^ 3 * (smoothPairRowLipschitz k : ℝ) *
      2 ^ Fintype.card {j : J // j ≠ k})
    (∀ y, |smoothPairProductDensity t u k hne H L hH hL y| ≤ (B : ℝ) ^ Fintype.card I) ∧
      LipschitzWith (Fintype.card I * K * B ^ Fintype.card I)
        (smoothPairProductDensity t u k hne H L hH hL) := by
  dsimp only
  let B : ℝ≥0 := Real.toNNReal (1 + 2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k})
  let K : ℝ≥0 := Real.toNNReal (2 * (4 * C / κ) ^ 3 * (smoothPairRowLipschitz k : ℝ) *
    2 ^ Fintype.card {j : J // j ≠ k})
  have hB : 1 ≤ B := by
    apply NNReal.coe_le_coe.mp
    dsimp only [B]
    rw [Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_one]
    exact le_add_of_nonneg_right (by positivity)
  have hlip (i : I) : LipschitzWith K (fun y : I → Fin 2 → ℝ =>
      affinePairRowDensity t u k hne (H i) L (hH i) hL
        (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) (y i)) := by
    have h := smooth_affinePairRowDensity_lipschitz t u k hne (hH i) hL hC hκ ht hu hgap
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (h.dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)
  have hcap (i : I) (y : I → Fin 2 → ℝ) :
      |affinePairRowDensity t u k hne (H i) L (hH i) hL
        (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) (y i)| ≤ B := by
    have h := smooth_affinePairRowDensity_cap t u k hne (hH i) hL hC hκ ht hu hgap (y i)
    dsimp only [B]
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  exact bounded_lipschitz_real_prod _ hB hlip hcap

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PrimePowerPolynomialUnchargedDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem primePower_integer_polynomial_uncharged_density
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ), 0 < B → B ≤ A → ∀ (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      integerPolynomialRankProbability p B j.val (F j) row ≤ (p : ℝ) ^ (-C * B))
    (z : ∀ j, J j → ZMod (p ^ A)) :
    let law := FiniteProbabilityWeights.uniform (V → ZMod (p ^ A))
    let Y := fun (x : V → ZMod (p ^ A)) j i => eval₂ (Int.castRingHom (ZMod (p ^ A))) x (F j i)
    |(Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z - 1| ≤
      2 / (p : ℝ) ^ 2 ∧
    (Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z ≤
      1 + 2 / (p : ℝ) ^ 2 := by
  dsimp only
  let law := FiniteProbabilityWeights.uniform (V → ZMod (p ^ A))
  let Y := fun (x : V → ZMod (p ^ A)) j i => eval₂ (Int.castRingHom (ZMod (p ^ A))) x (F j i)
  have hdecay (χ : AddChar (∀ j, J j → ZMod (p ^ A)) ℂ) (_hχ : χ ≠ 1) :
      ‖finiteImageCharacteristic law Y χ‖ ≤ (orderOf χ : ℝ) ^ (-modularRankDecayExponent s C) := by
    have hlocal := primePower_polynomial_image_characteristic_decay hs p A 0 0 hp C hC
      (fun j i => map (Int.castRingHom (ZMod (p ^ A))) (F j i))
      (fun j i => (totalDegree_map_le _ _).trans (hF j i))
      (by
        intro B hB hBA j row hunit
        rw [primePowerHomogeneousRankProbability_integerPolynomial]
        exact hrank B hB hBA j row hunit)
      (fun _ => 0) χ
    simpa only [law, Y, eval_map, Nat.zero_add, pow_zero, Nat.cast_one, Real.one_rpow,
      one_mul, zero_add] using hlocal
  have hann (x : ∀ j, J j → ZMod (p ^ A)) : (p ^ A) • x = 0 := by
    ext j i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have h := finiteImage_uncharged_prime_density_rpow (taggedIntegerResidue J (p ^ A))
    (taggedIntegerResidue_surjective J (p ^ A)) hp hann law Y hP hdecay z
  have hd : |(Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z - 1| ≤
      2 / (p : ℝ) ^ 2 := by
    simpa only [← Nat.card_eq_fintype_card] using h
  exact ⟨hd, by linarith [(abs_le.mp hd).2]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InitialReplacementMeshWidths
noncomputable section
namespace OAI

section

namespace Erdos3

theorem baseWidth_of_upper_ratio {H width K : ℝ}
    (hwidth : 0 ≤ width) (hK : 0 ≤ K) (h : H ≤ K * width) :
    (K + 1)⁻¹ * H ≤ width := by
  have hden : 0 < K + 1 := by positivity
  have hmul : H ≤ width * (K + 1) := by nlinarith
  simpa only [div_eq_mul_inv, mul_comm] using (div_le_iff₀ hden).mpr hmul

theorem parameterWidth_of_relative {L width c : ℝ} {D : ℕ}
    (hL : 0 ≤ L) (hc : 0 < c) (hD : 0 < D) (h : c * L ≤ width) :
    L / (D : ℝ) ≤ c⁻¹ * width := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hdiv : L / (D : ℝ) ≤ L := (div_le_iff₀ hDpos).mpr (by nlinarith)
  have hrel : L ≤ width / c := (le_div_iff₀ hc).mpr (by nlinarith)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv.trans hrel

theorem initialReplacement_mesh_widths {I J : Type*}
    (sourceLo sourceHi : Option J × I → ℤ) (parLo parHi : J → ℤ)
    (hsource : ∀ z, sourceLo z < sourceHi z) (hparameter : ∀ j, parLo j < parHi j)
    (H : I → ℝ) {L K c : ℝ} {D : ℕ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 < D)
    (hsourceScale : ∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z : ℤ) : ℝ))
    (hrelative : ∀ j, c * L ≤ ((parHi j - parLo j : ℤ) : ℝ)) :
    (∀ i, (K + 1)⁻¹ * H i ≤ ((sourceHi (none,i) - sourceLo (none,i) : ℤ) : ℝ)) ∧
    (∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z).toNat : ℝ)) ∧
    (∀ j, L / (D : ℝ) ≤ c⁻¹ * ((parHi j - parLo j).toNat : ℝ)) := by
  have hs (z) : (((sourceHi z - sourceLo z).toNat : ℕ) : ℝ) = ((sourceHi z - sourceLo z : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hsource z).le)
  have ht (j) : (((parHi j - parLo j).toNat : ℕ) : ℝ) = ((parHi j - parLo j : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hparameter j).le)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact baseWidth_of_upper_ratio (by exact_mod_cast (sub_nonneg.mpr (hsource (none,i)).le)) hK (hsourceScale (none,i))
  · intro z
    rw [hs]
    exact hsourceScale z
  · intro j
    rw [ht]
    exact parameterWidth_of_relative hL hc hD (hrelative j)

end Erdos3

end

end OAI
end

