import Conjectures.Erdos.ProgressionsPort.G0048
import Conjectures.Erdos.ProgressionsPort.G0049
import Conjectures.Erdos.ProgressionsPort.G0050

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.BooleanJetHighDegree
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

theorem normalSpan_high_jet_zero {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {h : ℕ} {P : MvPolynomial (Variable α β) R} (hP : P ∈ normalSpan h)
    (s : Finset α) (hs : h < s.card) :
    booleanCoefficient (fun t => eval (site t) P) s = 0 := by
  change ((coefficientLinear s).comp siteEvaluation) P = 0
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨t, ht, rfl⟩ := hP
    change booleanCoefficient (fun u => eval (site u) (normalMonomial h t)) s = 0
    rw [normalMonomial_jet, ite_eq_right]
    intro he
    subst t
    omega
  | zero => exact map_zero _
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ, add_zero]
  | smul a P _ hP => rw [map_smul, hP, smul_zero]

theorem homogeneous_high_jet_zero {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {h : ℕ} {P : MvPolynomial (Variable α β) R} (hP : P.IsHomogeneous h)
    (s : Finset α) (hs : h < s.card) :
    booleanCoefficient (fun t => eval (site t) P) s = 0 := by
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.mp (homogeneous_mem_reductionSpace hP)
  simp_rw [map_add, vanishingSpan_eval_zero hA, zero_add]
  exact normalSpan_high_jet_zero hB s hs

theorem frameLift_eval_site {α K R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (root : K → R) (D : α → K → R) (P : MvPolynomial (Option K) R) (s : Finset α) :
    eval (site s) (frameLift root D P) = eval (affineSite root D s) P := by
  have he : (aeval (site (β := K) s)).comp (frameLift root D) =
      aeval (affineSite root D s) := by
    apply algHom_ext
    intro v
    cases v with
    | none => simp [frameLift, liftCoordinate, site, affineSite]
    | some k =>
      simp [frameLift, liftCoordinate, site, affineSite, Finset.sum_ite_mem]
  exact AlgHom.congr_fun he P

theorem boundedSiteMatrix_high_jet_zero {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ)
    (e : VectorPolynomial.BoundedCoefficientExponent K h) (s : Finset α) (hs : h < s.card) :
    booleanCoefficient (fun t => VectorPolynomial.boundedSiteMatrix h
      (integerAffineCube root D) t e) s = 0 := by
  let d : α → K → ℤ := D
  change booleanCoefficient (fun t => VectorPolynomial.boundedSiteMatrix h
    (integerAffineCube root d) t e) s = 0
  have hp := homogeneous_high_jet_zero
    (frameLift_homogeneous root d (homogenizingMonomial_homogeneous (R := ℤ) h e.val e.property)) s hs
  simp_rw [frameLift_eval_site] at hp
  convert hp using 1
  apply congrArg (fun f => booleanCoefficient f s)
  funext t
  simp [homogenizingMonomial, affineSite, VectorPolynomial.boundedSiteMatrix,
    MvPolynomial.eval_rename, MvPolynomial.eval_monomial, integerAffineCube, Finsupp.prod]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CommonIntegerSiteResidual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix Classical

theorem clearedMatrix_real {I S : Type*} [Fintype I] [Fintype S]
    (T : Matrix I S ℚ) (i : I) (s : S) :
    (clearedMatrix T i s : ℝ) = (matrixDenominator T : ℝ) * (T i s : ℝ) := by
  have h := congrFun (congrFun (clearedMatrix_cast T) i) s
  change (clearedMatrix T i s : ℚ) = (matrixDenominator T : ℚ) * T i s at h
  exact_mod_cast h

theorem matrixModuleAction_cleared {I S W : Type*} [Fintype I] [Fintype S]
    [AddCommGroup W] [Module ℝ W] (T : Matrix I S ℚ) (x : S → W) :
    matrixModuleAction (fun i s => (clearedMatrix T i s : ℝ)) x =
      (matrixDenominator T : ℝ) • matrixModuleAction (fun i s => (T i s : ℝ)) x := by
  funext i
  change (∑ s, (clearedMatrix T i s : ℝ) • x s) =
    (matrixDenominator T : ℝ) • ∑ s, (T i s : ℝ) • x s
  simp only [clearedMatrix_real, mul_smul, Finset.smul_sum]

theorem exists_integer_site_residual {I S : Type*} [Fintype I] [Fintype S]
    (E : Matrix S I ℤ) {H : ℕ} (hH : 1 ≤ H)
    (hE : ∀ s i, RationalHeightLE (E s i : ℚ) H) :
    ∃ (q : ℕ) (T : Matrix I S ℤ), 0 < q ∧
      (∀ {W : Type*} [AddCommGroup W] [Module ℝ W] (x : I → W),
        matrixModuleAction (fun s i => (E s i : ℝ))
          (matrixModuleAction (fun i s => (T i s : ℝ))
            (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
          (q : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x) ∧
      (∀ {P : ℝ}, 0 ≤ P → (Fintype.card I : ℝ) ≤ P → (Fintype.card S : ℝ) ≤ P →
        (H : ℝ) ≤ Real.exp P → (q : ℝ) ≤ Real.exp ((P + 2) ^ 36)) := by
  obtain ⟨T, hT, hTH⟩ := exists_bounded_rational_image_section (fun s i => (E s i : ℚ)) hH hE
  refine ⟨matrixDenominator T, clearedMatrix T, matrixDenominator_pos T, ?_, ?_⟩
  · intro W _ _ x
    rw [matrixModuleAction_cleared, map_smul]
    congr 1
    have he := matrixModuleAction_image_section
      (Matrix.of (fun s i => ((E s i : ℚ) : ℝ)))
      (Matrix.of (fun i s => (T i s : ℝ)))
      (real_matrix_image_section _ T hT) x
    have he' := congrFun he
    funext s
    have hs := he' s
    simpa only [matrixModuleAction, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Rat.cast_intCast] using hs
  · intro P hP hI hS hHP
    simpa only [Nat.mul_one] using real_image_section_denominator_bound T H 1 hTH hP hS hI hHP
      (by simpa using Real.one_le_exp hP)

theorem scaledSiteResidual_preserves_lattice {I S J : Type*} [Fintype I] [Fintype S]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (T : Matrix I S ℤ) (q : ℕ)
    (x : I → U) (hx : x ∈ subspaceArrayIntegerLattice I U) :
    scaledLinearResidual (matrixModuleAction (fun s i => (E s i : ℝ)))
      (matrixModuleAction (fun i s => (T i s : ℝ))) (q : ℝ) x ∈ subspaceArrayIntegerLattice I U := by
  apply (subspaceArrayIntegerLattice I U).sub_mem ?_
    (integerMatrix_preserves_array_lattice U T _ (integerMatrix_preserves_array_lattice U E x hx))
  intro i a
  obtain ⟨z, hz⟩ := hx i a
  refine ⟨(q : ℤ) * z, ?_⟩
  change (q : ℝ) * (x i).val a = _
  rw [hz, Int.cast_mul, Int.cast_natCast]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix Classical

theorem cleared_image_section_entry_bound {I S : Type*} [Fintype I] [Fintype S]
    (T : Matrix I S ℚ) (H : ℕ)
    (hT : ∀ i s, RationalHeightLE (T i s) (rationalKernelHeight (Fintype.card S) H))
    {P : ℝ} (hP : 0 ≤ P) (hI : (Fintype.card I : ℝ) ≤ P)
    (hS : (Fintype.card S : ℝ) ≤ P) (hH : (H : ℝ) ≤ Real.exp P) (i : I) (s : S) :
    |(clearedMatrix T i s : ℝ)| ≤ Real.exp (2 * (P + 2) ^ 36) := by
  have hden : (matrixDenominator T : ℝ) ≤ Real.exp ((P + 2) ^ 36) := by
    simpa only [Nat.mul_one] using real_image_section_denominator_bound T H 1 hT hP hS hI hH
      (by simpa using Real.one_le_exp hP)
  have hentry := (hT i s).abs_real_le.trans
    (rationalKernelHeight_le_budget (Fintype.card S) H hP hS hH)
  have hpow : (P + 2) ^ 7 ≤ (P + 2) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  rw [clearedMatrix_real, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ Real.exp ((P + 2) ^ 36) * Real.exp ((P + 2) ^ 7) :=
      mul_le_mul hden hentry (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((P + 2) ^ 36 + (P + 2) ^ 7) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * (P + 2) ^ 36) := Real.exp_le_exp.mpr (by linarith)

theorem exists_bounded_integer_site_residual {I S : Type*} [Fintype I] [Fintype S]
    (E : Matrix S I ℤ) {H : ℕ} (hH : 1 ≤ H)
    (hE : ∀ s i, RationalHeightLE (E s i : ℚ) H) :
    ∃ (d : ℕ) (T : Matrix I S ℤ), 0 < d ∧
      (∀ {W : Type*} [AddCommGroup W] [Module ℝ W] (x : I → W),
        matrixModuleAction (fun s i => (E s i : ℝ))
          (matrixModuleAction (fun i s => (T i s : ℝ))
            (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
          (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x) ∧
      (∀ {P : ℝ}, 0 ≤ P → (Fintype.card I : ℝ) ≤ P → (Fintype.card S : ℝ) ≤ P →
        (H : ℝ) ≤ Real.exp P →
        (d : ℝ) ≤ Real.exp ((P + 2) ^ 36) ∧
          ∀ i s, |(T i s : ℝ)| ≤ Real.exp (2 * (P + 2) ^ 36)) := by
  obtain ⟨T, hT, hTH⟩ := exists_bounded_rational_image_section (fun s i => (E s i : ℚ)) hH hE
  refine ⟨matrixDenominator T, clearedMatrix T, matrixDenominator_pos T, ?_, ?_⟩
  · intro W _ _ x
    rw [matrixModuleAction_cleared, map_smul]
    congr 1
    have he := matrixModuleAction_image_section
      (Matrix.of (fun s i => ((E s i : ℚ) : ℝ)))
      (Matrix.of (fun i s => (T i s : ℝ))) (real_matrix_image_section _ T hT) x
    funext s
    simpa only [matrixModuleAction, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Rat.cast_intCast] using congrFun he s
  · intro P hP hI hS hHP
    refine ⟨?_, cleared_image_section_entry_bound T H hTH hP hI hS hHP⟩
    simpa only [Nat.mul_one] using real_image_section_denominator_bound T H 1 hTH hP hS hI hHP
      (by simpa using Real.one_le_exp hP)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem matrixModuleAction_int_smul {I S W : Type*} [Fintype S]
    [AddCommGroup W] [Module ℝ W] (T : Matrix I S ℤ) (d : ℕ) (x : S → W) :
    matrixModuleAction (fun i s => (((d : ℤ) * T i s : ℤ) : ℝ)) x =
      (d : ℝ) • matrixModuleAction (fun i s => (T i s : ℝ)) x := by
  funext i
  change (∑ s, (((d : ℤ) * T i s : ℤ) : ℝ) • x s) =
    (d : ℝ) • ∑ s, (T i s : ℝ) • x s
  simp only [Int.cast_mul, Int.cast_natCast, mul_smul, Finset.smul_sum]

theorem exists_common_integer_site_residual {J S : Type*} [Fintype J] [Fintype S]
    {I : J → Type*} [∀ j, Fintype (I j)] (E : ∀ j, Matrix S (I j) ℤ)
    (H : J → ℕ) (hH : ∀ j, 1 ≤ H j)
    (hE : ∀ j s i, RationalHeightLE (E j s i : ℚ) (H j)) :
    ∃ (q : ℕ) (T : ∀ j, Matrix (I j) S ℤ), 0 < q ∧
      (∀ j {W : Type*} [AddCommGroup W] [Module ℝ W] (x : I j → W),
        matrixModuleAction (fun s i => (E j s i : ℝ))
          (matrixModuleAction (fun i s => (T j i s : ℝ))
            (matrixModuleAction (fun s i => (E j s i : ℝ)) x)) =
          (q : ℝ) • matrixModuleAction (fun s i => (E j s i : ℝ)) x) ∧
      (∀ {P : ℝ}, 0 ≤ P → (∀ j, (Fintype.card (I j) : ℝ) ≤ P) →
        (Fintype.card S : ℝ) ≤ P → (∀ j, (H j : ℝ) ≤ Real.exp P) →
        (q : ℝ) ≤ Real.exp (Fintype.card J * (P + 2) ^ 36)) := by
  choose d T hd hT hbound using fun j => exists_integer_site_residual (E j) (hH j) (hE j)
  let q := ∏ j, d j
  let c := fun j => ∏ i ∈ Finset.univ.erase j, d i
  have hc (j) : c j * d j = q := by
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).trans rfl
  refine ⟨q, fun j i s => (c j : ℤ) * T j i s, Finset.prod_pos (fun j _ => hd j), ?_, ?_⟩
  · intro j W _ _ x
    rw [matrixModuleAction_int_smul, map_smul, hT j, smul_smul]
    congr 1
    exact_mod_cast hc j
  · intro P hP hI hS hHP
    calc
      (q : ℝ) = ∏ j, (d j : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _j : J, Real.exp ((P + 2) ^ 36) :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hbound j hP (hI j) hS (hHP j))
      _ = Real.exp (Fintype.card J * (P + 2) ^ 36) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LocalLayerOneSiteLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem exists_local_subspace_density {J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ))
    [MeasurableSpace (SubspaceArrayTorus Unit U)] [BorelSpace (SubspaceArrayTorus Unit U)]
    (μ : Measure (SubspaceArrayTorus Unit U)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {q : ℕ} (hq : 16 ≤ q) :
    ∃ F : (J → UnitAddCircle) → ℝ,
      (∀ z, 0 ≤ F z ∧ F z ≤ 2 * (q : ℝ) ^ Fintype.card J) ∧
      LipschitzWith ((q : ℝ≥0) ^ (Fintype.card J + 1)) F ∧
      ∀ c : SubspaceArrayTorus Unit U,
        Integrable (fun x => F (subspaceAmbientTorus U (x - c))) μ ∧
        (∫ x, F (subspaceAmbientTorus U (x - c)) ∂μ) = 1 ∧
        ∀ x, F (subspaceAmbientTorus U (x - c)) ≠ 0 →
          ∃ y : J → ℝ, ∀ a, (y a : UnitAddCircle) = subspaceAmbientTorus U (x - c) a ∧
            |y a| < 4 / (q : ℝ) ∧ |y a| < 1 / 4 := by
  have hq0 : 0 < q := by omega
  obtain ⟨F, hF, hLip, hsupp, _, hmass⟩ := exists_normalized_ambient_tent μ
    (subspaceAmbientTorus U) (subspaceAmbientTorus_continuous U) hq0
  refine ⟨F, hF, hLip, ?_⟩
  intro c
  have hcont : Continuous (fun x => F (subspaceAmbientTorus U (x - c))) :=
    hLip.continuous.comp ((subspaceAmbientTorus_continuous U).comp (continuous_id.sub continuous_const))
  refine ⟨Integrable.of_bound hcont.aestronglyMeasurable (2 * (q : ℝ) ^ Fintype.card J)
    (ae_of_all μ (fun x => ?_)), ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hF _).1]
    exact (hF _).2
  · have he := integral_add_left_eq_self (μ := μ) (fun x => F (subspaceAmbientTorus U x)) (-c)
    calc
      _ = ∫ x, F (subspaceAmbientTorus U (-c + x)) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ (fun x => by
          change F (subspaceAmbientTorus U (x - c)) = F (subspaceAmbientTorus U (-c + x))
          rw [sub_eq_add_neg, add_comm])
      _ = 1 := he.trans hmass
  · intro x hx
    refine ⟨fun a => centeredCircleLift (subspaceAmbientTorus U (x - c) a), ?_⟩
    intro a
    refine ⟨coe_centeredCircleLift _, ?_, ?_⟩
    all_goals rw [← norm_eq_abs_centeredCircleLift]
    · exact (norm_le_pi_norm _ a).trans_lt (hsupp _ hx)
    · have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
      have hsmall : 4 / (q : ℝ) ≤ 1 / 4 := by
        apply (div_le_iff₀ (by linarith : (0 : ℝ) < q)).mpr
        linarith
      exact ((norm_le_pi_norm _ a).trans_lt (hsupp _ hx)).trans_le hsmall

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

noncomputable def oneSiteCoefficientSample {K J : Type*} [Fintype K]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (t : K → ℤ) (center : SubspaceArrayTorus Unit U)
    (p : SubspaceArrayTorus (BoundedCoefficientExponent K h) U × SubspaceArrayTorus Unit U) :
    SubspaceArrayTorus Unit U :=
  integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t))
    (constantCoefficientTorus U h (p.2 + center) + p.1)

theorem oneSiteCoefficientSample_eq {K J : Type*} [Fintype K]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (t : K → ℤ) (center : SubspaceArrayTorus Unit U) :
    oneSiteCoefficientSample U h t center = fun p =>
      p.2 + (center + integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t)) p.1) := by
  funext p
  rw [oneSiteCoefficientSample, oneSite_add_constantCoefficientTorus, add_assoc]

variable {K J : Type*} [Fintype K] [Fintype J]
  (U : Submodule ℝ (J → ℝ)) (h : ℕ)
  [MeasurableSpace (SubspaceArrayTorus Unit U)] [BorelSpace (SubspaceArrayTorus Unit U)]
  [MeasurableSpace (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)]
  [BorelSpace (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)]

theorem oneSiteCoefficientSample_measurable (t : K → ℤ) (center : SubspaceArrayTorus Unit U) :
    Measurable (oneSiteCoefficientSample U h t center) := by
  rw [oneSiteCoefficientSample_eq]
  exact measurable_snd.add (measurable_const.add
    ((integerMatrixTorusMap_continuous U _).measurable.comp measurable_fst))

theorem oneSiteCoefficientSample_image
    (μ : Measure (SubspaceArrayTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)) [IsProbabilityMeasure ν]
    (f : SubspaceArrayTorus Unit U → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (t : K → ℤ) (center : SubspaceArrayTorus Unit U) :
    (ν.prod (realDensityMeasure μ f)).map (oneSiteCoefficientSample U h t center) =
      realDensityMeasure μ (haarShiftDensity ν
        (fun r => center + integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t)) r) f) := by
  rw [oneSiteCoefficientSample_eq]
  exact haarShiftDensity_image_law μ ν
    (measurable_const.add (integerMatrixTorusMap_continuous U _).measurable) hf hfi hf0 hmass

theorem oneSiteCoefficientSample_image_le
    (μ : Measure (SubspaceArrayTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)) [IsProbabilityMeasure ν]
    (f : SubspaceArrayTorus Unit U → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    {C : ℝ} (hcap : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (hmass : (∫ x, f x ∂μ) = 1)
    (t : K → ℤ) (center : SubspaceArrayTorus Unit U) :
    (ν.prod (realDensityMeasure μ f)).map (oneSiteCoefficientSample U h t center) ≤
      ENNReal.ofReal C • μ := by
  rw [oneSiteCoefficientSample_eq]
  exact haarShiftDensity_image_le μ ν
    (measurable_const.add (integerMatrixTorusMap_continuous U _).measurable) hf hfi hcap hmass

theorem oneSiteCoefficientSample_mixed_center
    (μ : Measure (SubspaceArrayTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)) [IsProbabilityMeasure ν]
    (f : SubspaceArrayTorus Unit U → ℝ) (hfi : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (t : K → ℤ) (φ : SubspaceArrayTorus Unit U → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ center, ∫ p, φ (oneSiteCoefficientSample U h t center p)
      ∂ν.prod (realDensityMeasure μ f) ∂μ) = ∫ x, φ x ∂μ := by
  let _ := realDensityMeasure_probability μ f hfi hf0 hmass
  have he := haar_mixed_center_integral μ (ν.prod (realDensityMeasure μ f))
    (fun p => p.2 + integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t)) p.1)
    (measurable_snd.add ((integerMatrixTorusMap_continuous U _).measurable.comp measurable_fst))
    φ hφ hbound
  calc
    _ = ∫ center, ∫ p, φ (center + (p.2 +
        integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t)) p.1))
        ∂ν.prod (realDensityMeasure μ f) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with center
      apply integral_congr_ae
      filter_upwards [] with p
      rw [oneSiteCoefficientSample_eq]
      congr 1
      exact add_left_comm _ _ _
    _ = _ := he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

noncomputable def layerOneSiteSample {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (center : SiteTorus Unit U)
    (p : CoefficientTorus (K := K) U × SiteTorus Unit U) : SiteTorus Unit U :=
  fun j => oneSiteCoefficientSample (U j) (j.val + 1) t (center j)
    (coefficientLayerTorus U j p.1, p.2 j)

theorem layerOneSiteSample_eq {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (center : SiteTorus Unit U) :
    layerOneSiteSample U t center = fun p =>
      p.2 + (center + coefficientSiteTorusMap U (fun _ : Unit => t) p.1) := by
  funext p j
  change oneSiteCoefficientSample (U j) (j.val + 1) t (center j)
    (coefficientLayerTorus U j p.1, p.2 j) = _
  rw [oneSiteCoefficientSample_eq]
  rfl

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
  (U : ∀ j, Submodule ℝ (J j → ℝ))
  [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
  [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]
  [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem layerOneSiteSample_image_le
    (μ : Measure (SiteTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure ν]
    (f : SiteTorus Unit U → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    {C : ℝ} (hcap : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (hmass : (∫ x, f x ∂μ) = 1)
    (t : K → ℤ) (center : SiteTorus Unit U) :
    (ν.prod (realDensityMeasure μ f)).map (layerOneSiteSample U t center) ≤ ENNReal.ofReal C • μ := by
  rw [layerOneSiteSample_eq]
  exact haarShiftDensity_image_le μ ν
    (measurable_const.add (coefficientSiteTorusMap_continuous U _).measurable) hf hfi hcap hmass

theorem layerOneSiteSample_mixed_center
    (μ : Measure (SiteTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure ν]
    (f : SiteTorus Unit U → ℝ) (hfi : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (t : K → ℤ) (φ : SiteTorus Unit U → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ center, ∫ p, φ (layerOneSiteSample U t center p)
      ∂ν.prod (realDensityMeasure μ f) ∂μ) = ∫ x, φ x ∂μ := by
  let _ := realDensityMeasure_probability μ f hfi hf0 hmass
  have he := haar_mixed_center_integral μ (ν.prod (realDensityMeasure μ f))
    (fun p => p.2 + coefficientSiteTorusMap U (fun _ : Unit => t) p.1)
    (measurable_snd.add ((coefficientSiteTorusMap_continuous U _).measurable.comp measurable_fst))
    φ hφ hbound
  calc
    _ = ∫ center, ∫ p, φ (center + (p.2 + coefficientSiteTorusMap U (fun _ : Unit => t) p.1))
        ∂ν.prod (realDensityMeasure μ f) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with center
      apply integral_congr_ae
      filter_upwards [] with p
      rw [layerOneSiteSample_eq]
      exact congrArg φ (add_left_comm p.2 center (coefficientSiteTorusMap U (fun _ : Unit => t) p.1))
    _ = _ := he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

theorem exists_local_one_site_coefficient_law {K J : Type*} [Fintype K] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ)
    [MeasurableSpace (SubspaceArrayTorus Unit U)] [BorelSpace (SubspaceArrayTorus Unit U)]
    [MeasurableSpace (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)]
    [BorelSpace (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)]
    (μ : Measure (SubspaceArrayTorus Unit U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (SubspaceArrayTorus (BoundedCoefficientExponent K h) U)) [IsProbabilityMeasure ν]
    {q : ℕ} (hq : 16 ≤ q) :
    ∃ f : SubspaceArrayTorus Unit U → ℝ,
      Continuous f ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = 1 ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) (2 * (q : ℝ) ^ Fintype.card J)) ∧
      (∀ x, f x ≠ 0 → ∃ y : J → ℝ, ∀ j,
        (y j : UnitAddCircle) = subspaceAmbientTorus U x j ∧
          |y j| < 4 / (q : ℝ) ∧ |y j| < 1 / 4) ∧
      (∀ (t : K → ℤ) center,
        (ν.prod (realDensityMeasure μ f)).map (oneSiteCoefficientSample U h t center) ≤
          ENNReal.ofReal (2 * (q : ℝ) ^ Fintype.card J) • μ) ∧
      ∀ (t : K → ℤ) (φ : SubspaceArrayTorus Unit U → ℝ),
        Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
        (∫ center, ∫ p, φ (oneSiteCoefficientSample U h t center p)
          ∂ν.prod (realDensityMeasure μ f) ∂μ) = ∫ x, φ x ∂μ := by
  obtain ⟨F, hF, hLip, hlocal⟩ := exists_local_subspace_density U μ hq
  let f : SubspaceArrayTorus Unit U → ℝ := fun x => F (subspaceAmbientTorus U x)
  have hf : Continuous f := hLip.continuous.comp (subspaceAmbientTorus_continuous U)
  have hi : Integrable f μ := by
    simpa only [sub_zero] using (hlocal 0).1
  have hm : (∫ x, f x ∂μ) = 1 := by
    simpa only [sub_zero] using (hlocal 0).2.1
  have hc : ∀ x, f x ∈ Set.Icc (0 : ℝ) (2 * (q : ℝ) ^ Fintype.card J) := fun x => hF _
  refine ⟨f, hf, hi, hm, hc, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [sub_zero] using (hlocal 0).2.2 x (by simpa only [sub_zero] using hx)
  · intro t center
    exact oneSiteCoefficientSample_image_le U h μ ν f hf.measurable hi hc hm t center
  · intro t φ hφ hbound
    exact oneSiteCoefficientSample_mixed_center U h μ ν f hi (fun x => (hc x).1) hm t φ hφ hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

theorem exists_local_layer_one_site_law {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : ∀ j, Measure (SubspaceArrayTorus Unit (U j)))
    [∀ j, (μ j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (μ j)]
    (ν : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure ν]
    {q : ℕ} (hq : 16 ≤ q) :
    ∃ D : SiteTorus Unit U → ℝ,
      Continuous D ∧ Integrable D (Measure.pi μ) ∧ (∫ x, D x ∂Measure.pi μ) = 1 ∧
      (∀ x, D x ∈ Set.Icc (0 : ℝ) (∏ j, 2 * (q : ℝ) ^ Fintype.card (J j))) ∧
      (∀ x, D x ≠ 0 → ∀ j, ∃ y : J j → ℝ, ∀ a,
        (y a : UnitAddCircle) = subspaceAmbientTorus (U j) (x j) a ∧
          |y a| < 4 / (q : ℝ) ∧ |y a| < 1 / 4) ∧
      (∀ (t : K → ℤ) center,
        (ν.prod (realDensityMeasure (Measure.pi μ) D)).map (layerOneSiteSample U t center) ≤
          ENNReal.ofReal (∏ j, 2 * (q : ℝ) ^ Fintype.card (J j)) • Measure.pi μ) ∧
      ∀ (t : K → ℤ) (φ : SiteTorus Unit U → ℝ), Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
        (∫ center, ∫ p, φ (layerOneSiteSample U t center p)
          ∂ν.prod (realDensityMeasure (Measure.pi μ) D) ∂Measure.pi μ) = ∫ x, φ x ∂Measure.pi μ := by
  classical
  choose F hF hLip hlocal using fun j => exists_local_subspace_density (U j) (μ j) hq
  let f : ∀ j, SubspaceArrayTorus Unit (U j) → ℝ := fun j x => F j (subspaceAmbientTorus (U j) x)
  have hf (j) : Continuous (f j) := (hLip j).continuous.comp (subspaceAmbientTorus_continuous (U j))
  have hi (j) : Integrable (f j) (μ j) := by simpa only [sub_zero] using (hlocal j 0).1
  have hm (j) : (∫ x, f j x ∂μ j) = 1 := by simpa only [sub_zero] using (hlocal j 0).2.1
  have hc (j) (x) : f j x ∈ Set.Icc (0 : ℝ) (2 * (q : ℝ) ^ Fintype.card (J j)) := hF j _
  let D : SiteTorus Unit U → ℝ := fun x => ∏ j, f j (x j)
  have hD : Continuous D := continuous_finsetProd _ (fun j _ => (hf j).comp (continuous_apply j))
  have hDi : Integrable D (Measure.pi μ) := Integrable.fintype_prod_dep hi
  have hDm : (∫ x, D x ∂Measure.pi μ) = 1 := by
    change (∫ x, ∏ j, f j (x j) ∂Measure.pi μ) = 1
    rw [integral_fintype_prod_eq_prod]
    simp only [hm, Finset.prod_const_one]
  have hDc (x) : D x ∈ Set.Icc (0 : ℝ) (∏ j, 2 * (q : ℝ) ^ Fintype.card (J j)) :=
    ⟨Finset.prod_nonneg (fun j _ => (hc j (x j)).1),
      Finset.prod_le_prod₀ (fun j _ => (hc j (x j)).1) (fun j _ => (hc j (x j)).2)⟩
  refine ⟨D, hD, hDi, hDm, hDc, ?_, ?_, ?_⟩
  · intro x hx j
    have hj : f j (x j) ≠ 0 := (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ j)
    simpa only [sub_zero] using (hlocal j 0).2.2 (x j) (by simpa only [sub_zero] using hj)
  · intro t center
    exact layerOneSiteSample_image_le U (Measure.pi μ) ν D hD.measurable hDi hDc hDm t center
  · intro t φ hφ hbound
    exact layerOneSiteSample_mixed_center U (Measure.pi μ) ν D hDi (fun x => (hDc x).1) hDm t φ hφ hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedExtendedSiteSection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def columnInclusionMatrix {I K : Type*} [DecidableEq I] (e : K → I) : Matrix I K ℝ :=
  fun i k => if e k = i then 1 else 0

theorem matrix_mul_columnInclusion {I K S : Type*} [Fintype I] [DecidableEq I]
    (E : Matrix S I ℝ) (e : K → I) : E * columnInclusionMatrix e = E.submatrix id e := by
  ext s k
  simp [Matrix.mul_apply, columnInclusionMatrix]

theorem columnInclusion_transpose_mul {I K J : Type*} [Fintype I] [DecidableEq I]
    (e : K → I) (F : Matrix I J ℝ) : (columnInclusionMatrix e)ᵀ * F = F.submatrix e id := by
  ext k j
  simp [Matrix.mul_apply, columnInclusionMatrix]

theorem exists_common_site_denominator_from_columns :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K S : Type*}
    [Fintype K] [Fintype S] [DecidableEq K] [DecidableEq S]
    (E₀ : Matrix S K ℚ) {H : ℕ} (_hH : 1 ≤ H)
    (_hE₀ : ∀ s k, RationalHeightLE (E₀ s k) H)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K : ℝ) ≤ P)
    (_hS : (Fintype.card S : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (E : Matrix S I ℚ) (e : K → I) (_hcolumns : E.submatrix id e = E₀)
    (R : Matrix K I ℝ)
    (_himage : Matrix.of (fun s k => (E₀ s k : ℝ)) * R = Matrix.of (fun s i => (E s i : ℝ)))
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ k a, |(frequency (e k) a : ℝ)| ≤ C)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (_hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)),
    ∃ b : Matrix S J ℤ, (∀ s a, |(b s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ x : I → U, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
        subspaceArrayFunctional U (fun s a => (b s a : ℝ))
          (matrixModuleAction (fun s i => (E s i : ℝ)) ((q : ℝ)⁻¹ • x)) := by
  obtain ⟨A, hA, hcover⟩ := exists_common_site_denominator
  refine ⟨A, hA, ?_⟩
  intro K S _ _ _ _ E₀ H hH hE₀ P hP hK hS hHP
  obtain ⟨q, hq, hqP, hrows⟩ := hcover E₀ hH hE₀ hP hK hS hHP
  refine ⟨q, hq, hqP, ?_⟩
  intro I J _ _ _ E e hcolumns R himage U frequency C hC hCP hfrequency M hfactor
  have hcols : (Matrix.of (fun s i => (E s i : ℝ))).submatrix id e =
      Matrix.of (fun s k => (E₀ s k : ℝ)) := by
    ext s k
    exact congrArg (fun r : ℚ => (r : ℝ)) (congrFun (congrFun hcolumns s) k)
  have hf₀ (x : K → U) : subspaceArrayFunctional U (fun k a => (frequency (e k) a : ℝ)) x =
      M (matrixModuleAction (fun s k => (E₀ s k : ℝ)) x) := by
    have hf := hfactor (matrixModuleAction (columnInclusionMatrix e) x)
    change subspaceArrayFunctional U (Matrix.of (fun i a => (frequency i a : ℝ)))
      (matrixModuleAction (columnInclusionMatrix e) x) =
        M (matrixModuleAction (Matrix.of (fun s i => (E s i : ℝ)))
          (matrixModuleAction (columnInclusionMatrix e) x)) at hf
    rw [subspaceArrayFunctional_matrix U (columnInclusionMatrix e)
      (Matrix.of (fun i a => (frequency i a : ℝ))) x, columnInclusion_transpose_mul,
      matrixModuleAction_mul (Matrix.of (fun s i => (E s i : ℝ))) (columnInclusionMatrix e) x,
      matrix_mul_columnInclusion, hcols] at hf
    exact hf
  obtain ⟨b, hb, he⟩ := hrows U (fun k a => frequency (e k) a) hC hCP hfrequency M hf₀
  refine ⟨b, hb, ?_⟩
  intro x
  have hy : matrixModuleAction (fun s k => (E₀ s k : ℝ)) (matrixModuleAction R x) =
      matrixModuleAction (fun s i => (E s i : ℝ)) x := by
    change matrixModuleAction (Matrix.of (fun s k => (E₀ s k : ℝ))) (matrixModuleAction R x) =
      matrixModuleAction (Matrix.of (fun s i => (E s i : ℝ))) x
    rw [matrixModuleAction_mul (Matrix.of (fun s k => (E₀ s k : ℝ))) R x, himage]
  have h := he (matrixModuleAction R x)
  rw [hf₀, hy, map_smul, hy] at h
  rw [hfactor, map_smul]
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def extendIntegerSiteSection {K I S : Type*} [Fintype K] [DecidableEq I]
    (e : K → I) (T : Matrix K S ℤ) : Matrix I S ℤ :=
  fun i s => ∑ k, if e k = i then T k s else 0

theorem extendIntegerSiteSection_cast {K I S : Type*} [Fintype K] [DecidableEq I]
    (e : K → I) (T : Matrix K S ℤ) :
    Matrix.of (fun i s => (extendIntegerSiteSection e T i s : ℝ)) =
      columnInclusionMatrix e * Matrix.of (fun k s => (T k s : ℝ)) := by
  ext i s
  simp [extendIntegerSiteSection, columnInclusionMatrix, Matrix.mul_apply]

theorem integerSiteResidual_extend_columns {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S]
    (E₀ : Matrix S K ℤ) (E : Matrix S I ℤ) (e : K → I)
    (hcolumns : E.submatrix id e = E₀) (R : Matrix K I ℝ)
    (himage : Matrix.of (fun s k => (E₀ s k : ℝ)) * R = Matrix.of (fun s i => (E s i : ℝ)))
    (T : Matrix K S ℤ) (q : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hT : ∀ (x : K → W),
      matrixModuleAction (fun s k => (E₀ s k : ℝ))
        (matrixModuleAction (fun k s => (T k s : ℝ))
          (matrixModuleAction (fun s k => (E₀ s k : ℝ)) x)) =
        (q : ℝ) • matrixModuleAction (fun s k => (E₀ s k : ℝ)) x)
    (x : I → W) :
    matrixModuleAction (fun s i => (E s i : ℝ))
      (matrixModuleAction (fun i s => (extendIntegerSiteSection e T i s : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
      (q : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x := by
  let E₀' := Matrix.of (fun s k => (E₀ s k : ℝ))
  let E' := Matrix.of (fun s i => (E s i : ℝ))
  let T' := Matrix.of (fun k s => (T k s : ℝ))
  let U' := Matrix.of (fun i s => (extendIntegerSiteSection e T i s : ℝ))
  have hc : E'.submatrix id e = E₀' := by
    ext s k
    exact congrArg (fun z : ℤ => (z : ℝ)) (congrFun (congrFun hcolumns s) k)
  have hET : E' * U' = E₀' * T' := by
    change E' * Matrix.of (fun i s => (extendIntegerSiteSection e T i s : ℝ)) = E₀' * T'
    rw [extendIntegerSiteSection_cast, ← Matrix.mul_assoc, matrix_mul_columnInclusion, hc]
  have hact (v : S → W) : matrixModuleAction E' (matrixModuleAction U' v) =
      matrixModuleAction E₀' (matrixModuleAction T' v) := by
    rw [matrixModuleAction_mul, hET, ← matrixModuleAction_mul]
  have hfactor : matrixModuleAction E₀' (matrixModuleAction R x) = matrixModuleAction E' x := by
    rw [matrixModuleAction_mul]
    exact congrArg (fun A => matrixModuleAction A x) himage
  change matrixModuleAction E' (matrixModuleAction U' (matrixModuleAction E' x)) =
    (q : ℝ) • matrixModuleAction E' x
  rw [hact, ← hfactor]
  exact hT (matrixModuleAction R x)

theorem integerPeriod_range_le_of_columns {O K I : Type*}
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype I]
    (A₀ : Matrix O K ℤ) (A : Matrix O I ℤ) (e : K → I)
    (he : ∀ i k, A i (e k) = A₀ i k) : A₀.mulVecLin.range ≤ A.mulVecLin.range := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro v ⟨k, rfl⟩
  exact ⟨e k, funext (fun i => he i k)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem extendIntegerSiteSection_column_sum {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (e : K → I) (T : Matrix K S ℤ) (s : S) :
    (∑ i, |(extendIntegerSiteSection e T i s : ℝ)|) ≤ ∑ k, |(T k s : ℝ)| := by
  classical
  calc
    _ ≤ ∑ i : I, ∑ k : K, if e k = i then |(T k s : ℝ)| else 0 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [extendIntegerSiteSection, Int.cast_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ = ∑ k : K, ∑ i : I, if e k = i then |(T k s : ℝ)| else 0 := Finset.sum_comm
    _ = _ := by simp

theorem extendIntegerSiteSection_column_sum_bound {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (e : K → I) (T : Matrix K S ℤ) {B : ℝ} (hT : ∀ k s, |(T k s : ℝ)| ≤ B) (s : S) :
    (∑ i, |(extendIntegerSiteSection e T i s : ℝ)|) ≤ Fintype.card K * B := by
  apply (extendIntegerSiteSection_column_sum e T s).trans
  calc
    _ ≤ ∑ _k : K, B := Finset.sum_le_sum (fun k _ => hT k s)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem integer_section_frequency_bound {I S J : Type*} [Fintype I]
    (T : Matrix I S ℤ) (frequency : Matrix I J ℤ)
    {B C : ℝ} (hC : 0 ≤ C) (hT : ∀ s, (∑ i, |(T i s : ℝ)|) ≤ B)
    (hf : ∀ i a, |(frequency i a : ℝ)| ≤ C) (s : S) (a : J) :
    |((T.transpose * frequency) s a : ℝ)| ≤ B * C := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ i, |(T i s : ℝ) * (frequency i a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(T i s : ℝ)| * |(frequency i a : ℝ)| := by simp only [abs_mul]
    _ ≤ ∑ i, |(T i s : ℝ)| * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i a) (abs_nonneg _))
    _ = (∑ i, |(T i s : ℝ)|) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ B * C := mul_le_mul_of_nonneg_right (hT s) hC

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedHomogeneousFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem homogeneous_factorization_to_bounded_site {K S J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (site : S → K → ℝ)
    (frequency : (K →₀ ℕ) → J → ℝ) (M : (S → U) →ₗ[ℝ] ℝ)
    (hf : ∀ p : VectorPolynomial (Option K) ℝ U, Homogeneous h p →
      affineModeLift (coefficientFunctional frequency) (map U.subtype p) =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) p)) :
    ∀ p : VectorPolynomial K ℝ U, DegreeLE (1 : K → ℕ) h p →
      coefficientFunctional frequency (map U.subtype p) = M (siteEvaluation site p) := by
  let L := (coefficientFunctional frequency).comp (map U.subtype)
  have hlift : ∀ p, Homogeneous h p → affineModeLift L p =
      M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) p) := by
    simpa only [L, affineModeLift_comp_map, LinearMap.comp_apply] using hf
  exact (homogeneous_site_factorization_iff h site L M).mp hlift

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedCommonSiteResidual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def complementaryPeriod {I : Type*} [Fintype I] (q : I → ℕ) (i : I) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, q j

theorem complementaryPeriod_pos {I : Type*} [Fintype I] (q : I → ℕ)
    (hq : ∀ i, 0 < q i) (i : I) : 0 < complementaryPeriod q i :=
  Finset.prod_pos (fun j _ => hq j)

theorem period_mul_complementary {I : Type*} [Fintype I] (q : I → ℕ) (i : I) :
    q i * complementaryPeriod q i = ∏ j, q j :=
  Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)

theorem complementaryPeriod_le_product {I : Type*} [Fintype I] (q : I → ℕ)
    (hq : ∀ i, 0 < q i) (i : I) : complementaryPeriod q i ≤ ∏ j, q j := by
  rw [← period_mul_complementary q i]
  exact Nat.le_mul_of_pos_left _ (hq i)

theorem subspaceArrayCharacter_common_period {I S J : Type*} [Fintype I] [Fintype S] [Fintype J]
    (q : I → ℕ) (hq : ∀ i, 0 < q i) (i : I)
    (U : Submodule ℝ (J → ℝ)) (b : Matrix S J ℤ) (x : S → U) :
    subspaceArrayCharacter U (fun s a => (complementaryPeriod q i : ℤ) * b s a)
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U) (((∏ j, q j : ℕ) : ℝ)⁻¹ • x)) =
    subspaceArrayCharacter U b
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U) ((q i : ℝ)⁻¹ • x)) := by
  rw [← period_mul_complementary q i]
  exact subspaceArrayCharacter_period_multiple U b (q i) (complementaryPeriod q i)
    (hq i) (complementaryPeriod_pos q hq i) x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_bounded_common_site_residual {J S : Type*} [Fintype J] [Fintype S]
    {I : J → Type*} [∀ j, Fintype (I j)] (E : ∀ j, Matrix S (I j) ℤ)
    (H : J → ℕ) (hH : ∀ j, 1 ≤ H j)
    (hE : ∀ j s i, RationalHeightLE (E j s i : ℚ) (H j)) :
    ∃ (d : ℕ) (T : ∀ j, Matrix (I j) S ℤ), 0 < d ∧
      (∀ j {W : Type*} [AddCommGroup W] [Module ℝ W] (x : I j → W),
        matrixModuleAction (fun s i => (E j s i : ℝ))
          (matrixModuleAction (fun i s => (T j i s : ℝ))
            (matrixModuleAction (fun s i => (E j s i : ℝ)) x)) =
          (d : ℝ) • matrixModuleAction (fun s i => (E j s i : ℝ)) x) ∧
      (∀ {P : ℝ}, 0 ≤ P → (∀ j, (Fintype.card (I j) : ℝ) ≤ P) →
        (Fintype.card S : ℝ) ≤ P → (∀ j, (H j : ℝ) ≤ Real.exp P) →
        (d : ℝ) ≤ Real.exp (Fintype.card J * (P + 2) ^ 36) ∧
          ∀ j i s, |(T j i s : ℝ)| ≤ Real.exp (((Fintype.card J : ℝ) + 2) * (P + 2) ^ 36)) := by
  choose d T hd hT hbound using fun j => exists_bounded_integer_site_residual (E j) (hH j) (hE j)
  let D := ∏ j, d j
  refine ⟨D, fun j i s => (complementaryPeriod d j : ℤ) * T j i s,
    Finset.prod_pos (fun j _ => hd j), ?_, ?_⟩
  · intro j W _ _ x
    rw [matrixModuleAction_int_smul, map_smul, hT j, smul_smul]
    congr 1
    exact_mod_cast (by simpa only [Nat.mul_comm] using period_mul_complementary d j :
      complementaryPeriod d j * d j = D)
  · intro P hP hI hS hHP
    have hD : (D : ℝ) ≤ Real.exp (Fintype.card J * (P + 2) ^ 36) := by
      calc
        (D : ℝ) = ∏ j, (d j : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _j : J, Real.exp ((P + 2) ^ 36) :=
          Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _)
            (fun j _ => (hbound j hP (hI j) hS (hHP j)).1)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    refine ⟨hD, ?_⟩
    intro j i s
    rw [Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (complementaryPeriod d j) : (0 : ℝ) ≤ complementaryPeriod d j)]
    have hc : (complementaryPeriod d j : ℝ) ≤ Real.exp (Fintype.card J * (P + 2) ^ 36) :=
      (Nat.cast_le.mpr (complementaryPeriod_le_product d hd j)).trans hD
    calc
      _ ≤ Real.exp (Fintype.card J * (P + 2) ^ 36) * Real.exp (2 * (P + 2) ^ 36) :=
        mul_le_mul hc ((hbound j hP (hI j) hS (hHP j)).2 i s) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateConstantDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def coordinateSiteValue {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientCoordinateTori (K := K) U) : SiteTorus Unit U :=
  fun j => ∑ d : BoundedCoefficientExponent K (j.val + 1),
    boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d • x ⟨j, d⟩

theorem coordinateSiteValue_continuous {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) :
    Continuous (coordinateSiteValue U t) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro d _
  exact (show Continuous (fun x : CoefficientCoordinateTori (K := K) U => x ⟨j, d⟩) from
    continuous_apply _).zsmul _

theorem coordinateSiteValue_add {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x y : CoefficientCoordinateTori (K := K) U) :
    coordinateSiteValue U t (x + y) = coordinateSiteValue U t x + coordinateSiteValue U t y := by
  funext j
  let X : BoundedCoefficientExponent K (j.val + 1) → SubspaceArrayTorus Unit (U j) := fun d => x ⟨j, d⟩
  let Y : BoundedCoefficientExponent K (j.val + 1) → SubspaceArrayTorus Unit (U j) := fun d => y ⟨j, d⟩
  let w : BoundedCoefficientExponent K (j.val + 1) → ℤ :=
    fun d => boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d
  change (∑ d, w d • (X d + Y d)) = (∑ d, w d • X d) + ∑ d, w d • Y d
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact zsmul_add (X d) (Y d) _

theorem coordinateSiteValue_coefficientCoordinates {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientTorus (K := K) U) :
    coordinateSiteValue U t (coefficientCoordinateTorus U x) =
      coefficientSiteTorusMap U (fun _ : Unit => t) x := by
  classical
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  funext j
  let π : (Unit → U j) →+ SubspaceArrayTorus Unit (U j) :=
    QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
  let w : BoundedCoefficientExponent K (j.val + 1) → ℤ :=
    fun d => boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d
  let v : BoundedCoefficientExponent K (j.val + 1) → U j := fun d => y ⟨j, d⟩
  have hsum (s : Finset (BoundedCoefficientExponent K (j.val + 1))) :
      (∑ d ∈ s, π (w d • (fun _ : Unit => v d))) = π (∑ d ∈ s, w d • (fun _ : Unit => v d)) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (congrArg (fun z => π (w a • (fun _ : Unit => v a)) + z) ih).trans
        (π.map_add' _ _).symm
  change (∑ d, w d • π (fun _ => v d)) = π (fun _ => ∑ d, (w d : ℝ) • v d)
  calc
    _ = ∑ d, π (w d • (fun _ : Unit => v d)) := by
      apply Finset.sum_congr rfl
      intro d _
      exact (map_zsmul π _ _).symm
    _ = π (∑ d, w d • (fun _ : Unit => v d)) := hsum Finset.univ
    _ = _ := by
      apply congrArg π
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro d _
      exact (Int.cast_smul_eq_zsmul ℝ (w d) (v d)).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

abbrev ConstantCoefficientSlot (K : Type*) (m : ℕ) :=
  {s : CoefficientSlot K m // s.2.val = 0}

abbrev NonconstantCoefficientSlot (K : Type*) (m : ℕ) :=
  {s : CoefficientSlot K m // s.2.val ≠ 0}

noncomputable instance constantCoefficientSlotFintype (K : Type*) [Fintype K] (m : ℕ) :
    Fintype (ConstantCoefficientSlot K m) := Fintype.ofFinite _

noncomputable instance nonconstantCoefficientSlotFintype (K : Type*) [Fintype K] (m : ℕ) :
    Fintype (NonconstantCoefficientSlot K m) := Fintype.ofFinite _

def constantCoefficientSlotEquiv (K : Type*) (m : ℕ) : Fin m ≃ ConstantCoefficientSlot K m where
  toFun j := ⟨⟨j, zeroCoefficientExponent K (j.val + 1)⟩, rfl⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j, ⟨d, hd⟩⟩, he⟩
    cases he
    rfl

abbrev NonconstantCoordinateTori {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :=
  ∀ s : NonconstantCoefficientSlot K m, SubspaceArrayTorus Unit (U s.val.1)

def coefficientConstantCoordinates {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientCoordinateTori (K := K) U) : SiteTorus Unit U :=
  fun j => x (constantCoefficientSlotEquiv K m j).val

def coefficientCoordinateSplit {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientCoordinateTori (K := K) U) :
    NonconstantCoordinateTori (K := K) U × SiteTorus Unit U :=
  (fun s => x s.val, coefficientConstantCoordinates U x)

theorem coefficientCoordinateSplit_measurePreserving {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, SigmaFinite (ν s)] :
    MeasurePreserving (coefficientCoordinateSplit U) (Measure.pi ν)
      ((Measure.pi (fun s : NonconstantCoefficientSlot K m => ν s.val)).prod
        (Measure.pi (fun j => ν (constantCoefficientSlotEquiv K m j).val))) := by
  classical
  have hs := measurePreserving_piEquivPiSubtypeProd ν (fun s => s.2.val = 0)
  have eC : Subtype.fintype (fun s : CoefficientSlot K m => s.2.val = 0) =
      constantCoefficientSlotFintype K m := Subsingleton.elim _ _
  have eN : Subtype.fintype (fun s : CoefficientSlot K m => ¬s.2.val = 0) =
      nonconstantCoefficientSlotFintype K m := Subsingleton.elim _ _
  rw [eC, eN] at hs
  have hc := (measurePreserving_piCongrLeft
    (fun s : ConstantCoefficientSlot K m => ν s.val) (constantCoefficientSlotEquiv K m)).symm
  have hp := ((MeasurePreserving.id _).prod hc).comp (Measure.measurePreserving_swap.comp hs)
  exact hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def constantCoordinateExtension {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : SiteTorus Unit U) : CoefficientCoordinateTori (K := K) U :=
  fun s => if s.2.val = 0 then c s.1 else 0

noncomputable def nonconstantCoordinateExtension {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (r : NonconstantCoordinateTori (K := K) U) :
    CoefficientCoordinateTori (K := K) U := fun s => if h : s.2.val = 0 then 0 else r ⟨s, h⟩

theorem nonconstantCoordinateExtension_continuous {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) : Continuous (nonconstantCoordinateExtension (K := K) U) := by
  apply continuous_pi
  intro s
  by_cases hs : s.2.val = 0
  · simpa only [nonconstantCoordinateExtension, dite_eq_left hs] using
      (continuous_const : Continuous (fun _ : NonconstantCoordinateTori (K := K) U => (0 : SubspaceArrayTorus Unit (U s.1))))
  · simpa only [nonconstantCoordinateExtension, dite_eq_right hs] using
      (continuous_apply (⟨s, hs⟩ : NonconstantCoefficientSlot K m))

theorem coordinate_constant_decomposition {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientCoordinateTori (K := K) U) :
    x = constantCoordinateExtension U (coefficientCoordinateSplit U x).2 +
      nonconstantCoordinateExtension U (coefficientCoordinateSplit U x).1 := by
  funext s
  rcases s with ⟨j, ⟨d, hd⟩⟩
  by_cases hz : d = 0
  · subst d
    simp [constantCoordinateExtension, nonconstantCoordinateExtension, coefficientCoordinateSplit,
      coefficientConstantCoordinates, constantCoefficientSlotEquiv, zeroCoefficientExponent]
    rfl
  · simp [constantCoordinateExtension, nonconstantCoordinateExtension, coefficientCoordinateSplit, hz]

theorem coordinateSiteValue_constant {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (c : SiteTorus Unit U) :
    coordinateSiteValue U t (constantCoordinateExtension U c) = c := by
  funext j
  change (∑ d : BoundedCoefficientExponent K (j.val + 1),
    boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d •
      (if d.val = 0 then c j else 0)) = c j
  rw [Finset.sum_eq_single (zeroCoefficientExponent K (j.val + 1))]
  · simp [boundedSiteMatrix, zeroCoefficientExponent]
  · intro d _ hd
    have hz : d.val ≠ 0 := fun he => hd (Subtype.ext he)
    simp [hz]
  · simp

theorem coordinateSiteValue_split {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (x : CoefficientCoordinateTori (K := K) U) :
    coordinateSiteValue U t x = (coefficientCoordinateSplit U x).2 +
      coordinateSiteValue U t (nonconstantCoordinateExtension U (coefficientCoordinateSplit U x).1) := by
  calc
    _ = coordinateSiteValue U t (constantCoordinateExtension U (coefficientCoordinateSplit U x).2 +
        nonconstantCoordinateExtension U (coefficientCoordinateSplit U x).1) :=
      congrArg (coordinateSiteValue U t) (coordinate_constant_decomposition U x)
    _ = _ := by rw [coordinateSiteValue_add, coordinateSiteValue_constant]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SectionPolynomialCharacter
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem integer_section_functional_factor {I S J : Type*}
    [Fintype I] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (T : Matrix I S ℤ)
    (d : ℕ) (hd : 0 < d)
    (hT : ∀ x : I → U, matrixModuleAction (fun s i => (E s i : ℝ))
      (matrixModuleAction (fun i s => (T i s : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
        (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x)
    (frequency : Matrix I J ℤ) (M : (S → U) →ₗ[ℝ] ℝ)
    (hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)) (x : I → U) :
    subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      subspaceArrayFunctional U (fun s a => ((T.transpose * frequency) s a : ℝ))
        ((d : ℝ)⁻¹ • matrixModuleAction (fun s i => (E s i : ℝ)) x) := by
  have hfun : subspaceArrayFunctional U (fun i a => (frequency i a : ℝ))
      (matrixModuleAction (fun i s => (T i s : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
      (d : ℝ) • subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x := by
    rw [hfactor, hT, map_smul, hfactor]
  have hcast : Matrix.of (fun s a => ((T.transpose * frequency) s a : ℝ)) =
      (Matrix.of (fun i s => (T i s : ℝ))).transpose * Matrix.of (fun i a => (frequency i a : ℝ)) := by
    ext s a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
  rw [show (fun s a => ((T.transpose * frequency) s a : ℝ)) =
      ((Matrix.of (fun i s => (T i s : ℝ))).transpose *
        Matrix.of (fun i a => (frequency i a : ℝ))) from hcast]
  rw [← subspaceArrayFunctional_matrix, map_smul, map_smul]
  change subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
    (d : ℝ)⁻¹ • subspaceArrayFunctional U (fun i a => (frequency i a : ℝ))
      (matrixModuleAction (fun i s => (T i s : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) x))
  rw [hfun]
  have hn : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem integer_section_character_factor {I S J : Type*}
    [Fintype I] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (T : Matrix I S ℤ)
    (d : ℕ) (hd : 0 < d)
    (hT : ∀ x : I → U, matrixModuleAction (fun s i => (E s i : ℝ))
      (matrixModuleAction (fun i s => (T i s : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
        (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x)
    (frequency : Matrix I J ℤ) (M : (S → U) →ₗ[ℝ] ℝ)
    (hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)) (x : I → U) :
    CircleFourier.character (subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x : CircleFourier.Circle) =
      subspaceArrayCharacter U (T.transpose * frequency)
        (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U)
          ((d : ℝ)⁻¹ • matrixModuleAction (fun s i => (E s i : ℝ)) x)) := by
  rw [subspaceArrayCharacter_mk]
  exact congrArg (fun t : ℝ => CircleFourier.character (t : CircleFourier.Circle))
    (integer_section_functional_factor U E T d hd hT frequency M hfactor x)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix

theorem integer_section_polynomial_character {K S J : Type*}
    [Fintype K] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (site : S → K → ℤ)
    (T : Matrix (BoundedCoefficientExponent K h) S ℤ) (d : ℕ) (hd : 0 < d)
    (hT : ∀ x : BoundedCoefficientExponent K h → U,
      matrixModuleAction (fun s i => (boundedSiteMatrix h site s i : ℝ))
        (matrixModuleAction (fun i s => (T i s : ℝ))
          (matrixModuleAction (fun s i => (boundedSiteMatrix h site s i : ℝ)) x)) =
        (d : ℝ) • matrixModuleAction (fun s i => (boundedSiteMatrix h site s i : ℝ)) x)
    (frequency : (K →₀ ℕ) → J → ℤ) (M : (S → U) →ₗ[ℝ] ℝ)
    (hfactor : ∀ p : VectorPolynomial K ℝ U, DegreeLE (1 : K → ℕ) h p →
      coefficientFunctional (fun e a => (frequency e a : ℝ)) (map U.subtype p) =
        M (siteEvaluation (fun s k => (site s k : ℝ)) p))
    (p : VectorPolynomial K ℝ U) (hp : DegreeLE (1 : K → ℕ) h p) :
    CircleFourier.character
        (coefficientFunctional (fun e a => (frequency e a : ℝ)) (map U.subtype p) : CircleFourier.Circle) =
      subspaceArrayCharacter U (T.transpose * Matrix.of (fun e a => frequency e.val a))
        (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U)
          ((d : ℝ)⁻¹ • siteEvaluation (fun s k => (site s k : ℝ)) p)) := by
  have hfun := coefficientFunctional_boundedArrayPolynomial U h
    (fun e a => (frequency e a : ℝ)) (fun e => coefficients p e.val)
  rw [boundedArrayPolynomial_reconstruct p hp] at hfun
  have hrow := integer_section_functional_factor U (boundedSiteMatrix h site) T d hd hT
    (Matrix.of (fun e a => frequency e.val a)) M
    (bounded_site_factorization_to_array U h site (fun e a => (frequency e a : ℝ)) M hfactor)
    (fun e => coefficients p e.val)
  rw [← siteEvaluation_bounded_coefficients site p hp] at hrow
  rw [subspaceArrayCharacter_mk]
  exact congrArg (fun t : ℝ => CircleFourier.character (t : CircleFourier.Circle)) (hfun.trans hrow)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealFirstCoefficientHorizontal
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

noncomputable def realAdaptedDirectionalDerivative :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) →ₗ[ℝ]
      (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :=
  (F.adaptedDirectionalDerivative h).baseChange ℝ

theorem realAdaptedDirectionalDerivative_polynomial
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedPolynomialMap (fun _ => 1) (F.realAdaptedDirectionalDerivative h x) =
      directionalDerivative h (F.realAdaptedPolynomialMap (fun _ => 1) x) := by
  apply coefficients.injective
  ext α
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    change coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
      ((F.adaptedDirectionalDerivative h).baseChange ℝ (r ⊗ₜ[ℚ] p))) α = _
    rw [LinearMap.baseChange_tmul, F.realAdaptedPolynomialMap_coefficient_tmul,
      F.adaptedDirectionalDerivative_coe, coefficients_directionalDerivative,
      coefficients_directionalDerivative]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      F.realAdaptedPolynomialMap_coefficient_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem realAdaptedDirectionalDerivative_tensor
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedPolynomialTensor (fun _ => 1) (F.realAdaptedDirectionalDerivative h x) =
      F.realification.adaptedDirectionalDerivative h (F.realAdaptedPolynomialTensor (fun _ => 1) x) := by
  apply Subtype.ext
  exact F.realAdaptedDirectionalDerivative_polynomial h x

theorem realAdaptedDirectionalDerivative_bound (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T M x)
    (hh : ∀ i, |(h i : ℝ)| ≤ T i) :
    F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T ((Fintype.card σ : ℝ) * s * M)
      (F.realAdaptedDirectionalDerivative h x) := by
  have hp := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1) T hT hM
    (⟨x⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp hx
  intro z
  rw [← F.realAdaptedPolynomialTensor_coordinates (fun _ => 1) b ω hF,
    F.realAdaptedDirectionalDerivative_polynomial]
  let f := ((b.baseChange ℝ).coord z.val.2).restrictScalars ℚ
  have hdegree : ∀ (β : σ →₀ ℕ) (j : σ), s < β j →
      f (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) β) = 0 := by
    intro β j hj
    have hβ := Finsupp.le_weight (fun _ : σ => 1) (s := j) (by decide) β
    have hi := F.adaptedBasis_weight_le_step b ω hF z.val.2
    have hni : ¬ Finsupp.weight (fun _ : σ => 1) β ≤ ω z.val.2 := by omega
    exact (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp
      ((F.realification.adapted_iff_coefficients (fun _ => 1) _).mp
        (F.realAdaptedPolynomialMap_adapted (fun _ => 1) x) β) z.val.2 hni
  exact directionalDerivative_scaled_coordinate_bound f
    (F.realAdaptedPolynomialMap (fun _ => 1) x) s hdegree T hT M hM
    (fun β => hp β z.val.2) h hh z.val.1

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

noncomputable def realAdaptedPolynomialJet
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    DualGroup (F.adaptedPolynomialFiltration (fun _ : σ => 1)).realification.lowerCentralSeries_eq_bot :=
  ⟨dualConstantLie x + dualInfinitesimal (F.realAdaptedDirectionalDerivative h x)⟩

@[simp] theorem realAdaptedPolynomialJet_base
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    dualBaseLinear (F.realAdaptedPolynomialJet h x).coord = x := by
  change dualBaseLinear (dualConstantLie x + dualInfinitesimal _) = x
  simp only [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

@[simp] theorem realAdaptedPolynomialJet_tangent
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    dualTangentLinear (F.realAdaptedPolynomialJet h x).coord = F.realAdaptedDirectionalDerivative h x := by
  change dualTangentLinear (dualConstantLie x + dualInfinitesimal _) = _
  simp only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]

noncomputable def realAdaptedLogDerivative
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  dualLogDerivative (F.realAdaptedPolynomialJet h x)

theorem realAdaptedLogDerivative_tensor
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedPolynomialTensor (fun _ => 1) (F.realAdaptedLogDerivative h x) =
      F.realification.adaptedLogDerivative h (F.realAdaptedPolynomialTensor (fun _ => 1) x) := by
  let φ := F.realAdaptedPolynomialTensor (fun _ : σ => 1)
  apply dualLinearLift_logDerivative_eq
    (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).lowerCentralSeries_eq_bot
    (⊤ : LieIdeal ℚ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))) φ φ.toLinearMap
    (fun u v _ => φ.map_lie u v) (F.realAdaptedPolynomialJet h x) (by trivial)
    (F.realification.adaptedPolynomialJet h (φ x))
  rw [dualLinearLift_apply, F.realAdaptedPolynomialJet_base, F.realAdaptedPolynomialJet_tangent]
  change dualConstantLie (φ x) + dualInfinitesimal (φ (F.realAdaptedDirectionalDerivative h x)) =
    dualConstantLie (φ x) + dualInfinitesimal (F.realification.adaptedDirectionalDerivative h (φ x))
  rw [F.realAdaptedDirectionalDerivative_tensor]

theorem exists_real_adapted_log_derivative_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1),
      F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp ((p + 2) ^ a)) x →
      ∀ h : σ → ℚ, (∀ i, |(h i : ℝ)| ≤ T i) →
      F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
        (F.realAdaptedLogDerivative h x) := by
  have hoperationsExists := exists_scaled_polynomial_dual_bound s 1
  obtain ⟨c, _, hoperations⟩ := hoperationsExists
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ a +
    Polynomial.C (s + 1) * (Polynomial.X + 1) + Polynomial.X + 2
  let B : Polynomial ℕ := (Q + Polynomial.C c) ^ c
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT x hx h hh
  let t := (s + 1 : ℝ) * (p + 1)
  let q := (p + 2) ^ a + t + p + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ha : 0 ≤ (p + 2) ^ a := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have haq : (p + 2) ^ a ≤ q + 2 := by dsimp [q]; linarith
  have hfinal : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [B, Q, q, t, Polynomial.eval₂_pow] using hbound p hp
  have hfactor : (Fintype.card σ : ℝ) * s ≤ Real.exp t := by
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    have hmul := mul_le_mul_of_nonneg_right hσ hs
    have hsmall : (Fintype.card σ : ℝ) * s ≤ t := by dsimp [t]; nlinarith
    exact hsmall.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))
  have hgain : (Fintype.card σ : ℝ) * s * Real.exp ((p + 2) ^ a) ≤ Real.exp (q + 2) := by
    apply (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [q]
    linarith
  have hvalue := F.realAdaptedCoefficientBound_mono b ω hF (fun _ => 1) T hT
    (Real.exp_le_exp.mpr haq) x hx
  have hderivative := F.realAdaptedCoefficientBound_mono b ω hF (fun _ => 1) T hT hgain
    (F.realAdaptedDirectionalDerivative h x)
    (F.realAdaptedDirectionalDerivative_bound h b ω hF T hT (Real.exp_nonneg _) x hx hh)
  have hdual := (hoperations F b ω hF (fun _ : σ => 1) (by simp) H q hH hq
    (hι.trans hpq) (hσ.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq)) hc T hT).1
    (F.realAdaptedPolynomialJet h x)
    (by simpa only [F.realAdaptedPolynomialJet_base, pow_one] using hvalue)
    (by simpa only [F.realAdaptedPolynomialJet_tangent, pow_one] using hderivative)
  exact F.realAdaptedCoefficientBound_mono b ω hF (fun _ => 1) T hT
    (Real.exp_le_exp.mpr hfinal) _ hdual

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace VectorPolynomial

theorem directionalDerivative_single {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] (i : σ) (P : VectorPolynomial σ ℚ L) :
    directionalDerivative (Pi.single i 1) P = (MvPolynomial.pderiv i).toLinearMap.rTensor L P := by
  simp [directionalDerivative, Pi.single_apply]

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adaptedLogDerivative_eq_formal (i : σ)
    (P : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (F.adaptedLogDerivative (Pi.single i 1) P : VectorPolynomial σ ℚ L) =
      formalLogDerivative (hnil := F.lowerCentralSeries_eq_bot) i ⟨P.val⟩ := by
  let φ := (F.adaptedLieSubalgebra (fun _ : σ => 1)).incl
  apply dualLinearLift_logDerivative_eq
    (VectorPolynomial.lowerCentralSeries_eq_bot (σ := σ) F.lowerCentralSeries_eq_bot)
    ⊤ φ φ.toLinearMap (fun a b _ => φ.map_lie a b)
    (F.adaptedPolynomialJet (Pi.single i 1) P) (by trivial)
    (formalPolynomialJetHom i (⟨P.val⟩ : PolynomialGroup σ F.lowerCentralSeries_eq_bot))
  rw [dualLinearLift_apply, F.adaptedPolynomialJet_base, F.adaptedPolynomialJet_tangent]
  change dualConstantLie P.val + dualInfinitesimal (directionalDerivative (Pi.single i 1) P.val) =
    dualConstantLie P.val + dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L P.val)
  rw [directionalDerivative_single]

theorem realAdaptedLogDerivative_eq_formal (i : σ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedPolynomialMap (fun _ => 1) (F.realAdaptedLogDerivative (Pi.single i 1) x) =
      formalLogDerivative (hnil := F.realification.lowerCentralSeries_eq_bot) i
        ⟨F.realAdaptedPolynomialMap (fun _ => 1) x⟩ := by
  have h := congrArg
    (fun P : F.realification.adaptedLieSubalgebra (fun _ : σ => 1) => P.val)
    (F.realAdaptedLogDerivative_tensor (Pi.single i 1) x)
  exact h.trans (F.realification.adaptedLogDerivative_eq_formal i
    (F.realAdaptedPolynomialTensor (fun _ => 1) x))

omit [Fintype σ] [DecidableEq σ] in
noncomputable def realFullPolynomialLie (v : σ → ℕ) :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra v) →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  (F.realification.adaptedLieSubalgebra v).incl.comp (F.realAdaptedPolynomialTensor v)

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem realFullPolynomialLie_apply (v : σ → ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra v) :
    F.realFullPolynomialLie v x = F.realAdaptedPolynomialMap v x := rfl

omit [Fintype σ] [DecidableEq σ] in
noncomputable def realFullPolynomialHom (v : σ → ℕ) :
    F.RealAdaptedPolynomialGroup v →* PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot :=
  NilpotentLieBCHGroup.map (F.realFullPolynomialLie v)

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem realFullPolynomialHom_coord (v : σ → ℕ) (P : F.RealAdaptedPolynomialGroup v) :
    (F.realFullPolynomialHom v P).coord = F.realAdaptedPolynomialMap v P.coord := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem realAdaptedAdjoint_eq_formal (v : σ → ℕ) (P : F.RealAdaptedPolynomialGroup v)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra v) :
    F.realAdaptedPolynomialMap v (dualAdjoint P x) =
      dualAdjoint (F.realFullPolynomialHom v P) (F.realAdaptedPolynomialMap v x) :=
  map_dualAdjoint (F.realFullPolynomialLie v) P x

theorem realAdapted_derivative_system_to_formal (P : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (small rational extra : σ → ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hsystem : ∀ i, F.realAdaptedLogDerivative (Pi.single i 1) P.coord =
      small i + dualAdjoint P (rational i) + extra i) :
    PolynomialDerivativeSystem (F.realFullPolynomialHom (fun _ => 1) P)
      (fun i => F.realAdaptedPolynomialMap (fun _ => 1) (small i))
      (fun i => F.realAdaptedPolynomialMap (fun _ => 1) (rational i))
      (fun i => F.realAdaptedPolynomialMap (fun _ => 1) (extra i)) := by
  intro i
  have h := congrArg (F.realAdaptedPolynomialMap (fun _ => 1)) (hsystem i)
  rw [F.realAdaptedLogDerivative_eq_formal, map_add, map_add, F.realAdaptedAdjoint_eq_formal] at h
  exact h

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realAdaptedDirectionalTangent
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (σ → ℚ) →ₗ[ℚ] (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) where
  toFun h := F.realAdaptedDirectionalDerivative h x
  map_add' h k := by
    induction x using TensorProduct.inductionOn with
    | tmul r p =>
      change r ⊗ₜ[ℚ] (F.adaptedDirectionalTangent p (h + k)) =
        r ⊗ₜ[ℚ] (F.adaptedDirectionalTangent p h) + r ⊗ₜ[ℚ] (F.adaptedDirectionalTangent p k)
      rw [map_add, TensorProduct.tmul_add]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  map_smul' q h := by
    induction x using TensorProduct.inductionOn with
    | tmul r p =>
      change r ⊗ₜ[ℚ] (F.adaptedDirectionalTangent p (q • h)) =
        q • (r ⊗ₜ[ℚ] (F.adaptedDirectionalTangent p h))
      rw [map_smul, TensorProduct.tmul_smul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]

noncomputable def realLogDerivativeDirectionMap
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (σ → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :=
  (dualRealLogarithmicDifferential
    (hnil := (F.adaptedPolynomialFiltration (fun _ : σ => 1)).realification.lowerCentralSeries_eq_bot)
      x).comp (realDirectionExtension (F.realAdaptedDirectionalTangent x))

theorem realLogDerivativeDirectionMap_rat
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) (h : σ → ℚ) :
    F.realLogDerivativeDirectionMap x (fun i => (h i : ℝ)) = F.realAdaptedLogDerivative h x := by
  change dualRealLogarithmicDifferential x
    (realDirectionExtension (F.realAdaptedDirectionalTangent x) (fun i => (h i : ℝ))) = _
  rw [realDirectionExtension_rat]
  rfl

theorem realLogDerivativeDirectionMap_polynomial
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) (h : σ → ℚ) :
    F.realAdaptedPolynomialTensor (fun _ => 1)
      (F.realLogDerivativeDirectionMap x (fun i => (h i : ℝ))) =
      F.realification.adaptedLogDerivative h (F.realAdaptedPolynomialTensor (fun _ => 1) x) := by
  rw [F.realLogDerivativeDirectionMap_rat, F.realAdaptedLogDerivative_tensor]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realShiftedCoefficientSubmodule (w : σ → ℕ) (k : ℕ) :
    Submodule ℝ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :=
  (F.shiftedPolynomialIdeal w k).toSubmodule.baseChange ℝ

theorem realShiftedCoefficient_lie_mem (w : σ → ℕ) (k : ℕ)
    (x y : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (hy : y ∈ F.realShiftedCoefficientSubmodule w k) :
    ⁅x, y⁆ ∈ F.realShiftedCoefficientSubmodule w k :=
  ((F.shiftedPolynomialIdeal w k).baseChange ℝ).lie_mem hy

abbrev RealFirstCoefficientModule (w : σ → ℕ) :=
  (F.realShiftedCoefficientSubmodule w 1) ⧸
    (F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype

noncomputable def realFirstCoefficientMap (w : σ → ℕ) :
    (F.realShiftedCoefficientSubmodule w 1) →ₗ[ℝ] F.RealFirstCoefficientModule w :=
  ((F.realShiftedCoefficientSubmodule w 2).comap
    (F.realShiftedCoefficientSubmodule w 1).subtype).mkQ

theorem realFirstCoefficientMap_eq_zero_iff (w : σ → ℕ)
    (x : F.realShiftedCoefficientSubmodule w 1) :
    F.realFirstCoefficientMap w x = 0 ↔ x.val ∈ F.realShiftedCoefficientSubmodule w 2 :=
  Submodule.Quotient.mk_eq_zero _

noncomputable def realFirstCoefficientAdjoint (w : σ → ℕ) (g : F.RealAdaptedPolynomialGroup w) :
    F.RealFirstCoefficientModule w ≃ₗ[ℝ] F.RealFirstCoefficientModule w :=
  invariantRealAdjointQuotient ⊤ (F.realShiftedCoefficientSubmodule w 1)
    (F.realShiftedCoefficientSubmodule w 2)
    (fun x _ y hy => F.realShiftedCoefficient_lie_mem w 1 x y hy)
    (fun x _ y hy => F.realShiftedCoefficient_lie_mem w 2 x y hy) g (by trivial)

@[simp] theorem realFirstCoefficientAdjoint_map (w : σ → ℕ) (g : F.RealAdaptedPolynomialGroup w)
    (x : F.realShiftedCoefficientSubmodule w 1) :
    F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientMap w x) =
      F.realFirstCoefficientMap w
        ⟨dualAdjoint g x.val, dualAdjoint_real_mem_of_invariant ⊤ _
          (fun a _ b hb => F.realShiftedCoefficient_lie_mem w 1 a b hb) g (by trivial) x.val x.property⟩ :=
  rfl

theorem realAdaptedDirectionalDerivative_mem_first [Fintype σ] (h : σ → ℚ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedDirectionalDerivative h x ∈ F.realShiftedCoefficientSubmodule (fun _ => 1) 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    change r ⊗ₜ[ℚ] (F.adaptedDirectionalDerivative h p) ∈
      (F.shiftedPolynomialIdeal (fun _ => 1) 1).toSubmodule.baseChange ℝ
    exact Submodule.tmul_mem_baseChange_of_mem r (F.directionalDerivative_mem_next h p)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem realAdaptedLogDerivative_mem_first [Fintype σ] (h : σ → ℚ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedLogDerivative h x ∈ F.realShiftedCoefficientSubmodule (fun _ => 1) 1 := by
  apply dualLogDerivative_mem_of_invariant ⊤
    ((F.realShiftedCoefficientSubmodule (fun _ => 1) 1).restrictScalars ℚ)
    (fun a _ b hb => F.realShiftedCoefficient_lie_mem (fun _ => 1) 1 a b hb)
    (F.realAdaptedPolynomialJet h x) (by trivial)
  rw [F.realAdaptedPolynomialJet_tangent]
  exact F.realAdaptedDirectionalDerivative_mem_first h x

theorem realLogDerivativeDirectionMap_mem_first [Fintype σ]
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) (h : σ → ℝ) :
    F.realLogDerivativeDirectionMap x h ∈ F.realShiftedCoefficientSubmodule (fun _ => 1) 1 := by
  classical
  have he : h = ∑ i, h i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  rw [he, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  have hunit : (Pi.single i (1 : ℝ)) = (fun j => (((Pi.single i (1 : ℚ) : σ → ℚ) j) : ℝ)) := by
    ext j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  rw [hunit, F.realLogDerivativeDirectionMap_rat]
  exact F.realAdaptedLogDerivative_mem_first _ x

noncomputable def realFirstCoefficientDirectionMap [Fintype σ]
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (σ → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule (fun _ : σ => 1) :=
  (F.realFirstCoefficientMap (fun _ => 1)).comp
    ((F.realLogDerivativeDirectionMap x).codRestrict
      (F.realShiftedCoefficientSubmodule (fun _ => 1) 1) (F.realLogDerivativeDirectionMap_mem_first x))

theorem realFirstCoefficientDirectionMap_rat [Fintype σ]
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) (h : σ → ℚ) :
    F.realFirstCoefficientDirectionMap x (fun i => (h i : ℝ)) =
      F.realFirstCoefficientMap (fun _ => 1)
        ⟨F.realAdaptedLogDerivative h x, F.realAdaptedLogDerivative_mem_first h x⟩ := by
  apply congrArg (F.realFirstCoefficientMap (fun _ => 1))
  apply Subtype.ext
  exact F.realLogDerivativeDirectionMap_rat x h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def firstCoefficientRealEquiv :
    (ℝ ⊗[ℚ] F.FirstCoefficientModule w) ≃ₗ[ℝ] F.RealFirstCoefficientModule w :=
  realSubquotientEquiv (F.shiftedPolynomialIdeal w 1).toSubmodule (F.shiftedPolynomialIdeal w 2).toSubmodule

theorem firstCoefficientRealEquiv_map (x : ℝ ⊗[ℚ] (F.shiftedPolynomialIdeal w 1)) :
    F.firstCoefficientRealEquiv w ((F.firstCoefficientMap w).baseChange ℝ x) =
      F.realFirstCoefficientMap w (realificationSubmoduleEquiv (F.shiftedPolynomialIdeal w 1).toSubmodule x) :=
  realSubquotientEquiv_project _ _ x

noncomputable def realFirstCoefficientHorizontal :
    F.RealFirstCoefficientModule w →ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :=
  ((F.firstCoefficientHorizontal w).baseChange ℝ).comp (F.firstCoefficientRealEquiv w).symm.toLinearMap

noncomputable def realFirstCoefficientHorizontalSection :
    (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) →ₗ[ℝ] F.RealFirstCoefficientModule w :=
  (F.firstCoefficientRealEquiv w).toLinearMap.comp ((F.firstCoefficientHorizontalSection w).baseChange ℝ)

theorem realFirstCoefficientHorizontal_section (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    F.realFirstCoefficientHorizontal w (F.realFirstCoefficientHorizontalSection w x) = x := by
  change (F.firstCoefficientHorizontal w).baseChange ℝ
    ((F.firstCoefficientRealEquiv w).symm (F.firstCoefficientRealEquiv w
      ((F.firstCoefficientHorizontalSection w).baseChange ℝ x))) = x
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul r v => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, F.firstCoefficientHorizontal_section]
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def realNormalizedFirstCoefficientMap :
    (ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) →ₗ[ℝ] F.RealFirstCoefficientModule w :=
  (F.firstCoefficientRealEquiv w).toLinearMap.comp ((F.normalizedFirstCoefficientMap w).baseChange ℝ)

theorem realNormalizedFirstCoefficientMap_range :
    LinearMap.range (F.realNormalizedFirstCoefficientMap w) = LinearMap.ker (F.realFirstCoefficientHorizontal w) := by
  have hr : LinearMap.range ((F.normalizedFirstCoefficientMap w).baseChange ℝ) =
      LinearMap.ker ((F.firstCoefficientHorizontal w).baseChange ℝ) := by
    rw [← realification_ker, ← F.normalizedFirstCoefficientMap_range w]
    have he := realification_map (⊤ : Submodule ℚ (F.normalizedRelativeSubmodule w))
      (F.normalizedFirstCoefficientMap w)
    simpa only [Submodule.map_top, Submodule.baseChange_top] using he.symm
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change (F.firstCoefficientHorizontal w).baseChange ℝ
      ((F.firstCoefficientRealEquiv w).symm (F.firstCoefficientRealEquiv w
        ((F.normalizedFirstCoefficientMap w).baseChange ℝ p))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact hr.le ⟨p, rfl⟩
  · intro hx
    have hy : (F.firstCoefficientRealEquiv w).symm x ∈
        LinearMap.range ((F.normalizedFirstCoefficientMap w).baseChange ℝ) := hr.ge hx
    obtain ⟨p, hp⟩ := hy
    refine ⟨p, ?_⟩
    change F.firstCoefficientRealEquiv w ((F.normalizedFirstCoefficientMap w).baseChange ℝ p) = x
    rw [hp, LinearEquiv.apply_symm_apply]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RefilteredPointwiseSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (U : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def realGradedRefiltrationLayer (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] L) :=
  (F.gradedRefiltrationLayer U j).baseChange ℝ

theorem realGradedRefiltrationLayer_antitone : Antitone (F.realGradedRefiltrationLayer U) :=
  fun _ _ hij => Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_antitone U hij)

theorem realGradedRefiltrationLayer_le (j : ℕ) :
    F.realGradedRefiltrationLayer U j ≤ (F.realLayer j).toSubmodule :=
  Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_le U j)

theorem realGradedRefiltrationLayer_lie_mem {i j : ℕ} {v z : ℝ ⊗[ℚ] L}
    (hv : v ∈ F.realGradedRefiltrationLayer U i) (hz : z ∈ F.realGradedRefiltrationLayer U j) :
    ⁅v, z⁆ ∈ F.realGradedRefiltrationLayer U (i + j) :=
  lie_mem_real_baseChange _ _ _ (fun _ ha _ hb => F.gradedRefiltrationLayer_lie_mem U ha hb) hv hz

theorem realGradedRefiltrationLayer_terminal : F.realGradedRefiltrationLayer U (s + 1) = ⊥ := by
  rw [realGradedRefiltrationLayer, F.gradedRefiltrationLayer_terminal, Submodule.baseChange_bot]

noncomputable def realGradedRefiltrationSubalgebra : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
  realLieSubalgebraOverRat (realificationLieSubalgebra (F.gradedRefiltrationSubalgebra U))

theorem mem_realGradedRefiltrationSubalgebra (v : ℝ ⊗[ℚ] L) :
    v ∈ F.realGradedRefiltrationSubalgebra U ↔ v ∈ F.realGradedRefiltrationLayer U 1 := Iff.rfl

noncomputable def realGradedRefiltration :
    NilpotentLieFiltration (F.realGradedRefiltrationSubalgebra U) s where
  layer j := ((F.realGradedRefiltrationLayer U j).restrictScalars ℚ).comap
    (F.realGradedRefiltrationSubalgebra U).incl.toLinearMap
  antitone := fun _ _ hij _ hv => F.realGradedRefiltrationLayer_antitone U hij hv
  one_eq_top := by
    apply top_unique
    intro v _
    exact v.property
  lie_mem := fun hv hz => F.realGradedRefiltrationLayer_lie_mem U hv hz
  terminal := by
    apply bot_unique
    intro v hv
    change v = 0
    apply Subtype.ext
    exact (Submodule.mem_bot ℝ).mp ((F.realGradedRefiltrationLayer_terminal U) ▸ hv)

@[simp] theorem mem_realGradedRefiltration_layer (j : ℕ)
    (v : F.realGradedRefiltrationSubalgebra U) :
    v ∈ (F.realGradedRefiltration U).layer j ↔
      (v : ℝ ⊗[ℚ] L) ∈ F.realGradedRefiltrationLayer U j := Iff.rfl

theorem mem_realGradedRefiltrationLayer_iff {ι : Type*} (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (j : ℕ) (v : ℝ ⊗[ℚ] L) :
    v ∈ F.realGradedRefiltrationLayer U j ↔ v ∈ F.realification.layer j ∧
      (F.gradedPieceProjection b ω hlayers j).baseChange ℝ v ∈ realificationLieSubalgebra U := by
  rw [realGradedRefiltrationLayer, F.gradedRefiltrationLayer_eq_inf_comap b ω hlayers,
    realification_inf, realification_comap, Submodule.mem_inf, Submodule.mem_comap]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)

theorem real_symbol_values_iff_refiltration_coefficients
    (p : F.realification.adaptedLieSubalgebra w) :
    (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolMap b ω hlayers w p)) ∈ realificationLieSubalgebra U) ↔
    ∀ α, coefficients (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      F.realGradedRefiltrationLayer U (Finsupp.weight w α) := by
  refine (eval₂_mem_iff_coefficients (realificationLieSubalgebra U).toSubmodule _).trans ?_
  apply forall_congr'
  intro α
  rw [F.mem_realGradedRefiltrationLayer_iff U b ω hlayers,
    F.realPolynomialSymbolMap_apply, F.realGradedSymbolPolynomial_coefficient_of_polynomial]
  exact (and_iff_right (p.property α)).symm

theorem normalized_refiltration_coefficients_mem_first
    (hw : ∀ i, 0 < w i) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer U (Finsupp.weight w α))
    (hzero : coefficients p 0 = 0) :
    ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer U 1 := by
  intro α
  by_cases hα : α = 0
  · rw [hα, hzero]
    exact (F.realGradedRefiltrationLayer U 1).zero_mem
  · exact F.realGradedRefiltrationLayer_antitone U (positive_weight_of_ne_zero w hw hα) (hp α)

theorem exists_refiltered_polynomial_of_coefficients (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer U (Finsupp.weight w α))
    (hzero : coefficients p 0 = 0) :
    ∃ q : VectorPolynomial σ ℚ (F.realGradedRefiltrationSubalgebra U),
      (F.realGradedRefiltration U).Adapted w q ∧
      VectorPolynomial.map (F.realGradedRefiltrationSubalgebra U).incl.toLinearMap q = p ∧
      coefficients q 0 = 0 := by
  have hfirst := F.normalized_refiltration_coefficients_mem_first w U hw p hp hzero
  have hcoeff : ∀ α, coefficients p α ∈ (F.realGradedRefiltrationSubalgebra U).toSubmodule := by
    intro α
    exact (F.mem_realGradedRefiltrationSubalgebra U _).mpr (hfirst α)
  let q := restrictCoefficients (F.realGradedRefiltrationSubalgebra U).toSubmodule p hcoeff
  have hq (α : σ →₀ ℕ) : (coefficients q α : ℝ ⊗[ℚ] L) = coefficients p α :=
    coefficients_restrictCoefficients (F.realGradedRefiltrationSubalgebra U).toSubmodule p hcoeff α
  refine ⟨q, ?_, map_restrictCoefficients (F.realGradedRefiltrationSubalgebra U).toSubmodule p hcoeff, ?_⟩
  · apply ((F.realGradedRefiltration U).adapted_iff_coefficients w q).mpr
    intro α
    rw [F.mem_realGradedRefiltration_layer, hq]
    exact hp α
  · apply Subtype.ext
    exact (hq 0).trans hzero

theorem exists_pointwise_refiltered_polynomial (hw : ∀ i, 0 < w i)
    (p : F.realification.adaptedLieSubalgebra w)
    (hzero : coefficients (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (hU : ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolMap b ω hlayers w p)) ∈ realificationLieSubalgebra U) :
    ∃ q : VectorPolynomial σ ℚ (F.realGradedRefiltrationSubalgebra U),
      (F.realGradedRefiltration U).Adapted w q ∧
      VectorPolynomial.map (F.realGradedRefiltrationSubalgebra U).incl.toLinearMap q = p ∧
      coefficients q 0 = 0 :=
  F.exists_refiltered_polynomial_of_coefficients w U hw p
    ((F.real_symbol_values_iff_refiltration_coefficients b ω hlayers w U p).mp hU) hzero

theorem pointwise_refiltered_values_mem (hw : ∀ i, 0 < w i)
    (p : F.realification.adaptedLieSubalgebra w)
    (hzero : coefficients (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (hU : ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolMap b ω hlayers w p)) ∈ realificationLieSubalgebra U) :
    ∀ t : σ → ℝ, eval₂ t (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
      realificationLieSubalgebra (F.gradedRefiltrationSubalgebra U) := by
  apply (eval₂_mem_iff_coefficients
    (realificationLieSubalgebra (F.gradedRefiltrationSubalgebra U)).toSubmodule _).mpr
  exact F.normalized_refiltration_coefficients_mem_first w U hw p
    ((F.real_symbol_values_iff_refiltration_coefficients b ω hlayers w U p).mp hU) hzero

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)

theorem normalized_symbol_polynomial_values_mem_subgroup (hw : ∀ i, 0 < w i)
    (p : (F.realification.adaptedPolynomialFiltration w).Group)
    (hzero : coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (hU : ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolHom b ω hlayers w p).coord) ∈ realificationLieSubalgebra U) :
    ∀ t : σ → ℝ, F.realification.polynomialOrbitRealEval w t
      (F.realification.adaptedBCHToOrbit w p) ∈
        NilpotentLieBCHGroup.realificationSubgroup (hnil := F.lowerCentralSeries_eq_bot)
          (F.gradedRefiltrationSubalgebra U) :=
  F.pointwise_refiltered_values_mem b ω hlayers w U hw p.coord hzero hU

theorem pointwise_factor_middle_refiltration (hw : ∀ i, 0 < w i)
    (g e p r : (F.realification.adaptedPolynomialFiltration w).Group)
    (hfactor : e * p * r = g)
    (hg : coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (he : coefficients (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (hr : coefficients (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    (hU : ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolHom b ω hlayers w p).coord) ∈ realificationLieSubalgebra U) :
    (∃ q : VectorPolynomial σ ℚ (F.realGradedRefiltrationSubalgebra U),
      (F.realGradedRefiltration U).Adapted w q ∧
      VectorPolynomial.map (F.realGradedRefiltrationSubalgebra U).incl.toLinearMap q = p.coord ∧
      coefficients q 0 = 0) ∧
    (∀ t : σ → ℝ, F.realification.polynomialOrbitRealEval w t
      (F.realification.adaptedBCHToOrbit w p) ∈
        NilpotentLieBCHGroup.realificationSubgroup (hnil := F.lowerCentralSeries_eq_bot)
          (F.gradedRefiltrationSubalgebra U)) := by
  have hp : coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 :=
    (F.realification.polynomial_factor_middle_constant w g e p r hfactor he hr).trans hg
  exact ⟨F.exists_pointwise_refiltered_polynomial b ω hlayers w U hw p.coord hp hU,
    F.normalized_symbol_polynomial_values_mem_subgroup b ω hlayers w U hw p hp hU⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_pointwise_polynomial_symbol_splitting (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ F.AssociatedGraded) (v : η → κ → F.AssociatedGraded),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (F.associatedGradedBasis b ω hlayers) ω (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ j i k, RationalHeightLE ((F.associatedGradedBasis b ω hlayers).repr (v j i) k) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
        (E P R : η → F.RealPolynomialSymbolGroup w),
      (∀ j, E j * P j * R j = F.realPolynomialSymbolHom b ω hlayers w g) →
      (∀ j, ∀ t : σ → ℝ,
        eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w (P j).coord) ∈ realificationLieSubalgebra (U j)) →
      (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
      (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
      ∃ (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ l ∣ m ∧
        e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
          (F.realPolynomialSymbolHom b ω hlayers w p₀).coord) ∈ realificationLieSubalgebra (⨅ j, U j)) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  obtain ⟨K, hK, hsplit⟩ := exists_simultaneous_polynomial_symbol_splitting s a
  let C := max 2 (((s + 4) * (s + 3) + 2) * K)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hgraded H l p hH hl hp
    hι hσ hκ hη hHp hlp hb hv T hT g E P R hX hP hE hR
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let V := fun j => F.symbolPointwiseSubalgebra b ω hlayers w (U j)
  let v' := fun j => F.pointwiseSymbolSpanningFamily b ω hlayers w (v j)
  let q : ℝ := (p + (s + 3)) ^ (s + 3)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := symbol_spanning_parameter_ge s hp
  have hcount : (Fintype.card (SymbolBasisIndex w ω × κ) : ℝ) ≤ q := by
    have hnat : Fintype.card (SymbolBasisIndex w ω × κ) ≤
        Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s * Fintype.card κ := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_right _ (symbolBasisIndex_card_le w ω s hw
        (F.adaptedBasis_weight_le_step b ω hlayers))
    exact (Nat.cast_le.mpr hnat).trans
      (symbol_spanning_count_bound s _ _ _ hp hι hσ hκ)
  have hcost : (q + 2) ^ K ≤ (p + 2) ^ C := by
    apply (symbol_spanning_parameter_power_bound s K hp).trans
    apply pow_le_pow_right₀ (by linarith only [hp] : 1 ≤ p + 2)
    exact le_max_right _ _
  have hcostexp := Real.exp_le_exp.mpr hcost
  have hTq : ∀ i, Real.exp ((q + 2) ^ K) ≤ T i := fun i => hcostexp.trans (hT i)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hP' : ∀ j, (P j).coord ∈ realificationLieSubalgebra (V j) := by
    intro j
    exact (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hlayers w (U j) _).mpr (hP j)
  have hE' : ∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((q + 2) ^ a)) (E j) := by
    intro j
    apply F.symbolSlowBound_mono b ω hlayers w T hTpos _ (E j) (hE j)
    exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (add_le_add hpq (le_refl 2)) a)
  obtain ⟨m, e₀, p₀, r₀, hm, hmp, hlm, hepr, hmid, he, hr, he0, hr0, hp0⟩ :=
    hsplit F b ω hlayers w hw V v'
      (fun j => F.pointwiseSymbolSpanningFamily_span b ω hlayers w (U j) (hgraded j) (v j) (hspan j))
      (fun j => F.symbolPointwiseSubalgebra_blockInvariant b ω hlayers w (U j))
      H l q hH hl hq (hι.trans hpq) (hσ.trans hpq) hcount (hη.trans hpq)
      (hHp.trans (Real.exp_le_exp.mpr hpq)) (hlp.trans (Real.exp_le_exp.mpr hpq)) hb
      (fun j => F.pointwiseSymbolSpanningFamily_height b ω hlayers w (v j) hH (hv j))
      T hTq g E P R hX hP' hE' hR
  refine ⟨m, e₀, p₀, r₀, hm, hmp.trans hcostexp, hlm, hepr, ?_, ?_, hr, he0, hr0, hp0⟩
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hlayers w (⨅ j, U j) _).mp
    rw [F.symbolPointwiseSubalgebra_iInf]
    exact hmid
  · intro α i
    exact (he α i).trans
      (div_le_div_of_nonneg_right hcostexp (monomialScale_pos T hTpos α).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_common_polynomial_step_drop_factors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J L : Type*} [Fintype σ] [Fintype ι] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (eta : J → L →ₗ[ℚ] ℚ) (p : ℝ), 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (b.repr ⁅b i, b j⁆ k) ≤ p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, F.ControlledSymbolFactorization b ω hF (eta j) T
        (F.realPolynomialSymbolHom b ω hF (fun _ => 1) g) p) →
      ∃ (U : J → LieSubalgebra ℚ F.AssociatedGraded) (v : J → ι → F.AssociatedGraded)
        (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) ∧
        (∀ j, BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω (U j).toSubmodule) ∧
        (∀ j i k, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v j i) k) ≤ p) ∧
        (∀ j x, x ∈ (⨅ j, U j) → basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
          F.gradedFrequency b ω hF (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hF (fun _ => 1)
          (F.realPolynomialSymbolHom b ω hF (fun _ => 1) p₀).coord) ∈
            realificationLieSubalgebra (⨅ j, U j)) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  obtain ⟨K, hK, hsplit⟩ := exists_pointwise_polynomial_symbol_splitting s 1
  refine ⟨2 * K, by omega, ?_⟩
  intro σ ι J L _ _ _ _ _ F b ω hF eta p hp hι hσ hJ hstructure T hT g hfactor
  classical
  choose m E P R U v hm hmp hprod hE hR hv hU hheight hfreq hP using hfactor
  let l := ∏ j, m j
  have hl : 0 < l := Finset.prod_pos (fun j _ => hm j)
  have hdvd (j : J) : m j ∣ l := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let q := p ^ 2 + p + 2
  have hpq : p ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hq : 0 ≤ q := hp.trans hpq
  have hq1 : p + 1 ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hcost : (q + 2) ^ K ≤ (p + 2) ^ (2 * K) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [q]
    nlinarith
  have hlq : (l : ℝ) ≤ Real.exp q :=
    (product_denominator_le_budget m hp hJ hmp).trans
      (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHq : (H : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hq1)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hslow : ∀ j, F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp ((q + 2) ^ 1)) (E j) := by
    intro j
    apply F.symbolSlowBound_mono b ω hF (fun _ => 1) T hTpos _ (E j) (hE j)
    exact Real.exp_le_exp.mpr (by simpa only [pow_one] using hpq.trans (by linarith : q ≤ q + 2))
  have hrat : ∀ j, F.SymbolRationalGrid b ω hF (fun _ => 1) l (R j) :=
    fun j => F.symbolRationalGrid_mono b ω hF (fun _ => 1) (hm j) (hdvd j) (R j) (hR j)
  obtain ⟨m₀, e₀, p₀, r₀, hm₀, hm₀q, _, hepr, hmid, he, hr, he0, hr0, hp0⟩ :=
    hsplit F b ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) U v hv hU H l q hH hl hq
      (hι.trans hpq) (hσ.trans hpq) (hι.trans hpq) (hJ.trans hpq) hHq hlq
      (fun i j k => rationalHeightLE_ceil_exp (hstructure i j k))
      (fun j i k => rationalHeightLE_ceil_exp (hheight j i k)) T
      (fun i => (Real.exp_le_exp.mpr hcost).trans (hT i)) g E P R hprod
      (fun j => (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF (fun _ => 1) (U j) _).mp (hP j))
      hslow hrat
  refine ⟨U, v, m₀, e₀, p₀, r₀, hv, hU, hheight, ?_, hm₀,
    hm₀q.trans (Real.exp_le_exp.mpr hcost), hepr, hmid, ?_, hr, he0, hr0, hp0⟩
  · intro j x hx hxgrade
    exact hfreq j x ((lieSubalgebra_mem_iInf U x).mp hx j) hxgrade
  · intro α i
    exact (he α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcost)
      (monomialScale_pos T hTpos α).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_pointwise_refiltered_splitting (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ F.AssociatedGraded) (v : η → κ → F.AssociatedGraded),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (F.associatedGradedBasis b ω hlayers) ω (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ j i k, RationalHeightLE ((F.associatedGradedBasis b ω hlayers).repr (v j i) k) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
      coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
      ∀ E P R : η → F.RealPolynomialSymbolGroup w,
      (∀ j, E j * P j * R j = F.realPolynomialSymbolHom b ω hlayers w g) →
      (∀ j, ∀ t : σ → ℝ,
        eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w (P j).coord) ∈ realificationLieSubalgebra (U j)) →
      (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
      (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
      ∃ (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group)
        (q : VectorPolynomial σ ℚ (F.realGradedRefiltrationSubalgebra (⨅ j, U j))),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ l ∣ m ∧
        e₀ * p₀ * r₀ = g ∧
        (F.realGradedRefiltration (⨅ j, U j)).Adapted w q ∧
        VectorPolynomial.map (F.realGradedRefiltrationSubalgebra (⨅ j, U j)).incl.toLinearMap q = p₀.coord ∧
        coefficients q 0 = 0 ∧
        (∀ t : σ → ℝ, F.realification.polynomialOrbitRealEval w t
          (F.realification.adaptedBCHToOrbit w p₀) ∈
            NilpotentLieBCHGroup.realificationSubgroup (hnil := F.lowerCentralSeries_eq_bot)
              (F.gradedRefiltrationSubalgebra (⨅ j, U j))) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
  obtain ⟨C, hC, hsplit⟩ := exists_pointwise_polynomial_symbol_splitting s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hgraded H l p hH hl hp
    hι hσ hκ hη hHp hlp hb hv T hT g hg E P R hX hP hE hR
  obtain ⟨m, e₀, p₀, r₀, hm, hmp, hlm, hepr, hmid, he, hr, he0, hr0, _⟩ :=
    hsplit F b ω hlayers w hw U v hspan hgraded H l p hH hl hp hι hσ hκ hη hHp hlp hb hv
      T hT g E P R hX hP hE hR
  obtain ⟨⟨q, hq, hmap, hq0⟩, hvalues⟩ :=
    F.pointwise_factor_middle_refiltration b ω hlayers w (⨅ j, U j) hw
      g e₀ p₀ r₀ hepr hg he0 hr0 hmid
  exact ⟨m, e₀, p₀, r₀, q, hm, hmp, hlm, hepr, hq, hmap, hq0, hvalues, he, hr, he0, hr0⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealSubspaceCoordinateRetraction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem real_matrix_right_inverse {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (hDS : D * S = 1) :
    D.map (Rat.castHom ℝ) * S.map (Rat.castHom ℝ) = 1 := by
  rw [← Matrix.map_mul, hDS]
  exact Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℝ W]
  (U : Submodule ℚ V)

theorem realification_mkQ_ker : LinearMap.ker (U.mkQ.baseChange ℝ) = U.baseChange ℝ := by
  rw [← realification_ker, Submodule.ker_mkQ]

theorem realification_mkQ_surjective : Function.Surjective (U.mkQ.baseChange ℝ) :=
  LinearMap.lTensor_surjective ℝ U.mkQ_surjective

noncomputable def realQuotientEquiv :
    (ℝ ⊗[ℚ] (V ⧸ U)) ≃ₗ[ℝ] ((ℝ ⊗[ℚ] V) ⧸ U.baseChange ℝ) :=
  (U.mkQ.baseChange ℝ).quotKerEquivOfSurjective
    (realification_mkQ_surjective U) |>.symm |>.trans
      (Submodule.quotEquivOfEq _ _ (realification_mkQ_ker U))

theorem realQuotientEquiv_mk (x : ℝ ⊗[ℚ] V) :
    realQuotientEquiv U (U.mkQ.baseChange ℝ x) = (U.baseChange ℝ).mkQ x := by
  dsimp only [realQuotientEquiv, LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

noncomputable def realTransportedQuotientEquiv (E : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] W) :
    (ℝ ⊗[ℚ] (V ⧸ U)) ≃ₗ[ℝ] (W ⧸ (U.baseChange ℝ).map E.toLinearMap) :=
  (realQuotientEquiv U).trans (Submodule.Quotient.equiv _ _ E rfl)

theorem realTransportedQuotientEquiv_mk (E : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] W) (x : ℝ ⊗[ℚ] V) :
    realTransportedQuotientEquiv U E (U.mkQ.baseChange ℝ x) =
      ((U.baseChange ℝ).map E.toLinearMap).mkQ (E x) := by
  change Submodule.Quotient.equiv _ _ E rfl (realQuotientEquiv U (U.mkQ.baseChange ℝ x)) = _
  rw [realQuotientEquiv_mk]
  rfl

noncomputable def realTransportedQuotientBasis {κ : Type*}
    (E : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] W) (b : Basis κ ℚ (V ⧸ U)) :
    Basis κ ℝ (W ⧸ (U.baseChange ℝ).map E.toLinearMap) :=
  (b.baseChange ℝ).map (realTransportedQuotientEquiv U E)

theorem realTransportedQuotientBasis_repr_mk {κ : Type*}
    (E : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] W) (b : Basis κ ℚ (V ⧸ U)) (x : ℝ ⊗[ℚ] V) (i : κ) :
    (realTransportedQuotientBasis U E b).repr
      (((U.baseChange ℝ).map E.toLinearMap).mkQ (E x)) i =
      (b.baseChange ℝ).repr (U.mkQ.baseChange ℝ x) i := by
  rw [← realTransportedQuotientEquiv_mk]
  simp only [realTransportedQuotientBasis, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

theorem realTransportedQuotientBasis_repr_basis {ι κ : Type*}
    (E : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] W) (e : Basis ι ℚ V) (b : Basis κ ℚ (V ⧸ U)) (i : ι) (j : κ) :
    (realTransportedQuotientBasis U E b).repr
      (((U.baseChange ℝ).map E.toLinearMap).mkQ (E ((e.baseChange ℝ) i))) j =
      (b.repr (U.mkQ (e i)) j : ℝ) := by
  rw [realTransportedQuotientBasis_repr_mk]
  simp only [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix NNReal

variable {ι κ δ V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (e : Basis ι ℝ V) (f : Basis κ ℝ W) (q : V →ₗ[ℝ] W)
  (D : Matrix κ ι ℚ) (hD : LinearMap.toMatrix e f q = D.map (Rat.castHom ℝ))

include hD

theorem rational_coordinate_map (x : V) :
    f.equivFun (q x) = D.map (Rat.castHom ℝ) *ᵥ e.equivFun x := by
  have h := LinearMap.toMatrix_mulVec_repr e f q x
  rw [hD] at h
  exact h.symm

theorem rational_coordinate_map_grid (l : ℕ) (x : V)
    (hx : e.equivFun x ∈ realDenominatorGrid l) :
    f.equivFun (q x) ∈ realDenominatorGrid (matrixDenominator D * l) := by
  rw [rational_coordinate_map e f q D hD]
  exact real_matrix_denominator_grid D l _ hx

theorem rational_coordinate_map_weighted (c : ι → δ) (r : κ → δ)
    (hblock : ∀ i j, r i ≠ c j → D i j = 0)
    (H : ℝ≥0) (hH : ∀ i j, ((D i j).num.natAbs : ℝ) ≤ H)
    (scale : δ → ℝ) (hscale : ∀ d, 0 < scale d) {M : ℝ} (hM : 0 ≤ M)
    (x : V) (hx : ∀ j, |e.equivFun x j| ≤ M / scale (c j)) (i : κ) :
    |f.equivFun (q x) i| ≤
      ((Fintype.card ι : ℝ) + 1) * (H + 1) * M / scale (r i) := by
  rw [rational_coordinate_map e f q D hD]
  exact weighted_matrix_mulVec_bound r c (D.map (Rat.castHom ℝ))
    (fun i j h => by change (D i j : ℝ) = 0; rw [hblock i j h, Rat.cast_zero])
    H (fun i j => (rational_abs_real_le_numerator (D i j)).trans (hH i j))
    scale hscale hM (e.equivFun x) hx i

theorem rational_coordinate_map_weighted_exp (c : ι → δ) (r : κ → δ)
    (hblock : ∀ i j, r i ≠ c j → D i j = 0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (a : ℕ) (ha : 1 ≤ a)
    (hH : ∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (scale : δ → ℝ) (hscale : ∀ d, 0 < scale d) {M : ℝ} (hM : 0 ≤ M)
    (x : V) (hx : ∀ j, |e.equivFun x j| ≤ M / scale (c j)) (i : κ) :
    |f.equivFun (q x) i| ≤ Real.exp ((p + 2) ^ (a + 2)) * M / scale (r i) := by
  have h := rational_coordinate_map_weighted e f q D hD c r hblock
    ⟨Real.exp ((p + 2) ^ a), Real.exp_nonneg _⟩ hH scale hscale hM x hx i
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (matrix_weighted_factor_le_exp_power _ hp hι a ha) hM)
    (hscale _).le)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ δ V : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℝ V] (e : Basis ι ℝ V) (S : Matrix ι κ ℚ)

noncomputable def rationalCoordinateSection : (κ → ℝ) →ₗ[ℝ] V :=
  e.equivFun.symm.toLinearMap.comp (S.map (Rat.castHom ℝ)).mulVecLin

theorem rationalCoordinateSection_coordinates (y : κ → ℝ) :
    e.equivFun (rationalCoordinateSection e S y) = S.map (Rat.castHom ℝ) *ᵥ y :=
  e.equivFun.apply_symm_apply _

theorem rationalCoordinateSection_grid (l : ℕ) (y : κ → ℝ)
    (hy : y ∈ realDenominatorGrid l) :
    e.equivFun (rationalCoordinateSection e S y) ∈
      realDenominatorGrid (matrixDenominator S * l) := by
  rw [rationalCoordinateSection_coordinates]
  exact real_matrix_denominator_grid S l y hy

theorem rationalCoordinateSection_weighted (c : ι → δ) (r : κ → δ)
    (hblock : ∀ i j, c i ≠ r j → S i j = 0) {p : ℝ} (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (a : ℕ) (ha : 1 ≤ a)
    (hH : ∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (scale : δ → ℝ) (hscale : ∀ d, 0 < scale d) {M : ℝ} (hM : 0 ≤ M)
    (y : κ → ℝ) (hy : ∀ j, |y j| ≤ M / scale (r j)) (i : ι) :
    |e.equivFun (rationalCoordinateSection e S y) i| ≤
      Real.exp ((p + 2) ^ (a + 2)) * M / scale (c i) := by
  rw [rationalCoordinateSection_coordinates]
  have h := weighted_matrix_mulVec_bound c r (S.map (Rat.castHom ℝ))
    (fun i j h => by change (S i j : ℝ) = 0; rw [hblock i j h, Rat.cast_zero])
    ⟨Real.exp ((p + 2) ^ a), Real.exp_nonneg _⟩
    (fun i j => (rational_abs_real_le_numerator (S i j)).trans (hH i j))
    scale hscale hM y hy i
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (matrix_weighted_factor_le_exp_power _ hp hκ a ha) hM)
    (hscale _).le)

theorem rationalCoordinateSection_rightInverse [DecidableEq ι] [DecidableEq κ]
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : Basis κ ℝ W)
    (q : V →ₗ[ℝ] W) (D : Matrix κ ι ℚ)
    (hD : LinearMap.toMatrix e f q = D.map (Rat.castHom ℝ))
    (hDS : D * S = 1) (y : κ → ℝ) :
    q (rationalCoordinateSection e S y) = f.equivFun.symm y :=
  (quotient_basis_representative e f q (D.map (Rat.castHom ℝ)) (S.map (Rat.castHom ℝ))
    hD (real_matrix_right_inverse D S hDS) y).symm

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ V W E : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℝ E]

theorem scalarExtension_basis_coordinates (e : Basis ι ℚ V) (f : Basis κ ℚ W)
    (q : V →ₗ[ℚ] W) (i : κ) (j : ι) :
    (f.baseChange ℝ).repr (q.baseChange ℝ ((e.baseChange ℝ) j)) i =
      (f.repr (q (e j)) i : ℝ) := by
  simp only [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

theorem scalarExtension_equiv_matrix [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : Basis ι ℚ V) (f : Basis κ ℚ W) (b : Basis κ ℝ E)
    (q : V →ₗ[ℚ] W) (u : (ℝ ⊗[ℚ] W) ≃ₗ[ℝ] E)
    (hu : ∀ x i, b.repr (u x) i = (f.baseChange ℝ).repr x i) :
    LinearMap.toMatrix (e.baseChange ℝ) b (u.toLinearMap.comp (q.baseChange ℝ)) =
      (LinearMap.toMatrix e f q).map (Rat.castHom ℝ) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hu, scalarExtension_basis_coordinates, Matrix.map_apply, Rat.coe_castHom]

theorem scalarExtension_grid_of_height_one [Fintype ι] [Fintype κ]
    (e : Basis ι ℚ V) (f : Basis κ ℚ W) (q : V →ₗ[ℚ] W)
    (hq : ∀ i j, RationalHeightLE (f.repr (q (e j)) i) 1)
    (l : ℕ) (x : ℝ ⊗[ℚ] V)
    (hx : (fun i => (e.baseChange ℝ).repr x i) ∈ realDenominatorGrid l) :
    (fun i => (f.baseChange ℝ).repr (q.baseChange ℝ x) i) ∈ realDenominatorGrid l := by
  classical
  let D := LinearMap.toMatrix e f q
  have hD : LinearMap.toMatrix (e.baseChange ℝ) (f.baseChange ℝ) (q.baseChange ℝ) =
      D.map (Rat.castHom ℝ) := by
    ext i j
    simp only [D, LinearMap.toMatrix_apply, Matrix.map_apply,
      scalarExtension_basis_coordinates, Rat.coe_castHom]
  have hden : matrixDenominator D = 1 := by
    apply Nat.le_antisymm
    · have hb : ∀ i j, RationalHeightLE (D i j) 1 := by
        simpa only [D, LinearMap.toMatrix_apply] using hq
      simpa using matrixDenominator_le D hb
    · exact matrixDenominator_pos D
  have h := rational_coordinate_map_grid (e.baseChange ℝ) (f.baseChange ℝ)
    (q.baseChange ℝ) D hD l x hx
  simpa only [hden, one_mul, Basis.equivFun_apply] using h

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem controlled_weighted_quotient_coordinates
    {ι κ δ V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis ι ℝ V) (f : Basis κ ℝ W) (q : V →ₗ[ℝ] W)
    (c : ι → δ) (r : κ → δ) (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ)
    (hD : LinearMap.toMatrix e f q = D.map (Rat.castHom ℝ)) (hDS : D * S = 1)
    (hDb : ∀ i j, r i ≠ c j → D i j = 0) (hSb : ∀ i j, c i ≠ r j → S i j = 0)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (a : ℕ) (ha : 1 ≤ a)
    (hDh : ∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ a) ∧
      ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hSh : ∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ a) ∧
      ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ (a + 4)) ∧ l ∣ m ∧
      (∀ x : V, e.equivFun x ∈ realDenominatorGrid l →
        f.equivFun (q x) ∈ realDenominatorGrid m) ∧
      (∀ y : κ → ℝ, y ∈ realDenominatorGrid l →
        e.equivFun (rationalCoordinateSection e S y) ∈ realDenominatorGrid m) ∧
      (∀ y : κ → ℝ, q (rationalCoordinateSection e S y) = f.equivFun.symm y) ∧
      ∀ (scale : δ → ℝ), (∀ d, 0 < scale d) → ∀ M : ℝ, 0 ≤ M →
        (∀ x : V, (∀ j, |e.equivFun x j| ≤ M / scale (c j)) →
          ∀ i, |f.equivFun (q x) i| ≤ Real.exp ((p + 2) ^ (a + 4)) * M / scale (r i)) ∧
        (∀ y : κ → ℝ, (∀ j, |y j| ≤ M / scale (r j)) →
          ∀ i, |e.equivFun (rationalCoordinateSection e S y) i| ≤
            Real.exp ((p + 2) ^ (a + 4)) * M / scale (c i)) := by
  let m := matrixDenominator D * matrixDenominator S * l
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (matrixDenominator_pos D) (matrixDenominator_pos S)) hl
  have hmD : matrixDenominator D * l ∣ m := ⟨matrixDenominator S, by dsimp [m]; ring⟩
  have hmS : matrixDenominator S * l ∣ m := ⟨matrixDenominator D, by dsimp [m]; ring⟩
  refine ⟨m, hm, matrix_pair_denominator_le_exp_power D S l hp a ha hι hκ
    (fun i j => (hDh i j).2) (fun i j => (hSh i j).2) hlp,
    ⟨matrixDenominator D * matrixDenominator S, by dsimp [m]; ring⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact realDenominatorGrid_subset_of_dvd (Nat.mul_pos (matrixDenominator_pos D) hl) hmD
      (rational_coordinate_map_grid e f q D hD l x hx)
  · intro y hy
    exact realDenominatorGrid_subset_of_dvd (Nat.mul_pos (matrixDenominator_pos S) hl) hmS
      (rationalCoordinateSection_grid e S l y hy)
  · exact rationalCoordinateSection_rightInverse e S f q D hD hDS
  · intro scale hscale M hM
    have hbudget : Real.exp ((p + 2) ^ (a + 2)) ≤ Real.exp ((p + 2) ^ (a + 4)) :=
      Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by omega))
    constructor
    · intro x hx i
      have h := rational_coordinate_map_weighted_exp e f q D hD c r hDb hp hι a ha
        (fun i j => (hDh i j).1) scale hscale hM x hx i
      exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hM) (hscale _).le)
    · intro y hy i
      have h := rationalCoordinateSection_weighted e S c r hSb hp hκ a ha
        (fun i j => (hSh i j).1) scale hscale hM y hy i
      exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hM) (hscale _).le)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem linearMap_coordinate_norm_le {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis ι ℝ V) (f : Basis κ ℝ W) (q : V →ₗ[ℝ] W) (A : ℝ≥0)
    (hentries : ∀ i j, |f.repr (q (e j)) i| ≤ A) (x : V) :
    ‖f.equivFun (q x)‖ ≤ (Fintype.card ι : ℝ) * A * ‖e.equivFun x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h := abs_linearMap_le_basis_bound e ((f.coord i).comp q) A (hentries i) x
  simpa only [LinearMap.comp_apply, Basis.coord_apply, Basis.equivFun_apply, Real.norm_eq_abs] using h

theorem linearMap_coordinate_dist_le {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis ι ℝ V) (f : Basis κ ℝ W) (q : V →ₗ[ℝ] W) (A : ℝ≥0)
    (hentries : ∀ i j, |f.repr (q (e j)) i| ≤ A) (x y : V) :
    dist (f.equivFun (q x)) (f.equivFun (q y)) ≤
      (Fintype.card ι : ℝ) * A * dist (e.equivFun x) (e.equivFun y) := by
  simpa only [map_sub, ← dist_eq_norm] using linearMap_coordinate_norm_le e f q A hentries (x - y)

theorem scalarExtension_coordinate_norm_le {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : Basis ι ℚ V) (f : Basis κ ℚ W) (q : V →ₗ[ℚ] W) {p : ℝ}
    (hd : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ i j, rationalLogHeight (f.repr (q (e j)) i) ≤ p) (x : ℝ ⊗[ℚ] V) :
    ‖(f.baseChange ℝ).equivFun (q.baseChange ℝ x)‖ ≤
      Real.exp (2 * p) * ‖(e.baseChange ℝ).equivFun x‖ := by
  have h := linearMap_coordinate_norm_le (e.baseChange ℝ) (f.baseChange ℝ) (q.baseChange ℝ)
    ⟨Real.exp p, Real.exp_nonneg p⟩ (fun i j => by
      rw [scalarExtension_basis_coordinates]
      exact (rational_abs_real_le_numerator _).trans ((rationalLogHeight_le_iff _ _).mp (hentries i j)).1) x
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    (Fintype.card ι : ℝ) * Real.exp p ≤ Real.exp p * Real.exp p :=
      mul_le_mul_of_nonneg_right (hd.trans (by linarith [Real.add_one_le_exp p])) (Real.exp_nonneg _)
    _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring

theorem scalarExtension_coordinate_dist_le {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : Basis ι ℚ V) (f : Basis κ ℚ W) (q : V →ₗ[ℚ] W) {p : ℝ}
    (hd : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ i j, rationalLogHeight (f.repr (q (e j)) i) ≤ p) (x y : ℝ ⊗[ℚ] V) :
    dist ((f.baseChange ℝ).equivFun (q.baseChange ℝ x))
      ((f.baseChange ℝ).equivFun (q.baseChange ℝ y)) ≤
      Real.exp (2 * p) * dist ((e.baseChange ℝ).equivFun x) ((e.baseChange ℝ).equivFun y) := by
  simpa only [map_sub, ← dist_eq_norm] using scalarExtension_coordinate_norm_le e f q hd hentries (x - y)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {ι κ L M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

theorem realified_linear_coordinate_matrix (b : Basis ι ℚ L) (c : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) :
    LinearMap.toMatrix (b.baseChange ℝ) (c.baseChange ℝ) (φ.baseChange ℝ) =
      (LinearMap.toMatrix b c φ).map (Rat.castHom ℝ) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply,
    scalarExtension_basis_coordinates, Rat.coe_castHom]

theorem realified_linear_coordinate_norm (b : Basis ι ℚ L) (c : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) {H : ℕ}
    (hφ : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ i j) H)
    (x : ℝ ⊗[ℚ] L) :
    ‖(c.baseChange ℝ).equivFun (φ.baseChange ℝ x)‖ ≤
      ((Fintype.card ι : ℝ) + 1) * (H + 1) * ‖(b.baseChange ℝ).equivFun x‖ := by
  rw [rational_coordinate_map (b.baseChange ℝ) (c.baseChange ℝ) (φ.baseChange ℝ)
    (LinearMap.toMatrix b c φ) (realified_linear_coordinate_matrix b c φ)]
  exact norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hφ i j).abs_real_le) _

theorem realified_linear_coordinate_grid (b : Basis ι ℚ L) (c : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) (l : ℕ) (x : ℝ ⊗[ℚ] L)
    (hx : (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    (c.baseChange ℝ).equivFun (φ.baseChange ℝ x) ∈
      realDenominatorGrid (matrixDenominator (LinearMap.toMatrix b c φ) * l) := by
  exact rational_coordinate_map_grid (b.baseChange ℝ) (c.baseChange ℝ) (φ.baseChange ℝ)
    (LinearMap.toMatrix b c φ) (realified_linear_coordinate_matrix b c φ) l x hx

theorem realified_section_correction_coordinate_norm [DecidableEq κ]
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    {H K : ℕ}
    (hφ : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ i j) H)
    (hS : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) K)
    (x : ℝ ⊗[ℚ] L) (y : ℝ ⊗[ℚ] M) :
    ‖(b.baseChange ℝ).equivFun (x - S.baseChange ℝ (φ.baseChange ℝ x - y))‖ ≤
      ‖(b.baseChange ℝ).equivFun x‖ +
        (((Fintype.card κ : ℝ) + 1) * (K + 1)) *
          ((((Fintype.card ι : ℝ) + 1) * (H + 1)) *
            ‖(b.baseChange ℝ).equivFun x‖ + ‖(c.baseChange ℝ).equivFun y‖) := by
  have hp := realified_linear_coordinate_norm b c φ hφ x
  have hs := realified_linear_coordinate_norm c b S hS (φ.baseChange ℝ x - y)
  have ht := norm_sub_le ((c.baseChange ℝ).equivFun (φ.baseChange ℝ x))
    ((c.baseChange ℝ).equivFun y)
  have hc := norm_sub_le ((b.baseChange ℝ).equivFun x)
    ((b.baseChange ℝ).equivFun (S.baseChange ℝ (φ.baseChange ℝ x - y)))
  rw [← map_sub] at ht hc
  have hdiff := ht.trans (add_le_add hp (le_refl ‖(c.baseChange ℝ).equivFun y‖))
  have hcorrect := hs.trans (mul_le_mul_of_nonneg_left hdiff
    (by positivity : 0 ≤ ((Fintype.card κ : ℝ) + 1) * (K + 1)))
  exact hc.trans (add_le_add (le_refl ‖(b.baseChange ℝ).equivFun x‖) hcorrect)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {L μ κ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype κ] {E : Submodule ℚ L}

theorem exists_bracketLiftMatrix_leftInverse [DecidableEq κ] (b : Basis μ ℚ L) (e : Basis κ ℚ E)
    {H : ℕ} (hH : 1 ≤ H) (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) H) :
    ∃ Q : Matrix κ μ ℚ, Q * bracketLiftMatrix b e = 1 ∧
      ∀ i j, RationalHeightLE (Q i j) (rationalSolveHeight (Fintype.card κ) H) := by
  classical
  let f : E →ₗ[ℚ] (μ → ℚ) := b.equivFun.toLinearMap.comp E.subtype
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (b.equivFun.injective h)
  have hli : LinearIndependent ℚ (bracketLiftMatrix b e).col :=
    e.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  exact exists_bounded_rational_left_inverse (bracketLiftMatrix b e) hli hH he

noncomputable def realSubspaceCoordinateMap (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ) :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] (κ → ℝ) :=
  (Matrix.mulVecLin (fun i j => (Q i j : ℝ))).comp (b.baseChange ℝ).equivFun.toLinearMap

omit [Fintype κ] in
@[simp] theorem realSubspaceCoordinateMap_apply (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    (x : ℝ ⊗[ℚ] L) :
    realSubspaceCoordinateMap b Q x =
      (fun i j => (Q i j : ℝ)) *ᵥ (b.baseChange ℝ).equivFun x := rfl

theorem realSubspaceCoordinateMap_lift [DecidableEq κ] (b : Basis μ ℚ L) (e : Basis κ ℚ E)
    (Q : Matrix κ μ ℚ) (hQ : Q * bracketLiftMatrix b e = 1) (x : κ → ℝ) :
    realSubspaceCoordinateMap b Q (bracketSystemLift e x) = x := by
  classical
  rw [realSubspaceCoordinateMap_apply, bracketSystemLift_coordinates]
  change Q.map (Rat.castHom ℝ) *ᵥ ((bracketLiftMatrix b e).map (Rat.castHom ℝ) *ᵥ x) = x
  rw [Matrix.mulVec_mulVec, real_matrix_right_inverse Q (bracketLiftMatrix b e) hQ,
    Matrix.one_mulVec]

theorem lift_realSubspaceCoordinateMap [DecidableEq κ] (b : Basis μ ℚ L) (e : Basis κ ℚ E)
    (Q : Matrix κ μ ℚ) (hQ : Q * bracketLiftMatrix b e = 1)
    (x : ℝ ⊗[ℚ] L) (hx : x ∈ E.baseChange ℝ) :
    bracketSystemLift e (realSubspaceCoordinateMap b Q x) = x := by
  obtain ⟨v, rfl⟩ := exists_subspace_basis_coordinates e x hx
  rw [realSubspaceCoordinateMap_lift b e Q hQ]

theorem realSubspaceCoordinateMap_norm (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    {H : ℕ} (hQ : ∀ i j, RationalHeightLE (Q i j) H) (x : ℝ ⊗[ℚ] L) :
    ‖realSubspaceCoordinateMap b Q x‖ ≤
      ((Fintype.card μ : ℝ) + 1) * (H + 1) * ‖(b.baseChange ℝ).equivFun x‖ := by
  rw [realSubspaceCoordinateMap_apply]
  exact norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hQ i j).abs_real_le) _

theorem realSubspaceCoordinateMap_grid (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    (l : ℕ) (x : ℝ ⊗[ℚ] L) (hx : (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    realSubspaceCoordinateMap b Q x ∈ realDenominatorGrid (matrixDenominator Q * l) := by
  rw [realSubspaceCoordinateMap_apply]
  exact real_matrix_denominator_grid Q l _ hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FormalPolynomialCorrectionStep
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

namespace VectorPolynomial

theorem pderiv_map {σ V W : Type*} [LieRing V] [LieAlgebra ℚ V]
    [LieRing W] [LieAlgebra ℚ W] (i : σ) (f : V →ₗ[ℚ] W) (P : VectorPolynomial σ ℚ V) :
    (MvPolynomial.pderiv i).toLinearMap.rTensor W (map f P) =
      map f ((MvPolynomial.pderiv i).toLinearMap.rTensor V P) := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  simp only [coefficients_pderiv, coefficients_map, map_smul]

theorem pderiv_mem_submodule {σ V : Type*} [LieRing V] [LieAlgebra ℚ V]
    (W : Submodule ℚ V) (P : VectorPolynomial σ ℚ V)
    (hP : ∀ α, coefficients P α ∈ W) (i : σ) (α : σ →₀ ℕ) :
    coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor V P) α ∈ W := by
  rw [coefficients_pderiv]
  exact W.smul_mem _ (hP _)

end VectorPolynomial

theorem basisGradeProjection_other {R L ι : Type*} [Field R] [AddCommGroup L] [Module R L]
    (b : Basis ι R L) (w : ι → ℕ) {i j : ℕ} (hij : i ≠ j) (x : L) :
    basisGradeProjection b w i (basisGradeProjection b w j x) = 0 := by
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  simp only [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
  by_cases hi : w k = i
  · rw [ite_eq_left hi, ite_eq_right (fun hj => hij (hi.symm.trans hj))]
  · rw [ite_eq_right hi]

namespace NilpotentLieFiltration

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem real_sub_horizontal_mem_of_lower_grades (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    {j : ℕ} (hj : 2 ≤ j) (x : ℝ ⊗[ℚ] L)
    (hlower : ∀ d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d x ∈ V) :
    x - basisGradeProjection (b.baseChange ℝ) w 1 x ∈ V ⊔ (F.realLayer j).toSubmodule := by
  classical
  have hzero : basisGradeProjection (b.baseChange ℝ) w 0 x = 0 :=
    F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers 0 x
      (by rw [show 0 + 1 = 1 from rfl, F.realification.one_eq_top]; trivial)
  have hlow : basisBelowProjection (b.baseChange ℝ) w j x -
      basisGradeProjection (b.baseChange ℝ) w 1 x ∈ V := by
    rw [basisBelowProjection_eq_sum_grades,
      ← Finset.sum_erase_add (Finset.range j) (fun d => basisGradeProjection (b.baseChange ℝ) w d x)
        (by simp only [Finset.mem_range]; omega : 1 ∈ Finset.range j), add_sub_cancel_right]
    apply V.sum_mem
    intro d hd
    obtain ⟨hd1, hdj⟩ := Finset.mem_erase.mp hd
    by_cases hd0 : d = 0
    · subst d
      rw [hzero]
      exact V.zero_mem
    · exact hlower d (by omega) (Finset.mem_range.mp hdj)
  have hhigh := F.sub_realGradeTruncation_mem b w hlayers j x
  have h := (V ⊔ (F.realLayer j).toSubmodule).add_mem
    (Submodule.mem_sup_right hhigh) (Submodule.mem_sup_left hlow)
  convert h using 1
  abel

include hlayers in
theorem real_polynomial_derivative_lower_layers (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    {j : ℕ} (hj : 2 ≤ j) (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d (coefficients P α) ∈ V)
    (i : σ) (t : σ → ℝ) :
    let D := eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P)
    D - basisGradeProjection (b.baseChange ℝ) w 1 D ∈ V ⊔ (F.realLayer j).toSubmodule ∧
      basisGradeProjection (b.baseChange ℝ) w 1 D ∈ K := by
  intro D
  let π := basisGradeProjection (b.baseChange ℝ) w 1
  let q := LinearMap.id - π
  let W := V ⊔ (F.realLayer j).toSubmodule
  have hq : ∀ α, coefficients (map (q.restrictScalars ℚ) P) α ∈ W := by
    intro α
    rw [coefficients_map]
    exact F.real_sub_horizontal_mem_of_lower_grades b w hlayers V hj _ (hlower α)
  have hπ : ∀ α, coefficients (map (π.restrictScalars ℚ) P) α ∈ K := by
    intro α
    rw [coefficients_map]
    exact hK α
  have hDq := (eval₂_mem_iff_coefficients W
    ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) (map (q.restrictScalars ℚ) P))).mpr
      (pderiv_mem_submodule (W.restrictScalars ℚ) _ hq i) t
  have hDπ := (eval₂_mem_iff_coefficients K
    ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) (map (π.restrictScalars ℚ) P))).mpr
      (pderiv_mem_submodule (K.restrictScalars ℚ) _ hπ i) t
  rw [pderiv_map, eval₂_map] at hDq hDπ
  exact ⟨hDq, hDπ⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem real_current_layer_polynomial_derivative_equation (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) {j : ℕ} (hj : 2 ≤ j)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hU : ∀ t : σ → ℝ, eval₂ t P ∈ U)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P α) ∈ V)
    (hbracket : ∀ (t : σ → ℝ) k, k ∈ K →
      ⁅eval₂ t P, k⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (extra : σ → (σ → ℝ) → ℝ ⊗[ℚ] L)
    (z : σ → (σ → ℝ) → DualGroup F.realification.lowerCentralSeries_eq_bot)
    (hbase : ∀ i t, dualBaseLinear (z i t).coord = eval₂ t P)
    (htangent : ∀ i t, dualTangentLinear (z i t).coord =
      eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P))
    (hextra : ∀ i t, extra i t - basisGradeProjection (b.baseChange ℝ) w 1
      (eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P)) ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hsystem : ∀ i t, dualLogDerivative (z i t) = eval₂ t (small i) +
      dualAdjoint (dualBaseHom (z i t)) (eval₂ t (rational i)) + extra i t) :
    ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
          (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P) -
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i) -
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α ∈ V := by
  have hW (d : ℕ) (x : ℝ ⊗[ℚ] L) :
      x ∈ V.restrictScalars ℚ ⊔ F.realification.layer d ↔
        x ∈ V ⊔ (F.realLayer d).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer d).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  intro i
  apply (eval₂_mem_iff_coefficients V _).mp
  intro t
  let D := eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P)
  let k := basisGradeProjection (b.baseChange ℝ) w 1 D
  have hlow := F.real_polynomial_derivative_lower_layers b w hlayers V K hj P hK hlower i t
  have hzU : dualBaseLinear (z i t).coord ∈ U := by rw [hbase]; exact hU t
  have hzlow : dualTangentLinear (z i t).coord - k ∈ V.restrictScalars ℚ ⊔ F.realification.layer j := by
    rw [htangent]
    exact (hW j _).mpr hlow.1
  have hzbracket : ⁅dualBaseLinear (z i t).coord, k⁆ ∈
      V.restrictScalars ℚ ⊔ F.realification.layer (j + 1) := by
    rw [hbase]
    exact (hW (j + 1) _).mpr (hbracket t k hlow.2)
  have hr : eval₂ t (rational i) ∈ V.restrictScalars ℚ ⊔ F.realification.layer j :=
    (hW j _).mpr ((eval₂_mem_iff_coefficients _ _).mpr (hrational i) t)
  have he := (hW (j + 1) _).mpr (hextra i t)
  have hcurrent := F.realification.current_layer_derivative_system hs U (V.restrictScalars ℚ)
    hUV j (z i t) hzU k (eval₂ t (small i)) (eval₂ t (rational i)) (extra i t)
    hzlow hzbracket hr he (hsystem i t)
  have hproj := F.realGradeProjection_mem_of_mem_sup_next b w hlayers V hV j _
    ((hW (j + 1) _).mp hcurrent)
  have hkzero : basisGradeProjection (b.baseChange ℝ) w j k = 0 :=
    basisGradeProjection_other (b.baseChange ℝ) w (by omega : j ≠ 1) D
  rw [htangent, map_sub, map_sub, map_add, hkzero, sub_zero] at hproj
  simp only [map_sub, pderiv_map, eval₂_map]
  convert hproj using 1
  change _ = (basisGradeProjection (b.baseChange ℝ) w j D -
    (basisGradeProjection (b.baseChange ℝ) w j (eval₂ t (small i)) +
      basisGradeProjection (b.baseChange ℝ) w j (eval₂ t (rational i))))
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem coefficientSubmodule_invariant (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (P Q : VectorPolynomial σ ℚ L)
    (hP : P ∈ coefficientLieSubalgebra U) (hQ : Q ∈ coefficientSubmodule V) :
    ⁅P, Q⁆ ∈ coefficientSubmodule V := by
  classical
  rw [← sum_monomial_coefficients P, ← sum_monomial_coefficients Q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients P).support (coefficients Q).support
    (fun α => monomial (R := ℚ) α (coefficients P α))
    (fun β => monomial (R := ℚ) β (coefficients Q β))]
  apply (coefficientSubmodule V).sum_mem
  intro α _
  apply (coefficientSubmodule V).sum_mem
  intro β _
  rw [lie_monomial]
  exact monomial_mem_coefficientSubmodule V _ (hUV _ (hP α) _ (hQ β))

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem formalLogDerivative_mem_coefficientSubmodule
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (i : σ) (P : PolynomialGroup σ hnil)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hPV : ∀ α, coefficients P.coord α ∈ V) :
    ∀ α, coefficients (formalLogDerivative i P) α ∈ V :=
  formalLogDerivative_mem_of_invariant (coefficientLieSubalgebra U) (coefficientSubmodule V)
    (fun A hA B hB => coefficientSubmodule_invariant U V hUV A B hA hB)
    i P hPU (pderiv_mem_submodule V P.coord hPV i)

theorem dualAdjoint_mem_coefficientSubmodule
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (P : PolynomialGroup σ hnil) (Q : VectorPolynomial σ ℚ L)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hQV : ∀ α, coefficients Q α ∈ V) :
    ∀ α, coefficients (dualAdjoint P Q) α ∈ V :=
  dualAdjoint_mem_of_invariant (coefficientLieSubalgebra U) (coefficientSubmodule V)
    (fun A hA B hB => coefficientSubmodule_invariant U V hUV A B hA hB) P hPU Q hQV

theorem polynomial_derivative_removal_preserves_coefficients
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (i : σ) (A B : PolynomialGroup σ hnil) (small rational : VectorPolynomial σ ℚ L)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hAV : ∀ α, coefficients A.coord α ∈ V) (hBV : ∀ α, coefficients B.coord α ∈ V)
    (hsmall : ∀ α, coefficients small α ∈ V)
    (hrational : ∀ α, coefficients rational α ∈ V) :
    (∀ α, coefficients (dualAdjoint A⁻¹ (small - formalLogDerivative i A)) α ∈ V) ∧
      ∀ α, coefficients (dualAdjoint B rational - formalLogDerivative i B) α ∈ V := by
  have hYA := formalLogDerivative_mem_coefficientSubmodule U V hUV i A hAU hAV
  have hYB := formalLogDerivative_mem_coefficientSubmodule U V hUV i B hBU hBV
  have hAinv : ∀ α, coefficients A⁻¹.coord α ∈ U := by
    intro α
    change coefficients (-A.coord) α ∈ U
    rw [map_neg, Finsupp.neg_apply]
    exact U.neg_mem (hAU α)
  constructor
  · exact dualAdjoint_mem_coefficientSubmodule U V hUV A⁻¹ _ hAinv
      ((coefficientSubmodule V).sub_mem hsmall hYA)
  · exact (coefficientSubmodule V).sub_mem
      (dualAdjoint_mem_coefficientSubmodule U V hUV B rational hBU hrational) hYB

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L]

noncomputable def gradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ) (v : σ → ℕ) :
    Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {P | ∀ α,
    (basisGradeProjection b w (Finsupp.weight v α)).restrictScalars ℚ (coefficients P α) = coefficients P α}
  zero_mem' := by intro α; simp only [map_zero, Finsupp.zero_apply]
  add_mem' := by
    intro P Q hP hQ α
    simp only [map_add, Finsupp.add_apply, hP α, hQ α]
  smul_mem' := by
    intro a P hP α
    simp only [map_smul, Finsupp.smul_apply, hP α]

theorem monomial_mem_gradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ) (v : σ → ℕ)
    (α : σ →₀ ℕ) (x : L) (hx : basisGradeProjection b w (Finsupp.weight v α) x = x) :
    monomial (R := ℚ) α x ∈ gradedPolynomialSubmodule b w v := by
  intro β
  rw [coefficients_monomial]
  by_cases h : α = β
  · subst β
    simpa only [Finsupp.single_eq_same, LinearMap.restrictScalars_apply] using hx
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero]

noncomputable def gradedPolynomialSubalgebra (b : Basis ι ℝ L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) (v : σ → ℕ) : LieSubalgebra ℚ (VectorPolynomial σ ℚ L) :=
  { gradedPolynomialSubmodule b w v with
    lie_mem' := by
      intro P Q hP hQ
      classical
      rw [← sum_monomial_coefficients P, ← sum_monomial_coefficients Q]
      simp only [Finsupp.sum]
      rw [sum_lie_sum (coefficients P).support (coefficients Q).support
        (fun α => monomial (R := ℚ) α (coefficients P α))
        (fun β => monomial (R := ℚ) β (coefficients Q β))]
      apply (gradedPolynomialSubmodule b w v).sum_mem
      intro α _
      apply (gradedPolynomialSubmodule b w v).sum_mem
      intro β _
      rw [lie_monomial]
      apply monomial_mem_gradedPolynomialSubmodule
      rw [map_add]
      exact hb.projection_lie b w (hP α) (hQ β) }

theorem homogeneous_mem_gradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ) (v : σ → ℕ)
    (j : ℕ) (P : VectorPolynomial σ ℚ L)
    (hhom : ∀ α, Finsupp.weight v α ≠ j → coefficients P α = 0)
    (hgrade : ∀ α, basisGradeProjection b w j (coefficients P α) = coefficients P α) :
    P ∈ gradedPolynomialSubmodule b w v := by
  intro α
  by_cases hα : Finsupp.weight v α = j
  · simpa only [hα, LinearMap.restrictScalars_apply] using hgrade α
  · rw [hhom α hα, map_zero]

theorem gradedPolynomialSubmodule_projection_homogeneous (b : Basis ι ℝ L) (w : ι → ℕ)
    (v : σ → ℕ) (P : VectorPolynomial σ ℚ L) (hP : P ∈ gradedPolynomialSubmodule b w v)
    (j : ℕ) (α : σ →₀ ℕ) (hα : Finsupp.weight v α ≠ j) :
    coefficients (map ((basisGradeProjection b w j).restrictScalars ℚ) P) α = 0 := by
  rw [coefficients_map]
  change basisGradeProjection b w j (coefficients P α) = 0
  have he : basisGradeProjection b w (Finsupp.weight v α) (coefficients P α) = coefficients P α := hP α
  rw [← he]
  exact basisGradeProjection_other b w (Ne.symm hα) _

theorem bchRemove_mem_gradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) (v : σ → ℕ) (s : ℕ)
    (A P B : VectorPolynomial σ ℚ L)
    (hA : A ∈ gradedPolynomialSubmodule b w v) (hP : P ∈ gradedPolynomialSubmodule b w v)
    (hB : B ∈ gradedPolynomialSubmodule b w v) :
    bchRemove s A P B ∈ gradedPolynomialSubmodule b w v := by
  let U := gradedPolynomialSubalgebra b w hb v
  exact lieBCH_mem U s (lieBCH_mem U s (U.neg_mem hA) hP) (U.neg_mem hB)

namespace NilpotentLieFiltration

theorem realGradedSymbolPolynomial_mem_gradedPolynomialSubmodule
    {M κ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration M s) (b : Basis κ ℚ M) (w : κ → ℕ)
    (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (v : σ → ℕ) (x : F.RealPolynomialSymbol v) :
    F.realGradedSymbolPolynomial b w hF v x ∈
      gradedPolynomialSubmodule ((F.associatedGradedBasis b w hF).baseChange ℝ) w v := by
  intro α
  change basisGradeProjection ((F.associatedGradedBasis b w hF).baseChange ℝ) w
    (Finsupp.weight v α) (coefficients (F.realGradedSymbolPolynomial b w hF v x) α) = _
  apply ((F.associatedGradedBasis b w hF).baseChange ℝ).repr.injective
  apply Finsupp.ext
  intro i
  rw [basisGradeProjection_repr]
  by_cases hi : w i = Finsupp.weight v α
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    exact (F.realGradedSymbolPolynomial_coordinate_of_ne b w hF v x α i (Ne.symm hi)).symm

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem coefficientSubmodule_sup (V W : Submodule ℚ L) :
    coefficientSubmodule (σ := σ) (V ⊔ W) = coefficientSubmodule V ⊔ coefficientSubmodule W := by
  classical
  apply le_antisymm
  · intro P hP
    rw [← sum_monomial_coefficients P]
    change ∑ α ∈ (coefficients P).support, monomial α (coefficients P α) ∈ _
    apply Submodule.sum_mem
    intro α _
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp (hP α)
    rw [← he]
    have hmono : monomial (R := ℚ) α (v + w) = monomial α v + monomial α w :=
      TensorProduct.tmul_add _ _ _
    rw [hmono]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (monomial_mem_coefficientSubmodule V α hv))
      (Submodule.mem_sup_right (monomial_mem_coefficientSubmodule W α hw))
  · apply sup_le
    · intro P hP α
      exact Submodule.mem_sup_left (hP α)
    · intro P hP α
      exact Submodule.mem_sup_right (hP α)

theorem coefficients_lie_constant (P : VectorPolynomial σ ℚ L) (x : L) (α : σ →₀ ℕ) :
    coefficients ⁅P, monomial (R := ℚ) 0 x⁆ α = ⁅coefficients P α, x⁆ := by
  induction P using TensorProduct.inductionOn with
  | tmul q y =>
    simp only [monomial, LieAlgebra.ExtendScalars.bracket_tmul,
      MvPolynomial.monomial_zero', MvPolynomial.C_1, mul_one,
      coefficients_tmul, coefficients_tmul, smul_lie]
  | add P Q hP hQ =>
    rw [LieRing.add_lie P Q, map_add, Finsupp.add_apply, hP, hQ,
      map_add, Finsupp.add_apply, LieRing.add_lie]

theorem polynomialLayer_eq_coefficientSubmodule {s : ℕ} (F : NilpotentLieFiltration L s) (j : ℕ) :
    (F.polynomialFiltration (σ := σ)).layer j = coefficientSubmodule (F.layer j) := by
  ext P
  rfl

theorem mem_coefficient_sup_polynomialLayer {s : ℕ} (F : NilpotentLieFiltration L s)
    (V : Submodule ℚ L) (j : ℕ) (P : VectorPolynomial σ ℚ L) :
    P ∈ coefficientSubmodule V ⊔ F.polynomialFiltration.layer j ↔
      ∀ α, coefficients P α ∈ V ⊔ F.layer j := by
  rw [polynomialLayer_eq_coefficientSubmodule, ← coefficientSubmodule_sup]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

section RealBasis

variable {L ι σ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)
  (b : Basis ι ℝ L) (ω : ι → ℕ) (v : σ → ℕ)

theorem polynomialOrbit_log_mul_mem_graded (hb : BasisHomogeneousBrackets b ω)
    (p q : F.PolynomialOrbit v)
    (hp : p.log ∈ gradedPolynomialSubmodule b ω v)
    (hq : q.log ∈ gradedPolynomialSubmodule b ω v) :
    (p * q).log ∈ gradedPolynomialSubmodule b ω v :=
  lieBCH_mem (gradedPolynomialSubalgebra b ω hb v) s hp hq

theorem polynomialOrbit_log_inv_mem_graded (p : F.PolynomialOrbit v)
    (hp : p.log ∈ gradedPolynomialSubmodule b ω v) :
    p⁻¹.log ∈ gradedPolynomialSubmodule b ω v :=
  (gradedPolynomialSubmodule b ω v).neg_mem hp

theorem polynomialOrbit_log_one_mem_graded :
    (1 : F.PolynomialOrbit v).log ∈ gradedPolynomialSubmodule b ω v :=
  (gradedPolynomialSubmodule b ω v).zero_mem

theorem polynomialOrbit_log_list_prod_mem_graded (hb : BasisHomogeneousBrackets b ω)
    (ps : List (F.PolynomialOrbit v))
    (hps : ∀ p ∈ ps, p.log ∈ gradedPolynomialSubmodule b ω v) :
    ps.prod.log ∈ gradedPolynomialSubmodule b ω v := by
  induction ps with
  | nil => exact F.polynomialOrbit_log_one_mem_graded b ω v
  | cons p ps ih =>
    exact F.polynomialOrbit_log_mul_mem_graded b ω v hb p ps.prod
      (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem p hq))

end RealBasis

section RationalBasis

variable {L ι σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ) (v : σ → ℕ)

theorem realPolynomialOrbit_log_mul_mem_graded (hb : BasisHomogeneousBrackets b ω)
    (p q : F.realification.PolynomialOrbit v)
    (hp : p.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v)
    (hq : q.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v) :
    (p * q).log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v :=
  F.realification.polynomialOrbit_log_mul_mem_graded (b.baseChange ℝ) ω v
    (hb.baseChange b ω) p q hp hq

theorem realPolynomialOrbit_log_inv_mem_graded (p : F.realification.PolynomialOrbit v)
    (hp : p.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v) :
    p⁻¹.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v :=
  F.realification.polynomialOrbit_log_inv_mem_graded (b.baseChange ℝ) ω v p hp

theorem realPolynomialOrbit_log_one_mem_graded :
    (1 : F.realification.PolynomialOrbit v).log ∈
      gradedPolynomialSubmodule (b.baseChange ℝ) ω v :=
  F.realification.polynomialOrbit_log_one_mem_graded (b.baseChange ℝ) ω v

theorem realPolynomialOrbit_log_list_prod_mem_graded (hb : BasisHomogeneousBrackets b ω)
    (ps : List (F.realification.PolynomialOrbit v))
    (hps : ∀ p ∈ ps, p.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v) :
    ps.prod.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v :=
  F.realification.polynomialOrbit_log_list_prod_mem_graded (b.baseChange ℝ) ω v
    (hb.baseChange b ω) ps hps

end RationalBasis

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L]

noncomputable def shiftedGradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (v : σ → ℕ) (r : ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {P | ∀ α,
    (basisGradeProjection b w (Finsupp.weight v α + r)).restrictScalars ℚ
      (coefficients P α) = coefficients P α}
  zero_mem' := by intro α; simp only [map_zero, Finsupp.zero_apply]
  add_mem' := by
    intro P Q hP hQ α
    simp only [map_add, Finsupp.add_apply, hP α, hQ α]
  smul_mem' := by
    intro a P hP α
    simp only [map_smul, Finsupp.smul_apply, hP α]

theorem monomial_mem_shiftedGradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (v : σ → ℕ) (r : ℕ) (α : σ →₀ ℕ) (x : L)
    (hx : basisGradeProjection b w (Finsupp.weight v α + r) x = x) :
    monomial (R := ℚ) α x ∈ shiftedGradedPolynomialSubmodule b w v r := by
  intro β
  rw [coefficients_monomial]
  by_cases h : α = β
  · subst β
    simpa only [Finsupp.single_eq_same, LinearMap.restrictScalars_apply] using hx
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero]

theorem shiftedGradedPolynomialSubmodule_invariant (b : Basis ι ℝ L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) (v : σ → ℕ) (r : ℕ)
    (P Q : VectorPolynomial σ ℚ L)
    (hP : P ∈ gradedPolynomialSubmodule b w v)
    (hQ : Q ∈ shiftedGradedPolynomialSubmodule b w v r) :
    ⁅P, Q⁆ ∈ shiftedGradedPolynomialSubmodule b w v r := by
  classical
  rw [← sum_monomial_coefficients P, ← sum_monomial_coefficients Q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients P).support (coefficients Q).support
    (fun α => monomial (R := ℚ) α (coefficients P α))
    (fun β => monomial (R := ℚ) β (coefficients Q β))]
  apply (shiftedGradedPolynomialSubmodule b w v r).sum_mem
  intro α _
  apply (shiftedGradedPolynomialSubmodule b w v r).sum_mem
  intro β _
  rw [lie_monomial]
  apply monomial_mem_shiftedGradedPolynomialSubmodule
  rw [map_add, Nat.add_assoc]
  exact hb.projection_lie b w (hP α) (hQ β)

theorem pderiv_mem_shiftedGradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (P : VectorPolynomial σ ℚ L)
    (hP : P ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1)) (i : σ) :
    (MvPolynomial.pderiv i).toLinearMap.rTensor L P ∈
      shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1 := by
  intro α
  rw [coefficients_pderiv, map_smul]
  have h := congrArg (fun x => (α i + 1 : ℚ) • x) (hP (α + Finsupp.single i 1))
  simpa only [map_add, Finsupp.weight_single, one_smul] using h

theorem shiftedGradedPolynomialSubmodule_projection_homogeneous (b : Basis ι ℝ L) (w : ι → ℕ)
    (v : σ → ℕ) (r : ℕ) (P : VectorPolynomial σ ℚ L)
    (hP : P ∈ shiftedGradedPolynomialSubmodule b w v r)
    (j : ℕ) (α : σ →₀ ℕ) (hα : Finsupp.weight v α + r ≠ j) :
    coefficients (VectorPolynomial.map ((basisGradeProjection b w j).restrictScalars ℚ) P) α = 0 := by
  rw [coefficients_map]
  change basisGradeProjection b w j (coefficients P α) = 0
  have he : basisGradeProjection b w (Finsupp.weight v α + r) (coefficients P α) =
      coefficients P α := hP α
  rw [← he]
  exact basisGradeProjection_other b w (Ne.symm hα) _

theorem shifted_one_projection_homogeneous (b : Basis ι ℝ L) (w : ι → ℕ)
    (P : VectorPolynomial σ ℚ L)
    (hP : P ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1)
    {j : ℕ} (hj : 0 < j) (α : σ →₀ ℕ)
    (hα : Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1) :
    coefficients (VectorPolynomial.map ((basisGradeProjection b w j).restrictScalars ℚ) P) α = 0 := by
  apply shiftedGradedPolynomialSubmodule_projection_homogeneous b w (fun _ => 1) 1 P hP j α
  omega

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_mem_shiftedGradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) (v : σ → ℕ) (r : ℕ)
    (P : PolynomialGroup σ hnil) (Q : VectorPolynomial σ ℚ L)
    (hP : P.coord ∈ gradedPolynomialSubmodule b w v)
    (hQ : Q ∈ shiftedGradedPolynomialSubmodule b w v r) :
    dualAdjoint P Q ∈ shiftedGradedPolynomialSubmodule b w v r :=
  dualAdjoint_mem_of_invariant (gradedPolynomialSubalgebra b w hb v)
    (shiftedGradedPolynomialSubmodule b w v r)
    (fun A hA B hB => shiftedGradedPolynomialSubmodule_invariant b w hb v r A B hA hB)
    P hP Q hQ

theorem formalLogDerivative_mem_shiftedGradedPolynomialSubmodule (b : Basis ι ℝ L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) (i : σ) (P : PolynomialGroup σ hnil)
    (hP : P.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1)) :
    formalLogDerivative i P ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1 :=
  formalLogDerivative_mem_of_invariant (gradedPolynomialSubalgebra b w hb (fun _ : σ => 1))
    (shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1)
    (fun A hA B hB => shiftedGradedPolynomialSubmodule_invariant b w hb _ 1 A B hA hB)
    i P hP (pderiv_mem_shiftedGradedPolynomialSubmodule b w P.coord hP i)

theorem polynomial_derivative_removal_preserves_shifted_grading
    (b : Basis ι ℝ L) (w : ι → ℕ) (hb : BasisHomogeneousBrackets b w)
    (i : σ) (A B : PolynomialGroup σ hnil) (small rational : VectorPolynomial σ ℚ L)
    (hA : A.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1))
    (hB : B.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1))
    (hsmall : small ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1)
    (hrational : rational ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1) :
    dualAdjoint A⁻¹ (small - formalLogDerivative i A) ∈
        shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1 ∧
      dualAdjoint B rational - formalLogDerivative i B ∈
        shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1 := by
  let W := shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1
  have hYA := formalLogDerivative_mem_shiftedGradedPolynomialSubmodule b w hb i A hA
  have hYB := formalLogDerivative_mem_shiftedGradedPolynomialSubmodule b w hb i B hB
  constructor
  · exact dualAdjoint_mem_shiftedGradedPolynomialSubmodule b w hb _ 1 A⁻¹ _
      ((gradedPolynomialSubmodule b w _).neg_mem hA) (W.sub_mem hsmall hYA)
  · exact W.sub_mem
      (dualAdjoint_mem_shiftedGradedPolynomialSubmodule b w hb _ 1 B rational hB hrational) hYB

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem formal_polynomial_correction_step
    (b : Basis ι ℝ L) (w : ι → ℕ) (hb : BasisHomogeneousBrackets b w)
    (U : LieSubalgebra ℚ L) (W : Submodule ℚ L)
    (hUW : ∀ u ∈ U, ∀ v ∈ W, ⁅u, v⁆ ∈ W)
    (P A B : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (hsystem : PolynomialDerivativeSystem P small rational extra)
    (hPgraded : P.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1))
    (hAgraded : A.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1))
    (hBgraded : B.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1))
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hAW : ∀ α, coefficients A.coord α ∈ W)
    (hBW : ∀ α, coefficients B.coord α ∈ W)
    (hsmall : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1)
    (hrational : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1)
    (hsmallW : ∀ i α, coefficients (small i) α ∈ W)
    (hrationalW : ∀ i α, coefficients (rational i) α ∈ W)
    (hA0 : coefficients A.coord 0 = 0) (hB0 : coefficients B.coord 0 = 0) :
    let P' := A⁻¹ * P * B⁻¹
    let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
    let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
    let extra' := fun i => dualAdjoint A⁻¹ (extra i)
    P'.coord = bchRemove s A.coord P.coord B.coord ∧
      A * P' * B = P ∧
      coefficients P'.coord 0 = coefficients P.coord 0 ∧
      P'.coord ∈ gradedPolynomialSubmodule b w (fun _ : σ => 1) ∧
      (∀ α, coefficients P'.coord α ∈ U) ∧
      PolynomialDerivativeSystem P' small' rational' extra' ∧
      (∀ i, small' i ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1 ∧
        rational' i ∈ shiftedGradedPolynomialSubmodule b w (fun _ : σ => 1) 1) ∧
      (∀ i α, coefficients (small' i) α ∈ W ∧ coefficients (rational' i) α ∈ W) ∧
      ∀ j, 0 < j → ∀ i α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 →
        coefficients (VectorPolynomial.map ((basisGradeProjection b w j).restrictScalars ℚ) (small' i)) α = 0 ∧
        coefficients (VectorPolynomial.map ((basisGradeProjection b w j).restrictScalars ℚ) (rational' i)) α = 0 := by
  dsimp only
  have hshift (i : σ) := polynomial_derivative_removal_preserves_shifted_grading
    b w hb i A B (small i) (rational i) hAgraded hBgraded (hsmall i) (hrational i)
  have hcoeff (i : σ) := polynomial_derivative_removal_preserves_coefficients
    U W hUW i A B (small i) (rational i) hAU hBU hAW hBW (hsmallW i) (hrationalW i)
  refine ⟨rfl, ?_, bchRemove_constant hnil A.coord P.coord B.coord hA0 hB0,
    bchRemove_mem_gradedPolynomialSubmodule b w hb _ s A.coord P.coord B.coord
      hAgraded hPgraded hBgraded,
    bchRemove_coefficients_mem U s A.coord P.coord B.coord hAU hPU hBU,
    PolynomialDerivativeSystem.remove P A B small rational extra hsystem, hshift,
    (fun i α => ⟨(hcoeff i).1 α, (hcoeff i).2 α⟩), ?_⟩
  · group
  · intro j hj i α hα
    exact ⟨shifted_one_projection_homogeneous b w _ (hshift i).1 hj α hα,
      shifted_one_projection_homogeneous b w _ (hshift i).2 hj α hα⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RealAdaptedCoefficientGrid
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

def RealAdaptedCoefficientGrid (l : ℕ) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) : Prop :=
  (fun z : AdaptedBasisIndex w ω => ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr x z)
    ∈ realDenominatorGrid l

theorem realAdaptedCoefficientGrid_polynomial_iff (l : ℕ) (g : F.RealAdaptedPolynomialGroup w) :
    F.RealAdaptedCoefficientGrid b ω hF w l g.coord ↔
      F.PolynomialRationalGrid b w l (F.realAdaptedPolynomialGroupHom w g) :=
  (F.polynomialRationalGrid_groupHom_iff b w ω hF l g).symm

theorem realAdaptedCoefficientGrid_mono {l m : ℕ} (hl : 0 < l) (hlm : l ∣ m)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
    (hx : F.RealAdaptedCoefficientGrid b ω hF w l x) :
    F.RealAdaptedCoefficientGrid b ω hF w m x :=
  realDenominatorGrid_subset_of_dvd hl hlm hx

theorem realAdaptedDirectionalDerivative_grid [Fintype σ] (l : ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l x) (h : σ → ℤ) :
    F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l
      (F.realAdaptedDirectionalDerivative (fun i => (h i : ℚ)) x) := by
  classical
  have hfull := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) l
    (⟨x⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp hx
  obtain ⟨a, ha⟩ := hfull
  have hcoord (z : AdaptedBasisIndex (fun _ : σ => 1) ω) : ∃ n : ℤ, (n : ℝ) = (l : ℝ) *
      ((F.adaptedMonomialBasis b ω hF (fun _ => 1)).baseChange ℝ).repr
        (F.realAdaptedDirectionalDerivative (fun i => (h i : ℚ)) x) z := by
    rw [← F.realAdaptedPolynomialTensor_coordinates (fun _ => 1) b ω hF,
      F.realAdaptedDirectionalDerivative_polynomial]
    let f := ((b.baseChange ℝ).coord z.val.2).restrictScalars ℚ
    exact directionalDerivative_integral_coordinate f
      (F.realAdaptedPolynomialMap (fun _ => 1) x) l
      (fun β => ⟨a (β, z.val.2), congrFun ha (β, z.val.2)⟩) h z.val.1
  choose a ha using hcoord
  exact ⟨a, funext ha⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestAffineProjection
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

noncomputable def substitute (T : D.Niltest w) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) : D.Niltest v :=
  { T with orbit := D.filtration.realification.polynomialOrbitSubstitute f hf T.orbit }

theorem eval_substitute (T : D.Niltest w) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) (x : τ → ℤ) (y : σ → ℤ)
    (hxy : ∀ i, MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (f i) = (y i : ℚ)) :
    (T.substitute f hf).eval x = T.eval y := by
  exact congrArg (fun z : D.RealGroup => T.observable (QuotientGroup.mk z))
    (D.filtration.realification.polynomialOrbitSubstitute_eval f hf T.orbit x y hxy)

@[simp] theorem substitute_complexityLE (T : D.Niltest w) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) (p : ℝ) :
    (T.substitute f hf).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

noncomputable def affinePullback [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (A : σ → τ → ℤ) (b : σ → ℤ) : D.Niltest (fun _ : τ => 1) :=
  T.substitute (integerAffinePolynomial A b) (integerAffinePolynomial_support A b)

theorem eval_affinePullback [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (A : σ → τ → ℤ) (b : σ → ℤ) (x : τ → ℤ) :
    (T.affinePullback A b).eval x = T.eval (integerAffineMap A b x) :=
  T.eval_substitute (integerAffinePolynomial A b) (integerAffinePolynomial_support A b)
    x (integerAffineMap A b x) (integerAffinePolynomial_eval A b x)

@[simp] theorem affinePullback_complexityLE [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (A : σ → τ → ℤ) (b : σ → ℤ) (p : ℝ) :
    (T.affinePullback A b).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

noncomputable def linearPullbackHom [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (f : σ → ((τ → ℤ) →+ ℤ)) : D.Niltest (fun _ : τ => 1) := by
  classical
  exact T.affinePullback (fun i j => f i (Pi.single j 1)) 0

theorem eval_linearPullbackHom [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (f : σ → ((τ → ℤ) →+ ℤ)) (x : τ → ℤ) :
    (T.linearPullbackHom f).eval x = T.eval (fun i => f i x) := by
  classical
  change (T.affinePullback (fun i j => f i (Pi.single j 1)) 0).eval x = _
  rw [eval_affinePullback]
  congr 1
  funext i
  simpa only [integerAffineMap, Pi.zero_apply, zero_add] using (integerLinearForm_eq_sum (f i) x).symm

@[simp] theorem linearPullbackHom_complexityLE [Fintype τ] (T : D.Niltest (fun _ : σ => 1))
    (f : σ → ((τ → ℤ) →+ ℤ)) (p : ℝ) :
    (T.linearPullbackHom f).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def translate (T : D.Niltest w) (hw : ∀ i, 0 < w i) (h : σ → ℤ) : D.Niltest w :=
  { T with
    orbit := NilpotentLieFiltration.polynomialOrbitOfLog
      (VectorPolynomial.translate (fun i => (h i : ℚ)) T.orbit.log)
      (D.filtration.realification.adapted_translate w hw (fun i => (h i : ℚ)) T.orbit.adapted) }

@[simp] theorem eval_translate (T : D.Niltest w) (hw : ∀ i, 0 < w i) (h x : σ → ℤ) :
    (T.translate hw h).eval x = T.eval (x + h) := by
  apply congrArg T.observable
  apply congrArg QuotientGroup.mk
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.eval (fun i => (x i : ℚ))
      (VectorPolynomial.translate (fun i => (h i : ℚ)) T.orbit.log) =
    VectorPolynomial.eval (fun i => ((x + h) i : ℚ)) T.orbit.log
  rw [VectorPolynomial.eval_translate]
  simp only [Pi.add_apply, Int.cast_add]

@[simp] theorem translate_complexityLE (T : D.Niltest w) (hw : ∀ i, 0 < w i)
    (h : σ → ℤ) (p : ℝ) : (T.translate hw h).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {I L : Type*} [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra ℚ L] {s dim : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s dim}

theorem exists_nested_box_restriction (T : D.Niltest (fun _ : I => 1))
    (c b : I → ℤ) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (H K : I → ℕ) (hK : ∀ i, 0 < K i)
    (hsub : commonStrideBox b d K ⊆ commonStrideBox c m H) :
    ∃ U : D.Niltest (fun _ : I => 1),
      (∀ p, U.ComplexityLE p ↔ T.ComplexityLE p) ∧
      ∀ x ∈ integerBox K, U.eval x = T.eval (commonStrideIndex c m (commonStridePoint b d x)) := by
  obtain ⟨A, a, hA⟩ := exists_nested_box_affine c b hm hd H K hK hsub
  refine ⟨T.affinePullback A a, fun p => affinePullback_complexityLE T A a p, ?_⟩
  intro x hx
  rw [eval_affinePullback, (hA x hx).2, commonStrideIndex_point c hm]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {K K' L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

noncomputable def coordinateEquiv (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K') :
    D.Niltest (fun _ : K' => 1) :=
  T.substitute (fun i => MvPolynomial.X (e i))
    (fun i => weightedSupportLE_X (fun _ : K' => 1) (e i))

@[simp] theorem eval_coordinateEquiv (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K')
    (x : K' → ℤ) :
    (T.coordinateEquiv e).eval x = T.eval (fun i => x (e i)) := by
  exact T.eval_substitute (fun i => MvPolynomial.X (e i))
    (fun i => weightedSupportLE_X (fun _ : K' => 1) (e i))
    x (fun i => x (e i)) (fun _ => by simp)

@[simp] theorem eval_coordinateEquiv_symm (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K')
    (x : K → ℤ) :
    (T.coordinateEquiv e).eval (fun j => x (e.symm j)) = T.eval x := by
  simp only [eval_coordinateEquiv, Equiv.symm_apply_apply]

@[simp] theorem coordinateEquiv_observable (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K') :
    (T.coordinateEquiv e).observable = T.observable := rfl

@[simp] theorem coordinateEquiv_normBound (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K') :
    (T.coordinateEquiv e).normBound = T.normBound := rfl

@[simp] theorem coordinateEquiv_lipBound (T : D.Niltest (fun _ : K => 1)) (e : K ≃ K') :
    (T.coordinateEquiv e).lipBound = T.lipBound := rfl

@[simp] theorem coordinateEquiv_complexityLE (T : D.Niltest (fun _ : K => 1))
    (e : K ≃ K') (p : ℝ) :
    (T.coordinateEquiv e).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

open scoped TensorProduct BigOperators

namespace Erdos3

theorem exists_correlating_niltest_product_piece {ι : Type*} [Fintype ι]
    {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {s : ℕ} {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : Fin 1 → ℕ) (hw : ∀ j, 0 < w j) (T : ∀ i, (D i).Niltest w)
    {p : ℝ} (hT : ∀ i, (T i).ComplexityLE p) {N : ℕ} [NeZero N]
    (h : ι → ZMod N) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hc : Real.exp (-p) ≤ ‖finiteCorrelation Finset.univ f
      (translatedCyclicProduct h (fun i n => (T i).eval (fun _ => n)))‖) :
    ∃ a : commonCyclicCuts h,
      let len := intervalCutUpper (commonCyclicCuts h) N a - a
      let S := fun i => (T i).translate hw (fun _ => cyclicTranslationOffset (h i) a)
      0 < len ∧ a.val + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      (∀ i, (S i).ComplexityLE p) ∧
      Real.exp (-p) / (2 * ((Fintype.card ι : ℝ) + 8)) ≤
        ‖finiteCorrelation (Finset.Ico (a.val : ℤ) (a.val + len)) (fun x => f (x : ZMod N))
          (fun x => ∏ i, (S i).eval (fun _ => x))‖ ∧
      Real.exp (-p) / (2 * ((Fintype.card ι : ℝ) + 8) * Real.exp ((Fintype.card ι : ℝ) * p)) ≤
        (len : ℝ) / N := by
  have hu (x : ZMod N) :
      ‖translatedCyclicProduct h (fun i n => (T i).eval (fun _ => n)) x‖ ≤
        Real.exp ((Fintype.card ι : ℝ) * p) :=
    translatedCyclicProduct_norm_bound h _ (fun i n => (T i).eval_budget (hT i) _) x
  obtain ⟨a, hpos, hbound, hshort, hcorr, hvol⟩ := exists_correlating_integer_product_interval
    h (fun i n => (T i).eval (fun _ => n)) f (Real.exp_pos (-p))
      (Real.exp_pos ((Fintype.card ι : ℝ) * p)) hf hu hc
  refine ⟨a, hpos, hbound, hshort, ?_, ?_, hvol⟩
  · intro i
    exact hT i
  · have he (x : ℤ) :
        (∏ i, ((T i).translate hw (fun _ => cyclicTranslationOffset (h i) a)).eval (fun _ => x)) =
          ∏ i, (T i).eval (fun _ => x + cyclicTranslationOffset (h i) a) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [RationalFilteredNilmanifold.Niltest.eval_translate]
      rfl
    simpa only [he] using hcorr

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module VectorPolynomial
open scoped TensorProduct BigOperators

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def symbol (T : D.Niltest w) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) :
    D.filtration.RealPolynomialSymbolGroup w :=
  D.filtration.realPolynomialSymbolHom b ω hF w ⟨⟨T.orbit.log, T.orbit.property⟩⟩

theorem symbol_translate (T : D.Niltest w) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (hw : ∀ i, 0 < w i) (h : σ → ℤ) :
    (T.translate hw h).symbol b ω hF = T.symbol b ω hF := by
  apply D.filtration.realPolynomialSymbolHom_eq_of_quotient_eq b ω hF w
  apply NilpotentLieBCHGroup.ext
  exact D.filtration.realification.polynomialSymbolMap_translate w hw
    (fun i => (h i : ℚ)) ⟨T.orbit.log, T.orbit.property⟩

theorem mean_translate_box [Fintype σ] [DecidableEq σ]
    (T : D.Niltest w) (hw : ∀ i, 0 < w i) (a : σ → ℤ) (N : σ → ℕ) :
    (𝔼 x ∈ integerBox N, (T.translate hw a).eval x) =
      𝔼 x ∈ translatedIntegerBox a N, T.eval x := by
  rw [translatedIntegerBox, translateSupport,
    Finset.expect_image (add_right_injective a).injOn]
  apply Finset.expect_congr rfl
  intro x _
  rw [T.eval_translate, add_comm]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

noncomputable def scalarAffinePolynomial {σ : Type*} (r : ℚ) (shift : σ → ℚ) (i : σ) :
    MvPolynomial σ ℚ := MvPolynomial.C (shift i) + MvPolynomial.C r * MvPolynomial.X i

theorem scalarAffinePolynomial_support {σ : Type*} (r : ℚ) (shift : σ → ℚ) (i : σ) :
    scalarAffinePolynomial r shift i ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ 1 (shift i)
  · simpa only [zero_add] using
      weightedSupportLE_mul (weightedSupportLE_C (fun _ : σ => 1) 0 r)
        (weightedSupportLE_X (fun _ : σ => 1) i)

namespace VectorPolynomial

theorem substitute_scalarAffinePolynomial {σ V : Type*} [AddCommGroup V] [Module ℚ V]
    (r : ℚ) (shift : σ → ℚ) (p : VectorPolynomial σ ℚ V) :
    substitute (scalarAffinePolynomial r shift) p =
      weightedDilation (fun _ => 1) r (translate shift p) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  rw [map_sub, eval_substitute, eval_weightedDilation, eval_translate]
  simp [scalarAffinePolynomial, add_comm]

end VectorPolynomial

namespace RationalFilteredNilmanifold.Niltest

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

noncomputable def scalarAffinePullback (T : D.Niltest (fun _ : σ => 1))
    (r : ℚ) (shift : σ → ℚ) : D.Niltest (fun _ : σ => 1) :=
  T.substitute (scalarAffinePolynomial r shift) (scalarAffinePolynomial_support r shift)

@[simp] theorem scalarAffinePullback_complexityLE (T : D.Niltest (fun _ : σ => 1))
    (r : ℚ) (shift : σ → ℚ) (p : ℝ) :
    (T.scalarAffinePullback r shift).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

theorem scalarAffinePullback_log (T : D.Niltest (fun _ : σ => 1)) (r : ℚ) (shift : σ → ℚ) :
    (T.scalarAffinePullback r shift).orbit.log =
      weightedDilation (fun _ => 1) r (VectorPolynomial.translate shift T.orbit.log) :=
  substitute_scalarAffinePolynomial r shift T.orbit.log

theorem scalarAffinePullback_eval_integer (T : D.Niltest (fun _ : σ => 1))
    (a : ℤ) (shift x : σ → ℤ) :
    (T.scalarAffinePullback a (fun i => (shift i : ℚ))).eval x =
      T.eval (fun i => a * x i + shift i) := by
  apply T.eval_substitute (scalarAffinePolynomial (a : ℚ) (fun i => (shift i : ℚ)))
    (scalarAffinePolynomial_support _ _) x (fun i => a * x i + shift i)
  intro i
  simp [scalarAffinePolynomial, add_comm]

theorem scalarAffinePullback_symbol (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (r : ℚ) (shift : σ → ℚ) :
    (T.scalarAffinePullback r shift).symbol b ω hF =
      D.filtration.realPolynomialSymbolDilationHom (fun _ => 1) r (T.symbol b ω hF) := by
  apply NilpotentLieBCHGroup.ext
  change D.filtration.realSymbolOfPolynomial b ω hF (fun _ => 1)
      (T.scalarAffinePullback r shift).orbit.log =
    D.filtration.realPolynomialSymbolDilation (fun _ => 1) r
      (D.filtration.realSymbolOfPolynomial b ω hF (fun _ => 1) T.orbit.log)
  rw [T.scalarAffinePullback_log]
  apply NilpotentLieFiltration.realSymbolOfPolynomial_affine
  · exact fun _ => Nat.zero_lt_one
  · exact T.orbit.adapted

theorem scalarAffinePullback_factorization (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {S H : σ → ℝ} {p q : ℝ} {M : ℕ} {U : LieSubalgebra ℚ D.filtration.AssociatedGraded}
    (h : D.filtration.SymbolFactorizationIn b ω hF S (T.symbol b ω hF) p M U)
    (a : ℤ) (m : ℕ) (ha : a ≠ 0) (hm : 0 < m) (shift : σ → ℚ)
    (hS : ∀ i, 0 < S i) (hH : ∀ i, 0 < H i) (hq : 0 ≤ q)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / m : ℚ) : ℝ)| * H i) ≤ S i) :
    D.filtration.SymbolFactorizationIn b ω hF H
      ((T.scalarAffinePullback ((a : ℚ) / m) shift).symbol b ω hF)
      (p + (s : ℝ) * q) (M * m ^ s) U := by
  rw [T.scalarAffinePullback_symbol]
  exact NilpotentLieFiltration.SymbolFactorizationIn.dilate_ratio D.filtration b ω hF
    h a m ha hm hS hH hq hphysical

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem scalarAffinePullback_symbol_inverse_stride
    (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (Q : ℕ) (hQ : 0 < Q) (shift : σ → ℚ) :
    D.filtration.realPolynomialSymbolDilationHom (fun _ : σ => 1) ((Q : ℚ)⁻¹)
      ((T.scalarAffinePullback Q shift).symbol b ω hF) = T.symbol b ω hF := by
  rw [T.scalarAffinePullback_symbol]
  apply NilpotentLieBCHGroup.ext
  simp only [NilpotentLieFiltration.realPolynomialSymbolDilationHom_coord,
    ← NilpotentLieFiltration.realPolynomialSymbolDilation_mul,
    inv_mul_cancel₀ (show (Q : ℚ) ≠ 0 by exact_mod_cast hQ.ne'),
    NilpotentLieFiltration.realPolynomialSymbolDilation_one]

theorem scalarAffineCell_factorization_to_original
    (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (Q : ℕ) (hQ : 0 < Q) (shift : σ → ℚ)
    {S H : σ → ℝ} {p q : ℝ} {denom : ℕ}
    {U : LieSubalgebra ℚ D.filtration.AssociatedGraded}
    (h : D.filtration.SymbolFactorizationIn b ω hF S
      ((T.scalarAffinePullback Q shift).symbol b ω hF) p denom U)
    (hS : ∀ i, 0 < S i) (hH : ∀ i, 0 < H i) (hq : 0 ≤ q)
    (hphysical : ∀ i, Real.exp (-q) * (H i / (Q : ℝ)) ≤ S i) :
    D.filtration.SymbolFactorizationIn b ω hF H (T.symbol b ω hF)
      (p + (s : ℝ) * q) (denom * Q ^ s) U := by
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hratio (i : σ) :
      Real.exp (-q) * (|(((1 : ℚ) / Q : ℚ) : ℝ)| * H i) ≤ S i := by
    convert hphysical i using 1
    push_cast
    rw [abs_div, abs_one, abs_of_pos hQreal]
    ring
  have htransport := NilpotentLieFiltration.SymbolFactorizationIn.dilate_ratio
    D.filtration b ω hF h 1 Q (by norm_num) hQ hS hH hq hratio
  rw [Int.cast_one, one_div,
    T.scalarAffinePullback_symbol_inverse_stride b ω hF Q hQ shift] at htransport
  exact htransport

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem symbol_eq_of_orbit_eq (T U : D.Niltest w) (h : T.orbit = U.orbit)
    (b : Module.Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) :
    T.symbol b ω hF = U.symbol b ω hF := by
  unfold symbol
  apply congrArg (D.filtration.realPolynomialSymbolHom b ω hF w)
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact congrArg (fun o : D.filtration.realification.PolynomialOrbit w => o.log) h

theorem affinePullback_orbit_eq_of_orbit_eq [Fintype τ]
    (T U : D.Niltest (fun _ : σ => 1)) (h : T.orbit = U.orbit)
    (A : σ → τ → ℤ) (b : σ → ℤ) :
    (T.affinePullback A b).orbit = (U.affinePullback A b).orbit := by
  change D.filtration.realification.polynomialOrbitSubstitute _ _ T.orbit =
    D.filtration.realification.polynomialOrbitSubstitute _ _ U.orbit
  rw [h]

theorem exists_affine_finset_kernel_projection_family [Fintype τ]
    (T : D.Niltest (fun _ : σ => 1)) (hT : T.UnitIntervalValued)
    {p : ℝ} (hTc : T.ComplexityLE p) (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    {J β : Type*} [Fintype J]
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest (fun _ : σ => 1))
    (horbit : ∀ j, (U j).orbit = T.orbit)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (A : β → σ → τ → ℤ) (b : β → σ → ℤ)
    (boxes : β → Finset (τ → ℤ)) (hboxes : ∀ a, (boxes a).Nonempty)
    (threshold : β → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (hthreshold : ∀ a, 0 ≤ threshold a)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (hkill : ∀ j, (∃ a, threshold a <
      ‖𝔼 x ∈ boxes a, ((U j).affinePullback (A a) (b a)).eval x‖) →
      ∀ v ∈ K, eta j v = 0) :
    ∃ S : D.Niltest (fun _ : σ => 1),
      S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z.coord ∈ K.baseChange ℝ →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ∀ a, ‖(𝔼 x ∈ boxes a, (T.affinePullback (A a) (b a)).eval x) -
        (𝔼 x ∈ boxes a, (S.affinePullback (A a) (b a)).eval x)‖ ≤
          2 * rho + Fintype.card J * threshold a := by
  let law (a : β) := FiniteProbabilityWeights.uniformFinset (boxes a) (hboxes a)
  let path (a : β) (x : ↥(boxes a)) := integerAffineMap (A a) (b a) x.val
  have hmean (a : β) (F : D.Niltest (fun _ : σ => 1)) :
      (law a).complexMean (fun x => F.eval (path a x)) =
        𝔼 x ∈ boxes a, (F.affinePullback (A a) (b a)).eval x := by
    simpa only [law, path, eval_affinePullback] using
      FiniteProbabilityWeights.uniformFinset_complexMean (boxes a) (hboxes a)
        (fun x => F.eval (integerAffineMap (A a) (b a) x))
  have hkill' : ∀ j, (∃ a, threshold a <
      ‖(law a).complexMean (fun x => (U j).eval (path a x))‖) →
      ∀ v ∈ K, eta j v = 0 := by
    intro j ⟨a, ha⟩ v hv
    apply hkill j ⟨a, ?_⟩ v hv
    simpa only [hmean] using ha
  obtain ⟨S, hS, hSc, hSo, hinv, herr⟩ :=
    T.exists_probability_kernel_projection_family hT hTc K hK eta U horbit hvertical
      law path threshold hrho hthreshold happrox hkill'
  exact ⟨S, hS, hSc, hSo, hinv, fun a => by simpa only [hmean] using herr a⟩

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.JoinedFrequencyQuotientInjectivity
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem RationalHeightLE.inv {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) (hne : q ≠ 0) :
    RationalHeightLE q⁻¹ H := by
  have hn : q.num ≠ 0 := by
    intro hn
    apply hne
    rw [← q.num_div_den, hn, Int.cast_zero, zero_div]
  have h := rationalHeightLE_fraction (q.den : ℤ) q.num hn
    (by simpa only [Int.natAbs_natCast] using hq.2) hq.1
  have he : q⁻¹ = (q.den : ℚ) / q.num := by
    calc
      q⁻¹ = ((q.num : ℚ) / q.den)⁻¹ := congrArg Inv.inv q.num_div_den.symm
      _ = _ := inv_div _ _
  simpa only [he, Int.cast_natCast] using h

theorem exists_bounded_frequency_direction {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (hη : η ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (hheight : ∀ i, RationalHeightLE (η (b i)) H) :
    ∃ (v : V) (m : ℕ), 0 < m ∧ m ≤ H ∧ η v = 1 ∧
      (∀ i, RationalHeightLE (b.repr v i) H) ∧
      (fun i => b.repr v i) ∈ denominatorGrid m := by
  classical
  have hex : ∃ i, η (b i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hη
    apply b.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hex
  let c := (η (b i))⁻¹
  let v := c • b i
  have hc : RationalHeightLE c H := (hheight i).inv hi
  have hcoord (j : ι) : b.repr v j = if i = j then c else 0 := by
    simp only [v, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨v, c.den, c.den_pos, hc.2, ?_, ?_, ?_⟩
  · change η (c • b i) = 1
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  · intro j
    rw [hcoord]
    split_ifs
    · exact hc
    · exact rationalHeightLE_zero hH
  · refine ⟨fun j => if i = j then c.num else 0, ?_⟩
    intro j
    change (c.den : ℚ) * b.repr v j = ((if i = j then c.num else 0 : ℤ) : ℚ)
    rw [hcoord]
    by_cases hj : i = j
    · simp only [hj, ite_true]
      have hcden := (div_eq_iff (show (c.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr c.den_ne_zero)).mp c.num_div_den
      simpa only [mul_comm] using hcden.symm
    · simp only [hj, ite_false, mul_zero, Int.cast_zero]

end Erdos3

end

section

namespace Erdos3

theorem rationalLogHeight_nat_inv_mul (n : ℕ) (hn : 0 < n) {x : ℚ} {p : ℝ}
    (hx : rationalLogHeight x ≤ p) : rationalLogHeight ((n : ℚ)⁻¹ * x) ≤ p + n + 1 := by
  have hp : 0 ≤ p := (rationalLogHeight_nonneg x).trans hx
  have hnheight : RationalHeightLE (n : ℚ) (n + 1) := by simp [RationalHeightLE]
  have hinv := hnheight.inv (by exact_mod_cast hn.ne')
  apply rationalLogHeight_le_of_height (hinv.mul (rationalHeightLE_ceil_exp hx))
  calc
    (((n + 1) * ⌈Real.exp p⌉₊ : ℕ) : ℝ) = ((n : ℝ) + 1) * (⌈Real.exp p⌉₊ : ℝ) := by push_cast; rfl
    _ ≤ Real.exp (n : ℝ) * Real.exp (p + 1) :=
      mul_le_mul (Real.add_one_le_exp _) (ceil_exp_le_exp_add_one hp)
        (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p + n + 1) := by rw [← Real.exp_add]; congr 1; ring

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def dividedFrequency (n : ℕ) (η : L →ₗ[ℚ] ℚ) : L →ₗ[ℚ] ℚ := (n : ℚ)⁻¹ • η

theorem dividedFrequency_compensate (n : ℕ) (hn : 0 < n) (η : L →ₗ[ℚ] ℚ) :
    n • dividedFrequency n η = η := by
  ext x
  simp only [dividedFrequency, LinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0), one_mul]

theorem dividedFrequency_height (n : ℕ) (hn : 0 < n) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ} (x : L) (hx : rationalLogHeight (η x) ≤ p) :
    rationalLogHeight (dividedFrequency n η x) ≤ p + n + 1 :=
  rationalLogHeight_nat_inv_mul n hn hx

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def frequencyKernelProjection (η : V →ₗ[ℚ] ℚ) (v : V) : V →ₗ[ℚ] V :=
  LinearMap.id - η.smulRight v

@[simp] theorem frequencyKernelProjection_apply (η : V →ₗ[ℚ] ℚ) (v x : V) :
    frequencyKernelProjection η v x = x - η x • v := rfl

theorem frequencyKernelProjection_range (η : V →ₗ[ℚ] ℚ) (v : V) (hv : η v = 1) :
    LinearMap.range (frequencyKernelProjection η v) = LinearMap.ker η := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change η (y - η y • v) = 0
    simp only [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  · intro hx
    refine ⟨x, ?_⟩
    change x - η x • v = x
    rw [show η x = 0 from hx, zero_smul, sub_zero]

theorem frequencyKernel_spanning (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (v : V) (hv : η v = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - η (b i) • v)) = LinearMap.ker η := by
  change Submodule.span ℚ (Set.range (frequencyKernelProjection η v ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    frequencyKernelProjection_range η v hv]

theorem frequencyKernel_spanning_height (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (v : V)
    {H : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) H)
    (hv : ∀ i, RationalHeightLE (b.repr v i) H) :
    ∀ i j, RationalHeightLE (b.repr (b i - η (b i) • v) j) (2 * H ^ 2) := by
  classical
  intro i j
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hbase : RationalHeightLE (b.repr (b i) j) 1 := by
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact rationalHeightLE_one le_rfl
    · exact rationalHeightLE_zero le_rfl
  have h := hbase.sub ((hη i).mul (hv j))
  convert h using 1
  ring

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem realifyFunctional_eq_rid (η : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional η x = TensorProduct.rid ℚ ℝ (η.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    simp only [realifyFunctional_tmul, LinearMap.baseChange_tmul, TensorProduct.rid_tmul,
      Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mem_realified_frequency_kernel_iff (η : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    x ∈ (LinearMap.ker η).baseChange ℝ ↔ realifyFunctional η x = 0 := by
  rw [realification_ker, LinearMap.mem_ker, realifyFunctional_eq_rid]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply (TensorProduct.rid ℚ ℝ).injective
    simpa only [map_zero] using h

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

def finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) :
    List J → Submodule ℚ V
  | [] => P
  | j :: js => LinearMap.ker (eta j) ⊓ finiteFrequencyKernel P eta js

theorem mem_finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    (js : List J) (v : V) :
    v ∈ finiteFrequencyKernel P eta js ↔ v ∈ P ∧ ∀ j ∈ js, eta j v = 0 := by
  induction js with
  | nil => simp [finiteFrequencyKernel]
  | cons j js ih =>
    simp only [finiteFrequencyKernel, Submodule.mem_inf, LinearMap.mem_ker, ih,
      List.forall_mem_cons]
    tauto

theorem finiteFrequencyKernel_le (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    finiteFrequencyKernel P eta js ≤ P := fun v hv => (mem_finiteFrequencyKernel P eta js v).mp hv |>.1

theorem mem_real_finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    (js : List J) (v : ℝ ⊗[ℚ] V) :
    v ∈ (finiteFrequencyKernel P eta js).baseChange ℝ ↔
      v ∈ P.baseChange ℝ ∧ ∀ j ∈ js, realifyFunctional (eta j) v = 0 := by
  induction js with
  | nil => simp [finiteFrequencyKernel]
  | cons j js ih =>
    simp only [finiteFrequencyKernel, realification_inf, Submodule.mem_inf,
      mem_realified_frequency_kernel_iff, ih, List.forall_mem_cons]
    tauto

def restrictedFrequencySpan (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    Submodule ℚ (Module.Dual ℚ P) :=
  Submodule.span ℚ ((fun j => (eta j).comp P.subtype) '' {j | j ∈ js})

theorem mem_restrictedFrequencySpan_coannihilator (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (v : P) :
    v ∈ (restrictedFrequencySpan P eta js).dualCoannihilator ↔
      (v : V) ∈ finiteFrequencyKernel P eta js := by
  change v ∈ ((Submodule.span ℚ ((fun j => (eta j).comp P.subtype) '' {j | j ∈ js})).dualCoannihilator : Set P) ↔ _
  rw [Submodule.coe_dualCoannihilator_span, mem_finiteFrequencyKernel]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image, LinearMap.comp_apply,
    Submodule.subtype_apply, v.property, true_and]

theorem mem_restrictedFrequencySpan_iff [FiniteDimensional ℚ V] (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (xi : V →ₗ[ℚ] ℚ) :
    xi.comp P.subtype ∈ restrictedFrequencySpan P eta js ↔
      ∀ v ∈ finiteFrequencyKernel P eta js, xi v = 0 := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := restrictedFrequencySpan P eta js),
    Submodule.mem_dualAnnihilator]
  constructor
  · intro h v hv
    let x : P := ⟨v, finiteFrequencyKernel_le P eta js hv⟩
    exact h x ((mem_restrictedFrequencySpan_coannihilator P eta js x).mpr hv)
  · intro h v hv
    exact h v ((mem_restrictedFrequencySpan_coannihilator P eta js v).mp hv)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem realifyFunctional_comp {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (eta : W →ₗ[ℚ] ℚ) (f : V →ₗ[ℚ] W) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional (eta.comp f) x = realifyFunctional eta (f.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp only [realifyFunctional_tmul, LinearMap.baseChange_tmul, LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projected_frequency_zero_on_kernel {V W Z J : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Z] [Module ℚ Z]
    (P : Submodule ℚ V) (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z)
    (eta : J → W →ₗ[ℚ] ℚ) (xi : J → Z →ₗ[ℚ] ℚ)
    (hzero : ∀ j x, x ∈ P → eta j (f x) + xi j (g x) = 0) :
    ∀ x ∈ P ⊓ LinearMap.ker g, ∀ j, eta j (f x) = 0 := by
  intro x hx j
  have h := hzero j x hx.1
  simpa only [show g x = 0 from hx.2, map_zero, add_zero] using h

theorem projected_real_frequency_zero_on_kernel {V W Z J : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Z] [Module ℚ Z]
    (P : Submodule ℚ V) (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z)
    (eta : J → W →ₗ[ℚ] ℚ) (xi : J → Z →ₗ[ℚ] ℚ)
    (hzero : ∀ j x, x ∈ P → eta j (f x) + xi j (g x) = 0) :
    ∀ x ∈ (P ⊓ LinearMap.ker g).baseChange ℝ, ∀ j,
      realifyFunctional (eta j) (f.baseChange ℝ x) = 0 := by
  intro x hx j
  have hle : P ⊓ LinearMap.ker g ≤ LinearMap.ker ((eta j).comp f) := by
    intro v hv
    exact projected_frequency_zero_on_kernel P f g eta xi hzero v hv j
  have h := (mem_realified_frequency_kernel_iff ((eta j).comp f) x).mp
    (Submodule.baseChange_mono ℝ hle hx)
  rwa [realifyFunctional_comp] at h

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem basisGradedSubmodule_iInf {ι J V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (w : ι → ℕ) (U : J → Submodule ℚ V)
    (hU : ∀ j, BasisGradedSubmodule b w (U j)) : BasisGradedSubmodule b w (⨅ j, U j) := by
  intro k x hx
  simp only [Submodule.mem_iInf] at hx ⊢
  exact fun j => hU j k x (hx j)

namespace NilpotentLieFiltration

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

theorem associatedGradedPieceMap_grade_fixed (j : ℕ) (x : F.layer j) :
    basisGradeProjection (F.associatedGradedBasis b w hF) w j (F.associatedGradedPieceMap j x) =
      F.associatedGradedPieceMap j x := by
  rw [← F.gradedPieceProjection_eq_pieceMap b w hF j x]
  apply (F.associatedGradedBasis b w hF).repr.injective
  ext i
  simp only [basisGradeProjection_repr, F.gradedPieceProjection_coordinate]
  split_ifs <;> rfl

theorem frequency_zero_on_refiltered_top (U : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ)
    (hzero : ∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b w hF) w s x = x →
      F.gradedFrequency b w hF eta x = 0) :
    ∀ x ∈ F.gradedRefiltrationLayer U s, eta x = 0 := by
  intro x hx
  obtain ⟨hxs, hxU⟩ := (F.mem_gradedRefiltrationLayer U s x).mp hx
  rw [← F.gradedFrequency_top_piece b w hF eta ⟨x, hxs⟩]
  exact hzero _ hxU (F.associatedGradedPieceMap_grade_fixed b w hF s ⟨x, hxs⟩)

theorem real_frequency_zero_on_refiltered_top (U : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ)
    (hzero : ∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b w hF) w s x = x →
      F.gradedFrequency b w hF eta x = 0) :
    ∀ x ∈ F.realGradedRefiltrationLayer U s, realifyFunctional eta x = 0 := by
  have hle : F.gradedRefiltrationLayer U s ≤ LinearMap.ker eta :=
    F.frequency_zero_on_refiltered_top b w hF U eta hzero
  intro x hx
  exact (mem_realified_frequency_kernel_iff eta x).mp (Submodule.baseChange_mono ℝ hle hx)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem exists_positive_frequency_projection_of_decomposition
    (T : D.Niltest (fun _ : Unit => 1)) (hT : T.UnitIntervalValued)
    {p : ℝ} (hTc : T.ComplexityLE p) {J : Type*} [Fintype J]
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest (fun _ : Unit => 1))
    (horbit : ∀ j, (U j).orbit = T.orbit)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    {N : ℕ} [NeZero N] (weight : ZMod N → ℂ) {B rho tau : ℝ}
    (hB : 0 ≤ B) (htau : 0 ≤ tau) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho) :
    ∃ S : D.Niltest (fun _ : Unit => 1), S.UnitIntervalValued ∧ S.ComplexityLE p ∧
      S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
        (∀ j, tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖ →
          realifyFunctional (eta j) z.coord = 0) →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ‖(𝔼 n, weight n * T.evalCyclic N (fun _ => n)) -
        (𝔼 n, weight n * S.evalCyclic N (fun _ => n))‖ ≤
          2 * B * rho + Fintype.card J * tau := by
  classical
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let active : Finset J := Finset.univ.filter
    (fun j => tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖)
  let js := active.toList
  let K := finiteFrequencyKernel (D.filtration.layer s) eta js
  have hK : K ≤ D.filtration.layer s := finiteFrequencyKernel_le _ _ _
  let b := Module.finBasis ℚ K
  let v : Fin (finrank ℚ K) → L := fun i => b i
  have hv (i : Fin (finrank ℚ K)) : v i ∈ D.filtration.layer s := hK (b i).property
  let A : Fin (finrank ℚ K) → IsometricCircleAction D.Space :=
    fun i => D.centralRationalCircle (v i) (hv i)
  have hfreq (j : J) (i : Fin (finrank ℚ K)) : ∃ n : ℤ,
      (∀ t x, (U j).observable ((A i).act t x) = character (n • t) * (U j).observable x) ∧
      (eta j (v i) = 0 → n = 0) :=
    D.exists_centralRationalCircle_frequency (v i) (hv i) (eta j) (U j).observable (hvertical j)
  choose n heigen hzero using hfreq
  let is := List.finRange (finrank ℚ K)
  have hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j) :=
    fun i _ j _ => D.centralRationalCircle_commutes (v i) (v j) (hv i) (hv j)
  have hsignificant (j : J)
      (hj : tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖) :
      ∀ i ∈ is, n j i = 0 := by
    intro i _
    apply hzero j i
    have hj' : j ∈ js := by simpa only [js, active, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] using hj
    exact ((mem_finiteFrequencyKernel _ _ _ (v i)).mp (b i).property).2 j hj'
  obtain ⟨S, hS, hSc, hSo, hSinv, herror⟩ := T.exists_positive_circle_projection hT hTc A is hcomm
    U n horbit weight hB htau hweight happrox (fun j i _ => heigen j i) hsignificant
  refine ⟨S, hS, hSc, hSo, ?_, herror⟩
  intro z hz hzeta x
  have hzK : z.coord ∈ K.baseChange ℝ := by
    apply (mem_real_finiteFrequencyKernel (D.filtration.layer s) eta js z.coord).mpr
    refine ⟨hz, ?_⟩
    intro j hj
    apply hzeta j
    simpa only [js, active, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  exact D.invariant_of_kernel_circles K hK b S.observable
    (fun i t y => hSinv i (by simp [is]) t y) z hzK x

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module

variable {V I J : Type*} [AddCommGroup V] [Module ℚ V]

theorem finiteFrequencyKernel_eq_map_coannihilator (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    finiteFrequencyKernel P eta js =
      (restrictedFrequencySpan P eta js).dualCoannihilator.map P.subtype := by
  ext v
  constructor
  · intro hv
    let x : P := ⟨v, finiteFrequencyKernel_le P eta js hv⟩
    exact ⟨x, (mem_restrictedFrequencySpan_coannihilator P eta js x).mpr hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_restrictedFrequencySpan_coannihilator P eta js x).mp hx

theorem finiteFrequencyKernel_eq_of_span_eq (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (xi : I → V →ₗ[ℚ] ℚ) (is : List I)
    (hspan : restrictedFrequencySpan P eta js = restrictedFrequencySpan P xi is) :
    finiteFrequencyKernel P eta js = finiteFrequencyKernel P xi is := by
  rw [finiteFrequencyKernel_eq_map_coannihilator, finiteFrequencyKernel_eq_map_coannihilator, hspan]

theorem exists_restricted_frequency_basis [FiniteDimensional ℚ V] (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    ∃ m : ℕ, m ≤ finrank ℚ P ∧ ∃ indices : Fin m → J,
      (∀ i, indices i ∈ js) ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp P.subtype) ∧
      Submodule.span ℚ (Set.range (fun i => (eta (indices i)).comp P.subtype)) =
        restrictedFrequencySpan P eta js := by
  classical
  let W := restrictedFrequencySpan P eta js
  obtain ⟨u, hu, hspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun j => (eta j).comp P.subtype) '' {j | j ∈ js})
  have hex (i : Fin (finrank ℚ W)) :
      ∃ j, j ∈ js ∧ (eta j).comp P.subtype = u i := hu i
  choose indices hindices heq using hex
  have hfun : (fun i => (eta (indices i)).comp P.subtype) = u := funext heq
  refine ⟨finrank ℚ W, ?_, indices, hindices, ?_, ?_⟩
  · have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    omega
  · rw [hfun]
    exact hlin
  · rw [hfun]
    exact hspan

theorem restrictedFrequencySpan_finRange (P : Submodule ℚ V) {m : ℕ}
    (eta : Fin m → V →ₗ[ℚ] ℚ) :
    restrictedFrequencySpan P eta (List.finRange m) =
      Submodule.span ℚ (Set.range (fun i => (eta i).comp P.subtype)) := by
  unfold restrictedFrequencySpan
  congr 1
  ext x
  simp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L Y W J : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing Y] [LieAlgebra ℚ Y] [LieRing W] [LieAlgebra ℚ W] {s : ℕ}
  (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ Y)
  (eta : J → L →ₗ[ℚ] ℚ) (js : List J)

def pivotAnnihilatorIdeal : LieIdeal ℚ L :=
  F.topSubspaceIdeal (finiteFrequencyKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta js)
    ((finiteFrequencyKernel_le _ _ _).trans inf_le_left)

theorem mem_pivotAnnihilatorIdeal (x : L) :
    x ∈ F.pivotAnnihilatorIdeal π eta js ↔
      x ∈ F.layer s ∧ π x = 0 ∧ ∀ j ∈ js, eta j x = 0 := by
  change x ∈ finiteFrequencyKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta js ↔ _
  rw [mem_finiteFrequencyKernel]
  change ((x ∈ F.layer s ∧ π x = 0) ∧ ∀ j ∈ js, eta j x = 0) ↔ _
  exact and_assoc

noncomputable def pivotQuotientMarkedMap : (L ⧸ F.pivotAnnihilatorIdeal π eta js) →ₗ⁅ℚ⁆ Y :=
  lieQuotientDescend (F.pivotAnnihilatorIdeal π eta js) π
    (fun x hx => ((F.mem_pivotAnnihilatorIdeal π eta js x).mp hx).2.1)

noncomputable def pivotQuotientFrequency (j : J) (hj : j ∈ js) :
    (L ⧸ F.pivotAnnihilatorIdeal π eta js) →ₗ[ℚ] ℚ :=
  (F.pivotAnnihilatorIdeal π eta js).toSubmodule.liftQ (eta j)
    (fun x hx => ((F.mem_pivotAnnihilatorIdeal π eta js x).mp hx).2.2 j hj)

@[simp] theorem pivotQuotientMarkedMap_mk (x : L) :
    F.pivotQuotientMarkedMap π eta js (lieQuotientMap (F.pivotAnnihilatorIdeal π eta js) x) =
      π x := rfl

@[simp] theorem pivotQuotientFrequency_mk (j : J) (hj : j ∈ js) (x : L) :
    F.pivotQuotientFrequency π eta js j hj
      (lieQuotientMap (F.pivotAnnihilatorIdeal π eta js) x) = eta j x := rfl

noncomputable def pivotProductQuotientMap :
    (L × W) →ₗ⁅ℚ⁆ (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W :=
  (lieQuotientMap (F.pivotAnnihilatorIdeal π eta js)).prodMap (LieHom.id : W →ₗ⁅ℚ⁆ W)

noncomputable def pivotProductMarkedMap :
    ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W) →ₗ⁅ℚ⁆ (Y × W) :=
  (F.pivotQuotientMarkedMap π eta js).prodMap (LieHom.id : W →ₗ⁅ℚ⁆ W)

@[simp] theorem pivotProductMarkedMap_quotient (x : L × W) :
    F.pivotProductMarkedMap π eta js (F.pivotProductQuotientMap π eta js x) =
      (π x.1, x.2) := rfl

variable (partner : J → W →ₗ[ℚ] ℚ)

def joinedFrequencyTop : Submodule ℚ (L × W) :=
  finiteFrequencyKernel ((F.layer s).prod (⊤ : Submodule ℚ W))
    (fun j => (eta j).comp (LinearMap.fst ℚ L W) +
      (partner j).comp (LinearMap.snd ℚ L W)) js

theorem mem_joinedFrequencyTop (x : L × W) :
    x ∈ F.joinedFrequencyTop eta js partner ↔
      x.1 ∈ F.layer s ∧ ∀ j ∈ js, eta j x.1 + partner j x.2 = 0 := by
  rw [joinedFrequencyTop, mem_finiteFrequencyKernel]
  simp only [Submodule.mem_prod, Submodule.mem_top, and_true,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]

noncomputable def joinedFrequencyQuotientTop :
    Submodule ℚ ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W) :=
  (F.joinedFrequencyTop eta js partner).map (F.pivotProductQuotientMap π eta js).toLinearMap

theorem joinedFrequencyQuotientTop_constraint
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)
    (hx : x ∈ F.joinedFrequencyQuotientTop π eta js partner) (j : J) (hj : j ∈ js) :
    F.pivotQuotientFrequency π eta js j hj x.1 + partner j x.2 = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ((F.mem_joinedFrequencyTop eta js partner y).mp hy).2 j hj

theorem joinedFrequencyQuotientTop_kernel_eq_zero
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)
    (hx : x ∈ F.joinedFrequencyQuotientTop π eta js partner)
    (hzero : F.pivotProductMarkedMap π eta js x = 0) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hπ : π y.1 = 0 := congrArg Prod.fst hzero
  have hpartner : y.2 = 0 := congrArg Prod.snd hzero
  obtain ⟨htop, hconstraints⟩ := (F.mem_joinedFrequencyTop eta js partner y).mp hy
  have hmem : y.1 ∈ F.pivotAnnihilatorIdeal π eta js := by
    apply (F.mem_pivotAnnihilatorIdeal π eta js y.1).mpr
    refine ⟨htop, hπ, ?_⟩
    intro j hj
    simpa only [hpartner, map_zero, add_zero] using hconstraints j hj
  apply Prod.ext
  · exact (lieQuotientMap_eq_zero (F.pivotAnnihilatorIdeal π eta js) y.1).mpr hmem
  · exact hpartner

theorem joinedFrequencyQuotientTop_injective :
    Function.Injective (fun x : F.joinedFrequencyQuotientTop π eta js partner =>
      F.pivotProductMarkedMap π eta js x.val) := by
  intro x y hxy
  change F.pivotProductMarkedMap π eta js x.val =
    F.pivotProductMarkedMap π eta js y.val at hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js partner (x.val - y.val)
    ((F.joinedFrequencyQuotientTop π eta js partner).sub_mem x.property y.property)
  rw [map_sub, hxy, sub_self]

theorem joinedFastTop_kernel_eq_zero
    (T : Submodule ℚ ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W))
    (hT : T ≤ F.joinedFrequencyQuotientTop π eta js partner)
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W) (hx : x ∈ T)
    (hzero : F.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js partner x (hT hx) hzero

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CurrentPolynomialDerivativeRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def PolynomialLiftSystem (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ L) : Prop :=
  ∀ k, S k = dualAdjoint P (R k)

theorem PolynomialLiftSystem.remove (P A B : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ L) (hSR : PolynomialLiftSystem P S R) :
    PolynomialLiftSystem (A⁻¹ * P * B⁻¹)
      (fun k => dualAdjoint A⁻¹ (S k)) (fun k => dualAdjoint B (R k)) := by
  intro k
  change dualAdjoint A⁻¹ (S k) = dualAdjoint (A⁻¹ * P * B⁻¹) (dualAdjoint B (R k))
  rw [dualAdjoint_mul, dualAdjoint_mul, dualAdjoint_inv_cancel, hSR k]

theorem PolynomialLiftSystem.real_evaluation [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
    (P : PolynomialGroup σ hnil) (S R : κ → VectorPolynomial σ ℚ L)
    (hSR : PolynomialLiftSystem P S R) (k : κ) (t : σ → ℝ) :
    eval₂ t (S k) = dualAdjoint (realPolynomialValueHom t P) (eval₂ t (R k)) := by
  rw [hSR k, eval₂_dualAdjoint]

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem formal_current_layer_correction_preserves_lifts (hs : 2 ≤ s)
    (V : Submodule ℚ L) (j : ℕ) (P A B : PolynomialGroup σ F.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.layer j)
    (S R : κ → VectorPolynomial σ ℚ L) (k : κ → L)
    (hSR : PolynomialLiftSystem P S R)
    (hS : ∀ t α, coefficients (S t - monomial 0 (k t)) α ∈ V ⊔ F.layer (j + 1))
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ F.layer (j + 1)) :
    PolynomialLiftSystem (A⁻¹ * P * B⁻¹)
        (fun t => dualAdjoint A⁻¹ (S t)) (fun t => dualAdjoint B (R t)) ∧
      ∀ t α,
        coefficients (dualAdjoint A⁻¹ (S t) - monomial 0 (k t)) α ∈ V ⊔ F.layer (j + 1) ∧
        coefficients (dualAdjoint B (R t) - monomial 0 (k t)) α ∈ V ⊔ F.layer (j + 1) := by
  have h := F.polynomialFiltration.current_layer_correction_preserves_lifts hs
    (coefficientSubmodule V) j A P B hA hB S R (fun t => monomial 0 (k t)) hSR
    (fun t => (mem_coefficient_sup_polynomialLayer F V (j + 1) _).mpr (hS t))
    (fun t => (mem_coefficient_sup_polynomialLayer F V (j + 1) _).mpr (hR t))
  refine ⟨PolynomialLiftSystem.remove P A B S R hSR, ?_⟩
  intro t α
  exact ⟨(mem_coefficient_sup_polynomialLayer F V (j + 1) _).mp (h t).2.1 α,
    (mem_coefficient_sup_polynomialLayer F V (j + 1) _).mp (h t).2.2 α⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def PolynomialLiftSystemMod (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ L) : Prop :=
  ∀ k, S k - dualAdjoint P (R k) ∈ coefficientSubmodule V

def PolynomialDerivativeSystemMod (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L) : Prop :=
  ∀ i, formalLogDerivative i P - (small i + dualAdjoint P (rational i) + extra i) ∈ coefficientSubmodule V

theorem PolynomialLiftSystem.to_mod (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ L) (h : PolynomialLiftSystem P S R) :
    PolynomialLiftSystemMod V P S R := by
  intro k
  rw [h k, sub_self]
  exact Submodule.zero_mem _

theorem PolynomialDerivativeSystem.to_mod (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (h : PolynomialDerivativeSystem P small rational extra) :
    PolynomialDerivativeSystemMod V P small rational extra := by
  intro i
  rw [h i, sub_self]
  exact Submodule.zero_mem _

theorem PolynomialLiftSystemMod.exact_left (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ L) (h : PolynomialLiftSystemMod V P S R) :
    ∃ S₀ : κ → VectorPolynomial σ ℚ L,
      PolynomialLiftSystem P S₀ R ∧ ∀ k, S k - S₀ k ∈ coefficientSubmodule V :=
  ⟨fun k => dualAdjoint P (R k), fun _ => rfl, h⟩

theorem PolynomialDerivativeSystemMod.exact_system (V : Submodule ℚ L) (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (h : PolynomialDerivativeSystemMod V P small rational extra) :
    ∃ error : σ → VectorPolynomial σ ℚ L,
      (∀ i, error i ∈ coefficientSubmodule V) ∧
      PolynomialDerivativeSystem P small rational (fun i => extra i + error i) := by
  refine ⟨fun i => formalLogDerivative i P - (small i + dualAdjoint P (rational i) + extra i), h, ?_⟩
  intro i
  change formalLogDerivative i P = small i + dualAdjoint P (rational i) +
    (extra i + (formalLogDerivative i P - (small i + dualAdjoint P (rational i) + extra i)))
  abel

theorem PolynomialLiftSystemMod.remove (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (P A B : PolynomialGroup σ hnil) (hA : ∀ α, coefficients A.coord α ∈ U)
    (S R : κ → VectorPolynomial σ ℚ L) (h : PolynomialLiftSystemMod V P S R) :
    PolynomialLiftSystemMod V (A⁻¹ * P * B⁻¹)
      (fun k => dualAdjoint A⁻¹ (S k)) (fun k => dualAdjoint B (R k)) := by
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ U := (coefficientLieSubalgebra U).neg_mem hA
  intro k
  change dualAdjoint A⁻¹ (S k) - dualAdjoint (A⁻¹ * P * B⁻¹) (dualAdjoint B (R k)) ∈ _
  rw [dualAdjoint_mul, dualAdjoint_mul, dualAdjoint_inv_cancel, ← dualAdjoint_sub]
  exact dualAdjoint_mem_coefficientSubmodule U V hUV A⁻¹ _ hAi (h k)

theorem PolynomialDerivativeSystemMod.remove (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (P A B : PolynomialGroup σ hnil) (hA : ∀ α, coefficients A.coord α ∈ U)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (h : PolynomialDerivativeSystemMod V P small rational extra) :
    PolynomialDerivativeSystemMod V (A⁻¹ * P * B⁻¹)
      (fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A))
      (fun i => dualAdjoint B (rational i) - formalLogDerivative i B)
      (fun i => dualAdjoint A⁻¹ (extra i)) := by
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ U := (coefficientLieSubalgebra U).neg_mem hA
  intro i
  have herr := dualAdjoint_mem_coefficientSubmodule U V hUV A⁻¹
    (formalLogDerivative i P - (small i + dualAdjoint P (rational i) + extra i)) hAi (h i)
  have hmem : dualAdjoint A⁻¹
      (formalLogDerivative i P - (small i + dualAdjoint P (rational i) + extra i)) ∈
      coefficientSubmodule V := herr
  change formalLogDerivative i (A⁻¹ * P * B⁻¹) -
    (dualAdjoint A⁻¹ (small i - formalLogDerivative i A) +
      dualAdjoint (A⁻¹ * P * B⁻¹) (dualAdjoint B (rational i) - formalLogDerivative i B) +
      dualAdjoint A⁻¹ (extra i)) ∈ coefficientSubmodule V
  convert hmem using 1
  rw [formalLogDerivative_remove]
  simp only [dualAdjoint_mul, dualAdjoint_add, dualAdjoint_sub, dualAdjoint_inv_cancel]
  abel

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem polynomial_grade_eq_of_sub_mem_next (j : ℕ)
    (X Y : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hXY : ∀ α, coefficients (X - Y) α ∈ F.realification.layer (j + 1)) :
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) X =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) Y := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [coefficients_map, coefficients_map]
  have h := F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers j _ (hXY α)
  simp only [map_sub, Finsupp.sub_apply] at h
  exact sub_eq_zero.mp h

include hlayers in
theorem polynomial_grade_adjoint_eq (hs : 2 ≤ s) (j : ℕ)
    (A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (X : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (dualAdjoint A X) =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) X := by
  apply F.polynomial_grade_eq_of_sub_mem_next b w hlayers j
  exact F.realification.polynomialFiltration.adjoint_correction_sub_mem_layer hs j A hA X

include hlayers in
theorem polynomial_grade_logDerivative_eq (hs : 1 ≤ s) {j : ℕ} (hj : 0 < j)
    (i : σ) (A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients A.coord α) = coefficients A.coord α) :
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (formalLogDerivative i A) =
      (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) A.coord := by
  have hAlayer : ∀ α, coefficients A.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hA α]
    exact F.realGradeProjection_mem_layer b w hlayers j _
  have hDlayer := pderiv_mem_submodule (F.realification.layer j) A.coord hAlayer i
  have hrem := F.realification.polynomialFiltration.dualLogDerivative_sub_tangent_mem_layer hs
    (i := j) (j := j) (formalPolynomialJetHom i A)
    (by rw [formalPolynomialJet_base]; exact hAlayer)
    (by rw [formalPolynomialJet_tangent]; exact hDlayer)
  rw [formalPolynomialJet_tangent] at hrem
  have hnext : ∀ α, coefficients (formalLogDerivative i A -
      (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) A.coord) α ∈ F.realification.layer (j + 1) := by
    intro α
    exact F.realification.antitone (by omega : j + 1 ≤ j + j) (hrem α)
  have hgrade := F.polynomial_grade_eq_of_sub_mem_next b w hlayers j _ _ hnext
  have hfix : VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) A.coord = A.coord := by
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map]
    exact hA α
  rw [← pderiv_map, hfix] at hgrade
  exact hgrade

include hlayers in
theorem current_derivative_removal_projection (hs : 2 ≤ s) {j : ℕ} (hj : 0 < j)
    (i : σ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients B.coord α) = coefficients B.coord α)
    (small rational : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (dualAdjoint A⁻¹ (small - formalLogDerivative i A)) =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) small -
        (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) A.coord ∧
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (dualAdjoint B rational - formalLogDerivative i B) =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) rational -
        (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) B.coord := by
  have hAlayer : ∀ α, coefficients A.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hA α]
    exact F.realGradeProjection_mem_layer b w hlayers j _
  have hBlayer : ∀ α, coefficients B.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hB α]
    exact F.realGradeProjection_mem_layer b w hlayers j _
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ F.realification.layer j :=
    (coefficientSubmodule (F.realification.layer j)).neg_mem hAlayer
  constructor
  · rw [F.polynomial_grade_adjoint_eq b w hlayers hs j A⁻¹ hAi, map_sub,
      F.polynomial_grade_logDerivative_eq b w hlayers (by omega) hj i A hA]
  · rw [map_sub, F.polynomial_grade_adjoint_eq b w hlayers hs j B hBlayer,
      F.polynomial_grade_logDerivative_eq b w hlayers (by omega) hj i B hB]

include hlayers in
theorem current_derivative_defect_preserved (hs : 2 ≤ s) {j : ℕ} (hj : 0 < j)
    (i : σ) (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients B.coord α) = coefficients B.coord α)
    (small rational : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    let π := VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
    let D := (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
    D (π (A⁻¹ * P * B⁻¹).coord) - π (dualAdjoint A⁻¹ (small - formalLogDerivative i A)) -
        π (dualAdjoint B rational - formalLogDerivative i B) =
      D (π P.coord) - π small - π rational := by
  dsimp only
  let E := LinearMap.ker (basisGradeProjection (b.baseChange ℝ) w j - LinearMap.id)
  have hE : ∀ x ∈ E, basisGradeProjection (b.baseChange ℝ) w j x = x := by
    intro x hx
    exact sub_eq_zero.mp hx
  have hgrades := F.polynomial_bchRemove_grades b w hlayers E j hE A.coord P.coord B.coord
    (fun α => sub_eq_zero.mpr (hA α)) (fun α => sub_eq_zero.mpr (hB α))
  have hP : VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
      (A⁻¹ * P * B⁻¹).coord =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P.coord - A.coord - B.coord :=
    hgrades.1
  have hparts := F.current_derivative_removal_projection b w hlayers hs hj i A B hA hB small rational
  rw [hP, hparts.1, hparts.2, map_sub, map_sub]
  abel

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.QuantitativeOuterPolynomialProducts
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

def CoefficientBound (b : Basis ι ℝ L) (T : σ → ℝ) (M : ℝ)
    (P : VectorPolynomial σ ℚ L) : Prop :=
  ∀ α i, |b.repr (coefficients P α) i| ≤ M / monomialScale T α

def CoefficientGrid (b : Basis ι ℝ L) (l : ℕ) (P : VectorPolynomial σ ℚ L) : Prop :=
  ∀ α, (fun i => b.repr (coefficients P α) i) ∈ realDenominatorGrid l

theorem coefficientBound_iff_norm [Fintype ι] (b : Basis ι ℝ L)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (P : VectorPolynomial σ ℚ L) :
    CoefficientBound b T M P ↔ ∀ α, ‖b.equivFun (coefficients P α)‖ ≤ M / monomialScale T α := by
  constructor
  · intro h α
    exact (pi_norm_le_iff_of_nonneg (div_nonneg hM (monomialScale_pos T hT α).le)).mpr (h α)
  · intro h α i
    exact (norm_le_pi_norm (b.equivFun (coefficients P α)) i).trans (h α)

theorem CoefficientBound.mono (b : Basis ι ℝ L) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M N : ℝ} {P : VectorPolynomial σ ℚ L} (h : CoefficientBound b T M P) (hMN : M ≤ N) :
    CoefficientBound b T N P := by
  intro α i
  exact (h α i).trans (div_le_div_of_nonneg_right hMN (monomialScale_pos T hT α).le)

theorem CoefficientBound.neg (b : Basis ι ℝ L) (T : σ → ℝ) {M : ℝ}
    {P : VectorPolynomial σ ℚ L} (h : CoefficientBound b T M P) : CoefficientBound b T M (-P) := by
  intro α i
  simpa only [map_neg, Finsupp.neg_apply, abs_neg] using h α i

theorem CoefficientBound.sub (b : Basis ι ℝ L) (T : σ → ℝ) {M N : ℝ}
    {P Q : VectorPolynomial σ ℚ L} (hP : CoefficientBound b T M P) (hQ : CoefficientBound b T N Q) :
    CoefficientBound b T (M + N) (P - Q) := by
  intro α i
  simp only [map_sub, Finsupp.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (hP α i) (hQ α i)).trans_eq (by ring))

theorem CoefficientGrid.sub (b : Basis ι ℝ L) (l : ℕ)
    {P Q : VectorPolynomial σ ℚ L} (hP : CoefficientGrid b l P) (hQ : CoefficientGrid b l Q) :
    CoefficientGrid b l (P - Q) := by
  intro α
  simp only [map_sub, Finsupp.sub_apply]
  exact realDenominatorGrid_sub l _ _ (hP α) (hQ α)

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hF in
theorem gradedPolynomial_mem_adapted (w : σ → ℕ) (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : P ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω w) :
    P ∈ F.realification.adaptedLieSubalgebra w := by
  intro α
  have h := F.realGradeProjection_mem_layer b ω hF (Finsupp.weight w α) (coefficients P α)
  have he : basisGradeProjection (b.baseChange ℝ) ω (Finsupp.weight w α) (coefficients P α) = coefficients P α := hP α
  rw [he] at h
  exact h

include hF in
theorem shiftedGradedPolynomial_mem_adapted (w : σ → ℕ) (r : ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : P ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω w r) :
    P ∈ F.realification.adaptedLieSubalgebra w := by
  intro α
  have h := F.realGradeProjection_mem_layer b ω hF (Finsupp.weight w α + r) (coefficients P α)
  have he : basisGradeProjection (b.baseChange ℝ) ω (Finsupp.weight w α + r) (coefficients P α) = coefficients P α := hP α
  rw [he] at h
  exact F.realification.antitone (Nat.le_add_right _ _) h

include b ω hF in
theorem exists_real_adapted_representation (w : σ → ℕ) (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : P ∈ F.realification.adaptedLieSubalgebra w) :
    ∃ x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w, F.realAdaptedPolynomialMap w x = P := by
  obtain ⟨x, hx⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF ⟨P, hP⟩
  exact ⟨x, congrArg Subtype.val hx⟩

theorem realAdaptedCoefficientBound_iff_formal (w : σ → ℕ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.RealAdaptedCoefficientBound b ω hF w T M x ↔
      CoefficientBound (b.baseChange ℝ) T M (F.realAdaptedPolynomialMap w x) :=
  F.realAdaptedCoefficientBound_polynomial_iff b ω hF w T hT hM ⟨x⟩

theorem realAdaptedCoefficientGrid_iff_formal (w : σ → ℕ) (l : ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.RealAdaptedCoefficientGrid b ω hF w l x ↔
      CoefficientGrid (b.baseChange ℝ) l (F.realAdaptedPolynomialMap w x) := by
  rw [F.realAdaptedCoefficientGrid_polynomial_iff b ω hF w l ⟨x⟩]
  constructor
  · rintro ⟨a, ha⟩ α
    exact ⟨fun i => a (α, i), funext (fun i => congrFun ha (α, i))⟩
  · intro h
    choose a ha using h
    exact ⟨fun z => a z.1 z.2, funext (fun z => congrFun (ha z.1) z.2)⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

noncomputable def adaptedFullPolynomialHom (F : NilpotentLieFiltration L s) (w : σ → ℕ) :
    (F.adaptedPolynomialFiltration w).Group →* PolynomialGroup σ F.lowerCentralSeries_eq_bot :=
  NilpotentLieBCHGroup.map (F.adaptedLieSubalgebra w).incl

@[simp] theorem adaptedFullPolynomialHom_coord (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (g : (F.adaptedPolynomialFiltration w).Group) :
    (F.adaptedFullPolynomialHom w g).coord = (g.coord : VectorPolynomial σ ℚ L) := rfl

theorem exists_adapted_polynomial_list_lift (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (rs : List (PolynomialGroup σ F.lowerCentralSeries_eq_bot))
    (hadapted : ∀ r ∈ rs, r.coord ∈ F.adaptedLieSubalgebra w) :
    ∃ xs : List (F.adaptedPolynomialFiltration w).Group,
      xs.map (F.adaptedFullPolynomialHom w) = rs := by
  induction rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    obtain ⟨xs, hxs⟩ := ih (fun x hx => hadapted x (List.mem_cons_of_mem r hx))
    let x : (F.adaptedPolynomialFiltration w).Group := ⟨⟨r.coord, hadapted r (List.mem_cons_self)⟩⟩
    have hx : F.adaptedFullPolynomialHom w x = r := NilpotentLieBCHGroup.ext rfl
    exact ⟨x :: xs, by rw [List.map_cons, hx, hxs]⟩

theorem polynomialRationalGrid_iff_formal {ι : Type*} (F : NilpotentLieFiltration L s)
    (b : Basis ι ℚ L) (w : σ → ℕ) (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.PolynomialRationalGrid b w l g ↔
      CoefficientGrid (b.baseChange ℝ) l (F.realification.adaptedFullPolynomialHom w g).coord := by
  constructor
  · rintro ⟨a, ha⟩ α
    exact ⟨fun i => a (α, i), funext (fun i => congrFun ha (α, i))⟩
  · intro h
    choose a ha using h
    exact ⟨fun z => a z.1 z.2, funext (fun z => congrFun (ha z.1) z.2)⟩

theorem polynomialSlowBound_iff_formal {ι : Type*} (F : NilpotentLieFiltration L s)
    (b : Basis ι ℚ L) (w : σ → ℕ) (T : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.PolynomialSlowBound b w T M g ↔
      CoefficientBound (b.baseChange ℝ) T M (F.realification.adaptedFullPolynomialHom w g).coord :=
  Iff.rfl

theorem exists_formal_polynomial_product_bound (s a k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∀ rs : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot), rs.length ≤ k →
      (∀ r ∈ rs, r.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
      (∀ r ∈ rs, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) r.coord) →
      CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) rs.prod.coord := by
  obtain ⟨C, hC, hprod⟩ := exists_polynomial_slow_product_bound s a k
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hstructure T hT rs hlen hadapted hbound
  obtain ⟨xs, hxs⟩ := F.realification.exists_adapted_polynomial_list_lift (fun _ => 1) rs hadapted
  have hxlen : xs.length ≤ k := by simpa only [← hxs, List.length_map] using hlen
  have hxbound : ∀ x ∈ xs, F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) x := by
    intro x hx
    have hmem : F.realification.adaptedFullPolynomialHom (fun _ => 1) x ∈ rs := by
      rw [← hxs]
      exact List.mem_map_of_mem hx
    exact (F.polynomialSlowBound_iff_formal b _ T _ x).mpr (hbound _ hmem)
  have hout := (F.polynomialSlowBound_iff_formal b _ T _ xs.prod).mp (
    hprod F b ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) H p hH hp hι hσ hHp hstructure
      T hT xs hxlen hxbound)
  rwa [map_list_prod, hxs] at hout

theorem exists_formal_polynomial_product_grid (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ rs : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot), rs.length ≤ k →
        (∀ r ∈ rs, r.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
        (∀ r ∈ rs, CoefficientGrid (b.baseChange ℝ) l r.coord) →
        CoefficientGrid (b.baseChange ℝ) m rs.prod.coord := by
  obtain ⟨C, hC, hprod⟩ := exists_polynomial_rational_product_bound s k
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  obtain ⟨m, hm, hmp, hlm, hgrid⟩ :=
    hprod F b ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) H p hH hp hι hσ hHp hstructure l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro rs hlen hadapted hbound
  obtain ⟨xs, hxs⟩ := F.realification.exists_adapted_polynomial_list_lift (fun _ => 1) rs hadapted
  have hxlen : xs.length ≤ k := by simpa only [← hxs, List.length_map] using hlen
  have hxgrid : ∀ x ∈ xs, F.PolynomialRationalGrid b (fun _ => 1) l x := by
    intro x hx
    have hmem : F.realification.adaptedFullPolynomialHom (fun _ => 1) x ∈ rs := by
      rw [← hxs]
      exact List.mem_map_of_mem hx
    exact (F.polynomialRationalGrid_iff_formal b _ l x).mpr (hbound _ hmem)
  have hout := (F.polynomialRationalGrid_iff_formal b _ m xs.prod).mp (hgrid xs hxlen hxgrid)
  rwa [map_list_prod, hxs] at hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

section Modules

variable {σ ι κ L M : Type*} [AddCommGroup L] [Module ℚ L]
  [AddCommGroup M] [Module ℚ M]

noncomputable def sectionCorrectedPolynomial (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  p - VectorPolynomial.map ((S.baseChange ℝ).restrictScalars ℚ)
    (VectorPolynomial.map ((φ.baseChange ℝ).restrictScalars ℚ) p - q)

@[simp] theorem sectionCorrectedPolynomial_coefficients (φ : L →ₗ[ℚ] M)
    (S : M →ₗ[ℚ] L) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) (α : σ →₀ ℕ) :
    coefficients (sectionCorrectedPolynomial φ S p q) α =
      coefficients p α - S.baseChange ℝ
        (φ.baseChange ℝ (coefficients p α) - coefficients q α) := by
  simp only [sectionCorrectedPolynomial, map_sub, Finsupp.sub_apply, coefficients_map,
    LinearMap.restrictScalars_apply]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sectionCorrectedPolynomial_coefficient_norm
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    {H K : ℕ} (hφ : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ i j) H)
    (hS : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) K)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) (T : σ → ℝ) (A B : ℝ)
    (α : σ →₀ ℕ)
    (hp : ‖(b.baseChange ℝ).equivFun (coefficients p α)‖ ≤ A / monomialScale T α)
    (hq : ‖(c.baseChange ℝ).equivFun (coefficients q α)‖ ≤ B / monomialScale T α) :
    ‖(b.baseChange ℝ).equivFun (coefficients (sectionCorrectedPolynomial φ S p q) α)‖ ≤
      (A + (((Fintype.card κ : ℝ) + 1) * (K + 1)) *
        ((((Fintype.card ι : ℝ) + 1) * (H + 1)) * A + B)) / monomialScale T α := by
  rw [sectionCorrectedPolynomial_coefficients]
  apply (realified_section_correction_coordinate_norm b c φ S hφ hS
    (coefficients p α) (coefficients q α)).trans
  calc
    _ ≤ A / monomialScale T α + (((Fintype.card κ : ℝ) + 1) * (K + 1)) *
        (((Fintype.card ι : ℝ) + 1) * (H + 1) * (A / monomialScale T α) +
          B / monomialScale T α) := by
      exact add_le_add hp (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) hq) (by positivity))
    _ = _ := by ring

theorem sectionCorrectedPolynomial_denominator_bounds
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    {H K l : ℕ} (hφ : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ i j) H)
    (hS : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) K) (hl : 0 < l) :
    0 < matrixDenominator (LinearMap.toMatrix c b S) *
      matrixDenominator (LinearMap.toMatrix b c φ) * l ∧
    l ∣ matrixDenominator (LinearMap.toMatrix c b S) *
      matrixDenominator (LinearMap.toMatrix b c φ) * l ∧
    matrixDenominator (LinearMap.toMatrix c b S) *
      matrixDenominator (LinearMap.toMatrix b c φ) * l ≤
      K ^ (Fintype.card ι * Fintype.card κ) *
        H ^ (Fintype.card κ * Fintype.card ι) * l := by
  exact ⟨Nat.mul_pos (Nat.mul_pos (matrixDenominator_pos _) (matrixDenominator_pos _)) hl,
    dvd_mul_left _ _,
    Nat.mul_le_mul_right l (Nat.mul_le_mul (matrixDenominator_le _ hS)
      (matrixDenominator_le _ hφ))⟩

theorem sectionCorrectedPolynomial_coefficient_grid
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) {l : ℕ} (hl : 0 < l) (α : σ →₀ ℕ)
    (hp : (b.baseChange ℝ).equivFun (coefficients p α) ∈ realDenominatorGrid l)
    (hq : (c.baseChange ℝ).equivFun (coefficients q α) ∈ realDenominatorGrid l) :
    (b.baseChange ℝ).equivFun (coefficients (sectionCorrectedPolynomial φ S p q) α) ∈
      realDenominatorGrid (matrixDenominator (LinearMap.toMatrix c b S) *
        matrixDenominator (LinearMap.toMatrix b c φ) * l) := by
  let D := matrixDenominator (LinearMap.toMatrix b c φ)
  let E := matrixDenominator (LinearMap.toMatrix c b S)
  have hinner : (c.baseChange ℝ).equivFun
      (φ.baseChange ℝ (coefficients p α) - coefficients q α) ∈
      realDenominatorGrid (D * l) := by
    rw [map_sub]
    exact realDenominatorGrid_sub (D * l) _ _
      (realified_linear_coordinate_grid b c φ l _ hp)
      (realDenominatorGrid_subset_of_dvd hl (dvd_mul_left l D) hq)
  have hcorr : (b.baseChange ℝ).equivFun
      (S.baseChange ℝ (φ.baseChange ℝ (coefficients p α) - coefficients q α)) ∈
      realDenominatorGrid (E * D * l) := by
    simpa only [mul_assoc] using realified_linear_coordinate_grid c b S (D * l) _ hinner
  rw [sectionCorrectedPolynomial_coefficients, map_sub]
  exact realDenominatorGrid_sub (E * D * l) _ _
    (realDenominatorGrid_subset_of_dvd hl (dvd_mul_left l (E * D)) hp) hcorr

end Modules

section LieModules

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sectionCorrectedPolynomial_coefficientBound
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    {H K : ℕ} (hφ : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ i j) H)
    (hS : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) K)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : CoefficientBound (b.baseChange ℝ) T A p)
    (hq : CoefficientBound (c.baseChange ℝ) T B q) :
    CoefficientBound (b.baseChange ℝ) T
      (A + (((Fintype.card κ : ℝ) + 1) * (K + 1)) *
        ((((Fintype.card ι : ℝ) + 1) * (H + 1)) * A + B))
      (sectionCorrectedPolynomial φ S p q) := by
  apply (coefficientBound_iff_norm _ T hT (by positivity) _).mpr
  intro α
  exact sectionCorrectedPolynomial_coefficient_norm b c φ S hφ hS p q T A B α
    ((coefficientBound_iff_norm _ T hT hA p).mp hp α)
    ((coefficientBound_iff_norm _ T hT hB q).mp hq α)

theorem sectionCorrectedPolynomial_coefficientGrid
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) {l : ℕ} (hl : 0 < l)
    (hp : CoefficientGrid (b.baseChange ℝ) l p)
    (hq : CoefficientGrid (c.baseChange ℝ) l q) :
    CoefficientGrid (b.baseChange ℝ)
      (matrixDenominator (LinearMap.toMatrix c b S) *
        matrixDenominator (LinearMap.toMatrix b c φ) * l)
      (sectionCorrectedPolynomial φ S p q) := by
  intro α
  exact sectionCorrectedPolynomial_coefficient_grid b c φ S p q hl α (hp α) (hq α)

end LieModules

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

noncomputable def positiveUnivariate (v : Fin s → V) : VectorPolynomial Unit ℚ V :=
  ∑ d, monomial (Finsupp.single () (d.val + 1)) (v d)

theorem positiveUnivariate_coefficient (v : Fin s → V) (d : Fin s) :
    coefficients (positiveUnivariate v) (Finsupp.single () (d.val + 1)) = v d := by
  classical
  simp only [positiveUnivariate, map_sum, Finsupp.finsetSum_apply, coefficients_monomial]
  rw [Finset.sum_eq_single d]
  · simp only [Finsupp.single_eq_same]
  · intro j _ hj
    apply Finsupp.single_eq_of_ne
    intro heq
    apply hj
    apply Fin.ext
    have h := congrArg (fun α : Unit →₀ ℕ => α ()) heq
    simp only [Finsupp.single_eq_same] at h
    omega
  · simp

theorem positiveUnivariate_coefficient_eq_zero (v : Fin s → V) (α : Unit →₀ ℕ)
    (hα : ∀ d : Fin s, Finsupp.single () (d.val + 1) ≠ α) :
    coefficients (positiveUnivariate v) α = 0 := by
  classical
  simp only [positiveUnivariate, map_sum, Finsupp.finsetSum_apply, coefficients_monomial]
  exact Finset.sum_eq_zero (fun d _ => Finsupp.single_eq_of_ne (hα d).symm)

theorem positiveUnivariate_zero (v : Fin s → V) : coefficients (positiveUnivariate v) 0 = 0 := by
  apply positiveUnivariate_coefficient_eq_zero
  intro d h
  have h' := congrArg (fun α : Unit →₀ ℕ => α ()) h
  simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h'
  omega

theorem positiveUnivariate_coefficients_mem (v : Fin s → V) (U : (Unit →₀ ℕ) → Submodule ℚ V)
    (hv : ∀ d, v d ∈ U (Finsupp.single () (d.val + 1))) :
    ∀ α, coefficients (positiveUnivariate v) α ∈ U α := by
  intro α
  by_cases hα : ∃ d : Fin s, Finsupp.single () (d.val + 1) = α
  · obtain ⟨d, rfl⟩ := hα
    rw [positiveUnivariate_coefficient]
    exact hv d
  · rw [positiveUnivariate_coefficient_eq_zero v α (by simpa only [not_exists] using hα)]
    exact (U α).zero_mem

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

theorem positiveUnivariate_coefficientBound (b : Basis ι ℝ L) (v : Fin s → L)
    (T : Unit → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ d, ‖b.equivFun (v d)‖ ≤ M / monomialScale T (Finsupp.single () (d.val + 1))) :
    CoefficientBound b T M (positiveUnivariate v) := by
  apply (coefficientBound_iff_norm b T hT hM _).mpr
  intro α
  by_cases hα : ∃ d : Fin s, Finsupp.single () (d.val + 1) = α
  · obtain ⟨d, rfl⟩ := hα
    rw [positiveUnivariate_coefficient]
    exact hv d
  · rw [positiveUnivariate_coefficient_eq_zero v α (by simpa only [not_exists] using hα),
      map_zero, norm_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem positiveUnivariate_coefficientGrid (b : Basis ι ℝ L) (v : Fin s → L) (l : ℕ)
    (hv : ∀ d, b.equivFun (v d) ∈ realDenominatorGrid l) :
    CoefficientGrid b l (positiveUnivariate v) := by
  intro α
  by_cases hα : ∃ d : Fin s, Finsupp.single () (d.val + 1) = α
  · obtain ⟨d, rfl⟩ := hα
    rw [positiveUnivariate_coefficient]
    simpa only [Basis.equivFun_apply] using hv d
  · rw [positiveUnivariate_coefficient_eq_zero v α (by simpa only [not_exists] using hα)]
    refine ⟨0, ?_⟩
    ext i
    simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module

variable {σ ι V : Type*}

theorem coordinate_scalarAffine
    [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]
    (f : V →ₗ[ℝ] ℝ) (r : ℚ) (h : σ → ℚ) (P : VectorPolynomial σ ℚ V) :
    coordinate f.toAddMonoidHom (weightedDilation (fun _ : σ => 1) r (translate h P)) =
      realAxisAffinePullback (fun i => (h i : ℝ)) (fun _ => (r : ℝ)) (coordinate f.toAddMonoidHom P) := by
  apply MvPolynomial.funext
  intro x
  have harg : (fun i => MvPolynomial.aeval x (scalarAffinePolynomial r h i)) =
      (fun i => (h i : ℝ) + (r : ℝ) * x i) := by
    funext i
    simp [scalarAffinePolynomial]
  rw [← coordinate_eval₂ f x, ← substitute_scalarAffinePolynomial, eval₂_substitute,
    harg, coordinate_eval₂, realAxisAffinePullback_eval]

theorem CoefficientBound.scalarAffine [Fintype σ]
    [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V] [IsScalarTower ℚ ℝ V]
    (b : Basis ι ℝ V) (T A : σ → ℝ) (hT : ∀ i, 0 < T i) (hA : ∀ i, 0 < A i)
    {M B : ℝ} {s : ℕ} {P : VectorPolynomial σ ℚ V}
    (hP : CoefficientBound b T M P) (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) s P) (r : ℚ) (h : σ → ℚ)
    (hphysical : ∀ i, |(h i : ℝ)| + |(r : ℝ)| * A i ≤ B * T i) :
    CoefficientBound b A (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M * B ^ s)
      (weightedDilation (fun _ : σ => 1) r (translate h P)) := by
  intro α i
  let Q := coordinate (b.coord i).toAddMonoidHom P
  have hQdeg : Q.totalDegree ≤ s := (degreeLE_one_iff_basis_totalDegree b s P).mp hdegree i
  have hQcoeff : ∀ β, |Q.coeff β| ≤ M / monomialScale T β := by
    intro β
    simp only [Q, coeff_coordinate]
    change |b.repr (coefficients P β) i| ≤ M / monomialScale T β
    exact hP β i
  have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s := by
    exact_mod_cast polynomial_support_card_le Q hQdeg
  have hbound := realAxisAffinePullback_coeff_bound T A (fun j => (h j : ℝ)) (fun _ => (r : ℝ))
    hT hA Q hB hQcoeff hphysical hQdeg α
  have heq := congrArg (fun q : MvPolynomial σ ℝ => q.coeff α) (coordinate_scalarAffine (b.coord i) r h P)
  rw [coeff_coordinate] at heq
  change (b.coord i) (coefficients (weightedDilation (fun _ : σ => 1) r (translate h P)) α) = _ at heq
  change |(b.coord i) (coefficients (weightedDilation (fun _ : σ => 1) r (translate h P)) α)| ≤ _
  rw [heq]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos A hA α).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hM)
    (pow_nonneg (zero_le_one.trans hB) s)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_outer_polynomial_product_bounds (s a k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ qs rs : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
        qs.length ≤ k → rs.length ≤ k →
        (∀ q ∈ qs, q.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
        (∀ r ∈ rs, r.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
        (∀ q ∈ qs, CoefficientBound (b.baseChange ℝ) (fun _ => 1)
          (Real.exp ((p + 2) ^ a)) q.coord) →
        (∀ r ∈ rs, CoefficientGrid (b.baseChange ℝ) l r.coord) →
        CoefficientBound (b.baseChange ℝ) (fun _ => 1)
          (Real.exp ((p + C) ^ C)) qs.prod.coord ∧
        CoefficientGrid (b.baseChange ℝ) m rs.reverse.prod.coord := by
  obtain ⟨Cs, hCs, hslow⟩ := exists_formal_polynomial_product_bound s a k
  obtain ⟨Cr, hCr, hrat⟩ := exists_formal_polynomial_product_grid s k
  refine ⟨max Cs Cr, hCs.trans (le_max_left _ _), ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  have hbs : (p + Cs) ^ Cs ≤ (p + (max Cs Cr : ℕ)) ^ max Cs Cr :=
    shifted_power_self_mono hp (by omega) (le_max_left _ _)
  have hbr : (p + Cr) ^ Cr ≤ (p + (max Cs Cr : ℕ)) ^ max Cs Cr :=
    shifted_power_self_mono hp (by omega) (le_max_right _ _)
  obtain ⟨m, hm, hmp, hlm, hgrid⟩ := hrat F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hbr), hlm, ?_⟩
  intro qs rs hqs hrs hqa hra hqb hrb
  constructor
  · have h := hslow F b ω hF H p hH hp hι hσ hHp hstructure
      (fun _ => 1) (fun _ => zero_lt_one) qs hqs hqa hqb
    intro α i
    exact (h α i).trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr hbs) (monomialScale_pos (fun _ => 1) (fun _ => zero_lt_one) α).le)
  · exact hgrid rs.reverse (by simpa only [List.length_reverse] using hrs)
      (fun r hr => hra r (List.mem_reverse.mp hr))
      (fun r hr => hrb r (List.mem_reverse.mp hr))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealCoordinateFunctionals
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {V I J : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def realifyCoordinateMap (ℓ : V →ₗ[ℚ] (J → ℚ)) :
    (ℝ ⊗[ℚ] V) →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi (fun j => realifyFunctional ((LinearMap.proj j).comp ℓ))

noncomputable def coordinateFunctionalMatrix (b : Basis I ℚ V)
    (ℓ : V →ₗ[ℚ] (J → ℚ)) : Matrix J I ℚ := fun j i => ℓ (b i) j

theorem realifyCoordinateMap_tmul (ℓ : V →ₗ[ℚ] (J → ℚ)) (a : ℝ) (v : V) (j : J) :
    realifyCoordinateMap ℓ (a ⊗ₜ[ℚ] v) j = a * (ℓ v j : ℝ) :=
  realifyFunctional_tmul ((LinearMap.proj j).comp ℓ) a v

theorem realifyCoordinateMap_comp {W : Type*} [AddCommGroup W] [Module ℚ W]
    (ℓ : W →ₗ[ℚ] (J → ℚ)) (f : V →ₗ[ℚ] W) (x : ℝ ⊗[ℚ] V) :
    realifyCoordinateMap (ℓ.comp f) x = realifyCoordinateMap ℓ (f.baseChange ℝ x) := by
  funext j
  exact realifyFunctional_comp ((LinearMap.proj j).comp ℓ) f x

theorem realifyCoordinateMap_eq_matrix [Fintype I] (b : Basis I ℚ V)
    (ℓ : V →ₗ[ℚ] (J → ℚ)) (x : ℝ ⊗[ℚ] V) :
    realifyCoordinateMap ℓ x =
      (fun j i => (coordinateFunctionalMatrix b ℓ j i : ℝ)) *ᵥ
        (b.baseChange ℝ).equivFun x := by
  classical
  have h : (realifyCoordinateMap ℓ).comp (b.baseChange ℝ).equivFun.symm.toLinearMap =
      Matrix.mulVecLin (fun j i => (coordinateFunctionalMatrix b ℓ j i : ℝ)) := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    change realifyCoordinateMap ℓ ((b.baseChange ℝ).equivFun.symm (Pi.single i 1)) =
      Matrix.of (fun j k => (coordinateFunctionalMatrix b ℓ j k : ℝ)) *ᵥ Pi.single i 1
    rw [Basis.equivFun_symm_single, Matrix.mulVec_single_one, Basis.baseChange_apply]
    funext j
    rw [realifyCoordinateMap_tmul, one_mul]
    rfl
  have hx := DFunLike.congr_fun h ((b.baseChange ℝ).equivFun x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hx
  exact hx.trans (Matrix.mulVecLin_apply _ _)

theorem realifyCoordinateMap_norm_bound [Fintype I] [Fintype J]
    (b : Basis I ℚ V) (ℓ : V →ₗ[ℚ] (J → ℚ)) {H : ℕ}
    (hℓ : ∀ j i, RationalHeightLE (ℓ (b i) j) H) (x : ℝ ⊗[ℚ] V) :
    ‖realifyCoordinateMap ℓ x‖ ≤
      ((Fintype.card I : ℝ) + 1) * (H + 1) * ‖(b.baseChange ℝ).equivFun x‖ := by
  rw [realifyCoordinateMap_eq_matrix b ℓ x]
  exact norm_matrix_mulVec_le _ (H : ℝ≥0) (fun j i => (hℓ j i).abs_real_le) _

theorem realifyCoordinateMap_grid [Fintype I] [Fintype J]
    (b : Basis I ℚ V) (ℓ : V →ₗ[ℚ] (J → ℚ)) (l : ℕ) (x : ℝ ⊗[ℚ] V)
    (hx : (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    realifyCoordinateMap ℓ x ∈
      realDenominatorGrid (matrixDenominator (coordinateFunctionalMatrix b ℓ) * l) := by
  rw [realifyCoordinateMap_eq_matrix b ℓ x]
  exact real_matrix_denominator_grid (coordinateFunctionalMatrix b ℓ) l _ hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalInductionTerminal
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace VectorPolynomial

variable {σ κ K L : Type*} [AddCommGroup K] [Module ℝ K]
  [LieRing L] [LieAlgebra ℚ L]

noncomputable def basisPolynomialLift (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    K →ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) := b.constr ℝ S

@[simp] theorem basisPolynomialLift_basis (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : κ) :
    basisPolynomialLift b S (b k) = S k := b.constr_basis ℝ S k

variable [Fintype κ]

theorem basisPolynomialLift_coefficients (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (x : K) (α : σ →₀ ℕ) :
    coefficients (basisPolynomialLift b S x) α =
      ∑ k, b.equivFun x k • coefficients (S k) α := by
  classical
  change realCoefficient α (b.constr ℝ S x) = _
  rw [Basis.constr_apply_fintype (S := ℝ)]
  simp only [map_sum, map_smul, realCoefficient_apply]

theorem realLinearPolynomial_mem_of_basis (b : Basis κ ℝ K)
    (S : K →ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (W : (σ →₀ ℕ) → Submodule ℝ (ℝ ⊗[ℚ] L))
    (h : ∀ k α, coefficients (S (b k)) α ∈ W α) (x : K) (α : σ →₀ ℕ) :
    coefficients (S x) α ∈ W α := by
  classical
  change ((realCoefficient α).comp S) x ∈ W α
  rw [← b.sum_repr x, map_sum]
  apply (W α).sum_mem
  intro k _
  rw [map_smul]
  exact (W α).smul_mem _ (h k α)

theorem basisPolynomialLift_mem (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (W : (σ →₀ ℕ) → Submodule ℝ (ℝ ⊗[ℚ] L))
    (h : ∀ k α, coefficients (S k) α ∈ W α) (x : K) (α : σ →₀ ℕ) :
    coefficients (basisPolynomialLift b S x) α ∈ W α :=
  realLinearPolynomial_mem_of_basis b (basisPolynomialLift b S) W
    (fun k α => by rw [basisPolynomialLift_basis]; exact h k α) x α

theorem basisPolynomialLift_residual (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (I : K →ₗ[ℝ] ℝ ⊗[ℚ] L)
    (W : Submodule ℝ (ℝ ⊗[ℚ] L))
    (h : ∀ k α, coefficients (S k - monomial 0 (I (b k))) α ∈ W)
    (x : K) (α : σ →₀ ℕ) :
    coefficients (basisPolynomialLift b S x - monomial 0 (I x)) α ∈ W := by
  let D : K →ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
    basisPolynomialLift b S - (realMonomial 0).comp I
  have hD : ∀ k β, coefficients (D (b k)) β ∈ W := by
    intro k β
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, realMonomial_apply,
      basisPolynomialLift_basis]
    exact h k β
  have hx := realLinearPolynomial_mem_of_basis b D (fun _ => W) hD x α
  simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, realMonomial_apply] at hx
  exact hx

theorem basisPolynomialLift_shiftedGraded {ι : Type*} (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (w : ι → ℕ) (v : σ → ℕ) (r : ℕ)
    (h : ∀ k, S k ∈ shiftedGradedPolynomialSubmodule e w v r) (x : K) :
    basisPolynomialLift b S x ∈ shiftedGradedPolynomialSubmodule e w v r := by
  intro α
  let W := fun β : σ →₀ ℕ => LinearMap.ker
    (basisGradeProjection e w (Finsupp.weight v β + r) - LinearMap.id)
  have hm := basisPolynomialLift_mem b S W (fun k β => by
    change basisGradeProjection e w (Finsupp.weight v β + r) (coefficients (S k) β) -
      coefficients (S k) β = 0
    exact sub_eq_zero.mpr (h k β)) x α
  exact sub_eq_zero.mp hm

theorem basisPolynomialLift_coefficientBound {ι : Type*} (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (T : σ → ℝ) (M : ℝ)
    (h : ∀ k, CoefficientBound e T M (S k)) (x : K) :
    CoefficientBound e T ((Fintype.card κ : ℝ) * M * ‖b.equivFun x‖)
      (basisPolynomialLift b S x) := by
  classical
  intro α i
  rw [basisPolynomialLift_coefficients]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  calc
    |∑ k, b.equivFun x k * e.repr (coefficients (S k) α) i| ≤
        ∑ k, |b.equivFun x k * e.repr (coefficients (S k) α) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : κ, ‖b.equivFun x‖ * (M / monomialScale T α) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (b.equivFun x) k) (h k α i)
        (abs_nonneg _) (norm_nonneg _)
    _ = ((Fintype.card κ : ℝ) * M * ‖b.equivFun x‖) / monomialScale T α := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem basisPolynomialLift_coefficientGrid {ι : Type*} (b : Basis κ ℝ K)
    (R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (l m : ℕ) (hR : ∀ k, CoefficientGrid e m (R k))
    (x : K) (hx : b.equivFun x ∈ realDenominatorGrid l) :
    CoefficientGrid e (m * l) (basisPolynomialLift b R x) := by
  intro α
  have h := realDenominatorGrid_linear_combination l m (b.equivFun x)
    (fun k i => e.repr (coefficients (R k) α) i) hx (fun k => hR k α)
  convert h using 1
  ext i
  rw [basisPolynomialLift_coefficients]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Finset.sum_apply, Pi.smul_apply]

end VectorPolynomial

namespace NilpotentLieBCHGroup

variable {σ κ K L : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥}

theorem PolynomialLiftSystemMod.extend_basis (b : Basis κ ℝ K)
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (h : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R) :
    PolynomialLiftSystemMod (V.restrictScalars ℚ) P
      (basisPolynomialLift b S) (basisPolynomialLift b R) := by
  let D := basisPolynomialLift b S -
    (dualAdjointRealLinearEquiv P).toLinearMap.comp (basisPolynomialLift b R)
  intro x α
  apply realLinearPolynomial_mem_of_basis b D (fun _ => V) _ x α
  intro k β
  change coefficients (basisPolynomialLift b S (b k) -
    dualAdjoint P (basisPolynomialLift b R (b k))) β ∈ V
  rw [basisPolynomialLift_basis, basisPolynomialLift_basis]
  exact h k β

omit [Fintype κ] in
theorem basisPolynomialLift_adjoint (b : Basis κ ℝ K) (A : PolynomialGroup σ hnil)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    basisPolynomialLift b (fun k => dualAdjoint A (S k)) =
      (dualAdjointRealLinearEquiv A).toLinearMap.comp (basisPolynomialLift b S) := by
  apply b.ext
  intro k
  simp only [basisPolynomialLift_basis, LinearMap.comp_apply,
    LinearEquiv.coe_coe, dualAdjointRealLinearEquiv_apply]

theorem basisPolynomialLift_adjoint_residual (b : Basis κ ℝ K)
    (A : PolynomialGroup σ hnil) (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (I : K →ₗ[ℝ] ℝ ⊗[ℚ] L) (W : Submodule ℝ (ℝ ⊗[ℚ] L))
    (h : ∀ k α, coefficients (dualAdjoint A (S k) - monomial 0 (I (b k))) α ∈ W)
    (x : K) (α : σ →₀ ℕ) :
    coefficients (dualAdjoint A (basisPolynomialLift b S x) - monomial 0 (I x)) α ∈ W := by
  have hx := basisPolynomialLift_residual b (fun k => dualAdjoint A (S k)) I W h x α
  rw [basisPolynomialLift_adjoint] at hx
  exact hx

end NilpotentLieBCHGroup

theorem real_bracket_mem_of_basis {κ K L : Type*} [Fintype κ]
    [AddCommGroup K] [Module ℝ K] [LieRing L] [LieAlgebra ℝ L]
    (b : Basis κ ℝ K) (I : K →ₗ[ℝ] L) (W : Submodule ℝ L) (p : L)
    (h : ∀ k, ⁅p, I (b k)⁆ ∈ W) (x : K) : ⁅p, I x⁆ ∈ W := by
  classical
  rw [← b.sum_repr x, map_sum, lie_sum]
  apply W.sum_mem
  intro k _
  rw [map_smul, lie_smul]
  exact W.smul_mem _ (h k)

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype κ] {s : ℕ}

structure FormalInductionState (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L)
    (w : μ → ℕ) (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (e : Basis κ ℚ K) (T : σ → ℝ) (j : ℕ) (p : ℝ) where
  P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot
  S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)
  R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)
  small : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)
  rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)
  k : σ → κ → ℝ
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp p
  constant_zero : coefficients P.coord 0 = 0
  mem_U : ∀ α, coefficients P.coord α ∈ U
  graded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
  horizontal : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K.baseChange ℝ
  lower_log : ∀ α d, 2 ≤ d → d < j →
    basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V.baseChange ℝ
  lower_bracket : ∀ d < j - 1, ∀ z α,
    ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), (1 : ℝ) ⊗ₜ[ℚ] (e z : L)⁆ ∈ V.baseChange ℝ
  lift_system : PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P S R
  derivative_system : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P small rational
    (fun i => basisPolynomialLift (Pi.basisFun ℝ κ) S (k i))
  S_shift : ∀ z, S z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1
  R_shift : ∀ z, R z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1
  small_shift : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1
  rational_shift : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1
  S_remainder : ∀ z α, coefficients (S z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
    V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule
  R_remainder : ∀ z α, coefficients (R z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
    V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule
  small_remainder : ∀ i α, coefficients (small i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule
  rational_remainder : ∀ i α, coefficients (rational i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule
  S_bound : ∀ z, CoefficientBound (b.baseChange ℝ) T (Real.exp p) (S z)
  R_grid : ∀ z, CoefficientGrid (b.baseChange ℝ) denominator (R z)
  small_bound : ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp p / T i) (small i)
  rational_grid : ∀ i, CoefficientGrid (b.baseChange ℝ) denominator (rational i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}

def FormalCorrectionProperty (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L)
    (w : μ → ℕ) (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (g : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot) : Prop :=
  (∀ α, coefficients g.coord α ∈ U) ∧
    g.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
    coefficients g.coord 0 = 0

structure FormalInductionRun (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L)
    (w : μ → ℕ) (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (eK : Basis κ ℚ K) (T : σ → ℝ)
    (original : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot) (r : ℕ) (q : ℝ) where
  state : F.FormalInductionState b w U V K eK T (2 + r) q
  left : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
  right : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp ((r + 1 : ℝ) * q)
  state_denominator_dvd : state.denominator ∣ denominator
  left_length : left.length = 2 * r
  right_length : right.length = 2 * r
  left_good : ∀ g ∈ left, F.FormalCorrectionProperty b w U g
  right_good : ∀ g ∈ right, F.FormalCorrectionProperty b w U g
  left_bound : ∀ g ∈ left, CoefficientBound (b.baseChange ℝ) T (Real.exp q) g.coord
  right_grid : ∀ g ∈ right, CoefficientGrid (b.baseChange ℝ) denominator g.coord
  factorization : left.prod * state.P * right.prod = original

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s j : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
  {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L}
  {eK : Basis κ ℚ K} {T : σ → ℝ} {p q : ℝ}

noncomputable def FormalInductionState.enlarge
    (X : F.FormalInductionState b w U V K eK T j p) (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.FormalInductionState b w U V K eK T j q :=
  { X with
    denominator_bound := X.denominator_bound.trans (Real.exp_le_exp.mpr hpq)
    S_bound := fun z => (X.S_bound z).mono _ T hT (Real.exp_le_exp.mpr hpq)
    small_bound := fun i => (X.small_bound i).mono _ T hT
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hpq) (hT i).le) }

@[simp] theorem FormalInductionState.enlarge_P
    (X : F.FormalInductionState b w U V K eK T j p) (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    (X.enlarge hpq hT).P = X.P := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {L μ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]

structure FormalStageGeometry (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V)) (j H : ℕ) where
  bracketSpace : Submodule ℚ L
  currentSpace : Submodule ℚ L
  bracketRank : ℕ
  currentRank : ℕ
  bracketBasis : Basis (Fin bracketRank) ℚ bracketSpace
  currentBasis : Basis (Fin currentRank) ℚ currentSpace
  bracket_grade : ∀ x ∈ bracketSpace.baseChange ℝ,
    basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x
  bracket_U : bracketSpace.baseChange ℝ ≤ U.toSubmodule
  bracket_K : j = 2 → bracketSpace.baseChange ℝ ≤ K.baseChange ℝ
  bracket_V : 2 < j → bracketSpace.baseChange ℝ ≤ V.baseChange ℝ
  bracket_complete : ∀ x ∈ U,
    basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x →
    (j = 2 → x ∈ K.baseChange ℝ) → (2 < j → x ∈ V.baseChange ℝ) →
    x ∈ bracketSpace.baseChange ℝ
  current_grade : ∀ x ∈ currentSpace.baseChange ℝ,
    basisGradeProjection (b.baseChange ℝ) w j x = x
  current_U : currentSpace.baseChange ℝ ≤ U.toSubmodule
  current_projection : ∀ x ∈ U, basisGradeProjection (b.baseChange ℝ) w j x ∈ currentSpace.baseChange ℝ
  bracket_matrix_height : ∀ i z,
    RationalHeightLE (bracketSystemMatrix bracketBasis f (fun z => (eK z : L)) i z) H
  current_matrix_height : ∀ i z, RationalHeightLE (subspaceQuotientMatrix currentBasis f i z) H
  bracket_basis_height : ∀ i z, RationalHeightLE (b.repr (bracketBasis z : L) i) H
  current_basis_height : ∀ i z, RationalHeightLE (b.repr (currentBasis z : L) i) H

theorem FormalInductionState.bracket_source {s j H : ℕ}
    {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
    {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L}
    {eK : Basis κ ℚ K} {f : Basis ι ℚ (L ⧸ V)} {T : σ → ℝ} {p : ℝ}
    (X : F.FormalInductionState b w U V K eK T j p)
    (G : FormalStageGeometry b w U V K eK f j H)
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule) (hj : 2 ≤ j) :
    ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients X.P.coord α) ∈
      G.bracketSpace.baseChange ℝ := by
  intro α
  apply G.bracket_complete _ (hU _ _ (X.mem_U α))
  · exact basisCoordinateProjection_idempotent (b.baseChange ℝ) {i | w i = j - 1} _
  · intro hj2
    subst j
    exact X.horizontal α
  · intro hj2
    exact X.lower_log α (j - 1) (by omega) (by omega)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
  {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L}
  {eK : Basis κ ℚ K} {T : σ → ℝ}

noncomputable def FormalInductionRun.start {p : ℝ}
    (X : F.FormalInductionState b w U V K eK T 2 p) :
    F.FormalInductionRun b w U V K eK T X.P 0 p where
  state := X
  left := []
  right := []
  denominator := X.denominator
  denominator_pos := X.denominator_pos
  denominator_bound := by simpa using X.denominator_bound
  state_denominator_dvd := dvd_refl _
  left_length := by simp
  right_length := by simp
  left_good := by simp
  right_good := by simp
  left_bound := by simp
  right_grid := by simp
  factorization := by simp

noncomputable def FormalInductionRun.extend
    {original : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot} {r : ℕ} {q q' : ℝ}
    (W : F.FormalInductionRun b w U V K eK T original r q)
    (hq : q ≤ q') (hT : ∀ i, 0 < T i)
    (Y : F.FormalInductionState b w U V K eK T (2 + (r + 1)) q')
    (A₁ A₂ B₁ B₂ : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hfactor : (A₁ * A₂) * Y.P * (B₂ * B₁) = W.state.P)
    (hA₁ : F.FormalCorrectionProperty b w U A₁)
    (hA₂ : F.FormalCorrectionProperty b w U A₂)
    (hB₁ : F.FormalCorrectionProperty b w U B₁)
    (hB₂ : F.FormalCorrectionProperty b w U B₂)
    (hA₁bound : CoefficientBound (b.baseChange ℝ) T (Real.exp q') A₁.coord)
    (hA₂bound : CoefficientBound (b.baseChange ℝ) T (Real.exp q') A₂.coord)
    (hB₁grid : CoefficientGrid (b.baseChange ℝ) Y.denominator B₁.coord)
    (hB₂grid : CoefficientGrid (b.baseChange ℝ) Y.denominator B₂.coord) :
    F.FormalInductionRun b w U V K eK T original (r + 1) q' := by
  refine {
    state := Y
    left := W.left ++ [A₁, A₂]
    right := [B₂, B₁] ++ W.right
    denominator := W.denominator * Y.denominator
    denominator_pos := Nat.mul_pos W.denominator_pos Y.denominator_pos
    denominator_bound := ?_
    state_denominator_dvd := dvd_mul_left _ _
    left_length := ?_
    right_length := ?_
    left_good := ?_
    right_good := ?_
    left_bound := ?_
    right_grid := ?_
    factorization := ?_ }
  · have hmul : (r + 1 : ℝ) * q ≤ (r + 1 : ℝ) * q' :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    calc
      ((W.denominator * Y.denominator : ℕ) : ℝ) =
          (W.denominator : ℝ) * (Y.denominator : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp ((r + 1 : ℝ) * q') * Real.exp q' :=
        mul_le_mul (W.denominator_bound.trans (Real.exp_le_exp.mpr hmul))
          Y.denominator_bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((r + 1 + 1 : ℝ) * q') := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (((r + 1 : ℕ) + 1 : ℝ) * q') := by push_cast; rfl
  · simp only [List.length_append, List.length_cons, List.length_nil, W.left_length]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, W.right_length]
    omega
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | rfl | rfl
    · exact W.left_good g hg
    · exact hA₁
    · exact hA₂
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · exact hB₂
    · exact hB₁
    · exact W.right_good g hg
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | rfl | rfl
    · exact (W.left_bound g hg).mono _ T hT (Real.exp_le_exp.mpr hq)
    · exact hA₁bound
    · exact hA₂bound
  · intro g hg α
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · exact realDenominatorGrid_subset_of_dvd Y.denominator_pos
        (dvd_mul_left _ _) (hB₂grid α)
    · exact realDenominatorGrid_subset_of_dvd Y.denominator_pos
        (dvd_mul_left _ _) (hB₁grid α)
    · exact realDenominatorGrid_subset_of_dvd W.denominator_pos
        (dvd_mul_right _ _) (W.right_grid g hg α)
  · have h : W.left.prod * ((A₁ * A₂) * Y.P * (B₂ * B₁)) * W.right.prod = original := by
      rw [hfactor]
      exact W.factorization
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem FormalCorrectionProperty.mul
    {L μ σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
    {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} (hgraded : BasisHomogeneousBrackets b w)
    {A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot}
    (hA : F.FormalCorrectionProperty b w U A) (hB : F.FormalCorrectionProperty b w U B) :
    F.FormalCorrectionProperty b w U (A * B) := by
  refine ⟨?_, ?_, ?_⟩
  · let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
      { U.toSubmodule.restrictScalars ℚ with lie_mem' := U.lie_mem }
    exact lieBCH_mem (coefficientLieSubalgebra Uq) s hA.1 hB.1
  · exact lieBCH_mem
      (gradedPolynomialSubalgebra (b.baseChange ℝ) w (hgraded.baseChange b w) (fun _ : σ => 1))
      s hA.2.1 hB.2.1
  · have h := eval_lieBCH (fun _ : σ => (0 : ℚ)) s A.coord B.coord
    simp only [eval_zero_eq_coefficient, hA.2.2, hB.2.2] at h
    change coefficients (lieBCH s A.coord B.coord) 0 = 0
    rw [h]
    change ((1 : F.realification.Group) * 1).coord = 0
    rw [one_mul]
    rfl

theorem FormalCorrectionProperty.list_prod
    {L μ σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
    {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} (hgraded : BasisHomogeneousBrackets b w)
    (rs : List (PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot))
    (hrs : ∀ r ∈ rs, F.FormalCorrectionProperty b w U r) :
    F.FormalCorrectionProperty b w U rs.prod := by
  induction rs with
  | nil =>
    refine ⟨?_, (gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)).zero_mem, ?_⟩
    · intro α
      change coefficients (0 : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈ U
      simp only [map_zero, Finsupp.zero_apply, zero_mem]
    · change coefficients (0 : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0
      simp only [map_zero, Finsupp.zero_apply]
  | cons r rs ih =>
    exact (hrs r List.mem_cons_self).mul hgraded (ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)))

theorem exists_formal_induction_run_product_controls (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w)
    {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L} {eK : Basis κ ℚ K}
    {T : σ → ℝ} (_hT : ∀ i, 0 < T i)
    {original : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot}
    {r : ℕ} (_hr : r ≤ s) {q : ℝ}
    (W : F.FormalInductionRun b w U V K eK T original r q)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hStructure : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    {p : ℝ} (_hp : 0 ≤ p) (_hqp : q ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hDenom : (W.denominator : ℝ) ≤ Real.exp p),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ W.denominator ∣ m ∧
      CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) W.left.prod.coord ∧
      CoefficientGrid (b.baseChange ℝ) m W.right.prod.coord ∧
      F.FormalCorrectionProperty b w U W.left.prod ∧
      F.FormalCorrectionProperty b w U W.right.prod := by
  obtain ⟨A, hA, hslow⟩ := exists_formal_polynomial_product_bound s 1 (2 * s)
  obtain ⟨B, hB, hgrid⟩ := exists_formal_polynomial_product_grid s (2 * s)
  let C := max A B
  refine ⟨C, hA.trans (Nat.le_max_left A B), ?_⟩
  intro L μ κ σ _ _ _ _ _ F b w hF hgraded U V K eK T hT original r hr q W H hH hStructure
    p hp hqp hμ hσ hHp hDenom
  have hAC : (p + A) ^ A ≤ (p + C) ^ C :=
    shifted_power_self_mono hp (by omega) (Nat.le_max_left A B)
  have hBC : (p + B) ^ B ≤ (p + C) ^ C :=
    shifted_power_self_mono hp (by omega) (Nat.le_max_right A B)
  have hleft : CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + A) ^ A)) W.left.prod.coord := by
    apply hslow F b w hF H p hH hp hμ hσ hHp hStructure T hT W.left
    · rw [W.left_length]
      exact Nat.mul_le_mul_left 2 hr
    · intro x hx
      exact F.gradedPolynomial_mem_adapted b w hF (fun _ => 1) x.coord (W.left_good x hx).2.1
    · intro x hx
      apply (W.left_bound x hx).mono _ T hT (Real.exp_le_exp.mpr ?_)
      simpa only [pow_one] using hqp.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨m, hm, hmp, hdm, hproducts⟩ :=
    hgrid F b w hF H p hH hp hμ hσ hHp hStructure W.denominator W.denominator_pos hDenom
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hBC), hdm,
    hleft.mono _ T hT (Real.exp_le_exp.mpr hAC), ?_,
    FormalCorrectionProperty.list_prod hgraded W.left W.left_good,
    FormalCorrectionProperty.list_prod hgraded W.right W.right_good⟩
  apply hproducts W.right
  · rw [W.right_length]
    exact Nat.mul_le_mul_left 2 hr
  · intro x hx
    exact F.gradedPolynomial_mem_adapted b w hF (fun _ => 1) x.coord (W.right_good x hx).2.1
  · exact W.right_grid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
  {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L}
  {eK : Basis κ ℚ K} {T : σ → ℝ} {q : ℝ}
  {original : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot}

theorem FormalInductionRun.terminal_lower_log
    (W : F.FormalInductionRun b w U V K eK T original (s - 1) q)
    (hs : 2 ≤ s) (α : σ →₀ ℕ) (d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s) :
    basisGradeProjection (b.baseChange ℝ) w d (coefficients W.state.P.coord α) ∈ V.baseChange ℝ :=
  W.state.lower_log α d hd (by omega)

theorem FormalInductionRun.terminal_lower_bracket
    (W : F.FormalInductionRun b w U V K eK T original (s - 1) q)
    (hs : 2 ≤ s) (d : ℕ) (hd : d < s) (z : κ) (α : σ →₀ ℕ) :
    ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients W.state.P.coord α),
      (1 : ℝ) ⊗ₜ[ℚ] (eK z : L)⁆ ∈ V.baseChange ℝ :=
  W.state.lower_bracket d (by omega) z α

theorem FormalInductionRun.terminal_remainders
    (W : F.FormalInductionRun b w U V K eK T original (s - 1) q) (hs : 2 ≤ s) :
    (∀ z α, coefficients (W.state.S z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (eK z : L))) α ∈ V.baseChange ℝ) ∧
    (∀ z α, coefficients (W.state.R z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (eK z : L))) α ∈ V.baseChange ℝ) ∧
    (∀ i α, coefficients (W.state.small i) α ∈ V.baseChange ℝ) ∧
    (∀ i α, coefficients (W.state.rational i) α ∈ V.baseChange ℝ) := by
  have hindex : 2 + (s - 1) = s + 1 := by omega
  have hspace : V.baseChange ℝ ⊔ (F.realLayer (2 + (s - 1))).toSubmodule = V.baseChange ℝ := by
    rw [hindex, F.realLayer_terminal]
    exact sup_bot_eq _
  exact ⟨fun z α => hspace ▸ W.state.S_remainder z α,
    fun z α => hspace ▸ W.state.R_remainder z α,
    fun i α => hspace ▸ W.state.small_remainder i α,
    fun i α => hspace ▸ W.state.rational_remainder i α⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealCoordinateImageSpan
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {V J B : Type*} [AddCommGroup V] [Module ℚ V]

theorem coordinateImage_eq_span (U : Submodule ℚ V) (g : J → V)
    (hg : Submodule.span ℚ (Set.range g) = U) (ℓ : V →ₗ[ℚ] (B → ℚ)) :
    U.map ℓ = Submodule.span ℚ (Set.range (fun j => ℓ (g j))) := by
  rw [← hg, Submodule.map_span, ← Set.range_comp]
  rfl

theorem realifyCoordinateMap_image_eq_span (U : Submodule ℚ V) (g : J → V)
    (hg : Submodule.span ℚ (Set.range g) = U) (ℓ : V →ₗ[ℚ] (B → ℚ)) :
    (U.baseChange ℝ).map (realifyCoordinateMap ℓ) =
      Submodule.span ℝ (Set.range (fun j i => (ℓ (g j) i : ℝ))) := by
  rw [← hg, Submodule.baseChange_span, Submodule.map_span, Set.image_image, ← Set.range_comp]
  apply congrArg (Submodule.span ℝ)
  apply congrArg Set.range
  funext j i
  exact (realifyCoordinateMap_tmul ℓ 1 (g j) i).trans (one_mul _)

theorem realifyCoordinateMap_mem_span (U : Submodule ℚ V) (g : J → V)
    (hg : Submodule.span ℚ (Set.range g) = U) (ℓ : V →ₗ[ℚ] (B → ℚ))
    {x : ℝ ⊗[ℚ] V} (hx : x ∈ U.baseChange ℝ) :
    realifyCoordinateMap ℓ x ∈
      Submodule.span ℝ (Set.range (fun j i => (ℓ (g j) i : ℝ))) := by
  rw [← realifyCoordinateMap_image_eq_span U g hg ℓ]
  exact ⟨x, hx, rfl⟩

theorem mem_coordinateColumn_span_iff (U : Submodule ℚ V) (g : J → V)
    (hg : Submodule.span ℚ (Set.range g) = U) (ℓ : V →ₗ[ℚ] (B → ℚ)) (y : B → ℝ) :
    y ∈ Submodule.span ℝ (Set.range (fun j i => (ℓ (g j) i : ℝ))) ↔
      ∃ x ∈ U.baseChange ℝ, realifyCoordinateMap ℓ x = y := by
  rw [← realifyCoordinateMap_image_eq_span U g hg ℓ]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StepDropTerminalContainment
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R L ι : Type*} [Field R] [LieRing L] [LieAlgebra R L]

def stepDropBracketKernel (K V : Submodule R L) : Submodule R L where
  carrier := {x | ∀ k ∈ K, ⁅x, k⁆ ∈ V}
  zero_mem' := by intro k _; rw [zero_lie]; exact V.zero_mem
  add_mem' := by
    intro x y hx hy k hk
    rw [add_lie]
    exact V.add_mem (hx k hk) (hy k hk)
  smul_mem' := by
    intro a x hx k hk
    rw [smul_lie]
    exact V.smul_mem a (hx k hk)

noncomputable def stepDropSubmodule (b : Basis ι R L) (w : ι → ℕ)
    (U : LieSubalgebra R L) (V K : Submodule R L) : Submodule R L :=
  U.toSubmodule ⊓ (K.comap (basisGradeProjection b w 1) ⊓
    ((stepDropBracketKernel K V).comap (basisGradeProjection b w 1) ⊓
      V.comap (LinearMap.id - basisGradeProjection b w 1)))

theorem mem_stepDropSubmodule (b : Basis ι R L) (w : ι → ℕ)
    (U : LieSubalgebra R L) (V K : Submodule R L) (x : L) :
    x ∈ stepDropSubmodule b w U V K ↔
      x ∈ U ∧ basisGradeProjection b w 1 x ∈ K ∧
      (∀ k ∈ K, ⁅basisGradeProjection b w 1 x, k⁆ ∈ V) ∧
      x - basisGradeProjection b w 1 x ∈ V := Iff.rfl

theorem basisGradeProjection_one_lie_eq_zero [Fintype ι]
    (b : Basis ι R L) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hgraded : BasisHomogeneousBrackets b w) (x y : L) :
    basisGradeProjection b w 1 ⁅x, y⁆ = 0 := by
  classical
  have hb (i j : ι) : basisGradeProjection b w 1 ⁅b i, b j⁆ = 0 := by
    apply b.repr.injective
    ext k
    simp only [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
    split_ifs with hk
    · exact hgraded i j k (by have := hw i; have := hw j; omega)
    · rfl
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb, smul_zero,
    Finset.sum_const_zero]

theorem stepDropSubmodule_lie_mem [Fintype ι]
    (b : Basis ι R L) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hgraded : BasisHomogeneousBrackets b w) (U : LieSubalgebra R L) (V K : Submodule R L)
    (hU : BasisGradedSubmodule b w U.toSubmodule)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    {x y : L} (hx : x ∈ stepDropSubmodule b w U V K) (hy : y ∈ stepDropSubmodule b w U V K) :
    ⁅x, y⁆ ∈ stepDropSubmodule b w U V K := by
  obtain ⟨hxU, _, hxbr, hxV⟩ := (mem_stepDropSubmodule b w U V K x).mp hx
  obtain ⟨hyU, hyK, _, hyV⟩ := (mem_stepDropSubmodule b w U V K y).mp hy
  have hbr : ⁅x, y⁆ ∈ V := by
    have h₁ := hxbr (basisGradeProjection b w 1 y) hyK
    have h₂ := hUV _ (hU 1 x hxU) _ hyV
    have h₃ : ⁅x - basisGradeProjection b w 1 x, y⁆ ∈ V := by
      rw [← lie_skew]
      exact V.neg_mem (hUV y hyU _ hxV)
    have he : ⁅x, y⁆ =
        ⁅basisGradeProjection b w 1 x, basisGradeProjection b w 1 y⁆ +
        ⁅basisGradeProjection b w 1 x, y - basisGradeProjection b w 1 y⁆ +
        ⁅x - basisGradeProjection b w 1 x, y⁆ := by
      rw [lie_sub, sub_lie]
      abel
    rw [he]
    exact V.add_mem (V.add_mem h₁ h₂) h₃
  have hz := basisGradeProjection_one_lie_eq_zero b w hw hgraded x y
  apply (mem_stepDropSubmodule b w U V K _).mpr
  refine ⟨U.lie_mem hxU hyU, ?_, ?_, ?_⟩
  · rw [hz]
    exact K.zero_mem
  · intro k _
    rw [hz, zero_lie]
    exact V.zero_mem
  · rwa [hz, sub_zero]

noncomputable def stepDropSubalgebra [Fintype ι]
    (b : Basis ι R L) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hgraded : BasisHomogeneousBrackets b w) (U : LieSubalgebra R L) (V K : Submodule R L)
    (hU : BasisGradedSubmodule b w U.toSubmodule)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) : LieSubalgebra R L :=
  { stepDropSubmodule b w U V K with
    lie_mem' := stepDropSubmodule_lie_mem b w hw hgraded U V K hU hUV }

theorem stepDropSubmodule_graded (b : Basis ι R L) (w : ι → ℕ)
    (U : LieSubalgebra R L) (V K : Submodule R L)
    (hU : BasisGradedSubmodule b w U.toSubmodule) (hV : BasisGradedSubmodule b w V) :
    BasisGradedSubmodule b w (stepDropSubmodule b w U V K) := by
  intro j x hx
  obtain ⟨hxU, hxK, hxbr, hxV⟩ := (mem_stepDropSubmodule b w U V K x).mp hx
  apply (mem_stepDropSubmodule b w U V K _).mpr
  by_cases hj : j = 1
  · subst j
    have hi := basisCoordinateProjection_idempotent b {i | w i = 1} x
    refine ⟨hU 1 x hxU, ?_, ?_, ?_⟩
    · simpa only [basisGradeProjection, hi] using hxK
    · intro k hk
      simpa only [basisGradeProjection, hi] using hxbr k hk
    · rw [show basisGradeProjection b w 1 (basisGradeProjection b w 1 x) =
        basisGradeProjection b w 1 x from hi, sub_self]
      exact V.zero_mem
  · have hz := basisGradeProjection_other b w (Ne.symm hj) x
    have hback := basisGradeProjection_other b w hj x
    have hv := hV j _ hxV
    rw [map_sub, hback, sub_zero] at hv
    refine ⟨hU j x hxU, ?_, ?_, ?_⟩
    · rw [hz]
      exact K.zero_mem
    · intro k _
      rw [hz, zero_lie]
      exact V.zero_mem
    · rwa [hz, sub_zero]

theorem stepDropSubmodule_mem_higher_grade (b : Basis ι R L) (w : ι → ℕ)
    (U : LieSubalgebra R L) (V K : Submodule R L) {j : ℕ} (hj : j ≠ 1)
    {x : L} (hx : basisGradeProjection b w j x = x) :
    x ∈ stepDropSubmodule b w U V K ↔ x ∈ U ∧ x ∈ V := by
  have hz : basisGradeProjection b w 1 x = 0 := by
    rw [← hx]
    exact basisGradeProjection_other b w (Ne.symm hj) x
  rw [mem_stepDropSubmodule]
  constructor
  · rintro ⟨hU, _, _, hV⟩
    exact ⟨hU, by simpa only [hz, sub_zero] using hV⟩
  · rintro ⟨hU, hV⟩
    refine ⟨hU, ?_, ?_, ?_⟩
    · rw [hz]
      exact K.zero_mem
    · intro k _
      rw [hz, zero_lie]
      exact V.zero_mem
    · rwa [hz, sub_zero]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

def rightLieLinear {R L : Type*} [Field R] [LieRing L] [LieAlgebra R L] (k : L) : L →ₗ[R] L where
  toFun x := ⁅x, k⁆
  map_add' x y := add_lie x y k
  map_smul' a x := smul_lie a x k

@[simp] theorem rightLieLinear_apply {R L : Type*} [Field R] [LieRing L] [LieAlgebra R L]
    (k x : L) : rightLieLinear (R := R) k x = ⁅x, k⁆ := rfl

theorem stepDropBracketKernel_eq_iInf {R L κ : Type*} [Field R] [LieRing L] [LieAlgebra R L]
    [Fintype κ] (K V : Submodule R L) (e : Basis κ R K) :
    stepDropBracketKernel K V = ⨅ z, V.comap (rightLieLinear (e z : L)) := by
  classical
  ext x
  change (∀ k ∈ K, ⁅x, k⁆ ∈ V) ↔ _
  simp only [Submodule.mem_iInf, Submodule.mem_comap, rightLieLinear_apply]
  constructor
  · intro h z
    exact h (e z) (e z).property
  · intro h k hk
    have he : (∑ z, e.repr ⟨k, hk⟩ z • (e z : L)) = k := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg K.subtype (e.sum_repr ⟨k, hk⟩)
    rw [← he, lie_sum]
    apply V.sum_mem
    intro z _
    rw [lie_smul]
    exact V.smul_mem _ (h z)

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem rightLieLinear_baseChange (k : L) :
    (rightLieLinear (R := ℚ) k).baseChange ℝ = rightLieLinear (R := ℝ) ((1 : ℝ) ⊗ₜ[ℚ] k) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul, rightLieLinear_apply,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

theorem stepDropBracketKernel_baseChange [Fintype κ]
    (K V : Submodule ℚ L) (e : Basis κ ℚ K) :
    (stepDropBracketKernel K V).baseChange ℝ = stepDropBracketKernel (K.baseChange ℝ) (V.baseChange ℝ) := by
  apply le_antisymm
  · intro x hx k hk
    exact lie_mem_real_baseChange (stepDropBracketKernel K V) K V
      (fun _ ha _ hb => ha _ hb) hx hk
  · intro x hx
    rw [stepDropBracketKernel_eq_iInf K V e, real_baseChange_iInf]
    rw [Submodule.mem_iInf]
    intro z
    rw [realification_comap]
    change (rightLieLinear (R := ℚ) (e z : L)).baseChange ℝ x ∈ V.baseChange ℝ
    rw [rightLieLinear_baseChange, rightLieLinear_apply]
    exact hx _ (Submodule.tmul_mem_baseChange_of_mem 1 (e z).property)

theorem stepDropSubmodule_baseChange [Fintype κ]
    (b : Basis ι ℚ L) (w : ι → ℕ) (U : LieSubalgebra ℚ L)
    (V K : Submodule ℚ L) (e : Basis κ ℚ K) :
    (stepDropSubmodule b w U V K).baseChange ℝ =
      stepDropSubmodule (b.baseChange ℝ) w (realificationLieSubalgebra U) (V.baseChange ℝ) (K.baseChange ℝ) := by
  simp only [stepDropSubmodule, realification_inf, realification_comap,
    stepDropBracketKernel_baseChange K V e, basisGradeProjection,
    basisCoordinateProjection_baseChange, LinearMap.baseChange_sub, LinearMap.baseChange_id,
    realificationLieSubalgebra_toSubmodule]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {R L μ : Type*} [Field R] [AddCommGroup L] [Module R L]

noncomputable def homogeneousIntersection (b : Basis μ R L) (w : μ → ℕ) (j : ℕ)
    (U V : Submodule R L) : Submodule R L :=
  U ⊓ (V ⊓ LinearMap.ker (basisGradeProjection b w j - LinearMap.id))

theorem mem_homogeneousIntersection (b : Basis μ R L) (w : μ → ℕ) (j : ℕ)
    (U V : Submodule R L) (x : L) :
    x ∈ homogeneousIntersection b w j U V ↔
      x ∈ U ∧ x ∈ V ∧ basisGradeProjection b w j x = x := by
  simp only [homogeneousIntersection, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem homogeneousIntersection_finrank_le [Fintype μ]
    (b : Basis μ R L) (w : μ → ℕ) (j : ℕ) (U V : Submodule R L) :
    Module.finrank R (homogeneousIntersection b w j U V) ≤ Fintype.card μ := by
  let : FiniteDimensional R L := b.finiteDimensional_of_finite
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (homogeneousIntersection b w j U V).subtype) (fun _ _ h => Subtype.ext h)
  simpa only [Module.finrank_eq_card_basis b] using h

theorem homogeneousIntersection_baseChange {L μ : Type*} [AddCommGroup L] [Module ℚ L]
    (b : Basis μ ℚ L) (w : μ → ℕ) (j : ℕ) (U V : Submodule ℚ L) :
    (homogeneousIntersection b w j U V).baseChange ℝ =
      homogeneousIntersection (b.baseChange ℝ) w j (U.baseChange ℝ) (V.baseChange ℝ) := by
  simp only [homogeneousIntersection, realification_inf, realification_ker,
    LinearMap.baseChange_sub, LinearMap.baseChange_id, basisGradeProjection,
    basisCoordinateProjection_baseChange]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

abbrev StepDropRow (υ χ κ ν : Type*) := υ ⊕ χ ⊕ (κ × ν) ⊕ ν

variable {L μ υ χ κ ν : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def stepDropSystem (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) :
    L →ₗ[ℚ] (StepDropRow υ χ κ ν → ℚ) :=
  LinearMap.pi fun
    | .inl i => (fU.coord i).comp U.toSubmodule.mkQ
    | .inr (.inl i) => (fK.coord i).comp (K.mkQ.comp (basisGradeProjection b w 1))
    | .inr (.inr (.inl z)) => (fV.coord z.2).comp
        (V.mkQ.comp ((rightLieLinear (eK z.1 : L)).comp (basisGradeProjection b w 1)))
    | .inr (.inr (.inr i)) => (fV.coord i).comp
        (V.mkQ.comp (LinearMap.id - basisGradeProjection b w 1))

theorem stepDrop_quotient_mem_iff {ρ : Type*} (V : Submodule ℚ L)
    (f : Basis ρ ℚ (L ⧸ V)) (x : L) :
    x ∈ V ↔ ∀ i, f.repr (V.mkQ x) i = 0 := by
  simp only [Submodule.mkQ_apply]
  constructor
  · intro hx i
    rw [(Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero]
    rfl
  · intro h
    apply (Submodule.Quotient.mk_eq_zero V).mp
    apply f.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using h i

theorem stepDropSystem_ker [Fintype κ] (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) :
    LinearMap.ker (stepDropSystem b w U V K fU fK fV eK) = stepDropSubmodule b w U V K := by
  ext x
  rw [LinearMap.mem_ker, mem_stepDropSubmodule]
  constructor
  · intro hx
    have hU := (stepDrop_quotient_mem_iff U.toSubmodule fU x).mpr
      (fun i => congrFun hx (.inl i))
    have hK := (stepDrop_quotient_mem_iff K fK (basisGradeProjection b w 1 x)).mpr
      (fun i => congrFun hx (.inr (.inl i)))
    have hbr : basisGradeProjection b w 1 x ∈ stepDropBracketKernel K V := by
      rw [stepDropBracketKernel_eq_iInf K V eK, Submodule.mem_iInf]
      intro z
      exact (stepDrop_quotient_mem_iff V fV _).mpr
        (fun i => congrFun hx (.inr (.inr (.inl (z, i)))))
    have hV := (stepDrop_quotient_mem_iff V fV (x - basisGradeProjection b w 1 x)).mpr
      (fun i => congrFun hx (.inr (.inr (.inr i))))
    exact ⟨hU, hK, hbr, hV⟩
  · rintro ⟨hU, hK, hbr, hV⟩
    funext i
    rcases i with i | i | ⟨z, i⟩ | i
    · exact (stepDrop_quotient_mem_iff U.toSubmodule fU x).mp hU i
    · exact (stepDrop_quotient_mem_iff K fK _).mp hK i
    · exact (stepDrop_quotient_mem_iff V fV _).mp (hbr (eK z) (eK z).property) i
    · exact (stepDrop_quotient_mem_iff V fV _).mp hV i

theorem stepDropSystem_basis_height (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H B : ℕ} (hH : 1 ≤ H)
    (hU : ∀ i j, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b j)) i) H)
    (hK : ∀ i j, RationalHeightLE (fK.repr (K.mkQ (b j)) i) H)
    (hV : ∀ i j, RationalHeightLE (fV.repr (V.mkQ (b j)) i) H)
    (hbr : ∀ i j z, RationalHeightLE (fV.repr (V.mkQ ⁅b j, (eK z : L)⁆) i) B)
    (i : StepDropRow υ χ κ ν) (j : μ) :
    RationalHeightLE (stepDropSystem b w U V K fU fK fV eK (b j) i) (max H B) := by
  classical
  have hp : basisGradeProjection b w 1 (b j) = if w j = 1 then b j else 0 :=
    basisCoordinateProjection_basis b {i | w i = 1} j
  have hzero := rationalHeightLE_zero (hH.trans (Nat.le_max_left H B))
  rcases i with i | i | ⟨z, i⟩ | i
  · exact (hU i j).mono (Nat.le_max_left H B)
  · change RationalHeightLE (fK.repr (K.mkQ (basisGradeProjection b w 1 (b j))) i) _
    rw [hp]
    split_ifs
    · exact (hK i j).mono (Nat.le_max_left H B)
    · simpa only [map_zero, Finsupp.zero_apply] using hzero
  · change RationalHeightLE (fV.repr (V.mkQ ⁅basisGradeProjection b w 1 (b j), (eK z : L)⁆) i) _
    rw [hp]
    split_ifs
    · exact (hbr i j z).mono (Nat.le_max_right H B)
    · simpa only [zero_lie, map_zero, Finsupp.zero_apply] using hzero
  · change RationalHeightLE (fV.repr (V.mkQ (b j - basisGradeProjection b w 1 (b j))) i) _
    rw [hp]
    split_ifs
    · simpa only [sub_self, map_zero, Finsupp.zero_apply] using hzero
    · simpa only [sub_zero] using (hV i j).mono (Nat.le_max_left H B)

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem stepDropSubmodule_top_frequency
    {R L ι : Type*} [Field R] [LieRing L] [LieAlgebra R L]
    (b : Basis ι R L) (w : ι → ℕ) (U : LieSubalgebra R L) (V K : Submodule R L)
    (hU : BasisGradedSubmodule b w U.toSubmodule) (hV : BasisGradedSubmodule b w V)
    (η : L →ₗ[R] R) {s : ℕ} (hs : 2 ≤ s)
    (hη : ∀ x ∈ V, basisGradeProjection b w s x = x → η x = 0)
    {x : L} (hx : x ∈ stepDropSubmodule b w U V K) :
    η (basisGradeProjection b w s x) = 0 := by
  have hmem := stepDropSubmodule_graded b w U V K hU hV s x hx
  have hpure : basisGradeProjection b w s (basisGradeProjection b w s x) =
      basisGradeProjection b w s x := basisCoordinateProjection_idempotent b {i | w i = s} x
  exact hη _ ((stepDropSubmodule_mem_higher_grade b w U V K (by omega) hpure).mp hmem).2 hpure

namespace NilpotentLieFiltration

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis μ ℚ L} {w : μ → ℕ}
  {U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)} {V K : Submodule ℚ L}
  {eK : Basis κ ℚ K} {T : σ → ℝ} {q : ℝ}
  {original : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot}

theorem FormalInductionRun.terminal_coefficients_mem_stepDropSubmodule
    (W : F.FormalInductionRun b w U V K eK T original (s - 1) q)
    (hs : 2 ≤ s) (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (α : σ →₀ ℕ) :
    coefficients W.state.P.coord α ∈
      stepDropSubmodule (b.baseChange ℝ) w U (V.baseChange ℝ) (K.baseChange ℝ) := by
  apply (mem_stepDropSubmodule _ _ _ _ _ _).mpr
  refine ⟨W.state.mem_U α, W.state.horizontal α, ?_, ?_⟩
  · rintro k ⟨x, rfl⟩
    apply real_bracket_mem_of_basis (eK.baseChange ℝ) (K.subtype.baseChange ℝ) (V.baseChange ℝ)
      (basisGradeProjection (b.baseChange ℝ) w 1 (coefficients W.state.P.coord α)) _ x
    intro z
    simpa only [Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply] using
      W.terminal_lower_bracket hs 1 (by omega) z α
  · have h := F.real_sub_horizontal_mem_of_lower_grades b w hF (V.baseChange ℝ)
      (j := s + 1) (by omega) (coefficients W.state.P.coord α)
      (fun d hd hds => W.terminal_lower_log hs α d hd (by omega))
    rw [F.realLayer_terminal] at h
    simpa only [LieSubmodule.bot_toSubmodule, sup_bot_eq] using h

theorem FormalInductionRun.terminal_coefficients_mem_rational_stepDrop
    {U₀ : LieSubalgebra ℚ L}
    (W : F.FormalInductionRun b w (realificationLieSubalgebra U₀) V K eK T original (s - 1) q)
    (hs : 2 ≤ s) (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (α : σ →₀ ℕ) :
    coefficients W.state.P.coord α ∈ (stepDropSubmodule b w U₀ V K).baseChange ℝ := by
  rw [stepDropSubmodule_baseChange b w U₀ V K eK]
  exact W.terminal_coefficients_mem_stepDropSubmodule hs hF α

theorem FormalInductionRun.terminal_log_mem_stepDropSubalgebra [Fintype μ]
    {U₀ : LieSubalgebra ℚ L}
    (W : F.FormalInductionRun b w (realificationLieSubalgebra U₀) V K eK T original (s - 1) q)
    (hs : 2 ≤ s) (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (hgraded : BasisHomogeneousBrackets b w)
    (hU : BasisGradedSubmodule b w U₀.toSubmodule)
    (hUV : ∀ u ∈ U₀, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (t : σ → ℝ) :
    eval₂ t W.state.P.coord ∈ realificationLieSubalgebra
      (stepDropSubalgebra b w (F.adaptedBasis_weight_pos b w hF) hgraded U₀ V K hU hUV) := by
  apply (eval₂_mem_iff_coefficients _ W.state.P.coord).mpr _ t
  intro α
  exact W.terminal_coefficients_mem_rational_stepDrop hs hF α

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MajorTranslationPartnerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_majorTranslationPartnerBudget_bound (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      productNiltestBudget ((p + a) ^ a + raisedNiltestBudget p + 2) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a + (X + (X + 2) ^ 2 + 3) + 2
  let P := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, Q, X, Polynomial.eval₂_pow, productNiltestBudget,
    productObservableLipBudget, raisedNiltestBudget] using hbound p hp

end Erdos3

end

end OAI
end

