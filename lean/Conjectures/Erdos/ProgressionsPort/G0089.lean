import Conjectures.Erdos.ProgressionsPort.G0037
import Conjectures.Erdos.ProgressionsPort.G0084
import Conjectures.Erdos.ProgressionsPort.G0085

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFixedScaleJointMarginalTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory

theorem joint_normalization_integral_compare {X Y C : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace C] (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (μ : Measure C) [IsProbabilityMeasure μ]
    (D : C → X × Y → ℝ) (hDm : ∀ z, Measurable (fun c => D c z))
    (hD0 : ∀ c z, 0 ≤ D c z)
    (hlocal : ∀ c x, 0 < q.mean (fun y => D c (x,y)))
    (hglobal : ∀ c, 0 < (p.prod q).mean (D c))
    (f : X × Y → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) {ε : ℝ}
    (hclose : ∀ c x, |q.mean (fun y => D c (x,y))-1| ≤ ε) :
    ‖(∫ c, (p.prod q).normalizedDensityTest (D c) f ∂μ) -
      p.complexMean (fun x => ∫ c, q.normalizedDensityTest
        (fun y => D c (x,y)) (fun y => f (x,y)) ∂μ)‖ ≤ 2*ε := by
  have hj := (p.prod q).normalizedDensityTest_integrable μ D hDm hD0 hglobal f hf
  have hl (x : X) := q.normalizedDensityTest_integrable μ (fun c y => D c (x,y))
    (fun y => hDm (x,y)) (fun c y => hD0 c (x,y)) (fun c => hlocal c x)
    (fun y => f (x,y)) (fun y => hf (x,y))
  have hli := p.complexMean_integrable μ
    (fun c x => q.normalizedDensityTest (fun y => D c (x,y)) (fun y => f (x,y))) hl
  rw [← p.integral_complexMean μ _ hl, ← integral_sub hj hli]
  have h := norm_integral_le_of_norm_le (integrable_const (2*ε) (μ := μ))
    (ae_of_all μ (fun c => p.joint_normalization_compare q (D c) (hD0 c)
      (hlocal c) (hglobal c) f hf (hclose c)))
  simpa only [integral_const, probReal_univ, one_smul] using h

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {B K I : Type*} [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)

theorem selectedJointFiniteLaw_local_real_comparison (D : B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ a z, 0 ≤ D a z) (hD : 0 < selectedJointDensityMass A modulus T W D)
    (hlocal : ∀ a, 0 < selectedResidueDensityMass modulus T W (D a))
    (f : B → (K × I → ℤ) → ℝ) (hf : ∀ a z, |f a z| ≤ 1) {ε : ℝ}
    (hclose : ∀ a, |selectedResidueDensityMass modulus T W (D a)-1| ≤ ε) :
    |(selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).mean
        (fun z => f z.1.val z.2.val) -
      (𝔼 a ∈ A, ∑' z, (selectedResidueDensityPMF modulus T W hW hZ (D a) (hD0 a) (hlocal a) z).toReal *
        f a z)| ≤ 2*ε := by
  have h := selectedJointFiniteLaw_local_comparison A hA modulus T W hW hZ D hD0 hD hlocal
    (fun a z => (f a z : ℂ)) (fun a z => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf a z) hclose
  simp only [FiniteProbabilityWeights.complexMean_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum] at h
  have he (g : B → ℝ) : (𝔼 a ∈ A, (g a : ℂ)) = ((Finset.expect A g : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [he (fun a => ∑' z,
    (selectedResidueDensityPMF modulus T W hW hZ (D a) (hD0 a) (hlocal a) z).toReal * f a z)] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

theorem selectedJointFiniteLaw_integral_local_comparison {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (D : C → B → (K × I → ℤ) → ℝ) (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus T W (D c))
    (hlocal : ∀ c a, 0 < selectedResidueDensityMass modulus T W (D c a))
    (f : B → (K × I → ℤ) → ℂ) (hf : ∀ a z, ‖f a z‖ ≤ 1) {ε : ℝ}
    (hclose : ∀ c a, |selectedResidueDensityMass modulus T W (D c a)-1| ≤ ε) :
    ‖(∫ c, (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).complexMean
        (fun z => f z.1.val z.2.val) ∂μ) -
      (𝔼 a ∈ A, ∫ c, ∑' z,
        ((selectedResidueDensityPMF modulus T W hW hZ (D c a) (hD0 c a) (hlocal c a) z).toReal : ℂ) *
          f a z ∂μ)‖ ≤ 2*ε := by
  let p := FiniteProbabilityWeights.uniformFinset A hA
  let q := selectedResidueFiniteLaw modulus T W hW hZ
  have h := p.joint_normalization_integral_compare q μ (fun c z => D c z.1.val z.2.val)
    (fun z => hDm z.1.val z.2.val) (fun c z => hD0 c z.1.val z.2.val)
    (fun c a => by
      change 0 < q.mean (fun y => D c a.val y.val)
      rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (D c a.val)]
      exact hlocal c a.val)
    (fun c => by change 0 < (selectedJointReference A hA modulus T W hW hZ).mean _
                 rw [selectedJointReference_densityMass]; exact hD c)
    (fun z => f z.1.val z.2.val) (fun z => hf z.1.val z.2.val)
    (fun c a => by
      change |q.mean (fun y => D c a.val y.val)-1| ≤ ε
      rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (D c a.val)]
      exact hclose c a.val)
  have he (c : C) (a : B) := selectedResidueDensityPMF_normalizedDensityTest modulus T W hW hZ
    (D c a) (hD0 c a) (hlocal c a) (f a)
  have hm := FiniteProbabilityWeights.uniformFinset_complexMean A hA
    (fun a => ∫ c, q.normalizedDensityTest (fun z => D c a z.val) (fun z => f a z.val) ∂μ)
  dsimp only [p] at h
  rw [hm] at h
  simpa only [selectedJointFiniteLaw_complexMean, he, selectedJointReference, q] using h

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory
open scoped BigOperators Classical

theorem fixedScaleJointMarginalTransfer
    {K I C : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [MeasurableSpace C] (μ : Measure C) [IsProbabilityMeasure μ]
    (root : K → ℤ) (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i)
    (stride : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I stride))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z)
    (hfit : ∀ i, physicalSiteWidth root W i ≤ (margin i : ℝ))
    (D : C → (I → ℤ) → (Option K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass (trimmedIntegerBox N margin) stride T W (D c))
    (hlocal : ∀ c a, 0 < selectedResidueDensityMass stride T W (D c a))
    {ε η : ℝ}
    (hclose : ∀ c a, |selectedResidueDensityMass stride T W (D c a) - 1| ≤ ε)
    (hmix : ∀ a (ψ : (I → ℝ) → ℂ), (∀ v, ‖ψ v‖ ≤ 1) →
      ‖(∫ c, ∑' z, ((selectedResidueDensityPMF stride T W hW hZ (D c a)
          (hD0 c a) (hlocal c a) z).toReal : ℂ) * ψ (physicalAffineSite root z) ∂μ) -
        ∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          ψ (physicalAffineSite root z)‖ ≤ η) :
    ∀ φ : (I → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
      let f := fun c =>
        (selectedJointFiniteLaw (trimmedIntegerBox N margin)
          (trimmedIntegerBox_nonempty N margin hmargin) stride T W hW hZ
          (D c) (hD0 c) (hD c)).complexMean
            (fun z => φ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite root z.2.val))
      Integrable f μ ∧
        ‖(∫ c, f c ∂μ) - (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
          2 * ε + η + 2 * ∑ i, 2 * (margin i : ℝ) / N i := by
  intro φ hφ
  let Q := trimmedIntegerBox N margin
  have hQ : Q.Nonempty := trimmedIntegerBox_nonempty N margin hmargin
  constructor
  · have hi := (selectedJointReference Q hQ stride T W hW hZ).normalizedDensityTest_integrable μ
      (fun c z => D c z.1.val z.2.val)
      (fun z => hDm z.1.val z.2.val) (fun c z => hD0 c z.1.val z.2.val)
      (fun c => by
        rw [selectedJointReference_densityMass Q hQ stride T W hW hZ (D c)]
        exact hD c)
      (fun z => φ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite root z.2.val))
      (fun z => hφ _)
    apply hi.congr
    filter_upwards [] with c
    exact (selectedJointFiniteLaw_complexMean Q hQ stride T W hW hZ
      (D c) (hD0 c) (hD c)
      (fun a z => φ ((fun i => (a i : ℝ)) + physicalAffineSite root z))).symm
  · have hjoint := selectedJointFiniteLaw_integral_local_comparison Q hQ stride T W hW hZ μ
      D hDm hD0 hD hlocal
      (fun a z => φ ((fun i => (a i : ℝ)) + physicalAffineSite root z))
      (fun _ _ => hφ _) hclose
    have hreference :
        ‖(𝔼 a ∈ Q, ∫ c, ∑' z,
          ((selectedResidueDensityPMF stride T W hW hZ (D c a)
            (hD0 c a) (hlocal c a) z).toReal : ℂ) *
            φ ((fun i => (a i : ℝ)) + physicalAffineSite root z) ∂μ) -
          (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
          η + 2 * ∑ i, 2 * (margin i : ℝ) / N i := by
      refine selectedResidue_trimmed_comparison_transfer root N margin hmargin stride T W hW hZ
        hfit (fun x => φ (fun i => (x i : ℝ))) (fun _ _ => hφ _) _ ?_
      intro a _
      have h := hmix a (fun v => φ ((fun i => (a i : ℝ)) + v)) (fun _ => hφ _)
      have hcast (z : Option K × I → ℤ) :
          (fun i => ((a + integerPhysicalSite root z) i : ℝ)) =
            (fun i => (a i : ℝ)) + physicalAffineSite root z := by
        funext i
        simp only [Pi.add_apply, Int.cast_add, integerPhysicalSite_cast_apply]
      simpa only [hcast] using h
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hjoint hreference)).trans_eq (by ring)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CanonicalSpatialSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem normalizedFiber_output_row
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (z : I → ℝ) (y : J → ℝ) (i : I) :
    P i * ((normalizedPivotEquiv A hA S P hS hP z) i +
      (matrixSupCLM (normalizedIntegerColumns B T P) y) i) =
      (∑ j, (A i j : ℝ) * S j * z j) + ∑ j, (B i j : ℝ) * T j * y j := by
  change P i * (((normalizedPivotEquiv A hA S P hS hP).toContinuousLinearMap z) i + _) = _
  rw [normalizedPivotEquiv_coe, matrixSupCLM_apply, matrixSupCLM_apply]
  simp only [Matrix.mulVec, dotProduct, normalizedIntegerPivot_entry, normalizedIntegerColumns_entry_div]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> field_simp [(hP i).ne']

theorem normalizedFiberDensity_zero_of_row
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hT : ∀ j, 0 ≤ T j) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (hsupport : ∀ p, 1 < ‖p‖ → f p = 0) (v : I → ℝ) (i : I)
    (hfar : (∑ j, |(A i j : ℝ)| * S j) + (∑ j, |(B i j : ℝ)| * T j) < |P i * v i|) :
    normalizedFiberDensity A hA B S P T hS hP f v = 0 := by
  let E := normalizedPivotEquiv A hA S P hS hP
  let C := matrixSupCLM (normalizedIntegerColumns B T P)
  have hzero (y : J → ℝ) : f (y, E.symm (v - C y)) = 0 := by
    by_contra hn
    let z := E.symm (v - C y)
    have hnorm : ‖(y, z)‖ ≤ 1 := le_of_not_gt (fun h => hn (hsupport _ h))
    have hy (j) : |y j| ≤ 1 := by
      exact (show |y j| ≤ ‖y‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j).trans
        ((norm_fst_le (y,z)).trans hnorm)
    have hz (j) : |z j| ≤ 1 := by
      exact (show |z j| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j).trans
        ((norm_snd_le (y,z)).trans hnorm)
    have heq : (E z) i + (C y) i = v i := by
      dsimp only [z]
      rw [E.apply_symm_apply]
      simp only [Pi.sub_apply, sub_add_cancel]
    have hrow := normalizedFiber_output_row A hA B S P T hS hP z y i
    change P i * ((E z) i + (C y) i) = _ at hrow
    rw [heq] at hrow
    have hbound : |P i * v i| ≤
        (∑ j, |(A i j : ℝ)| * S j) + ∑ j, |(B i j : ℝ)| * T j := by
      rw [hrow]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul, abs_of_pos (hS j)]
        exact (mul_le_mul_of_nonneg_left (hz j) (mul_nonneg (abs_nonneg _) (hS j).le)).trans_eq (mul_one _)
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul, abs_of_nonneg (hT j)]
        exact (mul_le_mul_of_nonneg_left (hy j) (mul_nonneg (abs_nonneg _) (hT j))).trans_eq (mul_one _)
    exact (not_le_of_gt hfar) hbound
  change pivotOutputDensity E C f v = 0
  rw [pivotOutputDensity_formula]
  simp only [hzero, integral_zero, mul_zero]

theorem normalizedFiberDensity_row_bound
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hT : ∀ j, 0 ≤ T j) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (hsupport : ∀ p, 1 < ‖p‖ → f p = 0) (v : I → ℝ)
    (hne : normalizedFiberDensity A hA B S P T hS hP f v ≠ 0) (i : I) :
    |P i * v i| ≤ (∑ j, |(A i j : ℝ)| * S j) + ∑ j, |(B i j : ℝ)| * T j := by
  by_contra h
  exact hne (normalizedFiberDensity_zero_of_row A hA B S P T hS hP hT f hsupport v i (lt_of_not_ge h))

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem selectedColumn_sum (s : I ↪ J) (f : J → ℝ) :
    (∑ i, f (s i)) + (∑ j : UnselectedColumn s, f j.val) = ∑ j, f j := by
  calc
    _ = ∑ j : I ⊕ UnselectedColumn s, f (selectedColumnEquiv s j) := by
      rw [Fintype.sum_sum_type]
      rfl
    _ = _ := Equiv.sum_comp (selectedColumnEquiv s) f

omit [DecidableEq I] [DecidableEq J] in
theorem selectedSpatial_root_row_mass (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ) (H : ℝ) :
    (∑ j, |((selectedSpatialPivot root D s (.inl ()) j : ℤ) : ℝ)| * anisotropicSpatialScale I H 1 j) +
      (∑ j : UnselectedColumn s, |((selectedSpatialFreeColumns root D s (.inl ()) j : ℤ) : ℝ)| * 1) =
      H + ∑ j, |(root j : ℝ)| := by
  simpa [selectedSpatialPivot, rootDifferenceMatrix, selectedSpatialFreeColumns,
    anisotropicSpatialScale, Fintype.sum_sum_type, add_assoc] using
    congrArg (fun t : ℝ => H + t) (selectedColumn_sum s (fun j => |(root j : ℝ)|))

omit [DecidableEq I] [DecidableEq J] in
theorem selectedSpatial_slope_row_mass (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ) (H : ℝ) (i : I) :
    (∑ j, |((selectedSpatialPivot root D s (.inr i) j : ℤ) : ℝ)| * anisotropicSpatialScale I H 1 j) +
      (∑ j : UnselectedColumn s, |((selectedSpatialFreeColumns root D s (.inr i) j : ℤ) : ℝ)| * 1) =
      ∑ j, |(D i j : ℝ)| := by
  simpa [selectedSpatialPivot, rootDifferenceMatrix, selectedSpatialFreeColumns,
    anisotropicSpatialScale, Fintype.sum_sum_type] using
    selectedColumn_sum s (fun j => |(D i j : ℝ)|)

theorem canonicalSpatialSiteDensity_star_bound (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hD : ∀ i, (∑ j, |(D i j : ℝ)|) ≤ 1 + W)
    (v : (Unit ⊕ I) → ℝ) (hne : canonicalSpatialSiteDensity s root D hp W L hW hL v ≠ 0) :
    ∀ i, |spatialStar v i| ≤ 3 := by
  let H := 1 + W
  have hH : 0 < H := by dsimp only [H]; linarith
  let P := physicalSpatialOutputScale I H 1 L
  have hP : ∀ i, 0 < P i := physicalSpatialOutputScale_pos I hH zero_lt_one hL
  let w := fun i => H / P i * v i
  have hn : normalizedFiberDensity (selectedSpatialPivot root D s) hp
      (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
      (anisotropicSpatialScale_pos I hH zero_lt_one) hP
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) w ≠ 0 := hne
  have hrow := normalizedFiberDensity_row_bound (selectedSpatialPivot root D s) hp
    (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
    (anisotropicSpatialScale_pos I hH zero_lt_one) hP (fun _ => zero_le_one)
    (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))
    (smoothSplitProfile_zero_outside (UnselectedColumn s) (Unit ⊕ I)) w hn
  have hscale (i) : P i * w i = H * v i := by
    dsimp only [w]
    field_simp [(hP i).ne']
  have hr : |H * v (.inl ())| ≤ H + W := by
    have h := hrow (.inl ())
    rw [hscale, selectedSpatial_root_row_mass] at h
    exact h.trans (add_le_add le_rfl hroot)
  have hd (i) : |H * v (.inr i)| ≤ H := by
    have h := hrow (.inr i)
    rw [hscale, selectedSpatial_slope_row_mass] at h
    exact h.trans (hD i)
  have hvroot : |v (.inl ())| ≤ 2 := by
    rw [abs_mul, abs_of_pos hH] at hr
    dsimp only [H] at hr hH
    nlinarith
  have hvdiff (i) : |v (.inr i)| ≤ 1 := by
    have h := hd i
    rw [abs_mul, abs_of_pos hH] at h
    nlinarith
  intro i
  cases i with
  | inl i => exact hvroot.trans (by norm_num)
  | inr i =>
    change |v (.inl ()) + v (.inr i)| ≤ 3
    exact (abs_add_le _ _).trans (by linarith [hvdiff i])

theorem canonicalSpatialSiteDensity_zero_outside (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hD : ∀ i, (∑ j, |(D i j : ℝ)|) ≤ 1 + W)
    (v : (Unit ⊕ I) → ℝ) (hv : ∃ i, 3 < |spatialStar v i|) :
    canonicalSpatialSiteDensity s root D hp W L hW hL v = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := hv
  exact (not_lt_of_ge (canonicalSpatialSiteDensity_star_bound s root D hp hW hL hroot hD v hn i)) hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedJointSiteDomination
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

set_option maxHeartbeats 510000 in
theorem selectedJointFiniteLaw_site_excess
    {K I X T : Type*} [Fintype K] [Fintype I]
    [Fintype X] [Nonempty X] [Fintype T] [Nonempty T]
    (A : Finset (I → ℤ)) (hA : A.Nonempty)
    (modulus : I → ℕ) (cells : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells W z)
    (D : (I → ℤ) → (Option K × I → ℤ) → ℝ) (hD : ∀ a z, 0 ≤ D a z)
    (htotal : 0 < selectedJointDensityMass A modulus cells W D)
    (hlower : 1 / 2 ≤ selectedJointDensityMass A modulus cells W D)
    (e : X → I → ℝ) (he : Function.Injective e)
    (root : T → K → ℤ)
    (F : (A × rectangularWeightIndices 0 W 1) → T → X)
    (hF : ∀ z t, e (F z t) = (fun i => (z.1.val i : ℝ)) + physicalAffineSite (root t) z.2.val)
    (hcard : (Fintype.card X : ℝ) / A.card ≤ 2)
    {M ε : ℝ} (hM : 0 ≤ M)
    (hlocal : ∀ (a : I → ℤ) (t : T) (φ : (I → ℝ) → ℝ),
      (∀ u, φ u ∈ Set.Icc (0 : ℝ) 1) →
      (∑' z, (selectedResidueSmoothPMF modulus cells W hW hZ z).toReal *
        (φ ((fun i => (a i : ℝ)) + physicalAffineSite (root t) z) * D a z)) ≤
      M * (∑' z, (selectedResidueSmoothPMF modulus cells W hW hZ z).toReal *
        φ ((fun i => (a i : ℝ)) + physicalAffineSite (root t) z)) + ε) :
    (FiniteProbabilityWeights.uniform X).excessMass
      ((selectedJointFiniteLaw A hA modulus cells W hW hZ D hD htotal).siteLaw F)
      (4 * M) ≤ 2 * ε := by
  let : Nonempty A := hA.to_subtype
  let q := selectedResidueFiniteLaw modulus cells W hW hZ
  apply FiniteProbabilityWeights.siteLaw_excessMass_le_of_test_bound
  intro φ hφ t
  let ψ : (I → ℝ) → ℝ := fun u => φ (Function.invFun e u)
  have hψ (u) : ψ u ∈ Set.Icc (0 : ℝ) 1 := hφ _
  have hvalue (z : A × rectangularWeightIndices 0 W 1) :
      ψ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite (root t) z.2.val) = φ (F z t) := by
    rw [← hF z t]
    exact congrArg φ (Function.leftInverse_invFun he (F z t))
  have hinj (z : rectangularWeightIndices 0 W 1) :
      Function.Injective (fun a : A => F (a, z) t) := by
    intro a b hab
    have hc := congrArg e hab
    rw [hF, hF] at hc
    have hd := add_right_cancel hc
    apply Subtype.ext
    funext i
    exact_mod_cast congrFun hd i
  have hlocal' (a : A) :
      q.mean (fun z => D a.val z.val * φ (F (a, z) t)) ≤
        M * q.mean (fun z => φ (F (a, z) t)) + ε := by
    have h := hlocal a.val t ψ hψ
    rw [← selectedResidueFiniteLaw_mean, ← selectedResidueFiniteLaw_mean] at h
    have hv (z : rectangularWeightIndices 0 W 1) :
        ψ ((fun i => (a.val i : ℝ)) + physicalAffineSite (root t) z.val) = φ (F (a, z) t) :=
      hvalue (a, z)
    simpa only [hv, mul_comm] using h
  have hz : 0 < ((FiniteProbabilityWeights.uniform A).prod q).mean
      (fun z => D z.1.val z.2.val) := by
    change 0 < (selectedJointReference A hA modulus cells W hW hZ).mean _
    rw [selectedJointReference_densityMass]
    exact htotal
  have hl : 1 / 2 ≤ ((FiniteProbabilityWeights.uniform A).prod q).mean
      (fun z => D z.1.val z.2.val) := by
    change 1 / 2 ≤ (selectedJointReference A hA modulus cells W hW hZ).mean _
    rw [selectedJointReference_densityMass]
    exact hlower
  have h := FiniteProbabilityWeights.uniform_base_reweight_test_le q
    (fun z => D z.1.val z.2.val) (fun z => hD z.1.val z.2.val) hz
    (fun z => F z t) hinj φ (fun x => (hφ x).1) hM (by norm_num : (0 : ℝ) < 1 / 2)
    hl hlocal'
  change (selectedJointFiniteLaw A hA modulus cells W hW hZ D hD htotal).mean
    (fun z => φ (F z t)) ≤ _ at h
  apply h.trans
  have hn := (FiniteProbabilityWeights.uniform X).mean_nonneg (fun x => (hφ x).1)
  have hr : (Fintype.card X : ℝ) / Fintype.card A ≤ 2 := by simpa using hcard
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hM) hn
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalZeroSpatialDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

variable {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)]

theorem sigmaAxisWeight_output_bounds (f : ∀ d, (I d → ℝ) → ℝ)
    {B K : ℝ≥0} (hB : 1 ≤ B)
    (hf : ∀ d, LipschitzWith K (f d)) (hb : ∀ d x, |f d x| ≤ B) :
    (∀ x, |sigmaAxisWeight f x| ≤ (B : ℝ) ^ Fintype.card D) ∧
      LipschitzWith (Fintype.card D * K * B ^ Fintype.card D) (sigmaAxisWeight f) := by
  have hp (d : D) : LipschitzWith 1 (sigmaAxisProjection I d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] using
      sigmaAxisProjection_norm_apply_le I d (x - y)
  have hcomp (d : D) : LipschitzWith K (fun x => f d (sigmaAxisProjection I d x)) := by
    simpa only [mul_one, Function.comp_def] using (hf d).comp (hp d)
  exact bounded_lipschitz_real_prod (fun d x => f d (sigmaAxisProjection I d x))
    hB hcomp (fun d x => hb d (sigmaAxisProjection I d x))

theorem sigmaAxisWeight_zero_outside (f : ∀ d, (I d → ℝ) → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ d x, R < ‖x‖ → f d x = 0)
    (x : (Σ d, I d) → ℝ) (hx : R < ‖x‖) : sigmaAxisWeight f x = 0 := by
  classical
  have hlarge : ∃ d, R < ‖sigmaAxisProjection I d x‖ := by
    by_contra hn
    have hnorm : ‖x‖ ≤ R := by
      apply (pi_norm_le_iff_of_nonneg hR).2
      intro i
      exact (norm_le_pi_norm (sigmaAxisProjection I i.1 x) i.2).trans
        (le_of_not_gt (fun hi => hn ⟨i.1, hi⟩))
    exact (not_lt_of_ge hnorm) hx
  obtain ⟨d, hd⟩ := hlarge
  change (∏ a, f a (sigmaAxisProjection I a x)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ d) (hf d _ hd)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped Matrix NNReal BigOperators

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X]
variable (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

noncomputable def canonicalSpatialKernelMap
    (p : (UnselectedColumn s → ℝ) × ((Unit ⊕ I) → ℝ)) : (Unit ⊕ I) → ℝ :=
  normalizedIntegerPivot (selectedSpatialPivot root D s)
      (anisotropicSpatialScale I (1 + W) 1) (physicalSpatialOutputScale I (1 + W) 1 L) *ᵥ p.2 +
    normalizedIntegerColumns (selectedSpatialFreeColumns root D s) (fun _ => 1)
      (physicalSpatialOutputScale I (1 + W) 1 L) *ᵥ p.1

theorem canonicalSpatialKernelDensity_probability_data :
    (∀ y, 0 ≤ canonicalSpatialKernelDensity s root D hp W L hW hL y) ∧
      Integrable (canonicalSpatialKernelDensity s root D hp W L hW hL) ∧
      (∫ y, canonicalSpatialKernelDensity s root D hp W L hW hL y) = 1 := by
  have hf : Integrable (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) :=
    Integrable.of_integral_ne_zero ((smoothSplitProfile_integral _ _).trans_ne one_ne_zero)
  refine ⟨pivotOutputDensity_nonneg _ _ (fun p => (smoothSplitProfile_range _ _ p).1),
    pivotOutputDensity_integrable _ _ hf, ?_⟩
  exact (pivotOutputDensity_integral _ _ hf).trans (smoothSplitProfile_integral _ _)

theorem canonicalSpatialKernelDensity_image_law :
    Measure.map (canonicalSpatialKernelMap s root D (W := W) (L := L))
      (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))) =
      realDensityMeasure volume (canonicalSpatialKernelDensity s root D hp W L hW hL) := by
  exact normalizedFiberDensity_law _ hp _ _ _ _ _ _
    (Integrable.of_integral_ne_zero ((smoothSplitProfile_integral _ _).trans_ne one_ne_zero))
    (fun p => (smoothSplitProfile_range _ _ p).1)

variable [IsEmpty I]

theorem canonicalSpatialSiteDensity_eq_kernel :
    canonicalSpatialSiteDensity s root D hp W L hW hL =
      canonicalSpatialKernelDensity s root D hp W L hW hL := by
  funext y
  unfold canonicalSpatialSiteDensity coordinateRescaledDensity
  congr 1
  funext i
  cases i with
  | inl u =>
    change (1 + W) / (1 + W) * y (Sum.inl u) = y (Sum.inl u)
    rw [div_self (by linarith : (1 + W : ℝ) ≠ 0), one_mul]
  | inr i => exact isEmptyElim i

noncomputable def canonicalZeroSpatialJointDensity : ((Σ _ : X, Unit ⊕ I) → ℝ) → ℝ :=
  sigmaAxisWeight (fun _ : X => canonicalSpatialSiteDensity s root D hp W L hW hL)

theorem canonicalZeroSpatialJointDensity_probability_data :
    (∀ y, 0 ≤ canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL y) ∧
      Integrable (canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL) ∧
      (∫ y, canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL y) = 1 := by
  have hd := canonicalSpatialKernelDensity_probability_data s root D hp hW hL
  have he := canonicalSpatialSiteDensity_eq_kernel s root D hp hW hL
  have hm : (∫ y, canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL y) = 1 := by
    unfold canonicalZeroSpatialJointDensity
    rw [sigmaAxisWeight_integral]
    simp only [he, hd.2.2, Finset.prod_const_one]
  exact ⟨sigmaAxisWeight_nonneg _ (fun _ y => by rw [he]; exact hd.1 y),
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero), hm⟩

theorem canonicalZeroSpatialJointDensity_image_law :
    sigmaAxisMeasure (fun _ : X => Measure.map
      (canonicalSpatialKernelMap s root D (W := W) (L := L))
      (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)))) =
        realDensityMeasure volume
          (canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL) := by
  have hd := canonicalSpatialKernelDensity_probability_data s root D hp hW hL
  simp_rw [canonicalSpatialKernelDensity_image_law s root D hp hW hL]
  rw [sigmaAxisMeasure_density _ (fun _ => hd.2.1) (fun _ => hd.1)]
  simp only [canonicalZeroSpatialJointDensity, canonicalSpatialSiteDensity_eq_kernel]

theorem canonicalZeroSpatialJointDensity_bounds
    {κ : ℝ} (hκ : 0 < κ) (hr : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    (∀ y, canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL y ∈
      Set.Icc (0 : ℝ) (C ^ Fintype.card X)) ∧
      LipschitzWith (Fintype.card X * K * C ^ Fintype.card X)
        (canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL) := by
  intro C K
  have hb := anisotropicSpatialKernelDensity_bounds root D s
    (by linarith : (0 : ℝ) < 1 + W) zero_lt_one hL hκ
    (fun j => by simpa only [mul_one] using hr j) (fun i => isEmptyElim i) hminor
  have hc : ∀ y, |canonicalSpatialSiteDensity s root D hp W L hW hL y| ≤ C := by
    intro y
    rw [canonicalSpatialSiteDensity_eq_kernel]
    exact (hb.1 y).trans (by
      change anisotropicSpatialDensityCap s κ ≤ (Real.toNNReal _ : ℝ) + 1
      rw [Real.coe_toNNReal _ (anisotropicSpatialDensityCap_nonneg s hκ.le)]
      linarith)
  have hl : LipschitzWith K (canonicalSpatialSiteDensity s root D hp W L hW hL) := by
    rw [canonicalSpatialSiteDensity_eq_kernel]
    exact hb.2
  have ht := sigmaAxisWeight_output_bounds (fun _ : X =>
    canonicalSpatialSiteDensity s root D hp W L hW hL)
    (by simp [C] : 1 ≤ C) (fun _ => hl) (fun _ => hc)
  refine ⟨fun y => ⟨(canonicalZeroSpatialJointDensity_probability_data s root D hp hW hL).1 y,
    ?_⟩, ht.2⟩
  exact (le_abs_self _).trans (by simpa only [canonicalZeroSpatialJointDensity, NNReal.coe_pow] using ht.1 y)

theorem canonicalZeroSpatialJointDensity_zero_outside
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (v : (Σ _ : X, Unit ⊕ I) → ℝ) (hv : 3 < ‖v‖) :
    canonicalZeroSpatialJointDensity s root D hp hW hL v = 0 := by
  apply sigmaAxisWeight_zero_outside _ (by norm_num : (0 : ℝ) ≤ 3) ?_ v hv
  intro x y hy
  apply canonicalSpatialSiteDensity_zero_outside s root D hp hW hL hroot
    (fun i => isEmptyElim i) y
  by_contra hn
  have hbound : ‖y‖ ≤ 3 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro i
    cases i with
    | inl u =>
      cases u
      simpa [Real.norm_eq_abs, spatialStar] using
        (le_of_not_gt (fun h => hn ⟨Sum.inl (), h⟩))
    | inr i => exact isEmptyElim i
  exact (not_lt_of_ge hbound) hy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoveredResidueDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory
open scoped BigOperators Matrix

variable {K X α : Type*} [Fintype K] [DecidableEq K] [Fintype X]
  [Fintype α] [DecidableEq α]

theorem selectedResidue_physical_product_test_error
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (s : (Unit ⊕ α) ↪ Option K)
    (hM : ((physicalCubeCoefficient root D).submatrix id s).det ≠ 0)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern (Option K) X modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (P : X → (Unit ⊕ α) → ℝ) (hP : ∀ x i, 0 < P x i) (hP1 : ∀ x i, 1 ≤ P x i)
    (ha : ∀ r : T, ∀ z, |residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus z| ≤
      residueProfileWidth modulus V z)
    (hentry : ∀ x i k, |normalizedIntegerColumns (physicalCubeCoefficient root D)
      (fun k => residueProfileWidth modulus V (k, x)) (P x) i k| ≤ 1)
    (ε : T → X → ℝ)
    (he : ∀ (r : T) x v, |(∏ i, P x i) *
      (((shiftedSmoothProductPMF
        (fun k => residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus (k, x))
        (fun k => residueProfileWidth modulus V (k, x))
        (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x))
        (shiftedSmoothProductMass_slice_pos _ _ (residueProfileWidth_pos modulus V hmodulus hV) (hc r) x)).map
        (fun z => physicalCubeCoefficient root D *ᵥ z)) v).toReal -
      coefficientImageMask (physicalCubeCoefficient root D) (P x)
        (selectedCoefficientDensity (physicalCubeCoefficient root D) s hM
          (fun k => residueProfileWidth modulus V (k, x)) (P x)
          (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x)) (hP x)
          (shiftedUnitProfile
            (fun k => residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus (k, x))
            (fun k => residueProfileWidth modulus V (k, x)))) v| ≤ ε r x)
    (hsmall : ∀ r, (∑ x, shiftedMatrixCountFactor (Unit ⊕ α) (Option K) * ε r x) ≤ 1)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      φ (physicalCubeRootDifferences root D base z)) -
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∫ v, (shiftedProductGridProxy (fun _ : X => physicalCubeCoefficient root D)
          (fun _ => s) (fun _ => hM)
          (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
          (residueProfileWidth modulus V) P (residueProfileWidth_pos modulus V hmodulus hV) hP v : ℂ) *
          φ (physicalResidueReconstruct root D base (boundedColumnResidueRepresentative modulus r.val)
            modulus v) ∂Measure.count‖ ≤
      B * ∑ r : T, selectedResidueCellWeight modulus T V r *
        (2 * ∑ x, shiftedMatrixCountFactor (Unit ⊕ α) (Option K) * ε r x) := by
  apply selectedResidue_physical_index_test_error root D base modulus hmodulus T V hV hZ hc
    (fun r => shiftedProductGridProxy (fun _ : X => physicalCubeCoefficient root D)
      (fun _ => s) (fun _ => hM)
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V) P (residueProfileWidth_pos modulus V hmodulus hV) hP)
    (fun r => shiftedProductGridProxy_integrable _ _ _ _ _ _ _ _ (ha r) hentry)
    (fun r => 2 * ∑ x, shiftedMatrixCountFactor (Unit ⊕ α) (Option K) * ε r x) hB _ φ hφ
  intro r
  exact shiftedProductImage_count_error (fun _ : X => physicalCubeCoefficient root D)
    (fun _ => s) (fun _ => hM) _ _ P (residueProfileWidth_pos modulus V hmodulus hV) hP hP1
    (ha r) (hc r) hentry (ε r) (he r) (hsmall r)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Matrix

theorem selectedResidue_covered_product_comparison
    {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (base : I → ℤ) (modulus : I → ℕ)
    (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (density : (Option K × I → ℤ) → ℝ)
    {η δ : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ z ∈ rectangularWeightIndices 0 V 1,
      ‖(density z : ℂ) - affineCubeFourierSum frequency
        (fun j => translate (fun i => (base i : ℝ)) (p j)) c (fun k i => (z (k, i) : ℝ))‖ ≤ η)
    (hprojection :
      ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight 0 (fun s => affineSite root difference s)
          (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
          affineCubeFourierSum frequency (fun j => translate (fun i => (base i : ℝ)) (p j)) c
            (fun k i => (z (k, i) : ℝ)))) -
        (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
          (layeredSiteWeight 0 (fun s => affineSite root difference s)
            (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
            retainedSiteFourierSum U root difference frequency b c
              (affineCoveredSiteSample U root difference D
                (fun j => translate (fun i => (base i : ℝ)) (p j))
                (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
                (fun k i => (z (k, i) : ℝ)))))‖ ≤ δ)
    (s : (Unit ⊕ (Fin q)) ↪ Option K)
    (hM : ((physicalCubeCoefficient root (Matrix.of difference)).submatrix id s).det ≠ 0)
    (hmodulus : ∀ x, 0 < modulus x)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (P : I → (Unit ⊕ (Fin q)) → ℝ) (hP : ∀ x i, 0 < P x i) (hP1 : ∀ x i, 1 ≤ P x i)
    (ha : ∀ r : T, ∀ z, |residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus z| ≤
      residueProfileWidth modulus V z)
    (hentry : ∀ x i k, |normalizedIntegerColumns (physicalCubeCoefficient root (Matrix.of difference))
      (fun k => residueProfileWidth modulus V (k, x)) (P x) i k| ≤ 1)
    (ε : T → I → ℝ)
    (he : ∀ (r : T) x v, |(∏ i, P x i) *
      (((shiftedSmoothProductPMF
        (fun k => residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus (k, x))
        (fun k => residueProfileWidth modulus V (k, x))
        (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x))
        (shiftedSmoothProductMass_slice_pos _ _ (residueProfileWidth_pos modulus V hmodulus hV) (hc r) x)).map
        (fun z => physicalCubeCoefficient root (Matrix.of difference) *ᵥ z)) v).toReal -
      coefficientImageMask (physicalCubeCoefficient root (Matrix.of difference)) (P x)
        (selectedCoefficientDensity (physicalCubeCoefficient root (Matrix.of difference)) s hM
          (fun k => residueProfileWidth modulus V (k, x)) (P x)
          (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x)) (hP x)
          (shiftedUnitProfile
            (fun k => residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus (k, x))
            (fun k => residueProfileWidth modulus V (k, x)))) v| ≤ ε r x)
    (hsmall : ∀ r, (∑ x, shiftedMatrixCountFactor (Unit ⊕ (Fin q)) (Option K) * ε r x) ≤ 1)
    {Z : ℝ} (hZnorm : 0 < Z) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      (physicalCubeSiteTest test (physicalCubeRootDifferences root (Matrix.of difference) base z) *
        (density z : ℂ))) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∫ v, (shiftedProductGridProxy (fun _ : I => physicalCubeCoefficient root (Matrix.of difference))
          (fun _ => s) (fun _ => hM)
          (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
          (residueProfileWidth modulus V) P (residueProfileWidth_pos modulus V hmodulus hV) hP v : ℂ) *
          physicalCubeCoveredTest U root difference D p hm frequency b c test
            (physicalResidueReconstruct root (Matrix.of difference) base
              (boundedColumnResidueRepresentative modulus r.val) modulus v) ∂Measure.count) / (Z : ℂ)‖ ≤
      (η + δ + (∑ a, ‖c a‖) * ∑ r : T, selectedResidueCellWeight modulus T V r *
        (2 * ∑ x, shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) * ε r x)) / Z := by
  have hfirst := selectedResidue_density_projection_error U root difference D p hm frequency b c test htest
    base modulus T V hV hZ density hη happrox hprojection
  simp only [layeredSiteWeight_physicalCube] at hfirst
  have hsecond := selectedResidue_physical_product_test_error root (Matrix.of difference) base s hM
    modulus hmodulus T V hV hZ hc P hP hP1 ha hentry ε he hsmall
    (physicalCubeCoveredTest U root difference D p hm frequency b c test)
    (Finset.sum_nonneg (fun a _ => norm_nonneg (c a)))
    (fun v => physicalCubeCoveredTest_norm_le U root difference D p hm frequency b c test htest v)
  have h := (norm_sub_le_norm_sub_add_norm_sub _
    (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      physicalCubeCoveredTest U root difference D p hm frequency b c test
        (physicalCubeRootDifferences root (Matrix.of difference) base z)) _).trans (add_le_add hfirst hsecond)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZnorm]
  exact div_le_div_of_nonneg_right h hZnorm.le

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CanonicalSpatialSupportTwo
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Matrix

theorem canonicalSpatialSiteDensity_root_bound_two
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (v : (Unit ⊕ I) → ℝ)
    (hne : canonicalSpatialSiteDensity s root D hp W L hW hL v ≠ 0) :
    |v (.inl ())| ≤ 2 := by
  let H := 1 + W
  have hH : 0 < H := by dsimp [H]; linarith
  let P := physicalSpatialOutputScale I H 1 L
  have hP : ∀ i, 0 < P i := physicalSpatialOutputScale_pos I hH zero_lt_one hL
  let w := fun i => H / P i * v i
  have hn : normalizedFiberDensity (selectedSpatialPivot root D s) hp
      (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
      (anisotropicSpatialScale_pos I hH zero_lt_one) hP
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) w ≠ 0 := hne
  have hrow := normalizedFiberDensity_row_bound (selectedSpatialPivot root D s) hp
    (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
    (anisotropicSpatialScale_pos I hH zero_lt_one) hP (fun _ => zero_le_one)
    (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))
    (smoothSplitProfile_zero_outside (UnselectedColumn s) (Unit ⊕ I)) w hn
  have hscale (i) : P i * w i = H * v i := by
    dsimp only [w]
    field_simp [(hP i).ne']
  have hr : |H * v (.inl ())| ≤ H + W := by
    have h := hrow (.inl ())
    rw [hscale, selectedSpatial_root_row_mass] at h
    exact h.trans (add_le_add le_rfl hroot)
  rw [abs_mul, abs_of_pos hH] at hr
  dsimp only [H] at hr hH
  nlinarith

theorem canonicalZeroSpatialJointDensity_coordinate_bound_two
    {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]
    (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (v : (Σ _ : X, Unit ⊕ Empty) → ℝ)
    (hne : canonicalZeroSpatialJointDensity s root D hp hW hL v ≠ 0) :
    ∀ i : X, |v ⟨i, .inl ()⟩| ≤ 2 := by
  intro i
  apply canonicalSpatialSiteDensity_root_bound_two s root D hp hW hL hroot
    (fun a => v ⟨i, a⟩)
  change (∏ j : X, canonicalSpatialSiteDensity s root D hp W L hW hL
    (fun a => v ⟨j, a⟩)) ≠ 0 at hne
  exact (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelProductFiber
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {J : Type*} [Fintype J] [DecidableEq J]
  {Ω R : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

theorem pi_fiberLaw (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (residue : ∀ j, Ω j → R j) :
    (pi p).fiberLaw (fun x j => residue j (x j)) =
      pi (fun j => (p j).fiberLaw (residue j)) := by
  apply ext_weight
  funext r
  rw [fiberLaw_weight_eq_mass, pi_fiber_mass]
  change (∏ j, (p j).mass _) = ∏ j, ((p j).fiberLaw (residue j)).weight (r j)
  simp only [fiberLaw_weight_eq_mass]

theorem pi_complexMean_disintegrate (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (residue : ∀ j, Ω j → R j)
    (hp : ∀ j r, 0 < (p j).mass (Finset.univ.filter (fun x => residue j x = r)))
    (test : (∀ j, R j) → (∀ j, Ω j) → ℂ) :
    (pi p).complexMean (fun x => test (fun j => residue j (x j)) x) =
      (pi (fun j => (p j).fiberLaw (residue j))).complexMean (fun r =>
        (pi (fun j => (p j).condition
          (Finset.univ.filter (fun x => residue j x = r j)) (hp j (r j)))).complexMean
            (test r)) := by
  rw [(pi p).complexMean_disintegrate (fun x j => residue j (x j))
    (fun r => pi_fiber_mass_pos p residue r (fun j => hp j (r j))) test]
  rw [pi_fiberLaw]
  congr 1
  funext r
  rw [pi_condition_fiber]

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.OriginalKernelResidueRetained
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem intervalUniformWeights_residue_weight (a b : ℤ) (hab : a < b)
    (q : ℕ) [NeZero q] (v : ℤ) :
    ((intervalUniformWeights a b hab).fiberLaw
      (fun x => ((x : ℤ) : ZMod q))).weight (v : ZMod q) =
      ((Finset.filter (fun x => x ≡ v [ZMOD (q : ℤ)])
        (Finset.Ico a b)).card : ℝ) / ((b - a : ℤ) : ℝ) := by
  simp only [FiniteProbabilityWeights.fiberLaw, FiniteProbabilityWeights.fiberMean]
  simp only [ZMod.intCast_eq_intCast_iff]
  rw [intervalUniformWeights_mean]
  exact @integerInterval_indicator_expect a b hab.le
    (fun x : ℤ => x ≡ v [ZMOD (q : ℤ)]) (fun _ => Int.instDecidableModEq)

theorem intervalUniformWeights_residue_weight_error (a b : ℤ) (hab : a < b)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    |((intervalUniformWeights a b hab).fiberLaw
      (fun x => ((x : ℤ) : ZMod q))).weight r - 1 / (q : ℝ)| ≤
      1 / ((b - a : ℤ) : ℝ) := by
  have hL : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hr : (((r.val : ℕ) : ℤ) : ZMod q) = r := by simp
  rw [← hr, intervalUniformWeights_residue_weight]
  have hc := scalarResidue_card_absolute_error a b q r.val hab.le hq
  have heq :
      ((Finset.filter (fun x => x ≡ (r.val : ℤ) [ZMOD (q : ℤ)])
        (Finset.Ico a b)).card : ℝ) / ((b - a : ℤ) : ℝ) - 1 / (q : ℝ) =
      (((Finset.filter (fun x => x ≡ (r.val : ℤ) [ZMOD (q : ℤ)])
        (Finset.Ico a b)).card : ℝ) - ((b - a : ℤ) : ℝ) / (q : ℝ)) /
          ((b - a : ℤ) : ℝ) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (by simpa only [Int.cast_natCast] using hc) hL.le

theorem intervalUniformWeights_residue_l1_error (a b : ℤ) (hab : a < b)
    (q : ℕ) [NeZero q] :
    (∑ r : ZMod q, |((intervalUniformWeights a b hab).fiberLaw
      (fun x => ((x : ℤ) : ZMod q))).weight r - 1 / (q : ℝ)|) ≤
      (q : ℝ) / ((b - a : ℤ) : ℝ) := by
  calc
    _ ≤ ∑ _r : ZMod q, 1 / ((b - a : ℤ) : ℝ) := by
      exact Finset.sum_le_sum (fun r _ => intervalUniformWeights_residue_weight_error a b hab q r)
    _ = _ := by simp [ZMod.card, div_eq_mul_inv]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem scalarCubeResidueWeights_pi_complex_riemann {G I : Type*}
    [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (L M : G → ℕ) (hL : ∀ g, 0 < L g) (m : G → Option I → ℕ)
    (r : ∀ g i, ZMod (m g i)) (hm : ∀ g i, 0 < m g i)
    (hmM : ∀ g i, m g i ≤ M g)
    (hsize : ∀ g, (Fintype.card I + 1) * M g ≤ L g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant I * ((M g : ℝ) / L g) <
      volume.real (scalarCubeDomain I))
    (φ : (G → Option I → ℝ) → ℂ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) :
    ‖(FiniteProbabilityWeights.pi (fun g => scalarCubeResidueWeights I (L g) (M g) (hL g)
      (m g) (r g) (hm g) (hmM g) (hsize g))).complexMean
        (fun z => φ (fun g i => (z g i : ℝ) / L g)) -
      ∫ x, φ x ∂scalarCubeProductMeasure G I‖ ≤
      2 * (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) *
        ∑ g, (M g : ℝ) / L g := by
  have hreLip : LipschitzWith K (fun x => (φ x).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa only [dist_eq_norm] using hφ.dist_le_mul x y)
  have himLip : LipschitzWith K (fun x => (φ x).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa only [dist_eq_norm] using hφ.dist_le_mul x y)
  have hre := scalarCubeResidueWeights_pi_riemann L M hL m r hm hmM hsize hsmall
    (fun x => (φ x).re) hreLip hB
    (fun x => (Complex.abs_re_le_norm _).trans (hb x))
  have him := scalarCubeResidueWeights_pi_riemann L M hL m r hm hmM hsize hsmall
    (fun x => (φ x).im) himLip hB
    (fun x => (Complex.abs_im_le_norm _).trans (hb x))
  have hi : Integrable φ (scalarCubeProductMeasure G I) :=
    Integrable.mono' (integrable_const B) hφ.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have hire : (∫ x, φ x ∂scalarCubeProductMeasure G I).re =
      ∫ x, (φ x).re ∂scalarCubeProductMeasure G I := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hi).symm
  have hiim : (∫ x, φ x ∂scalarCubeProductMeasure G I).im =
      ∫ x, (φ x).im ∂scalarCubeProductMeasure G I := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hi).symm
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have h := add_le_add hre him
  simpa only [Complex.sub_re, Complex.sub_im, FiniteProbabilityWeights.complexMean_re,
    FiniteProbabilityWeights.complexMean_im, hire, hiim, ← two_mul, mul_assoc] using h

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

theorem kernelResidue_joint_complex_riemann (L q : ℕ) (hL : 0 < L) (hq : 0 < q)
    (r : G → Option I → ZMod q)
    (hsize : (Fintype.card I + 1) * q ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((q : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    (F : (G → Option I → ZMod q) → (G → Option I → ℝ) → ℂ)
    {K : ℝ≥0} {B : ℝ} (hF : LipschitzWith K (F r))
    (hB : 0 ≤ B) (hbound : ∀ x, ‖F r x‖ ≤ B) :
    ‖(FiniteProbabilityWeights.pi (fun g => scalarCubeResidueWeights I L q hL
        (fun _ => q) (r g) (fun _ => hq) (fun _ => le_rfl) hsize)).complexMean
        (fun z => F (fun g i => ((z g i : ℤ) : ZMod q))
          (fun g i => (z g i : ℝ) / L)) -
      ∫ x, F r x ∂scalarCubeProductMeasure G I‖ ≤
      2 * (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) *
        (Fintype.card G * ((q : ℝ) / L)) := by
  have he := (FiniteProbabilityWeights.pi (fun g => scalarCubeResidueWeights I L q hL
    (fun _ => q) (r g) (fun _ => hq) (fun _ => le_rfl) hsize)).complexMean_congr_support
    (f := fun z => F (fun g i => ((z g i : ℤ) : ZMod q)) (fun g i => (z g i : ℝ) / L))
    (g := fun z => F r (fun g i => (z g i : ℝ) / L)) (by
      intro z hz
      have hr := scalarCubeResiduePi_support (fun _ : G => L) (fun _ => q) (fun _ => hL)
        (fun _ _ => q) r (fun _ _ => hq) (fun _ _ => le_rfl) (fun _ => hsize) z hz
      rw [show (fun g i => ((z g i : ℤ) : ZMod q)) = r from funext (fun g => funext (hr g))])
  rw [he]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    scalarCubeResidueWeights_pi_complex_riemann (fun _ : G => L) (fun _ => q) (fun _ => hL)
      (fun _ _ => q) r (fun _ _ => hq) (fun _ _ => le_rfl) (fun _ => hsize)
      (fun _ => hsmall) (F r) hF hB hbound

theorem kernelResidue_polynomial_complex_riemann (L q : ℕ) (hL : 0 < L) (hq : 0 < q)
    (r : G → Option I → ZMod q)
    (hsize : (Fintype.card I + 1) * q ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((q : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    {Out : Type*} (poly : Out → MvPolynomial (G × Option I) ℤ)
    (φ : (Out → ZMod q) → (G → Option I → ℝ) → ℂ)
    {K : ℝ≥0} {B : ℝ} (hφ : ∀ v, LipschitzWith K (φ v))
    (hB : 0 ≤ B) (hbound : ∀ v x, ‖φ v x‖ ≤ B) :
    ‖(FiniteProbabilityWeights.pi (fun g => scalarCubeResidueWeights I L q hL
        (fun _ => q) (r g) (fun _ => hq) (fun _ => le_rfl) hsize)).complexMean
        (fun z => φ (fun o => ((MvPolynomial.eval (fun a => (z a.1 a.2 : ℤ)) (poly o) : ℤ) : ZMod q))
          (fun g i => (z g i : ℝ) / L)) -
      ∫ x, φ (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (fun a => r a.1 a.2) (poly o)) x ∂scalarCubeProductMeasure G I‖ ≤
      2 * (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) *
        (Fintype.card G * ((q : ℝ) / L)) := by
  let F := fun (v : G → Option I → ZMod q) =>
    φ (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (fun a => v a.1 a.2) (poly o))
  have h := kernelResidue_joint_complex_riemann L q hL hq r hsize hsmall
    F (hφ _) hB (hbound _)
  have heval (p : MvPolynomial (G × Option I) ℤ) (v : G × Option I → ℤ) :
      ((MvPolynomial.eval v p : ℤ) : ZMod q) =
        MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) (fun a => (v a : ZMod q)) p :=
    integerPolynomial_eval_residue p q v
  simpa only [F, heval] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
variable (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))
variable (q : ℕ) (hq : 0 < q) (r : ZMod q)
variable (hlength : scalarCubeNormalizationThreshold Empty q 32
  (256 * probabilityProfileLipschitz) ≤ principalIntervalLength K T γ)

include hK hT hγ hlarge in
theorem principalCoefficientResidue_normalizer_lower :
    let hs := scalarCubeNormalizationThreshold_spec Empty hlength
    1 / 2 ≤ (scalarCubeResidueWeights Empty (principalIntervalLength K T γ) q hs.1
      (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1).mean
      (fun z => principalIntervalWeight K T γ
        (fun i => (z i : ℝ) / principalIntervalLength K T γ)) := by
  let L := principalIntervalLength K T γ
  let w := principalIntervalWeight K T γ
  have hs := scalarCubeNormalizationThreshold_spec Empty hlength
  have hw := principalIntervalWeight_range hK hT hγ hlarge
  have hLip := principalIntervalWeight_lipschitz hK hT hγ hlarge
  have ht : (q : ℝ) * scalarCubeRiemannAllowance Empty 16
      (128 * probabilityProfileLipschitz) / (1 / 4) ≤ L := by
    convert hs.2.2.2 using 1
    simp only [scalarCubeRiemannAllowance, NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  have hb (x) : ‖w x‖ ≤ (16 : ℝ) := by
    rw [Real.norm_of_nonneg (hw x).1]
    exact (hw x).2
  have hr := scalarCubeResidueWeights_riemann_of_length Empty L q hs.1
    (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1 w hLip
    (by norm_num : (0 : ℝ) ≤ 16) hb (by norm_num : (0 : ℝ) < 1 / 4)
    hs.2.2.1 ht
  have h1 := scalarCubeResidueWeights_riemann_of_length Empty L q hs.1
    (fun _ => 1) (fun _ => 0) (fun _ => by norm_num) (fun _ => hq) hs.2.1 w hLip
    (by norm_num : (0 : ℝ) ≤ 16) hb (by norm_num : (0 : ℝ) < 1 / 4)
    hs.2.2.1 ht
  have hn : (scalarCubeResidueWeights Empty L q hs.1 (fun _ => 1) (fun _ => 0)
      (fun _ => by norm_num) (fun _ => hq) hs.2.1).mean
      (fun z => w (fun i => (z i : ℝ) / L)) = 1 :=
    (principalNormalizedSource hK hT hγ hlarge).normalized
  rw [hn] at h1
  have h1' := (abs_le.mp h1).2
  have hr' := (abs_le.mp hr).1
  dsimp only
  linarith

noncomputable def principalCoefficientResidueSource : NormalizedScalarCubeSource Empty :=
  normalizedScalarCubeSourceOfWeight Empty (principalIntervalLength K T γ) q
    (scalarCubeNormalizationThreshold_spec Empty hlength).1 (fun _ => q) (fun _ => r)
    (fun _ => hq) (fun _ => le_rfl)
    (scalarCubeNormalizationThreshold_spec Empty hlength).2.1
    (principalIntervalWeight K T γ) 16 (128 * probabilityProfileLipschitz) (by norm_num)
    (principalIntervalWeight_range hK hT hγ hlarge)
    (principalIntervalWeight_lipschitz hK hT hγ hlarge)
    (principalCoefficientResidue_normalizer_lower hK hT hγ hlarge q hq r hlength)

theorem principalCoefficientResidueSource_primitive (A : ℝ≥0) :
    ScalarCubePrimitiveBudget
      (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength) A
      (scalarCubePrimitiveEnvelope Empty A 32 (256 * probabilityProfileLipschitz) q) := by
  apply scalarCubePrimitiveBudget_of_raw_bounds _ A 32 (256 * probabilityProfileLipschitz) q
  · exact le_rfl
  · norm_num [principalCoefficientResidueSource, normalizedScalarCubeSourceOfWeight]
  · change 2 * (128 * probabilityProfileLipschitz) ≤ 256 * probabilityProfileLipschitz
    simp only [← mul_assoc]
    norm_num

private theorem weights_ext {X : Type*} [Fintype X] {p q : FiniteProbabilityWeights X}
    (h : ∀ x, p.weight x = q.weight x) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

private theorem residue_one_eq_uniform (L : ℕ) (hL : 0 < L) (hsize : 1 ≤ L) :
    scalarCubeResidueWeights Empty L 1 hL (fun _ => 1) (fun _ => 0)
      (fun _ => by norm_num) (fun _ => le_rfl) (by simpa using hsize) =
      integerScalarCubeWeights Empty L hL := by
  classical
  let p := integerScalarCubeWeights Empty L hL
  have hr : scalarCubeResidueSet Empty L (fun _ => 1) (fun _ => 0) = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro z
    apply (mem_scalarCubeResidueSet L (fun _ => 1) (fun _ => 0) z).mpr
    intro i
    exact Subsingleton.elim _ _
  have hm : p.mass Finset.univ = 1 := p.total
  apply weights_ext
  intro z
  change (p.condition _ _).weight z = p.weight z
  simp only [FiniteProbabilityWeights.condition, hr, Finset.mem_univ, ite_true, hm, div_one]

private theorem principalSource_baseLaw :
    (principalNormalizedSource hK hT hγ hlarge).baseLaw =
      integerScalarCubeWeights Empty (principalIntervalLength K T γ)
        (principalIntervalLength_pos hK hT hγ) :=
  residue_one_eq_uniform _ _ (Nat.succ_le_iff.mpr (principalIntervalLength_pos hK hT hγ))

private theorem reweight_mass_eq {X : Type*} [Fintype X] [DecidableEq X]
    (p : FiniteProbabilityWeights X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hn : p.mean w = 1) (G : Finset X) (hG : 0 < p.mass G) :
    (p.reweight w hw hn).mass G = p.mass G * (p.condition G hG).mean w := by
  rw [FiniteProbabilityWeights.mass_mul_condition_mean]
  simp [FiniteProbabilityWeights.mass, FiniteProbabilityWeights.mean,
    FiniteProbabilityWeights.reweight, mul_ite]

private theorem reweight_condition_weight {X : Type*} [Fintype X] [DecidableEq X]
    (p : FiniteProbabilityWeights X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hn : p.mean w = 1) (G : Finset X) (hG : 0 < p.mass G)
    (hGw : 0 < (p.reweight w hw hn).mass G) (z : X) :
    (p.condition G hG).weight z * (w z / (p.condition G hG).mean w) =
      ((p.reweight w hw hn).condition G hGw).weight z := by
  simp only [FiniteProbabilityWeights.condition]
  rw [reweight_mass_eq p w hw hn G hG]
  by_cases hz : z ∈ G
  · simp only [hz, ite_true, FiniteProbabilityWeights.reweight]
    change p.weight z / p.mass G * (w z / (p.condition G hG).mean w) =
      (p.weight z * w z) / (p.mass G * (p.condition G hG).mean w)
    ring
  · simp only [hz, ite_false, zero_div, zero_mul]

include hq hlength in
theorem principalCoefficientResidue_mass_pos :
    0 < (principalNormalizedSource hK hT hγ hlarge).source.mass
      (scalarCubeResidueSet Empty (principalIntervalLength K T γ)
        (fun _ => q) (fun _ => r)) := by
  let s := principalNormalizedSource hK hT hγ hlarge
  let G := scalarCubeResidueSet Empty (principalIntervalLength K T γ)
    (fun _ => q) (fun _ => r)
  have hs := scalarCubeNormalizationThreshold_spec Empty hlength
  have hG := scalarCubeResidue_mass_pos Empty (principalIntervalLength K T γ) q hs.1
    (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1
  have hGb : 0 < s.baseLaw.mass G := by
    rw [principalSource_baseLaw]
    exact hG
  have he := reweight_mass_eq s.baseLaw _ (fun z => (s.weight_range _).1) s.normalized G hGb
  change s.source.mass G = _ at he
  rw [he]
  apply mul_pos hGb
  have hz := principalCoefficientResidue_normalizer_lower hK hT hγ hlarge q hq r hlength
  have hz' : 1 / 2 ≤ (s.baseLaw.condition G hGb).mean
      (fun z => s.weight (fun i => (z i : ℝ) / s.length)) := by
    simp only [s, principalSource_baseLaw]
    exact hz
  linarith

theorem principalCoefficientResidueSource_law :
    (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).source =
      (principalNormalizedSource hK hT hγ hlarge).source.condition
        (scalarCubeResidueSet Empty (principalIntervalLength K T γ)
          (fun _ => q) (fun _ => r))
        (principalCoefficientResidue_mass_pos hK hT hγ hlarge q hq r hlength) := by
  classical
  let s := principalNormalizedSource hK hT hγ hlarge
  let G := scalarCubeResidueSet Empty (principalIntervalLength K T γ)
    (fun _ => q) (fun _ => r)
  have hs := scalarCubeNormalizationThreshold_spec Empty hlength
  have hG := scalarCubeResidue_mass_pos Empty (principalIntervalLength K T γ) q hs.1
    (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1
  have hGb : 0 < s.baseLaw.mass G := by
    rw [principalSource_baseLaw]
    exact hG
  let w := fun z : IntegerScalarCubeBox Empty s.length =>
    s.weight (fun i => (z i : ℝ) / s.length)
  have hp : scalarCubeResidueWeights Empty (principalIntervalLength K T γ) q hs.1
      (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1 =
      s.baseLaw.condition G hGb := by
    simp only [s, principalSource_baseLaw]
    rfl
  apply weights_ext (X := IntegerScalarCubeBox Empty (principalIntervalLength K T γ))
  intro z
  have hsour :
      (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).source.weight z =
        (scalarCubeResidueWeights Empty (principalIntervalLength K T γ) q hs.1
          (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1).weight z *
        (w z / (scalarCubeResidueWeights Empty (principalIntervalLength K T γ) q hs.1
          (fun _ => q) (fun _ => r) (fun _ => hq) (fun _ => le_rfl) hs.2.1).mean w) := rfl
  rw [hsour, hp]
  exact reweight_condition_weight s.baseLaw w (fun z => (s.weight_range _).1) s.normalized G hGb
    (principalCoefficientResidue_mass_pos hK hT hγ hlarge q hq r hlength) z

theorem principalCoefficientResidueSource_positive_support
    (z : IntegerScalarCubeBox Empty
      (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).length)
    (hz : (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).source.weight z ≠ 0) :
    ((principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).length : ℝ) / 4 ≤
      (z none : ℝ) := by
  apply principalNormalizedSource_positive_support hK hT hγ hlarge z
  rw [principalCoefficientResidueSource_law] at hz
  intro he
  apply hz
  simp [FiniteProbabilityWeights.condition, he]

open scoped Classical

theorem scalarCubeResidueSet_empty_eq_filter (L q : ℕ) (r : ZMod q) :
    scalarCubeResidueSet Empty L (fun _ => q) (fun _ => r) =
      Finset.univ.filter (fun z : IntegerScalarCubeBox Empty L => ((z none : ℤ) : ZMod q) = r) := by
  ext z
  simp only [mem_scalarCubeResidueSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h none
  · intro h i
    cases i with
    | none => exact h
    | some e => exact e.elim

include hq hlength in
theorem principalCoefficientResidue_mass_pos_filter :
    0 < (principalNormalizedSource hK hT hγ hlarge).source.mass
      (Finset.filter (α := IntegerScalarCubeBox Empty (principalIntervalLength K T γ))
        (fun z =>
        ((z none : ℤ) : ZMod q) = r) Finset.univ) := by
  have hf : Finset.filter (α := IntegerScalarCubeBox Empty (principalIntervalLength K T γ))
        (fun z =>
      ((z none : ℤ) : ZMod q) = r) Finset.univ =
      scalarCubeResidueSet Empty (principalIntervalLength K T γ) (fun _ => q) (fun _ => r) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_scalarCubeResidueSet]
    constructor
    · intro h a
      cases a with
      | none => exact h
      | some a => exact a.elim
    · exact fun h => h none
  rw [hf]
  exact principalCoefficientResidue_mass_pos hK hT hγ hlarge q hq r hlength

theorem principalCoefficientResidueSource_law_filter :
    (principalCoefficientResidueSource hK hT hγ hlarge q hq r hlength).source =
      (principalNormalizedSource hK hT hγ hlarge).source.condition
        (Finset.filter (α := IntegerScalarCubeBox Empty (principalIntervalLength K T γ))
        (fun z =>
          ((z none : ℤ) : ZMod q) = r) Finset.univ)
        (principalCoefficientResidue_mass_pos_filter hK hT hγ hlarge q hq r hlength) := by
  have hf : Finset.filter (α := IntegerScalarCubeBox Empty (principalIntervalLength K T γ))
        (fun z =>
      ((z none : ℤ) : ZMod q) = r) Finset.univ =
      scalarCubeResidueSet Empty (principalIntervalLength K T γ) (fun _ => q) (fun _ => r) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_scalarCubeResidueSet]
    constructor
    · intro h a
      cases a with
      | none => exact h
      | some a => exact a.elim
    · exact fun h => h none
  simpa only [hf] using principalCoefficientResidueSource_law hK hT hγ hlarge q hq r hlength

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hlong : scalarCubeNormalizationThreshold Empty q 32
  (256 * probabilityProfileLipschitz) ≤
    (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).length)

noncomputable def allocatedPrincipalCoefficientResidueSource : NormalizedScalarCubeSource Empty :=
  principalCoefficientResidueSource
    (K := (basisAxisScale (basis j) i : ℝ)) (T := (S.value : ℝ) ^ (j.val + 1))
    (γ := principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
    (by exact_mod_cast basisAxisScale_pos (basis j) i)
    (pow_pos (by exact_mod_cast S.positive) _)
    (principalProfileSize_pos (hR j) _)
    (integerAxisPrincipal_width (Nat.zero_lt_succ _) S.positive
      (principalProfileSize_pos (hR j) _) (S.gap j i hactive)) q hq r hlong

include hq hlong in
theorem allocatedPrincipalCoefficientResidue_mass_pos :
    0 < (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).source.mass
      (Finset.univ.filter (fun z => ((z none : ℤ) : ZMod q) = r)) :=
  principalCoefficientResidue_mass_pos_filter _ _ _ _ q hq r hlong

theorem allocatedPrincipalCoefficientResidueSource_law :
    (allocatedPrincipalCoefficientResidueSource q hq r B U basis hR S j i hactive hlong).source =
      (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).source.condition
        (Finset.univ.filter (fun z => ((z none : ℤ) : ZMod q) = r))
        (allocatedPrincipalCoefficientResidue_mass_pos q hq r B U basis hR S j i hactive hlong) :=
  principalCoefficientResidueSource_law_filter _ _ _ _ q hq r hlong

theorem allocatedPrincipalCoefficientResidueSource_primitive (A : ℝ≥0) :
    ScalarCubePrimitiveBudget
      (allocatedPrincipalCoefficientResidueSource q hq r B U basis hR S j i hactive hlong) A
      (scalarCubePrimitiveEnvelope Empty A 32 (256 * probabilityProfileLipschitz) q) :=
  principalCoefficientResidueSource_primitive _ _ _ _ q hq r hlong A

theorem allocatedPrincipalCoefficientResidueSource_positive_support
    (z : IntegerScalarCubeBox Empty
      (allocatedPrincipalCoefficientResidueSource q hq r B U basis hR S j i hactive hlong).length)
    (hz : (allocatedPrincipalCoefficientResidueSource q hq r B U basis hR S j i hactive hlong).source.weight z ≠ 0) :
    ((allocatedPrincipalCoefficientResidueSource q hq r B U basis hR S j i hactive hlong).length : ℝ) / 4 ≤
      (z none : ℝ) :=
  principalCoefficientResidueSource_positive_support _ _ _ _ q hq r hlong z hz

end VectorPolynomial

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerScalarCubeWeights_empty_residue_law (L q : ℕ) (hL : 0 < L)
    [NeZero q] :
    (integerScalarCubeWeights Empty L hL).fiberLaw
        (fun x => ((x none : ℤ) : ZMod q)) =
      (intervalUniformWeights 0 (L : ℤ) (by exact_mod_cast hL)).fiberLaw
        (fun x => (x.val : ZMod q)) := by
  apply FiniteProbabilityWeights.ext_weight
  funext r
  simpa only [FiniteProbabilityWeights.fiberLaw, FiniteProbabilityWeights.fiberMean] using
    integerScalarCubeWeights_zero_mean Empty L hL
      (fun z => if (z : ZMod q) = r then 1 else 0)

theorem integerScalarCubeWeights_empty_residue_mass_pos
    (L q : ℕ) (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L) (r : ZMod q) :
    0 < (integerScalarCubeWeights Empty L hL).mass
      (Finset.univ.filter (fun x => ((x none : ℤ) : ZMod q) = r)) := by
  rw [← scalarCubeResidueSet_empty_eq_filter]
  exact scalarCubeResidue_mass_pos Empty L q hL (fun _ => q) (fun _ => r)
    (fun _ => hq) (fun _ => le_rfl) (by simpa using hqL)

theorem integerScalarCubeWeights_empty_residue_condition
    (L q : ℕ) (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L) (r : ZMod q) :
    (integerScalarCubeWeights Empty L hL).condition
      (Finset.univ.filter (fun x => ((x none : ℤ) : ZMod q) = r))
      (integerScalarCubeWeights_empty_residue_mass_pos L q hL hq hqL r) =
    scalarCubeResidueWeights Empty L q hL (fun _ => q) (fun _ => r)
      (fun _ => hq) (fun _ => le_rfl) (by simpa using hqL) := by
  unfold scalarCubeResidueWeights
  congr 1
  exact (scalarCubeResidueSet_empty_eq_filter L q r).symm

theorem integerScalarCubeWeights_empty_residue_l1
    (L q : ℕ) (hL : 0 < L) [NeZero q] :
    (∑ r : ZMod q,
      |((integerScalarCubeWeights Empty L hL).fiberLaw
        (fun x => ((x none : ℤ) : ZMod q))).weight r -
          (FiniteProbabilityWeights.uniform (ZMod q)).weight r|) ≤ (q : ℝ) / L := by
  rw [integerScalarCubeWeights_empty_residue_law]
  simpa only [FiniteProbabilityWeights.uniform, ZMod.card, one_div, Int.cast_sub,
    Int.cast_natCast, Int.cast_zero, sub_zero] using
    intervalUniformWeights_residue_l1_error 0 L (by exact_mod_cast hL) q

theorem integerScalarCubeWeights_empty_pi_residue_disintegration
    {G : Type*} [Fintype G] [DecidableEq G]
    (L q : ℕ) [NeZero q] (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L)
    (test : (G → ZMod q) → (G → IntegerScalarCubeBox Empty L) → ℂ) :
    (FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty L hL)).complexMean
      (fun x => test (fun g => ((x g none : ℤ) : ZMod q)) x) =
    (FiniteProbabilityWeights.pi (fun _ : G =>
      (integerScalarCubeWeights Empty L hL).fiberLaw
        (fun x => ((x none : ℤ) : ZMod q)))).complexMean (fun r =>
      (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty L q hL
        (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
          (by simpa using hqL))).complexMean (test r)) := by
  rw [FiniteProbabilityWeights.pi_complexMean_disintegrate
    (fun _ : G => integerScalarCubeWeights Empty L hL)
    (fun _ x => ((x none : ℤ) : ZMod q))
    (fun _ r => integerScalarCubeWeights_empty_residue_mass_pos L q hL hq hqL r) test]
  apply congrArg (FiniteProbabilityWeights.pi (fun _ : G =>
    (integerScalarCubeWeights Empty L hL).fiberLaw
      (fun x => ((x none : ℤ) : ZMod q)))).complexMean
  funext r
  apply congrArg (fun p : FiniteProbabilityWeights (G → IntegerScalarCubeBox Empty L) =>
    p.complexMean (test r))
  apply congrArg FiniteProbabilityWeights.pi
  funext g
  exact integerScalarCubeWeights_empty_residue_condition L q hL hq hqL (r g)

theorem integerScalarCubeWeights_empty_pi_uniform_residue_error
    {G : Type*} [Fintype G] [DecidableEq G]
    (L q : ℕ) [NeZero q] (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L)
    (test : (G → ZMod q) → (G → IntegerScalarCubeBox Empty L) → ℂ)
    (hbound : ∀ r x, ‖test r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty L hL)).complexMean
      (fun x => test (fun g => ((x g none : ℤ) : ZMod q)) x) -
      𝔼 r : G → ZMod q,
        (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty L q hL
          (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
            (by simpa using hqL))).complexMean (test r)‖ ≤
      (Fintype.card G : ℝ) * ((q : ℝ) / L) := by
  let μ := (integerScalarCubeWeights Empty L hL).fiberLaw
    (fun x => ((x none : ℤ) : ZMod q))
  let ν := FiniteProbabilityWeights.uniform (ZMod q)
  let F (r : G → ZMod q) :=
    (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty L q hL
      (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
        (by simpa using hqL))).complexMean (test r)
  have hF (r : G → ZMod q) : ‖F r‖ ≤ 1 := by
    apply (FiniteProbabilityWeights.norm_complexMean_le_mean_norm _ _).trans
    exact (FiniteProbabilityWeights.mean_mono _ (hbound r)).trans_eq
      (FiniteProbabilityWeights.mean_const _ 1)
  rw [integerScalarCubeWeights_empty_pi_residue_disintegration L q hL hq hqL test,
    ← FiniteProbabilityWeights.pi_uniform_complexMean]
  exact (FiniteProbabilityWeights.norm_complexMean_sub_le_weight_l1
    (FiniteProbabilityWeights.pi (fun _ : G => μ))
    (FiniteProbabilityWeights.pi (fun _ : G => ν)) F hF).trans
      ((FiniteProbabilityWeights.pi_weight_l1_le_sum (fun _ : G => μ) (fun _ : G => ν)).trans
        ((Finset.sum_le_sum (fun _ _ => integerScalarCubeWeights_empty_residue_l1 L q hL)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem originalKernel_residue_slow_quadrature (L q : ℕ) [NeZero q]
    (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / L) <
      volume.real (scalarCubeDomain Empty))
    (F : (G → ZMod q) → (G → Option Empty → ℝ) → ℂ)
    {K : ℝ≥0} (hF : ∀ r, LipschitzWith K (F r))
    (hbound : ∀ r x, ‖F r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty L hL)).complexMean
        (fun z => F (fun g => ((z g none : ℤ) : ZMod q))
          (fun g i => (z g i : ℝ) / L)) -
      𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K)) *
          (Fintype.card G * ((q : ℝ) / L)) := by
  let test := fun (r : G → ZMod q) (z : G → IntegerScalarCubeBox Empty L) =>
    F r (fun g i => (z g i : ℝ) / L)
  let law := fun (r : G → ZMod q) => FiniteProbabilityWeights.pi
    (fun g : G => scalarCubeResidueWeights Empty L q hL
      (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl) (by simpa using hqL))
  let e : ℝ := 2 * (2 * scalarCubeGridBoundaryConstant Empty /
    volume.real (scalarCubeDomain Empty) + K) * (Fintype.card G * ((q : ℝ) / L))
  have hcond (r : G → ZMod q) :
      ‖(law r).complexMean (test r) - ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤ e := by
    simpa only [law, test, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      scalarCubeResidueWeights_pi_complex_riemann (fun _ : G => L) (fun _ => q) (fun _ => hL)
        (fun (_ : G) (_ : Option Empty) => q) (fun g _ => r g) (fun _ _ => hq)
        (fun _ _ => le_rfl) (fun _ => by simpa using hqL)
        (fun _ => hsmall) (F r) (hF r) zero_le_one (hbound r)
  have hmix := integerScalarCubeWeights_empty_pi_uniform_residue_error L q hL hq hqL
    test (fun r z => hbound r _)
  have havg : ‖(𝔼 r : G → ZMod q, (law r).complexMean (test r)) -
      𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤ e := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hcond r)).trans_eq (by simp)
  calc
    _ ≤ ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty L hL)).complexMean
        (fun z => test (fun g => ((z g none : ℤ) : ZMod q)) z) -
          𝔼 r : G → ZMod q, (law r).complexMean (test r)‖ +
        ‖(𝔼 r : G → ZMod q, (law r).complexMean (test r)) -
          𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Fintype.card G * ((q : ℝ) / L)) + e := add_le_add hmix havg
    _ = _ := by dsimp only [e]; ring

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem integerScalarCubeWeights_empty_pi_residue_disintegration_varying
    {G : Type*} [Fintype G] [DecidableEq G]
    (L : G → ℕ) (q : ℕ) [NeZero q] (hL : ∀ g, 0 < L g) (hq : 0 < q) (hqL : ∀ g, q ≤ L g)
    (test : (G → ZMod q) → (∀ g, IntegerScalarCubeBox Empty (L g)) → ℂ) :
    (FiniteProbabilityWeights.pi (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))).complexMean
      (fun x => test (fun g => ((x g none : ℤ) : ZMod q)) x) =
    (FiniteProbabilityWeights.pi (fun g : G =>
      (integerScalarCubeWeights Empty (L g) (hL g)).fiberLaw
        (fun x => ((x none : ℤ) : ZMod q)))).complexMean (fun r =>
      (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty (L g) q (hL g)
        (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
          (by simpa using hqL g))).complexMean (test r)) := by
  rw [FiniteProbabilityWeights.pi_complexMean_disintegrate
    (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))
    (fun _ x => ((x none : ℤ) : ZMod q))
    (fun g r => integerScalarCubeWeights_empty_residue_mass_pos (L g) q (hL g) hq (hqL g) r) test]
  apply congrArg (FiniteProbabilityWeights.pi (fun g : G =>
    (integerScalarCubeWeights Empty (L g) (hL g)).fiberLaw
      (fun x => ((x none : ℤ) : ZMod q)))).complexMean
  funext r
  apply congrArg (fun p : FiniteProbabilityWeights (∀ g, IntegerScalarCubeBox Empty (L g)) =>
    p.complexMean (test r))
  apply congrArg FiniteProbabilityWeights.pi
  funext g
  exact integerScalarCubeWeights_empty_residue_condition (L g) q (hL g) hq (hqL g) (r g)

theorem integerScalarCubeWeights_empty_pi_uniform_residue_error_varying
    {G : Type*} [Fintype G] [DecidableEq G]
    (L : G → ℕ) (q : ℕ) [NeZero q] (hL : ∀ g, 0 < L g) (hq : 0 < q) (hqL : ∀ g, q ≤ L g)
    (test : (G → ZMod q) → (∀ g, IntegerScalarCubeBox Empty (L g)) → ℂ)
    (hbound : ∀ r x, ‖test r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))).complexMean
      (fun x => test (fun g => ((x g none : ℤ) : ZMod q)) x) -
      𝔼 r : G → ZMod q,
        (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty (L g) q (hL g)
          (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
            (by simpa using hqL g))).complexMean (test r)‖ ≤
      ∑ g, (q : ℝ) / L g := by
  let μ := fun g => (integerScalarCubeWeights Empty (L g) (hL g)).fiberLaw
    (fun x => ((x none : ℤ) : ZMod q))
  let ν := FiniteProbabilityWeights.uniform (ZMod q)
  let F (r : G → ZMod q) :=
    (FiniteProbabilityWeights.pi (fun g : G => scalarCubeResidueWeights Empty (L g) q (hL g)
      (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl)
        (by simpa using hqL g))).complexMean (test r)
  have hF (r : G → ZMod q) : ‖F r‖ ≤ 1 := by
    apply (FiniteProbabilityWeights.norm_complexMean_le_mean_norm _ _).trans
    exact (FiniteProbabilityWeights.mean_mono _ (hbound r)).trans_eq
      (FiniteProbabilityWeights.mean_const _ 1)
  rw [integerScalarCubeWeights_empty_pi_residue_disintegration_varying L q hL hq hqL test,
    ← FiniteProbabilityWeights.pi_uniform_complexMean]
  exact (FiniteProbabilityWeights.norm_complexMean_sub_le_weight_l1
    (FiniteProbabilityWeights.pi (fun g : G => μ g))
    (FiniteProbabilityWeights.pi (fun _ : G => ν)) F hF).trans
      ((FiniteProbabilityWeights.pi_weight_l1_le_sum (fun g : G => μ g) (fun _ : G => ν)).trans
        (Finset.sum_le_sum (fun g _ => integerScalarCubeWeights_empty_residue_l1 (L g) q (hL g))))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem originalKernel_residue_slow_retained_quadrature
    {G Z : Type*} [Fintype G] [DecidableEq G] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (L q : ℕ) [NeZero q] (hL : 0 < L) (hq : 0 < q) (hqL : q ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / L) <
      volume.real (scalarCubeDomain Empty))
    (F : Z → (G → ZMod q) → (G → Option Empty → ℝ) → ℂ)
    (hMeas : ∀ r, Measurable (fun zx : Z × (G → Option Empty → ℝ) => F zx.1 r zx.2))
    {K : ℝ≥0} (hLip : ∀ z r, LipschitzWith K (F z r))
    (hbound : ∀ z r x, ‖F z r x‖ ≤ 1) :
    ‖(∫ z, (FiniteProbabilityWeights.pi
        (fun _ : G => integerScalarCubeWeights Empty L hL)).complexMean
          (fun y => F z (fun g => ((y g none : ℤ) : ZMod q))
            (fun g i => (y g i : ℝ) / L)) ∂μ) -
      ∫ z, 𝔼 r : G → ZMod q,
        ∫ x, F z r x ∂scalarCubeProductMeasure G Empty ∂μ‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K)) *
          (Fintype.card G * ((q : ℝ) / L)) := by
  let p := FiniteProbabilityWeights.pi
    (fun _ : G => integerScalarCubeWeights Empty L hL)
  let a (z : Z) := p.complexMean
    (fun y => F z (fun g => ((y g none : ℤ) : ZMod q))
      (fun g i => (y g i : ℝ) / L))
  let b (z : Z) := 𝔼 r : G → ZMod q,
    ∫ x, F z r x ∂scalarCubeProductMeasure G Empty
  have haMeas : Measurable a := by
    unfold a FiniteProbabilityWeights.complexMean
    apply Finset.measurable_sum
    intro y _
    exact measurable_const.mul ((hMeas _).comp (measurable_id.prodMk measurable_const))
  have haBound (z : Z) : ‖a z‖ ≤ 1 := by
    apply (p.norm_complexMean_le_mean_norm _).trans
    exact (p.mean_mono (fun y => hbound z _ _)).trans_eq (p.mean_const 1)
  have haInt : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' haMeas.aestronglyMeasurable (ae_of_all μ haBound)
  have hiMeas (r : G → ZMod q) :
      StronglyMeasurable (fun z => ∫ x, F z r x ∂scalarCubeProductMeasure G Empty) :=
    (hMeas r).stronglyMeasurable.integral_prod_right'
  have hiBound (z : Z) (r : G → ZMod q) :
      ‖∫ x, F z r x ∂scalarCubeProductMeasure G Empty‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (scalarCubeProductMeasure G Empty) (hbound z r))
  have hbMeas : Measurable b := by
    unfold b
    simp only [Fintype.expect_eq_sum_div_card]
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun r _ => (hiMeas r).measurable)
  have hbBound (z : Z) : ‖b z‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hiBound z r)).trans_eq (by simp)
  have hbInt : Integrable b μ :=
    (integrable_const (1 : ℝ)).mono' hbMeas.aestronglyMeasurable (ae_of_all μ hbBound)
  change ‖(∫ z, a z ∂μ) - ∫ z, b z ∂μ‖ ≤ _
  rw [← integral_sub haInt hbInt]
  have he := ae_of_all μ (fun z =>
    originalKernel_residue_slow_quadrature L q hL hq hqL hsmall
      (F z) (hLip z) (hbound z))
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedJointMaskedDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

noncomputable def dominatedDensityRatio {X : Type*} (D A : X → ℝ) (x : X) : ℂ :=
  (A x / D x : ℝ)

theorem dominatedDensityRatio_mul {X : Type*} (D A : X → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x) (x : X) :
    (D x : ℂ) * dominatedDensityRatio D A x = (A x : ℂ) := by
  by_cases hD : D x = 0
  · have hAx : A x = 0 := le_antisymm (by simpa [hD] using hAD x) (hA x)
    simp [dominatedDensityRatio, hD, hAx]
  · simp only [dominatedDensityRatio, Complex.ofReal_div]
    field_simp [hD]

theorem dominatedDensityRatio_nonneg {X : Type*} (D A : X → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x) (x : X) :
    0 ≤ (dominatedDensityRatio D A x).re :=
  div_nonneg (hA x) ((hA x).trans (hAD x))

theorem dominatedDensityRatio_norm_le {X : Type*} (D A : X → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x) (x : X) :
    ‖dominatedDensityRatio D A x‖ ≤ 1 := by
  have hD0 := (hA x).trans (hAD x)
  rw [dominatedDensityRatio, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hA x) hD0)]
  by_cases hD : D x = 0
  · simp [hD]
  · exact (div_le_one (lt_of_le_of_ne hD0 (Ne.symm hD))).mpr (hAD x)

theorem dominatedDensityRatio_measurable {X : Type*} [MeasurableSpace X]
    (D A : X → ℝ) (hD : Measurable D) (hA : Measurable A) :
    Measurable (dominatedDensityRatio D A) :=
  Complex.measurable_ofReal.comp (hA.div hD)

theorem dominatedDensityRatio_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D A : X → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x) :
    (∫ x, (D x : ℂ) * dominatedDensityRatio D A x ∂μ) =
      ((∫ x, A x ∂μ) : ℂ) := by
  simp_rw [dominatedDensityRatio_mul D A hA hAD]

theorem selectedResidueDensityPMF_maskedMean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D A : (K × I → ℤ) → ℝ) (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) :
    (∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D
      (fun x => (hA x).trans (hAD x)) hD x).toReal : ℂ) * dominatedDensityRatio D A x) =
      (selectedResidueDensityMass modulus G V A : ℂ) /
        (selectedResidueDensityMass modulus G V D : ℂ) := by
  rw [selectedResidueDensityPMF_complexMean]
  simp_rw [dominatedDensityRatio_mul D A hA hAD]
  rw [← selectedResidueDensityMass_complex modulus G V hV hZ]

theorem selectedResidueDensityPMF_maskedMean_error {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D A : (K × I → ℤ) → ℝ) (hA : ∀ x, 0 ≤ A x) (hAD : ∀ x, A x ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    {a E ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hlower : 1 / 2 ≤ selectedResidueDensityMass modulus G V D)
    (herror : |selectedResidueDensityMass modulus G V A - a| ≤ E)
    (hmass : |selectedResidueDensityMass modulus G V D - 1| ≤ ε) :
    ‖(∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D
      (fun x => (hA x).trans (hAD x)) hD x).toReal : ℂ) * dominatedDensityRatio D A x) -
      (a : ℂ)‖ ≤ 2 * E + 2 * ε := by
  have hnum : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
      ((D x : ℂ) * dominatedDensityRatio D A x)) - (a : ℂ)‖ ≤ E := by
    simp_rw [dominatedDensityRatio_mul D A hA hAD]
    rw [← selectedResidueDensityMass_complex modulus G V hV hZ,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact herror
  have hcap : ‖(a : ℂ)‖ ≤ 1 := by simpa [Real.norm_of_nonneg ha.1] using ha.2
  simpa using selectedResidueDensityPMF_error modulus G V hV hZ D
    (fun x => (hA x).trans (hAD x)) hD (dominatedDensityRatio D A)
    hlower hnum hmass hcap

theorem selectedResidueDensityPMF_event_error {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D A : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (event : (K × I → ℤ) → Prop) [DecidablePred event]
    (hmask : ∀ x, D x * (if event x then 1 else 0) = A x)
    {a E ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hlower : 1 / 2 ≤ selectedResidueDensityMass modulus G V D)
    (herror : |selectedResidueDensityMass modulus G V A - a| ≤ E)
    (hmass : |selectedResidueDensityMass modulus G V D - 1| ≤ ε) :
    |(∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if event x then 1 else 0)) - a| ≤ 2 * E + 2 * ε := by
  let f : (K × I → ℤ) → ℂ := fun x => if event x then 1 else 0
  have hprod (x) : (D x : ℂ) * f x = (A x : ℂ) := by
    simpa only [f, Complex.ofReal_mul, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
      using congrArg Complex.ofReal (hmask x)
  have hnum : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
      ((D x : ℂ) * f x)) - (a : ℂ)‖ ≤ E := by
    simp_rw [hprod]
    rw [← selectedResidueDensityMass_complex modulus G V hV hZ,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact herror
  have hcap : ‖(a : ℂ)‖ ≤ 1 := by simpa [Real.norm_of_nonneg ha.1] using ha.2
  have h := selectedResidueDensityPMF_error modulus G V hV hZ D hD0 hD f hlower hnum hmass hcap
  have hid : (∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * f x) =
      ((∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if event x then 1 else 0) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_tsum, Complex.ofReal_mul, apply_ite,
      Complex.ofReal_one, Complex.ofReal_zero, f]
  rw [hid, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

theorem maskedDensity_integral_of_sample_law
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) (μ : Measure Y) (sample : X → Y) (hsample : Measurable sample)
    (D A : Y → ℝ) (hDm : Measurable D) (hAm : Measurable A)
    (hA0 : ∀ y, 0 ≤ A y) (hAD : ∀ y, A y ≤ D y)
    (hlaw : ρ.map sample = realDensityMeasure μ D)
    (f : X → ℝ) (hmask : ∀ᵐ x ∂ρ, A (sample x) = f x * D (sample x)) :
    (∫ y, A y ∂μ) = ∫ x, f x ∂ρ := by
  have hD0 : ∀ y, 0 ≤ D y := fun y => (hA0 y).trans (hAD y)
  have hDae : ∀ᵐ y ∂realDensityMeasure μ D, D y ≠ 0 :=
    realDensityMeasure_ae_of_support μ D hDm _ (fun y hy => hy)
  rw [← hlaw] at hDae
  have hDs : ∀ᵐ x ∂ρ, D (sample x) ≠ 0 :=
    ae_of_ae_map hsample.aemeasurable hDae
  let φ := dominatedDensityRatio D A
  have hφ : Measurable φ := dominatedDensityRatio_measurable D A hDm hAm
  have hφsample : (fun x => φ (sample x)) =ᵐ[ρ] fun x => (f x : ℂ) := by
    filter_upwards [hDs, hmask] with x hx hAx
    simp only [φ, dominatedDensityRatio, hAx, mul_div_cancel_right₀ _ hx]
  apply Complex.ofReal_injective
  calc
    Complex.ofReal (∫ y, A y ∂μ) = ∫ y, (A y : ℂ) ∂μ := integral_ofReal.symm
    _ = ∫ y, (D y : ℂ) * φ y ∂μ := by
      simp only [φ, dominatedDensityRatio_mul D A hA0 hAD]
    _ = ∫ y, φ y ∂realDensityMeasure μ D :=
      (realDensityMeasure_integral_complex μ D hDm hD0 φ).symm
    _ = ∫ x, φ (sample x) ∂ρ := by
      rw [← hlaw]
      exact integral_map hsample.aemeasurable hφ.aestronglyMeasurable
    _ = ∫ x, (f x : ℂ) ∂ρ := integral_congr_ae hφsample
    _ = Complex.ofReal (∫ x, f x ∂ρ) := integral_ofReal

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem allocatedMaskedCoefficientDensity_continuous
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (q : ℕ) (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (allocatedMaskedCoefficientDensity B U b o S q mask) := by
  have hk := allocatedCoefficientJointAmbientKernel_bounds B U b S o C V hC hV hR hσ
  exact (maskedIntegerTorusKernel_lipschitz q mask hmask _ hk.2 (fun x => (hk.1 x).1)
    (allocatedCoefficientJointAmbientKernel_support B U b S o)).continuous.comp
    (coefficientAmbientTorus_continuous U)

include hC hV in
theorem allocatedMaskedCoefficientDensity_le_density
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    0 ≤ allocatedMaskedCoefficientDensity B U b o S q mask x ∧
      allocatedMaskedCoefficientDensity B U b o S q mask x ≤
        allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice U) q x) := by
  have hk := allocatedCoefficientJointAmbientKernel_bounds B U b S o C V hC hV hR hσ
  have hrange := maskedIntegerTorusKernel_range q mask hmask
    (allocatedCoefficientJointAmbientKernel B U b S o)
    (show 0 ≤ (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) by positivity)
    hk.1 (allocatedCoefficientJointAmbientKernel_support B U b S o) (coefficientAmbientTorus U x)
  refine ⟨hrange.1, ?_⟩
  have hle := maskedIntegerTorusKernel_le q mask (fun r => (hmask r).2)
    (allocatedCoefficientJointAmbientKernel B U b S o) (fun z => (hk.1 z).1)
    (allocatedCoefficientJointAmbientKernel_support B U b S o) (coefficientAmbientTorus U x)
  rw [← coefficientAmbientTorus_cover,
    allocatedCoefficientJointAmbientKernel_density B U b hb o S hR hσ hσ1 Cinv hCinv hchart hsmall] at hle
  exact hle

theorem allocatedMaskedCoefficientDensity_local
    (q : ℕ) (hq : 0 < q)
    (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (y : CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ℝ)
    (hy : ∀ i, |y i| < 1/2)
    (k : CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ℤ)
    (hx : coefficientAmbientTorus U x =
      fun i => (((y i + (k i : ℝ)) / q : ℝ) : UnitAddCircle)) :
    allocatedMaskedCoefficientDensity B U b o S q mask x =
      mask (fun i => (-k i : ZMod q)) * allocatedCoefficientJointAmbientKernel B U b S o y := by
  rw [allocatedMaskedCoefficientDensity, hx]
  exact maskedIntegerTorusKernel_local q hq mask _
    (allocatedCoefficientJointAmbientKernel_support B U b S o) y hy k

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

noncomputable def allocatedMaskedTiltedConstant (m : ℕ) : ℕ :=
  Classical.choose (exists_affine_coefficient_cover_tilted_family_comparison.{0, 0, 0, 0} m)

theorem allocatedMaskedTiltedConstant_ge_two (m : ℕ) :
    2 ≤ allocatedMaskedTiltedConstant m :=
  (Classical.choose_spec (exists_affine_coefficient_cover_tilted_family_comparison.{0, 0, 0, 0} m)).1

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedMaskedCoefficientDensity_one
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    allocatedMaskedCoefficientDensity B U b o S q (fun _ => 1) x =
      allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice U) q x) := by
  rw [allocatedMaskedCoefficientDensity, maskedIntegerTorusKernel_one,
    ← coefficientAmbientTorus_cover,
    allocatedCoefficientJointAmbientKernel_density B U b hb o S hR hσ hσ1 Cinv hCinv hchart hsmall]

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_masked_density_tilted_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) (hq : 0 < q)
    (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, (stride x : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let D := allocatedCoefficientDensity B U b hb o hR hσ S
    let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
    let A := allocatedMaskedCoefficientDensity B U b o S q mask
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    let Dphysical := fun z => D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      ‖(∑' z, ((selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal : ℂ) *
          dominatedDensityRatio Dc A (sample z)) - ((∫ x, A x ∂μ) : ℂ)‖ ≤ 4 * (2 * δ + ε) := by
  dsimp only
  let D := allocatedCoefficientDensity B U b hb o hR hσ S
  let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
  let A := allocatedMaskedCoefficientDensity B U b o S q mask
  let f := dominatedDensityRatio Dc A
  have hpair (a : Bool) := exists_allocated_masked_coefficient_uniform_fourier B U b o S C V hC hV
    hR hσ q (fun r => if a then mask r else 1)
    (by intro r; cases a <;> simp [hmask r]) hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
    hCP hVP hqP hδ hδP
  choose F inst frequency coeff hcard hfreq hmass happ using hpair
  let _ := inst
  have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ S hσ1 Cinv hCinv hchart hsmall μ ν
  have hDc := coefficientCover_density_integral U μ q hq D hspec.2.2.1 hspec.2.2.2.1
  have hdom := allocatedMaskedCoefficientDensity_le_density B U b o S C V hC hV hb
    hR hσ hσ1 Cinv hCinv hchart hsmall q mask hmask
  have hA0 : ∀ x, 0 ≤ A x := fun x => (hdom x).1
  have hAD : ∀ x, A x ≤ Dc x := fun x => (hdom x).2
  have hone : allocatedMaskedCoefficientDensity B U b o S q (fun _ => 1) = Dc := by
    funext x
    exact allocatedMaskedCoefficientDensity_one B U b hb o S hR hσ hσ1 Cinv hCinv hchart hsmall q x
  have hDccont : Continuous Dc := by
    rw [← hone]
    exact allocatedMaskedCoefficientDensity_continuous B U b o S C V hC hV hR hσ q
      (fun _ => 1) (fun _ => by constructor <;> norm_num)
  have hAcont : Continuous A := allocatedMaskedCoefficientDensity_continuous
    B U b o S C V hC hV hR hσ q mask hmask
  have hf : AEStronglyMeasurable f μ :=
    (dominatedDensityRatio_measurable Dc A hDccont.measurable hAcont.measurable).aestronglyMeasurable
  have happ' (a : Bool) (x) :
      ‖(Dc x : ℂ) * (if a then f x else 1) - coefficientTorusFourierSum U (frequency a) (coeff a) x‖ ≤ δ := by
    cases a
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_one, hone] using happ false x
    · simpa only [↓reduceIte, f, dominatedDensityRatio_mul Dc A hA0 hAD, A] using happ true x
  have hresult := (Classical.choose_spec (exists_affine_coefficient_cover_tilted_family_comparison.{0, 0, 0, 0} m)).2
    F hPs hX hframe U μ (by positivity) (Real.exp_le_exp.mpr hfreqPs) frequency hfreq coeff
    (by positivity) (Real.exp_le_exp.mpr hmassPs) hmass poly hp hm q hq hqPs stride hstride
    hSmax hSmaxPs hρ hε hρPs hεPs hstrideMax H hsize hrank hRs cells hcells width hwidth hwide
    Dc hDc.1 hDc.2 (fun x => hspec.2.1 _) f hf (dominatedDensityRatio_norm_le Dc A hA0 hAD)
    hδ.le happ' hsmallError
  have hsample : (fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      Dc (affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ)))) =
      (fun z => D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))) := by
    funext z
    exact coefficientCover_density_sample U poly hm q hq D _
  have hint := dominatedDensityRatio_integral μ Dc A hA0 hAD
  refine ⟨fun z => hspec.2.1 _, ?_⟩
  simpa only [hsample, f, hint, Dc, A, D] using hresult

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_joint_masked_density_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) (hq : 0 < q)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, (stride x : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (mask : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride →
      (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r z, mask r z ∈ Set.Icc (0 : ℝ) 1)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let D := allocatedCoefficientDensity B U b hb o hR hσ S
    let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
    let A := fun r => allocatedMaskedCoefficientDensity B U b o S q (mask r)
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ => D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      ‖(∑' z, ((selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal : ℂ) *
          dominatedDensityRatio Dc (A (columnResiduePattern stride z)) (sample z)) -
        ∑' z, ((selectedResidueSmoothPMF stride cells width hwidth hZ z).toReal : ℂ) *
          ((∫ x, A (columnResiduePattern stride z) x ∂μ) : ℂ)‖ ≤ 12 * (2 * δ + ε) := by
  dsimp only
  let D := allocatedCoefficientDensity B U b hb o hR hσ S
  let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
  let A := fun r => allocatedMaskedCoefficientDensity B U b o S q (mask r)
  let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
    affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
  let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ => D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
  let φ := fun z => dominatedDensityRatio Dc (A (columnResiduePattern stride z)) (sample z)
  have hlocal (r : cells) := exists_allocated_masked_density_tilted_comparison B U b hb o S C V hC hV
    hR hσ hσ1 Cinv hCinv hchart hsmall q hq (mask r.val) (hmask r.val)
    hP hmP hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP hqP hδ hδP μ ν poly hp hm
    hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride hSmax hSmaxPs hstrideMax
    H hsize hrank hRs {r.val} (Finset.singleton_nonempty _) width hwidth hwide hfreqPs hmassPs hsmallError
  choose hD0r hZr hDr hmassr hlower hupper htestr using hlocal
  have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ S hσ1 Cinv hCinv hchart hsmall μ ν
  have hD0 : ∀ z, 0 ≤ Dphysical z := fun z => hspec.2.1 _
  have hZ := selectedResidueSmoothWeight_mass_pos_of_singletons stride cells hcells width hwidth hZr
  let w : FiniteProbabilityWeights cells :=
    ⟨selectedResidueCellWeight stride cells width,
      selectedResidueCellWeight_nonneg stride cells width,
      selectedResidueCellWeight_sum stride cells width hwidth hZ⟩
  have hglobalmass : |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε := by
    rw [selectedResidueDensityMass_singleton_mixture stride cells width hwidth hZ hZr]
    exact w.abs_mean_sub_const_le _ 1 (2 * δ + ε) hmassr
  have hlo : 1/2 ≤ selectedResidueDensityMass stride cells width Dphysical := by
    have := (abs_le.mp hglobalmass).1
    linarith
  have hhi : selectedResidueDensityMass stride cells width Dphysical ≤ 3/2 := by
    have := (abs_le.mp hglobalmass).2
    linarith
  have hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical := by linarith
  have hdom (r) := allocatedMaskedCoefficientDensity_le_density B U b o S C V hC hV hb
    hR hσ hσ1 Cinv hCinv hchart hsmall q (mask r) (hmask r)
  have hA0 (r) : ∀ x, 0 ≤ A r x := fun x => (hdom r x).1
  have hAD (r) : ∀ x, A r x ≤ Dc x := fun x => (hdom r x).2
  have hφ : ∀ z, ‖φ z‖ ≤ 1 := fun z =>
    dominatedDensityRatio_norm_le Dc (A _) (hA0 _) (hAD _) _
  have hraw (r : cells) :
      ‖(∑' z, ((selectedResidueSmoothPMF stride {r.val} width hwidth (hZr r) z).toReal : ℂ) *
        ((Dphysical z : ℂ) * φ z)) - ((∫ x, A r.val x ∂μ) : ℂ)‖ ≤
      4 * (2 * δ + ε) + (2 * δ + ε) := by
    apply selectedResidueDensityPMF_raw_error stride {r.val} width hwidth (hZr r)
      Dphysical hD0 (hDr r) φ hφ ?_ (hmassr r)
    rw [selectedResidueDensityPMF_singleton_complexMean_congr stride r.val width hwidth (hZr r)
      Dphysical hD0 (hDr r) φ
      (fun z => dominatedDensityRatio Dc (A r.val) (sample z))
      (fun z hz => by simp only [φ, hz])]
    exact htestr r
  have hDc := coefficientCover_density_integral U μ q hq D hspec.2.2.1 hspec.2.2.2.1
  have htarget (r : cells) : ‖((∫ x, A r.val x ∂μ) : ℂ)‖ ≤ 1 := by
    rw [← dominatedDensityRatio_integral μ Dc (A r.val) (hA0 _) (hAD _)]
    exact norm_density_integral_le_one μ Dc hDc.1 (fun x => hspec.2.1 _) hDc.2 _
      (dominatedDensityRatio_norm_le Dc (A _) (hA0 _) (hAD _))
  refine ⟨hD0, hZ, hDpos, hglobalmass, hlo, hhi, ?_⟩
  have he := selectedResidueDensityPMF_singleton_mixture_error stride cells width hwidth hZ hZr
    Dphysical hD0 hDpos φ (fun r => ((∫ x, A r.val x ∂μ) : ℂ))
    hsmallError hraw hmassr htarget
  have htargetMean : (∑' z, ((selectedResidueSmoothPMF stride cells width hwidth hZ z).toReal : ℂ) *
      ((∫ x, A (columnResiduePattern stride z) x ∂μ) : ℂ)) =
      ∑ r : cells, (selectedResidueCellWeight stride cells width r : ℂ) * ((∫ x, A r.val x ∂μ) : ℂ) := by
    rw [selectedResidueSmoothPMF_singleton_mixture stride cells width hwidth hZ hZr]
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg (fun t : ℂ => (selectedResidueCellWeight stride cells width r : ℂ) * t)
      (selectedResidueSmoothPMF_singleton_residue_mean stride r.val width hwidth (hZr r)
        (fun rr => ((∫ x, A rr x ∂μ) : ℂ)))
  rw [htargetMean]
  convert he using 1
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedSpatialResidueMaskedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_spatial_residue_masked_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) (hq : 0 < q)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (mask : ((Option (LayerSamplerVariables G I n B) × X) → ZMod q) →
      (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r z, mask r z ∈ Set.Icc (0 : ℝ) 1)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let D := allocatedCoefficientDensity B U b hb o hR hσ S
    let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
    let A := fun r => allocatedMaskedCoefficientDensity B U b o S q (mask r)
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ => D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      ‖(∑' z, ((selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal : ℂ) *
          dominatedDensityRatio Dc (A (fun v => (z v : ZMod q))) (sample z)) -
        ∑' z, ((selectedResidueSmoothPMF stride cells width hwidth hZ z).toReal : ℂ) *
          ((∫ x, A (fun v => (z v : ZMod q)) x ∂μ) : ℂ)‖ ≤ 12 * (2 * δ + ε) := by
  let (x : X) : NeZero (stride x) := ⟨(hstride x).ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  let refined := fun x => stride x * q
  let hdiv := fun x => dvd_mul_right (stride x) q
  let fine := selectedResidueRefinement stride refined hdiv cells
  let fmask := fun r => mask (refinedColumnExtraResidue stride q r)
  have hfine : fine.Nonempty := selectedResidueRefinement_nonempty stride refined hdiv cells hcells
  have hresult := exists_allocated_joint_masked_density_comparison B U b hb o S C V hC hV
    hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
    hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs
    refined (fun x => Nat.mul_pos (hstride x) hq) hSmax hSmaxPs hstrideMax H hsize hrank hRs
    fine hfine fmask (fun r => hmask _) width hwidth hwide hfreqPs hmassPs hsmallError
  dsimp only at hresult ⊢
  obtain ⟨hD0, hZref, hDref, hmassref, hlower, hupper, herror⟩ := hresult
  let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
    allocatedCoefficientDensity B U b hb o hR hσ S
      (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ)))
  have hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z := by
    rwa [selectedResidueSmoothMass_refinement] at hZref
  have hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical := by
    rwa [selectedResidueDensityMass_refinement] at hDref
  have hpmf := selectedResidueSmoothPMF_refinement stride refined hdiv cells width hwidth hZ hZref
  have htilt := selectedResidueDensityPMF_refinement stride refined hdiv cells width hwidth
    hZ hZref Dphysical hD0 hDpos hDref
  have hmaskpattern (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      fmask (columnResiduePattern refined z) = mask (fun v => (z v : ZMod q)) := by
    simp only [fmask, refinedColumnExtraResidue, refined, columnResidueReduction_pattern]
    rfl
  dsimp only [fine] at hmassref hlower hupper herror
  dsimp only [Dphysical] at htilt
  refine ⟨hD0, hZ, hDpos, ?_, ?_, ?_, ?_⟩
  · simpa only [selectedResidueDensityMass_refinement] using hmassref
  · simpa only [selectedResidueDensityMass_refinement] using hlower
  · simpa only [selectedResidueDensityMass_refinement] using hupper
  · simpa only [htilt, hpmf, hmaskpattern] using herror

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueMaskedTest
noncomputable section
namespace OAI

section

namespace Erdos3

theorem selectedResidueDensityPMF_mean_congr_density
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (f g : (K × I → ℤ) → ℂ)
    (hfg : ∀ x, (D x : ℂ) * f x = (D x : ℂ) * g x) :
    (∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * f x) =
      ∑' x, ((selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal : ℂ) * g x := by
  rw [selectedResidueDensityPMF_complexMean, selectedResidueDensityPMF_complexMean]
  simp_rw [hfg]

theorem selectedResidueDensityPMF_masked_test
    {K I Y : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D A : Y → ℝ) (hA : ∀ y, 0 ≤ A y) (hAD : ∀ y, A y ≤ D y)
    (sample : (K × I → ℤ) → Y)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (sample x)))
    (test : (K × I → ℤ) → ℂ)
    (hmask : ∀ x, (D (sample x) : ℂ) * test x = (A (sample x) : ℂ)) :
    (∑' x, ((selectedResidueDensityPMF modulus G V hV hZ (fun x => D (sample x))
      (fun x => (hA (sample x)).trans (hAD (sample x))) hD x).toReal : ℂ) * test x) =
      ∑' x, ((selectedResidueDensityPMF modulus G V hV hZ (fun x => D (sample x))
        (fun x => (hA (sample x)).trans (hAD (sample x))) hD x).toReal : ℂ) *
          dominatedDensityRatio D A (sample x) := by
  apply selectedResidueDensityPMF_mean_congr_density
  intro x
  rw [hmask x, dominatedDensityRatio_mul D A hA hAD]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineKernelResidueRetained
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem originalKernel_residue_slow_quadrature_varying
    {G : Type*} [Fintype G] [DecidableEq G]
    (L : G → ℕ) (q : ℕ) [NeZero q]
    (hL : ∀ g, 0 < L g) (hq : 0 < q) (hqL : ∀ g, q ≤ L g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / L g) <
      volume.real (scalarCubeDomain Empty))
    (F : (G → ZMod q) → (G → Option Empty → ℝ) → ℂ)
    {K : ℝ≥0} (hF : ∀ r, LipschitzWith K (F r))
    (hbound : ∀ r x, ‖F r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))).complexMean
        (fun z => F (fun g => ((z g none : ℤ) : ZMod q))
          (fun g i => (z g i : ℝ) / L g)) -
      𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K)) *
          (∑ g, (q : ℝ) / L g) := by
  let test := fun (r : G → ZMod q) (z : ∀ g, IntegerScalarCubeBox Empty (L g)) =>
    F r (fun g i => (z g i : ℝ) / L g)
  let law := fun (r : G → ZMod q) => FiniteProbabilityWeights.pi
    (fun g : G => scalarCubeResidueWeights Empty (L g) q (hL g)
      (fun _ => q) (fun _ => r g) (fun _ => hq) (fun _ => le_rfl) (by simpa using hqL g))
  let e : ℝ := 2 * (2 * scalarCubeGridBoundaryConstant Empty /
    volume.real (scalarCubeDomain Empty) + K) * (∑ g, (q : ℝ) / L g)
  have hcond (r : G → ZMod q) :
      ‖(law r).complexMean (test r) - ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤ e := by
    simpa only [law, test, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      scalarCubeResidueWeights_pi_complex_riemann L (fun _ => q) hL
        (fun (_ : G) (_ : Option Empty) => q) (fun g _ => r g) (fun _ _ => hq)
        (fun _ _ => le_rfl) (fun g => by simpa using hqL g)
        hsmall (F r) (hF r) zero_le_one (hbound r)
  have hmix := integerScalarCubeWeights_empty_pi_uniform_residue_error_varying L q hL hq hqL
    test (fun r z => hbound r _)
  have havg : ‖(𝔼 r : G → ZMod q, (law r).complexMean (test r)) -
      𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ ≤ e := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hcond r)).trans_eq (by simp)
  calc
    _ ≤ ‖(FiniteProbabilityWeights.pi (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))).complexMean
        (fun z => test (fun g => ((z g none : ℤ) : ZMod q)) z) -
          𝔼 r : G → ZMod q, (law r).complexMean (test r)‖ +
        ‖(𝔼 r : G → ZMod q, (law r).complexMean (test r)) -
          𝔼 r : G → ZMod q, ∫ x, F r x ∂scalarCubeProductMeasure G Empty‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ g, (q : ℝ) / L g) + e := add_le_add hmix havg
    _ = _ := by dsimp only [e]; ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {G R : Type*} [Fintype G] [DecidableEq G]

theorem affineKernel_residue_slow_quadrature
    (H : G → ℕ) (q : ℕ) [NeZero q] (hH : ∀ g, 0 < H g)
    (hq : 0 < q) (hqH : ∀ g, q ≤ H g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H g) <
      volume.real (scalarCubeDomain Empty))
    (lower : G → ℝ) (step S : ℝ) (hS : 0 < S) (hstep : 0 ≤ step)
    (hspan : ∀ g, step * ((H g - 1 : ℕ) : ℝ) ≤ S)
    (residueMap : (G → ZMod q) → R) (F : R → (G → ℝ) → ℂ)
    {K : ℝ≥0} (hF : ∀ r, LipschitzWith K (F r))
    (hbound : ∀ r x, ‖F r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (H g) (hH g))).complexMean
        (fun z => F (residueMap (fun g => ((z g none : ℤ) : ZMod q)))
          (fun g => (lower g + step * (z g none : ℝ)) / S)) -
      𝔼 r : G → ZMod q, ∫ x,
        F (residueMap r) (affineKernelContinuousPoint lower step S H x)
          ∂scalarCubeProductMeasure G Empty‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K) + K) * ∑ g, (q : ℝ) / H g := by
  let p := FiniteProbabilityWeights.pi
    (fun g => integerScalarCubeWeights Empty (H g) (hH g))
  let test := fun r x => F (residueMap r) (affineKernelContinuousPoint lower step S H x)
  have htest (r : G → ZMod q) : LipschitzWith K (test r) := by
    simpa only [test, Function.comp_def, mul_one] using (hF (residueMap r)).comp
      (affineKernelContinuousPoint_lipschitz lower step S H hS hstep hspan)
  have hquad := originalKernel_residue_slow_quadrature_varying H q hH hq hqH
    hsmall test htest (fun r x => hbound _ _)
  have hsum : (∑ g, (1 : ℝ) / H g) ≤ ∑ g, (q : ℝ) / H g := by
    apply Finset.sum_le_sum
    intro g _
    exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  have hpoint :
      ‖p.complexMean (fun z => F (residueMap (fun g => ((z g none : ℤ) : ZMod q)))
          (fun g => (lower g + step * (z g none : ℝ)) / S)) -
        p.complexMean (fun z => test (fun g => ((z g none : ℤ) : ZMod q))
          (fun g i => (z g i : ℝ) / H g))‖ ≤ (K : ℝ) * ∑ g, (q : ℝ) / H g := by
    apply (p.norm_complexMean_sub_le _ _ (fun _ => (K : ℝ) * ∑ g, (q : ℝ) / H g) ?_).trans_eq
      (p.mean_const _)
    intro z hz
    rw [← dist_eq_norm]
    exact ((hF _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((affineKernelEndpoint_dist_le lower step S H hH hS hstep hspan z hz).trans hsum)
      K.coe_nonneg)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hpoint hquad).trans_eq (by ring))

theorem affineKernel_integer_residue_slow_quadrature
    (H : G → ℕ) (q : ℕ) [NeZero q] (hH : ∀ g, 0 < H g)
    (hq : 0 < q) (hqH : ∀ g, q ≤ H g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H g) <
      volume.real (scalarCubeDomain Empty))
    (start : G → ℤ) (step : ℤ) (S : ℝ) (hS : 0 < S) (hstep : 0 ≤ step)
    (hspan : ∀ g, (step : ℝ) * ((H g - 1 : ℕ) : ℝ) ≤ S)
    (F : (G → ZMod q) → (G → ℝ) → ℂ)
    {K : ℝ≥0} (hF : ∀ r, LipschitzWith K (F r))
    (hbound : ∀ r x, ‖F r x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (H g) (hH g))).complexMean
        (fun z => F (fun g => ((start g + step * (z g none : ℤ) : ℤ) : ZMod q))
          (fun g => ((start g + step * (z g none : ℤ) : ℤ) : ℝ) / S)) -
      𝔼 r : G → ZMod q, ∫ x,
        F (fun g => (start g : ZMod q) + (step : ZMod q) * r g)
          (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * x g none) / S)
          ∂scalarCubeProductMeasure G Empty‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K) + K) * ∑ g, (q : ℝ) / H g := by
  have h := affineKernel_residue_slow_quadrature H q hH hq hqH hsmall
      (fun g => (start g : ℝ)) (step : ℝ) S hS (by exact_mod_cast hstep) hspan
      (fun r g => (start g : ZMod q) + (step : ZMod q) * r g) F hF hbound
  simp only [Int.cast_add, Int.cast_mul] at ⊢
  convert h using 1
  rfl

omit [Fintype G] [DecidableEq G] in

theorem affineKernel_span_of_contained
    (H : G → ℕ) (hH : ∀ g, 0 < H g) (start : G → ℤ)
    (step S : ℕ) (hstep : 0 < step)
    (hcontained : ∀ g, integerProgressionSupport (start g) (step : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S : ℤ)) :
    ∀ g, (step : ℝ) * ((H g - 1 : ℕ) : ℝ) ≤ S := by
  intro g
  have hfirst := hcontained g
    (integerProgressionSupport_point (start g) step (H g) hstep 0 (hH g))
  have hlast := hcontained g
    (integerProgressionSupport_point (start g) step (H g) hstep (H g - 1) (by
      have := hH g
      omega))
  have hc : (0 : ℤ) ≤ start g := by simpa using (Finset.mem_Ico.mp hfirst).1
  have he : start g + (step : ℤ) * ((H g - 1 : ℕ) : ℤ) < S :=
    (Finset.mem_Ico.mp hlast).2
  have hs : (step : ℤ) * ((H g - 1 : ℕ) : ℤ) ≤ S := by omega
  exact_mod_cast hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem originalKernel_residue_slow_retained_quadrature_varying
    {G Z : Type*} [Fintype G] [DecidableEq G] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (L : G → ℕ) (q : ℕ) [NeZero q] (hL : ∀ g, 0 < L g) (hq : 0 < q)
    (hqL : ∀ g, q ≤ L g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / L g) <
      volume.real (scalarCubeDomain Empty))
    (F : Z → (G → ZMod q) → (G → Option Empty → ℝ) → ℂ)
    (hMeas : ∀ r, Measurable (fun zx : Z × (G → Option Empty → ℝ) => F zx.1 r zx.2))
    {K : ℝ≥0} (hLip : ∀ z r, LipschitzWith K (F z r))
    (hbound : ∀ z r x, ‖F z r x‖ ≤ 1) :
    ‖(∫ z, (FiniteProbabilityWeights.pi
        (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))).complexMean
          (fun y => F z (fun g => ((y g none : ℤ) : ZMod q))
            (fun g i => (y g i : ℝ) / L g)) ∂μ) -
      ∫ z, 𝔼 r : G → ZMod q,
        ∫ x, F z r x ∂scalarCubeProductMeasure G Empty ∂μ‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K)) *
          (∑ g, (q : ℝ) / L g) := by
  let p := FiniteProbabilityWeights.pi
    (fun g : G => integerScalarCubeWeights Empty (L g) (hL g))
  let a (z : Z) := p.complexMean
    (fun y => F z (fun g => ((y g none : ℤ) : ZMod q))
      (fun g i => (y g i : ℝ) / L g))
  let b (z : Z) := 𝔼 r : G → ZMod q,
    ∫ x, F z r x ∂scalarCubeProductMeasure G Empty
  have haMeas : Measurable a := by
    unfold a FiniteProbabilityWeights.complexMean
    apply Finset.measurable_sum
    intro y _
    exact measurable_const.mul ((hMeas _).comp (measurable_id.prodMk measurable_const))
  have haBound (z : Z) : ‖a z‖ ≤ 1 := by
    apply (p.norm_complexMean_le_mean_norm _).trans
    exact (p.mean_mono (fun y => hbound z _ _)).trans_eq (p.mean_const 1)
  have haInt : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' haMeas.aestronglyMeasurable (ae_of_all μ haBound)
  have hiMeas (r : G → ZMod q) :
      StronglyMeasurable (fun z => ∫ x, F z r x ∂scalarCubeProductMeasure G Empty) :=
    (hMeas r).stronglyMeasurable.integral_prod_right'
  have hiBound (z : Z) (r : G → ZMod q) :
      ‖∫ x, F z r x ∂scalarCubeProductMeasure G Empty‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (scalarCubeProductMeasure G Empty) (hbound z r))
  have hbMeas : Measurable b := by
    unfold b
    simp only [Fintype.expect_eq_sum_div_card]
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun r _ => (hiMeas r).measurable)
  have hbBound (z : Z) : ‖b z‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hiBound z r)).trans_eq (by simp)
  have hbInt : Integrable b μ :=
    (integrable_const (1 : ℝ)).mono' hbMeas.aestronglyMeasurable (ae_of_all μ hbBound)
  change ‖(∫ z, a z ∂μ) - ∫ z, b z ∂μ‖ ≤ _
  rw [← integral_sub haInt hbInt]
  have he := ae_of_all μ (fun z =>
    originalKernel_residue_slow_quadrature_varying L q hL hq hqL hsmall
      (F z) (hLip z) (hbound z))
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem affineKernel_residue_slow_retained_quadrature
    {G R Z : Type*} [Fintype G] [DecidableEq G] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (H : G → ℕ) (q : ℕ) [NeZero q] (hH : ∀ g, 0 < H g)
    (hq : 0 < q) (hqH : ∀ g, q ≤ H g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H g) <
      volume.real (scalarCubeDomain Empty))
    (lower : G → ℝ) (step S : ℝ) (hS : 0 < S) (hstep : 0 ≤ step)
    (hspan : ∀ g, step * ((H g - 1 : ℕ) : ℝ) ≤ S)
    (residueMap : (G → ZMod q) → R) (F : Z → R → (G → ℝ) → ℂ)
    (hMeas : ∀ r, Measurable (fun zx : Z × (G → ℝ) => F zx.1 r zx.2))
    {K : ℝ≥0} (hLip : ∀ z r, LipschitzWith K (F z r))
    (hbound : ∀ z r x, ‖F z r x‖ ≤ 1) :
    ‖(∫ z, (FiniteProbabilityWeights.pi
        (fun g => integerScalarCubeWeights Empty (H g) (hH g))).complexMean
          (fun y => F z (residueMap (fun g => ((y g none : ℤ) : ZMod q)))
            (fun g => (lower g + step * (y g none : ℝ)) / S)) ∂μ) -
      ∫ z, 𝔼 r : G → ZMod q, ∫ x,
        F z (residueMap r) (affineKernelContinuousPoint lower step S H x)
          ∂scalarCubeProductMeasure G Empty ∂μ‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty /
        volume.real (scalarCubeDomain Empty) + K) + K) * ∑ g, (q : ℝ) / H g := by
  let p := FiniteProbabilityWeights.pi
    (fun g => integerScalarCubeWeights Empty (H g) (hH g))
  let a (z : Z) := p.complexMean
    (fun y => F z (residueMap (fun g => ((y g none : ℤ) : ZMod q)))
      (fun g => (lower g + step * (y g none : ℝ)) / S))
  let b (z : Z) := 𝔼 r : G → ZMod q,
    ∫ x, F z (residueMap r) (affineKernelContinuousPoint lower step S H x)
      ∂scalarCubeProductMeasure G Empty
  have haMeas : Measurable a := by
    unfold a FiniteProbabilityWeights.complexMean
    apply Finset.measurable_sum
    intro y _
    exact measurable_const.mul ((hMeas _).comp (measurable_id.prodMk measurable_const))
  have haBound (z : Z) : ‖a z‖ ≤ 1 := by
    apply (p.norm_complexMean_le_mean_norm _).trans
    exact (p.mean_mono (fun y => hbound z _ _)).trans_eq (p.mean_const 1)
  have haInt : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' haMeas.aestronglyMeasurable (ae_of_all μ haBound)
  have hAffine : Measurable (affineKernelContinuousPoint lower step S H) :=
    (affineKernelContinuousPoint_lipschitz lower step S H hS hstep hspan).continuous.measurable
  have hiMeas (r : G → ZMod q) :
      StronglyMeasurable (fun z => ∫ x,
        F z (residueMap r) (affineKernelContinuousPoint lower step S H x)
          ∂scalarCubeProductMeasure G Empty) := by
    have hm : Measurable (fun zx : Z × (G → Option Empty → ℝ) =>
        F zx.1 (residueMap r) (affineKernelContinuousPoint lower step S H zx.2)) :=
      (hMeas _).comp (measurable_fst.prodMk (hAffine.comp measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'
  have hiBound (z : Z) (r : G → ZMod q) :
      ‖∫ x, F z (residueMap r) (affineKernelContinuousPoint lower step S H x)
        ∂scalarCubeProductMeasure G Empty‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (ae_of_all (scalarCubeProductMeasure G Empty) (fun x => hbound z _ _))
  have hbMeas : Measurable b := by
    unfold b
    simp only [Fintype.expect_eq_sum_div_card]
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun r _ => (hiMeas r).measurable)
  have hbBound (z : Z) : ‖b z‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hiBound z r)).trans_eq (by simp)
  have hbInt : Integrable b μ :=
    (integrable_const (1 : ℝ)).mono' hbMeas.aestronglyMeasurable (ae_of_all μ hbBound)
  change ‖(∫ z, a z ∂μ) - ∫ z, b z ∂μ‖ ≤ _
  rw [← integral_sub haInt hbInt]
  have he := ae_of_all μ (fun z =>
    affineKernel_residue_slow_quadrature H q hH hq hqH hsmall lower step S hS hstep hspan
      residueMap (F z) (hLip z) (hbound z))
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedJointWeightedReferenceComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem selectedJointFiniteLaw_weighted_reference_comparison
    {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T V D)
    (f : B → (K × I → ℤ) → ℂ) (hf : ∀ a z, ‖f a z‖ ≤ 1)
    {ε η : ℝ}
    (hmass : ∀ a, |selectedResidueDensityMass modulus T V (D a) - 1| ≤ η)
    (htest : ∀ a,
      ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
          (f a z * (D a z : ℂ))) -
        ∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) * f a z‖ ≤ ε) :
    ‖(selectedJointFiniteLaw A hA modulus T V hV hZ D hD0 hD).complexMean
        (fun z => f z.1.val z.2.val) -
      (selectedJointReference A hA modulus T V hV hZ).complexMean
        (fun z => f z.1.val z.2.val)‖ ≤ η + ε := by
  let p := FiniteProbabilityWeights.uniformFinset A hA
  let q := selectedResidueFiniteLaw modulus T V hV hZ
  let test (z : A × rectangularWeightIndices 0 V 1) := f z.1.val z.2.val
  let density (z : A × rectangularWeightIndices 0 V 1) := D z.1.val z.2.val
  have hraw := p.norm_complexMean_sub_le
    (fun a => q.complexMean (fun z => (D a.val z.val : ℂ) * f a.val z.val))
    (fun a => q.complexMean (fun z => f a.val z.val)) (fun _ => ε) (by
      intro a _
      change ‖(selectedResidueFiniteLaw modulus T V hV hZ).complexMean
          (fun z => (D a.val z.val : ℂ) * f a.val z.val) -
        (selectedResidueFiniteLaw modulus T V hV hZ).complexMean
          (fun z => f a.val z.val)‖ ≤ ε
      rw [selectedResidueFiniteLaw_complexMean modulus T V hV hZ
          (fun z => (D a.val z : ℂ) * f a.val z),
        selectedResidueFiniteLaw_complexMean modulus T V hV hZ (f a.val)]
      simpa only [mul_comm (D a.val _ : ℂ)] using htest a.val)
  rw [p.mean_const] at hraw
  have hraw' : ‖(p.prod q).complexMean (fun z => (density z : ℂ) * test z) -
      (p.prod q).complexMean test‖ ≤ ε := by
    simpa only [FiniteProbabilityWeights.complexMean_prod, density, test] using hraw
  have hglobal : 0 < (selectedJointReference A hA modulus T V hV hZ).mean density := by
    rw [selectedJointReference_densityMass]
    exact hD
  have hnorm := (selectedJointReference A hA modulus T V hV hZ).normalizedDensityTest_remove_normalization
    density (fun z => hD0 z.1.val z.2.val) hglobal test (fun z => hf z.1.val z.2.val)
  rw [selectedJointReference_densityMass] at hnorm
  have hnorm' := hnorm.trans (selectedJointDensityMass_close A hA modulus T V D hmass)
  rw [selectedJointFiniteLaw_complexMean]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hnorm' hraw')

theorem selectedJointFiniteLaw_weighted_reference_real_comparison
    {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T V D)
    (f : B → (K × I → ℤ) → ℝ) (hf : ∀ a z, |f a z| ≤ 1)
    {ε η : ℝ}
    (hmass : ∀ a, |selectedResidueDensityMass modulus T V (D a) - 1| ≤ η)
    (htest : ∀ a,
      |(∑' z, (selectedResidueSmoothPMF modulus T V hV hZ z).toReal * (f a z * D a z)) -
        ∑' z, (selectedResidueSmoothPMF modulus T V hV hZ z).toReal * f a z| ≤ ε) :
    |(selectedJointFiniteLaw A hA modulus T V hV hZ D hD0 hD).mean
        (fun z => f z.1.val z.2.val) -
      (selectedJointReference A hA modulus T V hV hZ).mean
        (fun z => f z.1.val z.2.val)| ≤ η + ε := by
  have h := selectedJointFiniteLaw_weighted_reference_comparison A hA modulus T V hV hZ
    D hD0 hD (fun a z => (f a z : ℂ))
    (fun a z => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf a z)
    hmass (fun a => by
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using htest a)
  simpa only [FiniteProbabilityWeights.complexMean_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.UnconditionedJointFrameDomination
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open FiniteProbabilityWeights
open scoped BigOperators Classical

theorem jointIntegerFrame_uniform_base_cap_at {K I : Type*}
    [Fintype K] [Fintype I]
    (A : Finset (I → ℤ)) (hA : A.Nonempty)
    (noise y : Option K × I → ℤ) :
    (uniformFinset A hA).mean
      (fun a => if jointIntegerFrame (a.val, noise) = (fun k i => y (k, i)) then 1 else 0) ≤
      (A.card : ℝ)⁻¹ *
        (if (fun k i => noise (some k, i)) = (fun k i => y (some k, i)) then 1 else 0) := by
  by_cases hslope : (fun k i => noise (some k, i)) = (fun k i => y (some k, i))
  · simp only [hslope, ite_true, mul_one]
    by_cases hex : ∃ a : A, jointIntegerFrame (a.val, noise) = (fun k i => y (k, i))
    · obtain ⟨a, ha⟩ := hex
      have heq (b : A) :
          jointIntegerFrame (b.val, noise) = (fun k i => y (k, i)) ↔ b = a := by
        constructor
        · intro hb
          apply Subtype.ext
          funext i
          have h := congrFun (congrFun (hb.trans ha.symm) none) i
          exact add_right_cancel h
        · rintro rfl
          exact ha
      simp only [mean, heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact (uniformFinset_weight A hA a).le
    · have hn (a : A) : jointIntegerFrame (a.val, noise) ≠ (fun k i => y (k, i)) :=
        fun ha => hex ⟨a, ha⟩
      simp only [hn, ite_false, mean_const]
      positivity
  · have hn (a : A) : jointIntegerFrame (a.val, noise) ≠ (fun k i => y (k, i)) := by
      intro ha
      apply hslope
      funext k i
      exact congrFun (congrFun ha (some k)) i
    simp only [hn, ite_false, mean_const, hslope, mul_zero, le_refl]

theorem jointIntegerFrame_uniform_base_cap {K I Ω : Type*}
    [Fintype K] [Fintype I] [Fintype Ω]
    (A : Finset (I → ℤ)) (hA : A.Nonempty)
    (q : FiniteProbabilityWeights Ω)
    (noise : Ω → (Option K × I → ℤ)) (y : Option K × I → ℤ) :
    ((uniformFinset A hA).prod q).mean
      (fun z => if jointIntegerFrame (z.1.val, noise z.2) = (fun k i => y (k, i))
        then 1 else 0) ≤
      (A.card : ℝ)⁻¹ * q.mean
        (fun z => if (fun k i => noise z (some k, i)) = (fun k i => y (some k, i))
          then 1 else 0) := by
  rw [mean_prod]
  calc
    _ = q.mean (fun z => (uniformFinset A hA).mean
        (fun a => if jointIntegerFrame (a.val, noise z) = (fun k i => y (k, i))
          then 1 else 0)) := by
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ q.mean (fun z => (A.card : ℝ)⁻¹ *
        (if (fun k i => noise z (some k, i)) = (fun k i => y (some k, i))
          then 1 else 0)) :=
      q.mean_mono (fun z => jointIntegerFrame_uniform_base_cap_at A hA (noise z) y)
    _ = _ := by
      simp only [mean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

variable {K I : Type*} [Fintype K] [Fintype I]

def selectedJointFrameBoxMap
    (bases : Finset (I → ℤ)) (width : Option K × I → ℝ)
    (sourceLo sourceHi : Option K × I → ℤ)
    (hframe : ∀ z : bases × rectangularWeightIndices 0 width 1, ∀ t,
      jointIntegerFrame (z.1.val,z.2.val) t.1 t.2 ∈ Finset.Ico (sourceLo t) (sourceHi t))
    (z : bases × rectangularWeightIndices 0 width 1) :
    ∀ t, Finset.Ico (sourceLo t) (sourceHi t) :=
  fun t => ⟨jointIntegerFrame (z.1.val,z.2.val) t.1 t.2, hframe z t⟩

theorem selectedJointReference_frame_cap
    (bases : Finset (I → ℤ)) (hbases : bases.Nonempty)
    (width : Option K × I → ℝ) (hwidth : ∀ t, 0 < width t)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} width z)
    (hscale : ∀ t : K × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some t.1,t.2))
    (y : Option K × I → ℤ) :
    (selectedJointReference bases hbases (fun _ => 1) {0} width hwidth hZ).mean
      (fun z => if jointIntegerFrame (z.1.val,z.2.val) = (fun k i => y (k,i)) then 1 else 0) ≤
      (bases.card : ℝ)⁻¹ * ∏ t : K × I, 2 / width (some t.1,t.2) := by
  have hbase := jointIntegerFrame_uniform_base_cap bases hbases
    (selectedResidueFiniteLaw (fun _ => 1) {0} width hwidth hZ) (fun z => z.val) y
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (selectedResidueFiniteLaw_one_slopes_cap width hwidth hZ hscale (fun k i => y (some k,i)))
    (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem selectedJointReference_frame_box_domination
    (bases : Finset (I → ℤ)) (hbases : bases.Nonempty)
    (width : Option K × I → ℝ) (hwidth : ∀ t, 0 < width t)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} width z)
    (hscale : ∀ t : K × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some t.1,t.2))
    (sourceLo sourceHi : Option K × I → ℤ) (hsource : ∀ t, sourceLo t < sourceHi t)
    (hframe : ∀ z : bases × rectangularWeightIndices 0 width 1, ∀ t,
      jointIntegerFrame (z.1.val,z.2.val) t.1 t.2 ∈ Finset.Ico (sourceLo t) (sourceHi t))
    {p : ℝ}
    (hbudget : (∏ t, ((sourceHi t - sourceLo t : ℤ) : ℝ)) *
      ((bases.card : ℝ)⁻¹ * ∏ t : K × I, 2 / width (some t.1,t.2)) ≤ Real.exp p)
    (y : ∀ t, Finset.Ico (sourceLo t) (sourceHi t)) :
    ((selectedJointReference bases hbases (fun _ => 1) {0} width hwidth hZ).fiberLaw
      (selectedJointFrameBoxMap bases width sourceLo sourceHi hframe)).weight y ≤
      Real.exp p * (integerBoxUniformWeights sourceLo sourceHi hsource).weight y := by
  rw [FiniteProbabilityWeights.fiberLaw_weight]
  unfold FiniteProbabilityWeights.fiberMean
  have he (z : bases × rectangularWeightIndices 0 width 1) :
      selectedJointFrameBoxMap bases width sourceLo sourceHi hframe z = y ↔
      jointIntegerFrame (z.1.val,z.2.val) = (fun k i => (y (k,i)).val) := by
    constructor
    · intro h
      funext k i
      exact congrArg Subtype.val (congrFun h (k,i))
    · intro h
      funext t
      apply Subtype.ext
      exact congrFun (congrFun h t.1) t.2
  simp_rw [he]
  apply (selectedJointReference_frame_cap bases hbases width hwidth hZ hscale
    (fun t => (y t).val)).trans
  rw [integerBoxUniformWeights_weight_eq_inv_volume]
  have hv := integerBox_volume_pos sourceLo sourceHi hsource
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hv).mpr
  rw [mul_comm]
  exact hbudget

theorem selectedJointReference_frame_box_eventProbability
    (bases : Finset (I → ℤ)) (hbases : bases.Nonempty)
    (width : Option K × I → ℝ) (hwidth : ∀ t, 0 < width t)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} width z)
    (sourceLo sourceHi : Option K × I → ℤ)
    (hframe : ∀ z : bases × rectangularWeightIndices 0 width 1, ∀ t,
      jointIntegerFrame (z.1.val,z.2.val) t.1 t.2 ∈ Finset.Ico (sourceLo t) (sourceHi t))
    (event : (∀ t, Finset.Ico (sourceLo t) (sourceHi t)) → Prop) :
    ((selectedJointReference bases hbases (fun _ => 1) {0} width hwidth hZ).fiberLaw
      (selectedJointFrameBoxMap bases width sourceLo sourceHi hframe)).eventProbability event =
    (selectedJointReference bases hbases (fun _ => 1) {0} width hwidth hZ).eventProbability
      (fun z => event (selectedJointFrameBoxMap bases width sourceLo sourceHi hframe z)) :=
  FiniteProbabilityWeights.fiberLaw_mean _ _ _

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.UniformExternalMarkedAffineSliceFreezingDictionary
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

variable {ι : Type*} {N : ι → ℕ} {q : ℕ}

def affineIntegerPoint (A : ResidueBoxSlice N q) (origin : ι → ℤ) (step : ℕ)
    (j : ∀ i, Fin (A.length i)) : ι → ℤ :=
  fun i => origin i + step * (A.point j i).val

theorem affineIntegerPoint_residue (A : ResidueBoxSlice N q)
    (origin : ι → ℤ) (step : ℕ) (j : ∀ i, Fin (A.length i)) :
    (fun i => (A.affineIntegerPoint origin step j i : ZMod q)) =
      fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q) := by
  funext i
  simp only [affineIntegerPoint, point, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  simp

theorem exists_constant_freezing_pair {I J : Type*}
    (A : ResidueBoxSlice N q) (hlen : ∀ i, 0 < A.length i)
    (origin : ι → ℤ) (step : ℕ) (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    {Q : ℕ} (hQ : 0 < Q)
    (hparent : ∀ i n, n < N i → |(origin i : ℝ) + step * n| ≤ T i)
    (hwidth : ∀ i, (step : ℝ) * q * A.length i ≤ 2 * T i / Q)
    (leftLabel : (ι → Fin (Q + 1)) → I) (rightLabel : (ι → ZMod q) → J)
    (f : (ι → ℤ) → ℂ) (frozen : I → J → (ι → ℤ) → ℂ) {ε : ℝ}
    (hfreeze : ∀ a (x : ι → ℤ), (∀ i, |(x i : ℝ)| ≤ T i) →
      (∀ i, |(x i : ℝ) - normalizedRealBoxGrid T Q a i| ≤ T i * (2 / Q)) →
      ‖f x - frozen (leftLabel a) (rightLabel (fun i => (x i : ZMod q))) x‖ ≤ ε) :
    ∃ a : ι → Fin (Q + 1),
      ∀ j : ∀ i, Fin (A.length i),
        ‖f (A.affineIntegerPoint origin step j) -
          frozen (leftLabel a)
            (rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q)))
            (A.affineIntegerPoint origin step j)‖ ≤ ε := by
  obtain ⟨a, ha⟩ := A.exists_affine_normalized_cell hlen (fun i => (origin i : ℝ))
    (step : ℝ) (Nat.cast_nonneg _) T hT hQ hparent hwidth
  refine ⟨a, fun j => ?_⟩
  have hbound (i) : |(A.affineIntegerPoint origin step j i : ℝ)| ≤ T i := by
    simpa only [affineIntegerPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      hparent i (A.point j i).val (A.point j i).isLt
  have hcell (i) : |(A.affineIntegerPoint origin step j i : ℝ) -
      normalizedRealBoxGrid T Q a i| ≤ T i * (2 / Q) := by
    simpa only [affineIntegerPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast] using ha j i
  simpa only [A.affineIntegerPoint_residue origin step j] using
    hfreeze a (A.affineIntegerPoint origin step j) hbound hcell

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3
open scoped BigOperators

def affineParentIntegerPoint {ι : Type*} (N : ι → ℕ)
    (origin : ι → ℤ) (step : ℕ) (x : ∀ i, Fin (N i)) : ι → ℤ :=
  fun i => origin i + step * (x i).val

theorem exists_long_affine_residue_cell_frozen_score
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (q Q : ℕ) (hq : 0 < q) (hQ : 0 < Q)
    (origin : ι → ℤ) (step : ℕ) (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    (hparent : ∀ i n, n < N i → |(origin i : ℝ) + step * n| ≤ T i)
    (hparentwidth : ∀ i, (step : ℝ) * N i ≤ 2 * T i)
    (hlarge : ∀ i, 2 * (q : ℝ) ≤ (1 / (Q : ℝ)) * N i)
    (score : (ι → ℤ) → ℝ) (f : (ι → ℤ) → ℂ)
    (frozen : I → J → (ι → ℤ) → ℂ)
    (leftLabel : (ι → Fin (Q + 1)) → I) (rightLabel : (ι → ZMod q) → J)
    {B τ ε θ S : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hscoreBound : ∀ x : ι → ℤ, (∀ i, |(x i : ℝ)| ≤ T i) → |score x| ≤ 1)
    (hcap : ∀ x : ι → ℤ, (∀ i, |(x i : ℝ)| ≤ T i) → score x * (f x).re ≤ B)
    (hfreeze : ∀ a (x : ι → ℤ), (∀ i, |(x i : ℝ)| ≤ T i) →
      (∀ i, |(x i : ℝ) - normalizedRealBoxGrid T Q a i| ≤ T i * (2 / Q)) →
      ‖f x - frozen (leftLabel a) (rightLabel (fun i => (x i : ZMod q))) x‖ ≤ ε)
    (hscore : S ≤ 𝔼 x : (∀ i, Fin (N i)),
      score (affineParentIntegerPoint N origin step x) *
        (f (affineParentIntegerPoint N origin step x)).re)
    (hbudget : τ + ε + B * θ < S) :
    ∃ A : ResidueBoxSlice N q, (∀ i, 0 < A.length i) ∧
      (∀ i, θ * N i / (4 * q * Q * (Fintype.card ι + 1 : ℝ)) ≤ A.length i) ∧
      ∃ z : ι → Fin (Q + 1),
        (∀ j : ∀ i, Fin (A.length i),
          ‖f (A.affineIntegerPoint origin step j) -
            frozen (leftLabel z)
              (rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q)))
              (A.affineIntegerPoint origin step j)‖ ≤ ε) ∧
        τ < 𝔼 j : (∀ i, Fin (A.length i)),
          score (A.affineIntegerPoint origin step j) *
            (frozen (leftLabel z)
              (rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q)))
              (A.affineIntegerPoint origin step j)).re := by
  classical
  let point := affineParentIntegerPoint N origin step
  let residue := fun r : ι → ZMod q => fun i => (origin i : ZMod q) + (step : ZMod q) * r i
  let V := fun r z x => (frozen (leftLabel z) (rightLabel (residue r)) (point x)).re
  have hbound (x : ∀ i, Fin (N i)) (i) : |(point x i : ℝ)| ≤ T i := by
    simpa only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] using hparent i (x i).val (x i).isLt
  have hclose (r : ι → ZMod q) (z : ι → Fin (Q + 1)) (x : ∀ i, Fin (N i))
      (hr : ∀ i, ((x i).val : ZMod q) = r i)
      (hz : ∀ i, |(origin i : ℝ) + (step : ℝ) * (x i).val -
        normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q)) :
      dist (f (point x)).re (V r z x) ≤ ε := by
    have hres : (fun i => (point x i : ZMod q)) = residue r := by
      funext i
      simp only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, hr, residue]
    have hcell (i) : |(point x i : ℝ) - normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
      simpa only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] using hz i
    have hn := hfreeze z (point x) (hbound x) hcell
    rw [hres] at hn
    exact (show dist (f (point x)).re (V r z x) ≤
        ‖f (point x) - frozen (leftLabel z) (rightLabel (residue r)) (point x)‖ by
      simpa only [Real.dist_eq, V, Complex.sub_re] using
        Complex.abs_re_le_norm (f (point x) -
          frozen (leftLabel z) (rightLabel (residue r)) (point x))).trans hn
  obtain ⟨A, hlen, hlong, r, z, hr, hz, hs⟩ := exists_long_residue_cell_frozen_score
    N hN q Q hq hQ (fun i => (origin i : ℝ)) (step : ℝ) (Nat.cast_nonneg _)
    T hT hparent hparentwidth hlarge (fun x => score (point x)) (fun x => (f (point x)).re)
    V hB hτ hε hθ (fun x => hscoreBound (point x) (hbound x))
    (fun x => hcap (point x) (hbound x)) hclose hscore hbudget
  let jzero : ∀ i, Fin (A.length i) := fun i => ⟨0, hlen i⟩
  have hrstart : ∀ i, (A.start i : ZMod q) = r i := by
    intro i
    simpa only [ResidueBoxSlice.point, jzero, Nat.mul_zero, Nat.add_zero] using hr jzero i
  have hresidue : residue r =
      fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q) := by
    funext i
    simp only [residue, Int.cast_add, Int.cast_mul, Int.cast_natCast, hrstart]
  refine ⟨A, hlen, hlong, z, ?_, ?_⟩
  · intro j
    have hcell (i) : |(A.affineIntegerPoint origin step j i : ℝ) -
        normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
      simpa only [ResidueBoxSlice.affineIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] using hz j i
    have hn := hfreeze z (A.affineIntegerPoint origin step j) (hbound (A.point j)) hcell
    simpa only [A.affineIntegerPoint_residue origin step j] using hn
  · dsimp only [V] at hs
    rw [hresidue] at hs
    exact hs

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem exists_long_affine_residue_cell_frozen_score_with_cell
    {ι I J : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (q Q : ℕ) (hq : 0 < q) (hQ : 0 < Q)
    (origin : ι → ℤ) (step : ℕ) (T : ι → ℝ) (hT : ∀ i, 0 < T i)
    (hparent : ∀ i n, n < N i → |(origin i : ℝ) + step * n| ≤ T i)
    (hparentwidth : ∀ i, (step : ℝ) * N i ≤ 2 * T i)
    (hlarge : ∀ i, 2 * (q : ℝ) ≤ (1 / (Q : ℝ)) * N i)
    (score : (ι → ℤ) → ℝ) (f : (ι → ℤ) → ℂ)
    (frozen : I → J → (ι → ℤ) → ℂ)
    (leftLabel : (ι → Fin (Q + 1)) → I) (rightLabel : (ι → ZMod q) → J)
    {B τ ε θ S : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hscoreBound : ∀ x : ι → ℤ, (∀ i, |(x i : ℝ)| ≤ T i) → |score x| ≤ 1)
    (hcap : ∀ x : ι → ℤ, (∀ i, |(x i : ℝ)| ≤ T i) → score x * (f x).re ≤ B)
    (hfreeze : ∀ a (x : ι → ℤ), (∀ i, |(x i : ℝ)| ≤ T i) →
      (∀ i, |(x i : ℝ) - normalizedRealBoxGrid T Q a i| ≤ T i * (2 / Q)) →
      ‖f x - frozen (leftLabel a) (rightLabel (fun i => (x i : ZMod q))) x‖ ≤ ε)
    (hscore : S ≤ 𝔼 x : (∀ i, Fin (N i)),
      score (affineParentIntegerPoint N origin step x) *
        (f (affineParentIntegerPoint N origin step x)).re)
    (hbudget : τ + ε + B * θ < S) :
    ∃ A : ResidueBoxSlice N q, (∀ i, 0 < A.length i) ∧
      (∀ i, θ * N i / (4 * q * Q * (Fintype.card ι + 1 : ℝ)) ≤ A.length i) ∧
      ∃ z : ι → Fin (Q + 1),
        (∀ (j : ∀ i, Fin (A.length i)) i,
          |(A.affineIntegerPoint origin step j i : ℝ) -
            normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q)) ∧
        (∀ j : ∀ i, Fin (A.length i),
          ‖f (A.affineIntegerPoint origin step j) -
            frozen (leftLabel z)
              (rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q)))
              (A.affineIntegerPoint origin step j)‖ ≤ ε) ∧
        τ < 𝔼 j : (∀ i, Fin (A.length i)),
          score (A.affineIntegerPoint origin step j) *
            (frozen (leftLabel z)
              (rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q)))
              (A.affineIntegerPoint origin step j)).re := by
  classical
  let point := affineParentIntegerPoint N origin step
  let residue := fun r : ι → ZMod q => fun i => (origin i : ZMod q) + (step : ZMod q) * r i
  let V := fun r z x => (frozen (leftLabel z) (rightLabel (residue r)) (point x)).re
  have hbound (x : ∀ i, Fin (N i)) (i) : |(point x i : ℝ)| ≤ T i := by
    simpa only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] using hparent i (x i).val (x i).isLt
  have hclose (r : ι → ZMod q) (z : ι → Fin (Q + 1)) (x : ∀ i, Fin (N i))
      (hr : ∀ i, ((x i).val : ZMod q) = r i)
      (hz : ∀ i, |(origin i : ℝ) + (step : ℝ) * (x i).val -
        normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q)) :
      dist (f (point x)).re (V r z x) ≤ ε := by
    have hres : (fun i => (point x i : ZMod q)) = residue r := by
      funext i
      simp only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, hr, residue]
    have hcell (i) : |(point x i : ℝ) - normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
      simpa only [point, affineParentIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] using hz i
    have hn := hfreeze z (point x) (hbound x) hcell
    rw [hres] at hn
    exact (show dist (f (point x)).re (V r z x) ≤
        ‖f (point x) - frozen (leftLabel z) (rightLabel (residue r)) (point x)‖ by
      simpa only [Real.dist_eq, V, Complex.sub_re] using
        Complex.abs_re_le_norm (f (point x) -
          frozen (leftLabel z) (rightLabel (residue r)) (point x))).trans hn
  obtain ⟨A, hlen, hlong, r, z, hr, hz, hs⟩ := exists_long_residue_cell_frozen_score
    N hN q Q hq hQ (fun i => (origin i : ℝ)) (step : ℝ) (Nat.cast_nonneg _)
    T hT hparent hparentwidth hlarge (fun x => score (point x)) (fun x => (f (point x)).re)
    V hB hτ hε hθ (fun x => hscoreBound (point x) (hbound x))
    (fun x => hcap (point x) (hbound x)) hclose hscore hbudget
  let jzero : ∀ i, Fin (A.length i) := fun i => ⟨0, hlen i⟩
  have hrstart : ∀ i, (A.start i : ZMod q) = r i := by
    intro i
    simpa only [ResidueBoxSlice.point, jzero, Nat.mul_zero, Nat.add_zero] using hr jzero i
  have hresidue : residue r =
      fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod q) := by
    funext i
    simp only [residue, Int.cast_add, Int.cast_mul, Int.cast_natCast, hrstart]
  have hcell (j : ∀ i, Fin (A.length i)) (i) :
      |(A.affineIntegerPoint origin step j i : ℝ) -
        normalizedRealBoxGrid T Q z i| ≤ T i * (2 / Q) := by
    simpa only [ResidueBoxSlice.affineIntegerPoint, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] using hz j i
  refine ⟨A, hlen, hlong, z, hcell, ?_, ?_⟩
  · intro j
    have hn := hfreeze z (A.affineIntegerPoint origin step j) (hbound (A.point j)) (hcell j)
    simpa only [A.affineIntegerPoint_residue origin step j] using hn
  · dsimp only [V] at hs
    rw [hresidue] at hs
    exact hs

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {I : Type*} {N : I → ℕ} {q r : ℕ}

theorem composeSlice_integerPoint (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (j : ∀ i, Fin (T.length i)) :
    (S.composeSlice T).integerPoint j = S.integerPoint (T.point j) := by
  unfold integerPoint
  rw [S.composeSlice_point T]

theorem composeSlice_integerPoint_affine (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (j : ∀ i, Fin (T.length i)) :
    (S.composeSlice T).integerPoint j =
      T.affineIntegerPoint (fun i => (S.start i : ℤ)) q j := by
  rw [S.composeSlice_integerPoint T]
  funext i
  simp only [integerPoint, point, affineIntegerPoint, Nat.cast_add, Nat.cast_mul]

variable [Fintype I] [DecidableEq I]

theorem composeSlice_integerPoints_eq_affine_image (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) :
    (S.composeSlice T).integerPoints =
      Finset.univ.image (T.affineIntegerPoint (fun i => (S.start i : ℤ)) q) := by
  unfold integerPoints
  apply Finset.image_congr
  intro j _
  exact S.composeSlice_integerPoint_affine T j

theorem composeSlice_integerPoints_eq_image (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) :
    (S.composeSlice T).integerPoints =
      T.integerPoints.image (commonStridePoint (fun i => (S.start i : ℤ)) q) := by
  rw [composeSlice_integerPoints_eq_affine_image, integerPoints, Finset.image_image]
  apply Finset.image_congr
  intro j _
  rfl

theorem composeSlice_integerPoints_subset (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) :
    (S.composeSlice T).integerPoints ⊆ S.integerPoints := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr
    ⟨T.point j, Finset.mem_univ _, (S.composeSlice_integerPoint T j).symm⟩

theorem expect_composeSlice_integerPoints (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (hq : 0 < q) (hr : 0 < r)
    {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : (I → ℤ) → V) :
    (𝔼 x ∈ (S.composeSlice T).integerPoints, f x) =
      𝔼 j : (∀ i, Fin (T.length i)),
        f (T.affineIntegerPoint (fun i => (S.start i : ℤ)) q j) := by
  rw [(S.composeSlice T).expect_integerPoints (Nat.mul_pos hq hr) f]
  apply Finset.expect_congr rfl
  intro j _
  exact congrArg f (S.composeSlice_integerPoint_affine T j)

theorem composeSlice_isDenseCommonStrideBox (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (hq : 0 < q) (hr : 0 < r)
    {cost loss : ℝ} (hS : IsDenseCommonStrideBox N cost S.integerPoints)
    (hT : ∀ i, (S.length i : ℝ) * Real.exp (-loss) ≤ (T.length i : ℝ)) :
    IsDenseCommonStrideBox N (cost + loss) (S.composeSlice T).integerPoints := by
  refine ⟨fun i => ((S.composeSlice T).start i : ℤ), q * r,
    (S.composeSlice T).length, Nat.mul_pos hq hr, ?_,
    (S.composeSlice T).progression_inside, ?_,
    (S.composeSlice T).integerPoints_eq_commonStrideBox⟩
  · intro i
    have hpos : (0 : ℝ) < T.length i :=
      (mul_pos (Nat.cast_pos.mpr (S.length_pos_of_dense hS i))
        (Real.exp_pos _)).trans_le (hT i)
    exact_mod_cast hpos
  · exact S.composeSlice_length_lower T (S.length_lower_of_dense hq hS) hT

theorem composeSlice_isDenseCommonStrideBox_of_fraction (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (hq : 0 < q) (hr : 0 < r)
    {cost θ denominator : ℝ} (hS : IsDenseCommonStrideBox N cost S.integerPoints)
    (hθ : 0 < θ) (hdenominator : 0 < denominator)
    (hT : ∀ i, θ * S.length i / denominator ≤ (T.length i : ℝ)) :
    IsDenseCommonStrideBox N (cost + Real.log (denominator / θ))
      (S.composeSlice T).integerPoints := by
  apply S.composeSlice_isDenseCommonStrideBox T hq hr hS
  intro i
  simpa only [Real.exp_neg, Real.exp_log (div_pos hdenominator hθ), inv_div,
    ← mul_div_assoc, mul_comm (S.length i : ℝ) θ] using hT i

theorem refined_stride_le_twice_exp_cost (S : ResidueBoxSlice N q) (hq : 0 < q)
    {cost loss : ℝ} (hS : IsDenseCommonStrideBox N cost S.integerPoints)
    (i : I) (hlen : 2 ≤ S.length i) (hr : (r : ℝ) ≤ Real.exp loss) :
    ((q * r : ℕ) : ℝ) ≤ 2 * Real.exp (cost + loss) := by
  have hqbound := S.stride_le_twice_exp_cost i hlen (S.length_lower_of_dense hq hS i)
  calc
    _ = (q : ℝ) * r := Nat.cast_mul _ _
    _ ≤ (2 * Real.exp cost) * Real.exp loss :=
      mul_le_mul hqbound hr (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem refined_stride_le_exp_cost (S : ResidueBoxSlice N q) (hq : 0 < q)
    {cost loss : ℝ} (hS : IsDenseCommonStrideBox N cost S.integerPoints)
    (i : I) (hlen : 2 ≤ S.length i) (hr : (r : ℝ) ≤ Real.exp loss) :
    ((q * r : ℕ) : ℝ) ≤ Real.exp (cost + loss + 1) := by
  apply (S.refined_stride_le_twice_exp_cost hq hS i hlen hr).trans
  rw [Real.exp_add (cost + loss) 1]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  calc
    _ = Real.exp (cost + loss) * 2 := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

noncomputable def Niltest.markedFrozenValue
    {σ L T : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d} {v : σ → ℕ}
    (test : D.Niltest v) (F : NilpotentLieFiltration T t) (w : σ → ℕ)
    (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (EF RF : (F.realification.adaptedPolynomialFiltration w).Group)
    (P : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (kE kR : D.RealGroup) (x : σ → ℤ) : ℂ :=
  test.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
    (fun i => (x i : ℝ)) (D.filtration.frozenMarkedLeft F w S hS EF kE * P *
      D.filtration.frozenMarkedRight F w S hS RF kR)))

def MarkedAffineSliceFreezing
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ) : Prop :=
  ∃ N Q M m n : ℕ, 0 < N ∧ 0 < Q ∧ (Q : ℝ) ≤ max 1 B ∧ 0 < M ∧ 0 < m ∧ 0 < n ∧
    (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ B ∧
    (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B ∧
    (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ B ∧
    (Fintype.card ((Fin d → Fin (N + 1)) × Fin n) : ℝ) ≤ B ^ 2 ∧
    ∃ (left : (Fin d → Fin (N + 1)) → D.RealGroup) (right : Fin n → D.RealGroup),
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (left j) = 1 ∧
        ∀ i, |(D.basis.baseChange ℝ).repr (left j).coord i| ≤ B) ∧
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
        (∀ i, |(D.basis.baseChange ℝ).repr (right j).coord i| ≤ B) ∧
        (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid m) ∧
      ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (EF : (F.realification.adaptedPolynomialFiltration w).Group)
        (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (RF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialSlowBound D.basis w Tbox A E →
        F.PolynomialSlowBound c w Tbox A EF →
        D.filtration.PolynomialRationalGrid D.basis w l R →
        F.PolynomialRationalGrid c w l RF →
        D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
        D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
        (∀ i j,
          D.filtration.realPolynomialGroupMap F φ hφ w
            (D.filtration.frozenMarkedLeft F w S hS EF (left i)) = EF ∧
          D.filtration.realPolynomialGroupMap F φ hφ w
            (D.filtration.frozenMarkedRight F w S hS RF (right j)) = RF) ∧
        ∀ (test : D.Niltest w)
          (g P : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
          E * P * R = g →
          ∀ Nparent : σ → ℕ, (∀ i, 0 < Nparent i) →
          ∀ (origin : σ → ℤ) (step : ℕ),
          (∀ i v, v < Nparent i → |(origin i : ℝ) + step * v| ≤ Tbox i) →
          (∀ i, (step : ℝ) * Nparent i ≤ 2 * Tbox i) →
          (∀ i, 2 * (M : ℝ) ≤ (1 / (Q : ℝ)) * Nparent i) →
          ∀ (score : (σ → ℤ) → ℝ) (Bscore τ θ Sscore : ℝ),
          (test.normBound : ℝ) ≤ Bscore → 0 ≤ τ → 0 < θ →
          (∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ Tbox i) → |score x| ≤ 1) →
          (Sscore ≤ 𝔼 x : (∀ i, Fin (Nparent i)),
            score (affineParentIntegerPoint Nparent origin step x) *
              (test.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                (fun i => (affineParentIntegerPoint Nparent origin step x i : ℝ)) g))).re) →
          τ + (test.lipBound : ℝ) * ε + Bscore * θ < Sscore →
          ∃ A : ResidueBoxSlice Nparent M, (∀ i, 0 < A.length i) ∧
            (∀ i, θ * Nparent i / (4 * M * Q * (Fintype.card σ + 1 : ℝ)) ≤ A.length i) ∧
            ∃ i j,
              (∀ x : ∀ i, Fin (A.length i),
                ‖test.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                    (fun i => (A.affineIntegerPoint origin step x i : ℝ)) g)) -
                  test.markedFrozenValue F w S hS EF RF P (left i) (right j)
                    (A.affineIntegerPoint origin step x)‖ ≤ (test.lipBound : ℝ) * ε) ∧
              τ < 𝔼 x : (∀ i, Fin (A.length i)),
                score (A.affineIntegerPoint origin step x) *
                  (test.markedFrozenValue F w S hS EF RF P (left i) (right j)
                    (A.affineIntegerPoint origin step x)).re

theorem BoundedCellMarkedPolynomialFreezing.affine_slice
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {Tbox : σ → ℝ} {A ε B : ℝ}
    (hfreeze : D.BoundedCellMarkedPolynomialFreezing F c φ hφ w S hS l Tbox A ε B)
    (hT : ∀ i, 0 < Tbox i) (hε : 0 ≤ ε) :
    D.MarkedAffineSliceFreezing F c φ hφ w S hS l Tbox A ε B := by
  obtain ⟨N, Q, M, m, n, hN, hQ, hQb, hM, hm, hn, hNc, hQc, hMb, hmb, hnb,
    hpair, left, right, hl, hr, hfreeze⟩ := hfreeze
  refine ⟨N, Q, M, m, n, hN, hQ, hQb, hM, hm, hn, hNc, hQc, hMb, hmb, hnb,
    hpair, left, right, hl, hr, ?_⟩
  intro E EF R RF hE hEF hR hRF hEproj hRproj
  obtain ⟨leftLabel, rightLabel, hmarks, herror⟩ := hfreeze E EF R RF hE hEF hR hRF hEproj hRproj
  refine ⟨hmarks, ?_⟩
  intro test g P hfac Nparent hNp origin step hparent hwidth hlarge score Bscore τ θ Sscore
    hnorm hτ hθ hscoreBound hscore hbudget
  let f : (σ → ℤ) → ℂ := fun x => test.observable (QuotientGroup.mk
    (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) g))
  let frozen := fun i j => test.markedFrozenValue F w S hS EF RF P (left i) (right j)
  have hcap (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ Tbox i) : score x * (f x).re ≤ Bscore := by
    have hf : |(f x).re| ≤ test.normBound :=
      (Complex.abs_re_le_norm _).trans (test.norm_le _)
    calc
      _ ≤ |score x * (f x).re| := le_abs_self _
      _ = |score x| * |(f x).re| := abs_mul _ _
      _ ≤ 1 * (test.normBound : ℝ) :=
        mul_le_mul (hscoreBound x hx) hf (abs_nonneg _) (by norm_num)
      _ ≤ Bscore := by simpa only [one_mul] using hnorm
  have hclose (a) (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ Tbox i)
      (ha : ∀ i, |(x i : ℝ) - normalizedRealBoxGrid Tbox Q a i| ≤ Tbox i * (2 / Q)) :
      ‖f x - frozen (leftLabel a) (rightLabel (fun i => (x i : ZMod M))) x‖ ≤
        (test.lipBound : ℝ) * ε := herror test g P hfac a x hx ha
  obtain ⟨A, hlen, hlong, z, herr, hretained⟩ := exists_long_affine_residue_cell_frozen_score
    Nparent hNp M Q hM hQ origin step Tbox hT hparent hwidth hlarge score f frozen
    leftLabel rightLabel ((NNReal.coe_nonneg _).trans hnorm) hτ
    (mul_nonneg (NNReal.coe_nonneg _) hε) hθ hscoreBound hcap hclose hscore hbudget
  exact ⟨A, hlen, hlong, leftLabel z,
    rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod M)),
    herr, hretained⟩

theorem exists_uniform_marked_affine_slice_freezing (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.MarkedAffineSliceFreezing F c φ hφ w S hS l Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hbase⟩ := exists_uniform_bounded_cell_marked_polynomial_freezing s a u
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hfreeze⟩ := hbase D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  exact ⟨S, hS, hright, hSb, fun l hl hlp Tbox hT =>
    (hfreeze l hl hlp Tbox hT).affine_slice hT (Real.exp_nonneg _)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

def ExternalMarkedAffineSliceFreezing
    {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ) : Prop :=
  ∃ N Q M m n : ℕ, 0 < N ∧ 0 < Q ∧ (Q : ℝ) ≤ max 1 B ∧ 0 < M ∧ 0 < m ∧ 0 < n ∧
    (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ B ∧
    (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B ∧
    (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ B ∧
    (Fintype.card ((Fin d → Fin (N + 1)) × Fin n) : ℝ) ≤ B ^ 2 ∧
    ∃ (left : (Fin d → Fin (N + 1)) → D.RealGroup) (right : Fin n → D.RealGroup),
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (left j) = 1 ∧
        ∀ i, |(D.basis.baseChange ℝ).repr (left j).coord i| ≤ B) ∧
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
        (∀ i, |(D.basis.baseChange ℝ).repr (right j).coord i| ≤ B) ∧
        (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid m) ∧
      ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (EF : (F.realification.adaptedPolynomialFiltration w).Group)
        (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (RF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialSlowBound D.basis w Tbox A E →
        F.PolynomialSlowBound c w Tbox A EF →
        D.filtration.PolynomialRationalGrid D.basis w l R →
        F.PolynomialRationalGrid c w l RF →
        D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
        D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
        (∀ i j,
          D.filtration.realPolynomialGroupMap F φ hφ w
            (D.filtration.frozenMarkedLeft F w S hS EF (left i)) = EF ∧
          D.filtration.realPolynomialGroupMap F φ hφ w
            (D.filtration.frozenMarkedRight F w S hS RF (right j)) = RF) ∧
        ∀ (tests : X → D.Niltest w) (physical : (σ → ℤ) → X)
          (weight : (σ → ℤ) → ℂ) (Bweight Bobs Lip : ℝ),
          0 ≤ Bweight → 0 ≤ Bobs → 0 ≤ Lip →
          (∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ Tbox i) → ‖weight x‖ ≤ Bweight) →
          (∀ z, ((tests z).normBound : ℝ) ≤ Bobs) →
          (∀ z, ((tests z).lipBound : ℝ) ≤ Lip) →
          ∀ (g P : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
          E * P * R = g →
          ∀ Nparent : σ → ℕ, (∀ i, 0 < Nparent i) →
          ∀ (origin : σ → ℤ) (step : ℕ),
          (∀ i v, v < Nparent i → |(origin i : ℝ) + step * v| ≤ Tbox i) →
          (∀ i, (step : ℝ) * Nparent i ≤ 2 * Tbox i) →
          (∀ i, 2 * (M : ℝ) ≤ (1 / (Q : ℝ)) * Nparent i) →
          ∀ τ θ Sscore : ℝ, 0 ≤ τ → 0 < θ →
          (Sscore ≤ 𝔼 x : (∀ i, Fin (Nparent i)),
            (weight (affineParentIntegerPoint Nparent origin step x) *
              (tests (physical (affineParentIntegerPoint Nparent origin step x))).observable
                (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                  (fun i => (affineParentIntegerPoint Nparent origin step x i : ℝ)) g))).re) →
          τ + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < Sscore →
          ∃ A : ResidueBoxSlice Nparent M, (∀ i, 0 < A.length i) ∧
            (∀ i, θ * Nparent i / (4 * M * Q * (Fintype.card σ + 1 : ℝ)) ≤ A.length i) ∧
            ∃ i j,
              (∀ x : ∀ i, Fin (A.length i),
                ‖(tests (physical (A.affineIntegerPoint origin step x))).observable
                    (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                      (fun i => (A.affineIntegerPoint origin step x i : ℝ)) g)) -
                  (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                    F w S hS EF RF P (left i) (right j)
                    (A.affineIntegerPoint origin step x)‖ ≤ Lip * ε) ∧
              (∀ x : ∀ i, Fin (A.length i),
                ‖weight (A.affineIntegerPoint origin step x) *
                    (tests (physical (A.affineIntegerPoint origin step x))).observable
                      (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                        (fun i => (A.affineIntegerPoint origin step x i : ℝ)) g)) -
                  weight (A.affineIntegerPoint origin step x) *
                    (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                      F w S hS EF RF P (left i) (right j)
                      (A.affineIntegerPoint origin step x)‖ ≤ Bweight * (Lip * ε)) ∧
              τ < 𝔼 x : (∀ i, Fin (A.length i)),
                (weight (A.affineIntegerPoint origin step x) *
                  (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                    F w S hS EF RF P (left i) (right j)
                    (A.affineIntegerPoint origin step x)).re

theorem BoundedCellMarkedPolynomialFreezing.external_affine_slice
    {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {Tbox : σ → ℝ} {A ε B : ℝ}
    (hfreeze : D.BoundedCellMarkedPolynomialFreezing F c φ hφ w S hS l Tbox A ε B)
    (hT : ∀ i, 0 < Tbox i) (hε : 0 ≤ ε) :
    D.ExternalMarkedAffineSliceFreezing (X := X) F c φ hφ w S hS l Tbox A ε B := by
  obtain ⟨N, Q, M, m, n, hN, hQ, hQb, hM, hm, hn, hNc, hQc, hMb, hmb, hnb,
    hpair, left, right, hl, hr, hfreeze⟩ := hfreeze
  refine ⟨N, Q, M, m, n, hN, hQ, hQb, hM, hm, hn, hNc, hQc, hMb, hmb, hnb,
    hpair, left, right, hl, hr, ?_⟩
  intro E EF R RF hE hEF hR hRF hEproj hRproj
  obtain ⟨leftLabel, rightLabel, hmarks, herror⟩ := hfreeze E EF R RF hE hEF hR hRF hEproj hRproj
  refine ⟨hmarks, ?_⟩
  intro tests physical weight Bweight Bobs Lip hBw hBo hLip hweight hnorm hlip
    g P hfac Nparent hNp origin step hparent hwidth hlarge τ θ Sscore hτ hθ hscore hbudget
  let observed : (σ → ℤ) → ℂ := fun x => (tests (physical x)).observable
    (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) g))
  let frozen := fun i j x => (tests (physical x)).markedFrozenValue
    F w S hS EF RF P (left i) (right j) x
  let weighted := fun x => weight x * observed x
  let weightedFrozen := fun i j x => weight x * frozen i j x
  have hcap (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ Tbox i) :
      (1 : ℝ) * (weighted x).re ≤ Bweight * Bobs := by
    have ho : ‖observed x‖ ≤ Bobs := ((tests (physical x)).norm_le _).trans (hnorm _)
    calc
      _ = (weighted x).re := one_mul _
      _ ≤ ‖weighted x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖weight x‖ * ‖observed x‖ := norm_mul _ _
      _ ≤ Bweight * Bobs := mul_le_mul (hweight x hx) ho (norm_nonneg _) hBw
  have hpoint (a) (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ Tbox i)
      (ha : ∀ i, |(x i : ℝ) - normalizedRealBoxGrid Tbox Q a i| ≤ Tbox i * (2 / Q)) :
      ‖observed x - frozen (leftLabel a) (rightLabel (fun i => (x i : ZMod M))) x‖ ≤
        Lip * ε :=
    (herror (tests (physical x)) g P hfac a x hx ha).trans
      (mul_le_mul_of_nonneg_right (hlip _) hε)
  have hclose (a) (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ Tbox i)
      (ha : ∀ i, |(x i : ℝ) - normalizedRealBoxGrid Tbox Q a i| ≤ Tbox i * (2 / Q)) :
      ‖weighted x - weightedFrozen (leftLabel a)
        (rightLabel (fun i => (x i : ZMod M))) x‖ ≤ Bweight * (Lip * ε) := by
    change ‖weight x * observed x - weight x * frozen _ _ x‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hweight x hx) (hpoint a x hx ha) (norm_nonneg _) hBw
  obtain ⟨A, hlen, hlong, z, hcell, herr, hretained⟩ :=
    exists_long_affine_residue_cell_frozen_score_with_cell
      Nparent hNp M Q hM hQ origin step Tbox hT hparent hwidth hlarge
      (fun _ => (1 : ℝ)) weighted weightedFrozen leftLabel rightLabel
      (mul_nonneg hBw hBo) hτ (mul_nonneg hBw (mul_nonneg hLip hε)) hθ
      (fun _ _ => by norm_num) hcap hclose
      (by simpa only [one_mul] using hscore) hbudget
  refine ⟨A, hlen, hlong, leftLabel z,
    rightLabel (fun i => ((origin i + (step : ℤ) * A.start i : ℤ) : ZMod M)), ?_, herr, ?_⟩
  · intro x
    have hx (i) : |(A.affineIntegerPoint origin step x i : ℝ)| ≤ Tbox i := by
      simpa only [ResidueBoxSlice.affineIntegerPoint, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] using hparent i (A.point x i).val (A.point x i).isLt
    have hp := hpoint z (A.affineIntegerPoint origin step x) hx (hcell x)
    simpa only [A.affineIntegerPoint_residue origin step x] using hp
  · simpa only [one_mul] using hretained

theorem exists_uniform_external_marked_affine_slice_freezing (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.ExternalMarkedAffineSliceFreezing (X := X) F c φ hφ w S hS l Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hbase⟩ := exists_uniform_bounded_cell_marked_polynomial_freezing s a u
  refine ⟨C, hC, ?_⟩
  intro X σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hfreeze⟩ := hbase D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  exact ⟨S, hS, hright, hSb, fun l hl hlp Tbox hT =>
    (hfreeze l hl hlp Tbox hT).external_affine_slice hT (Real.exp_nonneg _)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

namespace ExternalMarkedAffineSliceFreezing

structure Dictionary
    {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ) where
  grid : ℕ
  Q : ℕ
  modulus : ℕ
  denominator : ℕ
  rightCount : ℕ
  grid_pos : 0 < grid
  Q_pos : 0 < Q
  modulus_pos : 0 < modulus
  denominator_pos : 0 < denominator
  rightCount_pos : 0 < rightCount
  Q_bound : (Q : ℝ) ≤ max 1 B
  gridCard_bound : (Fintype.card (Fin d → Fin (grid + 1)) : ℝ) ≤ B
  cellCard_bound : (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B
  modulus_bound : (modulus : ℝ) ≤ B
  denominator_bound : (denominator : ℝ) ≤ B
  rightCount_bound : (rightCount : ℝ) ≤ B
  pairCard_bound : (Fintype.card ((Fin d → Fin (grid + 1)) × Fin rightCount) : ℝ) ≤ B ^ 2
  left : (Fin d → Fin (grid + 1)) → D.RealGroup
  right : Fin rightCount → D.RealGroup
  left_bounds : ∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) φ (left j) = 1 ∧
    ∀ i, |(D.basis.baseChange ℝ).repr (left j).coord i| ≤ B
  right_bounds : ∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
    (∀ i, |(D.basis.baseChange ℝ).repr (right j).coord i| ≤ B) ∧
    (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid denominator
  select : ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (EF : (F.realification.adaptedPolynomialFiltration w).Group)
    (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (RF : (F.realification.adaptedPolynomialFiltration w).Group),
    D.filtration.PolynomialSlowBound D.basis w Tbox A E →
    F.PolynomialSlowBound c w Tbox A EF →
    D.filtration.PolynomialRationalGrid D.basis w l R →
    F.PolynomialRationalGrid c w l RF →
    D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
    D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
    (∀ i j,
      D.filtration.realPolynomialGroupMap F φ hφ w
        (D.filtration.frozenMarkedLeft F w S hS EF (left i)) = EF ∧
      D.filtration.realPolynomialGroupMap F φ hφ w
        (D.filtration.frozenMarkedRight F w S hS RF (right j)) = RF) ∧
    ∀ (tests : X → D.Niltest w) (physical : (σ → ℤ) → X)
      (weight : (σ → ℤ) → ℂ) (Bweight Bobs Lip : ℝ),
      0 ≤ Bweight → 0 ≤ Bobs → 0 ≤ Lip →
      (∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ Tbox i) → ‖weight x‖ ≤ Bweight) →
      (∀ z, ((tests z).normBound : ℝ) ≤ Bobs) →
      (∀ z, ((tests z).lipBound : ℝ) ≤ Lip) →
      ∀ (g P : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
      E * P * R = g →
      ∀ Nparent : σ → ℕ, (∀ i, 0 < Nparent i) →
      ∀ (origin : σ → ℤ) (step : ℕ),
      (∀ i v, v < Nparent i → |(origin i : ℝ) + step * v| ≤ Tbox i) →
      (∀ i, (step : ℝ) * Nparent i ≤ 2 * Tbox i) →
      (∀ i, 2 * (modulus : ℝ) ≤ (1 / (Q : ℝ)) * Nparent i) →
      ∀ τ θ Sscore : ℝ, 0 ≤ τ → 0 < θ →
      (Sscore ≤ 𝔼 x : (∀ i, Fin (Nparent i)),
        (weight (affineParentIntegerPoint Nparent origin step x) *
          (tests (physical (affineParentIntegerPoint Nparent origin step x))).observable
            (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
              (fun i => (affineParentIntegerPoint Nparent origin step x i : ℝ)) g))).re) →
      τ + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < Sscore →
      ∃ A : ResidueBoxSlice Nparent modulus, (∀ i, 0 < A.length i) ∧
        (∀ i, θ * Nparent i / (4 * modulus * Q * (Fintype.card σ + 1 : ℝ)) ≤ A.length i) ∧
        ∃ i j,
          (∀ x : ∀ i, Fin (A.length i),
            ‖(tests (physical (A.affineIntegerPoint origin step x))).observable
                (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                  (fun i => (A.affineIntegerPoint origin step x i : ℝ)) g)) -
              (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                F w S hS EF RF P (left i) (right j)
                (A.affineIntegerPoint origin step x)‖ ≤ Lip * ε) ∧
          (∀ x : ∀ i, Fin (A.length i),
            ‖weight (A.affineIntegerPoint origin step x) *
                (tests (physical (A.affineIntegerPoint origin step x))).observable
                  (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
                    (fun i => (A.affineIntegerPoint origin step x i : ℝ)) g)) -
              weight (A.affineIntegerPoint origin step x) *
                (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                  F w S hS EF RF P (left i) (right j)
                  (A.affineIntegerPoint origin step x)‖ ≤ Bweight * (Lip * ε)) ∧
          τ < 𝔼 x : (∀ i, Fin (A.length i)),
            (weight (A.affineIntegerPoint origin step x) *
              (tests (physical (A.affineIntegerPoint origin step x))).markedFrozenValue
                F w S hS EF RF P (left i) (right j)
                (A.affineIntegerPoint origin step x)).re

theorem exists_dictionary
    {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {Tbox : σ → ℝ} {A ε B : ℝ}
    (hfreeze : D.ExternalMarkedAffineSliceFreezing (X := X) F c φ hφ w S hS l Tbox A ε B) :
    Nonempty (Dictionary (X := X) D F c φ hφ w S hS l Tbox A ε B) := by
  obtain ⟨grid, Q, modulus, denominator, rightCount, hgrid, hQ, hQbound,
    hmodulus, hdenominator, hrightCount, hgridCard, hcellCard, hmodulusBound,
    hdenominatorBound, hrightCountBound, hpairCard, left, right, hleft, hright,
    hselect⟩ := hfreeze
  exact ⟨⟨grid, Q, modulus, denominator, rightCount, hgrid, hQ, hmodulus,
    hdenominator, hrightCount, hQbound, hgridCard, hcellCard, hmodulusBound,
    hdenominatorBound, hrightCountBound, hpairCard, left, right, hleft, hright,
    hselect⟩⟩

end ExternalMarkedAffineSliceFreezing

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary

open Module
open scoped TensorProduct

variable {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {Tbox : σ → ℝ} {A A' ε B : ℝ}
    (dictionary : Dictionary (X := X) D F c φ hφ w S hS l Tbox A ε B)

def mono_slow (hT : ∀ i, 0 < Tbox i) (hslow : A' ≤ A) :
    Dictionary (X := X) D F c φ hφ w S hS l Tbox A' ε B where
  grid := dictionary.grid
  Q := dictionary.Q
  modulus := dictionary.modulus
  denominator := dictionary.denominator
  rightCount := dictionary.rightCount
  grid_pos := dictionary.grid_pos
  Q_pos := dictionary.Q_pos
  modulus_pos := dictionary.modulus_pos
  denominator_pos := dictionary.denominator_pos
  rightCount_pos := dictionary.rightCount_pos
  Q_bound := dictionary.Q_bound
  gridCard_bound := dictionary.gridCard_bound
  cellCard_bound := dictionary.cellCard_bound
  modulus_bound := dictionary.modulus_bound
  denominator_bound := dictionary.denominator_bound
  rightCount_bound := dictionary.rightCount_bound
  pairCard_bound := dictionary.pairCard_bound
  left := dictionary.left
  right := dictionary.right
  left_bounds := dictionary.left_bounds
  right_bounds := dictionary.right_bounds
  select := by
    intro E EF R RF hE hEF
    exact dictionary.select E EF R RF
      (D.filtration.polynomialSlowBound_mono D.basis w Tbox hT hslow E hE)
      (F.polynomialSlowBound_mono c w Tbox hT hslow EF hEF)

variable (hT : ∀ i, 0 < Tbox i) (hslow : A' ≤ A)

@[simp] theorem mono_slow_grid :
    (dictionary.mono_slow hT hslow).grid = dictionary.grid := rfl

@[simp] theorem mono_slow_Q :
    (dictionary.mono_slow hT hslow).Q = dictionary.Q := rfl

@[simp] theorem mono_slow_modulus :
    (dictionary.mono_slow hT hslow).modulus = dictionary.modulus := rfl

@[simp] theorem mono_slow_denominator :
    (dictionary.mono_slow hT hslow).denominator = dictionary.denominator := rfl

@[simp] theorem mono_slow_rightCount :
    (dictionary.mono_slow hT hslow).rightCount = dictionary.rightCount := rfl

@[simp] theorem mono_slow_left :
    (dictionary.mono_slow hT hslow).left = dictionary.left := rfl

@[simp] theorem mono_slow_right :
    (dictionary.mono_slow hT hslow).right = dictionary.right := rfl

end Erdos3.RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_external_marked_affine_slice_freezing_dictionary (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            ∀ slow : ℝ, slow ≤ Real.exp ((p + 2) ^ a) →
              Nonempty (ExternalMarkedAffineSliceFreezing.Dictionary (X := X)
                D F c φ hφ w S hS l Tbox slow (Real.exp (-((p + 2) ^ u)))
                (Real.exp ((p + C) ^ C))) := by
  obtain ⟨C, hC, hbase⟩ := exists_uniform_external_marked_affine_slice_freezing s a u
  refine ⟨C, hC, ?_⟩
  intro X σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hfreeze⟩ := hbase D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  refine ⟨S, hS, hright, hSb, ?_⟩
  intro l hl hlp Tbox hT slow hslow
  obtain ⟨dictionary⟩ := (hfreeze l hl hlp Tbox hT).exists_dictionary
  exact ⟨dictionary.mono_slow hT hslow⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMarkedFreezingPhysicalData
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

noncomputable def nativeMarkedFreezingExponent (s a : ℕ) : ℕ :=
  Classical.choose
    (exists_uniform_external_marked_affine_slice_freezing_dictionary.{0, 0, 0, 0, 0} s a 3)

theorem nativeMarkedFreezingExponent_ge_two (s a : ℕ) :
    2 ≤ nativeMarkedFreezingExponent s a :=
  (Classical.choose_spec
    (exists_uniform_external_marked_affine_slice_freezing_dictionary.{0, 0, 0, 0, 0} s a 3)).1

def nativeMarkedFreezingPhysicalParameter (p : ℝ) (C : ℕ) : ℝ :=
  (p + 3) ^ 36 + (p + C) ^ C

theorem nativeMarkedFreezingPhysicalParameter_bounds {p : ℝ} (hp : 0 ≤ p) (C : ℕ) :
    p ≤ nativeMarkedFreezingPhysicalParameter p C ∧
      (p + C) ^ C ≤ nativeMarkedFreezingPhysicalParameter p C ∧
      (p + 3) ^ 7 ≤ nativeMarkedFreezingPhysicalParameter p C ∧
      p + 1 ≤ nativeMarkedFreezingPhysicalParameter p C := by
  have hbase : 1 ≤ p + 3 := by linarith
  have hpow : (p + 3) ^ 7 ≤ (p + 3) ^ 36 := pow_le_pow_right₀ hbase (by decide)
  have hinput : p + 1 ≤ (p + 3) ^ 36 := by
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      (le_power_budget (show 0 ≤ p + 1 by linarith) (by decide : 1 ≤ 36))
  have hbudget : 0 ≤ (p + C) ^ C := by positivity
  have hfirst : (p + 3) ^ 36 ≤ nativeMarkedFreezingPhysicalParameter p C :=
    le_add_of_nonneg_right hbudget
  refine ⟨(by linarith [hinput.trans hfirst]), ?_, hpow.trans hfirst, hinput.trans hfirst⟩
  exact le_add_of_nonneg_left (by positivity)

variable {X σ κ L T : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
    (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (l : ℕ) (Tbox : σ → ℝ) (slow p : ℝ) (C : ℕ)

structure NativeMarkedFreezingPhysicalData where
  sectionMap : T →ₗ[ℚ] L
  section_filtered : ∀ j, ∀ y ∈ F.layer j, sectionMap y ∈ D.filtration.layer j
  section_rightInverse : Function.RightInverse sectionMap φ
  section_height : ∀ i j, RationalHeightLE
    (LinearMap.toMatrix c D.basis sectionMap i j)
    (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)
  section_height_bound :
    (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp (nativeMarkedFreezingPhysicalParameter p C)
  dictionary : ExternalMarkedAffineSliceFreezing.Dictionary (X := X)
    D F c φ hφ w sectionMap section_filtered l Tbox slow
    (Real.exp (-((p + 2) ^ 3))) (Real.exp ((p + C) ^ C))
  denominator_bound :
    ((matrixDenominator (LinearMap.toMatrix c D.basis sectionMap) * l *
      dictionary.denominator : ℕ) : ℝ) ≤
        Real.exp (nativeMarkedFreezingPhysicalParameter p C)

omit C in

theorem exists_nativeMarkedFreezingPhysicalData
    (a : ℕ)
    (ω : Fin d → ℕ)
    (hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (τ : κ → ℕ)
    (hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (hsurj : ∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hw : ∀ i, 0 < w i) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hmap : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p)
    (hT : ∀ i, 0 < Tbox i) (hslow : slow ≤ Real.exp ((p + 2) ^ a)) :
    Nonempty (NativeMarkedFreezingPhysicalData (X := X) D F c φ hφ w l Tbox slow p
      (nativeMarkedFreezingExponent s a)) := by
  let C := nativeMarkedFreezingExponent s a
  obtain ⟨sectionMap, hsection, hright, hheight, hdict⟩ :=
    (Classical.choose_spec
      (exists_uniform_external_marked_affine_slice_freezing_dictionary.{0, 0, 0, 0, 0} s a 3)).2
      (X := X) D F c ω hDlayers τ hFlayers φ hφ hsurj w hw p hp hD hσ hκ hmap
  obtain ⟨dictionary⟩ := hdict l hl hlp Tbox hT slow hslow
  have hp1 : 0 ≤ p + 1 := by linarith
  have hp_le : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have hceil : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hmatrix : ∀ i j, RationalHeightLE (LinearMap.toMatrix c D.basis sectionMap i j)
      (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊) := by
    simpa only [LinearMap.toMatrix_apply] using hheight
  have hsectionBound := rationalKernelHeight_le_budget (Fintype.card κ) ⌈Real.exp p⌉₊
    hp1 (hκ.trans hp_le) hceil
  have hden := real_image_section_denominator_bound
    (LinearMap.toMatrix c D.basis sectionMap) ⌈Real.exp p⌉₊ l hmatrix hp1
    (hκ.trans hp_le) (by simpa only [Fintype.card_fin] using hD.1.trans hp_le)
    hceil (hlp.trans (Real.exp_le_exp.mpr hp_le))
  have hb := nativeMarkedFreezingPhysicalParameter_bounds hp C
  refine ⟨⟨sectionMap, hsection, hright, hmatrix, ?_, dictionary, ?_⟩⟩
  · exact hsectionBound.trans (Real.exp_le_exp.mpr (by
      simpa only [show p + 1 + 2 = p + 3 by ring] using hb.2.2.1))
  · calc
      _ = ((matrixDenominator (LinearMap.toMatrix c D.basis sectionMap) * l : ℕ) : ℝ) *
          dictionary.denominator := by rw [Nat.cast_mul]
      _ ≤ Real.exp ((p + 1 + 2) ^ 36) * Real.exp ((p + C) ^ C) :=
        mul_le_mul hden dictionary.denominator_bound (Nat.cast_nonneg _)
          (Real.exp_nonneg _)
      _ = Real.exp (nativeMarkedFreezingPhysicalParameter p C) := by
        rw [← Real.exp_add]
        congr 1
        simp only [nativeMarkedFreezingPhysicalParameter, show p + 1 + 2 = p + 3 by ring]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

