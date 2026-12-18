import Conjectures.Erdos.ProgressionsPort.G0102

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.NativeCommonModelQuadruples
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct Pointwise

structure NativeCyclicModel (degree N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest (fun _ : Unit => 1)
  norm : test.normBound ≤ 1
  complexity : test.ComplexityLE p
  eval : ∀ x, f x = test.evalCyclic N (fun _ => x)

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

noncomputable def NativeCyclicModel.smul {degree N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (F : NativeCyclicModel degree N p f) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    NativeCyclicModel degree N p (c • f) where
  L := F.L
  dim := F.dim
  model := F.model
  test := F.test.scaleComplex c
  norm := (F.test.scaleComplex_norm hc).trans F.norm
  complexity := F.test.scaleComplex_complexity hc F.complexity
  eval x := by
    change c * f x = c * F.test.evalCyclic N (fun _ => x)
    rw [F.eval x]

def nativeCyclicFunctions (degree N : ℕ) [NeZero N] (p : ℝ) : Set (ZMod N → ℂ) :=
  {f | Nonempty (NativeCyclicModel degree N p f)}

theorem nativeCyclicFunctions_balanced (degree N : ℕ) [NeZero N] (p : ℝ) :
    Balanced ℂ (nativeCyclicFunctions degree N p) := by
  rintro c hc _ ⟨f, ⟨F⟩, rfl⟩
  exact ⟨F.smul c hc⟩

theorem nativeCyclicFunctions_norm {degree N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (hf : f ∈ nativeCyclicFunctions degree N p) (x : ZMod N) : ‖f x‖ ≤ 1 := by
  obtain ⟨F⟩ := hf
  rw [F.eval x]
  exact (F.test.norm_evalCyclic_le N (fun _ => x)).trans F.norm

theorem nativeCyclicFunctions_zero {degree N : ℕ} [NeZero N] (hdegree : 1 ≤ degree)
    {p : ℝ} (hp : 2 ≤ p) : (0 : ZMod N → ℂ) ∈ nativeCyclicFunctions degree N p := by
  let D := (RationalTorus.nilmanifold 0).raiseStep hdegree
  have hgeom : D.GeometryComplexityLE p :=
    (RationalTorus.nilmanifold 0).raiseStep_geometry hdegree
      (RationalTorus.nilmanifold_geometry 0 (by linarith) (by norm_num; linarith))
  refine ⟨{
    L := RationalTorus.Algebra 0
    dim := 0
    model := D
    test := RationalFilteredNilmanifold.Niltest.const D (fun _ : Unit => 1) 0
    norm := by simp [RationalFilteredNilmanifold.Niltest.const]
    complexity := ⟨hgeom, ?_⟩
    eval := fun _ => rfl }⟩
  change Real.log (2 + (‖(0 : ℂ)‖₊ : ℝ) + (0 : ℝ)) ≤ p
  simp only [nnnorm_zero, NNReal.coe_zero, add_zero]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def CyclicNativeInverse (s C : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → ∀ f : ZMod N → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 1) f →
    ∃ g ∈ nativeCyclicFunctions s N ((p + C) ^ C),
      Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x, f x * star (g x)‖

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeCommonDerivativeModels (degree N : ℕ) [NeZero N] (p : ℝ)
    (f : ZMod N → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  geometry : model.GeometryComplexityLE p
  shifts : Finset (ZMod N)
  nonempty : shifts.Nonempty
  density : Real.exp (-p) * Fintype.card (ZMod N) ≤ (shifts.card : ℝ)
  test : ZMod N → model.Niltest (fun _ : Unit => 1)
  norm : ∀ h, (test h).normBound ≤ 1
  complexity : ∀ h, (test h).ComplexityLE p
  common_observable : ∀ h k, (test h).observable = (test k).observable
  correlation : ∀ h ∈ shifts, Real.exp (-p) ≤
    ‖𝔼 x, multiplicativeDerivative f h x * star ((test h).evalCyclic N (fun _ => x))‖

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_native_cyclic_model_of_detector {degree N : ℕ} [NeZero N]
    (hdegree : 1 ≤ degree) {p : ℝ} (hp : 2 ≤ p)
    (X : Seminorm ℂ (ZMod N → ℂ)) {K M beta tau : ℝ}
    (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (hdetect : ∀ psi : ZMod N → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ f ∈ nativeCyclicFunctions degree N p, beta ≤ ‖𝔼 x, psi x * star (f x)‖)
    (b : ZMod N → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → ZMod N → ℂ)
      (F : ∀ i, NativeCyclicModel degree N p (f i))
      (c : Fin n → ℂ) (e : ZMod N → ℂ),
      (∀ x, b x = (∑ i, c i * (F i).test.evalCyclic N (fun _ => x)) + e x) ∧
      (∑ i, ‖c i‖) ≤ 2 / beta ∧ X e ≤ 2 * tau ∧
      (n : ℝ) ≤ 1 + 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
  classical
  obtain ⟨n, hn, f, c, e, hf, heq, hcost, herr, hcount⟩ :=
    exists_uniform_model_of_detector X (nativeCyclicFunctions_balanced degree N p)
      ⟨0, nativeCyclicFunctions_zero hdegree hp⟩
      (fun _ hf x => nativeCyclicFunctions_norm hf x) hK hM hbeta htau hX hdetect b hb
  let F (i : Fin n) : NativeCyclicModel degree N p (f i) := Classical.choice (hf i)
  refine ⟨n, hn, f, F, (fun i => (c i : ℂ)), e, ?_, ?_, herr, hcount⟩
  · intro x
    have hx := congrFun heq x
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
      fun i => (F i).eval x] using hx
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hcost

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def NativeModelDetector (degree N : ℕ) [NeZero N] (p : ℝ)
    (X : Seminorm ℂ (ZMod N → ℂ)) (K M beta tau : ℝ) : Prop :=
  ∀ psi : ZMod N → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
    ∃ f ∈ nativeCyclicFunctions degree N p, beta ≤ ‖𝔼 x, psi x * star (f x)‖

def NativeTwoSiteModelingData (degree N : ℕ) [NeZero N]
    (p₁ p₂ K₁ K₂ beta₁ beta₂ eta : ℝ)
    (X₁ : Seminorm ℂ (ZMod N → ℂ))
    (X₂ : (ZMod N → ℂ) → Seminorm ℂ (ZMod N → ℂ)) (a b : ZMod N → ℂ) : Prop :=
  let tau₁ := eta / 4
  let tau₂ := eta * beta₁ / 8
  let length₁ := 1 + 4 * K₁ ^ 2 / (beta₁ ^ 2 * tau₁ ^ 2)
  let length₂ := 1 + 4 * K₂ ^ 2 / (beta₂ ^ 2 * tau₂ ^ 2)
  ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → ZMod N → ℂ)
    (F : ∀ i, NativeCyclicModel degree N p₁ (f i))
    (c : Fin n → ℂ) (ea : ZMod N → ℂ)
    (m : Fin n → ℕ) (_ : ∀ i, 0 < m i)
    (g : ∀ i, Fin (m i) → ZMod N → ℂ)
    (G : ∀ i j, NativeCyclicModel degree N p₂ (g i j))
    (d : ∀ i, Fin (m i) → ℂ) (eb : Fin n → ZMod N → ℂ),
    (∀ x, a x = (∑ i, c i * (F i).test.evalCyclic N (fun _ => x)) + ea x) ∧
    (∀ i x, b x = (∑ j, d i j * (G i j).test.evalCyclic N (fun _ => x)) + eb i x) ∧
    (∑ i, ‖c i‖) ≤ 2 / beta₁ ∧ (∀ i, (∑ j, ‖d i j‖) ≤ 2 / beta₂) ∧
    X₁ ea + ∑ i, ‖c i‖ * X₂ (f i) (eb i) ≤ eta ∧
    (n : ℝ) ≤ length₁ ∧ (∀ i, (m i : ℝ) ≤ length₂) ∧
    (Fintype.card (Σ i, Fin (m i)) : ℝ) ≤ length₁ * length₂

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_native_two_site_models {degree N : ℕ} [NeZero N]
    (hdegree : 1 ≤ degree) {p₁ p₂ : ℝ} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (X₁ : Seminorm ℂ (ZMod N → ℂ))
    (X₂ : (ZMod N → ℂ) → Seminorm ℂ (ZMod N → ℂ))
    {K₁ K₂ M₁ M₂ beta₁ beta₂ eta : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hbeta₁ : 0 < beta₁) (hbeta₂ : 0 < beta₂) (heta : 0 < eta)
    (hX₁ : ∀ v, X₁ v ≤ K₁ * (𝔼 x, ‖v x‖))
    (hX₂ : ∀ f ∈ nativeCyclicFunctions degree N p₁, ∀ v, X₂ f v ≤ K₂ * (𝔼 x, ‖v x‖))
    (hdetect₁ : NativeModelDetector degree N p₁ X₁ K₁ M₁ beta₁ (eta / 4))
    (hdetect₂ : ∀ f ∈ nativeCyclicFunctions degree N p₁,
      NativeModelDetector degree N p₂ (X₂ f) K₂ M₂ beta₂ (eta * beta₁ / 8))
    (a b : ZMod N → ℂ) (ha : ∀ x, ‖a x‖ ≤ M₁) (hb : ∀ x, ‖b x‖ ≤ M₂) :
    NativeTwoSiteModelingData degree N p₁ p₂ K₁ K₂ beta₁ beta₂ eta X₁ X₂ a b := by
  classical
  let tau₁ := eta / 4
  let tau₂ := eta * beta₁ / 8
  have htau₁ : 0 < tau₁ := by dsimp [tau₁]; positivity
  have htau₂ : 0 < tau₂ := by dsimp [tau₂]; positivity
  obtain ⟨n, hn, f, F, c, ea, hfirst, hc, hea, hnBound⟩ :=
    exists_native_cyclic_model_of_detector hdegree hp₁ X₁ hK₁ hM₁ hbeta₁ htau₁ hX₁ hdetect₁ a ha
  have hf (i) : f i ∈ nativeCyclicFunctions degree N p₁ := ⟨F i⟩
  have hsecond (i) := exists_native_cyclic_model_of_detector hdegree hp₂ (X₂ (f i))
    hK₂ hM₂ hbeta₂ htau₂ (hX₂ (f i) (hf i)) (hdetect₂ (f i) (hf i)) b hb
  choose m hm g G d eb hsecond hd heb hmBound using hsecond
  have herr₂ : (∑ i, ‖c i‖ * X₂ (f i) (eb i)) ≤ (2 / beta₁) * (2 * tau₂) := by
    calc
      _ ≤ ∑ i, ‖c i‖ * (2 * tau₂) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (heb i) (norm_nonneg _))
      _ = (∑ i, ‖c i‖) * (2 * tau₂) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have hprecision : 2 * tau₁ + (2 / beta₁) * (2 * tau₂) = eta := by
    dsimp [tau₁, tau₂]
    field_simp
    ring
  have herr : X₁ ea + ∑ i, ‖c i‖ * X₂ (f i) (eb i) ≤ eta := by
    rw [← hprecision]
    exact add_le_add hea herr₂
  let length₁ := 1 + 4 * K₁ ^ 2 / (beta₁ ^ 2 * tau₁ ^ 2)
  let length₂ := 1 + 4 * K₂ ^ 2 / (beta₂ ^ 2 * tau₂ ^ 2)
  have hlength₂ : 0 ≤ length₂ := by dsimp [length₂]; positivity
  have htotal : (Fintype.card (Σ i, Fin (m i)) : ℝ) ≤ length₁ * length₂ := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      _ ≤ ∑ _i : Fin n, length₂ := Finset.sum_le_sum (fun i _ => hmBound i)
      _ = (n : ℝ) * length₂ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hnBound hlength₂
  exact ⟨n, hn, f, F, c, ea, m, hm, g, G, d, eb, hfirst, hsecond, hc, hd, herr, hnBound, hmBound, htotal⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

noncomputable def NativeCommonDerivativeModels.mono {s N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ} (B : NativeCommonDerivativeModels s N p f) (hpq : p ≤ q) :
    NativeCommonDerivativeModels s N q f :=
  { B with
    geometry := B.geometry.mono B.model hpq
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
      (Nat.cast_nonneg _)).trans B.density
    complexity := fun h => (B.complexity h).mono hpq
    correlation := fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (B.correlation h hh) }

theorem exists_normalized_native_common_models (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ},
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) → (B : NativeCommonDerivativeModels s N p f) →
      ∃ R : NativeCommonDerivativeModels s N ((p + C) ^ C) f,
        ∀ h, R.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0
          (R.test h).orbit = 1 := by
  obtain ⟨a, _, hnormalize⟩ := RationalFilteredNilmanifold.exists_normalized_common_correlators s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro N _ p f hp hf B
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have hcost : p + (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hqC : (p + a) ^ a ≤ (p + C) ^ C := by linarith
  obtain ⟨H, S, _, hH, hdense, hS, hsame, hcorr⟩ :=
    hnormalize B.model B.test B.shifts B.nonempty hp B.geometry B.complexity
      (fun h _ => B.norm h) (fun h x => multiplicativeDerivative f h x)
      (fun h _ x => multiplicativeDerivative_norm_le_one f hf h x) B.correlation
  have hfinaldensity : Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(p + (p + a) ^ a)) * Fintype.card (ZMod N) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost)) (Nat.cast_nonneg _)
      _ = Real.exp (-((p + a) ^ a)) * (Real.exp (-p) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((p + a) ^ a)) * B.shifts.card :=
        mul_le_mul_of_nonneg_left B.density (Real.exp_nonneg _)
      _ ≤ _ := hdense
  let R : NativeCommonDerivativeModels s N ((p + C) ^ C) f := {
    L := B.L
    dim := B.dim
    model := B.model
    geometry := B.geometry.mono B.model hpC
    shifts := H
    nonempty := hH
    density := hfinaldensity
    test := S
    norm := fun h => (hS h).1
    complexity := fun h => (hS h).2.2.1.mono hqC
    common_observable := hsame
    correlation := fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh) }
  exact ⟨R, fun h => (hS h).2.2.2⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem cyclicNativeInverse_one : CyclicNativeInverse 1 2 := by
  intro N _ p hp f hf hG
  obtain ⟨χ, hχ⟩ := exists_large_fourier_of_gowers_two f hf
  obtain ⟨T, hTn, hTc, hTeval⟩ := exists_cyclic_character_niltest χ
  have h12 : (12 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  have h2p : 2 * p ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  have hcorr : Real.exp (-(2 * p)) ≤ ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = Real.exp (-p) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ ≤ gowersNorm 2 f ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) hG 2
      _ ≤ _ := hχ
  let F : NativeCyclicModel 1 N ((p + 2) ^ 2) (fun x => χ x) := {
    L := RationalTorus.Algebra 1
    dim := 1
    model := RationalTorus.nilmanifold 1
    test := T
    norm := hTn
    complexity := hTc.mono h12
    eval := fun x => (hTeval x).symm }
  exact ⟨fun x => χ x, ⟨F⟩, (Real.exp_le_exp.mpr (neg_le_neg h2p)).trans hcorr⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem mean_norm_le_fourier_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) : (𝔼 x, ‖f x‖) ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ := by
  have hpoint (x : G) : ‖f x‖ ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = ‖∑ χ : AddChar G ℂ, finiteFourierCoeff f χ * χ x‖ := by rw [finiteFourier_inversion]
      _ ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ * χ x‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, AddChar.norm_apply, mul_one]
  exact (Finset.expect_le_expect (fun x _ => hpoint x)).trans_eq (Fintype.expect_const _)

theorem exists_quadratic_small_modulus_correlation {N : ℕ} [NeZero N] {p q : ℝ}
    (hN : (N : ℝ) ≤ Real.exp q) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hGowers : Real.exp (-p) ≤ gowersNorm 3 f) :
    ∃ g ∈ nativeCyclicFunctions 2 N 211,
      Real.exp (-(8 * p + q)) ≤ ‖𝔼 n, f n * star (g n)‖ := by
  have hmass : Real.exp (-(8 * p)) ≤ ∑ χ : AddChar (ZMod N) ℂ, ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = Real.exp (-p) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ gowersNorm 3 f ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) hGowers 8
      _ ≤ 𝔼 n, ‖f n‖ := by simpa using gowersNorm_pow_le_mean_norm 2 f hf
      _ ≤ _ := mean_norm_le_fourier_sum f
  obtain ⟨χ, hχ⟩ := exists_large_nonnegative_weighted_term
    (fun _ : AddChar (ZMod N) ℂ => (1 : ℝ)) (fun χ => ‖finiteFourierCoeff f χ‖)
    (fun _ => by norm_num) (fun _ => norm_nonneg _) (Real.exp_pos _) (Real.exp_pos q)
    (by simpa using hN) (by simpa only [one_mul] using hmass)
  have hcorr : Real.exp (-(8 * p + q)) ≤ ‖finiteFourierCoeff f χ‖ := by
    have heq : Real.exp (-(8 * p)) / Real.exp q = Real.exp (-(8 * p + q)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rwa [heq] at hχ
  obtain ⟨T, hTnorm, hT, hTeval⟩ := exists_cyclic_character_niltest χ
  let hdegree : 1 ≤ 2 := by omega
  refine ⟨fun n => χ n, ⟨{
    L := RationalTorus.Algebra 1
    dim := 1
    model := (RationalTorus.nilmanifold 1).raiseStep hdegree
    test := T.raiseStep hdegree
    norm := hTnorm
    complexity := ?_
    eval := ?_ }⟩, hcorr⟩
  · have hh := T.raiseStep_complexity hdegree (by norm_num) hT
    convert hh using 1
    norm_num [raisedNiltestBudget]
  · intro n
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_evalCyclic]
    exact (hTeval n).symm

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_shift_native_two_site_models {degree N : ℕ} [NeZero N] {ι : Type*}
    (hdegree : 1 ≤ degree) {p₁ p₂ : ℝ} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (T : ι → ZMod N → ℂ) (hT : ∀ i x, ‖T i x‖ ≤ 1)
    (a b : ZMod N → ℂ) {K M beta₁ beta₂ eta : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hbeta₁ : 0 < beta₁) (hbeta₂ : 0 < beta₂) (heta : 0 < eta)
    (ha : ∀ x, ‖a x‖ ≤ M) (hb : ∀ x, ‖b x‖ ≤ K)
    (hdetect₁ : NativeModelDetector degree N p₁ (shiftTestingSeminorm b T) K M beta₁ (eta / 4))
    (hdetect₂ : ∀ f ∈ nativeCyclicFunctions degree N p₁,
      NativeModelDetector degree N p₂ (shiftTestingSeminorm f (translatedTestFamily T))
        1 K beta₂ (eta * beta₁ / 8)) :
    NativeTwoSiteModelingData degree N p₁ p₂ K 1 beta₁ beta₂ eta
      (shiftTestingSeminorm b T) (fun f => shiftTestingSeminorm f (translatedTestFamily T)) a b := by
  apply exists_native_two_site_models hdegree hp₁ hp₂
    (shiftTestingSeminorm b T) (fun f => shiftTestingSeminorm f (translatedTestFamily T))
    hK.le (by norm_num) hM hK hbeta₁ hbeta₂ heta
  · exact shiftTestingSeminorm_le_of_nonneg b T hK.le hb hT
  · intro f hf v
    exact shiftTestingSeminorm_le_of_nonneg f (translatedTestFamily T) (by norm_num)
      (nativeCyclicFunctions_norm hf) (translatedTestFamily_norm_le_one T hT) v
  · exact hdetect₁
  · exact hdetect₂
  · exact ha
  · exact hb

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

structure NativeVerticalDerivativeData {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCommonDerivativeModels s N p f) where
  normalized : ∀ h, B.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0
    (B.test h).orbit = 1
  frequency : B.L →ₗ[ℚ] ℚ
  height : ∀ i, rationalLogHeight (frequency (B.model.basis i)) ≤ p
  vertical : ∀ h z, z ∈ B.model.filtration.realification.subgroup s → ∀ x,
    (B.test h).observable (z • x) =
      CircleFourier.character ((realifyFunctional frequency z.coord : ℝ) : CircleFourier.Circle) *
        (B.test h).observable x
  integral : ∀ z : B.model.RealGroup, z ∈ B.model.filtration.realification.subgroup s →
    z ∈ B.model.realLattice → ∃ n : ℤ, realifyFunctional frequency z.coord = n

noncomputable def NativeVerticalDerivativeData.mono {s N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ} {B : NativeCommonDerivativeModels s N p f}
    (V : NativeVerticalDerivativeData B) (hpq : p ≤ q) :
    NativeVerticalDerivativeData (B.mono hpq) where
  normalized := V.normalized
  frequency := V.frequency
  height i := (V.height i).trans hpq
  vertical := V.vertical
  integral := V.integral

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

theorem NativeCommonDerivativeModels.exists_correlated_quadruples {s N : ℕ} [NeZero N]
    {p : ℝ} {f : ZMod N → ℂ} (B : NativeCommonDerivativeModels s N p f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(8 * p + 2)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ B.shifts ∧ t.2.1 - t.1 ∈ B.shifts ∧
        t.2.2 ∈ B.shifts ∧ t.2.2 - t.1 ∈ B.shifts ∧
        Real.exp (-(8 * p + 2)) ≤ additiveQuadrupleCorrelation
          (fun h x => (B.test h).evalCyclic N (fun _ => x)) t.1 t.2.1 t.2.2 := by
  classical
  let g : ZMod N → ZMod N → ℂ := fun h x =>
    if h ∈ B.shifts then (B.test h).evalCyclic N (fun _ => x) else 0
  have hunit (h x : ZMod N) : ‖g h x‖ ≤ 1 := by
    by_cases hh : h ∈ B.shifts
    · have hcap : ((B.test h).normBound : ℝ) ≤ (1 : ℝ) := by exact_mod_cast B.norm h
      simp only [g, ite_eq_left hh]
      exact ((B.test h).norm_evalCyclic_le N (fun _ => x)).trans hcap
    · simp only [g, ite_eq_right hh, norm_zero, zero_le_one]
  have hzero (h : ZMod N) (hh : h ∉ B.shifts) (x : ZMod N) : g h x = 0 := by
    simp only [g, ite_eq_right hh]
  have hcorr (h : ZMod N) (hh : h ∈ B.shifts) :
      Real.exp (-p) ≤ ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ := by
    simpa only [g, ite_eq_left hh] using B.correlation h hh
  obtain ⟨Q, hQ, hdense, hgood⟩ := exists_many_correlated_additive_quadruples f g B.shifts
    hf hunit hzero (Real.exp_pos _) (Real.exp_pos _) B.density hcorr
  have heq : (Real.exp (-p) * Real.exp (-p)) ^ 4 = Real.exp (-(8 * p)) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hsmall : Real.exp (-(8 * p + 2)) ≤ (Real.exp (-p) * Real.exp (-p)) ^ 4 / 2 := by
    rw [heq]
    calc
      _ ≤ Real.exp (-(8 * p) - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := exp_sub_one_le_half_exp _
  refine ⟨Q, hQ, (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans hdense, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hgood t ht
  refine ⟨h₁, h₂, h₃, h₄, hsmall.trans ?_⟩
  simpa only [additiveQuadrupleCorrelation, g, ite_eq_left h₁, ite_eq_left h₂,
    ite_eq_left h₃, ite_eq_left h₄] using hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.InducedUnitRankFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NativeVectorCorrelation

theorem exists_combined_factor_correlation {A I J K : Type*}
    {degree N : ℕ} [NeZero N] {p : ℝ}
    (f : A → ZMod N → ℂ) (g : K → ZMod N → ℂ)
    (a : I → ZMod N → ℂ) (b : J → ZMod N → ℂ)
    (c : I × J → ZMod N → ℂ) (j : J → K)
    (hc : ∀ ij x, c ij x = a ij.1 x * b ij.2 x)
    (W : NativeVectorCorrelation degree N p (fun z : A × (I × J) => fun x =>
      f z.1 x * star (g (j z.2.2) x) * star (a z.2.1 x) * star (b z.2.2 x))) :
    Nonempty (NativeVectorCorrelation degree N p (fun z : (A × K) × (I × J) => fun x =>
      f z.1.1 x * star (g z.1.2 x) * star (c z.2 x))) := by
  refine ⟨W.mapCoordinates _ (fun z => ((z.1, j z.2.2), z.2)) ?_⟩
  intro z x
  rw [hc, star_mul]
  ring

end Erdos3.NativeVectorCorrelation

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {τ K I : Type} [Fintype I] {s r N n degree : ℕ} [NeZero N]
  {b p q P Z : ℝ} {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b}
  {out : Fin W.outputDim} {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
  (D : R.CommonData P) (t : ℕ)
  (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
  (f : τ → K → ZMod N → ℂ)

def HasUnitRankInducedCorrelationFamily (B C : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.exp B ∧
    ∃ F : NativeUnitRankFamily (fun _ : Unit => 1) s r τ
        ((I × I) × (I × Fin k)) C,
      ∃ (m : ℕ) (_hm : 0 < m), (m : ℝ) ≤ Real.exp B ∧
        ∃ d : ℕ, ∃ E : RationalFilteredNilmanifold
          (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
          ∃ M : E.MultidegreeStructure (mixedCorrelationDegree s),
            M.filtration = D.markedQuotientMultidegree t ∧ M.ComplexityLE B ∧
            (letI := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
               D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
             letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
               D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
                  IsModuleTopology.isTopologicalAddGroup ℝ _
             letI := realification_moduleTopology_t2 E.basis
             letI := E.metricSpace
             ∃ G : Fin k → E.Space → ℂ,
               (∀ j z, ‖G j z‖ ≤ 2) ∧
               (∀ j, LipschitzWith ⟨Real.exp B, Real.exp_nonneg _⟩ (G j)) ∧
               ∀ z, Nonempty (NativeVectorCorrelation degree N B
                 (fun ij : (K × Fin k) × ((I × I) × (I × Fin k)) => fun a =>
                   f z ij.1.1 a * star (G ij.1.2 (QuotientGroup.mk
                     ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
                       (correlationInput ((h z).val : ℤ) (a.val : ℤ))
                       (D.localPhaseMarkedOrbit t x y u c h₀ m)))) *
                   star (F.eval z ij.2 (fun _ => (a.val : ℤ))))))

theorem HasCommonInducedCorrelationFamily.combineLower
    (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
    {e k : ℕ} (Q : RationalFilteredNilmanifold D.DependentQuotient s e)
    [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
    [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
    {S : Subgroup A.RealGroup} {T : Subgroup Q.RealGroup}
    (V : A.UnitVerticalObservable S I Z) (U : Q.UnitVerticalObservable T (Fin k) Z)
    (hφ : A.lattice ≤ Q.lattice.comap (mapOfSteps
      (hL := A.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap))
    (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    {B C : ℝ} (hk : 0 < k) (hkB : (k : ℝ) ≤ Real.exp B)
    (F : NativeUnitRankFamily (fun _ : Unit => 1) s r τ ((I × I) × (I × Fin k)) C)
    (hF : ∀ z ij w, F.eval z ij w =
      (V.observable ij.1.1 (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w (v z))) *
        star (V.observable ij.1.2 (QuotientGroup.mk
          (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w (a z))))) *
      mapDifferenceObservable V U D.dependentQuotientMap hφ ij.2 (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w (a z))))
    (hcommon : D.HasCommonInducedCorrelationFamily (degree := degree)
      t A Q V U hφ x y u c h₀ h a v f B) :
    D.HasUnitRankInducedCorrelationFamily (I := I) (degree := degree) t x y u c h₀ h f B C := by
  obtain ⟨m, hm, hmB, d₁, _, E₁, M, hMF, hM, hdata⟩ := hcommon
  refine ⟨k, hk, hkB, F, m, hm, hmB, d₁, E₁, M, hMF, hM, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E₁.basis
  let := E₁.metricSpace
  obtain ⟨G, hGn, hGL, hcorr⟩ := hdata
  refine ⟨G, hGn, hGL, ?_⟩
  intro z
  exact NativeVectorCorrelation.exists_combined_factor_correlation (f z)
    (fun j w => G j (QuotientGroup.mk
      ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput ((h z).val : ℤ) (w.val : ℤ))
        (D.localPhaseMarkedOrbit t x y u c h₀ m))))
    (fun (ij : I × I) w => V.observable ij.1 (QuotientGroup.mk
      (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (w.val : ℤ)) (v z))) *
      star (V.observable ij.2 (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (w.val : ℤ)) (a z)))))
    (fun (ij : I × Fin k) w => mapDifferenceObservable V U D.dependentQuotientMap hφ ij
      (QuotientGroup.mk (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (w.val : ℤ)) (a z))))
    (fun ij w => F.eval z ij (fun _ => (w.val : ℤ))) Prod.snd
    (fun ij w => hF z ij (fun _ => (w.val : ℤ))) (Classical.choice (hcorr z))

variable (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : A.DegreeRankStructure (r + 1))
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : A.UnitVerticalObservable (T.realSubgroup s (r + 1)) I Z)
  (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))

theorem HasCoveredInducedCorrelationFamily.combineLower
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcovered : D.HasCoveredInducedCorrelationFamily (degree := degree)
      t A T V x y u c h₀ h a v f B)
    {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (E : RationalFilteredNilmanifold L s d) (U : E.DegreeRankStructure (r + 1))
    (hfirst : E.HasLowerRankOrbitFamily U (fun _ : Unit => 1)
      (fun z (ij : I × I) w => V.observable ij.1 (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w (v z))) *
        star (V.observable ij.2 (QuotientGroup.mk
          (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w (a z))))) C) :
    D.HasUnitRankInducedCorrelationFamily (I := I) (degree := degree)
      t x y u c h₀ h f B (productNiltestBudget (C + B + 2)) := by
  obtain ⟨Λ, _, l, hl, hin, hout, _, e, _, Q, S, _, _, hφ, V₀, _, hVobs, hcoeff⟩ := hcovered
  let A₀ := A.withLattice Λ l hl hin hout
  let T₀ := T.withLattice Λ l hl hin hout
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨k, hk, hkB, U₀, hcommon, hsecond⟩ := hcoeff
  obtain ⟨F, _, hF⟩ := exists_binary_lower_rank_unit_family (p := C + B + 2) E A₀ U T₀
    (fun _ : Unit => 1) _ _ (by linarith : 2 ≤ C + B + 2)
    (hfirst.mono (show C ≤ C + B + 2 by linarith))
    (hsecond.mono (show B ≤ C + B + 2 by linarith))
  apply HasCommonInducedCorrelationFamily.combineLower D t x y u c h₀ h f
    A₀ Q V₀ U₀ hφ a v hk hkB F ?_ hcommon
  intro z ij w
  rw [hF]
  have hvalue (i : I) (o : A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) :
      V₀.observable i (QuotientGroup.mk
        (A₀.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w o)) =
      V.observable i (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) w o)) := hVobs i _
  simp only [hvalue]
  rfl

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticBoundedFamily
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ} {bound : σ → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (M : ∀ i, (D i).MultidegreeStructure bound)

noncomputable def productMultidegreeLayerBasis (a : ∀ j, Fin (bound j + 1)) :
    Basis (Σ i, Fin (finrank ℚ ((M i).filtration.layer (fun j => (a j).val)))) ℚ
      ((MultidegreeLieFiltration.pi (fun i => (M i).filtration)).layer (fun j => (a j).val)) :=
  (Pi.basis (fun i => (M i).basis a)).map
    (MultidegreeLieFiltration.piLayerEquiv (fun i => (M i).filtration) (fun j => (a j).val))

noncomputable def productMultidegreeLayerFinBasis (a : ∀ j, Fin (bound j + 1)) :
    Basis (Fin (finrank ℚ
      ((MultidegreeLieFiltration.pi (fun i => (M i).filtration)).layer (fun j => (a j).val)))) ℚ
      ((MultidegreeLieFiltration.pi (fun i => (M i).filtration)).layer (fun j => (a j).val)) :=
  (productMultidegreeLayerBasis D M a).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (productMultidegreeLayerBasis D M a)).symm)

noncomputable def piMultidegree : (pi D).MultidegreeStructure bound where
  filtration := MultidegreeLieFiltration.pi (fun i => (M i).filtration)
  ordinary := congrArg NilpotentLieFiltration.pi (funext (fun i => (M i).ordinary))
  basis := productMultidegreeLayerFinBasis D M

theorem productMultidegreeLayerBasis_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hM : ∀ i, (M i).ComplexityLE p) (a : ∀ j, Fin (bound j + 1))
    (j : Σ i, Fin (finrank ℚ ((M i).filtration.layer (fun k => (a k).val))))
    (k : Σ i, Fin (d i)) :
    rationalLogHeight ((Pi.basis (fun i => (D i).basis)).repr
      ((productMultidegreeLayerBasis D M a j).val) k) ≤ p := by
  classical
  rcases j with ⟨j, m⟩
  rcases k with ⟨k, n⟩
  simp only [productMultidegreeLayerBasis, Basis.map_apply, Pi.basis_repr]
  change rationalLogHeight ((D k).basis.repr
    (((Pi.basis (fun i => (M i).basis a)) ⟨j, m⟩ k).val) n) ≤ p
  rw [Pi.basis_apply]
  by_cases hjk : j = k
  · subst k
    rw [Pi.single_eq_same]
    exact (hM j).2 a m n
  · rw [Pi.single_eq_of_ne (Ne.symm hjk)]
    simpa [rationalLogHeight] using hp

theorem piMultidegree_complexity {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hM : ∀ i, (M i).ComplexityLE p) :
    (piMultidegree D M).ComplexityLE ((p + 2) ^ 2) := by
  refine ⟨pi_geometry D hp hι (fun i => (hM i).1), ?_⟩
  intro a j k
  change Fin (finrank ℚ
    ((MultidegreeLieFiltration.pi (fun i => (M i).filtration)).layer (fun i => (a i).val))) at j
  change rationalLogHeight ((productFinBasis D).repr
    ((productMultidegreeLayerFinBasis D M a j).val) k) ≤ (p + 2) ^ 2
  rw [productFinBasis, Basis.repr_reindex_apply, productMultidegreeLayerFinBasis, Basis.reindex_apply]
  exact (productMultidegreeLayerBasis_logHeight D M hp hM a _ _).trans (by nlinarith [sq_nonneg p])

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

theorem exists_bounded_multidegree_product_family
    {ι σ : Type*} [Fintype ι] [Fintype σ] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ} {bound : σ → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (M : ∀ i, (D i).MultidegreeStructure bound)
    (g : ∀ i, (M i).filtration.realification.PolynomialOrbit)
    {I : ι → Type*} (V : ∀ i, I i → (D i).Space → ℂ) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hM : ∀ i, (M i).ComplexityLE p)
    (hV : ∀ i j x, ‖V i j x‖ ≤ 1)
    (hLip : ∀ i, letI := (D i).metricSpace;
      ∀ j, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V i j)) :
    (piMultidegree D M).ComplexityLE (productNiltestBudget (p + 4)) ∧
    ∃ T : (∀ i, I i) → (pi D).Niltest (fun _ : σ => 1),
      (∀ j, (T j).orbit = (piMultidegree D M).orbitToOrdinary
        (MultidegreeLieFiltration.piRealOrbit (fun i => (M i).filtration) g)) ∧
      (∀ j, (T j).normBound = 1) ∧
      (∀ j, (T j).ComplexityLE (productNiltestBudget (p + 4))) ∧
      (∀ j x, (T j).observable x = ∏ i, V i (j i) (productProjection D i x)) ∧
      ∀ j x, (T j).eval x =
        ∏ i, V i (j i) (QuotientGroup.mk ((M i).filtration.realification.polynomialOrbitEval x (g i))) := by
  classical
  have hpq : p ≤ p + 4 := by linarith
  have hq : 0 ≤ p + 4 := by linarith
  let K (i : ι) (j : I i) : (D i).Niltest (fun _ : σ => 1) := {
    orbit := (M i).orbitToOrdinary (g i)
    observable := V i j
    normBound := 1
    lipBound := ⟨Real.exp p, Real.exp_nonneg _⟩
    norm_le := hV i j
    lipschitz := hLip i j
  }
  have hK (i : ι) (j : I i) : (K i j).ComplexityLE (p + 4) := by
    refine ⟨(hM i).1.mono (D i) hpq, ?_⟩
    change Real.log (2 + 1 + Real.exp p) ≤ p + 4
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc
      _ ≤ 4 * Real.exp p := by linarith [Real.one_le_exp hp]
      _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  let o := (piMultidegree D M).orbitToOrdinary
    (MultidegreeLieFiltration.piRealOrbit (fun i => (M i).filtration) g)
  let T (j : ∀ i, I i) := (unitBoundedPiNiltest D (fun i => K i (j i)) hq (hι.trans hpq)
    (fun i => hK i (j i)) (fun _ => le_rfl)).withOrbit o
  refine ⟨(piMultidegree_complexity D M hq (hι.trans hpq)
      (fun i => (hM i).mono (M i) hpq)).mono _ (productNiltestBudget_geometry hq),
    T, (fun _ => rfl), (fun _ => rfl),
    (fun j => unitBoundedPiNiltest_complexity D (fun i => K i (j i)) hq (hι.trans hpq)
      (fun i => hK i (j i)) (fun _ => le_rfl)),
    (fun _ _ => rfl), ?_⟩
  intro j x
  change (∏ i, V i (j i) (productProjection D i
    (QuotientGroup.mk ((pi D).filtration.realification.polynomialOrbitEval (fun _ : σ => 1) x o)))) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [productProjection_mk]
  apply congrArg (fun z : (D i).RealGroup => V i (j i) (QuotientGroup.mk z))
  exact (congrArg (productProjectionHom D i)
    ((piMultidegree D M).orbitToOrdinary_eval
      (MultidegreeLieFiltration.piRealOrbit (fun i => (M i).filtration) g) x)).trans
        (MultidegreeLieFiltration.piRealOrbit_eval (fun i => (M i).filtration) g x i)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

def HasBoundedBinaryMultidegreeFamily
    {σ I J : Type*} {L₀ L₁ : Type u} [Fintype σ]
    [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing L₁] [LieAlgebra ℚ L₁]
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
    [TopologicalSpace (ℝ ⊗[ℚ] L₁)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [T2Space (ℝ ⊗[ℚ] L₁)]
    {s d₀ d₁ : ℕ} {bound : σ → ℕ}
    (D₀ : RationalFilteredNilmanifold L₀ s d₀) (D₁ : RationalFilteredNilmanifold L₁ s d₁)
    (M₀ : D₀.MultidegreeStructure bound) (M₁ : D₁.MultidegreeStructure bound)
    (g₀ : M₀.filtration.realification.PolynomialOrbit) (g₁ : M₁.filtration.realification.PolynomialOrbit)
    (V₀ : I → D₀.Space → ℂ) (V₁ : J → D₁.Space → ℂ) (p : ℝ) : Prop :=
    let P := optionProduct D₀ (fun _ : Unit => D₁)
    ∃ M : P.MultidegreeStructure bound, M.ComplexityLE (productNiltestBudget (p + 4)) ∧
      ∃ g : M.filtration.realification.PolynomialOrbit,
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace L₀ (fun _ : Unit => L₁) i))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace L₀ (fun _ : Unit => L₁) i)) :=
            IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 P.basis
         ∃ T : I × J → P.Niltest (fun _ : σ => 1),
           (∀ ij, (T ij).orbit = M.orbitToOrdinary g) ∧
           (∀ ij, (T ij).normBound = 1) ∧
           (∀ ij, (T ij).ComplexityLE (productNiltestBudget (p + 4))) ∧
           ∀ ij x, (T ij).eval x =
             V₀ ij.1 (QuotientGroup.mk (M₀.filtration.realification.polynomialOrbitEval x g₀)) *
             V₁ ij.2 (QuotientGroup.mk (M₁.filtration.realification.polynomialOrbitEval x g₁)))

theorem exists_bounded_binary_multidegree_family
    {σ I J : Type*} {L₀ L₁ : Type u} [Fintype σ]
    [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing L₁] [LieAlgebra ℚ L₁]
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
    [TopologicalSpace (ℝ ⊗[ℚ] L₁)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [T2Space (ℝ ⊗[ℚ] L₁)]
    {s d₀ d₁ : ℕ} {bound : σ → ℕ}
    (D₀ : RationalFilteredNilmanifold L₀ s d₀) (D₁ : RationalFilteredNilmanifold L₁ s d₁)
    (M₀ : D₀.MultidegreeStructure bound) (M₁ : D₁.MultidegreeStructure bound)
    (g₀ : M₀.filtration.realification.PolynomialOrbit) (g₁ : M₁.filtration.realification.PolynomialOrbit)
    (V₀ : I → D₀.Space → ℂ) (V₁ : J → D₁.Space → ℂ) {p : ℝ}
    (hp : 2 ≤ p) (hM₀ : M₀.ComplexityLE p) (hM₁ : M₁.ComplexityLE p)
    (hV₀ : ∀ i x, ‖V₀ i x‖ ≤ 1) (hV₁ : ∀ j x, ‖V₁ j x‖ ≤ 1)
    (hLip₀ : letI := D₀.metricSpace; ∀ i, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V₀ i))
    (hLip₁ : letI := D₁.metricSpace; ∀ j, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V₁ j)) :
    HasBoundedBinaryMultidegreeFamily D₀ D₁ M₀ M₁ g₀ g₁ V₀ V₁ p := by
  unfold HasBoundedBinaryMultidegreeFamily
  dsimp only
  let P := optionProduct D₀ (fun _ : Unit => D₁)
  let D := optionFactors D₀ (fun _ : Unit => D₁)
  let M : ∀ i : Option Unit, (D i).MultidegreeStructure bound
    | none => M₀
    | some _ => M₁
  let g : ∀ i : Option Unit, (M i).filtration.realification.PolynomialOrbit
    | none => g₀
    | some _ => g₁
  let : ∀ i : Option Unit, TopologicalSpace (ℝ ⊗[ℚ] optionLieSpace L₀ (fun _ : Unit => L₁) i) :=
    fun i => match i with
      | none => inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ] L₀))
      | some _ => inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ] L₁))
  let : ∀ i : Option Unit, IsTopologicalAddGroup (ℝ ⊗[ℚ] optionLieSpace L₀ (fun _ : Unit => L₁) i) :=
    fun i => match i with
      | none => inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀))
      | some _ => inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁))
  let : ∀ i : Option Unit, ContinuousSMul ℝ (ℝ ⊗[ℚ] optionLieSpace L₀ (fun _ : Unit => L₁) i) :=
    fun i => match i with
      | none => inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀))
      | some _ => inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁))
  let : ∀ i : Option Unit, T2Space (ℝ ⊗[ℚ] optionLieSpace L₀ (fun _ : Unit => L₁) i) :=
    fun i => match i with
      | none => inferInstanceAs (T2Space (ℝ ⊗[ℚ] L₀))
      | some _ => inferInstanceAs (T2Space (ℝ ⊗[ℚ] L₁))
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace L₀ (fun _ : Unit => L₁) i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace L₀ (fun _ : Unit => L₁) i)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 P.basis
  let V : ∀ i : Option Unit, (I × J) → (D i).Space → ℂ
    | none => fun ij => V₀ ij.1
    | some _ => fun ij => V₁ ij.2
  have hM : ∀ i, (M i).ComplexityLE p := fun i => by
    match i with
    | none => exact hM₀
    | some _ => exact hM₁
  have hV : ∀ i ij x, ‖V i ij x‖ ≤ 1 := fun i => by
    match i with
    | none => exact fun ij x => hV₀ ij.1 x
    | some _ => exact fun ij x => hV₁ ij.2 x
  have hLip : ∀ i, letI := (D i).metricSpace;
      ∀ ij, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V i ij) := fun i => by
    match i with
    | none => exact fun ij => hLip₀ ij.1
    | some _ => exact fun ij => hLip₁ ij.2
  obtain ⟨hprod, T, hTo, hTn, hTc, _, hTe⟩ :=
    exists_bounded_multidegree_product_family D M g V (by linarith) (by simpa using hp) hM hV hLip
  refine ⟨piMultidegree D M, hprod, MultidegreeLieFiltration.piRealOrbit (fun i => (M i).filtration) g,
    (fun ij => T (fun _ => ij)), (fun ij => hTo (fun _ => ij)),
    (fun ij => hTn (fun _ => ij)), (fun ij => hTc (fun _ => ij)), ?_⟩
  intro ij x
  have he := hTe (fun _ => ij) x
  rw [Fintype.prod_option, Fintype.prod_unique] at he
  exact he

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

structure NativeBoundedMultidegreeFamily {σ : Type*} [Fintype σ]
    (bound : σ → ℕ) (I : Type*) (p : ℝ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L (∑ i, bound i) dim
  multi : model.MultidegreeStructure bound
  complexity : multi.ComplexityLE p
  orbit : multi.filtration.realification.PolynomialOrbit
  test : I → model.Niltest (fun _ : σ => 1)
  test_orbit : ∀ i, (test i).orbit = multi.orbitToOrdinary orbit
  test_norm : ∀ i, (test i).normBound = 1
  test_complexity : ∀ i, (test i).ComplexityLE p

attribute [local instance] NativeBoundedMultidegreeFamily.lie NativeBoundedMultidegreeFamily.algebra
  NativeBoundedMultidegreeFamily.topology NativeBoundedMultidegreeFamily.topologicalAdd
  NativeBoundedMultidegreeFamily.continuousSMul NativeBoundedMultidegreeFamily.hausdorff

namespace NativeBoundedMultidegreeFamily

variable {σ I : Type*} [Fintype σ] {bound : σ → ℕ} {p q : ℝ}
  (F : NativeBoundedMultidegreeFamily bound I p)

noncomputable def eval (i : I) (x : σ → ℤ) : ℂ := (F.test i).eval x

theorem eval_multidegree (i : I) (x : σ → ℤ) : F.eval i x =
    (F.test i).observable (QuotientGroup.mk
      (F.multi.filtration.realification.polynomialOrbitEval x F.orbit)) := by
  change (F.test i).observable (QuotientGroup.mk
    (F.model.filtration.realification.polynomialOrbitEval (fun _ : σ => 1) x (F.test i).orbit)) = _
  rw [F.test_orbit, F.multi.orbitToOrdinary_eval]

noncomputable def mono (hpq : p ≤ q) : NativeBoundedMultidegreeFamily bound I q :=
  { F with
    complexity := F.complexity.mono F.multi hpq
    test_complexity := fun i => (F.test_complexity i).mono hpq }

@[simp] theorem mono_eval (hpq : p ≤ q) (i : I) (x : σ → ℤ) :
    (F.mono hpq).eval i x = F.eval i x := rfl

end NativeBoundedMultidegreeFamily

namespace NativeMultidegreeNilcharacter

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

theorem exists_product_with_bounded_family
    {σ J : Type*} [Fintype σ] {bound : σ → ℕ} {p B : ℝ}
    (W : NativeMultidegreeNilcharacter bound p)
    {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (M : D.MultidegreeStructure bound) (hstep : s = ∑ i, bound i)
    (g : M.filtration.realification.PolynomialOrbit)
    (G : J → D.Space → ℂ) (hB : 0 ≤ B) (hM : M.ComplexityLE B)
    (hG : ∀ j x, ‖G j x‖ ≤ 2)
    (hLip : letI := D.metricSpace; ∀ j, LipschitzWith ⟨Real.exp B, Real.exp_nonneg _⟩ (G j)) :
    ∃ F : NativeBoundedMultidegreeFamily bound (Fin W.outputDim × J)
        (productNiltestBudget (p + B + 2 + 4)),
      ∀ ij x, F.eval ij x = W.eval ij.1 x *
        G ij.2 (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) / 2 := by
  subst hstep
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpP : p ≤ p + B + 2 := by linarith
  have hBP : B ≤ p + B + 2 := by linarith
  let G' (j : J) (x : D.Space) := G j x / 2
  have hGn (j : J) (x : D.Space) : ‖G' j x‖ ≤ 1 := by
    dsimp only [G']
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith [hG j x]
  have hGL : letI := D.metricSpace;
      ∀ j, LipschitzWith ⟨Real.exp (p + B + 2), Real.exp_nonneg _⟩ (G' j) := by
    let := D.metricSpace
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (G j x / 2) (G j y / 2) ≤ _
    rw [dist_eq_norm, ← sub_div, norm_div]
    norm_num only [Complex.norm_ofNat]
    have h := (hLip j).dist_le_mul x y
    rw [dist_eq_norm] at h
    exact (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hBP) dist_nonneg))
  have hWL : letI := W.model.metricSpace;
      ∀ i, LipschitzWith ⟨Real.exp (p + B + 2), Real.exp_nonneg _⟩ (W.vertical.observable i) := by
    let := W.model.metricSpace
    intro i
    exact (W.vertical.lipschitz i).weaken
      (show W.vertical.lipBound ≤ ⟨Real.exp (p + B + 2), Real.exp_nonneg _⟩ from
        W.vertical.lip_bound.trans (Real.exp_le_exp.mpr hpP))
  obtain ⟨MP, hMP, gP, htests⟩ := exists_bounded_binary_multidegree_family
    W.model D W.multi M W.orbit g W.vertical.observable G' (by linarith : 2 ≤ p + B + 2)
    (W.complexity.mono W.multi hpP) (hM.mono M hBP) W.vertical.norm hGn hWL hGL
  let P := optionProduct W.model (fun _ : Unit => D)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace W.L (fun _ : Unit => L) i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option Unit, optionLieSpace W.L (fun _ : Unit => L) i)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 P.basis
  obtain ⟨T, hTo, hTn, hTc, hTe⟩ := htests
  let F : NativeBoundedMultidegreeFamily bound (Fin W.outputDim × J)
      (productNiltestBudget (p + B + 2 + 4)) := {
    L := ∀ i : Option Unit, optionLieSpace W.L (fun _ : Unit => L) i
    dim := Fintype.card (Σ i : Option Unit, Fin (optionDimension W.dim (fun _ : Unit => d) i))
    model := P
    multi := MP
    complexity := hMP
    orbit := gP
    test := T
    test_orbit := hTo
    test_norm := hTn
    test_complexity := hTc
  }
  refine ⟨F, ?_⟩
  intro ij x
  change (T ij).eval x = _
  rw [hTe]
  change W.eval ij.1 x * (G ij.2 _ / 2) = _
  rw [mul_div_assoc]

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3.NativeBoundedMultidegreeFamily

open scoped TensorProduct

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

theorem norm_eval {σ I : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily bound I p) (i : I) (x : σ → ℤ) : ‖F.eval i x‖ ≤ 1 := by
  have h := (F.test i).norm_eval_le x
  rw [F.test_norm] at h
  exact h

noncomputable def slice {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p)
    (i : I) (h : ℤ) : F.model.Niltest (fun _ : Unit => 1) :=
  (F.test i).affinePullback (fun j _ => correlationInput 0 1 j) (correlationInput h 0)

theorem slice_eval {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p)
    (i : I) (h : ℤ) (x : Unit → ℤ) :
    (F.slice i h).eval x = F.eval i (correlationInput h (x ())) := by
  rw [slice, RationalFilteredNilmanifold.Niltest.eval_affinePullback]
  apply congrArg (F.test i).eval
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> simp [integerAffineMap, correlationInput]

theorem slice_orbit_eval {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p)
    (i : I) (h : ℤ) (x : Unit → ℤ) :
    F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (F.slice i h).orbit =
      F.multi.filtration.realification.polynomialOrbitEval (correlationInput h (x ())) F.orbit := by
  let A : Fin 2 → Unit → ℤ := fun j _ => correlationInput 0 1 j
  let b := correlationInput h 0
  have heq : integerAffineMap A b x = correlationInput h (x ()) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [A, b, integerAffineMap, correlationInput]
  have he := F.model.filtration.realification.polynomialOrbitSubstitute_eval
    (integerAffinePolynomial A b) (integerAffinePolynomial_support A b)
    (F.test i).orbit x (integerAffineMap A b x) (integerAffinePolynomial_eval A b x)
  change F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (F.slice i h).orbit =
    F.model.filtration.realification.polynomialOrbitEval (fun _ : Fin 2 => 1)
      (integerAffineMap A b x) (F.test i).orbit at he
  rw [he, heq, F.test_orbit, F.multi.orbitToOrdinary_eval]

theorem slice_norm {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p) (i : I) (h : ℤ) :
    (F.slice i h).normBound = 1 := F.test_norm i

theorem slice_complexity {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p) (i : I) (h : ℤ) :
    (F.slice i h).ComplexityLE p := F.test_complexity i

theorem slice_observable {I : Type*} {s : ℕ} {p : ℝ}
    (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p) (i : I) (h : ℤ) :
    (F.slice i h).observable = (F.test i).observable := rfl

end Erdos3.NativeBoundedMultidegreeFamily

namespace Erdos3.NativeUnitRankFamily

open scoped TensorProduct

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

theorem withOrbit_eval {σ τ I : Type*} [Fintype I] {w : σ → ℕ} {s r : ℕ} {p : ℝ}
    (F : NativeUnitRankFamily w s r τ I p) (i : I) (t : τ) (x : σ → ℤ) :
    ((F.test i).withOrbit (F.orbit t)).eval x = F.eval t i x := rfl

end Erdos3.NativeUnitRankFamily

end

section

namespace Erdos3

open scoped TensorProduct

namespace NativeUnitRankFamily

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

variable {τ τ' I : Type*} [Fintype I] {s r : ℕ} {p q : ℝ}
  (F : NativeUnitRankFamily (fun _ : Unit => 1) s r τ I p)
  (e : τ' → τ) (hpq : p ≤ q) {n : ℕ} (hn : (n + 1 : ℝ) ≤ Real.exp q)
  (V : F.model.UnitVerticalObservable (F.model.filtration.realification.subgroup s) (Fin (n + 1)) q)

noncomputable def toVerticalFamily : NativeDegreeRankFamily s r τ' q where
  L := F.L
  dim := F.dim
  model := F.model
  rank := F.rank
  complexity := F.complexity.mono F.rank hpq
  orbit := fun t => F.orbit (e t)
  normalized := fun t => F.normalized (e t)
  outputDim := n + 1
  output_pos := Nat.succ_pos n
  output_bound := by simpa only [Nat.cast_add, Nat.cast_one] using hn
  vertical := {
    V with
    vertical := fun i z hz x => V.vertical i z (F.rank.realSubgroup_le_degree s r hz) x
    integral := fun z hz hL => V.integral z (F.rank.realSubgroup_le_degree s r hz) hL
  }

theorem toVerticalFamily_eval (i : Fin (n + 1)) (t : τ') (x : ℤ) :
    (F.toVerticalFamily e hpq hn V).eval i t x = V.observable i (QuotientGroup.mk
      (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => x) (F.orbit (e t)))) := rfl

end NativeUnitRankFamily

namespace NativeBoundedMultidegreeFamily

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

variable {σ I : Type*} [Fintype σ] {bound : σ → ℕ} {p q : ℝ}
  (M : NativeBoundedMultidegreeFamily bound I p) (hpq : p ≤ q)
  {n : ℕ} (hn : (n + 1 : ℝ) ≤ Real.exp q)
  (V : M.model.UnitVerticalObservable
    (M.model.filtration.realification.subgroup (∑ i, bound i)) (Fin (n + 1)) q)

noncomputable def toNilcharacter : NativeMultidegreeNilcharacter bound q where
  L := M.L
  dim := M.dim
  model := M.model
  multi := M.multi
  complexity := M.complexity.mono M.multi hpq
  orbit := M.orbit
  outputDim := n + 1
  output_pos := Nat.succ_pos n
  output_bound := by simpa only [Nat.cast_add, Nat.cast_one] using hn
  vertical := {
    V with
    vertical := fun i z hz x => V.vertical i z (M.multi.realSubgroup_top ▸ hz) x
    integral := fun z hz hL => V.integral z (M.multi.realSubgroup_top ▸ hz) hL
  }

theorem toNilcharacter_eval (i : Fin (n + 1)) (x : σ → ℤ) :
    (M.toNilcharacter hpq hn V).eval i x = V.observable i (QuotientGroup.mk
      (M.multi.filtration.realification.polynomialOrbitEval x M.orbit)) := rfl

end NativeBoundedMultidegreeFamily

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

attribute [local instance] NativeUnitRankFamily.lie NativeUnitRankFamily.algebra
  NativeUnitRankFamily.topology NativeUnitRankFamily.topologicalAdd
  NativeUnitRankFamily.continuousSMul NativeUnitRankFamily.hausdorff
  NativeBoundedMultidegreeFamily.lie NativeBoundedMultidegreeFamily.algebra
  NativeBoundedMultidegreeFamily.topology NativeBoundedMultidegreeFamily.topologicalAdd
  NativeBoundedMultidegreeFamily.continuousSMul NativeBoundedMultidegreeFamily.hausdorff

theorem exists_native_correlation_of_unit_products
    {I K : Type} [Fintype I] {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
    (J : Finset (ZMod N))
    (F : NativeUnitRankFamily (fun _ : Unit => 1) s r {h // h ∈ J} I p)
    (M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) K p)
    (H : Finset {h // h ∈ J}) (hH : H.Nonempty)
    (hdense : Real.exp (-q) * N ≤ (H.card : ℝ)) (hpq : p ≤ q)
    {n₁ n₂ : ℕ} (hn₁ : (n₁ + 1 : ℝ) ≤ Real.exp q) (hn₂ : (n₂ + 1 : ℝ) ≤ Real.exp q)
    (V₁ : F.model.UnitVerticalObservable (F.model.filtration.realification.subgroup s)
      (Fin (n₁ + 1)) q)
    (V₂ : M.model.UnitVerticalObservable
      (M.model.filtration.realification.subgroup (∑ i, mixedCorrelationDegree s i)) (Fin (n₂ + 1)) q)
    (hcorr : ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N q (fun _ : Unit => fun x =>
      multiplicativeDerivative f h.val x * star (V₂.observable 0 (QuotientGroup.mk
        (M.multi.filtration.realification.polynomialOrbitEval
          (correlationInput (h.val.val : ℤ) (x.val : ℤ)) M.orbit))) *
        star (V₁.observable 0 (QuotientGroup.mk
          (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
            (fun _ => (x.val : ℤ)) (F.orbit h))))))) :
    Nonempty (NativeCorrelationStructure s r N q f) := by
  classical
  obtain ⟨h₀, hh₀⟩ := hH
  let e (h : ZMod N) : {h // h ∈ J} := if hh : h ∈ J then ⟨h, hh⟩ else h₀
  have he (h : {h // h ∈ J}) : e h.val = h := by
    simp only [e, dite_eq_left h.property]
  let family := F.toVerticalFamily e hpq hn₁ V₁
  let mixed := M.toNilcharacter hpq hn₂ V₂
  let shifts := H.image Subtype.val
  have hcard : shifts.card = H.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨{
    shifts := shifts
    nonempty := (show H.Nonempty from ⟨h₀, hh₀⟩).image _
    density := by simpa only [ZMod.card, hcard] using hdense
    mixed := mixed
    family := family
    correlation := ?_
  }⟩
  intro h hh
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨Wh⟩ := hcorr z hz
  refine ⟨Wh.mapCoordinates _ (fun _ => ((0 : Fin (n₂ + 1)), (0 : Fin (n₁ + 1)))) ?_⟩
  intro i x
  have hinput : (fun j => ((correlationInput z.val x j).val : ℤ)) =
      correlationInput (z.val.val : ℤ) (x.val : ℤ) :=
    map_correlationInput (fun a : ZMod N => (a.val : ℤ)) z.val x
  have hmixed : mixed.evalCyclic N (0 : Fin (n₂ + 1)) (correlationInput z.val x) = V₂.observable 0 (QuotientGroup.mk
      (M.multi.filtration.realification.polynomialOrbitEval
        (correlationInput (z.val.val : ℤ) (x.val : ℤ)) M.orbit)) := by
    change (M.toNilcharacter hpq hn₂ V₂).eval (0 : Fin (n₂ + 1)) (fun j => ((correlationInput z.val x j).val : ℤ)) = _
    rw [hinput, M.toNilcharacter_eval]
  have hfamily : family.evalCyclic N (0 : Fin (n₁ + 1)) z.val x = V₁.observable 0 (QuotientGroup.mk
      (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (F.orbit z))) := by
    change (F.toVerticalFamily e hpq hn₁ V₁).eval (0 : Fin (n₁ + 1)) z.val (x.val : ℤ) = _
    rw [F.toVerticalFamily_eval, he]
  change nativeCorrelationResidual f mixed family z.val ((0 : Fin (n₂ + 1)), (0 : Fin (n₁ + 1))) x = _
  simp only [nativeCorrelationResidual, hmixed, hfamily]

end Erdos3

end

section

namespace Erdos3.QuadraticMarked

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

noncomputable def parameter (t : ℕ) (v : Fin t → ℝ) : (multidegree t).realification.Group :=
  realMarkedParameterElement filtration generators weights marked weight_pos generator_mem t v

theorem parameter_mul (t : ℕ) (v w : Fin t → ℝ) :
    parameter t v * parameter t w = parameter t (v + w) :=
  realMarkedParameterElement_mul filtration generators weights marked weight_pos generator_mem t v w

theorem parameter_inv (t : ℕ) (v : Fin t → ℝ) : (parameter t v)⁻¹ = parameter t (-v) :=
  realMarkedParameterElement_inv filtration generators weights marked weight_pos generator_mem t v

noncomputable def affineElement (t : ℕ) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) :
    (multidegree t).realification.Group := ⟨n • projectedLift t a b⟩

theorem affineElement_phase (t m : ℕ) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) :
    torusPhaseLinear (phase t m) (affineElement t a b n).coord = 0 := by
  change torusPhaseLinear (phase t m) (n • projectedLift t a b) = 0
  rw [map_smul, projectedLift_phase, smul_zero]

noncomputable def centeredElement (t m : ℕ) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) (v : Fin t → ℝ) :
    (multidegree t).realification.Group :=
  affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n * parameter t ((m : ℝ) • -v)

theorem centeredElement_phase {t d : ℕ} (D : RationalFilteredNilmanifold (Algebra t) 2 d)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) (v : Fin t → ℝ) :
    torusPhaseLinear (phase t m) (centeredElement t m a b n v).coord = -v := by
  rw [centeredElement, torusPhaseLinear_mul D, affineElement_phase, zero_add]
  exact normalizedMarkedPhase_real_scaled_parameter filtration generators weights marked t m hm (-v)

theorem centeredElement_retraction_coord {t d : ℕ}
    (D : RationalFilteredNilmanifold (Algebra t) 2 d)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) (v : Fin t → ℝ) :
    (normalizedMarkedRetraction filtration generators weights marked weight_pos generator_mem t m D
      (centeredElement t m a b n v)).coord =
        (lieQuotientMap (markedShiftSecondIdeal filtration generators weights marked t)).toLinearMap.baseChange ℝ
          (realMarkedAffineShift filtration generators weights marked weight_pos generator_mem t ((m : ℝ) • v)
            (n • sourceLift t a (fun i => (m : ℝ)⁻¹ * b i))) := by
  let f := affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n
  have heq : normalizedMarkedRetraction filtration generators weights marked weight_pos generator_mem t m D
      (centeredElement t m a b n v) = parameter t ((m : ℝ) • v) * f *
        (parameter t ((m : ℝ) • v))⁻¹ := by
    change parameter t ((m : ℝ) • -(torusPhaseLinear (phase t m)
      (centeredElement t m a b n v).coord)) *
        (f * parameter t ((m : ℝ) • -v)) = _
    rw [centeredElement_phase D m hm, neg_neg, smul_neg, ← parameter_inv]
    exact (mul_assoc _ _ _).symm
  rw [heq]
  change conjugationCoord (parameter t ((m : ℝ) • v)) (n • projectedLift t a _) = _
  have hlift : n • projectedLift t a (fun i => (m : ℝ)⁻¹ * b i) =
      (lieQuotientMap (markedShiftSecondIdeal filtration generators weights marked t)).toLinearMap.baseChange ℝ
        (n • sourceLift t a (fun i => (m : ℝ)⁻¹ * b i)) := (map_smul _ _ _).symm
  rw [hlift]
  exact realMarkedAffineShift_conjugation filtration generators weights marked weight_pos generator_mem
    t (by decide) ((m : ℝ) • v) _

theorem localCharacter_centeredElement {t d : ℕ}
    (D : RationalFilteredNilmanifold (Algebra t) 2 d)
    (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ)
    (hη : ∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (b : Fin t → ℝ) (n : ℝ) (v : Fin t → ℝ) :
    localCharacter m D η (centeredElement t m a b n v) =
      CircleFourier.character ((n * (a + ∑ i, v i * b i) : ℝ) : CircleFourier.Circle) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : a + ∑ i, ((m : ℝ) • v) i * ((m : ℝ)⁻¹ * b i) = a + ∑ i, v i * b i := by
    apply congrArg (a + ·)
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [localCharacter, centeredElement_retraction_coord D m hm]
  simp only [map_smul, smul_eq_mul]
  rw [shiftedLift_coordinate η hη, hsum]

end Erdos3.QuadraticMarked

end

section

namespace Erdos3.QuadraticMarked

open NilpotentLieBCHGroup
open scoped BigOperators

noncomputable def localOrbit {N : ℕ} (t m : ℕ) (a : ℝ) (b u c : Fin t → ℝ) (h₀ : ZMod N) :
    (multidegree t).realification.PolynomialOrbit :=
  Mul.mul (α := (multidegree t).realification.PolynomialOrbit)
    (pureOrbit t a (fun i => (m : ℝ)⁻¹ * b i))
    (realMarkedParameterOrbit filtration generators weights marked weight_pos generator_mem t
      (fun i => (m : ℝ) * ((h₀.val : ℝ) * u i + c i)) (fun i => -(m : ℝ) * u i))

theorem localOrbit_eval {N : ℕ} (t m : ℕ) (a : ℝ) (b u c : Fin t → ℝ)
    (h₀ h : ZMod N) (n : ℤ) :
    (multidegree t).realification.polynomialOrbitEval (correlationInput (h.val : ℤ) n)
      (localOrbit t m a b u c h₀) =
        affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n *
          parameter t (fun i => -(m : ℝ) * (((h.val : ℝ) - h₀.val) * u i - c i)) := by
  have he : (multidegree t).realification.polynomialOrbitEval (correlationInput (h.val : ℤ) n)
      (pureOrbit t a (fun i => (m : ℝ)⁻¹ * b i)) =
        affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n :=
    NilpotentLieBCHGroup.ext (pureOrbit_eval t a _ h.val n)
  let E := (multidegree t).realification.polynomialOrbitEval (correlationInput (h.val : ℤ) n)
  let P : (multidegree t).realification.PolynomialOrbit :=
    realMarkedParameterOrbit filtration generators weights marked weight_pos generator_mem t
      (fun i => (m : ℝ) * ((h₀.val : ℝ) * u i + c i)) (fun i => -(m : ℝ) * u i)
  have hmul : E (localOrbit t m a b u c h₀) =
      E (pureOrbit t a (fun i => (m : ℝ)⁻¹ * b i)) * E P := E.map_mul _ _
  apply hmul.trans
  change E (pureOrbit t a (fun i => (m : ℝ)⁻¹ * b i)) = _ at he
  rw [he]
  apply congrArg (affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n * ·)
  apply (realMarkedParameterOrbit_eval filtration generators weights marked weight_pos generator_mem t
    (fun i => (m : ℝ) * ((h₀.val : ℝ) * u i + c i)) (fun i => -(m : ℝ) * u i) h.val n).trans
  apply congrArg (parameter t)
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
  ring

noncomputable def latticeCorrection {N : ℕ} (t m : ℕ) (u c : Fin t → ℝ) (h₀ h : ZMod N) :
    (multidegree t).realification.Group :=
  parameter t ((m : ℝ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℝ))

theorem latticeCorrection_mem {N t d : ℕ}
    (D : RationalFilteredNilmanifold (Algebra t) 2 d) (m : ℕ)
    (hlat : ∀ a : Fin t → ℤ, (⟨(m : ℚ) • markedQuotientDirection
      filtration generators weights marked t (fun i => (a i : ℚ))⟩ : D.filtration.Group) ∈ D.lattice)
    (u c : Fin t → ℝ) (h₀ h : ZMod N) : latticeCorrection t m u c h₀ h ∈ D.realLattice :=
  realMarkedParameterElement_scaled_integer_mem filtration generators weights marked weight_pos generator_mem
    t m D hlat (fun i => -affineCyclicTorusCarry u c h₀ h i)

theorem localOrbit_right_normalization {N : ℕ} (t m : ℕ) (a : ℝ) (b u c : Fin t → ℝ)
    (h₀ h : ZMod N) (n : ℤ) :
    (multidegree t).realification.polynomialOrbitEval (correlationInput (h.val : ℤ) n)
      (localOrbit t m a b u c h₀) * (latticeCorrection t m u c h₀ h)⁻¹ =
        centeredElement t m a b n (affineCyclicTorusLocalLift u c h₀ h) := by
  rw [localOrbit_eval, latticeCorrection, parameter_inv, mul_assoc, parameter_mul]
  apply congrArg (affineElement t a (fun i => (m : ℝ)⁻¹ * b i) n * ·)
  apply congrArg (parameter t)
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg,
    affineCyclicTorusLocalLift_eq_sub_carry]
  ring

theorem localOrbit_quotient {N t d : ℕ}
    (D : RationalFilteredNilmanifold (Algebra t) 2 d) (m : ℕ)
    (hlat : ∀ a : Fin t → ℤ, (⟨(m : ℚ) • markedQuotientDirection
      filtration generators weights marked t (fun i => (a i : ℚ))⟩ : D.filtration.Group) ∈ D.lattice)
    (a : ℝ) (b u c : Fin t → ℝ) (h₀ h : ZMod N) (n : ℤ) :
    (QuotientGroup.mk ((multidegree t).realification.polynomialOrbitEval (correlationInput (h.val : ℤ) n)
      (localOrbit t m a b u c h₀)) : D.Space) =
        QuotientGroup.mk (centeredElement t m a b n (affineCyclicTorusLocalLift u c h₀ h)) := by
  have hc := latticeCorrection_mem D m hlat u c h₀ h
  calc
    _ = QuotientGroup.mk ((multidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n) (localOrbit t m a b u c h₀) *
          (latticeCorrection t m u c h₀ h)⁻¹) :=
      (quotient_mk_mul_mem D.realLattice _ ⟨_, D.realLattice.inv_mem hc⟩).symm
    _ = _ := congrArg QuotientGroup.mk (localOrbit_right_normalization t m a b u c h₀ h n)

theorem localOrbit_observable {N t d : ℕ}
    (D : RationalFilteredNilmanifold (Algebra t) 2 d)
    (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ)
    (hη : ∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0)
    (m : ℕ) (hm : 0 < m)
    (hlat : ∀ a : Fin t → ℤ, (⟨(m : ℚ) • markedQuotientDirection
      filtration generators weights marked t (fun i => (a i : ℚ))⟩ : D.filtration.Group) ∈ D.lattice)
    (G : D.Space → ℂ)
    (hG : ∀ g : D.RealGroup, (∀ i, |torusPhaseLinear (phase t m) g.coord i| ≤ 1 / 4) →
      G (QuotientGroup.mk g) = localCharacter m D η g)
    (a : ℝ) (b u c : Fin t → ℝ) (h₀ h : ZMod N)
    (hsmall : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4) (n : ℤ) :
    G (QuotientGroup.mk ((multidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (localOrbit t m a b u c h₀))) =
        CircleFourier.character (((n : ℝ) * (a + ∑ i, affineCyclicTorusLocalLift u c h₀ h i * b i) : ℝ) :
          CircleFourier.Circle) := by
  rw [localOrbit_quotient D m hlat]
  apply (hG _ ?_).trans
    (localCharacter_centeredElement D η hη m hm a b n (affineCyclicTorusLocalLift u c h₀ h))
  intro i
  rw [centeredElement_phase D m hm]
  simpa only [Pi.neg_apply, abs_neg] using hsmall i

end Erdos3.QuadraticMarked

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_quadratic_bounded_family :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 1 ≤ p → ∀ t : ℕ, (t : ℝ) ≤ p →
      ∀ {N : ℕ} (a : ℝ) (b u c : Fin t → ℝ) (h₀ : ZMod N),
      ∃ F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree 1) (Fin 1 × Unit) ((p + C) ^ C),
        ∀ h : ZMod N, (∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4) → ∀ n : ℤ,
          F.eval (0, ()) (correlationInput (h.val : ℤ) n) =
            CircleFourier.character (((n : ℝ) *
              (a + ∑ i, affineCyclicTorusLocalLift u c h₀ h i * b i) : ℝ) : CircleFourier.Circle) / 2 := by
  obtain ⟨A, _, hmodel⟩ := QuadraticMarked.exists_model
  obtain ⟨B, _, hproduct⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + 6 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p hp t ht N a b u c h₀
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : productNiltestBudget (q + 6) ≤ (p + C) ^ C := by
    apply (hproduct (q + 6) (by positivity)).trans
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp0
  obtain ⟨η, hη, m, hm, _, d, D, _, M, hMF, hM, _, hlat, hG⟩ := hmodel hp t ht
  let := moduleTopology ℝ (ℝ ⊗[ℚ] QuadraticMarked.Algebra t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] QuadraticMarked.Algebra t) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 D.basis
  let := D.metricSpace
  obtain ⟨G, hGn, hGL, hGe⟩ := hG
  let W := NativeMultidegreeNilcharacter.constOne (mixedCorrelationDegree 1) (p := 0) (by positivity)
  have hreal : (QuadraticMarked.multidegree t).realification = M.filtration.realification :=
    congrArg MultidegreeLieFiltration.realification hMF.symm
  let g := (QuadraticMarked.multidegree t).realification.orbitEquivOfEq hreal
    (QuadraticMarked.localOrbit t m a b u c h₀)
  have hstep : 2 = ∑ i, mixedCorrelationDegree 1 i := (mixedCorrelationDegree_sum 1).symm
  obtain ⟨F, hF⟩ := W.exists_product_with_bounded_family D M hstep g (fun _ : Unit => G)
    hq hM (fun _ => hGn) (fun _ => hGL)
  have hcost' : productNiltestBudget (0 + q + 2 + 4) ≤ (p + C) ^ C := by
    rw [show 0 + q + 2 + 4 = q + 6 by ring]
    exact hcost
  refine ⟨F.mono hcost', ?_⟩
  intro h hsmall n
  change F.eval ((0 : Fin 1), ()) (correlationInput (h.val : ℤ) n) = _
  apply (hF ((0 : Fin 1), ()) (correlationInput (h.val : ℤ) n)).trans
  change 1 * G (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n) g)) / 2 = _
  rw [one_mul]
  congr 1
  have he := (QuadraticMarked.multidegree t).realification.orbitEquivOfEq_eval hreal
    (QuadraticMarked.localOrbit t m a b u c h₀) (correlationInput (h.val : ℤ) n)
  change G (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval _ g)) = _
  rw [he]
  exact QuadraticMarked.localOrbit_observable D η hη m hm hlat G hGe a b u c h₀ h hsmall n

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SharedFreeFactorizationFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.real_finite_refined_petal_vanish {J : Type*} [Fintype J]
    (hfreq : V.frequency = B.freeFrequency D) (d : J → Fin s)
    (a : FreeMagma J) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (v : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map (LinearMap.proj 0))
    (i : J) (hi : i ∈ lieTreeSupport a)
    (hvi : v i ∈ fourPetalSpace ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
        ((D.dependentFreeSpan (d i)).baseChange ℝ)
        (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩))) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 := by
  classical
  let e := Fintype.equivFin J
  have hweight : lieTreeWeight (fun k => (d (e.symm k)).val + 1) (FreeMagma.map e a) = s := by
    rw [lieTreeWeight_relabel]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hd
  have hsupp : e i ∈ lieTreeSupport (FreeMagma.map e a) := by
    rw [lieTreeSupport_relabel]
    exact ⟨i, hi, rfl⟩
  have h := B.real_correlation_refined_petal_vanish D E T hbQ hT V g hg D' hfreq
    (Fintype.card J) (fun k => d (e.symm k)) (FreeMagma.map e a) hweight
    ((lieTreeLength_relabel e a).trans hr) (fun k => v (e.symm k))
    (fun k => hv (e.symm k)) (e i) hsupp
    (by simpa only [Equiv.symm_apply_apply] using hvi)
  simpa only [lieTreeEval_relabel, Function.comp_def, Equiv.symm_apply_apply] using h

theorem CoefficientBases.real_refined_petal_add_invariant {J : Type*}
    (hfreq : V.frequency = B.freeFrequency D) (d : J → Fin s)
    (a : FreeMagma J) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (x y : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hx : ∀ i, x i ∈ (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map (LinearMap.proj 0))
    (hy : ∀ i, y i ∈ fourPetalSpace ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
        ((D.dependentFreeSpan (d i)).baseChange ℝ)
        (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩))) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval (x + y) a) =
      realifyFunctional (B.freeFrequency D) (lieTreeEval x a) := by
  apply lieTree_eq_of_one_petal_vanish (realifyFunctional (B.freeFrequency D))
    (fun i => (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map (LinearMap.proj 0))
    (fun i => fourPetalSpace ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
        ((D.dependentFreeSpan (d i)).baseChange ℝ)
        (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)))
    (fun i => fourPetalSpace_le_first _ _) a _ x y hx hy
  intro v hv i hi
  exact B.real_finite_refined_petal_vanish D E T hbQ hT V g hg D' hfreq
    (fun k => d (lieTreeOccurrenceLabel a k)) (lieTreeOccurrenceTree a)
    ((lieTreeOccurrenceTree_weight (fun k => (d k).val + 1) a).trans hd)
    ((lieTreeOccurrenceTree_length a).trans hr) v hv i
    (by rw [lieTreeOccurrenceTree_support]; trivial) hi

theorem CoefficientBases.real_corrected_common_petal_invariant {J : Type*}
    (hfreq : V.frequency = B.freeFrequency D)
    (γ : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hγ : ∀ d, γ d ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (u p : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hu : ∀ i, u i ∈ (D.dependentFreeSpan (d i)).baseChange ℝ)
    (hp : ∀ i, p i ∈ (fourPetalSpace (D.dependentFreeSpan (d i))
      (fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
        (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩))).baseChange ℝ) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval (fun i => γ (d i) + u i + p i) a) =
      realifyFunctional (B.freeFrequency D) (lieTreeEval (fun i => γ (d i) + u i) a) := by
  have hspace (k : Fin s) := realification_fourRefinedRelation (D.coefficientFreeSpan k)
    (D.dependentFreeSpan k) (D'.coefficientFourSpace ⟨k.val + 1, by omega⟩)
  have hfirst (k : Fin s) := realification_firstProjection
    (fourRefinedRelation (D.coefficientFreeSpan k) (D.dependentFreeSpan k)
      (D'.coefficientFourSpace ⟨k.val + 1, by omega⟩))
  have hpetal (k : Fin s) := realification_fourPetalSpace (D.dependentFreeSpan k)
    (fourRefinedRelation (D.coefficientFreeSpan k) (D.dependentFreeSpan k)
      (D'.coefficientFourSpace ⟨k.val + 1, by omega⟩))
  simp_rw [hspace] at hfirst hpetal
  apply B.real_refined_petal_add_invariant D E T hbQ hT V g hg D' hfreq d a hd hr
    (fun i => γ (d i) + u i) p
  · intro i
    have h₁ := hγ (d i)
    have h₂ := Submodule.baseChange_mono ℝ
      (dependent_le_refined_firstProjection (D.coefficientFreeSpan (d i))
        (D.dependentFreeSpan (d i)) (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩)) (hu i)
    rw [hfirst] at h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro i
    have h := hp i
    rw [hpetal] at h
    exact h

theorem CoefficientBases.exists_corrected_common_petal_invariance
    (F : FreeCoordinateFrame E.basis Q) (hfreq : V.frequency = B.freeFrequency D)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, VectorPolynomial.coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), VectorPolynomial.coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    ∃ (m : Fin s → ℕ) (γ e q : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
      (∀ d, 0 < m d ∧ (m d : ℝ) ≤ Real.exp Λ ∧
        γ d ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ ∧
        VectorPolynomial.coefficients ξ.log (Finsupp.single () (d.val + 1)) = γ d + e d + q d ∧
        ‖(E.basis.baseChange ℝ).equivFun (e d)‖ ≤ Real.exp Λ / (N : ℝ) ^ (d.val + 1) ∧
        (E.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (m d)) ∧
      ∀ (n : ℕ) (d : Fin n → Fin s) (a : FreeMagma (Fin n)),
        lieTreeWeight (fun i => (d i).val + 1) a = s → a.length = r →
        ∀ u p : Fin n → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra,
          (∀ i, u i ∈ (D.dependentFreeSpan (d i)).baseChange ℝ) →
          (∀ i, p i ∈ (fourPetalSpace (D.dependentFreeSpan (d i))
            (fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
              (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩))).baseChange ℝ) →
          realifyFunctional (B.freeFrequency D) (lieTreeEval (fun i => γ (d i) + u i + p i) a) =
            realifyFunctional (B.freeFrequency D) (lieTreeEval (fun i => γ (d i) + u i) a) := by
  intro Λ
  obtain ⟨m, γ, e, q, hcommon⟩ := D.exists_shared_free_common_projection E T hbQ hT F V g hg D'
    hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  refine ⟨m, γ, e, q, hcommon, ?_⟩
  intro n d a hd hr u p hu hp
  exact B.real_corrected_common_petal_invariant D E T hbQ hT V g hg D' hfreq γ
    (fun d => (hcommon d).2.2.1) d a hd hr u p hu hp

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.real_corrected_orbit_petal_invariant {I : Type*}
    (hs : 1 ≤ s) (hfreq : V.frequency = B.freeFrequency D)
    (γ v : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hγ : ∀ d, γ d ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hv : ∀ d, v d ∈ (D.dependentFreeSpan d).baseChange ℝ)
    (A K U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA : ∀ d, coefficients A.log (Finsupp.single () (d.val + 1)) = γ d + v d)
    (hK : ∀ d : Fin s, coefficients K.log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ)
    (d : I → Fin s) (a : FreeMagma I)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r) :
    realifyFunctional (B.freeFrequency D)
      (lieTreeEval (fun i => coefficients (A * K * U).log (Finsupp.single () ((d i).val + 1))) a) =
    realifyFunctional (B.freeFrequency D)
      (lieTreeEval (fun i => coefficients A.log (Finsupp.single () ((d i).val + 1))) a) := by
  rw [T.top_tree_product_rank_two hs A K U hK d a hd hr]
  simp_rw [hA]
  exact B.real_corrected_common_petal_invariant D E T hbQ hT V g hg D' hfreq γ hγ d a hd hr
    (fun i => v (d i)) (fun i => coefficients U.log (Finsupp.single () ((d i).val + 1)))
    (fun i => hv (d i)) (fun i => hU (d i))

theorem CoefficientBases.real_affine_orbit_petal_invariant {I : Type*} {n : ℕ}
    (hs : 1 ≤ s) (hfreq : V.frequency = B.freeFrequency D)
    (Γ A K U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (β : Fin n → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) (x : Fin n → ℤ)
    (hΓ : ∀ d : Fin s, coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hα : ∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ)
    (hβ : ∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ)
    (hA : A.log = Γ.log + positiveUnivariate (fun d => α d + ∑ j, (x j : ℝ) • β j d))
    (hK : ∀ d : Fin s, coefficients K.log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ)
    (d : I → Fin s) (a : FreeMagma I)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r) :
    realifyFunctional (B.freeFrequency D)
      (lieTreeEval (fun i => coefficients (A * K * U).log (Finsupp.single () ((d i).val + 1))) a) =
    realifyFunctional (B.freeFrequency D)
      (lieTreeEval (fun i => coefficients A.log (Finsupp.single () ((d i).val + 1))) a) := by
  apply B.real_corrected_orbit_petal_invariant D E T hbQ hT V g hg D' hs hfreq
    (fun j => coefficients Γ.log (Finsupp.single () (j.val + 1)))
    (fun j => α j + ∑ k, (x k : ℝ) • β k j) hΓ _ A K U _ hK hU d a hd hr
  · intro j
    exact Submodule.add_mem _ (hα j)
      (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hβ k j)))
  · intro j
    rw [hA, map_add, Finsupp.add_apply, positiveUnivariate_coefficient]

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicMixedReflection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def tripleCyclicEmbed {N : ℕ} (x : ZMod N) : ZMod (3 * N) := (x.val : ℕ)

theorem tripleCyclicEmbed_injective {N : ℕ} [NeZero N] :
    Function.Injective (tripleCyclicEmbed (N := N)) := by
  intro x y hxy
  have hN := NeZero.pos N
  have hx : x.val < 3 * N := by have := x.val_lt; omega
  have hy : y.val < 3 * N := by have := y.val_lt; omega
  have hv := congrArg ZMod.val hxy
  simp only [tripleCyclicEmbed, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
  exact ZMod.val_injective N hv

theorem tripleCyclicEmbed_expect_le {N : ℕ} [NeZero N]
    (a : ZMod (3 * N)) (g : ZMod (3 * N) → ℝ) (hg : ∀ t, 0 ≤ g t) :
    (𝔼 y : ZMod N, g (a - tripleCyclicEmbed y)) ≤ 3 * (𝔼 t, g t) := by
  classical
  have he : Function.Injective (fun y : ZMod N => a - tripleCyclicEmbed y) := by
    intro x y hxy
    apply tripleCyclicEmbed_injective
    exact sub_right_inj.mp hxy
  have hsum : (∑ y : ZMod N, g (a - tripleCyclicEmbed y)) ≤ ∑ t, g t := by
    calc
      _ = ∑ t ∈ Finset.univ.image (fun y : ZMod N => a - tripleCyclicEmbed y), g t := by
        rw [Finset.sum_image he.injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => hg t)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ZMod.card, ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  calc
    _ ≤ (∑ t, g t) / N := div_le_div_of_nonneg_right hsum hN.le
    _ = _ := by push_cast; field_simp

theorem tripleCyclicEmbed_pair_expect_le {N : ℕ} [NeZero N]
    (z : ZMod N) (g : ZMod (3 * N) → ℝ) (hg : ∀ t, 0 ≤ g t) :
    (𝔼 x : ZMod N, 𝔼 y : ZMod N,
      g (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y)) ≤ 3 * (𝔼 t, g t) := by
  apply (Finset.expect_le_expect (fun x _ =>
    tripleCyclicEmbed_expect_le (tripleCyclicEmbed z - tripleCyclicEmbed x) g hg)).trans_eq
  exact Fintype.expect_const _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_remove_triple_interval {N : ℕ} [NeZero N]
    (z : ZMod N) (a : ZMod (3 * N)) (L : ℕ) (F : ZMod N → ZMod N → ℂ)
    (hF : ∀ x y, ‖F x y‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hcorr : ρ ≤ ‖𝔼 x, 𝔼 y, F x y * finiteIndicator (cyclicInterval a L)
      (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y)‖) :
    ∃ χ : AddChar (ZMod (3 * N)) ℂ, ρ ^ 2 / 48 ≤
      ‖𝔼 x, 𝔼 y, F x y * star (χ (tripleCyclicEmbed x)) * star (χ (tripleCyclicEmbed y))‖ := by
  let δ := ρ / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨v, c, _, herr, hmass, hsum⟩ := exists_cyclic_interval_fourier_smoothing a L hδ hδ1
  let D (x y : ZMod N) := tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y
  let I := finiteIndicator (cyclicInterval a L)
  have herror : ‖𝔼 x, 𝔼 y, F x y * (I (D x y) - v (D x y))‖ ≤ 6 * δ := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    calc
      _ ≤ 𝔼 x, 𝔼 y, ‖I (D x y) - v (D x y)‖ := by
        apply Finset.expect_le_expect
        intro x _
        apply (RCLike.norm_expect_le (K := ℂ)).trans
        apply Finset.expect_le_expect
        intro y _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hF x y)
      _ ≤ 3 * (𝔼 t, ‖I t - v t‖) :=
        tripleCyclicEmbed_pair_expect_le z (fun t => ‖I t - v t‖) (fun _ => norm_nonneg _)
      _ ≤ 6 * δ := by linarith
  have hdiff : ‖(𝔼 x, 𝔼 y, F x y * I (D x y)) - (𝔼 x, 𝔼 y, F x y * v (D x y))‖ ≤ 6 * δ := by
    simpa only [mul_sub, Finset.expect_sub_distrib] using herror
  have htriangle : ‖𝔼 x, 𝔼 y, F x y * I (D x y)‖ ≤
      ‖𝔼 x, 𝔼 y, F x y * v (D x y)‖ +
        ‖(𝔼 x, 𝔼 y, F x y * I (D x y)) - (𝔼 x, 𝔼 y, F x y * v (D x y))‖ := by
    simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub
      (𝔼 x, 𝔼 y, F x y * v (D x y)) (𝔼 x, 𝔼 y, F x y * I (D x y))
  have hsmoothed : ρ / 2 ≤ ‖𝔼 x, 𝔼 y, F x y * v (D x y)‖ := by
    change ρ ≤ ‖𝔼 x, 𝔼 y, F x y * I (D x y)‖ at hcorr
    dsimp [δ] at hdiff
    linarith
  have heq : (𝔼 x, 𝔼 y, F x y * v (D x y)) =
      ∑ χ, c χ * (𝔼 x, 𝔼 y, F x y * χ (D x y)) := by
    calc
      _ = 𝔼 x, 𝔼 y, ∑ χ, c χ * (F x y * χ (D x y)) := by
        apply Finset.expect_congr rfl
        intro x _
        apply Finset.expect_congr rfl
        intro y _
        rw [hsum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  obtain ⟨χ, hχ⟩ := exists_large_weighted_term c
    (fun χ => 𝔼 x, 𝔼 y, F x y * χ (D x y)) (by positivity : 0 < ρ / 2)
    (by positivity : 0 < 2 / δ) hmass (by rwa [← heq])
  have hthreshold : (ρ / 2) / (2 / δ) = ρ ^ 2 / 48 := by
    dsimp [δ]
    field_simp
    ring
  rw [hthreshold] at hχ
  have hfactor : (𝔼 x, 𝔼 y, F x y * χ (D x y)) =
      χ (tripleCyclicEmbed z) *
        (𝔼 x, 𝔼 y, F x y * star (χ (tripleCyclicEmbed x)) * star (χ (tripleCyclicEmbed y))) := by
    simp_rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    simp only [D, addChar_sub_star]
    ring
  rw [hfactor, norm_mul, AddChar.norm_apply, one_mul] at hχ
  exact ⟨χ, hχ⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def tripleCarryStart (N : ℕ) : Fin 3 → ℕ := ![0, 2 * N, N]

def tripleCarryInterval (N : ℕ) (k : Fin 3) : Finset (ZMod (3 * N)) :=
  cyclicInterval (tripleCarryStart N k : ZMod (3 * N)) N

theorem mem_tripleCarryInterval {N : ℕ} [NeZero N] (k : Fin 3) (v : ZMod (3 * N)) :
    v ∈ tripleCarryInterval N k ↔
      tripleCarryStart N k ≤ v.val ∧ v.val < tripleCarryStart N k + N := by
  have hend : tripleCarryStart N k + N ≤ 3 * N := by
    fin_cases k <;> simp [tripleCarryStart] <;> omega
  simpa only [tripleCarryInterval, Nat.add_sub_cancel_left] using
    mem_cyclicInterval_representatives (tripleCarryStart N k) (tripleCarryStart N k + N)
      (by omega) hend v

theorem sum_tripleCarry_indicator {N : ℕ} [NeZero N] (v : ZMod (3 * N)) :
    (∑ k : Fin 3, finiteIndicator (tripleCarryInterval N k) v) = 1 := by
  have hv := v.val_lt
  have hN := NeZero.pos N
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [finiteIndicator, mem_tripleCarryInterval]
  change (if 0 ≤ v.val ∧ v.val < 0 + N then (1 : ℂ) else 0) +
    ((if 2 * N ≤ v.val ∧ v.val < 2 * N + N then 1 else 0) +
      (if N ≤ v.val ∧ v.val < N + N then 1 else 0)) = 1
  simp only [Nat.zero_le, true_and, zero_add]
  by_cases h0 : v.val < N
  · have h1 : ¬(2 * N ≤ v.val ∧ v.val < 2 * N + N) := by omega
    have h2 : ¬(N ≤ v.val ∧ v.val < N + N) := by omega
    simp [h0, h1, h2]
  · by_cases h1 : v.val < 2 * N
    · have h2 : N ≤ v.val ∧ v.val < N + N := by omega
      have h3 : ¬(2 * N ≤ v.val ∧ v.val < 2 * N + N) := by omega
      simp [h0, h2, h3]
    · have h2 : 2 * N ≤ v.val ∧ v.val < 2 * N + N := by omega
      have h3 : ¬(N ≤ v.val ∧ v.val < N + N) := by omega
      simp [h0, h2, h3]

theorem triple_difference_val {N : ℕ} [NeZero N] (z x y : ZMod N) :
    ((tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val : ℤ) =
      if 0 ≤ (z.val : ℤ) - x.val - y.val then (z.val : ℤ) - x.val - y.val
      else (z.val : ℤ) - x.val - y.val + 3 * N := by
  let t : ℤ := (z.val : ℤ) - x.val - y.val
  have hN := NeZero.pos N
  have hz := z.val_lt
  have hx := x.val_lt
  have hy := y.val_lt
  have hlo : -(2 * (N : ℤ)) < t := by dsimp [t]; omega
  have hhi : t < (N : ℤ) := by dsimp [t]; omega
  have hcast : (t : ZMod (3 * N)) =
      tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y := by
    simp [t, tripleCyclicEmbed]
  rw [← hcast, ZMod.val_intCast]
  change t % (3 * (N : ℤ)) = if 0 ≤ t then t else t + 3 * N
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, Int.emod_eq_of_lt ht (by omega)]
  · rw [ite_eq_right ht]
    calc
      t % (3 * (N : ℤ)) = (t + 3 * N) % (3 * (N : ℤ)) := by simp
      _ = t + 3 * N := Int.emod_eq_of_lt (by omega) (by omega)

theorem tripleCarry_representative {N : ℕ} [NeZero N] (z x y : ZMod N) (k : Fin 3)
    (hk : tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y ∈ tripleCarryInterval N k) :
    ((z - x - y).val : ℤ) = (z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val := by
  let t : ℤ := (z.val : ℤ) - x.val - y.val
  have hN := NeZero.pos N
  have hz := z.val_lt
  have hx := x.val_lt
  have hy := y.val_lt
  have hm := triple_difference_val z x y
  have hk' := (mem_tripleCarryInterval k _).mp hk
  have hvalid : 0 ≤ t + (k.val : ℤ) * N ∧ t + (k.val : ℤ) * N < N := by
    change ((tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val : ℤ) =
      (if 0 ≤ t then t else t + 3 * N) at hm
    fin_cases k
    · change 0 ≤ (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val ∧
        (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val < 0 + N at hk'
      change 0 ≤ t + 0 * (N : ℤ) ∧ t + 0 * (N : ℤ) < N
      split_ifs at hm <;> dsimp [t] at * <;> omega
    · change 2 * N ≤ (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val ∧
        (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val < 2 * N + N at hk'
      change 0 ≤ t + 1 * (N : ℤ) ∧ t + 1 * (N : ℤ) < N
      split_ifs at hm <;> dsimp [t] at * <;> omega
    · change N ≤ (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val ∧
        (tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y).val < N + N at hk'
      change 0 ≤ t + 2 * (N : ℤ) ∧ t + 2 * (N : ℤ) < N
      split_ifs at hm <;> dsimp [t] at * <;> omega
  have hcast : ((t + (k.val : ℤ) * N : ℤ) : ZMod N) = z - x - y := by
    simp [t]
  have hv := congrArg (fun v : ZMod N => (v.val : ℤ)) hcast
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hvalid.1 hvalid.2] at hv
  rw [← hv]
  dsimp [t]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_unwrapped_family_reflected_correlation
    {T : Type*} [Fintype T] [Nonempty T] {N : ℕ} [NeZero N] {p : ℝ}
    (hp : 0 ≤ p) (R S : T → ℤ → ℤ → ℂ)
    (hR : ∀ t x n, ‖R t x n‖ ≤ 1) (hS : ∀ t y n, ‖S t y n‖ ≤ 1)
    (z : ZMod N) (b : T → ZMod N → ℂ) (hb : ∀ t x, ‖b t x‖ ≤ 1)
    (hcorr : Real.exp (-p) ≤ ‖𝔼 t, 𝔼 x : ZMod N, 𝔼 y : ZMod N,
      R t x.val (z - x - y).val * star (S t y.val (z - x - y).val) * b t x * star (b t y)‖) :
    ∃ (k : Fin 3) (A B : T → ℤ → ℂ),
      (∀ t n, ‖A t n‖ ≤ 1) ∧ (∀ t n, ‖B t n‖ ≤ 1) ∧
      Real.exp (-(2 * p + 10)) ≤ ‖𝔼 t, 𝔼 x : ZMod N, 𝔼 y : ZMod N,
        R t x.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val) *
          star (S t y.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val)) *
            A t x.val * B t y.val‖ := by
  let F (k : Fin 3) (x y : ZMod N) := 𝔼 t,
    R t x.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val) *
      star (S t y.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val)) * b t x * star (b t y)
  let G (t : T) (x y : ZMod N) :=
    R t x.val (z - x - y).val * star (S t y.val (z - x - y).val) * b t x * star (b t y)
  let D (x y : ZMod N) := tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y
  have hcomm (H : T → ZMod N → ZMod N → ℂ) :
      (𝔼 x, 𝔼 y, 𝔼 t, H t x y) = 𝔼 t, 𝔼 x, 𝔼 y, H t x y := by
    calc
      _ = 𝔼 x, 𝔼 t, 𝔼 y, H t x y := by
        apply Finset.expect_congr rfl
        intro x _
        exact Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  have hF (k : Fin 3) (x y : ZMod N) : ‖F k x y‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply (Finset.expect_le_expect (fun t _ => ?_)).trans_eq (Fintype.expect_const (1 : ℝ))
    simp only [norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb t y)
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb t x)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR t _ _)).trans (hS t _ _)
  have hterm (k : Fin 3) (x y : ZMod N) :
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y) =
        (𝔼 t, G t x y) * finiteIndicator (tripleCarryInterval N k) (D x y) := by
    by_cases hk : D x y ∈ tripleCarryInterval N k
    · have hr := tripleCarry_representative z x y k hk
      simp only [finiteIndicator, ite_eq_left hk, mul_one, F, G, hr]
    · simp only [finiteIndicator, ite_eq_right hk, mul_zero]
  have hpoint (x y : ZMod N) :
      (∑ k : Fin 3, F k x y * finiteIndicator (tripleCarryInterval N k) (D x y)) = 𝔼 t, G t x y := by
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_tripleCarry_indicator, mul_one]
  have hsum : (∑ k : Fin 3, 𝔼 x : ZMod N, 𝔼 y : ZMod N,
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y)) = 𝔼 t, 𝔼 x, 𝔼 y, G t x y := by
    rw [← hcomm G, ← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl (fun y _ => hpoint x y)
  obtain ⟨k, hk⟩ := exists_large_weighted_term (fun _ : Fin 3 => (1 : ℂ))
    (fun k => 𝔼 x : ZMod N, 𝔼 y : ZMod N,
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y))
    (Real.exp_pos (-p)) (by norm_num : (0 : ℝ) < 3) (by norm_num)
    (by simpa only [one_mul, hsum, G] using hcorr)
  have hρ1 : Real.exp (-p) / 3 ≤ 1 := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    linarith only [he]
  obtain ⟨χ, hχ⟩ := exists_remove_triple_interval z (tripleCarryStart N k) N (F k) (hF k)
    (by positivity : 0 < Real.exp (-p) / 3) hρ1 hk
  let A (t : T) (n : ℤ) := b t (n : ZMod N) * star (χ (n : ZMod (3 * N)))
  let B (t : T) (n : ℤ) := star (b t (n : ZMod N)) * star (χ (n : ZMod (3 * N)))
  have hAe (t : T) (x : ZMod N) : A t (x.val : ℤ) = b t x * star (χ (tripleCyclicEmbed x)) := by
    simp [A, tripleCyclicEmbed]
  have hBe (t : T) (y : ZMod N) : B t (y.val : ℤ) = star (b t y) * star (χ (tripleCyclicEmbed y)) := by
    simp [B, tripleCyclicEmbed]
  have hfinal : (𝔼 x, 𝔼 y, F k x y * star (χ (tripleCyclicEmbed x)) * star (χ (tripleCyclicEmbed y))) =
      𝔼 t, 𝔼 x : ZMod N, 𝔼 y : ZMod N,
        R t x.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val) *
          star (S t y.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val)) * A t x.val * B t y.val := by
    simp_rw [F, Finset.expect_mul, hcomm]
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    rw [hAe, hBe]
    ring
  have htwo : Real.exp (-p) ^ 2 = Real.exp (-(2 * p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hthreshold : (Real.exp (-p) / 3) ^ 2 / 48 = Real.exp (-(2 * p)) / 432 := by
    rw [div_pow, htwo]
    ring
  have h432 : (432 : ℝ) ≤ Real.exp 10 :=
    (by norm_num : (432 : ℝ) ≤ 2 ^ 10).trans (two_pow_le_exp_of_le 10 le_rfl)
  have hsmall : Real.exp (-(2 * p + 10)) ≤ (Real.exp (-p) / 3) ^ 2 / 48 := by
    rw [hthreshold]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 432)).mpr
    calc
      _ ≤ Real.exp (-(2 * p + 10)) * Real.exp 10 :=
        mul_le_mul_of_nonneg_left h432 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨k, A, B, ?_, ?_, ?_⟩
  · intro t n
    simpa only [A, norm_mul, norm_star, AddChar.norm_apply, mul_one] using hb t (n : ZMod N)
  · intro t n
    simpa only [B, norm_mul, norm_star, AddChar.norm_apply, mul_one] using hb t (n : ZMod N)
  · rw [hfinal] at hχ
    exact hsmall.trans hχ

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_unwrapped_reflected_correlation {N : ℕ} [NeZero N] {p : ℝ}
    (hp : 0 ≤ p) (R S : ℤ → ℤ → ℂ)
    (hR : ∀ x n, ‖R x n‖ ≤ 1) (hS : ∀ y n, ‖S y n‖ ≤ 1)
    (z : ZMod N) (b : ZMod N → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hcorr : Real.exp (-p) ≤ ‖𝔼 x : ZMod N, 𝔼 y : ZMod N,
      R x.val (z - x - y).val * star (S y.val (z - x - y).val) * b x * star (b y)‖) :
    ∃ (k : Fin 3) (A B : ℤ → ℂ), (∀ n, ‖A n‖ ≤ 1) ∧ (∀ n, ‖B n‖ ≤ 1) ∧
      Real.exp (-(2 * p + 10)) ≤ ‖𝔼 x : ZMod N, 𝔼 y : ZMod N,
        R x.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val) *
          star (S y.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val)) * A x.val * B y.val‖ := by
  let F (k : Fin 3) (x y : ZMod N) :=
    R x.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val) *
      star (S y.val ((z.val : ℤ) + (k.val : ℤ) * N - x.val - y.val)) * b x * star (b y)
  let G (x y : ZMod N) := R x.val (z - x - y).val * star (S y.val (z - x - y).val) * b x * star (b y)
  let D (x y : ZMod N) := tripleCyclicEmbed z - tripleCyclicEmbed x - tripleCyclicEmbed y
  have hF (k : Fin 3) (x y : ZMod N) : ‖F k x y‖ ≤ 1 := by
    simp only [F, norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb y)
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb x)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _ _)).trans (hS _ _)
  have hterm (k : Fin 3) (x y : ZMod N) :
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y) =
        G x y * finiteIndicator (tripleCarryInterval N k) (D x y) := by
    by_cases hk : D x y ∈ tripleCarryInterval N k
    · have hr := tripleCarry_representative z x y k hk
      simp only [finiteIndicator, ite_eq_left hk, mul_one, F, G, hr]
    · simp only [finiteIndicator, ite_eq_right hk, mul_zero]
  have hpoint (x y : ZMod N) :
      (∑ k : Fin 3, F k x y * finiteIndicator (tripleCarryInterval N k) (D x y)) = G x y := by
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_tripleCarry_indicator, mul_one]
  have hsum : (∑ k : Fin 3, 𝔼 x : ZMod N, 𝔼 y : ZMod N,
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y)) = 𝔼 x, 𝔼 y, G x y := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl (fun y _ => hpoint x y)
  obtain ⟨k, hk⟩ := exists_large_weighted_term (fun _ : Fin 3 => (1 : ℂ))
    (fun k => 𝔼 x : ZMod N, 𝔼 y : ZMod N,
      F k x y * finiteIndicator (tripleCarryInterval N k) (D x y))
    (Real.exp_pos (-p)) (by norm_num : (0 : ℝ) < 3) (by norm_num)
    (by simpa only [one_mul, hsum, G] using hcorr)
  have hρ1 : Real.exp (-p) / 3 ≤ 1 := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    linarith
  obtain ⟨χ, hχ⟩ := exists_remove_triple_interval z (tripleCarryStart N k) N (F k) (hF k)
    (by positivity : 0 < Real.exp (-p) / 3) hρ1 hk
  let A (n : ℤ) := b (n : ZMod N) * star (χ (n : ZMod (3 * N)))
  let B (n : ℤ) := star (b (n : ZMod N)) * star (χ (n : ZMod (3 * N)))
  have hA (n : ℤ) : ‖A n‖ ≤ 1 := by
    simpa only [A, norm_mul, norm_star, AddChar.norm_apply, mul_one] using hb (n : ZMod N)
  have hB (n : ℤ) : ‖B n‖ ≤ 1 := by
    simpa only [B, norm_mul, norm_star, AddChar.norm_apply, mul_one] using hb (n : ZMod N)
  have hAe (x : ZMod N) : A (x.val : ℤ) = b x * star (χ (tripleCyclicEmbed x)) := by
    simp [A, tripleCyclicEmbed]
  have hBe (y : ZMod N) : B (y.val : ℤ) = star (b y) * star (χ (tripleCyclicEmbed y)) := by
    simp [B, tripleCyclicEmbed]
  have htwo : Real.exp (-p) ^ 2 = Real.exp (-(2 * p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hthreshold : (Real.exp (-p) / 3) ^ 2 / 48 = Real.exp (-(2 * p)) / 432 := by
    rw [div_pow, htwo]
    ring
  have h432 : (432 : ℝ) ≤ Real.exp 10 :=
    (by norm_num : (432 : ℝ) ≤ 2 ^ 10).trans (two_pow_le_exp_of_le 10 le_rfl)
  have hsmall : Real.exp (-(2 * p + 10)) ≤ (Real.exp (-p) / 3) ^ 2 / 48 := by
    rw [hthreshold]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 432)).mpr
    calc
      _ ≤ Real.exp (-(2 * p + 10)) * Real.exp 10 :=
        mul_le_mul_of_nonneg_left h432 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨k, A, B, hA, hB, ?_⟩
  simpa only [F, hAe, hBe, mul_assoc, mul_comm, mul_left_comm] using hsmall.trans hχ

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_cyclic_mixed_reflection (n : ℕ)
    {T : Type} [Fintype T] [Nonempty T] {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p)
    (K : T → ℤ → ℤ → (Fin n → ℤ) → ℂ) (hK : ∀ t h m u, ‖K t h m u‖ ≤ 1)
    (f : T → ZMod N → ℂ) (hf : ∀ t x, ‖f t x‖ ≤ 1)
    (A : T → Fin (n + 2) → (Fin (n + 2) → ZMod N) → ℂ)
    (hA : ∀ t i x, ‖A t i x‖ ≤ 1) (hmiss : ∀ t i, MissesBoxCoordinate (A t i) i)
    (hcorr : Real.exp (-p) ≤ ‖𝔼 t, 𝔼 u : Fin n → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
      f t (m + h + ∑ i, u i) * K t h.val m.val (fun i => (u i).val) *
        ∏ i, A t i (Fin.cons h (Fin.cons m u))‖) :
    ∃ (z : ZMod N) (k : Fin 3) (B : T → Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ),
      (∀ t i x, ‖B t i x‖ ≤ 1) ∧
      (∀ t i x y, (∀ j, j ≠ i → x j = y j) → B t i x = B t i y) ∧
      let c : ℤ := z.val + (k.val : ℤ) * N
      Real.exp (-(2 * ((2 ^ (n + 1) : ℕ) : ℝ) * p + 10)) ≤
        ‖𝔼 t, 𝔼 u : Fin n → ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
          (K t h.val (c - h.val - h'.val) (fun i => (u i).val) *
            star (K t h'.val (c - h.val - h'.val) (fun i => (u i).val))) *
              ∏ i, B t i (Fin.cons (h.val : ℤ) (Fin.cons (h'.val : ℤ) (fun j => (u j).val)))‖ := by
  let φ (x : ZMod N) : ℤ := x.val
  let Kcyc (t : T) (h m : ZMod N) (u : Fin n → ZMod N) :=
    K t (φ h) (φ m) (fun i => φ (u i))
  obtain ⟨z, b, hb, hreflect⟩ := exists_mixed_reflected_exp_correlation n Kcyc f A hf hA hmiss hcorr
  let P := ((2 ^ (n + 1) : ℕ) : ℝ) * p
  have hP : 0 ≤ P := mul_nonneg (Nat.cast_nonneg _) hp
  let R (t : T × ((Fin n → ZMod N) × (Fin n → ZMod N))) (h m : ℤ) :=
    mixedTailDifference (K t.1) (fun i => φ (t.2.1 i)) (fun i => φ (t.2.2 i)) h m
  let b' (t : T × ((Fin n → ZMod N) × (Fin n → ZMod N))) (h : ZMod N) :=
    b t.1 t.2.1 t.2.2 h
  have hR : ∀ t h m, ‖R t h m‖ ≤ 1 := fun t h m =>
    mixedTailDifference_norm (K t.1) (hK t.1) _ _ h m
  have hmap (t : T) (u v : Fin n → ZMod N) (h m : ZMod N) :
      mixedTailDifference (Kcyc t) u v h m = R (t, (u, v)) (φ h) (φ m) :=
    mixedTailDifference_map φ (K t) u v h m
  have hinput : Real.exp (-P) ≤
      ‖𝔼 t, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
        R t h.val (z - h - h').val * star (R t h'.val (z - h - h').val) *
          b' t h * star (b' t h')‖ := by
    simpa only [P, neg_mul, b', expect_prod_split, hmap, φ] using
      hreflect.trans (Complex.re_le_norm _)
  obtain ⟨k, B₀, C₀, hB₀, hC₀, hunwrapped⟩ :=
    exists_unwrapped_family_reflected_correlation hP R R hR hR z b'
      (fun t h => hb t.1 t.2.1 t.2.2 h) hinput
  let c : ℤ := z.val + (k.val : ℤ) * N
  have hψ (x : ZMod N) : ((φ x : ℤ) : ZMod N) = x := by
    simp [φ]
  have hanchorInput : Real.exp (-(2 * P + 10)) ≤
      ‖𝔼 t, 𝔼 u : Fin n → ZMod N, 𝔼 v : Fin n → ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
        mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ h) (c - φ h - φ h') *
          star (mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ h')
            (c - φ h - φ h')) * B₀ (t, (u, v)) (φ h) * C₀ (t, (u, v)) (φ h')‖ := by
    simpa only [R, c, φ, expect_prod_split] using hunwrapped
  obtain ⟨B, hB, hBind, hfinal⟩ := exists_anchored_reflected_family φ
    (fun x : ℤ => (x : ZMod N)) hψ K hK c
    (fun t u v h => B₀ (t, (u, v)) h) (fun t u v h => C₀ (t, (u, v)) h)
    (fun t u v h => hB₀ (t, (u, v)) h) (fun t u v h => hC₀ (t, (u, v)) h) hanchorInput
  refine ⟨z, k, B, hB, hBind, ?_⟩
  simpa only [P, mul_assoc, c, φ] using hfinal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.QuadraticLocalFrequency
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

variable {ι κ D V : Type} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℝ V]

noncomputable def affineBasisCoefficient
    (B : Basis ι ℝ (κ → ℝ)) (β : κ → D → V) (i : ι) (d : D) : V :=
  ∑ j, B i j • β j d

noncomputable def affineBasisConstant
    (B : Basis ι ℝ (κ → ℝ)) (α : D → V) (β : κ → D → V) (c : ι → ℝ) (d : D) : V :=
  α d + ∑ i, c i • affineBasisCoefficient B β i d

theorem affine_basis_coordinate_sum
    (B : Basis ι ℝ (κ → ℝ)) (β : κ → D → V) (v : ι → ℝ) (d : D) :
    (∑ j, B.equivFun.symm v j • β j d) = ∑ i, v i • affineBasisCoefficient B β i d := by
  classical
  rw [Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, affineBasisCoefficient,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem affine_basis_change
    (B : Basis ι ℝ (κ → ℝ)) (α : D → V) (β : κ → D → V)
    (c u : ι → ℝ) (d : D) :
    α d + ∑ j, B.equivFun.symm (c + u) j • β j d =
      affineBasisConstant B α β c d + ∑ i, u i • affineBasisCoefficient B β i d := by
  rw [affine_basis_coordinate_sum]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, affineBasisConstant, add_assoc]

omit [Fintype ι] in
theorem affineBasisCoefficient_mem
    (B : Basis ι ℝ (κ → ℝ)) (β : κ → D → V) (U : D → Submodule ℝ V)
    (hβ : ∀ j d, β j d ∈ U d) (i : ι) (d : D) :
    affineBasisCoefficient B β i d ∈ U d :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hβ j d))

theorem affineBasisConstant_mem
    (B : Basis ι ℝ (κ → ℝ)) (α : D → V) (β : κ → D → V) (c : ι → ℝ)
    (U : D → Submodule ℝ V) (hα : ∀ d, α d ∈ U d) (hβ : ∀ j d, β j d ∈ U d) (d : D) :
    affineBasisConstant B α β c d ∈ U d :=
  Submodule.add_mem _ (hα d) (Submodule.sum_mem _
    (fun i _ => Submodule.smul_mem _ _ (affineBasisCoefficient_mem B β U hβ i d)))

theorem positiveUnivariate_affine_basis_change [Module ℚ V]
    {s : ℕ} (B : Basis ι ℝ (κ → ℝ)) (α : Fin s → V) (β : κ → Fin s → V)
    (c u : ι → ℝ) (Γ : VectorPolynomial Unit ℚ V) :
    Γ + positiveUnivariate (fun d => α d + ∑ j, B.equivFun.symm (c + u) j • β j d) =
      Γ + positiveUnivariate (fun d => affineBasisConstant B α β c d +
        ∑ i, u i • affineBasisCoefficient B β i d) := by
  congr 2
  funext d
  exact affine_basis_change B α β c u d

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem exists_local_affine_scalar_chart
    {r N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p)
    (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (hdense : Real.exp (-p) * N ≤ (J.card : ℝ)) (x : ZMod N → Fin r → ℤ)
    (hx : ∀ h ∈ J, ∀ i, |x h i| ≤ (R i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (x h)) (a : ℝ) (b : Fin r → ℝ) :
    ∃ K ⊆ J, K.Nonempty ∧ Real.exp (-((p + 4) ^ 7)) * N ≤ (K.card : ℝ) ∧
      ∃ (t c : Fin r → ℝ) (a' : ℝ) (b' : Fin r → ℝ),
        (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        (∀ i, |c i| ≤ properCyclicCoordinateBound r (Real.exp (-p)) + 1 / 16) ∧
        ∀ h ∈ K, (∀ i, |affineCyclicTorusLocalLift t c h₀ h i| ≤ 1 / 16) ∧
          a + ∑ i, (x h i : ℝ) * b i =
            a' + ∑ i, affineCyclicTorusLocalLift t c h₀ h i * b' i := by
  obtain ⟨basis, _, t, ht, hperiod, K, hKJ, hK, hcard, c, hc, hdata⟩ :=
    exists_localized_cyclic_torus_chart η R hinj h₀ J hJ (Real.exp (-p))
      (Real.exp_pos _) hdense x hx hrep 8 (by norm_num)
  let B := basis.ofZLatticeBasis ℝ (cyclicIntegerKernel η)
  let a' := affineBasisConstant B (fun _ : Unit => a) (fun i _ => b i) c ()
  let b' (i : Fin r) := affineBasisCoefficient B (fun j (_ : Unit) => b j) i ()
  refine ⟨K, hKJ, hK, local_cyclic_torus_density hp hr J K hdense hcard,
    t, c, a', b', ht, hperiod, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, div_div, show (2 : ℝ) * 8 = 16 by norm_num] using hc
  · intro h hh
    obtain ⟨_, hsmall, hcoord⟩ := hdata h hh
    refine ⟨by norm_num at hsmall ⊢; exact hsmall, ?_⟩
    change a + ∑ i, integerVectorRealMap (x h) i * b i = _
    rw [hcoord]
    exact affine_basis_change B (fun _ : Unit => a) (fun i _ => b i) c
      (affineCyclicTorusLocalLift t c h₀ h) ()

theorem exists_quadratic_local_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (h₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧
          (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
          (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
          (∀ i, |c i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∀ h ∈ H, (∀ i, |affineCyclicTorusLocalLift t c h₀ h i| ≤ 1 / 16) ∧
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (CircleFourier.character
                  (((n.val : ℝ) * (a + ∑ i, affineCyclicTorusLocalLift t c h₀ h i * b i) : ℝ) :
                    CircleFourier.Circle))‖ := by
  obtain ⟨A, _, hfrequencies⟩ := exists_quadratic_affine_frequency_coordinates_budget
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + 4) ^ 7 + (P + 4) ^ 5 + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  classical
  obtain ⟨J, hJ, hdense, r, R, η, ξ, h₀, ξ₀, hrank, hproper, hselected⟩ :=
    hfrequencies hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : q + (q + 4) ^ 7 + (q + 4) ^ 5 + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have h₇ : 0 ≤ (q + 4) ^ 7 := by positivity
    have h₅ : 0 ≤ (q + 4) ^ 5 := by positivity
    linarith
  have hchartC : (q + 4) ^ 7 ≤ (p + C) ^ C := by
    have h₅ : 0 ≤ (q + 4) ^ 5 := by positivity
    linarith
  have hcenterC : (q + 4) ^ 5 + 2 ≤ (p + C) ^ C := by
    have h₇ : 0 ≤ (q + 4) ^ 7 := by positivity
    linarith
  choose x hx hrep hlarge using fun h : {h // h ∈ J} => hselected h.val h.property
  let x' (h : ZMod N) : Fin r → ℤ := if hh : h ∈ J then x ⟨h, hh⟩ else 0
  have hx' (h : ZMod N) (hh : h ∈ J) : ∀ i, |x' h i| ≤ (R i : ℤ) := by
    simpa only [x', dite_eq_left hh] using hx ⟨h, hh⟩
  have hrep' (h : ZMod N) (hh : h ∈ J) : h = h₀ + η (x' h) := by
    simpa only [x', dite_eq_left hh] using hrep ⟨h, hh⟩
  have hlarge' (h : ZMod N) (hh : h ∈ J) : Real.exp (-q) ≤
      ‖finiteFourierCoeff (multiplicativeDerivative f h) (AddChar.zmodAddEquiv (ξ₀ + ξ (x' h)))‖ := by
    simpa only [x', dite_eq_left hh] using hlarge ⟨h, hh⟩
  have hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)} := by
    simpa only [Set.InjOn, Finset.mem_coe, mem_centeredIntegerBox, Set.mem_ofPred_eq] using hproper
  obtain ⟨a, b, hphase⟩ := exists_affine_cyclic_character_phase ξ ξ₀
  obtain ⟨K, hKJ, hK, hKsize, t, c, a', b', ht, hperiod, hc, hlocal⟩ :=
    exists_local_affine_scalar_chart hq hrank η R hinj h₀ J hJ hdense x' hx' hrep' a b
  refine ⟨K, hK, ?_, r, t, c, b', a', h₀, hrank.trans hqC, ht, hperiod, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hchartC))
      (Nat.cast_nonneg _)).trans hKsize
  · intro i
    have hcoord := properCyclicCoordinateBound_le_exp hq hrank
    have hE : 1 ≤ Real.exp ((q + 4) ^ 5) := Real.one_le_exp (by positivity)
    calc
      |c i| ≤ properCyclicCoordinateBound r (Real.exp (-q)) + 1 / 16 := hc i
      _ ≤ 2 * Real.exp ((q + 4) ^ 5) := by linarith
      _ ≤ Real.exp 2 * Real.exp ((q + 4) ^ 5) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp ((q + 4) ^ 5 + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hcenterC
  · intro h hh
    obtain ⟨hsmall, heq⟩ := hlocal h hh
    refine ⟨hsmall, ?_⟩
    have heval (n : ZMod N) : CircleFourier.character
        (((n.val : ℝ) * (a' + ∑ i, affineCyclicTorusLocalLift t c h₀ h i * b' i) : ℝ) :
          CircleFourier.Circle) = AddChar.zmodAddEquiv (ξ₀ + ξ (x' h)) n := by
      rw [← heq]
      exact hphase (x' h) n
    simp only [heval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hlarge' h (hKJ hh))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeProductVerticalization
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_common_vertical_correlators :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      (T : G → D.Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h ∈ H, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).normBound ≤ 1) →
      (∀ h k, (T h).observable = (T k).observable) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖weight h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖) →
      ∃ (H' : Finset G) (S : G → D.Niltest (fun _ : Unit => 1)) (eta : L →ₗ[ℚ] ℚ),
        H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        (∀ i, rationalLogHeight (eta (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ h, (S h).orbit = (T h).orbit ∧ (S h).normBound ≤ 1 ∧
          (S h).ComplexityLE ((p + C) ^ C)) ∧
        (∀ h k, (S h).observable = (S k).observable) ∧
        (∀ h z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          (S h).observable (z • x) =
            character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * (S h).observable x) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional eta z.coord = n) ∧
        ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 x, weight h x * star ((S h).evalCyclic N (fun _ => x))‖ := by
  classical
  obtain ⟨a, _, hverticalBudget⟩ := exists_verticalDecompositionBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 1 + (X + 1 + Polynomial.C a) ^ a + 2)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ s d D T H hH p hp hT hcap hsame N _ weight hweight hcorr
  obtain ⟨h₀, hh₀⟩ := hH
  let q := (p + 1 + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : p + 1 + q + 2 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p + 1 ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hVq : verticalDecompositionBudget (p + 1) ≤ q := hverticalBudget (p + 1) (by linarith)
  have hrho : 0 < Real.exp (-p) / 2 := by positivity
  have hrhoinv : (Real.exp (-p) / 2)⁻¹ ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp p := by rw [inv_div, Real.exp_neg]; field_simp
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨J, inst, eta, V, hcard, hheight, hV, hvert, hint, happ, _⟩ :=
    (T h₀).exists_vertical_decomposition_preserving_bounds (by linarith : 0 ≤ p + 1)
      ((hT h₀ hh₀).mono (by linarith : p ≤ p + 1)) hrho hrhoinv
  let := inst
  have hcardq : (Fintype.card J : ℝ) ≤ Real.exp q := hcard.trans (Real.exp_le_exp.mpr hVq)
  let U (h : G) (j : J) : D.Niltest (fun _ : Unit => 1) := { V j with orbit := (T h).orbit }
  have hchoose (h : {h // h ∈ H}) : ∃ j : J,
      Real.exp (-p) / (2 * Real.exp q) ≤
        ‖𝔼 x, weight h.val x * star ((U h.val j).evalCyclic N (fun _ => x))‖ := by
    apply exists_correlating_summand Finset.univ_nonempty (weight h.val)
      (fun x => (T h.val).evalCyclic N (fun _ => x))
      (fun j x => (U h.val j).evalCyclic N (fun _ => x))
      (Real.exp_pos (-p)) (Real.exp_pos q) hcardq
      (fun x _ => hweight h.val h.property x) _ (hcorr h.val h.property)
    intro x _
    change ‖(∑ j, (V j).observable (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ => 1)
        (fun _ => (x.val : ℤ)) (T h.val).orbit))) -
      (T h.val).observable (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fun _ => 1)
          (fun _ => (x.val : ℤ)) (T h.val).orbit))‖ ≤ _
    rw [hsame h.val h₀]
    exact happ _
  choose choice hchoice using hchoose
  let code : G → J := fun h => if hh : h ∈ H then choice ⟨h, hh⟩ else choice ⟨h₀, hh₀⟩
  obtain ⟨j, _, H', hsub, hnonempty, hconstant, hdense⟩ :=
    exists_exponential_constant_fiber H ⟨h₀, hh₀⟩ code Set.univ (Set.toFinite _)
      (fun _ _ => Set.mem_univ _) (by simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hcardq)
  have hselected (h : G) (hh : h ∈ H') : Real.exp (-p) / (2 * Real.exp q) ≤
      ‖𝔼 x, weight h x * star ((U h j).evalCyclic N (fun _ => x))‖ := by
    have hcode : choice ⟨h, hsub hh⟩ = j := by
      simpa only [code, dite_eq_left (hsub hh)] using hconstant h hh
    simpa only [hcode] using hchoice ⟨h, hsub hh⟩
  have hne : ∃ x, (V j).observable x ≠ 0 := by
    by_contra! hz
    obtain ⟨h, hh⟩ := hnonempty
    have hc := hselected h hh
    have hzero (x : ZMod N) : (U h j).evalCyclic N (fun _ => x) = 0 := hz _
    simp only [hzero, star_zero, mul_zero, Finset.expect_const_zero, norm_zero] at hc
    exact (not_le_of_gt (by positivity : 0 < Real.exp (-p) / (2 * Real.exp q))) hc
  refine ⟨H', fun h => U h j, eta j, hsub, hnonempty, ?_, ?_, ?_, fun _ _ => rfl,
    fun _ z hz x => hvert j z hz x, hint j hne, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro i
    exact (hheight j i).trans (hVq.trans hqC)
  · intro h
    refine ⟨rfl, ?_, ?_⟩
    · change (V j).normBound ≤ 1
      rw [(hV j).2.2.1]
      exact hcap h₀ hh₀
    · exact (hV j).1.mono hpC
  · intro h hh
    apply le_trans _ (hselected h hh)
    calc
      _ ≤ Real.exp (-(p + q) - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-(p + q)) / 2 := exp_sub_one_le_half_exp _
      _ = Real.exp (-p) / (2 * Real.exp q) := by
        rw [show -(p + q) = -p - q by ring, Real.exp_sub]
        ring

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

theorem exists_common_unit_vertical_correlators (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      (T : G → D.Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h ∈ H, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).normBound ≤ 1) →
      (∀ h k, (T h).observable = (T k).observable) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖weight h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖) →
      ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∃ n : ℕ, 0 < n ∧ (n + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ V : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
              (Fin (n + 1)) ((p + C) ^ C),
            ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 x, weight h x * star (V.observable 0 (QuotientGroup.mk
                (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                  (fun _ => (x.val : ℤ)) (T h).orbit)))‖ := by
  obtain ⟨a, _, hvertical⟩ := exists_common_vertical_correlators
  obtain ⟨b, _, hcomplete⟩ := exists_native_unit_vertical_completion s
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + Q + (Q + Polynomial.C b) ^ b + 2)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p hp hT hnorm hsame N _ weight hweight hcorr
  let q := (p + a) ^ a
  let q₂ := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have htotal : p + q + q₂ + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, q₂, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hq₂C : q₂ ≤ (p + C) ^ C := by linarith
  obtain ⟨H', S, eta, hsub, hH', hdense, hheight, hS, hSsame, hvert, hint, hScorr⟩ :=
    hvertical D T H hH hp hT hnorm hsame weight hweight hcorr
  obtain ⟨h₀, hh₀⟩ := hH'
  have hmean : Real.exp (-q) ≤ 𝔼 x, ‖(S h₀).evalCyclic N (fun _ => x)‖ := by
    apply (hScorr h₀ hh₀).trans
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x _
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (hweight h₀ (hsub hh₀) x)
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  let y : D.Space := QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
    (fun _ => (x₀.val : ℤ)) (S h₀).orbit)
  obtain ⟨n, hn, hnq, K, hK, v, hv0, hvunit, hvnorm, hvLip, hvvertical⟩ :=
    hcomplete D (S h₀) hq (hS h₀).2.2 (hS h₀).2.1 eta (hvert h₀) y hx₀
  let V : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
      (Fin (n + 1)) ((p + C) ^ C) := {
    observable := v
    unit := hvunit
    norm := hvnorm
    lipBound := K
    lip_bound := hK.trans (Real.exp_le_exp.mpr hq₂C)
    lipschitz := hvLip
    frequency := eta
    height := fun i => (hheight i).trans hqC
    vertical := hvvertical
    integral := hint
  }
  refine ⟨H', hsub, ⟨h₀, hh₀⟩,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC)) (Nat.cast_nonneg _)).trans hdense,
    n, hn, hnq.trans (Real.exp_le_exp.mpr hq₂C), V, ?_⟩
  intro h hh
  have hvalue (x : ZMod N) : V.observable 0 (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (T h).orbit)) = (S h).evalCyclic N (fun _ => x) / 2 := by
    change v 0 _ = _
    rw [hv0, hSsame h₀ h]
    change (S h).observable _ / 2 = (S h).observable _ / 2
    rw [(hS h).1]
  have heq : (𝔼 x, weight h x * star (V.observable 0 (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (T h).orbit)))) =
      (𝔼 x, weight h x * star ((S h).evalCyclic N (fun _ => x))) / 2 := by
    simp only [hvalue, star_div₀, star_ofNat, ← mul_div_assoc, ← Finset.expect_div]
  rw [heq, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply le_trans _ (div_le_div_of_nonneg_right (hScorr h hh) (by norm_num : (0 : ℝ) ≤ 2))
  apply le_trans _ (exp_sub_one_le_half_exp (-q))
  apply Real.exp_le_exp.mpr
  linarith

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

theorem exists_native_vertical_derivative_models :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ},
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) → (B : NativeCommonDerivativeModels s N p f) →
      (∀ h, B.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0
        (B.test h).orbit = 1) →
      ∃ R : NativeCommonDerivativeModels s N ((p + C) ^ C) f,
        Nonempty (NativeVerticalDerivativeData R) := by
  obtain ⟨a, _, hvertical⟩ := RationalFilteredNilmanifold.exists_common_vertical_correlators
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro s N _ p f hp hf B hnormalized
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have hcost : p + (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hqC : (p + a) ^ a ≤ (p + C) ^ C := by linarith
  obtain ⟨H, S, eta, _, hH, hdense, hheight, hS, hsame, hvert, hint, hcorr⟩ :=
    hvertical B.model B.test B.shifts B.nonempty hp (fun h _ => B.complexity h)
      (fun h _ => B.norm h) B.common_observable (fun h x => multiplicativeDerivative f h x)
      (fun h _ x => multiplicativeDerivative_norm_le_one f hf h x) B.correlation
  have hfinaldensity : Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(p + (p + a) ^ a)) * Fintype.card (ZMod N) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost)) (Nat.cast_nonneg _)
      _ = Real.exp (-((p + a) ^ a)) * (Real.exp (-p) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((p + a) ^ a)) * B.shifts.card :=
        mul_le_mul_of_nonneg_left B.density (Real.exp_nonneg _)
      _ ≤ _ := hdense
  let R : NativeCommonDerivativeModels s N ((p + C) ^ C) f := {
    L := B.L
    dim := B.dim
    model := B.model
    geometry := B.geometry.mono B.model hpC
    shifts := H
    nonempty := hH
    density := hfinaldensity
    test := S
    norm := fun h => (hS h).2.1
    complexity := fun h => (hS h).2.2.mono hqC
    common_observable := hsame
    correlation := fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh) }
  refine ⟨R, ⟨{
    normalized := ?_
    frequency := eta
    height := fun i => (hheight i).trans hqC
    vertical := hvert
    integral := hint }⟩⟩
  intro h
  change B.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 (S h).orbit = 1
  rw [(hS h).1]
  exact hnormalized h

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_native_unit_factor_replacement (s degree : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      (T : G → D.Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h ∈ H, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).normBound ≤ 1) →
      (∀ h k, (T h).observable = (T k).observable) →
      ∀ {N : ℕ} [NeZero N] (f : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖f h x‖ ≤ 1) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation degree N p
        (fun _ : Unit => fun x => f h x * star ((T h).evalCyclic N (fun _ => x))))) →
      ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∃ n : ℕ, 0 < n ∧ (n + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ V : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
              (Fin (n + 1)) ((p + C) ^ C),
            ∀ h ∈ H', Nonempty (NativeVectorCorrelation degree N ((p + C) ^ C)
              (fun _ : Unit => fun x => f h x * star (V.observable 0 (QuotientGroup.mk
                (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                  (fun _ => (x.val : ℤ)) (T h).orbit))))) := by
  classical
  obtain ⟨a, _, hselect⟩ := exists_common_unit_vertical_correlators s
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (2 * X + 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + Q + 2)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p hp hT hnorm hsame N _ f hf hcorr
  let W (h : {h // h ∈ H}) := Classical.choice (hcorr h.val h.property)
  let weight (h : G) (x : ZMod N) : ℂ :=
    if hh : h ∈ H then
      f h x * star (((W ⟨h, hh⟩).test.expNormalize p).evalCyclic N (fun _ => x)) else 0
  have hweight (h : G) (hh : h ∈ H) (x : ZMod N) : ‖weight h x‖ ≤ 1 := by
    simp only [weight, dite_eq_left hh, norm_mul, norm_star]
    have hn : ‖((W ⟨h, hh⟩).test.expNormalize p).evalCyclic N (fun _ => x)‖ ≤ 1 := by
      apply (((W ⟨h, hh⟩).test.expNormalize p).norm_evalCyclic_le N (fun _ => x)).trans
      exact_mod_cast (W ⟨h, hh⟩).test.expNormalize_norm (W ⟨h, hh⟩).complexity
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf h hh x)).trans hn
  have hweightcorr (h : G) (hh : h ∈ H) : Real.exp (-(2 * p + 2)) ≤
      ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖ := by
    let Wh := W ⟨h, hh⟩
    have hscale (x : ZMod N) : (Wh.test.expNormalize p).evalCyclic N (fun _ => x) =
        (Real.exp (-p) : ℂ) * Wh.test.evalCyclic N (fun _ => x) := rfl
    have heq : (𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))) =
        (Real.exp (-p) : ℂ) * (𝔼 x, (f h x * star ((T h).evalCyclic N (fun _ => x))) *
          star (Wh.test.evalCyclic N (fun _ => x))) := by
      simp only [weight, dite_eq_left hh]
      change (𝔼 x, (f h x * star ((Wh.test.expNormalize p).evalCyclic N (fun _ => x))) *
        star ((T h).evalCyclic N (fun _ => x))) = _
      simp only [hscale, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      ring
    rw [heq, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))]
    calc
      _ ≤ Real.exp (-p) * Real.exp (-p) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left Wh.correlation (Real.exp_nonneg _)
  obtain ⟨H', hsub, hH', hdense, n, hn, hnq, V, hVc⟩ :=
    hselect D T H hH (by linarith : 0 ≤ 2 * p + 2)
      (fun h hh => (hT h hh).mono (by linarith : p ≤ 2 * p + 2)) hnorm hsame
      weight hweight hweightcorr
  let q := (2 * p + 2 + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : p + q + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := by linarith
  refine ⟨H', hsub, hH',
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC)) (Nat.cast_nonneg _)).trans hdense,
    n, hn, hnq.trans (Real.exp_le_exp.mpr hqC), V.mono hqC, ?_⟩
  intro h hh
  let Wh := W ⟨h, hsub hh⟩
  refine ⟨{
    L := Wh.L
    dim := Wh.dim
    model := Wh.model
    test := Wh.test.expNormalize p
    complexity := (Wh.test.expNormalize_complexity Wh.complexity).mono hpC
    coordinate := ()
    correlation := ?_
  }⟩
  have hc := (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hVc h hh)
  have hweightval (x : ZMod N) : weight h x =
      f h x * star ((Wh.test.expNormalize p).evalCyclic N (fun _ => x)) := by
    simp only [weight, dite_eq_left (hsub hh), Wh]
  change Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x,
    (f h x * star (V.observable 0 (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (T h).orbit)))) *
      star ((Wh.test.expNormalize p).evalCyclic N (fun _ => x))‖
  have heq : (𝔼 x, (f h x * star (V.observable 0 (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (T h).orbit)))) *
        star ((Wh.test.expNormalize p).evalCyclic N (fun _ => x))) =
      (𝔼 x, weight h x * star (V.observable 0 (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (x.val : ℤ)) (T h).orbit)))) := by
    simp only [hweightval]
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [heq]
  exact hc

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_native_two_factor_unit_replacement (s t degree : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
      [LieRing L₂] [LieAlgebra ℚ L₂]
      [TopologicalSpace (ℝ ⊗[ℚ] L₁)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [T2Space (ℝ ⊗[ℚ] L₁)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₂)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₂)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₂)] [T2Space (ℝ ⊗[ℚ] L₂)] {d₁ d₂ : ℕ}
      (D₁ : RationalFilteredNilmanifold L₁ s d₁) (D₂ : RationalFilteredNilmanifold L₂ t d₂)
      (T : G → D₁.Niltest (fun _ : Unit => 1)) (S : G → D₂.Niltest (fun _ : Unit => 1))
      (H : Finset G), H.Nonempty → ∀ {p : ℝ}, 0 ≤ p →
      (∀ h ∈ H, (T h).ComplexityLE p) → (∀ h ∈ H, (S h).ComplexityLE p) →
      (∀ h ∈ H, (T h).normBound ≤ 1) → (∀ h ∈ H, (S h).normBound ≤ 1) →
      (∀ h k, (T h).observable = (T k).observable) →
      (∀ h k, (S h).observable = (S k).observable) →
      ∀ {N : ℕ} [NeZero N] (f : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖f h x‖ ≤ 1) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation degree N p (fun _ : Unit => fun x =>
        f h x * star ((S h).evalCyclic N (fun _ => x)) * star ((T h).evalCyclic N (fun _ => x))))) →
      ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∃ n₁ : ℕ, 0 < n₁ ∧ (n₁ + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ V₁ : D₁.UnitVerticalObservable (D₁.filtration.realification.subgroup s)
              (Fin (n₁ + 1)) ((p + C) ^ C),
            ∃ n₂ : ℕ, 0 < n₂ ∧ (n₂ + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              ∃ V₂ : D₂.UnitVerticalObservable (D₂.filtration.realification.subgroup t)
                  (Fin (n₂ + 1)) ((p + C) ^ C),
                ∀ h ∈ H', Nonempty (NativeVectorCorrelation degree N ((p + C) ^ C)
                  (fun _ : Unit => fun x => f h x *
                    star (V₂.observable 0 (QuotientGroup.mk
                      (D₂.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (fun _ => (x.val : ℤ)) (S h).orbit))) *
                    star (V₁.observable 0 (QuotientGroup.mk
                      (D₁.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (fun _ => (x.val : ℤ)) (T h).orbit))))) := by
  obtain ⟨a, _, hfirst⟩ := exists_native_unit_factor_replacement s degree
  obtain ⟨b, _, hsecond⟩ := exists_native_unit_factor_replacement t degree
  let X : Polynomial ℕ := Polynomial.X
  let Q₁ : Polynomial ℕ := (X + Polynomial.C a) ^ a
  let P₂ : Polynomial ℕ := X + Q₁ + 2
  let Q₂ : Polynomial ℕ := (P₂ + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + Q₁ + Q₂ + 2)
  refine ⟨C, hC, ?_⟩
  intro G L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ D₁ D₂ T S H hH p hp
    hT hS hnT hnS hcT hcS N _ f hf hcorr
  have hfS (h : G) (hh : h ∈ H) (x : ZMod N) :
      ‖f h x * star ((S h).evalCyclic N (fun _ => x))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    have hn : ‖(S h).evalCyclic N (fun _ => x)‖ ≤ 1 := by
      apply ((S h).norm_evalCyclic_le N (fun _ => x)).trans
      exact_mod_cast hnS h hh
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf h hh x)).trans hn
  obtain ⟨H₁, hH₁H, hH₁, hdense₁, n₁, hn₁, hcount₁, V₁, hcorr₁⟩ :=
    hfirst D₁ T H hH hp hT hnT hcT
      (fun h x => f h x * star ((S h).evalCyclic N (fun _ => x))) hfS hcorr
  let q₁ := (p + a) ^ a
  let p₂ := p + q₁ + 2
  let q₂ := (p₂ + b) ^ b
  have hq₁ : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have hp₂ : 0 ≤ p₂ := by dsimp [p₂]; positivity
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have hpp₂ : p ≤ p₂ := by dsimp [p₂]; linarith
  have hq₁p₂ : q₁ ≤ p₂ := by dsimp [p₂]; linarith
  let f₂ (h : G) (x : ZMod N) := f h x * star (V₁.observable 0 (QuotientGroup.mk
    (D₁.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => (x.val : ℤ)) (T h).orbit)))
  have hf₂ (h : G) (hh : h ∈ H₁) (x : ZMod N) : ‖f₂ h x‖ ≤ 1 := by
    change ‖f h x * star (V₁.observable 0 _)‖ ≤ 1
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf h (hH₁H hh) x)).trans (V₁.norm 0 _)
  have hcorr₂ (h : G) (hh : h ∈ H₁) : Nonempty (NativeVectorCorrelation degree N p₂
      (fun _ : Unit => fun x => f₂ h x * star ((S h).evalCyclic N (fun _ => x)))) := by
    obtain ⟨Wh⟩ := hcorr₁ h hh
    refine ⟨(Wh.mono hq₁p₂).mapCoordinates _ id ?_⟩
    intro i x
    dsimp only [id_eq, f₂]
    ring
  obtain ⟨H₂, hH₂H₁, hH₂, hdense₂, n₂, hn₂, hcount₂, V₂, hfinal⟩ :=
    hsecond D₂ S H₁ hH₁ hp₂ (fun h hh => (hS h (hH₁H hh)).mono hpp₂)
      (fun h hh => hnS h (hH₁H hh)) hcS f₂ hf₂ hcorr₂
  have htotal : p + q₁ + q₂ + 2 ≤ (p + C) ^ C := by
    simpa [X, Q₁, P₂, Q₂, q₁, p₂, q₂, Polynomial.eval₂_pow] using hbudget p hp
  have hq₁C : q₁ ≤ (p + C) ^ C := by linarith
  have hq₂C : q₂ ≤ (p + C) ^ C := by linarith
  refine ⟨H₂, hH₂H₁.trans hH₁H, hH₂, ?_, n₁, hn₁,
    hcount₁.trans (Real.exp_le_exp.mpr hq₁C), V₁.mono hq₁C, n₂, hn₂,
    hcount₂.trans (Real.exp_le_exp.mpr hq₂C), V₂.mono hq₂C, ?_⟩
  · calc
      _ ≤ Real.exp (-(q₁ + q₂)) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = Real.exp (-q₂) * (Real.exp (-q₁) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q₂) * H₁.card := mul_le_mul_of_nonneg_left hdense₁ (Real.exp_nonneg _)
      _ ≤ _ := hdense₂
  · intro h hh
    obtain ⟨Wh⟩ := hfinal h hh
    refine ⟨(Wh.mono hq₂C).mapCoordinates _ id ?_⟩
    intro i x
    change f h x * star (V₂.observable 0 _) * star (V₁.observable 0 _) =
      f₂ h x * star (V₂.observable 0 _)
    dsimp only [f₂]
    ring

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeBoundedMultidegreeFamily.lie NativeBoundedMultidegreeFamily.algebra
  NativeBoundedMultidegreeFamily.topology NativeBoundedMultidegreeFamily.topologicalAdd
  NativeBoundedMultidegreeFamily.continuousSMul NativeBoundedMultidegreeFamily.hausdorff

theorem exists_native_mixed_of_bounded (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ H : Finset (ZMod N), H.Nonempty → Real.exp (-p) * N ≤ (H.card : ℝ) →
      ∀ (F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) I p) (i : I),
      (∀ h ∈ H, Real.exp (-p) ≤ ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (F.eval i (correlationInput (h.val : ℤ) (n.val : ℤ)))‖) →
      Nonempty (NativeMixedCorrelation s N ((p + C) ^ C) f) := by
  obtain ⟨A, _, hselect⟩ := RationalFilteredNilmanifold.exists_common_unit_vertical_correlators
    (∑ j, mixedCorrelationDegree s j)
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + Q + 2)
  refine ⟨C, hC, ?_⟩
  intro I N _ p hp f hf H hH hdense F i hcorr
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : p + q + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpR : p ≤ (p + C) ^ C := by linarith
  have hqR : q ≤ (p + C) ^ C := by linarith
  have htwo : 2 ≤ (p + C) ^ C := by linarith
  let T (h : ZMod N) := F.slice i (h.val : ℤ)
  have hweight (h x : ZMod N) : ‖multiplicativeDerivative f h x‖ ≤ 1 := by
    simp only [multiplicativeDerivative, norm_mul, norm_star]
    exact (mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hTcorr (h : ZMod N) (hh : h ∈ H) : Real.exp (-p) ≤
      ‖𝔼 x : ZMod N, multiplicativeDerivative f h x * star ((T h).evalCyclic N (fun _ => x))‖ := by
    simpa only [T, RationalFilteredNilmanifold.Niltest.evalCyclic, NativeBoundedMultidegreeFamily.slice_eval]
      using hcorr h hh
  obtain ⟨J, hJH, hJ, hJdense, n, _, hn, V, hVcorr⟩ :=
    hselect F.model T H hH hp (fun h _ => F.slice_complexity i h.val)
      (fun h _ => (F.slice_norm i h.val).le)
      (fun h k => (F.slice_observable i h.val).trans (F.slice_observable i k.val).symm)
      (multiplicativeDerivative f) (fun h _ x => hweight h x) hTcorr
  have hnR : (n + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) := hn.trans (Real.exp_le_exp.mpr hqR)
  let M := F.toNilcharacter hpR hnR (V.mono hqR)
  have hMeval (h x : ZMod N) : M.evalCyclic N (0 : Fin (n + 1)) (correlationInput h x) =
      V.observable 0 (QuotientGroup.mk (F.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (T h).orbit)) := by
    have hinput : (fun j => ((correlationInput h x j).val : ℤ)) =
        correlationInput (h.val : ℤ) (x.val : ℤ) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    change M.eval (0 : Fin (n + 1)) (fun j => ((correlationInput h x j).val : ℤ)) = _
    rw [hinput]
    change V.observable 0 (QuotientGroup.mk (F.multi.filtration.realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) (x.val : ℤ)) F.orbit)) = _
    rw [F.slice_orbit_eval i (h.val : ℤ)]
  refine ⟨{ shifts := J, nonempty := hJ, density := ?_, mixed := M, correlation := ?_ }⟩
  · simp only [ZMod.card]
    calc
      Real.exp (-((p + C) ^ C)) * N ≤ Real.exp (-(p + q)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = Real.exp (-q) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q) * H.card := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ J.card := hJdense
  · intro h hh
    apply NativeVectorCorrelation.exists_of_mean (s - 1) N (nativeMixedResidual f M h) htwo
    refine ⟨(0 : Fin (n + 1)), ?_⟩
    change Real.exp (-((p + C) ^ C)) ≤
      ‖𝔼 x : ZMod N, multiplicativeDerivative f h x *
        star (M.evalCyclic N (0 : Fin (n + 1)) (correlationInput h x))‖
    simp only [hMeval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqR)).trans (hVcorr h hh)

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeUnitRankFamily.lie NativeUnitRankFamily.algebra
  NativeUnitRankFamily.topology NativeUnitRankFamily.topologicalAdd
  NativeUnitRankFamily.continuousSMul NativeUnitRankFamily.hausdorff
  NativeBoundedMultidegreeFamily.lie NativeBoundedMultidegreeFamily.algebra
  NativeBoundedMultidegreeFamily.topology NativeBoundedMultidegreeFamily.topologicalAdd
  NativeBoundedMultidegreeFamily.continuousSMul NativeBoundedMultidegreeFamily.hausdorff

theorem NativeUnitRankFamily.withOrbit_observable
    {σ τ I : Type*} [Fintype I] {w : σ → ℕ} {s r : ℕ} {p : ℝ}
    (F : NativeUnitRankFamily w s r τ I p) (i : I) (t : τ) :
    ((F.test i).withOrbit (F.orbit t)).observable = (F.test i).observable := rfl

theorem exists_native_correlation_of_sliced_unit_products
    {I K : Type} [Fintype I] {s r N : ℕ} [NeZero N] {p q P : ℝ} {f : ZMod N → ℂ}
    (J : Finset (ZMod N))
    (F : NativeUnitRankFamily (fun _ : Unit => 1) s r {h // h ∈ J} I p)
    (M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) K p)
    (iM : K) (H : Finset {h // h ∈ J}) (hH : H.Nonempty)
    (hdense : Real.exp (-P) * N ≤ (H.card : ℝ)) (hpP : p ≤ P) (hqP : q ≤ P)
    {n₁ n₂ : ℕ} (hn₁ : (n₁ + 1 : ℝ) ≤ Real.exp q) (hn₂ : (n₂ + 1 : ℝ) ≤ Real.exp q)
    (V₁ : F.model.UnitVerticalObservable (F.model.filtration.realification.subgroup s)
      (Fin (n₁ + 1)) q)
    (V₂ : M.model.UnitVerticalObservable
      (M.model.filtration.realification.subgroup (∑ i, mixedCorrelationDegree s i)) (Fin (n₂ + 1)) q)
    (hcorr : ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N q (fun _ : Unit => fun x =>
      multiplicativeDerivative f h.val x * star (V₂.observable 0 (QuotientGroup.mk
        (M.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (x.val : ℤ)) (M.slice iM (h.val.val : ℤ)).orbit))) *
        star (V₁.observable 0 (QuotientGroup.mk
          (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
            (fun _ => (x.val : ℤ)) (F.orbit h))))))) :
    Nonempty (NativeCorrelationStructure s r N P f) := by
  apply exists_native_correlation_of_unit_products J F M H hH hdense hpP
    (hn₁.trans (Real.exp_le_exp.mpr hqP)) (hn₂.trans (Real.exp_le_exp.mpr hqP))
    (V₁.mono hqP) (V₂.mono hqP)
  intro h hh
  obtain ⟨Wh⟩ := hcorr h hh
  refine ⟨(Wh.mono hqP).mapCoordinates _ id ?_⟩
  intro i x
  change multiplicativeDerivative f h.val x * star (V₂.observable 0 (QuotientGroup.mk
    (M.multi.filtration.realification.polynomialOrbitEval
      (correlationInput (h.val.val : ℤ) (x.val : ℤ)) M.orbit))) *
      star (V₁.observable 0 (QuotientGroup.mk
        (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (x.val : ℤ)) (F.orbit h)))) =
    multiplicativeDerivative f h.val x * star (V₂.observable 0 (QuotientGroup.mk
      (M.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (M.slice iM (h.val.val : ℤ)).orbit))) *
      star (V₁.observable 0 (QuotientGroup.mk
        (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (x.val : ℤ)) (F.orbit h))))
  rw [M.slice_orbit_eval]

theorem exists_native_sliced_product_correlation
    {I K : Type} [Fintype I] {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    {J : Finset (ZMod N)}
    (F : NativeUnitRankFamily (fun _ : Unit => 1) s r {h // h ∈ J} I p)
    (M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) K p)
    (iF : I) (iM : K) (h : {h // h ∈ J})
    (hcorr : Nonempty (NativeVectorCorrelation (s - 1) N p (fun _ : Unit => fun x =>
      multiplicativeDerivative f h.val x * star (M.eval iM
        (correlationInput (h.val.val : ℤ) (x.val : ℤ))) *
        star (F.eval h iF (fun _ => (x.val : ℤ)))))) :
    Nonempty (NativeVectorCorrelation (s - 1) N p (fun _ : Unit => fun x =>
      multiplicativeDerivative f h.val x *
        star ((M.slice iM (h.val.val : ℤ)).evalCyclic N (fun _ => x)) *
        star (((F.test iF).withOrbit (F.orbit h)).evalCyclic N (fun _ => x)))) := by
  obtain ⟨Wh⟩ := hcorr
  refine ⟨Wh.mapCoordinates _ id ?_⟩
  intro i x
  change multiplicativeDerivative f h.val x *
    star ((M.slice iM (h.val.val : ℤ)).eval (fun _ => (x.val : ℤ))) *
    star (((F.test iF).withOrbit (F.orbit h)).eval (fun _ => (x.val : ℤ))) = _
  rw [M.slice_eval, F.withOrbit_eval]

theorem exists_native_fixed_product_unit_data (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I K : Type} [Fintype I] {r N : ℕ} [NeZero N]
      {p : ℝ} {f : ZMod N → ℂ} (J : Finset (ZMod N))
      (F : NativeUnitRankFamily (fun _ : Unit => 1) s r {h // h ∈ J} I p)
      (M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) K p)
      (iF : I) (iM : K) (H : Finset {h // h ∈ J}), H.Nonempty →
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N p (fun _ : Unit => fun x =>
        multiplicativeDerivative f h.val x * star (M.eval iM
          (correlationInput (h.val.val : ℤ) (x.val : ℤ))) *
          star (F.eval h iF (fun _ => (x.val : ℤ)))))) →
      ∃ H' : Finset {h // h ∈ J}, H' ⊆ H ∧ H'.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∃ n₁ : ℕ, 0 < n₁ ∧ (n₁ + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ V₁ : F.model.UnitVerticalObservable (F.model.filtration.realification.subgroup s)
              (Fin (n₁ + 1)) ((p + C) ^ C),
            ∃ n₂ : ℕ, 0 < n₂ ∧ (n₂ + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              ∃ V₂ : M.model.UnitVerticalObservable
                  (M.model.filtration.realification.subgroup (∑ i, mixedCorrelationDegree s i))
                  (Fin (n₂ + 1)) ((p + C) ^ C),
                ∀ h ∈ H', Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
                  (fun _ : Unit => fun x => multiplicativeDerivative f h.val x *
                    star (V₂.observable 0 (QuotientGroup.mk
                      (M.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (fun _ => (x.val : ℤ)) (M.slice iM (h.val.val : ℤ)).orbit))) *
                    star (V₁.observable 0 (QuotientGroup.mk
                      (F.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (fun _ => (x.val : ℤ)) ((F.test iF).withOrbit (F.orbit h)).orbit))))) := by
  obtain ⟨C, hC, hselect⟩ := exists_native_two_factor_unit_replacement s
    (∑ i, mixedCorrelationDegree s i) (s - 1)
  refine ⟨C, hC, ?_⟩
  intro I K _ r N _ p f J F M iF iM H hH hp hf hcorr
  let T (h : {h // h ∈ J}) := (F.test iF).withOrbit (F.orbit h)
  let S (h : {h // h ∈ J}) := M.slice iM (h.val.val : ℤ)
  have hmodels := by
    as_aux_lemma =>
      exact hselect (G := {h // h ∈ J}) F.model M.model
  have htests := by
    as_aux_lemma =>
      exact hmodels T S H hH hp
  have hbounded := by
    as_aux_lemma =>
      exact htests
        (fun h _ => ((F.test iF).withOrbit_complexity (F.orbit h) p).mpr (F.test_complexity iF))
        (fun h _ => M.slice_complexity iM (h.val.val : ℤ))
        (fun _ _ => (F.test_norm iF).le) (fun h _ => (M.slice_norm iM (h.val.val : ℤ)).le)
  have hcommon := by
    as_aux_lemma =>
      exact hbounded (N := N)
        (fun h k => (F.withOrbit_observable iF h).trans (F.withOrbit_observable iF k).symm)
        (fun h k => (M.slice_observable iM (h.val.val : ℤ)).trans
          (M.slice_observable iM (k.val.val : ℤ)).symm)
  have hweights := by
    as_aux_lemma =>
      exact hcommon (fun h x => multiplicativeDerivative f h.val x)
        (fun h _ x => multiplicativeDerivative_norm_le_one f hf h.val x)
  apply hweights
  intro h hh
  exact exists_native_sliced_product_correlation F M iF iM h (hcorr h hh)

theorem exists_native_fixed_product_verticalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I K : Type} [Fintype I] {r N : ℕ} [NeZero N]
      {p : ℝ} {f : ZMod N → ℂ} (J : Finset (ZMod N))
      (F : NativeUnitRankFamily (fun _ : Unit => 1) s r {h // h ∈ J} I p)
      (M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) K p)
      (iF : I) (iM : K) (H : Finset {h // h ∈ J}), H.Nonempty →
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N p (fun _ : Unit => fun x =>
        multiplicativeDerivative f h.val x * star (M.eval iM
          (correlationInput (h.val.val : ℤ) (x.val : ℤ))) *
          star (F.eval h iF (fun _ => (x.val : ℤ)))))) →
      Nonempty (NativeCorrelationStructure s r N ((p + C) ^ C) f) := by
  obtain ⟨a, _, hselect⟩ := exists_native_fixed_product_unit_data s
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + Q + 2)
  refine ⟨C, hC, ?_⟩
  intro I K _ r N _ p f J F M iF iM H hH hp hf hdense hcorr
  obtain ⟨H₁, _, hH₁, hdense₁, n₁, _, hcount₁, V₁, n₂, _, hcount₂, V₂, hunit⟩ :=
    hselect J F M iF iM H hH hp hf hcorr
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : p + q + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hfinaldensity : Real.exp (-((p + C) ^ C)) * N ≤ (H₁.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(p + q)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = Real.exp (-q) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q) * H.card := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hdense₁
  exact exists_native_correlation_of_sliced_unit_products J F M iM H₁ hH₁
    hfinaldensity hpC hqC hcount₁ hcount₂ V₁ V₂ hunit

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

def HasBoundedProductCorrelation {τ I : Type} [Fintype I]
    {s r degree N : ℕ} [NeZero N] (h : τ → ZMod N) (f : τ → ZMod N → ℂ)
    (mixedDim : ℕ) (B C Q : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.exp B ∧
    ∃ F : NativeUnitRankFamily (fun _ : Unit => 1) s r τ ((I × I) × (I × Fin k)) C,
      ∃ M : NativeBoundedMultidegreeFamily (mixedCorrelationDegree s) (Fin mixedDim × Fin k) Q,
        ∀ z, Nonempty (NativeVectorCorrelation degree N (B + 1)
          (fun ij : (Fin mixedDim × Fin k) × ((I × I) × (I × Fin k)) => fun a =>
            f z a * star (M.eval ij.1 (correlationInput ((h z).val : ℤ) (a.val : ℤ))) *
              star (F.eval z ij.2 (fun _ => (a.val : ℤ)))))

theorem HasBoundedProductCorrelation.mono {τ I : Type} [Fintype I]
    {s r degree N : ℕ} [NeZero N] {h : τ → ZMod N} {f : τ → ZMod N → ℂ}
    {mixedDim : ℕ} {B C Q B' C' Q' : ℝ}
    (hfamily : HasBoundedProductCorrelation (I := I) (s := s) (r := r) (degree := degree)
      h f mixedDim B C Q) (hBB' : B ≤ B') (hCC' : C ≤ C') (hQQ' : Q ≤ Q') :
    HasBoundedProductCorrelation (I := I) (s := s) (r := r) (degree := degree)
      h f mixedDim B' C' Q' := by
  obtain ⟨k, hk, hkB, F, M, hcorr⟩ := hfamily
  refine ⟨k, hk, hkB.trans (Real.exp_le_exp.mpr hBB'), F.mono hCC', M.mono hQQ', ?_⟩
  intro z
  obtain ⟨Cz⟩ := hcorr z
  exact ⟨Cz.mono (show B + 1 ≤ B' + 1 by linarith)⟩

namespace NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem HasUnitRankInducedCorrelationFamily.combineMixed
    {τ I : Type} [Fintype I] {s r N degree : ℕ} [NeZero N]
    {b p q P B C Q : ℝ} {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b}
    {out : Fin W.outputDim} {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ)
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
    (f : τ → ZMod N → ℂ) (χ : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) Q)
    (hB : 0 ≤ B)
    (hfamily : D.HasUnitRankInducedCorrelationFamily (I := I) (degree := degree)
      t x y u c h₀ h
      (fun z i a => f z a * star (χ.evalCyclic N i (correlationInput (h z) a))) B C) :
    HasBoundedProductCorrelation (I := I) (s := s) (r := r) (degree := degree)
      h f χ.outputDim B C (productNiltestBudget (Q + B + 2 + 4)) := by
  obtain ⟨k, hk, hkB, F, m, hm, hmB, d, E, M, hMF, hM, hdata⟩ := hfamily
  let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  let := E.metricSpace
  obtain ⟨G, hGn, hGL, hcorr⟩ := hdata
  let F₀ := (D.markedQuotientMultidegree t).realification
  have hF : F₀ = M.filtration.realification := congrArg MultidegreeLieFiltration.realification hMF.symm
  let g := F₀.orbitEquivOfEq hF (D.localPhaseMarkedOrbit t x y u c h₀ m)
  obtain ⟨Ω, hΩ⟩ := χ.exists_product_with_bounded_family E M
    (mixedCorrelationDegree_sum s).symm g G hB hM hGn hGL
  refine ⟨k, hk, hkB, F, Ω, ?_⟩
  have hprod (ij : Fin χ.outputDim × Fin k) (a : Fin 2 → ℤ) :
      Ω.eval ij a = χ.eval ij.1 a * G ij.2 (QuotientGroup.mk
        (F₀.polynomialOrbitEval a (D.localPhaseMarkedOrbit t x y u c h₀ m))) / 2 :=
    (hΩ ij a).trans (congrArg (fun v : E.RealGroup => χ.eval ij.1 a * G ij.2 (QuotientGroup.mk v) / 2)
      (F₀.orbitEquivOfEq_eval hF (D.localPhaseMarkedOrbit t x y u c h₀ m) a))
  have hchi (i : Fin χ.outputDim) (z : τ) (a : ZMod N) :
      χ.evalCyclic N i (correlationInput (h z) a) =
        χ.eval i (correlationInput ((h z).val : ℤ) (a.val : ℤ)) := by
    unfold NativeMultidegreeNilcharacter.evalCyclic
    exact congrArg (χ.eval i) (map_correlationInput (fun z : ZMod N => (z.val : ℤ)) (h z) a)
  intro z
  obtain ⟨Cz⟩ := hcorr z
  obtain ⟨Dz⟩ := Cz.exists_half_signal
  refine ⟨Dz.mapCoordinates _ id ?_⟩
  intro ij a
  simp only [id_eq, hprod, hchi, star_div₀, star_mul, star_ofNat]
  ring

end NativeRankRelation.CommonData

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeUnitRankFamily.lie NativeUnitRankFamily.algebra
  NativeUnitRankFamily.topology NativeUnitRankFamily.topologicalAdd
  NativeUnitRankFamily.continuousSMul NativeUnitRankFamily.hausdorff
  NativeBoundedMultidegreeFamily.lie NativeBoundedMultidegreeFamily.algebra
  NativeBoundedMultidegreeFamily.topology NativeBoundedMultidegreeFamily.topologicalAdd
  NativeBoundedMultidegreeFamily.continuousSMul NativeBoundedMultidegreeFamily.hausdorff

theorem exists_native_product_verticalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type} [Fintype I] {r N : ℕ} [NeZero N]
      {p : ℝ} {f : ZMod N → ℂ} (J : Finset (ZMod N)) (mixedDim : ℕ),
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) → J.Nonempty →
      Real.exp (-p) * N ≤ (J.card : ℝ) →
      (mixedDim : ℝ) ≤ Real.exp p → (Fintype.card I : ℝ) ≤ Real.exp p →
      HasBoundedProductCorrelation (I := I) (s := s) (r := r) (degree := s - 1)
        (fun h : {h // h ∈ J} => h.val) (fun h x => multiplicativeDerivative f h.val x)
        mixedDim p p p →
      Nonempty (NativeCorrelationStructure s r N ((p + C) ^ C) f) := by
  obtain ⟨a, _, hselect⟩ := exists_native_fixed_product_verticalization s
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (7 * X + 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro I _ r N _ p f J mixedDim hp hf hJ hdense hmixed hI hproduct
  classical
  obtain ⟨k, hk, hkB, F, M, hcorr⟩ := hproduct
  let G := {h // h ∈ J}
  have hG : (Finset.univ : Finset G).Nonempty := by
    obtain ⟨h, hh⟩ := hJ
    exact ⟨⟨h, hh⟩, Finset.mem_univ _⟩
  have hlabels : (Fintype.card ((Fin mixedDim × Fin k) × ((I × I) × (I × Fin k))) : ℝ) ≤
      Real.exp (6 * p) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (Real.exp p * Real.exp p) *
          ((Real.exp p * Real.exp p) * (Real.exp p * Real.exp p)) := by gcongr
      _ = Real.exp (6 * p) := by
        repeat rw [← Real.exp_add]
        congr 1
        ring
  obtain ⟨ij, H₀, _, hH₀, hdense₀, hfixed⟩ := NativeVectorCorrelation.exists_fixed_coordinate
    (p := p + 1) (Finset.univ : Finset G) hG _ hlabels (fun h _ => hcorr h)
  rcases ij with ⟨iM, iF⟩
  let P := 7 * p + 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpP : p ≤ P := by dsimp [P]; linarith
  have hp₁P : p + 1 ≤ P := by dsimp [P]; linarith
  have hfinal : (P + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Q, P, Polynomial.eval₂_pow] using hbudget p hp
  have hfiber : Real.exp (-(6 * p)) * J.card ≤ (H₀.card : ℝ) := by
    simpa only [G, Finset.card_univ, Fintype.card_coe] using hdense₀
  have hfixeddensity : Real.exp (-P) * N ≤ (H₀.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(7 * p)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [P]; linarith))
          (Nat.cast_nonneg _)
      _ = Real.exp (-(6 * p)) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(6 * p)) * J.card :=
        mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hfiber
  have hselected := hselect J (F.mono hpP) (M.mono hpP) iF iM H₀ hH₀ hP hf hfixeddensity
  have hselected' : Nonempty (NativeCorrelationStructure s r N ((P + a) ^ a) f) := by
    apply hselected
    intro h hh
    obtain ⟨Wh⟩ := hfixed h hh
    exact ⟨Wh.mono hp₁P⟩
  obtain ⟨W⟩ := hselected'
  exact ⟨W.mono hfinal⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SharedFreeComparisonBasis
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module

theorem exists_layer_basis_of_eq
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
    {E : RationalFilteredNilmanifold L s n} (T : E.DegreeRankStructure r)
    {p : ℝ} (hT : T.ComplexityLE p) (i j : Fin (s + 1))
    (K : Submodule ℚ L) (hK : T.filtration.layer i.val j.val = K) :
    ∃ k : Basis (Fin (finrank ℚ K)) ℚ K,
      ∀ a b, rationalLogHeight (E.basis.repr (k a : L) b) ≤ p := by
  subst K
  exact ⟨T.basis i j, hT.2 i j⟩

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3

open Module

variable {V μ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype μ]

theorem exists_firstProjection_basis_logHeight
    (e : Basis μ ℚ V) (K : Submodule ℚ (Fin 4 → V))
    (k : Basis (Fin (finrank ℚ K)) ℚ K) {p : ℝ}
    (hk : ∀ a i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (k a : Fin 4 → V) i) ≤ p) :
    ∃ c : Basis (Fin (finrank ℚ (K.map (LinearMap.proj 0)))) ℚ (K.map (LinearMap.proj 0)),
      ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ p := by
  have hspan : Submodule.span ℚ (Set.range (fun a => (k a : Fin 4 → V))) = K := by
    change Submodule.span ℚ (Set.range (K.subtype ∘ k)) = K
    rw [Set.range_comp, ← Submodule.map_span, k.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hproj : Submodule.span ℚ (Set.range (fun a => (k a : Fin 4 → V) 0)) =
      K.map (LinearMap.proj 0) := by
    change Submodule.span ℚ (Set.range
      ((LinearMap.proj (0 : Fin 4) : (Fin 4 → V) →ₗ[ℚ] V) ∘ fun a => (k a : Fin 4 → V))) = _
    rw [Set.range_comp, ← Submodule.map_span, hspan]
  apply exists_submodule_basis_of_spanning_logHeight e _ (fun a => (k a : Fin 4 → V) 0) hproj
  intro a i
  simpa only [Pi.basis_repr] using hk a ⟨0, i⟩

theorem exists_fourPetalSpace_basis_logHeight
    (e : Basis μ ℚ V) (D : Submodule ℚ V) (K : Submodule ℚ (Fin 4 → V))
    (b : Basis (Fin (finrank ℚ D)) ℚ D) (k : Basis (Fin (finrank ℚ K)) ℚ K)
    {p : ℝ} (hp : 0 ≤ p) (hdim : (Fintype.card μ : ℝ) ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p)
    (hk : ∀ a i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (k a : Fin 4 → V) i) ≤ p) :
    ∃ c : Basis (Fin (finrank ℚ (fourPetalSpace D K))) ℚ (fourPetalSpace D K),
      ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ preimageBasisBudget (4 * p) := by
  let : FiniteDimensional ℚ V := e.finiteDimensional_of_finite
  have hp4 : p ≤ 4 * p := by linarith only [hp]
  have hspan (U : Submodule ℚ V) (a : Basis (Fin (finrank ℚ U)) ℚ U) :
      Submodule.span ℚ (Set.range (fun j => (a j : V))) = U := by
    change Submodule.span ℚ (Set.range (U.subtype ∘ a)) = U
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hkspan : Submodule.span ℚ (Set.range (fun j => (k j : Fin 4 → V))) = K := by
    change Submodule.span ℚ (Set.range (K.subtype ∘ k)) = K
    rw [Set.range_comp, ← Submodule.map_span, k.span_eq, Submodule.map_top, Submodule.range_subtype]
  apply exists_preimage_basis_logHeight e (Pi.basis (fun _ : Fin 4 => e)) D K
    (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)
    (fun j => (b j : V)) (fun j => (k j : Fin 4 → V)) (hspan D b) hkspan
    (mul_nonneg (by norm_num) hp)
  · simpa using mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4)
  · have hD : (finrank ℚ D : ℝ) ≤ Fintype.card μ := by
      exact_mod_cast D.finrank_le.trans_eq (finrank_eq_card_basis e)
    simpa only [Fintype.card_fin] using (hD.trans hdim).trans hp4
  · have hK : (finrank ℚ K : ℝ) ≤ 4 * Fintype.card μ := by
      exact_mod_cast four_submodule_finrank_le e K
    simpa only [Fintype.card_fin] using hK.trans
      (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4))
  · exact fun a i => (hb a i).trans hp4
  · exact fun a i => (hk a i).trans hp4
  · rintro a ⟨j, i⟩
    by_cases hj : j = 0
    · subst j
      simpa [Pi.basis_repr, LinearMap.single_apply] using (hb a i).trans hp4
    · simpa [Pi.basis_repr, LinearMap.single_apply, hj, Ne.symm hj, rationalLogHeight] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp)

end Erdos3

end

section

namespace Erdos3

theorem preimageBasisBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    preimageBasisBudget p ≤ preimageBasisBudget q := by
  have hq : 0 ≤ q := hp.trans hpq
  unfold preimageBasisBudget sparseGeneratorBudget
  gcongr

theorem fourRefinementBasisBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    fourRefinementBasisBudget p ≤ fourRefinementBasisBudget q :=
  add_le_add hpq (preimageBasisBudget_mono (by positivity)
    (mul_le_mul_of_nonneg_left hpq (by norm_num)))

noncomputable def sharedFreeComparisonBasisBudget (q p : ℝ) : ℝ :=
  let A := q + fourRefinementBasisBudget (q + coefficientFourHeightBudget p)
  A + preimageBasisBudget (4 * A)

theorem exists_sharedFreeComparisonBasisBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeComparisonBasisBudget q p ≤ (p + C) ^ C := by
  let R (X : Polynomial ℕ) := ((X + 1 + (X + 3) ^ 7 + 2) ^ 9 + X + 4) ^ 4
  let H (X : Polynomial ℕ) := X + R X + 2
  let G (X : Polynomial ℕ) := X + X * ((X + 2) ^ 7 + X)
  let V (X : Polynomial ℕ) := G (X + (X + (X + 3) ^ 7 + 2) ^ 4 + 1)
  let F (X : Polynomial ℕ) := X + V (4 * X)
  let A : Polynomial ℕ := Polynomial.X + F (Polynomial.X + H Polynomial.X)
  let T : Polynomial ℕ := A + V (4 * A)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hheight : 0 ≤ coefficientFourHeightBudget p := coefficientFourHeightBudget_nonneg hp
  have hupper : sharedFreeComparisonBasisBudget q p ≤ sharedFreeComparisonBasisBudget p p := by
    have hA := add_le_add hqp (fourRefinementBasisBudget_mono (add_nonneg hq hheight)
      (add_le_add hqp (le_refl (coefficientFourHeightBudget p))))
    have hA0 : 0 ≤ q + fourRefinementBasisBudget (q + coefficientFourHeightBudget p) :=
      add_nonneg hq (fourRefinementBasisBudget_nonneg (add_nonneg hq hheight))
    dsimp only [sharedFreeComparisonBasisBudget]
    exact add_le_add hA (preimageBasisBudget_mono (mul_nonneg (by norm_num) hA0)
      (mul_le_mul_of_nonneg_left hA (by norm_num)))
  apply hupper.trans
  simpa [T, A, F, V, G, H, R, sharedFreeComparisonBasisBudget, coefficientFourHeightBudget,
    refiltrationCoordinateBudget, fourRefinementBasisBudget, preimageBasisBudget,
    sparseGeneratorBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_sharedFreeComparisonSpace_basis
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') (d : Fin s) :
    let C := (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)
    let P := fourPetalSpace (D.dependentFreeSpan d)
      (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))
    let K := D.coefficientFreeFiltration.layer (d.val + 1) 2
    ∃ b : Basis (Fin (finrank ℚ (petalComparisonSpace C P K))) ℚ (petalComparisonSpace C P K),
      ∀ a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
        (b a : Fin 2 → D.CoefficientFreeLieAlgebra) i) ≤ sharedFreeComparisonBasisBudget Q P' := by
  intro C P K
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  let H := fourRefinementBasisBudget (Q + coefficientFourHeightBudget P')
  let A := Q + H
  have hH : 0 ≤ H := fourRefinementBasisBudget_nonneg
    (add_nonneg hQ (coefficientFourHeightBudget_nonneg hP'))
  have hA : 0 ≤ A := add_nonneg hQ hH
  have hQA : Q ≤ A := le_add_of_nonneg_right hH
  have hHA : H ≤ A := le_add_of_nonneg_left hQ
  obtain ⟨k, hk⟩ := D.exists_correlation_refined_basis E T hbQ hT F V g hg D' hs hP' hQP' d
  obtain ⟨b, hb⟩ := D.exists_dependentFreeSpan_basis E.basis F (by omega) d
  obtain ⟨c, hc⟩ := exists_firstProjection_basis_logHeight E.basis _ k
    (fun a i => (hk a i).trans hHA)
  obtain ⟨p, hp⟩ := exists_fourPetalSpace_basis_logHeight E.basis _ _ b k hA
    (by simpa only [Fintype.card_fin] using hT.1.1.trans hQA)
    (fun a i => (hb a i).trans hQA) (fun a i => (hk a i).trans hHA)
  have hK : ∃ k : Basis (Fin (finrank ℚ K)) ℚ K,
      ∀ a i, rationalLogHeight (E.basis.repr (k a : D.CoefficientFreeLieAlgebra) i) ≤ Q := by
    exact T.exists_layer_basis_of_eq hT ⟨d.val + 1, by omega⟩ ⟨2, by omega⟩ K
      (congrArg (fun T => T.layer (d.val + 1) 2) hTfil)
  obtain ⟨k₂, hk₂⟩ := hK
  have hpre : 0 ≤ preimageBasisBudget (4 * A) := preimageBasisBudget_nonneg (by positivity)
  have hAL : A ≤ sharedFreeComparisonBasisBudget Q P' := le_add_of_nonneg_right hpre
  have hPL : preimageBasisBudget (4 * A) ≤ sharedFreeComparisonBasisBudget Q P' :=
    le_add_of_nonneg_left hA
  exact exists_petalComparisonSpace_basis_logHeight E.basis C P K c p k₂
    (add_nonneg hA hpre) (fun a i => (hc a i).trans hAL) (fun a i => (hp a i).trans hPL)
    (fun a i => (hk₂ a i).trans (hQA.trans hAL))

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRoundedCyclicModel
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_dense_cyclicProduct_model {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, NeZero (q i)] (A : Finset (∀ i, ZMod (q i)))
    (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (N : ℕ) (J : Finset (∀ i, ZMod (q i))) (B : Finset (ZMod N))
      (f : (∀ i, ZMod (q i)) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ (Fintype.card I + 1) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso 8 (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * (K * 16 ^ Fintype.card I) ^ 16 * A.card ∧
      (32 * (K * 16 ^ Fintype.card I) ^ 16)⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  obtain ⟨A₀, hA₀, hA₀A, hlarge, he⟩ := exists_large_cyclicProduct_integer_lift q A hA
  let e := cyclicProductLift q
  let X := A₀.image e
  let R : ℝ := K * 16 ^ Fintype.card I
  have hR : 0 < R := mul_pos hK (by positivity)
  have hX : X.Nonempty := hA₀.image e
  have hXcard : X.card = A₀.card := Finset.card_image_of_injOn he.bijOn.injOn
  have hdiff : (X - X).card = (A₀ - A₀).card :=
    card_difference_image_of_freiman A₀ e (he.mono (hmn := by decide))
  have hsub : A₀ - A₀ ⊆ A - A := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_sub.mpr ⟨a, hA₀A ha, b, hA₀A hb, rfl⟩
  have hlargeR : (A.card : ℝ) ≤ 16 ^ Fintype.card I * A₀.card := by
    exact_mod_cast hlarge
  have hXsmall : ((X - X).card : ℝ) ≤ R * X.card := by
    rw [hdiff, hXcard]
    calc
      ((A₀ - A₀).card : ℝ) ≤ (A - A).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ K * A.card := hsmall
      _ ≤ K * (16 ^ Fintype.card I * A₀.card) := mul_le_mul_of_nonneg_left hlargeR hK.le
      _ = R * A₀.card := by simp only [R, mul_assoc]
  obtain ⟨N, X', B, g, hN, hX', hX'X, hsize, hB, hBimage, hBcard, hg, hNsize, hdensity⟩ :=
    exists_dense_cyclic_model_of_integer_vectors X hX hR hXsmall 8 (by decide)
  let J := A₀.filter fun x => e x ∈ X'
  have hJA₀ : J ⊆ A₀ := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'X hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso 8 (J : Set _) (X' : Set (I → ℤ)) e := by
    apply he.subset hJA₀
    refine ⟨?_, he.bijOn.injOn.mono hJA₀, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn heJ.bijOn.injOn
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'.card_pos
  have hsize₀ : A₀.card ≤ 16 * J.card := by
    simpa only [hXcard, hJcard, Nat.reduceMul] using hsize
  have hsize' : A.card ≤ 16 ^ (Fintype.card I + 1) * J.card := by
    calc
      A.card ≤ 16 ^ Fintype.card I * A₀.card := hlarge
      _ ≤ 16 ^ Fintype.card I * (16 * J.card) := Nat.mul_le_mul_left _ hsize₀
      _ = _ := by rw [pow_succ, mul_assoc]
  have hBimage' : B = J.image (g ∘ e) := by
    rw [hBimage, ← hJimage, Finset.image_image]
  have hNsize' : (N : ℝ) ≤ 2 * R ^ 16 * A.card := by
    have hcard : (X.card : ℝ) ≤ A.card := by rw [hXcard]; exact_mod_cast Finset.card_le_card hA₀A
    have hn : (N : ℝ) ≤ 2 * R ^ 16 * X.card := by
      simpa only [Nat.reduceMul] using hNsize
    exact hn.trans
      (mul_le_mul_of_nonneg_left hcard (by positivity))
  refine ⟨N, J, B, g ∘ e, hN, hJ, hJA₀.trans hA₀A, hsize', hB, hBimage',
    hBcard.trans hJcard, hg.comp heJ, hNsize', ?_⟩
  norm_num only [Nat.reduceMul, Nat.cast_ofNat, mul_one] at hdensity
  simpa only [R, show (4 : ℝ) * 8 = 32 by norm_num] using hdensity

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_cyclicProduct_model_with_fourfold_lift {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, NeZero (q i)] (A : Finset (∀ i, ZMod (q i)))
    (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (N : ℕ) (J : Finset (∀ i, ZMod (q i))) (B : Finset (ZMod N))
      (f : (∀ i, ZMod (q i)) → ZMod N) (L : ZMod N → (∀ i, ZMod (q i))),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ (Fintype.card I + 1) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso 8 (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * (K * 16 ^ Fintype.card I) ^ 16 * A.card ∧
      (32 * (K * 16 ^ Fintype.card I) ^ 16)⁻¹ ≤ (B.card : ℝ) / N ∧
      Set.MapsTo L (2 • B - 2 • B : Finset _) (2 • J - 2 • J : Finset _) ∧
      Set.InjOn L (2 • B - 2 • B : Finset _) ∧ L 0 = 0 ∧
      ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
        ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
          L x + L y = L z + L w ↔ x + y = z + w := by
  obtain ⟨N, J, B, f, hN, hJ, hJA, hsize, hB, hBimage, hBcard, hf, hNsize, hdensity⟩ :=
    exists_dense_cyclicProduct_model q A hA hK hsmall
  obtain ⟨L, hmap, hinj, hzero, hadd⟩ := exists_fourfold_lift_of_eight_iso J B hB f hf
  exact ⟨N, J, B, f, L, hN, hJ, hJA, hsize, hB, hBimage, hBcard, hf,
    hNsize, hdensity, hmap, hinj, hzero, hadd⟩

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_roundedGraph_cyclic_model {I : Type*} [Fintype I]
    (N M : ℕ) [NeZero N] [NeZero M] (A : Finset (ZMod N × (I → ZMod M)))
    (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (Q : ℕ) (J : Finset (ZMod N × (I → ZMod M))) (B : Finset (ZMod Q))
      (f : (ZMod N × (I → ZMod M)) → ZMod Q) (L : ZMod Q → (ZMod N × (I → ZMod M))),
      0 < Q ∧ J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ (Fintype.card I + 2) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso 8 (J : Set _) (B : Set _) f ∧
      (Q : ℝ) ≤ 2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * A.card ∧
      (32 * (K * 16 ^ (Fintype.card I + 1)) ^ 16)⁻¹ ≤ (B.card : ℝ) / Q ∧
      Set.MapsTo L (2 • B - 2 • B : Finset _) (2 • J - 2 • J : Finset _) ∧
      Set.InjOn L (2 • B - 2 • B : Finset _) ∧ L 0 = 0 ∧
      ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
        ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
          L x + L y = L z + L w ↔ x + y = z + w := by
  classical
  let q : Option I → ℕ := roundedGraphModuli N M
  let _ : ∀ i, NeZero (q i) := roundedGraphModuli_neZero N M
  let e := roundedGraphCoordinateEquiv (I := I) N M
  let X := A.image e
  have he : IsAddFreimanIso 8 (A : Set _) (X : Set _) e :=
    isAddFreimanIso_of_injOn_iterated_sums e.toAddMonoidHom A 8
      e.injective.injOn e.injective.injOn
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn e.injective.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    rw [card_difference_image_of_freiman A e (he.mono (hmn := by decide)), hXcard]
    exact hsmall
  obtain ⟨Q, X', B, g, hQ, hX', hX'X, hsize, hB, hBimage, hBcard, hg, hQsize, hdensity⟩ :=
    exists_dense_cyclicProduct_model q X hX hK hXsmall
  let J := A.filter fun x => e x ∈ X'
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'X hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso 8 (J : Set _) (X' : Set _) e := by
    apply he.subset hJA
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn e.injective.injOn
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'.card_pos
  have hf : IsAddFreimanIso 8 (J : Set _) (B : Set _) (g ∘ e) := hg.comp heJ
  obtain ⟨L, hmap, hinj, hzero, hadd⟩ := exists_fourfold_lift_of_eight_iso J B hB (g ∘ e) hf
  refine ⟨Q, J, B, g ∘ e, L, hQ, hJ, hJA, ?_, hB, ?_, hBcard.trans hJcard,
    hf, ?_, ?_, hmap, hinj, hzero, hadd⟩
  · simpa only [Fintype.card_option, hXcard, hJcard, Nat.add_assoc] using hsize
  · rw [hBimage, ← hJimage, Finset.image_image]
  · simpa only [Fintype.card_option, hXcard] using hQsize
  · simpa only [Fintype.card_option] using hdensity

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_variableRoundedGraph_cyclic_model {I : Type*} [Fintype I]
    (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)] (A : Finset (ZMod N × (∀ i, ZMod (M i))))
    (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (Q : ℕ) (J : Finset (ZMod N × (∀ i, ZMod (M i)))) (B : Finset (ZMod Q))
      (f : (ZMod N × (∀ i, ZMod (M i))) → ZMod Q) (L : ZMod Q → (ZMod N × (∀ i, ZMod (M i)))),
      0 < Q ∧ J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ (Fintype.card I + 2) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso 8 (J : Set _) (B : Set _) f ∧
      (Q : ℝ) ≤ 2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * A.card ∧
      (32 * (K * 16 ^ (Fintype.card I + 1)) ^ 16)⁻¹ ≤ (B.card : ℝ) / Q ∧
      Set.MapsTo L (2 • B - 2 • B : Finset _) (2 • J - 2 • J : Finset _) ∧
      Set.InjOn L (2 • B - 2 • B : Finset _) ∧ L 0 = 0 ∧
      ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
        ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
          L x + L y = L z + L w ↔ x + y = z + w := by
  classical
  let q : Option I → ℕ := variableRoundedGraphModuli N M
  let _ : ∀ i, NeZero (q i) := variableRoundedGraphModuli_neZero N M
  let e := variableRoundedGraphCoordinateEquiv (I := I) N M
  let X := A.image e
  have he : IsAddFreimanIso 8 (A : Set _) (X : Set _) e :=
    isAddFreimanIso_of_injOn_iterated_sums e.toAddMonoidHom A 8
      e.injective.injOn e.injective.injOn
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn e.injective.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    rw [card_difference_image_of_freiman A e (he.mono (hmn := by decide)), hXcard]
    exact hsmall
  obtain ⟨Q, X', B, g, hQ, hX', hX'X, hsize, hB, hBimage, hBcard, hg, hQsize, hdensity⟩ :=
    exists_dense_cyclicProduct_model q X hX hK hXsmall
  let J := A.filter fun x => e x ∈ X'
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'X hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso 8 (J : Set _) (X' : Set _) e := by
    apply he.subset hJA
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn e.injective.injOn
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'.card_pos
  have hf : IsAddFreimanIso 8 (J : Set _) (B : Set _) (g ∘ e) := hg.comp heJ
  obtain ⟨L, hmap, hinj, hzero, hadd⟩ := exists_fourfold_lift_of_eight_iso J B hB (g ∘ e) hf
  refine ⟨Q, J, B, g ∘ e, L, hQ, hJ, hJA, ?_, hB, ?_, hBcard.trans hJcard,
    hf, ?_, ?_, hmap, hinj, hzero, hadd⟩
  · simpa only [Fintype.card_option, hXcard, hJcard, Nat.add_assoc] using hsize
  · rw [hBimage, ← hJimage, Finset.image_image]
  · simpa only [Fintype.card_option, hXcard] using hQsize
  · simpa only [Fintype.card_option] using hdensity

end Erdos3.FreimanModel

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem variable_graph_affine_model {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    let v := fun h => variableRoundedCoefficient M l (a h)
    ∃ J' ⊆ H, J'.Nonempty ∧
      δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J'.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ)
        (Φ : (Fin r → ℤ) →+ (ZMod N × (∀ i, ZMod (M i))))
        (base : ZMod N × (∀ i, ZMod (M i))),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        ∀ h ∈ J', ∃ x : Fin r → ℤ,
          (∀ i, |x i| ≤ (R i : ℤ)) ∧ (h, v h) = base + Φ x := by
  intro K z δ v
  classical
  obtain ⟨J, hJH, hJ, hsize, hsmallJ⟩ :=
    D.variable_graph_small_difference a c M l ε hsmall hnear
  let A := additiveGraph J v
  have hA : A.Nonempty := hJ.image _
  have hAsmall : ((A - A).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * A.card := by
    simpa only [A, additiveGraph_card] using hsmallJ
  obtain ⟨Q, S, B, f, _L, hQ, hS, hSA, hASsize, hB, _hBimage, _hBcard, hf,
      _hQsize, hdensity, _hmap, _hinj, _hzero, _hadd⟩ :=
    FreimanModel.exists_variableRoundedGraph_cyclic_model N M A hA
      (by dsimp [K]; positivity) hAsmall
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hdensity' : Real.exp (-z) * Q ≤ (B.card : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < Q)).mp
    exact (exp_neg_roundedModelLogBudget_le_density P (Fintype.card I)).trans hdensity
  obtain ⟨F, hFS, hF, hFsize, r, R, Φ, base, hrank, hinj, hrepr⟩ :=
    FreimanModel.exists_affine_box_of_cyclic_model S hS B hB f hf
      (roundedModelLogBudget_nonneg P (Fintype.card I)) hdensity'
  have hFA : F ⊆ A := hFS.trans hSA
  let J' := F.image Prod.fst
  have hgraph : additiveGraph J' v = F := additiveGraph_image_fst J v F hFA
  have hFcard : F.card = J'.card := by rw [← hgraph, additiveGraph_card]
  have hJ' : J' ⊆ H := by
    intro h hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh
    exact hJH ((mem_additiveGraph_iff J v y).mp (hFA hy)).1
  have hJS : (J.card : ℝ) ≤ 16 ^ (Fintype.card I + 2) * (S.card : ℝ) := by
    have h : J.card ≤ 16 ^ (Fintype.card I + 2) * S.card := by
      simpa only [A, additiveGraph_card] using hASsize
    exact_mod_cast h
  have hretain : δ * (S.card : ℝ) ≤ (J'.card : ℝ) := by
    simpa only [hFcard] using hFsize
  refine ⟨J', hJ', hF.image _, ?_, r, R, Φ, base, hrank, hinj, ?_⟩
  · calc
      _ ≤ δ * (J.card : ℝ) := mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
      _ ≤ δ * (16 ^ (Fintype.card I + 2) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hJS (Real.exp_pos _).le
      _ = 16 ^ (Fintype.card I + 2) * (δ * S.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hretain (by positivity)
  · intro h hh
    apply hrepr (h, v h)
    rw [← hgraph, mem_additiveGraph_iff]
    exact ⟨hh, rfl⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem rounded_graph_cyclic_model {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : ℕ) [NeZero M] {ε : ℝ}
    (hsmall : (M : ℝ) * l * ε ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ realDenominatorGrid l,
      ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
        a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤ ε) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let C := (2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)
    let v := fun h => roundedCoefficient M l (a h)
    ∃ J ⊆ H, J.Nonempty ∧
      (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card ≤ 16 ^ (Fintype.card I + 2) * (J.card : ℝ) ∧
      ∃ (Q : ℕ) (B : Finset (ZMod Q))
        (f : (ZMod N × (I → ZMod M)) → ZMod Q)
        (L : ZMod Q → (ZMod N × (I → ZMod M))),
        0 < Q ∧ B.Nonempty ∧ B = (additiveGraph J v).image f ∧ B.card = J.card ∧
        IsAddFreimanIso 8 (additiveGraph J v : Set _) (B : Set _) f ∧
        (Q : ℝ) ≤ 2 * C ^ 16 * H.card ∧ (32 * C ^ 16)⁻¹ ≤ (B.card : ℝ) / Q ∧
        Set.MapsTo L (2 • B - 2 • B : Finset _)
          (2 • additiveGraph J v - 2 • additiveGraph J v : Finset _) ∧
        Set.InjOn L (2 • B - 2 • B : Finset _) ∧ L 0 = 0 ∧
        ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
          ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
            L x + L y = L z + L w ↔ x + y = z + w := by
  intro K C v
  classical
  obtain ⟨J₀, hJ₀H, hJ₀, hlarge, hdiff⟩ := D.rounded_graph_small_difference a c M l hsmall hnear
  let A := additiveGraph J₀ v
  have hA : A.Nonempty := hJ₀.image _
  have hK₀ : (0 : ℝ) < (2 ^ 14 : ℝ) * K ^ 6 := by
    dsimp [K]
    positivity
  have hdiff' : ((A - A).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * A.card := by
    simpa only [A, additiveGraph_card] using hdiff
  obtain ⟨Q, S, B, f, L, hQ, hS, hSA, hsize, hB, hBimage, hBcard, hf,
      hQsize, hdensity, hmap, hinj, hzero, hadd⟩ :=
    FreimanModel.exists_roundedGraph_cyclic_model N M A hA hK₀ hdiff'
  let J := S.image Prod.fst
  have hgraph : additiveGraph J v = S := additiveGraph_image_fst J₀ v S hSA
  have hcard : S.card = J.card := by rw [← hgraph, additiveGraph_card]
  have hJH : J ⊆ H := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hJ₀H ((mem_additiveGraph_iff J₀ v y).mp (hSA hy)).1
  have hsizeR : (J₀.card : ℝ) ≤ 16 ^ (Fintype.card I + 2) * (J.card : ℝ) := by
    have hh : J₀.card ≤ 16 ^ (Fintype.card I + 2) * J.card := by
      simpa only [A, additiveGraph_card, hcard] using hsize
    exact_mod_cast hh
  have hQsize' : (Q : ℝ) ≤ 2 * C ^ 16 * H.card := by
    have hh : (A.card : ℝ) ≤ H.card := by
      rw [show A.card = J₀.card from additiveGraph_card J₀ v]
      exact_mod_cast Finset.card_le_card hJ₀H
    exact hQsize.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  refine ⟨J, hJH, hS.image _, hlarge.trans hsizeR, Q, B, f, L, hQ, hB, ?_,
    hBcard.trans hcard, ?_, hQsize', hdensity, ?_, hinj, hzero, hadd⟩
  · simpa only [hgraph] using hBimage
  · simpa only [hgraph] using hf
  · simpa only [hgraph] using hmap

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeComparisonOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem paired_affine_orbit_coefficient_mem_comparison
    (hTfil : T.filtration = D.coefficientFreeFiltration) (hs : 1 ≤ s)
    (A K U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA : ∀ d : Fin s, coefficients A.log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hK : ∀ d : Fin s, coefficients K.log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ)
    (d : Fin s) :
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => D.CoefficientFreeLieAlgebra)).symm
      ![coefficients (A * K * U).log (Finsupp.single () (d.val + 1)),
        coefficients A.log (Finsupp.single () (d.val + 1))] ∈
      (petalComparisonSpace
        ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0))
        (fourPetalSpace (D.dependentFreeSpan d)
          (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)))
        (D.coefficientFreeFiltration.layer (d.val + 1) 2)).baseChange ℝ := by
  have h₁ := T.polynomialOrbit_mul_coefficient_sub_mem_rank_two hs
    (fun _ : Unit => 1) (Finsupp.single () (d.val + 1)) A K
  have h₂ := T.polynomialOrbit_mul_coefficient_sub_mem_rank_two hs
    (fun _ : Unit => 1) (Finsupp.single () (d.val + 1)) (A * K) U
  simp only [Finsupp.weight_single, smul_eq_mul, mul_one] at h₁ h₂
  have herr : coefficients (A * K * U).log (Finsupp.single () (d.val + 1)) -
      (coefficients A.log (Finsupp.single () (d.val + 1)) +
        coefficients U.log (Finsupp.single () (d.val + 1))) ∈
      (D.coefficientFreeFiltration.layer (d.val + 1) 2).baseChange ℝ := by
    rw [← hTfil]
    convert ((T.filtration.layer (d.val + 1) 2).baseChange ℝ).add_mem
      (((T.filtration.layer (d.val + 1) 2).baseChange ℝ).add_mem h₂ h₁) (hK d) using 1
    abel
  have hp : ![coefficients (A * K * U).log (Finsupp.single () (d.val + 1)),
        coefficients A.log (Finsupp.single () (d.val + 1))] ∈
      petalComparisonSpace
        (((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
        ((fourPetalSpace (D.dependentFreeSpan d)
          (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ)
        ((D.coefficientFreeFiltration.layer (d.val + 1) 2).baseChange ℝ) := by
    apply (mem_petalComparisonSpace _ _ _ _).mpr
    constructor
    · exact Submodule.mem_sup_left (hA d)
    · apply Submodule.mem_sup.mpr
      refine ⟨_, hU d, _, herr, ?_⟩
      change coefficients U.log (Finsupp.single () (d.val + 1)) +
        (coefficients (A * K * U).log (Finsupp.single () (d.val + 1)) -
          (coefficients A.log (Finsupp.single () (d.val + 1)) +
            coefficients U.log (Finsupp.single () (d.val + 1)))) =
        coefficients (A * K * U).log (Finsupp.single () (d.val + 1)) -
          coefficients A.log (Finsupp.single () (d.val + 1))
      abel
  rw [← realification_petalComparisonSpace] at hp
  obtain ⟨y, hy, heq⟩ := hp
  have hy' : (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => D.CoefficientFreeLieAlgebra)).symm
      ![coefficients (A * K * U).log (Finsupp.single () (d.val + 1)),
        coefficients A.log (Finsupp.single () (d.val + 1))] = y := by
    rw [← heq]
    exact LinearEquiv.symm_apply_apply _ _
  rw [hy']
  exact hy

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticCyclicAntisymmetric
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem exists_reflected_corner_correlation (F : G → G → ℂ) (b₁ b₂ b₃ : G → ℂ)
    (hb₁ : ∀ x, ‖b₁ x‖ ≤ 1) (hb₂ : ∀ y, ‖b₂ y‖ ≤ 1) (hb₃ : ∀ z, ‖b₃ z‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcorr : ρ ≤ (𝔼 x, 𝔼 y, F y x * b₁ x * b₂ y * b₃ (x + y)).re) :
    ∃ (z : G) (b : G → ℂ), (∀ y, ‖b y‖ ≤ 1) ∧
      ρ ^ 2 ≤ (𝔼 y, 𝔼 y',
        F y (z - y - y') * star (F y' (z - y - y')) * b y * star (b y')).re := by
  let B (z y : G) := b₂ y * star (b₃ (z - y))
  have hnorm : ρ ≤ ‖𝔼 x, b₁ x * (𝔼 y, F y x * b₂ y * b₃ (x + y))‖ := by
    have heq : (𝔼 x, b₁ x * (𝔼 y, F y x * b₂ y * b₃ (x + y))) =
        𝔼 x, 𝔼 y, F y x * b₁ x * b₂ y * b₃ (x + y) := by
      simp_rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      ring
    rw [heq]
    exact hcorr.trans (Complex.re_le_norm _)
  have hcs := finite_family_cauchy_schwarz_re b₁
    (fun y x => F y x * b₂ y * b₃ (x + y)) hb₁
  simp only [one_pow, one_mul] at hcs
  have hchange : (𝔼 y, 𝔼 y', 𝔼 x,
      (F y x * b₂ y * b₃ (x + y)) * star (F y' x * b₂ y' * b₃ (x + y'))) =
      𝔼 z, 𝔼 y, 𝔼 y',
        F y (z - y - y') * star (F y' (z - y - y')) * B z y * star (B z y') := by
    calc
      _ = 𝔼 y, 𝔼 y', 𝔼 z,
          F y (z - y - y') * star (F y' (z - y - y')) * B z y * star (B z y') := by
        apply Finset.expect_congr rfl
        intro y _
        apply Finset.expect_congr rfl
        intro y' _
        apply Fintype.expect_equiv (Equiv.addRight (y + y'))
        intro x
        have h₁ : x + (y + y') - y = x + y' := by abel
        have h₂ : x + (y + y') - y' = x + y := by abel
        simp only [Equiv.coe_addRight, B, h₁, h₂, add_sub_cancel_right, star_mul, star_star]
        ring
      _ = 𝔼 y, 𝔼 z, 𝔼 y',
          F y (z - y - y') * star (F y' (z - y - y')) * B z y * star (B z y') := by
        apply Finset.expect_congr rfl
        intro y _
        exact Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  have hmean := (pow_le_pow_left₀ hρ hnorm 2).trans hcs
  rw [hchange, expect_re, Fintype.expect_eq_sum_div_card] at hmean
  have hsum : (∑ _z : G, ρ ^ 2) ≤ ∑ z : G, (𝔼 y, 𝔼 y',
      F y (z - y - y') * star (F y' (z - y - y')) * B z y * star (B z y')).re := by
    have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ hcard).mp hmean
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨z, B z, ?_, hz⟩
  intro y
  simp only [B, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb₂ _)).trans (hb₃ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem derivative_correlation_mean_sq_le (f : G → ℂ) (g : G → G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 h, 𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ ^ 2 ≤
      (𝔼 a, 𝔼 x, multiplicativeDerivative f a x *
        (𝔼 h, star (g h x) * g (h - a) (x + a))).re := by
  have hmove (h : G) : (𝔼 x, multiplicativeDerivative f h x * star (g h x)) =
      𝔼 y, star (f y) * (f (y - h) * star (g h (y - h))) := by
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    simp only [Equiv.coe_addRight, add_sub_cancel_right, multiplicativeDerivative]
    ring
  have havg : (𝔼 h, 𝔼 x, multiplicativeDerivative f h x * star (g h x)) =
      𝔼 y, star (f y) * (𝔼 h, f (y - h) * star (g h (y - h))) := by
    simp_rw [hmove]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro y _
    exact (Finset.mul_expect _ _ _).symm
  have hcross : (𝔼 h, 𝔼 k, 𝔼 y,
      (f (y - h) * star (g h (y - h))) * star (f (y - k) * star (g k (y - k)))) =
      𝔼 a, 𝔼 x, multiplicativeDerivative f a x *
        (𝔼 h, star (g h x) * g (h - a) (x + a)) := by
    calc
      _ = 𝔼 h, 𝔼 k, 𝔼 x, multiplicativeDerivative f (h - k) x *
          (star (g h x) * g k (x + (h - k))) := by
        apply Finset.expect_congr rfl
        intro h _
        apply Finset.expect_congr rfl
        intro k _
        symm
        apply Fintype.expect_equiv (Equiv.addRight h)
        intro x
        simp only [Equiv.coe_addRight, add_sub_cancel_right, star_mul, star_star,
          multiplicativeDerivative, ← add_sub_assoc]
        ring
      _ = 𝔼 h, 𝔼 a, 𝔼 x, multiplicativeDerivative f a x *
          (star (g h x) * g (h - a) (x + a)) := by
        apply Finset.expect_congr rfl
        intro h _
        apply Fintype.expect_equiv (Equiv.subLeft h)
        intro k
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
      _ = _ := by
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro a _
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro x _
        exact (Finset.mul_expect _ _ _).symm
  have hcs := finite_family_cauchy_schwarz_re (fun y => star (f y))
    (fun h y => f (y - h) * star (g h (y - h)))
    (M := 1) (fun y => by simpa only [norm_star] using hf y)
  rw [havg]
  simpa only [one_pow, one_mul, hcross] using hcs

theorem derivative_correlation_fourth_moment (f : G → ℂ) (g : G → G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 h, 𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ ^ 4 ≤
      (𝔼 a, 𝔼 h, 𝔼 k, 𝔼 x,
        star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))).re := by
  let T (a : G) := 𝔼 x, multiplicativeDerivative f a x *
    (𝔼 h, star (g h x) * g (h - a) (x + a))
  have hfirst : ‖𝔼 h, 𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ ^ 2 ≤
      ‖𝔼 a, T a‖ := (derivative_correlation_mean_sq_le f g hf).trans (Complex.re_le_norm _)
  have hsecond (a : G) : ‖T a‖ ^ 2 ≤
      (𝔼 h, 𝔼 k, 𝔼 x,
        star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))).re := by
    have hcs := finite_family_cauchy_schwarz_re (multiplicativeDerivative f a)
      (fun h x => star (g h x) * g (h - a) (x + a))
      (M := 1) (multiplicativeDerivative_norm_le_one f hf a)
    simpa only [T, one_pow, one_mul, star_mul, star_star, mul_assoc, mul_comm, mul_left_comm] using hcs
  calc
    _ = (‖𝔼 h, 𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖𝔼 a, T a‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ 𝔼 a, ‖T a‖ ^ 2 := norm_expect_sq_le_expect_norm_sq T
    _ ≤ _ := by
      rw [expect_re]
      exact Finset.expect_le_expect (fun a _ => hsecond a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem exists_phase_aligned_derivatives (f : G → ℂ) (g : G → G → ℂ) :
    ∃ c : G → ℂ, (∀ h, ‖c h‖ = 1) ∧
      (𝔼 h, 𝔼 n, multiplicativeDerivative f h n * star (star (c h) * g h n)) =
        ((𝔼 h, ‖𝔼 n, multiplicativeDerivative f h n * star (g h n)‖ : ℝ) : ℂ) := by
  choose c hc hphase using fun h =>
    exists_complex_unit_phase (𝔼 n, multiplicativeDerivative f h n * star (g h n))
  refine ⟨c, hc, ?_⟩
  have heq (h : G) : (𝔼 n, multiplicativeDerivative f h n * star (star (c h) * g h n)) =
      (‖𝔼 n, multiplicativeDerivative f h n * star (g h n)‖ : ℂ) := by
    rw [← hphase h, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    simp only [star_mul, star_star]
    ring
  simp_rw [heq]
  simp [Fintype.expect_eq_sum_div_card]

theorem exists_correlated_corner (f : G → ℂ) (g : G → G → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {ρ : ℝ}
    (hcorr : ρ ≤ 𝔼 h, ‖𝔼 n, multiplicativeDerivative f h n * star (g h n)‖) :
    ∃ b₁ b₂ b₃ : G → ℂ,
      (∀ x, ‖b₁ x‖ ≤ 1) ∧ (∀ y, ‖b₂ y‖ ≤ 1) ∧ (∀ z, ‖b₃ z‖ ≤ 1) ∧
      ρ ≤ (𝔼 x, 𝔼 y, g y x * b₁ x * b₂ y * b₃ (x + y)).re := by
  obtain ⟨c, hc, hphase⟩ := exists_phase_aligned_derivatives f g
  refine ⟨(fun x => star (f x)), (fun y => star (c y)), f, ?_, ?_, hf, ?_⟩
  · intro x
    simpa only [norm_star] using hf x
  · intro y
    simp only [norm_star, hc, le_refl]
  · have heq : (𝔼 x, 𝔼 y, g y x * star (f x) * star (c y) * f (x + y)) =
        star (𝔼 h, 𝔼 n, multiplicativeDerivative f h n * star (star (c h) * g h n)) := by
      calc
        _ = 𝔼 y, 𝔼 x, star (multiplicativeDerivative f y x * star (star (c y) * g y x)) := by
          rw [Finset.expect_comm]
          apply Finset.expect_congr rfl
          intro y _
          apply Finset.expect_congr rfl
          intro x _
          simp only [multiplicativeDerivative, star_mul, star_star]
          ring
        _ = _ := by simp only [expect_star]
    rw [heq, hphase]
    simpa only [Complex.star_def, Complex.conj_re, Complex.ofReal_re] using hcorr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_bounded_mixed_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ F : NativeBoundedMultidegreeFamily (mixedCorrelationDegree 1) (Fin 1 × Unit) ((p + C) ^ C),
          ∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
              star (F.eval (0, ()) (correlationInput (h.val : ℤ) (n.val : ℤ)))‖ := by
  obtain ⟨A, _, hfrequency⟩ := exists_quadratic_local_frequency
  obtain ⟨B, _, hfamily⟩ := exists_quadratic_bounded_family
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + 1 + (Q + 1 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : q + 1 + (q + 1 + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q + 1 ≤ (p + C) ^ C := by
    have : 0 ≤ (q + 1 + B) ^ B := by positivity
    linarith
  have hfamilyC : (q + 1 + B) ^ B ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, r, u, c, b, a, h₀, hr, _, _, _, hcorr⟩ := hfrequency hp f hf hG
  obtain ⟨F, hF⟩ := hfamily (show 1 ≤ q + 1 by linarith) r (by linarith : (r : ℝ) ≤ q + 1)
    a b u c h₀
  refine ⟨H, hH, ?_, F.mono hfamilyC, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -q))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    obtain ⟨hsmall, hc⟩ := hcorr h hh
    have hvalue (n : ZMod N) : F.eval (0, ()) (correlationInput (h.val : ℤ) (n.val : ℤ)) =
        CircleFourier.character (((n.val : ℝ) *
          (a + ∑ i, affineCyclicTorusLocalLift u c h₀ h i * b i) : ℝ) : CircleFourier.Circle) / 2 := by
      simpa only [Int.cast_natCast] using
        hF h (fun i => (hsmall i).trans (by norm_num)) (n.val : ℤ)
    simp only [NativeBoundedMultidegreeFamily.mono_eval, hvalue, star_div₀, star_ofNat,
      ← mul_div_assoc, ← Finset.expect_div, norm_div, Complex.norm_ofNat]
    exact (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -q - 1)).trans
      ((exp_sub_one_le_half_exp (-q)).trans (div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2)))

end Erdos3

end

section

namespace Erdos3

theorem exists_quadratic_native_mixed_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
        Nonempty (NativeMixedCorrelation 1 N ((p + C) ^ C) f) := by
  obtain ⟨A, _, hbounded⟩ := exists_quadratic_bounded_mixed_correlation
  obtain ⟨B, _, hconvert⟩ := exists_native_mixed_of_bounded 1
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbound : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨H, hH, hdense, F, hcorr⟩ := hbounded hp f hf hG
  obtain ⟨W⟩ := hconvert hq f hf H hH hdense F (0, ()) hcorr
  exact ⟨W.mono hbound⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_fixed_mixed_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∀ h ∈ H,
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 x, multiplicativeDerivative f h x * star (M.evalCyclic N i (correlationInput h x))‖ := by
  obtain ⟨A, _, hMixed⟩ := exists_quadratic_native_mixed_correlation
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * Q)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbound : 2 * q ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨W⟩ := hMixed hp f hf hG
  obtain ⟨i, H, _, hH, hdense, hcorr⟩ := W.exists_fixed_quadratic_coordinate
  refine ⟨H, hH, ?_, W.mixed.mono hqC, i, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbound))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hbound)).trans (hcorr h hh)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_corner_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (M.evalCyclic N i (correlationInput h n))‖) ∧
            ∃ b₁ b₂ b₃ : ZMod N → ℂ,
              (∀ x, ‖b₁ x‖ ≤ 1) ∧ (∀ y, ‖b₂ y‖ ≤ 1) ∧ (∀ z, ‖b₃ z‖ ≤ 1) ∧
              Real.exp (-((p + C) ^ C)) ≤
                (𝔼 x : ZMod N, 𝔼 y : ZMod N,
                  M.evalCyclic N i (correlationInput y x) *
                    b₁ x * b₂ y * b₃ (x + y)).re := by
  obtain ⟨A, _, hfixed⟩ := exists_quadratic_fixed_mixed_correlation
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * P)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  classical
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 2 * q ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, hcorr⟩ := hfixed hp f hf hG
  let g (h n : ZMod N) := M.evalCyclic N i (correlationInput h n)
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hindicator : (𝔼 h : ZMod N, if h ∈ H then Real.exp (-q) else 0) =
      (H.card : ℝ) * Real.exp (-q) / N := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  have hmean : Real.exp (-(2 * q)) ≤
      𝔼 h : ZMod N, ‖𝔼 n : ZMod N, multiplicativeDerivative f h n * star (g h n)‖ := by
    calc
      _ = Real.exp (-q) * Real.exp (-q) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (H.card : ℝ) * Real.exp (-q) / N := by
        apply (le_div_iff₀ hN).mpr
        nlinarith [mul_le_mul_of_nonneg_right hdense (Real.exp_nonneg (-q))]
      _ = _ := hindicator.symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        split_ifs with hh
        · exact hcorr h hh
        · exact norm_nonneg _
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hcorner⟩ :=
    exists_correlated_corner f g hf hmean
  refine ⟨H, hH, ?_, M.mono hqC, i, ?_, b₁, b₂, b₃, hb₁, hb₂, hb₃, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg htotal)).trans hcorner

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_exchanged_correlations :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ Q : Finset (ZMod N × ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∀ t ∈ Q, Real.exp (-((p + C) ^ C)) ≤
            (𝔼 x : ZMod N, multiplicativeDerivative (multiplicativeDerivative f t.1) t.2 x *
              star (M.evalCyclic N i (correlationInput t.2 x) *
                star (M.evalCyclic N i (correlationInput t.2 (x + t.1))))).re := by
  obtain ⟨A, _, hfixed⟩ := exists_quadratic_fixed_mixed_correlation
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * P + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  classical
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 3 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, _, hdense, M, i, hcorr⟩ := hfixed hp f hf hG
  let g (h x : ZMod N) := if h ∈ H then M.evalCyclic N i (correlationInput h x) else 0
  have hg (h x : ZMod N) : ‖g h x‖ ≤ 1 := by
    by_cases hh : h ∈ H
    · simp only [g, ite_eq_left hh]
      exact M.norm_eval i _
    · simp only [g, ite_eq_right hh, norm_zero, zero_le_one]
  have hzero (h : ZMod N) (hh : h ∉ H) (x : ZMod N) : g h x = 0 := by
    simp only [g, ite_eq_right hh]
  have hc (h : ZMod N) (hh : h ∈ H) : Real.exp (-q) ≤
      ‖finiteCorrelation Finset.univ (multiplicativeDerivative f h) (g h)‖ := by
    simpa only [g, finiteCorrelation, ite_eq_left hh] using hcorr h hh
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
  refine ⟨Q, hQ, ?_, M.mono hqC, i, ?_⟩
  · have hsize : Real.exp (-q) * Real.exp (-q) ^ 2 / 2 * (N : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      simpa only [ZMod.card] using hQsize
    exact (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans hsize
  · intro t ht
    obtain ⟨hh, hlarge⟩ := hQcorr t ht
    have hder : multiplicativeDerivative (g t.2) t.1 = fun x =>
        M.evalCyclic N i (correlationInput t.2 x) *
          star (M.evalCyclic N i (correlationInput t.2 (x + t.1))) := by
      funext x
      simp only [multiplicativeDerivative, g, ite_eq_left hh]
    have hlarge' := hsmall.trans hlarge
    rw [hder] at hlarge'
    exact hlarge'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_reflected_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (M.evalCyclic N i (correlationInput h n))‖) ∧
            ∃ (n₀ : ZMod N) (b : ZMod N → ℂ), (∀ y, ‖b y‖ ≤ 1) ∧
              Real.exp (-((p + C) ^ C)) ≤
                (𝔼 y : ZMod N, 𝔼 y' : ZMod N,
                  M.evalCyclic N i (correlationInput y (n₀ - y - y')) *
                    star (M.evalCyclic N i (correlationInput y' (n₀ - y - y'))) *
                    b y * star (b y')).re := by
  obtain ⟨A, _, hcorner⟩ := exists_quadratic_corner_model
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * P)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : 2 * q ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, hcorr, b₁, b₂, b₃, hb₁, hb₂, hb₃, hc⟩ := hcorner hp f hf hG
  obtain ⟨z, b, hb, hreflected⟩ := exists_reflected_corner_correlation
    (fun y x => M.evalCyclic N i (correlationInput y x))
    b₁ b₂ b₃ hb₁ hb₂ hb₃ (Real.exp_nonneg (-q)) hc
  have hpower : Real.exp (-q) ^ 2 = Real.exp (-(2 * q)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpower] at hreflected
  refine ⟨H, hH, ?_, M.mono hqC, i, ?_, z, b, hb, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg htotal)).trans hreflected

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_cyclic_antisymmetric :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (M.evalCyclic N i (correlationInput h n))‖) ∧
            ∃ (i' j' : Fin M.outputDim) (a b : ZMod N → ℂ),
              (∀ x, ‖a x‖ ≤ 1) ∧ (∀ y, ‖b y‖ ≤ 1) ∧
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 x : ZMod N, 𝔼 y : ZMod N,
                  star (M.evalCyclic N i' (correlationInput x y)) *
                    M.evalCyclic N j' (correlationInput y x) * a x * b y‖ := by
  obtain ⟨A, _, hreflect⟩ := exists_quadratic_reflected_model
  obtain ⟨B, _, hanti⟩ := exists_integer_antisymmetric_correlation
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let R := 2 * Q + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  let r := 2 * q + 10
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hcost : r + (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hr : 0 ≤ r := hq.trans hqr
  have hqC : q ≤ (p + C) ^ C := by have := pow_nonneg (by positivity : 0 ≤ r + B) B; linarith
  have hfinal : (r + B) ^ B ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, hcorr, z, b, hb, hreflected⟩ := hreflect hp f hf hG
  have heval (k : Fin M.outputDim) (x n : ZMod N) :
      M.eval k (correlationInput (x.val : ℤ) (n.val : ℤ)) = M.evalCyclic N k (correlationInput x n) := by
    apply congrArg (M.eval k)
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  let F (x n : ℤ) := M.eval i (correlationInput x n)
  have hc : Real.exp (-q) ≤ ‖𝔼 x : ZMod N, 𝔼 y : ZMod N,
      F x.val (z - x - y).val * star (F y.val (z - x - y).val) * b x * star (b y)‖ := by
    simpa only [F, heval] using hreflected.trans (Complex.re_le_norm _)
  obtain ⟨k, a₀, b₀, ha₀, hb₀, hunwrapped⟩ := exists_unwrapped_reflected_correlation
    hq F F (fun _ _ => M.norm_eval i _) (fun _ _ => M.norm_eval i _) z b hb hc
  have hpairMean (g : ZMod N → ZMod N → ℂ) :
      (𝔼 u : ZMod N × ZMod N, g u.1 u.2) = 𝔼 x : ZMod N, 𝔼 y : ZMod N, g x y := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  obtain ⟨i', j', a₁, b₁, ha₁, hb₁, hantisymmetric⟩ := hanti (M.mono hqr)
    ((z.val : ℤ) + (k.val : ℤ) * N) i i (Finset.univ : Finset (ZMod N × ZMod N))
    Finset.univ_nonempty (fun u => (u.1.val : ℤ)) (fun u => (u.2.val : ℤ))
    a₀ b₀ ha₀ hb₀ (by
      simpa only [← Finset.univ_product_univ, Finset.expect_product,
        NativeMultidegreeNilcharacter.mono_eval, r, F] using hunwrapped)
  change Fin M.outputDim at i' j'
  change Real.exp (-((r + B) ^ B)) ≤
    ‖𝔼 u : ZMod N × ZMod N,
      star (M.eval i' (correlationInput (u.1.val : ℤ) (u.2.val : ℤ))) *
        M.eval j' (correlationInput (u.2.val : ℤ) (u.1.val : ℤ)) *
        a₁ u.1.val * b₁ u.2.val‖ at hantisymmetric
  rw [hpairMean (fun x y =>
    star (M.eval i' (correlationInput (x.val : ℤ) (y.val : ℤ))) *
      M.eval j' (correlationInput (y.val : ℤ) (x.val : ℤ)) *
      a₁ x.val * b₁ y.val)] at hantisymmetric
  simp_rw [heval] at hantisymmetric
  refine ⟨H, hH, ?_, M.mono hqC, i, ?_, i', j', (fun x => a₁ x.val), (fun y => b₁ y.val),
    (fun x => ha₁ _), (fun y => hb₁ _), ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hfinal)).trans hantisymmetric

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeJointAffineRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem joint_affine_recovery {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (l : I → ℕ) (hl : ∀ i, 0 < l i)
    (ε : I → ℝ) (hε : ∀ i, 0 < ε i) (hsmall : ∀ i, 2 * (l i : ℝ) * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ J' ⊆ H, J'.Nonempty ∧
      δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J'.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (ξ : (Fin r → ℤ) →+ ZMod N)
        (h₀ : ZMod N) (α : I → ℝ) (β : Fin r → I → ℝ),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        (∀ i, α i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
        (∀ j i, β j i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
        ∀ h ∈ J', ∃ x : Fin r → ℤ,
          (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + ξ x ∧
          ∃ q ∈ coordinateDenominatorGrid l, ∀ i,
            |a h i - (α + ∑ j, (x j : ℝ) • β j) i - q i| ≤ 2 * ε i := by
  intro K z δ
  obtain ⟨M, hM, hMsmall, hMerror⟩ := exists_coordinate_rounding_moduli l hl ε hε hsmall
  let _ : ∀ i, NeZero (M i) := fun i => ⟨(hM i).ne'⟩
  obtain ⟨J', hJH, hJ, hsize, r, R, Φ, base, hrank, _hinj, hrepr⟩ :=
    D.variable_graph_affine_model a c M l ε hMsmall hnear
  let ξ := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp Φ
  let ψ := (AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp Φ
  refine ⟨J', hJH, hJ, hsize, r, R, ξ, base.1, variableCoefficientLift l base.2,
    (fun j => variableCoefficientLift l (ψ (Pi.single j 1))), hrank, ?_, ?_, ?_⟩
  · exact variableCoefficientLift_mem_Ico l hl base.2
  · intro j
    exact variableCoefficientLift_mem_Ico l hl (ψ (Pi.single j 1))
  · intro h hh
    obtain ⟨x, hx, heq⟩ := hrepr h hh
    obtain ⟨q, hq, herr⟩ := exists_variable_unrounded_affine l hl base.2 ψ x (a h)
      (congrArg Prod.snd heq)
    exact ⟨x, hx, congrArg Prod.fst heq, q, hq, fun i => (herr i).trans (hMerror i)⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeComparisonLift
noncomputable section
namespace OAI

section

namespace Erdos3

theorem four_projection_petal_add_invariant
    {R I E : Type*} {V : I → Type*} [CommRing R]
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [AddCommGroup E]
    (f : (∀ i, V i) → E) (K : ∀ i, Submodule R (Fin 4 → V i))
    (hK : ∀ z : ∀ i, Fin 4 → V i, (∀ i, z i ∈ K i) → fourFunctionDifference f z = 0)
    (x p : ∀ i, V i) (hx : ∀ i, x i ∈ (K i).map (LinearMap.proj 0))
    (hp : ∀ i, LinearMap.single R (fun _ : Fin 4 => V i) 0 (p i) ∈ K i) :
    f (x + p) = f x := by
  classical
  have hlift (i : I) : ∃ z ∈ K i, z 0 = x i := hx i
  choose z hz hz0 using hlift
  let y (i : I) := z i + LinearMap.single R (fun _ : Fin 4 => V i) 0 (p i)
  have hy (i : I) : y i ∈ K i := (K i).add_mem (hz i) (hp i)
  have hy0 : (fun i => y i 0) = x + p := by
    funext i
    simp only [y, Pi.add_apply, LinearMap.single_apply, Pi.single_eq_same, hz0]
  have hy1 : (fun i => y i 1) = fun i => z i 1 := by
    funext i
    simp [y, LinearMap.single_apply]
  have hy2 : (fun i => y i 2) = fun i => z i 2 := by
    funext i
    simp [y, LinearMap.single_apply]
  have hy3 : (fun i => y i 3) = fun i => z i 3 := by
    funext i
    simp [y, LinearMap.single_apply]
  have h₀ := hK z hz
  have h₁ := hK y hy
  rw [fourFunctionDifference, hy0, hy1, hy2, hy3] at h₁
  rw [fourFunctionDifference, show (fun i => z i 0) = x from funext hz0] at h₀
  simp only [sub_eq_add_neg] at h₀ h₁
  exact add_right_cancel (add_right_cancel (add_right_cancel (h₁.trans h₀.symm)))

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct Matrix NNReal

theorem realifyCoordinateMap_eq_coordinates
    {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (φ : V →ₗ[ℚ] (ι → ℚ)) (x : ℝ ⊗[ℚ] V) :
    realifyCoordinateMap φ x = realRationalCoordinateEquiv (φ.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    funext i
    rw [realifyCoordinateMap_tmul, LinearMap.baseChange_tmul, realRationalCoordinateEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem exists_controlled_subspace_image_section
    {μ ι κ V : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis μ ℚ V) (U : Submodule ℚ V) (v : κ → V)
    (hv : Submodule.span ℚ (Set.range v) = U) (φ : V →ₗ[ℚ] (ι → ℚ))
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ j i, RationalHeightLE (b.repr (v j) i) H)
    (hφH : ∀ j i, RationalHeightLE (φ (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (σ : (ι → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 36) ∧
      (∀ y, σ y ∈ U.baseChange ℝ) ∧
      (∀ x ∈ U.baseChange ℝ,
        realifyCoordinateMap φ (σ (realifyCoordinateMap φ x)) = realifyCoordinateMap φ x) ∧
      (∀ y, ‖(b.baseChange ℝ).equivFun (σ y)‖ ≤
        Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18) * ‖y‖) ∧
      ∀ y ∈ realDenominatorGrid l, (b.baseChange ℝ).equivFun (σ y) ∈ realDenominatorGrid m := by
  classical
  let A : Matrix ι κ ℚ := fun i j => φ (v j) i
  let B : Matrix μ κ ℚ := fun i j => b.repr (v j) i
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH (fun i j => hφH j i)
  let σ := (b.baseChange ℝ).equivFun.symm.toLinearMap.comp
    ((Matrix.mulVecLin (fun i j => (B i j : ℝ))).comp
      (Matrix.mulVecLin (fun i j => (S i j : ℝ))))
  have hσ (y : ι → ℝ) :
      σ y = realGeneratorCombination v ((fun i j => (S i j : ℝ)) *ᵥ y) := by
    apply (b.baseChange ℝ).equivFun.injective
    change (b.baseChange ℝ).equivFun ((b.baseChange ℝ).equivFun.symm
      ((fun i j => (B i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ y))) = _
    rw [LinearEquiv.apply_symm_apply, realGeneratorCombination_coordinates]
  have hcoord (y : ι → ℝ) : (b.baseChange ℝ).equivFun (σ y) =
      (fun i j => (B i j : ℝ)) *ᵥ ((fun i j => (S i j : ℝ)) *ᵥ y) := by
    rw [hσ, realGeneratorCombination_coordinates]
  have hvU (j : κ) : v j ∈ U := hv ▸ Submodule.subset_span (Set.mem_range_self j)
  have hvφ : Submodule.span ℚ (Set.range (fun j => φ (v j))) = U.map φ := by
    rw [← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  have hHp' : (H : ℝ) ≤ Real.exp ((p + 2) ^ 1) :=
    hHp.trans (Real.exp_le_exp.mpr (by simp))
  have hBden : (matrixDenominator B : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    matrixDenominator_le_exp_power B hp 1 hμ hκ
      (fun i j => (Nat.cast_le.mpr (hvH j i).2).trans hHp')
  have hSden := real_image_section_denominator_bound S H l hSH hp hι hκ hHp hlp
  have hfac : ((Fintype.card κ : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power (Fintype.card κ) hp hκ 1 (by decide))
    exact mul_le_mul_of_nonneg_left (add_le_add hHp' le_rfl) (by positivity)
  have hBnorm (y : κ → ℝ) :
      ‖(fun i j => (B i j : ℝ)) *ᵥ y‖ ≤ Real.exp ((p + 2) ^ 3) * ‖y‖ :=
    (norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hvH j i).abs_real_le) y).trans
      (mul_le_mul_of_nonneg_right hfac (norm_nonneg y))
  refine ⟨σ, matrixDenominator B * (matrixDenominator S * l),
    Nat.mul_pos (matrixDenominator_pos B) (Nat.mul_pos (matrixDenominator_pos S) hl),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hBden hSden (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  · intro y
    rw [hσ]
    exact realGeneratorCombination_mem U v hvU _
  · intro x hx
    have himg : realifyCoordinateMap φ x ∈
        LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
      rw [← realRationalCoordinateSpan_eq_image (U.map φ) (fun j => φ (v j)) hvφ,
        realifyCoordinateMap_eq_coordinates]
      refine ⟨φ.baseChange ℝ x, ?_, rfl⟩
      rw [realification_map]
      exact ⟨x, hx, rfl⟩
    rw [hσ, realifyCoordinateMap_eq_coordinates, realGeneratorCombination_map_coordinates]
    exact real_matrix_image_section_apply A S hS _ himg
  · intro y
    rw [hcoord]
    calc
      _ ≤ Real.exp ((p + 2) ^ 3) * ‖(fun i j => (S i j : ℝ)) *ᵥ y‖ := hBnorm _
      _ ≤ Real.exp ((p + 2) ^ 3) * (Real.exp ((p + 2) ^ 18) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (real_image_section_norm_bound S H hSH hp hι hκ hHp y)
          (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]
  · intro y hy
    rw [hcoord]
    exact real_matrix_denominator_grid B _ _ (real_matrix_denominator_grid S l y hy)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realify_basis_coordinates
    {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (b : Basis ι ℚ V) (x : ℝ ⊗[ℚ] V) :
    realifyCoordinateMap b.equivFun.toLinearMap x = (b.baseChange ℝ).equivFun x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    funext i
    rw [realifyCoordinateMap_tmul]
    change a * (b.repr v i : ℝ) = (b.baseChange ℝ).repr (a ⊗ₜ[ℚ] v) i
    rw [Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem exists_controlled_subspace_projector
    {μ κ V : Type*} [Fintype μ] [Fintype κ] [AddCommGroup V] [Module ℚ V]
    (b : Basis μ ℚ V) (U : Submodule ℚ V) (v : κ → V)
    (hv : Submodule.span ℚ (Set.range v) = U) (l : ℕ) (hl : 0 < l)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hvH : ∀ j i, rationalLogHeight (b.repr (v j) i) ≤ p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := p + 1
    ∃ (P : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((q + 2) ^ 3 + (q + 2) ^ 36) ∧
      (∀ x, P x ∈ U.baseChange ℝ) ∧ (∀ x ∈ U.baseChange ℝ, P x = x) ∧
      (∀ x, ‖(b.baseChange ℝ).equivFun (P x)‖ ≤
        Real.exp ((q + 2) ^ 3 + (q + 2) ^ 18) * ‖(b.baseChange ℝ).equivFun x‖) ∧
      ∀ x, (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid l →
        (b.baseChange ℝ).equivFun (P x) ∈ realDenominatorGrid m := by
  intro q
  have hpq : p ≤ q := by dsimp [q]; linarith
  obtain ⟨σ, m, hm, hmp, hσU, hσfix, hσnorm, hσgrid⟩ :=
    exists_controlled_subspace_image_section b U v hv b.equivFun.toLinearMap
      (one_le_ceil_exp p) hl (fun j i => rationalHeightLE_ceil_exp (hvH j i))
      (fun j i => rationalHeightLE_ceil_exp (hvH j i))
      (hp.trans hpq) (hμ.trans hpq) (hμ.trans hpq) (hκ.trans hpq)
      (ceil_exp_le_exp_add_one hp) (hlp.trans (Real.exp_le_exp.mpr hpq))
  let P := σ.comp (b.baseChange ℝ).equivFun.toLinearMap
  refine ⟨P, m, hm, hmp, (fun x => hσU _), ?_, (fun x => hσnorm _), ?_⟩
  · intro x hx
    apply (b.baseChange ℝ).equivFun.injective
    change (b.baseChange ℝ).equivFun (σ ((b.baseChange ℝ).equivFun x)) = _
    simpa only [realify_basis_coordinates] using hσfix x hx
  · intro x hx
    exact hσgrid _ hx

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_logHeight_subspace_image_section
    {μ ι κ V : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis μ ℚ V) (U : Submodule ℚ V) (v : κ → V)
    (hv : Submodule.span ℚ (Set.range v) = U) (φ : V →ₗ[ℚ] (ι → ℚ))
    (l : ℕ) (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hμ : (Fintype.card μ : ℝ) ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hvH : ∀ j i, rationalLogHeight (b.repr (v j) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (φ (b i) j) ≤ p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    let t := (p + 2) ^ 4 + 1
    ∃ (σ : (ι → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((t + 2) ^ 3 + (t + 2) ^ 36) ∧
      (∀ y, σ y ∈ U.baseChange ℝ) ∧
      (∀ x ∈ U.baseChange ℝ,
        realifyCoordinateMap φ (σ (realifyCoordinateMap φ x)) = realifyCoordinateMap φ x) ∧
      (∀ y, ‖(b.baseChange ℝ).equivFun (σ y)‖ ≤
        Real.exp ((t + 2) ^ 3 + (t + 2) ^ 18) * ‖y‖) ∧
      ∀ y ∈ realDenominatorGrid l, (b.baseChange ℝ).equivFun (σ y) ∈ realDenominatorGrid m := by
  intro t
  have hp4 : p ≤ (p + 2) ^ 4 := le_power_budget hp (by decide)
  have hpt : p ≤ t := hp4.trans (le_add_of_nonneg_right (by norm_num))
  have ht : 0 ≤ t := hp.trans hpt
  apply exists_controlled_subspace_image_section b U v hv φ
    (one_le_ceil_exp ((p + 2) ^ 4)) hl _ _ ht (hμ.trans hpt) (hι.trans hpt) (hκ.trans hpt)
    (ceil_exp_le_exp_add_one (by positivity)) (hlp.trans (Real.exp_le_exp.mpr hpt))
  · intro j i
    exact rationalHeightLE_ceil_exp ((hvH j i).trans hp4)
  · intro j i
    apply rationalHeightLE_ceil_exp
    exact linearMap_coordinate_logHeight b (Pi.basisFun ℚ ι) φ hp hμ hφH (v j) (hvH j) i

end Erdos3

end

section

namespace Erdos3.SubspaceFreeLift

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_native_pair_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (L I : Type*) [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] (Fin 2 → L))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 2 → L))] [T2Space (ℝ ⊗[ℚ] (Fin 2 → L))]
      (r d : ℕ) (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure r)
      (S : Fin s → Submodule ℚ (Fin 2 → L))
      (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (hS : ∀ j, S j ≤ (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration.layer (j.val + 1) 0)
      (p : ℝ), 2 ≤ p → T.ComplexityLE p →
      (∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => D.basis)).repr
        (B j a : Fin 2 → L) i) ≤ p) →
      ∀ U : D.UnitVerticalObservable (T.realSubgroup s r) I p,
      let φ := evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS
      ∃ E : RationalFilteredNilmanifold (Algebra S r) s (finrank ℚ (Algebra S r)),
        ∃ Q : E.DegreeRankStructure r,
          Q.filtration = filtration S T.filtration.rank_le_degree ∧
          Q.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
          (∀ i j, rationalLogHeight ((pi (fun _ : Fin 2 => D)).basis.repr
            (φ (E.basis j)) i) ≤ (p + C) ^ C) ∧
          E.lattice ≤ (pi (fun _ : Fin 2 => D)).lattice.comap (mapOfSteps
            (hL := E.filtration.lowerCentralSeries_eq_bot)
            (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot) φ) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S r)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S r) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 E.basis
           ∃ V : E.UnitVerticalObservable (Q.realSubgroup s r) (I × I) ((p + C) ^ C),
             V.frequency = (pairDifferenceFunctional U.frequency).comp φ.toLinearMap ∧
             ∀ i x, V.observable i (QuotientGroup.mk x) =
               U.pairedObservable T i (QuotientGroup.mk (realificationMap
                 (hnil := E.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot) φ x))) := by
  obtain ⟨a, _, hfree⟩ := exists_native_model s
  let K₀ : Polynomial ℕ := (Polynomial.X + 2) ^ 2 +
    (Polynomial.X + (Polynomial.X ^ 2 + Polynomial.X + 3) ^ 2 + 2)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((K₀ + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ _ _ _ _ r d D T S B hS p hp hT hB U φ
  have hp₀ : 0 ≤ p := by linarith
  let P := p + (p ^ 2 + p + 3) ^ 2 + 2
  let K := (p + 2) ^ 2 + P
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hpP : p ≤ P := by dsimp only [P]; nlinarith [sq_nonneg (p ^ 2 + p + 3)]
  have hPK : P ≤ K := le_add_of_nonneg_left (sq_nonneg (p + 2))
  have hGK : (p + 2) ^ 2 ≤ K := le_add_of_nonneg_right hP
  have hK : 0 ≤ K := hP.trans hPK
  have hbound : (K + a) ^ a ≤ (p + C) ^ C := by
    simpa [K₀, K, P, Polynomial.eval₂_pow] using hbudget p hp₀
  let D₂ := pi (fun _ : Fin 2 => D)
  let T₂ := piRank (fun _ : Fin 2 => D) (fun _ => T)
  have hT₂ : T₂.ComplexityLE K :=
    (piRank_complexity (fun _ : Fin 2 => D) (fun _ => T) hp₀
      (by simpa using hp) (fun _ => hT)).mono T₂ hGK
  have hB₂ (j : Fin s) (k : Fin (finrank ℚ (S j))) (i) :
      rationalLogHeight (D₂.basis.repr (B j k : Fin 2 → L) i) ≤ K := by
    change rationalLogHeight ((productFinBasis (fun _ : Fin 2 => D)).repr _ i) ≤ K
    rw [productFinBasis, Basis.repr_reindex_apply]
    exact (hB j k _).trans (hpP.trans hPK)
  obtain ⟨E, Q, hQ, hQc, hcentral, ⟨frame⟩, hmatrix, hlattice, hV⟩ :=
    hfree (Fin 2 → L) (I × I) r _ D₂ T₂ S B hS K hK hT₂ hB₂
      ((U.paired T hp hT.1).mono hPK)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S r)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S r) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, hobs⟩ := hV
  exact ⟨E, Q, hQ, hQc.mono Q hbound, hcentral, ⟨frame.mono hbound⟩,
    (fun i j => (hmatrix i j).trans hbound), hlattice, V.mono hbound, hfreq, hobs⟩

end Erdos3.SubspaceFreeLift

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (e : Basis (Fin (finrank ℚ D.CoefficientFreeLieAlgebra)) ℚ D.CoefficientFreeLieAlgebra)
  {Q : ℝ} (F : FreeCoordinateFrame e Q)

include F

theorem exists_coefficientFreeSpan_projector (hs : 1 ≤ s) (d : Fin s)
    (l : ℕ) (hl : 0 < l) {A : ℝ} (hA : 0 ≤ A) (hQA : Q ≤ A)
    (hdim : (finrank ℚ D.CoefficientFreeLieAlgebra : ℝ) ≤ A)
    (hlA : (l : ℝ) ≤ Real.exp A) :
    let t := A + 1
    ∃ (P : (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) →ₗ[ℝ]
        (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((t + 2) ^ 3 + (t + 2) ^ 36) ∧
      (∀ x, P x ∈ (D.coefficientFreeSpan d).baseChange ℝ) ∧
      (∀ x ∈ (D.coefficientFreeSpan d).baseChange ℝ, P x = x) ∧
      (∀ x, ‖(e.baseChange ℝ).equivFun (P x)‖ ≤
        Real.exp ((t + 2) ^ 3 + (t + 2) ^ 18) * ‖(e.baseChange ℝ).equivFun x‖) ∧
      ∀ x, (e.baseChange ℝ).equivFun x ∈ realDenominatorGrid l →
        (e.baseChange ℝ).equivFun (P x) ∈ realDenominatorGrid m := by
  obtain ⟨c, hc⟩ := D.exists_coefficientFreeSpan_basis e F hs d
  have hcspan : Submodule.span ℚ (Set.range (fun j => (c j : D.CoefficientFreeLieAlgebra))) =
      D.coefficientFreeSpan d := by
    change Submodule.span ℚ (Set.range ((D.coefficientFreeSpan d).subtype ∘ c)) = _
    rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top, Submodule.range_subtype]
  apply exists_controlled_subspace_projector e (D.coefficientFreeSpan d)
    (fun j => (c j : D.CoefficientFreeLieAlgebra)) hcspan l hl hA
  · simpa only [Fintype.card_fin] using hdim
  · have hd : (finrank ℚ (D.coefficientFreeSpan d) : ℝ) ≤
        finrank ℚ D.CoefficientFreeLieAlgebra := by
      exact_mod_cast Submodule.finrank_le (D.coefficientFreeSpan d)
    simpa only [Fintype.card_fin] using hd.trans hdim
  · exact fun j i => (hc j i).trans hQA
  · exact hlA

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def sharedFreeCommonCorrectionBudget (s : ℕ) (q p : ℝ) : ℝ :=
  let Λ := (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
  let t := (q + p + Λ) + 1
  (t + 2) ^ 3 + (t + 2) ^ 36 + Λ

theorem refined_firstProjection_le_common
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (C D : Submodule R V) (hDC : D ≤ C) (K : Submodule R (Fin 4 → V)) :
    (fourRefinedRelation C D K).map (LinearMap.proj 0) ≤ C := by
  rintro v ⟨w, hw, rfl⟩
  exact ((mem_fourCommonModulo C D w).mp (fourRefinedRelation_le_common C D hDC K hw)).1 0

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial CyclicCrootSisask
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_shared_free_filtered_common
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let L := sharedFreeCommonCorrectionBudget s Q P'
    ∃ (m : Fin s → ℕ) (γ e q : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
      ∀ d, 0 < m d ∧ (m d : ℝ) ≤ Real.exp L ∧
        γ d ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ ∧
        γ d ∈ (D.coefficientFreeSpan d).baseChange ℝ ∧
        e d ∈ (D.coefficientFreeSpan d).baseChange ℝ ∧
        q d ∈ (D.coefficientFreeSpan d).baseChange ℝ ∧
        coefficients ξ.log (Finsupp.single () (d.val + 1)) = γ d + e d + q d ∧
        ‖(E.basis.baseChange ℝ).equivFun (e d)‖ ≤ Real.exp L / (N : ℝ) ^ (d.val + 1) ∧
        (E.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (m d) := by
  intro L
  classical
  obtain ⟨l, γ, e, q, hdata⟩ :=
    D.exists_shared_free_common_projection E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
  let A := Q + P' + Λ
  let t := A + 1
  let C := (t + 2) ^ 3 + (t + 2) ^ 18
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hΛ : 0 ≤ Λ := pow_nonneg (add_nonneg hP' (Nat.cast_nonneg _)) _
  have hA : 0 ≤ A := add_nonneg (add_nonneg hQ hP') hΛ
  have hQA : Q ≤ A := (le_add_of_nonneg_right hP').trans (le_add_of_nonneg_right hΛ)
  have hPA : P' ≤ A := (le_add_of_nonneg_left hQ).trans (le_add_of_nonneg_right hΛ)
  have hΛA : Λ ≤ A := le_add_of_nonneg_left (add_nonneg hQ hP')
  have hprojectors (d : Fin s) :
      ∃ (P : (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) →ₗ[ℝ]
          (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)) (m : ℕ),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((t + 2) ^ 3 + (t + 2) ^ 36) ∧
        (∀ x, P x ∈ (D.coefficientFreeSpan d).baseChange ℝ) ∧
        (∀ x ∈ (D.coefficientFreeSpan d).baseChange ℝ, P x = x) ∧
        (∀ x, ‖(E.basis.baseChange ℝ).equivFun (P x)‖ ≤
          Real.exp C * ‖(E.basis.baseChange ℝ).equivFun x‖) ∧
        ∀ x, (E.basis.baseChange ℝ).equivFun x ∈ realDenominatorGrid (l d) →
          (E.basis.baseChange ℝ).equivFun (P x) ∈ realDenominatorGrid m := by
    exact D.exists_coefficientFreeSpan_projector E.basis F (by omega) d
      (l d) (hdata d).1 hA hQA ((hT.1.1.trans hQP').trans hPA)
      ((hdata d).2.1.trans (Real.exp_le_exp.mpr hΛA))
  choose P m hm hmb hPU hPfix hPnorm hPgrid using hprojectors
  have ht : 0 ≤ t := add_nonneg hA zero_le_one
  have h18 : (t + 2) ^ 18 ≤ (t + 2) ^ 36 := pow_le_pow_right₀ (by linarith only [ht]) (by decide)
  have hL : L = (t + 2) ^ 3 + (t + 2) ^ 36 + Λ := rfl
  have hCL : C + Λ ≤ L := add_le_add (add_le_add (le_refl ((t + 2) ^ 3)) h18) (le_refl Λ)
  refine ⟨m, γ, (fun d => P d (e d)), (fun d => P d (q d)), ?_⟩
  intro d
  obtain ⟨_hl, _hlb, hγ, heq, herr, hgrid⟩ := hdata d
  have hγC : γ d ∈ (D.coefficientFreeSpan d).baseChange ℝ :=
    Submodule.baseChange_mono ℝ
      (refined_firstProjection_le_common _ _ (D.dependentFreeSpan_le_coefficientFreeSpan d) _) hγ
  have hξC : coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.coefficientFreeSpan d).baseChange ℝ :=
    Submodule.baseChange_mono ℝ (D.commonFreeSpan_le_coefficientFreeSpan d) (hξ d)
  have hsum : e d + q d ∈ (D.coefficientFreeSpan d).baseChange ℝ := by
    have hh : e d + q d = coefficients ξ.log (Finsupp.single () (d.val + 1)) - γ d := by
      rw [heq]
      abel
    rw [hh]
    exact ((D.coefficientFreeSpan d).baseChange ℝ).sub_mem hξC hγC
  have hsumfix := hPfix d (e d + q d) hsum
  rw [map_add] at hsumfix
  refine ⟨hm d, (hmb d).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hΛ)),
    hγ, hγC, hPU d _, hPU d _, ?_, ?_, hPgrid d _ hgrid⟩
  · calc
      _ = γ d + (e d + q d) := by rw [heq, add_assoc]
      _ = γ d + (P d (e d) + P d (q d)) := by rw [hsumfix]
      _ = _ := (add_assoc _ _ _).symm
  · calc
      _ ≤ Real.exp C * ‖(E.basis.baseChange ℝ).equivFun (e d)‖ := hPnorm d _
      _ ≤ Real.exp C * (Real.exp Λ / (N : ℝ) ^ (d.val + 1)) :=
        mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le
      _ = Real.exp (C + Λ) / (N : ℝ) ^ (d.val + 1) := by rw [← mul_div_assoc, ← Real.exp_add]
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hCL) (pow_nonneg (Nat.cast_nonneg N) _)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.comparison_space_top_frequency
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (z : Fin n → Fin 2 → D.CoefficientFreeLieAlgebra)
    (hz : ∀ i, z i ∈ petalComparisonSpace
      ((fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
        (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map (LinearMap.proj 0))
      (fourPetalSpace (D.dependentFreeSpan (d i))
        (fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
          (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩)))
      (D.coefficientFreeFiltration.layer ((d i).val + 1) 2)) :
    pairDifferenceFunctional (B.freeFrequency D) (lieTreeEval z a) = 0 := by
  have hC (j : Fin s) :
      (fourRefinedRelation (D.coefficientFreeSpan j) (D.dependentFreeSpan j)
        (D'.coefficientFourSpace ⟨j.val + 1, by omega⟩)).map (LinearMap.proj 0) ≤
          D.coefficientFreeFiltration.layer (j.val + 1) 1 :=
    (refined_firstProjection_le_common _ _ (D.dependentFreeSpan_le_coefficientFreeSpan j) _).trans
      (D.coefficientFreeSpan_le_layer j)
  apply petalComparisonSpace_top_tree D.coefficientFreeFiltration (fun i => (d i).val + 1)
    _ _ (fun i => hC (d i))
    (fun i => (fourPetalSpace_le_first _ _).trans (hC (d i))) (B.freeFrequency D) a hd hr _ z hz
  intro c p hc hp
  apply four_projection_petal_add_invariant
    (fun x => B.freeFrequency D (lieTreeEval x a))
    (fun i => fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
      (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩))
    (B.correlation_refined_four_identity D E T hbQ hT V g hg D' hfreq n d a hd hr) c p hc
  exact fun i => ((mem_fourPetalSpace _ _ _).mp (hp i)).2

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

noncomputable def comparisonCoefficientSpace (d : Fin s) :
    Submodule ℚ (Fin 2 → D.CoefficientFreeLieAlgebra) :=
  petalComparisonSpace
    ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0))
    (fourPetalSpace (D.dependentFreeSpan d)
      (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)))
    (D.coefficientFreeFiltration.layer (d.val + 1) 2)

theorem comparisonCoefficientSpace_le_layer
    (hTfil : T.filtration = D.coefficientFreeFiltration) (d : Fin s) :
    D.comparisonCoefficientSpace E T hbQ hT V g hg D' d ≤
      (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration.layer
        (d.val + 1) 0 := by
  have hC : (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0) ≤
      D.coefficientFreeFiltration.layer (d.val + 1) 1 :=
    (refined_firstProjection_le_common _ _ (D.dependentFreeSpan_le_coefficientFreeSpan d) _).trans
      (D.coefficientFreeSpan_le_layer d)
  change petalComparisonSpace _ _ _ ≤
    Submodule.pi Set.univ (fun _ : Fin 2 => T.filtration.layer (d.val + 1) 0)
  rw [hTfil, D.coefficientFreeFiltration.rank_zero_eq_one]
  exact petalComparisonSpace_le_pi _ _ _ _ hC
    ((fourPetalSpace_le_first _ _).trans hC)
    (D.coefficientFreeFiltration.lex_antitone (Or.inr ⟨rfl, by omega⟩))

include F in
theorem exists_comparisonCoefficientBases
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') :
    ∃ B : ∀ d : Fin s, Basis (Fin (finrank ℚ
        (D.comparisonCoefficientSpace E T hbQ hT V g hg D' d))) ℚ
        (D.comparisonCoefficientSpace E T hbQ hT V g hg D' d),
      ∀ d a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
        (B d a : Fin 2 → D.CoefficientFreeLieAlgebra) i) ≤ sharedFreeComparisonBasisBudget Q P' := by
  classical
  choose B hB using fun d => D.exists_sharedFreeComparisonSpace_basis E T hbQ hT F V g hg D'
    hTfil hs hP' hQP' d
  exact ⟨B, hB⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def nativePairModelConstant (s : ℕ) : ℕ :=
  (SubspaceFreeLift.exists_native_pair_model.{0, 0} s).choose

noncomputable def sharedFreeComparisonModelBudget (s : ℕ) (q p : ℝ) : ℝ :=
  (q + 2 + sharedFreeComparisonBasisBudget q p + nativePairModelConstant s) ^ nativePairModelConstant s

theorem sharedFreeComparisonBasisBudget_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    0 ≤ sharedFreeComparisonBasisBudget q p := by
  have hA := add_nonneg hq (fourRefinementBasisBudget_nonneg
    (add_nonneg hq (coefficientFourHeightBudget_nonneg hp)))
  exact add_nonneg hA (preimageBasisBudget_nonneg (mul_nonneg (by norm_num) hA))

theorem exists_sharedFreeComparisonModelBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeComparisonModelBudget s q p ≤ (p + C) ^ C := by
  obtain ⟨b, _, hb⟩ := exists_sharedFreeComparisonBasisBudget_bound
  let a := nativePairModelConstant s
  let K : Polynomial ℕ := Polynomial.X + 2 + (Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((K + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hsmall : q + 2 + sharedFreeComparisonBasisBudget q p + a ≤
      p + 2 + (p + b) ^ b + a := by linarith [hb q p hq hqp hp]
  have hzero : 0 ≤ q + 2 + sharedFreeComparisonBasisBudget q p + a := by
    have := sharedFreeComparisonBasisBudget_nonneg hq hp
    positivity
  apply (pow_le_pow_left₀ hzero hsmall a).trans
  simpa [K, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

private theorem comparison_model_bound {L I : Type}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s r d : ℕ} (E : RationalFilteredNilmanifold L s d) (T : E.DegreeRankStructure r)
    (S : Fin s → Submodule ℚ (Fin 2 → L))
    (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
    (hS : ∀ j, S j ≤ (piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration.layer (j.val + 1) 0)
    (K : ℝ) (h2 : 2 ≤ K) (hT : T.ComplexityLE K)
    (hB : ∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
      (B j a : Fin 2 → L) i) ≤ K)
    {Q : ℝ} (V : E.UnitVerticalObservable (T.realSubgroup s r) I Q) (hQK : Q ≤ K)
    (pM : ℝ) (hM : (K + nativePairModelConstant s) ^ nativePairModelConstant s = pM) :
      let φ := SubspaceFreeLift.evaluation S B (piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS
      ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S r) s
          (finrank ℚ (SubspaceFreeLift.Algebra S r)),
        ∃ U : M.DegreeRankStructure r,
          U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
          U.ComplexityLE pM ∧ IsCentralLieBasis M.basis ∧
          Nonempty (FreeCoordinateFrame M.basis pM) ∧
          (∀ i j, rationalLogHeight ((pi (fun _ : Fin 2 => E)).basis.repr
            (φ (M.basis j)) i) ≤ pM) ∧
          M.lattice ≤ (pi (fun _ : Fin 2 => E)).lattice.comap (mapOfSteps
            (hL := M.filtration.lowerCentralSeries_eq_bot)
            (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 M.basis
           ∃ Z : M.UnitVerticalObservable (U.realSubgroup s r)
               (I × I) pM,
             Z.frequency = (pairDifferenceFunctional V.frequency).comp φ.toLinearMap ∧
             ∀ i x, Z.observable i (QuotientGroup.mk x) =
               V.pairedObservable T i (QuotientGroup.mk (realificationMap
                 (hnil := M.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ x))) := by
  subst pM
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (Pi.basis (fun _ : Fin 2 => E.basis))
  exact (SubspaceFreeLift.exists_native_pair_model.{0, 0} s).choose_spec.2
    L I r d E T S B hS K h2 hT hB (V.mono hQK)

include F

theorem exists_native_comparison_model
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    ∃ B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j),
      (∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
        (B j a : Fin 2 → D.CoefficientFreeLieAlgebra) i) ≤ sharedFreeComparisonBasisBudget Q P') ∧
      let φ := SubspaceFreeLift.evaluation S B (piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS
      ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S r) s
          (finrank ℚ (SubspaceFreeLift.Algebra S r)),
        ∃ U : M.DegreeRankStructure r,
          U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
          U.ComplexityLE (sharedFreeComparisonModelBudget s Q P') ∧ IsCentralLieBasis M.basis ∧
          Nonempty (FreeCoordinateFrame M.basis (sharedFreeComparisonModelBudget s Q P')) ∧
          (∀ i j, rationalLogHeight ((pi (fun _ : Fin 2 => E)).basis.repr
            (φ (M.basis j)) i) ≤ sharedFreeComparisonModelBudget s Q P') ∧
          M.lattice ≤ (pi (fun _ : Fin 2 => E)).lattice.comap (mapOfSteps
            (hL := M.filtration.lowerCentralSeries_eq_bot)
            (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 M.basis
           ∃ Z : M.UnitVerticalObservable (U.realSubgroup s r)
               (Fin W.family.outputDim × Fin W.family.outputDim) (sharedFreeComparisonModelBudget s Q P'),
             Z.frequency = (pairDifferenceFunctional V.frequency).comp φ.toLinearMap ∧
             ∀ i x, Z.observable i (QuotientGroup.mk x) =
               V.pairedObservable T i (QuotientGroup.mk (realificationMap
                 (hnil := M.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ x))) := by
  intro S hS
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hH := sharedFreeComparisonBasisBudget_nonneg hQ hP'
  let K := Q + 2 + sharedFreeComparisonBasisBudget Q P'
  have h2 : 2 ≤ K :=
    (le_add_of_nonneg_left hQ).trans (le_add_of_nonneg_right hH)
  have hQK : Q ≤ K :=
    (le_add_of_nonneg_right zero_le_two).trans (le_add_of_nonneg_right hH)
  have hHK : sharedFreeComparisonBasisBudget Q P' ≤ K :=
    le_add_of_nonneg_left (add_nonneg hQ zero_le_two)
  obtain ⟨B, hB⟩ := D.exists_comparisonCoefficientBases E T hbQ hT F V g hg D' hTfil hs hP' hQP'
  refine ⟨B, hB, ?_⟩
  exact comparison_model_bound E T S B hS K h2 (hT.mono T hQK)
    (fun j a i => (hB j a i).trans hHK) V hQK (sharedFreeComparisonModelBudget s Q P') rfl

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem exists_native_factored_comparison_orbit
    (hTfil : T.filtration = D.coefficientFreeFiltration) (hs : 1 ≤ s)
    (A K U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA0 : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 A = 1)
    (hK0 : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 K = 1)
    (hU0 : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 U = 1)
    (hA : ∀ d : Fin s, coefficients A.log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hK : ∀ d : Fin s, coefficients K.log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    let a : Fin 2 → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1) := ![A * K * U, A]
    ∀ (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S r) s
        (finrank ℚ (SubspaceFreeLift.Algebra S r))) (Q' : M.DegreeRankStructure r),
      Q'.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree →
      let φ := SubspaceFreeLift.evaluation S B
        (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS
      ∃ u : M.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
        M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
        (∀ j : Fin s, coefficients u.log (Finsupp.single () (j.val + 1)) ∈
          (SubspaceFreeLift.generatorSpan S r j).baseChange ℝ) ∧
        ∀ i x, RationalFilteredNilmanifold.productProjectionHom (fun _ : Fin 2 => E) i
          (NilpotentLieBCHGroup.realificationMap (hnil := M.filtration.lowerCentralSeries_eq_bot)
            (hM := (RationalFilteredNilmanifold.pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ
            (M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u)) =
          E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (a i) := by
  intro S hS a B M Q' hQ' φ
  apply SubspaceFreeLift.exists_native_pair_orbit E T S B hS M Q' hQ' a
  · intro i
    fin_cases i
    · change E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A * K * U) = 1
      rw [map_mul, map_mul, hA0, hK0, hU0, mul_one, mul_one]
    · exact hA0
  · intro j
    have h := D.paired_affine_orbit_coefficient_mem_comparison E T hbQ hT V g hg D'
      hTfil hs A K U hA hK hU j
    have heq : (fun i => coefficients (a i).log (Finsupp.single () (j.val + 1))) =
        ![coefficients (A * K * U).log (Finsupp.single () (j.val + 1)),
          coefficients A.log (Finsupp.single () (j.val + 1))] := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact h

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuadraticAntisymmetricBox
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_antisymmetric_box :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) ((p + C) ^ C),
          ∃ i : Fin M.outputDim,
            (∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (M.evalCyclic N i (correlationInput h n))‖) ∧
            ∃ i' j' : Fin M.outputDim,
              Real.exp (-((p + C) ^ C)) ≤
                (finiteBoxCorrelation (fun x y : ZMod N =>
                  star (M.evalCyclic N i' (correlationInput x y)) *
                    M.evalCyclic N j' (correlationInput y x))).re := by
  obtain ⟨A, _, hanti⟩ := exists_quadratic_cyclic_antisymmetric
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (4 * Q)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : 4 * q ≤ (p + C) ^ C := by
    simpa [Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hdense, M, i, hcorr, i', j', a, b, ha, hb, hpair⟩ := hanti hp f hf hG
  let K (x y : ZMod N) :=
    star (M.evalCyclic N i' (correlationInput x y)) * M.evalCyclic N j' (correlationInput y x)
  have hbox : Real.exp (-q) ^ 4 ≤ (finiteBoxCorrelation K).re :=
    (pow_le_pow_left₀ (Real.exp_nonneg _) hpair 4).trans
      (norm_weighted_pair_mean_pow_four_le_box K a b ha hb)
  have hpower : Real.exp (-q) ^ 4 = Real.exp (-(4 * q)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpower] at hbox
  refine ⟨H, hH, ?_, M.mono hqC, i, ?_, i', j', ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hcorr h hh)
  · exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hbox

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreewiseProperAffineRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem degreewise_proper_affine_recovery {B : Type*} [Fintype B] {I : B → Type*}
    [∀ d, Fintype (I d)] (hP : 0 ≤ P) (a : ZMod N → ∀ d, I d → ℝ) (c : ∀ d, I d → ℝ)
    (l : B → ℕ) (hl : ∀ d, 0 < l d) (ε : B → ℝ) (hε : ∀ d, 0 < ε d)
    (hsmall : ∀ d, 2 * (l d : ℝ) * ε d ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∀ d, ∃ q ∈ realDenominatorGrid (l d),
      ‖c d + (a (rankQuadrupleParameters t 1) d + a (rankQuadrupleParameters t 2) d -
        a (rankQuadrupleParameters t 0) d - a (rankQuadrupleParameters t 3) d) - q‖ ≤ ε d) :
    let n := Fintype.card (Σ d, I d)
    ∃ J' ⊆ H, J'.Nonempty ∧
      Real.exp (-properAffineRecoveryLogLoss P n) * H.card ≤ (J'.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (ξ : (Fin r → ℤ) →+ ZMod N)
        (h₀ : ZMod N) (α : ∀ d, I d → ℝ) (β : Fin r → ∀ d, I d → ℝ),
        (r : ℝ) ≤ properAffineRankBound P n ∧
        Set.InjOn ξ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        (∀ d i, α d i ∈ Set.Ico (0 : ℝ) (1 / l d)) ∧
        (∀ j d i, β j d i ∈ Set.Ico (0 : ℝ) (1 / l d)) ∧
        ∀ h ∈ J', ∃ x : Fin r → ℤ,
          (∀ j, |x j| ≤ (R j : ℤ)) ∧ h = h₀ + ξ x ∧
          ∀ d, ∃ q ∈ realDenominatorGrid (l d),
            ‖a h d - (α d + ∑ j, (x j : ℝ) • β j d) - q‖ ≤ 2 * ε d := by
  intro n
  let a' : ZMod N → (Σ d, I d) → ℝ := fun h i => a h i.1 i.2
  let c' : (Σ d, I d) → ℝ := fun i => c i.1 i.2
  let l' : (Σ d, I d) → ℕ := fun i => l i.1
  let ε' : (Σ d, I d) → ℝ := fun i => ε i.1
  have hnear' : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l',
      ∀ i, |c' i + (a' (rankQuadrupleParameters t 1) i + a' (rankQuadrupleParameters t 2) i -
        a' (rankQuadrupleParameters t 0) i - a' (rankQuadrupleParameters t 3) i) - q i| ≤ ε' i := by
    intro t ht
    choose q hq he using hnear t ht
    have hq' : ∀ d, ∃ v : I d → ℤ, ∀ i, (v i : ℝ) = (l d : ℝ) * q d i := by
      intro d
      obtain ⟨v, hv⟩ := hq d
      exact ⟨v, fun i => congrFun hv i⟩
    choose v hv using hq'
    refine ⟨fun i => q i.1 i.2, ⟨fun i => v i.1 i.2, fun i => hv i.1 i.2⟩, ?_⟩
    intro i
    have hi := (norm_le_pi_norm (c i.1 +
      (a (rankQuadrupleParameters t 1) i.1 + a (rankQuadrupleParameters t 2) i.1 -
        a (rankQuadrupleParameters t 0) i.1 - a (rankQuadrupleParameters t 3) i.1) - q i.1)
      i.2).trans (he i.1)
    simpa only [a', c', ε', Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] using hi
  obtain ⟨M, _hM, _hMsmall, _hMerror, J₀, hJ₀H, _hJ₀, _hsize₀, r, R, Φ,
      hrank, _hvolume, J', hJ'J₀, hJ, _hretain, hsize, _hscale, base, hproper, hα, hβ, hrepr⟩ :=
    D.proper_affine_graph_recovery hP a' c' l' (fun i => hl i.1) ε' (fun i => hε i.1)
      (fun i => hsmall i.1) hnear'
  let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J₀.card + 1
  let R' := fun i => R i / (2 * k)
  let reduce := FreimanModel.variableIntegerGraphReduction N M
  let ξ := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
  let ψ := (AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
  let α := variableCoefficientLift l' (reduce base).2
  let β := fun j => variableCoefficientLift l' (ψ (Pi.single j 1))
  have hinj : Set.InjOn ξ {x | ∀ i, |x i| ≤ (R' i : ℤ)} := by
    intro x hx y hy hxy
    exact hproper ((mem_centeredIntegerBox R' x).mpr hx)
      ((mem_centeredIntegerBox R' y).mpr hy) hxy
  refine ⟨J', hJ'J₀.trans hJ₀H, hJ, hsize, r, R', ξ, (reduce base).1,
    (fun d i => α ⟨d, i⟩), (fun j d i => β j ⟨d, i⟩), hrank, hinj,
    (fun d i => hα ⟨d, i⟩), (fun j d i => hβ j ⟨d, i⟩), ?_⟩
  intro h hh
  obtain ⟨x, hx, hspace, _hgraph, q, hq, he⟩ := hrepr h hh
  obtain ⟨v, hv⟩ := hq
  refine ⟨x, hx, hspace, ?_⟩
  intro d
  refine ⟨fun i => q ⟨d, i⟩, ⟨fun i => v ⟨d, i⟩, funext (fun i => hv ⟨d, i⟩)⟩, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (hε d).le)).mpr
  intro i
  simpa only [a', ε', Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Real.norm_eq_abs] using he ⟨d, i⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreewiseAffineRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem degreewise_affine_recovery {B : Type*} [Fintype B] {I : B → Type*}
    [∀ d, Fintype (I d)] (a : ZMod N → ∀ d, I d → ℝ) (c : ∀ d, I d → ℝ)
    (l : B → ℕ) (hl : ∀ d, 0 < l d) (ε : B → ℝ) (hε : ∀ d, 0 < ε d)
    (hsmall : ∀ d, 2 * (l d : ℝ) * ε d ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∀ d, ∃ q ∈ realDenominatorGrid (l d),
      ‖c d + (a (rankQuadrupleParameters t 1) d + a (rankQuadrupleParameters t 2) d -
        a (rankQuadrupleParameters t 0) d - a (rankQuadrupleParameters t 3) d) - q‖ ≤ ε d) :
    let n := Fintype.card (Σ d, I d)
    let K := Real.exp (P + 13 * n)
    let z := roundedModelLogBudget P n
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ J' ⊆ H, J'.Nonempty ∧
      δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (n + 2) * (J'.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (ξ : (Fin r → ℤ) →+ ZMod N)
        (h₀ : ZMod N) (α : ∀ d, I d → ℝ) (β : Fin r → ∀ d, I d → ℝ),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        (∀ d i, α d i ∈ Set.Ico (0 : ℝ) (1 / l d)) ∧
        (∀ j d i, β j d i ∈ Set.Ico (0 : ℝ) (1 / l d)) ∧
        ∀ h ∈ J', ∃ x : Fin r → ℤ,
          (∀ j, |x j| ≤ (R j : ℤ)) ∧ h = h₀ + ξ x ∧
          ∀ d, ∃ q ∈ realDenominatorGrid (l d),
            ‖a h d - (α d + ∑ j, (x j : ℝ) • β j d) - q‖ ≤ 2 * ε d := by
  intro n K z δ
  let a' : ZMod N → (Σ d, I d) → ℝ := fun h i => a h i.1 i.2
  let c' : (Σ d, I d) → ℝ := fun i => c i.1 i.2
  let l' : (Σ d, I d) → ℕ := fun i => l i.1
  let ε' : (Σ d, I d) → ℝ := fun i => ε i.1
  have hnear' : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l',
      ∀ i, |c' i + (a' (rankQuadrupleParameters t 1) i + a' (rankQuadrupleParameters t 2) i -
        a' (rankQuadrupleParameters t 0) i - a' (rankQuadrupleParameters t 3) i) - q i| ≤ ε' i := by
    intro t ht
    choose q hq he using hnear t ht
    have hq' : ∀ d, ∃ v : I d → ℤ, ∀ i, (v i : ℝ) = (l d : ℝ) * q d i := by
      intro d
      obtain ⟨v, hv⟩ := hq d
      exact ⟨v, fun i => congrFun hv i⟩
    choose v hv using hq'
    refine ⟨fun i => q i.1 i.2, ⟨fun i => v i.1 i.2, fun i => hv i.1 i.2⟩, ?_⟩
    intro i
    have hi := (norm_le_pi_norm (c i.1 +
      (a (rankQuadrupleParameters t 1) i.1 + a (rankQuadrupleParameters t 2) i.1 -
        a (rankQuadrupleParameters t 0) i.1 - a (rankQuadrupleParameters t 3) i.1) - q i.1)
      i.2).trans (he i.1)
    simpa only [a', c', ε', Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] using hi
  obtain ⟨J', hJH, hJ, hsize, r, R, ξ, h₀, α, β, hrank, hα, hβ, hrepr⟩ :=
    D.joint_affine_recovery a' c' l' (fun i => hl i.1) ε' (fun i => hε i.1)
      (fun i => hsmall i.1) hnear'
  refine ⟨J', hJH, hJ, hsize, r, R, ξ, h₀, (fun d i => α ⟨d, i⟩),
    (fun j d i => β j ⟨d, i⟩), hrank, (fun d i => hα ⟨d, i⟩),
    (fun j d i => hβ j ⟨d, i⟩), ?_⟩
  intro h hh
  obtain ⟨x, hx, hspace, q, hq, he⟩ := hrepr h hh
  obtain ⟨v, hv⟩ := hq
  refine ⟨x, hx, hspace, ?_⟩
  intro d
  refine ⟨fun i => q ⟨d, i⟩, ⟨fun i => v ⟨d, i⟩, funext (fun i => hv ⟨d, i⟩)⟩, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (hε d).le)).mpr
  intro i
  simpa only [a', ε', Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Real.norm_eq_abs] using he ⟨d, i⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SharedFreeComparisonKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.comparison_free_top_frequency
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B.freeFrequency D) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    ∀ (J : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (x : SubspaceFreeLift.Algebra S r),
      x ∈ (SubspaceFreeLift.filtration S T.filtration.rank_le_degree).layer s r →
      pairDifferenceFunctional V.frequency
        (SubspaceFreeLift.evaluation S J
          (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS x) = 0 := by
  intro S hS J x hx
  apply FreeDegreeRankLieAlgebra.lift_top_frequency_zero
    (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration
    (SubspaceFreeLift.weight S) (SubspaceFreeLift.weight_pos S)
    (fun a => (J a.1 a.2).val) (fun a => hS a.1 (J a.1 a.2).property)
    (pairDifferenceFunctional V.frequency) _ hx
  intro a hd hr
  classical
  let e := Fintype.equivFin (SubspaceFreeLift.Alphabet S)
  let d : Fin (Fintype.card (SubspaceFreeLift.Alphabet S)) → Fin s := fun i => (e.symm i).1
  let z : Fin (Fintype.card (SubspaceFreeLift.Alphabet S)) → Fin 2 → D.CoefficientFreeLieAlgebra :=
    fun i => (J (e.symm i).1 (e.symm i).2).val
  have hd' : lieTreeWeight (fun i => (d i).val + 1) (FreeMagma.map e a) = s := by
    have heq : (fun i => (d i).val + 1) ∘ e = SubspaceFreeLift.weight S := by
      funext i
      change (e.symm (e i)).1.val + 1 = i.1.val + 1
      rw [e.symm_apply_apply]
    rw [lieTreeWeight_relabel, heq]
    exact hd
  have hr' : (FreeMagma.map e a).length = r := (lieTreeLength_relabel e a).trans hr
  have hz : ∀ i, z i ∈ S (d i) := fun i => (J (e.symm i).1 (e.symm i).2).property
  have h := B.comparison_space_top_frequency D E T hbQ hT V g hg D' hfreq
    (Fintype.card (SubspaceFreeLift.Alphabet S)) d (FreeMagma.map e a) hd' hr' z hz
  have heq : z ∘ e = (fun a : SubspaceFreeLift.Alphabet S => (J a.1 a.2).val) := by
    funext i
    change (J (e.symm (e i)).1 (e.symm (e i)).2).val = (J i.1 i.2).val
    rw [e.symm_apply_apply]
  rw [lieTreeEval_relabel, heq] at h
  rw [hfreq]
  exact h

theorem CoefficientBases.native_comparison_frequency_zero
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B.freeFrequency D) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    ∀ (J : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S r) s
        (finrank ℚ (SubspaceFreeLift.Algebra S r))) (U : M.DegreeRankStructure r),
      U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree →
      ∀ η : SubspaceFreeLift.Algebra S r →ₗ[ℚ] ℚ,
        η = (pairDifferenceFunctional V.frequency).comp
          (SubspaceFreeLift.evaluation S J
            (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS).toLinearMap →
        ∀ x ∈ U.filtration.layer s r, η x = 0 := by
  intro S hS J M U hU η hη x hx
  rw [hη]
  change pairDifferenceFunctional V.frequency (SubspaceFreeLift.evaluation S J _ hS x) = 0
  apply B.comparison_free_top_frequency D E T hbQ hT V g hg D' hTfil hfreq J x
  simpa only [hU] using hx

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

