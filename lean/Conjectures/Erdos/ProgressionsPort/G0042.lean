import Conjectures.Erdos.ProgressionsPort.G0035
import Conjectures.Erdos.ProgressionsPort.G0038

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.SamplingRankProjectedContainment
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def HasLayerSamplingRank {I J : Type*} [Fintype J]
    (h : ℕ) (T : I → ℝ) (R : ℝ) (W : Submodule ℝ (J → ℝ))
    (p : VectorPolynomial I ℝ (J → ℝ)) : Prop :=
  ∀ a : J → ℤ, (∀ j, |(a j : ℝ)| ≤ R) →
    (∃ w : W, (∑ j, (a j : ℝ) * w.val j) ≠ 0) →
    ¬ PolynomialRationalApproximation T R
      (MvPolynomial.homogeneousComponent h (VectorPolynomial.integerRowPolynomial a p))

theorem HasLayerSamplingRank.not_approximation {I J : Type*} [Fintype J]
    {h : ℕ} {T : I → ℝ} {R : ℝ} {W : Submodule ℝ (J → ℝ)}
    {p : VectorPolynomial I ℝ (J → ℝ)} (hrank : HasLayerSamplingRank h T R W p)
    (hp : VectorPolynomial.Homogeneous h p) (a : J → ℤ)
    (ha : ∀ j, |(a j : ℝ)| ≤ R) (hw : ∃ w : W, (∑ j, (a j : ℝ) * w.val j) ≠ 0) :
    ¬ PolynomialRationalApproximation T R (VectorPolynomial.integerRowPolynomial a p) := by
  have hn := hrank a ha hw
  rwa [MvPolynomial.homogeneousComponent_eq_self
    (VectorPolynomial.integerRowPolynomial_homogeneous a p hp)] at hn

end Erdos3

end

section

namespace Erdos3

theorem VectorPolynomial.integerRowPolynomial_homogeneousPart {I J : Type*} [Fintype J]
    (a : J → ℤ) (h : ℕ) (p : VectorPolynomial I ℝ (J → ℝ)) :
    VectorPolynomial.integerRowPolynomial a (VectorPolynomial.homogeneousPart h p) =
      MvPolynomial.homogeneousComponent h (VectorPolynomial.integerRowPolynomial a p) :=
  VectorPolynomial.coordinate_homogeneousPart _ h p

theorem hasLayerSamplingRank_homogeneousPart_iff {I J : Type*} [Fintype J]
    (h : ℕ) (T : I → ℝ) (R : ℝ) (W : Submodule ℝ (J → ℝ))
    (p : VectorPolynomial I ℝ (J → ℝ)) :
    HasLayerSamplingRank h T R W (VectorPolynomial.homogeneousPart h p) ↔
      HasLayerSamplingRank h T R W p := by
  unfold HasLayerSamplingRank
  simp only [VectorPolynomial.integerRowPolynomial_homogeneousPart,
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous h _)]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

variable {I J : Type*} [Fintype J]

noncomputable def samplingRankProjection (a : J → ℤ) (e : J → ℝ) :
    (J → ℝ) →ₗ[ℝ] (J → ℝ) :=
  LinearMap.id - (integerRowLinear a).smulRight e

@[simp] theorem samplingRankProjection_apply (a : J → ℤ) (e v : J → ℝ) :
    samplingRankProjection a e v = v - integerRowLinear a v • e := rfl

theorem samplingRankProjection_mem (a : J → ℤ) (e : J → ℝ)
    (W : Submodule ℝ (J → ℝ)) (he : e ∈ W) (hae : integerRowLinear a e = 1)
    {v : J → ℝ} (hv : v ∈ W) :
    samplingRankProjection a e v ∈ W ⊓ LinearMap.ker (integerRowLinear a) := by
  constructor
  · exact W.sub_mem hv (W.smul_mem _ he)
  · change integerRowLinear a (samplingRankProjection a e v) = 0
    rw [samplingRankProjection_apply, map_sub, map_smul, hae]
    simp

theorem samplingRankCut_decomposition (a : J → ℤ) (e : J → ℝ)
    (p : VectorPolynomial I ℝ (J → ℝ)) :
    p = map (samplingRankProjection a e) p + integerRowPolynomial a p ⊗ₜ[ℝ] e := by
  apply coefficients.injective
  ext α j
  simp only [map_add, coefficients_map, coefficients_tmul, Finsupp.add_apply,
    samplingRankProjection_apply, integerRowPolynomial_coeff, integerRowLinear_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem samplingRankCut_finrank_lt (a : J → ℤ) (e : J → ℝ)
    (W : Submodule ℝ (J → ℝ)) (he : e ∈ W) (hae : integerRowLinear a e = 1) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.ker (integerRowLinear a)) < Module.finrank ℝ W := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro h
  have hem : e ∈ W ⊓ LinearMap.ker (integerRowLinear a) := by rw [h]; exact he
  have hz : integerRowLinear a e = 0 := hem.2
  linarith

theorem exists_samplingRankCut {h : ℕ} {T : I → ℝ} {R : ℝ}
    (W : Submodule ℝ (J → ℝ)) (p : VectorPolynomial I ℝ (J → ℝ))
    (hmem : ∀ α, coefficients p α ∈ W) (hdegree : DegreeLE (fun _ => 1) h p)
    (hfail : ¬ HasLayerSamplingRank h T R W p) :
    ∃ (a : J → ℤ) (e : J → ℝ) (q : VectorPolynomial I ℝ (J → ℝ)),
      (∀ j, |(a j : ℝ)| ≤ R) ∧ e ∈ W ∧ integerRowLinear a e = 1 ∧
      (∀ α, coefficients q α ∈ W ⊓ LinearMap.ker (integerRowLinear a)) ∧
      DegreeLE (fun _ => 1) h q ∧
      p = q + integerRowPolynomial a p ⊗ₜ[ℝ] e ∧
      Module.finrank ℝ ↥(W ⊓ LinearMap.ker (integerRowLinear a)) < Module.finrank ℝ W ∧
      PolynomialRationalApproximation T R
        (MvPolynomial.homogeneousComponent h (integerRowPolynomial a p)) := by
  classical
  simp only [HasLayerSamplingRank, not_forall, not_not] at hfail
  obtain ⟨a, ha, ⟨w, hw⟩, happrox⟩ := hfail
  have hw' : integerRowLinear a w.val ≠ 0 := by simpa only [integerRowLinear_apply] using hw
  let e : J → ℝ := (integerRowLinear a w.val)⁻¹ • w.val
  have he : e ∈ W := W.smul_mem _ w.property
  have hae : integerRowLinear a e = 1 := by
    dsimp only [e]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw']
  let q := map (samplingRankProjection a e) p
  refine ⟨a, e, q, ha, he, hae, ?_, hdegree.map _, samplingRankCut_decomposition a e p,
    samplingRankCut_finrank_lt a e W he hae, happrox⟩
  intro α
  rw [coefficients_map]
  exact samplingRankProjection_mem a e W he hae (hmem α)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem HasLayerSamplingRank.mono {I J : Type*} [Fintype J]
    {h : ℕ} {T : I → ℝ} {R S : ℝ} {W : Submodule ℝ (J → ℝ)}
    {P : VectorPolynomial I ℝ (J → ℝ)}
    (hrank : HasLayerSamplingRank h T S W P) (hRS : R ≤ S)
    (hT : ∀ i, 0 < T i) : HasLayerSamplingRank h T R W P := by
  intro a ha hw happ
  exact hrank a (fun j => (ha j).trans hRS) hw (happ.mono hRS hT)

end Erdos3

end

section

namespace Erdos3

theorem HasLayerSamplingRank.inv_nat_smul {I J : Type*} [Fintype J]
    {h : ℕ} {T : I → ℝ} {R : ℝ} (hR : 0 ≤ R)
    {W : Submodule ℝ (J → ℝ)} {p : VectorPolynomial I ℝ (J → ℝ)}
    (q : ℕ) (hq : 0 < q) (hrank : HasLayerSamplingRank h T ((q : ℝ) * R) W p) :
    HasLayerSamplingRank h T R W ((q : ℝ)⁻¹ • p) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  intro a ha hw happ
  have ha' : ∀ j, |(a j : ℝ)| ≤ (q : ℝ) * R := fun j => (ha j).trans (by nlinarith)
  apply hrank a ha' hw
  have hh := happ.nat_smul q hq
  simpa only [VectorPolynomial.integerRowPolynomial_smul, map_smul, smul_smul,
    mul_inv_cancel₀ hq0, one_smul] using hh

theorem HasLayerSamplingRank.div_nat {I J : Type*} [Fintype J]
    {h : ℕ} {T : I → ℝ} {R : ℝ} (hR : 0 ≤ R)
    {W : Submodule ℝ (J → ℝ)} {p : VectorPolynomial I ℝ (J → ℝ)}
    (hrank : HasLayerSamplingRank h T R W p) (q : ℕ) (hq : 0 < q) :
    HasLayerSamplingRank h T (R / q) W ((q : ℝ)⁻¹ • p) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr : HasLayerSamplingRank h T ((q : ℝ) * (R / q)) W p := by
    simpa only [mul_div_cancel₀ R hq0] using hrank
  exact HasLayerSamplingRank.inv_nat_smul (div_nonneg hR (Nat.cast_nonneg q)) q hq hr

end Erdos3

end

section

namespace Erdos3

theorem hasLayerSamplingRank_translate_iff {X J : Type*} [Fintype J]
    (a : X → ℝ) (n : ℕ) (H : X → ℝ) (R : ℝ) (U : Submodule ℝ (J → ℝ))
    (p : VectorPolynomial X ℝ (J → ℝ)) (hp : VectorPolynomial.DegreeLE (1 : X → ℕ) n p) :
    HasLayerSamplingRank n H R U (VectorPolynomial.translate a p) ↔
      HasLayerSamplingRank n H R U p := by
  rw [← hasLayerSamplingRank_homogeneousPart_iff n H R U (VectorPolynomial.translate a p),
    VectorPolynomial.homogeneousPart_translate a p hp,
    hasLayerSamplingRank_homogeneousPart_iff]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix BigOperators

theorem exists_bounded_rational_unit_preimage {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (i : ι) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hconsistent : ∃ x : κ → ℝ,
      Matrix.of (fun i j => (A i j : ℝ)) *ᵥ x = Pi.single i 1) :
    ∃ x : κ → ℚ, A *ᵥ x = Pi.single i 1 ∧
      ∀ j, RationalHeightLE (x j) (rationalKernelHeight (Fintype.card ι) H) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  have hSr := real_matrix_image_section A S hS
  obtain ⟨y, hy⟩ := hconsistent
  have hinv : Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
      (Matrix.of (fun i j => (S i j : ℝ)) *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSr]
  refine ⟨fun j => S j i, ?_, fun j => hSH j i⟩
  ext k
  rw [Matrix.mulVec_single_one] at hinv
  have hk := congrFun hinv k
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.of_apply,
    Pi.single_apply] at hk ⊢
  split_ifs at hk ⊢ <;> exact_mod_cast hk

theorem exists_bounded_joint_rational_section {ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ρ]
    (B : Matrix ι κ ℚ) (A : Matrix ρ ι ℚ) (a : ι → ℚ)
    {H R : ℕ} (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ i j, RationalHeightLE (A i j) R)
    (ha : ∀ i, RationalHeightLE (a i) R)
    (hconsistent : ∃ y : κ → ℝ,
      Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
        (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y) = 0 ∧
      ∑ i, (a i : ℝ) * (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y) i ≠ 0) :
    let hSystem := (Fintype.card ι + 1) * (R * H) ^ Fintype.card ι
    let hSection := rationalKernelHeight (Fintype.card ρ + 1) hSystem
    ∃ z : κ → ℚ, A *ᵥ (B *ᵥ z) = 0 ∧
      (∑ i, a i * (B *ᵥ z) i) = 1 ∧
      (∀ j, RationalHeightLE (z j) hSection) ∧
      ∀ i, RationalHeightLE ((B *ᵥ z) i)
        ((Fintype.card κ + 1) * (H * hSection) ^ Fintype.card κ) := by
  classical
  intro hSystem hSection
  let C : Matrix (Option ρ) ι ℚ := Matrix.of (fun r i => r.elim (a i) (fun r => A r i))
  let M : Matrix (Option ρ) κ ℚ := C * B
  have hC : ∀ i j, RationalHeightLE (C i j) R := by
    intro i j
    cases i with
    | none => exact ha j
    | some i => exact hA i j
  have hM : ∀ i j, RationalHeightLE (M i j) hSystem :=
    rationalHeightLE_matrix_mul C B hC hB
  have hSystem1 : 1 ≤ hSystem := by
    dsimp [hSystem]
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.mul_pos hR hH) _)
  have hMr : Matrix.of (fun i j => (M i j : ℝ)) =
      Matrix.of (fun i j => (C i j : ℝ)) * Matrix.of (fun i j => (B i j : ℝ)) := by
    ext i j
    simp [M, Matrix.mul_apply]
  have hunit : ∃ x : κ → ℝ, Matrix.of (fun i j => (M i j : ℝ)) *ᵥ x =
      Pi.single none 1 := by
    obtain ⟨y, hy, hay⟩ := hconsistent
    let t : ℝ := ∑ i, (a i : ℝ) * (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y) i
    refine ⟨t⁻¹ • y, ?_⟩
    rw [Matrix.mulVec_smul, hMr, ← Matrix.mulVec_mulVec]
    ext i
    cases i with
    | none =>
      change t⁻¹ * t = 1
      exact inv_mul_cancel₀ hay
    | some i =>
      have hi := congrFun hy i
      change t⁻¹ * (Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
        (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y)) i = 0
      simp only [hi, Pi.zero_apply, mul_zero]
  obtain ⟨z, hz, hzH⟩ := exists_bounded_rational_unit_preimage M none hSystem1 hM hunit
  have hcz : C *ᵥ (B *ᵥ z) = Pi.single none 1 := by
    rw [Matrix.mulVec_mulVec]
    exact hz
  refine ⟨z, ?_, congrFun hcz none, ?_, ?_⟩
  · ext i
    exact congrFun hcz (some i)
  · simpa only [hSection, Fintype.card_option] using hzH
  · intro i
    exact rationalHeightLE_sum (fun j => B i j * z j)
      (fun j => (hB i j).mul (by simpa only [hSection, Fintype.card_option] using hzH j))

namespace VectorPolynomial

def jointRationalSpace {ι κ ρ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℚ) (A : Matrix ρ ι ℚ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.range (Matrix.of (fun i j => (B i j : ℝ))).mulVecLin ⊓
    LinearMap.ker (Matrix.of (fun i j => (A i j : ℝ))).mulVecLin

def appendRankCutRow {ι ρ : Type*} (A : Matrix ρ ι ℚ) (a : ι → ℤ) :
    Matrix (Option ρ) ι ℚ :=
  Matrix.of (fun r i => r.elim (a i : ℚ) (fun r => A r i))

theorem jointRationalSpace_appendRankCutRow {ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] (B : Matrix ι κ ℚ) (A : Matrix ρ ι ℚ) (a : ι → ℤ) :
    jointRationalSpace B (appendRankCutRow A a) =
      jointRationalSpace B A ⊓ LinearMap.ker (integerRowLinear a) := by
  ext v
  constructor
  · rintro ⟨hB, hA⟩
    change Matrix.of (fun r i => ((appendRankCutRow A a) r i : ℝ)) *ᵥ v = 0 at hA
    refine ⟨⟨hB, ?_⟩, ?_⟩
    · change Matrix.of (fun r i => (A r i : ℝ)) *ᵥ v = 0
      ext r
      exact congrFun hA (some r)
    · change integerRowLinear a v = 0
      have hn := congrFun hA none
      simpa only [appendRankCutRow, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Option.elim_none, Rat.cast_intCast, Pi.zero_apply, integerRowLinear_apply] using hn
  · rintro ⟨⟨hB, hA⟩, ha⟩
    refine ⟨hB, ?_⟩
    change Matrix.of (fun r i => ((appendRankCutRow A a) r i : ℝ)) *ᵥ v = 0
    change Matrix.of (fun r i => (A r i : ℝ)) *ᵥ v = 0 at hA
    change integerRowLinear a v = 0 at ha
    ext r
    cases r with
    | none =>
      simpa only [appendRankCutRow, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Option.elim_none, Rat.cast_intCast, Pi.zero_apply, integerRowLinear_apply] using ha
    | some r => exact congrFun hA r

theorem appendRankCutRow_height {ι ρ : Type*} (A : Matrix ρ ι ℚ) (a : ι → ℤ)
    {R : ℕ} (hR : 1 ≤ R) (hA : ∀ r i, RationalHeightLE (A r i) R)
    (ha : ∀ i, |(a i : ℝ)| ≤ R) :
    ∀ r i, RationalHeightLE (appendRankCutRow A a r i) R := by
  intro r i
  cases r with
  | none =>
    change RationalHeightLE (a i : ℚ) R
    have habs : (a i).natAbs ≤ R := by
      exact_mod_cast (show ((a i).natAbs : ℝ) ≤ R by
        simpa only [Nat.cast_natAbs, Int.cast_abs] using ha i)
    exact ⟨by simpa only [Rat.num_intCast] using habs, by simpa only [Rat.den_intCast] using hR⟩
  | some r => exact hA r i

theorem exists_bounded_joint_rational_direction {ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ρ]
    (B : Matrix ι κ ℚ) (A : Matrix ρ ι ℚ) (a : ι → ℤ)
    {H R : ℕ} (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ i j, RationalHeightLE (A i j) R)
    (ha : ∀ i, |(a i : ℝ)| ≤ R)
    (hrow : ∃ w : jointRationalSpace B A, integerRowLinear a w.val ≠ 0) :
    let hSystem := (Fintype.card ι + 1) * (R * H) ^ Fintype.card ι
    let hSection := rationalKernelHeight (Fintype.card ρ + 1) hSystem
    ∃ e : ι → ℚ, (fun i => (e i : ℝ)) ∈ jointRationalSpace B A ∧
      integerRowLinear a (fun i => (e i : ℝ)) = 1 ∧
      ∀ i, RationalHeightLE (e i)
        ((Fintype.card κ + 1) * (H * hSection) ^ Fintype.card κ) := by
  classical
  intro hSystem hSection
  have haQ : ∀ i, RationalHeightLE (a i : ℚ) R := by
    intro i
    have habs : (a i).natAbs ≤ R := by
      exact_mod_cast (show ((a i).natAbs : ℝ) ≤ R by
        simpa only [Nat.cast_natAbs, Int.cast_abs] using ha i)
    exact ⟨by simpa only [Rat.num_intCast] using habs, by simpa only [Rat.den_intCast] using hR⟩
  have hconsistent : ∃ y : κ → ℝ,
      Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
        (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y) = 0 ∧
      ∑ i, ((a i : ℚ) : ℝ) * (Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y) i ≠ 0 := by
    obtain ⟨w, hw⟩ := hrow
    obtain ⟨⟨y, hy⟩, hAw⟩ := w.property
    change Matrix.of (fun i j => (B i j : ℝ)) *ᵥ y = w.val at hy
    refine ⟨y, ?_, ?_⟩
    · rw [hy]
      exact hAw
    · simpa only [Rat.cast_intCast, ← integerRowLinear_apply, hy] using hw
  obtain ⟨z, hAz, haz, hzH, heH⟩ :=
    exists_bounded_joint_rational_section B A (fun i => (a i : ℚ)) hH hR hB hA haQ hconsistent
  let e := B *ᵥ z
  have heq : (fun i => (e i : ℝ)) =
      Matrix.of (fun i j => (B i j : ℝ)) *ᵥ (fun j => (z j : ℝ)) := by
    ext i
    simp [e, Matrix.mulVec, dotProduct]
  refine ⟨e, ⟨?_, ?_⟩, ?_, heH⟩
  · exact ⟨fun j => (z j : ℝ), heq.symm⟩
  · change Matrix.of (fun i j => (A i j : ℝ)) *ᵥ (fun i => (e i : ℝ)) = 0
    ext i
    have hi := congrArg (fun v : ρ → ℚ => (v i : ℝ)) hAz
    simpa [e, Matrix.mulVec, dotProduct] using hi
  · have hi := congrArg (fun q : ℚ => (q : ℝ)) haz
    simpa [e, integerRowLinear_apply, Matrix.mulVec, dotProduct] using hi

open scoped TensorProduct

theorem exists_bounded_samplingRankCut {X ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ρ]
    (B : Matrix ι κ ℚ) (A : Matrix ρ ι ℚ)
    {H R h : ℕ} (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ i j, RationalHeightLE (A i j) R)
    (T : X → ℝ) (p : VectorPolynomial X ℝ (ι → ℝ))
    (hmem : ∀ α, coefficients p α ∈ jointRationalSpace B A)
    (hdegree : DegreeLE (fun _ => 1) h p)
    (hfail : ¬ HasLayerSamplingRank h T R (jointRationalSpace B A) p) :
    let W := jointRationalSpace B A
    let hSystem := (Fintype.card ι + 1) * (R * H) ^ Fintype.card ι
    let hSection := rationalKernelHeight (Fintype.card ρ + 1) hSystem
    ∃ (a : ι → ℤ) (e : ι → ℚ) (q : VectorPolynomial X ℝ (ι → ℝ)),
      (∀ i, |(a i : ℝ)| ≤ R) ∧
      (fun i => (e i : ℝ)) ∈ W ∧ integerRowLinear a (fun i => (e i : ℝ)) = 1 ∧
      (∀ α, coefficients q α ∈ W ⊓ LinearMap.ker (integerRowLinear a)) ∧
      DegreeLE (fun _ => 1) h q ∧
      p = q + integerRowPolynomial a p ⊗ₜ[ℝ] (fun i => (e i : ℝ)) ∧
      Module.finrank ℝ ↥(W ⊓ LinearMap.ker (integerRowLinear a)) < Module.finrank ℝ W ∧
      PolynomialRationalApproximation T R
        (MvPolynomial.homogeneousComponent h (integerRowPolynomial a p)) ∧
      ∀ i, RationalHeightLE (e i)
        ((Fintype.card κ + 1) * (H * hSection) ^ Fintype.card κ) := by
  classical
  intro W hSystem hSection
  simp only [HasLayerSamplingRank, not_forall, not_not] at hfail
  obtain ⟨a, ha, hrow, happrox⟩ := hfail
  obtain ⟨e, he, hae, heH⟩ := exists_bounded_joint_rational_direction B A a hH hR hB hA ha
    (by simpa only [integerRowLinear_apply] using hrow)
  let q := map (samplingRankProjection a (fun i => (e i : ℝ))) p
  refine ⟨a, e, q, ha, he, hae, ?_, hdegree.map _,
    samplingRankCut_decomposition a _ p, samplingRankCut_finrank_lt a _ W he hae, happrox, heH⟩
  intro α
  rw [coefficients_map]
  exact samplingRankProjection_mem a _ W he hae (hmem α)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped Matrix BigOperators

theorem exists_bounded_rational_unit_preimage_of_real_solution {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (i : ι) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hconsistent : ∃ x : κ → ℝ,
      Matrix.of (fun i j => (A i j : ℝ)) *ᵥ x = Pi.single i 1) :
    ∃ x : κ → ℚ, A *ᵥ x = Pi.single i 1 ∧
      ∀ j, RationalHeightLE (x j) (rationalKernelHeight (Fintype.card ι) H) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  have hSr := real_matrix_image_section A S hS
  obtain ⟨y, hy⟩ := hconsistent
  have hinv : Matrix.of (fun i j => (A i j : ℝ)) *ᵥ
      (Matrix.of (fun i j => (S i j : ℝ)) *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSr]
  refine ⟨fun j => S j i, ?_, fun j => hSH j i⟩
  ext k
  rw [Matrix.mulVec_single_one] at hinv
  have hk := congrFun hinv k
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.of_apply,
    Pi.single_apply] at hk ⊢
  split_ifs at hk ⊢ <;> exact_mod_cast hk

end Erdos3

end

section

namespace Erdos3

theorem PolynomialRationalApproximation.homogeneous_decomposition
    {I : Type*} {T : I → ℝ} {R : ℝ} {h : ℕ} {P : MvPolynomial I ℝ}
    (happrox : PolynomialRationalApproximation T R P) (hP : P.IsHomogeneous h)
    (hT : ∀ i, 0 < T i) (hR : 0 ≤ R) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ R ∧
      ∃ (Q : MvPolynomial I ℤ) (E : MvPolynomial I ℝ),
        Q.IsHomogeneous h ∧ E.IsHomogeneous h ∧
        P = E + MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q ∧
        ∀ α, |E.coeff α| ≤ R / monomialScale T α := by
  classical
  obtain ⟨D, hD, hDR, Q, hQ⟩ := happrox
  let Qtop := MvPolynomial.homogeneousComponent h Q
  let E := P - MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Qtop
  have hQtop : Qtop.IsHomogeneous h := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  refine ⟨D, hD, hDR, Qtop, E, hQtop, hP.sub ((hQtop.map _).C_mul _),
    (sub_add_cancel P _).symm, ?_⟩
  intro α
  dsimp only [E]
  rw [MvPolynomial.coeff_sub, integerPolynomialQuotient_coeff]
  by_cases hα : α.degree = h
  · simpa only [Qtop, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hα] using hQ α
  · rw [hP.coeff_eq_zero hα]
    simp only [Qtop, MvPolynomial.coeff_homogeneousComponent, ite_eq_right hα,
      Int.cast_zero, zero_div, sub_zero, abs_zero]
    exact div_nonneg hR (monomialScale_pos T hT α).le

namespace VectorPolynomial

open scoped TensorProduct

theorem integerRowPolynomial_totalDegree_le {I J : Type*} [Fintype J]
    (a : J → ℤ) {p : VectorPolynomial I ℝ (J → ℝ)} {h : ℕ}
    (hp : DegreeLE (fun _ => 1) h p) : (integerRowPolynomial a p).totalDegree ≤ h := by
  have hw : (integerRowPolynomial a p).weightedTotalDegree (1 : I → ℕ) ≤ h := by
    apply (scalar_weightedDegree_le_iff _ _ _).mpr
    intro α hα
    simp only [integerRowPolynomial, coeff_coordinate, hp α hα, map_zero]
  simpa only [MvPolynomial.weightedTotalDegree_one] using hw

theorem samplingRankCut_homogeneous_split {I J : Type*} [Fintype J]
    (a : J → ℤ) (e : J → ℝ) (p : VectorPolynomial I ℝ (J → ℝ))
    {h : ℕ} {T : I → ℝ} {R : ℝ}
    (hp : DegreeLE (fun _ => 1) (h + 1) p) (hT : ∀ i, 0 < T i) (hR : 0 ≤ R)
    (happrox : PolynomialRationalApproximation T R
      (MvPolynomial.homogeneousComponent (h + 1) (integerRowPolynomial a p))) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ R ∧
      ∃ (Q : MvPolynomial I ℤ) (E l : MvPolynomial I ℝ),
        Q.IsHomogeneous (h + 1) ∧ E.IsHomogeneous (h + 1) ∧ l.totalDegree ≤ h ∧
        (∀ α, |E.coeff α| ≤ R / monomialScale T α) ∧
        p = map (samplingRankProjection a e) p + E ⊗ₜ[ℝ] e +
          (MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q) ⊗ₜ[ℝ] e +
          l ⊗ₜ[ℝ] e := by
  classical
  obtain ⟨D, hD, hDR, Q, E, hQ, hE, htop, hcoeff⟩ :=
    happrox.homogeneous_decomposition (MvPolynomial.homogeneousComponent_isHomogeneous _ _) hT hR
  let l := integerRowPolynomial a (p - homogeneousPart (h + 1) p)
  have hl : l.totalDegree ≤ h :=
    integerRowPolynomial_totalDegree_le a (sub_homogeneousPart_degreeLE hp)
  have hrow : integerRowPolynomial a p =
      MvPolynomial.homogeneousComponent (h + 1) (integerRowPolynomial a p) + l := by
    ext α
    simp only [l, integerRowPolynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_homogeneousComponent, coeff_coordinate, map_sub,
      Finsupp.sub_apply, coefficients_homogeneousPart]
    split_ifs <;> simp
  refine ⟨D, hD, hDR, Q, E, l, hQ, hE, hl, hcoeff, ?_⟩
  calc
    p = map (samplingRankProjection a e) p + integerRowPolynomial a p ⊗ₜ[ℝ] e :=
      samplingRankCut_decomposition a e p
    _ = _ := by
      rw [hrow, htop]
      simp only [TensorProduct.add_tmul]
      abel

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

open VectorPolynomial

theorem integerRowPolynomial_coefficientGrid {σ J : Type*} [Fintype J]
    (a : J → ℤ) (Q : VectorPolynomial σ ℝ (J → ℝ)) (q : ℕ)
    (hQ : ∀ α, coefficients Q α ∈ realDenominatorGrid q) :
    realPolynomialCoefficientGrid q (integerRowPolynomial a Q) := by
  classical
  have hz : ∀ α, ∃ z : J → ℤ, ∀ j, (z j : ℝ) = (q : ℝ) * coefficients Q α j := by
    intro α
    obtain ⟨z, hz⟩ := hQ α
    exact ⟨z, fun j => congrFun hz j⟩
  choose z hz using hz
  refine ⟨fun α => ∑ j, a j * z α j, funext fun α => ?_⟩
  change ((∑ j, a j * z α j : ℤ) : ℝ) = (q : ℝ) * (integerRowPolynomial a Q).coeff α
  simp only [Int.cast_sum, Int.cast_mul, integerRowPolynomial_coeff, Finset.mul_sum, hz]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integerRowPolynomial_homogeneous_approximation_of_decomposition
    {σ J : Type*} [Fintype J] (h : ℕ) (T : σ → ℝ) (R S b : ℝ)
    (a : J → ℤ) (A E P Q : VectorPolynomial σ ℝ (J → ℝ))
    (q : ℕ) (hq : 0 < q) (hqR : (q : ℝ) ≤ R)
    (hT : ∀ i, 0 < T i) (hb : 0 ≤ b)
    (ha : ∀ j, |(a j : ℝ)| ≤ b)
    (hcost : (Fintype.card J : ℝ) * b * S ≤ R)
    (hA : A = E + P + Q)
    (hE : ∀ α j, |coefficients E α j| ≤ S / monomialScale T α)
    (hP : ∀ α, integerRowLinear a (coefficients P α) = 0)
    (hQ : ∀ α, coefficients Q α ∈ realDenominatorGrid q) :
    PolynomialRationalApproximation T R
      (MvPolynomial.homogeneousComponent h (integerRowPolynomial a A)) := by
  classical
  have hgrid := integerRowPolynomial_coefficientGrid a Q q hQ
  obtain ⟨Z, hZ⟩ := (realPolynomialCoefficientGrid_iff q _).mp hgrid
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hZcoeff (α : σ →₀ ℕ) :
      ((Z.coeff α : ℤ) : ℝ) / q = (integerRowPolynomial a Q).coeff α := by
    have hz := congrArg (fun polynomial : MvPolynomial σ ℝ => polynomial.coeff α) hZ
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hz
    change ((Z.coeff α : ℤ) : ℝ) = (q : ℝ) * (integerRowPolynomial a Q).coeff α at hz
    rw [hz, mul_div_cancel_left₀ _ hq0]
  have hR : 0 ≤ R := (Nat.cast_nonneg q).trans hqR
  refine ⟨q, hq, hqR, MvPolynomial.homogeneousComponent h Z, ?_⟩
  intro α
  by_cases hα : α.degree = h
  · simp only [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hα, hZcoeff]
    have heq : (integerRowPolynomial a A).coeff α - (integerRowPolynomial a Q).coeff α =
        ∑ j, (a j : ℝ) * coefficients E α j := by
      rw [hA]
      simp only [integerRowPolynomial_coeff, map_add, Finsupp.add_apply, Pi.add_apply,
        mul_add, Finset.sum_add_distrib]
      have hz := hP α
      rw [integerRowLinear_apply] at hz
      rw [hz]
      ring
    rw [heq]
    calc
      _ ≤ ∑ j, |(a j : ℝ) * coefficients E α j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, b * (S / monomialScale T α) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (ha j) (hE α j) (abs_nonneg _) hb
      _ = ((Fintype.card J : ℝ) * b * S) / monomialScale T α := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ R / monomialScale T α :=
        div_le_div_of_nonneg_right hcost (monomialScale_pos T hT α).le
  · simp only [MvPolynomial.coeff_homogeneousComponent, ite_eq_right hα, Int.cast_zero,
      zero_div, sub_zero, abs_zero]
    exact div_nonneg hR (monomialScale_pos T hT α).le

theorem vectorPolynomial_coefficientGrid_of_coordinateGrids {σ J : Type*}
    (Q : VectorPolynomial σ ℝ (J → ℝ)) (q : ℕ)
    (hQ : ∀ j, realPolynomialCoefficientGrid q
      (coordinate (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom Q)) :
    ∀ α, coefficients Q α ∈ realDenominatorGrid q := by
  classical
  choose z hz using hQ
  intro α
  refine ⟨fun j => z j α, funext fun j => ?_⟩
  have hj := congrFun (hz j) α
  simpa only [Pi.smul_apply, smul_eq_mul, coeff_coordinate,
    LinearMap.toAddMonoidHom_coe, LinearMap.proj_apply] using hj

theorem samplingRank_le_real_column_span_of_decomposition
    {σ J L : Type*} [Fintype J] [Fintype L]
    (B : Matrix J L ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hB : ∀ j i, RationalHeightLE (B j i) H)
    (h : ℕ) (T : σ → ℝ) (R S : ℝ) (W : Submodule ℝ (J → ℝ))
    (A E P Q : VectorPolynomial σ ℝ (J → ℝ))
    (q : ℕ) (hq : 0 < q) (hT : ∀ i, 0 < T i)
    (hrank : HasLayerSamplingRank h T R W A)
    (hA : A = E + P + Q)
    (hE : ∀ α j, |coefficients E α j| ≤ S / monomialScale T α)
    (hP : ∀ α, coefficients P α ∈ Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ))))
    (hQ : ∀ α, coefficients Q α ∈ realDenominatorGrid q)
    (hqR : (q : ℝ) ≤ R)
    (hrowR : (realSpanIntegerRowBound (Fintype.card L) (Fintype.card J) H : ℝ) ≤ R)
    (hcost : (Fintype.card J : ℝ) *
      (realSpanIntegerRowBound (Fintype.card L) (Fintype.card J) H : ℝ) * S ≤ R) :
    W ≤ Submodule.span ℝ (Set.range (fun i j => (B j i : ℝ))) := by
  classical
  obtain ⟨C, hC, hker⟩ := exists_real_span_integer_defining_matrix B hH hB
  intro x hx
  apply (real_column_span_mem_iff B x).mpr
  rw [← hker]
  change (fun i j => (C i j : ℝ)) *ᵥ x = 0
  ext i
  by_contra hix
  have hkill (α : σ →₀ ℕ) : integerRowLinear (C i) (coefficients P α) = 0 := by
    have hp : coefficients P α ∈ LinearMap.ker
        (Matrix.mulVecLin (fun i j => (C i j : ℝ))) := by
      rw [hker]
      exact (real_column_span_mem_iff B _).mp (hP α)
    have hh := congrFun hp i
    change (∑ j, (C i j : ℝ) * coefficients P α j) = 0 at hh
    simpa only [integerRowLinear_apply] using hh
  apply hrank (C i) (fun j => (hC i j).trans hrowR) ⟨⟨x, hx⟩, hix⟩
  exact integerRowPolynomial_homogeneous_approximation_of_decomposition h T R S
    (realSpanIntegerRowBound (Fintype.card L) (Fintype.card J) H : ℝ)
    (C i) A E P Q q hq hqR hT (Nat.cast_nonneg _) (hC i) hcost hA hE hkill hQ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalPowerHeight
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rationalLogHeight_le_iff (q : ℚ) (p : ℝ) :
    rationalLogHeight q ≤ p ↔
      (q.num.natAbs : ℝ) ≤ Real.exp p ∧ (q.den : ℝ) ≤ Real.exp p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [rationalLogHeight, Real.log_le_iff_le_exp (lt_of_lt_of_le hd (le_max_right _ _)), max_le_iff]

theorem rationalLogHeight_nonneg (q : ℚ) : 0 ≤ rationalLogHeight q := by
  apply Real.log_nonneg
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  exact hd.trans (le_max_right _ _)

theorem rationalHeightLE_ceil_exp {q : ℚ} {p : ℝ} (h : rationalLogHeight q ≤ p) :
    RationalHeightLE q ⌈Real.exp p⌉₊ := by
  obtain ⟨hn, hd⟩ := (rationalLogHeight_le_iff q p).mp h
  exact ⟨Nat.cast_le.mp (hn.trans (Nat.le_ceil _)), Nat.cast_le.mp (hd.trans (Nat.le_ceil _))⟩

theorem rationalLogHeight_le_of_height {q : ℚ} {H : ℕ} {p : ℝ}
    (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ Real.exp p) :
    rationalLogHeight q ≤ p :=
  (rationalLogHeight_le_iff q p).mpr
    ⟨(Nat.cast_le.mpr hq.1).trans hH, (Nat.cast_le.mpr hq.2).trans hH⟩

theorem one_le_ceil_exp (p : ℝ) : 1 ≤ ⌈Real.exp p⌉₊ :=
  Nat.one_le_ceil_iff.mpr (Real.exp_pos p)

theorem ceil_exp_le_exp_add_one {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (p + 1) := by
  have h1 : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
  calc
    _ ≤ Real.exp p + 1 := (Nat.ceil_lt_add_one (Real.exp_pos p).le).le
    _ ≤ 2 * Real.exp p := by linarith
    _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos p).le
    _ = Real.exp (p + 1) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)

theorem exists_bounded_sorted_adapted_basis_logHeight {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hv : ∀ i j k, rationalLogHeight (e.repr (v i j : L) k) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ s + 1) ∧ IsCentralLieBasis b ∧
      (∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, rationalLogHeight (e.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (e i) j) ≤ (p + 3) ^ 5) ∧
      ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11 := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := hp.trans (le_add_of_nonneg_right zero_le_one)
  have hd1 : (Fintype.card ι : ℝ) ≤ p + 1 := hd.trans (le_add_of_nonneg_right zero_le_one)
  have hr : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis e] using hd1
  obtain ⟨b, w, hw, hbound, hcentral, hb, hlayer⟩ :=
    F.exists_bounded_sorted_adapted_basis e v hspan
      (fun i j k => rationalHeightLE_ceil_exp (hv i j k))
  have hinverse := inverse_basis_entries_height e b hH hb
  have hstructure := basis_change_structure_height e b hH hb
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
  refine ⟨b, w, hw, hbound, hcentral, hlayer,
    fun j i => rationalLogHeight_le_of_height (hb j i) hHp, ?_, ?_⟩
  · intro i j
    apply rationalLogHeight_le_of_height (hinverse i j)
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      rationalSolveHeight_le_budget (Fintype.card (Fin (finrank ℚ L))) H hp1 hr hHp
  · intro i j k
    apply rationalLogHeight_le_of_height (hstructure i j k)
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      rationalLieStructureHeight_inverse_budget (Fintype.card ι)
        (Fintype.card (Fin (finrank ℚ L))) H hp1 hd1 hr hHp

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

noncomputable def boundedRationalCandidates (H : ℕ) : Finset ℚ := by
  classical
  exact ((Finset.Icc (-(H : ℤ)) H) ×ˢ Finset.range (H + 1)).image
    (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)

theorem mem_boundedRationalCandidates {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) :
    q ∈ boundedRationalCandidates H := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(q.num, q.den), Finset.mem_product.mpr ⟨?_, ?_⟩, Rat.num_div_den q⟩
  · apply Finset.mem_Icc.mpr
    have hn : |q.num| ≤ (H : ℤ) := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hq.1)
    exact abs_le.mp hn
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq.2)

theorem boundedRationalCandidates_card (H : ℕ) :
    (boundedRationalCandidates H).card ≤ (2 * H + 1) * (H + 1) := by
  classical
  have hcard : (Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [Int.card_Icc]
    omega
  exact Finset.card_image_le.trans (by rw [Finset.card_product, hcard, Finset.card_range])

theorem finite_card_bounded_height_arrays {ι : Type*} [Fintype ι]
    (S : Set (ι → ℚ)) (H : ℕ) (hS : ∀ x ∈ S, ∀ i, RationalHeightLE (x i) H) :
    S.Finite ∧ S.ncard ≤ ((2 * H + 1) * (H + 1)) ^ Fintype.card ι := by
  classical
  let f : S → (ι → ↥(boundedRationalCandidates H)) :=
    fun x i => ⟨x.val i, mem_boundedRationalCandidates (hS x x.property i)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  let : Finite S := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  have hb := Nat.pow_le_pow_left (boundedRationalCandidates_card H) (Fintype.card ι)
  refine ⟨Set.toFinite S, ?_⟩
  have hbound : S.ncard ≤ (boundedRationalCandidates H).card ^ Fintype.card ι := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_coe] using hc
  exact hbound.trans hb

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_bounded_normalized_square (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (h : σ → ℚ) (f : D.filtration.realification.PolynomialOrbit w),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
        ∃ r : VectorPolynomial σ ℚ D.filtration.realification.squareLieSubalgebra,
          D.filtration.realification.squareFiltration.Adapted w r ∧
          VectorPolynomial.map D.filtration.realification.squareFst.toLinearMap r =
            normalizedShiftLog s h (-ε.coord) (-γ.coord) f.log ∧
          VectorPolynomial.map D.filtration.realification.squareSnd.toLinearMap r = f.log := by
  obtain ⟨C, hC, hrep⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D p hp hD w hw h f
  let H := ⌈Real.exp p⌉₊
  let u : D.RealGroup := ⟨eval h f.log⟩
  let v : D.RealGroup := ⟨eval (fun _ => 0) f.log⟩
  obtain ⟨ε, hε, γ, hγ, heq⟩ := hrep D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice D.grid H (p + 1) D.grid_pos D.inner_grid
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith : p ≤ p + 1))
    (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))) (u * v⁻¹)
  refine ⟨ε, γ, hγ, hε, ?_⟩
  exact D.filtration.realification.exists_normalized_shift_square w hw h (-ε.coord) (-γ.coord)
    f.log f.adapted (D.filtration.realification.normalizedShift_horizontal_zero h f.log ε γ heq)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem rational_functional_value_logHeight {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (b : Basis ι ℚ V) (eta : V →ₗ[ℚ] ℚ)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (heta : ∀ i, rationalLogHeight (eta (b i)) ≤ p)
    (x : V) (hx : ∀ i, rationalLogHeight (b.repr x i) ≤ p) :
    rationalLogHeight (eta x) ≤ (p + 2) ^ 4 := by
  classical
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hterms (i) : RationalHeightLE (b.repr x i * eta (b i)) (H * H) :=
    (rationalHeightLE_ceil_exp (hx i)).mul (rationalHeightLE_ceil_exp (heta i))
  have hHH : ((H * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (p + 1) * Real.exp (p + 1) := by gcongr
      _ = Real.exp (2 * p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  have he : eta x = ∑ i, b.repr x i * eta (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [he]
  apply rationalLogHeight_le_of_height (rationalHeightLE_sum _ hterms)
  exact rational_sum_cost_le_exp (Fintype.card ι) (H * H) hp 2 1 hHH
    (by simpa only [pow_one] using hι.trans (show p ≤ p + 2 by linarith))

end Erdos3

end

section

namespace Erdos3

open Module

theorem linearMap_coordinate_logHeight
    {V W ι κ : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Fintype ι]
    (e : Basis ι ℚ V) (f : Basis κ ℚ W) (T : V →ₗ[ℚ] W)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hT : ∀ i j, rationalLogHeight (f.repr (T (e i)) j) ≤ p)
    (x : V) (hx : ∀ i, rationalLogHeight (e.repr x i) ≤ p) (j : κ) :
    rationalLogHeight (f.repr (T x) j) ≤ (p + 2) ^ 4 := by
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hHH : ((H * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (p + 1) * Real.exp (p + 1) :=
        mul_le_mul hH hH (Nat.cast_nonneg H) (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  have hraw := linearMap_coordinate_height e f T
    (fun i j => rationalHeightLE_ceil_exp (hT i j)) x
    (fun i => rationalHeightLE_ceil_exp (hx i)) j
  apply rationalLogHeight_le_of_height hraw
  exact rational_sum_cost_le_exp (Fintype.card ι) (H * H) hp 2 1 hHH
    (by simpa only [pow_one] using hn.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_layer_basis (a : σ → ℕ) (ha : a ≤ bound) {p : ℝ}
    (hM : M.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (M.filtration.layer a))) ℚ (M.filtration.layer a),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ p := by
  let a' : ∀ i, Fin (bound i + 1) := fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩
  exact ⟨M.basis a', hM.2 a'⟩

theorem exists_ordinary_layer_basis (n : Fin (s + 1)) {p : ℝ}
    (hM : M.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (M.filtration.ordinary.layer (n.val + 1)))) ℚ
        (M.filtration.ordinary.layer (n.val + 1)),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ p := by
  rw [M.ordinary]
  exact ⟨D.layerBasis n, hM.1.2.2.2 n⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_positive_layer_basis (n : ℕ) (hn : 1 ≤ n) {p : ℝ}
    (hD : D.GeometryComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (D.filtration.layer n))) ℚ (D.filtration.layer n),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases hms : m < s + 1
  · exact ⟨D.layerBasis ⟨m, hms⟩, hD.2.2.2 ⟨m, hms⟩⟩
  · have hzero : D.filtration.layer (m + 1) = ⊥ := by
      apply bot_unique
      exact (D.filtration.antitone (by omega : s + 1 ≤ m + 1)).trans_eq D.filtration.terminal
    let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
    let b := Module.finBasis ℚ (D.filtration.layer (m + 1))
    refine ⟨b, fun j k => ?_⟩
    have hb : (b j : L) = 0 := by
      have h := (b j).property
      simpa only [hzero, Submodule.mem_bot] using h
    rw [hb]
    simpa [rationalLogHeight] using (Nat.cast_nonneg d).trans hD.1

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_native_complex_reconstruction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      (E.realLattice ⊓ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ).range ≤
        D.realLattice.map (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ)) →
      ∀ (u : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
      (letI := D.metricSpace; LipschitzWith ℓ u) → (∀ x, ‖u x‖ ≤ 1) →
      (∀ k ∈ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ).ker, ∀ x,
        u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x)) →
      ∃ (v : E.Space → ℂ) (K : ℝ≥0),
        (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := E.metricSpace; LipschitzWith K v) ∧
        (∀ y, ‖v y‖ ≤ 2) ∧
        ∀ x, v (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨c, _, hrec⟩ := exists_controlled_rational_image_reconstruction s
  let P : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ hcover u ℓ hℓ hu hub hker
  have ht : 0 ≤ p + 1 := by linarith
  have hpt : p ≤ p + 1 := by linarith
  have hexp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr hpt
  obtain ⟨v, K, hK, hv, hb, heval⟩ := hrec D.filtration.lowerCentralSeries_eq_bot
    E.filtration.lowerCentralSeries_eq_bot D.basis E.basis φ D.lattice E.lattice
    D.grid E.grid ⌈Real.exp p⌉₊ D.grid_pos E.grid_pos (one_le_ceil_exp p)
    D.outer_grid E.inner_grid E.outer_grid
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (fun i j => rationalHeightLE_ceil_exp (hφ i j)) hcover u hker ℓ 1 hu hub
    (p + 1) ht
    (by simpa only [Fintype.card_fin] using hD.1.trans hpt)
    (by simpa only [Fintype.card_fin] using hE.1.trans hpt)
    (ceil_exp_le_exp_add_one hp) (hE.2.1.trans hexp) (hℓ.trans hexp)
    (by simpa only [NNReal.coe_one] using Real.one_le_exp ht)
  have hcost : (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv,
    fun y => by simpa only [NNReal.coe_one, mul_one] using hb y, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

theorem RationalHeightLE.pow {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) (n : ℕ) :
    RationalHeightLE (q ^ n) (H ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using rationalHeightLE_one (by decide : 1 ≤ 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hq

theorem ceil_exp_power_le_exp {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ((⌈Real.exp p⌉₊ ^ n : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * (p + 1)) := by
  rw [Nat.cast_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_exp_le_exp_add_one hp) n

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearWeightedOrbitCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module VectorPolynomial
open scoped TensorProduct

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}
variable (s : ℕ) (hw : ∀ i, w i ≤ s)

theorem polynomialShearReal_adapted_iff_coordinate_support
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)) :
    (polynomialShearFiltration w s hw).realification.Adapted (fun _ : σ => 1) p ↔
      ∀ a : PolynomialShearIndex w,
        VectorPolynomial.coordinate
          (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p ∈
          weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a) := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  constructor
  · intro hp a α hα
    change α ∈ (VectorPolynomial.coordinate
      (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p).support at hα
    by_contra hdeg
    have hc := ((polynomialShearFiltration w s hw).real_mem_layer_iff_basis_coordinates
      (polynomialShearBasis (R := ℚ) w) (polynomialShearDeficit w)
      (fun j => polynomialShearLayer_span w j) _ _).mp (hp α) a hdeg
    apply (MvPolynomial.mem_support_iff.mp hα)
    rw [VectorPolynomial.coeff_coordinate]
    exact hc
  · intro hp α
    apply ((polynomialShearFiltration w s hw).real_mem_layer_iff_basis_coordinates
      (polynomialShearBasis (R := ℚ) w) (polynomialShearDeficit w)
      (fun j => polynomialShearLayer_span w j) _ _).mpr
    intro a ha
    change (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a)
      (VectorPolynomial.coefficients p α) = 0
    have hc : (VectorPolynomial.coordinate
        (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p).coeff α = 0 := by
      by_contra hne
      exact ha (hp a (MvPolynomial.mem_support_iff.mpr hne))
    exact (VectorPolynomial.coeff_coordinate _ p α).symm.trans hc

noncomputable def polynomialShearOrbitParameterCoordinates
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1))
    (a : PolynomialShearIndex w) : MvPolynomial σ ℝ :=
  VectorPolynomial.coordinate
    (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom g.log

theorem polynomialShearOrbitParameterCoordinates_degree
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1))
    (a : PolynomialShearIndex w) :
    polynomialShearOrbitParameterCoordinates s hw g a ∈
      weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a) :=
  (polynomialShearReal_adapted_iff_coordinate_support s hw g.log).mp g.adapted a

theorem polynomialShearOrbitParameterCoordinates_eval
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1))
    (t : σ → ℝ) (a : PolynomialShearIndex w) :
    MvPolynomial.eval t (polynomialShearOrbitParameterCoordinates s hw g a) =
      ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr
        ((polynomialShearFiltration w s hw).realification.polynomialOrbitRealEval
          (fun _ : σ => 1) t g).coord a := by
  exact (VectorPolynomial.coordinate_eval₂
    (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a) t g.log).symm

theorem polynomialShearOrbitParameterCoordinates_reconstruct
    [Fintype (PolynomialShearIndex w)]
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1)) :
    VectorPolynomial.ofCoordinates ((polynomialShearBasis (R := ℚ) w).baseChange ℝ)
      (polynomialShearOrbitParameterCoordinates s hw g) = g.log :=
  VectorPolynomial.ofCoordinates_coordinate _ _

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module
open scoped BigOperators TensorProduct

variable {σ : Type*} {d : ℕ}

theorem patchParameterSpecialization_rename_parameter (t : σ → ℝ)
    (P : MvPolynomial σ ℝ) :
    patchParameterSpecialization (d := d) t (rename Sum.inl P) = C (MvPolynomial.eval t P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [patchParameterSpecialization]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, rename_X, hP, eval_X]
    simp [patchParameterSpecialization]

theorem patchParameterSpecialization_rename_slot (t : σ → ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    patchParameterSpecialization t (rename Sum.inr P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [patchParameterSpecialization]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, rename_X, hP, patchParameterSpecialization_X_slot]

variable (w : Fin d → ℕ) [Fintype (PolynomialShearIndex w)]

omit [Fintype (PolynomialShearIndex w)] in

theorem polynomialSymbolicShearTerm_specialization
    (c : PolynomialShearIndex w → MvPolynomial σ ℝ) (t : σ → ℝ)
    (a : PolynomialShearIndex w) :
    patchParameterSpecialization t (polynomialSymbolicShearTerm w c a) =
      C (MvPolynomial.eval t (c a)) * monomial a.2.val 1 := by
  rw [polynomialSymbolicShearTerm, map_mul, patchParameterSpecialization_rename_parameter,
    patchParameterSpecialization_rename_slot]

theorem polynomialSymbolicShearSlot_specialization
    (c : PolynomialShearIndex w → MvPolynomial σ ℝ) (t : σ → ℝ) (i : Fin d) :
    patchParameterSpecialization t (polynomialSymbolicShearSlot w c i) =
      ∑ a : PolynomialShearIndex w,
        if a.1 = i then C (MvPolynomial.eval t (c a)) * monomial a.2.val 1 else 0 := by
  classical
  simp only [polynomialSymbolicShearSlot, map_sum, apply_ite,
    polynomialSymbolicShearTerm_specialization, map_zero]

variable (s : ℕ) (hw : ∀ i, w i ≤ s)
variable (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1))
variable (t : σ → ℝ)

local notation "orbitD" => polynomialShearRealificationEquiv w
  (NilpotentLieBCHGroup.coord
    (NilpotentLieFiltration.polynomialOrbitRealEval
      (NilpotentLieFiltration.realification (polynomialShearFiltration w s hw))
      (fun _ : σ => 1) t g))
local notation "symbolicD" => polynomialSymbolicShearDerivation w
  (polynomialShearOrbitParameterCoordinates s hw g)

theorem polynomialShearOrbitSymbolicDerivation_X_slot_specialization (i : Fin d) :
    patchParameterSpecialization t ((symbolicD).val (X (Sum.inr i))) = (orbitD).val (X i) := by
  rw [polynomialSymbolicShearDerivation_X_slot, polynomialSymbolicShearSlot_specialization,
    polynomialShearBasis_coordinate_eval]
  apply Finset.sum_congr rfl
  intro a ha
  rw [polynomialShearOrbitParameterCoordinates_eval, polynomialShearRealificationEquiv_repr]
  split_ifs <;> rfl

theorem polynomialShearOrbitSymbolicDerivation_specialization
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t ((symbolicD).val P) =
      (orbitD).val (patchParameterSpecialization t P) := by
  apply polynomialDerivation_intertwine_of_X (patchParameterSpecialization t) (symbolicD).val (orbitD).val
  intro i
  cases i with
  | inl i =>
    rw [polynomialSymbolicShearDerivation_X_parameter, map_zero]
    simp only [patchParameterSpecialization, aeval_X, Sum.elim_inl, MvPolynomial.derivation_C]
  | inr i =>
    rw [patchParameterSpecialization_X_slot]
    exact polynomialShearOrbitSymbolicDerivation_X_slot_specialization w s hw g t i

theorem polynomialShearOrbitSymbolicExp_specialization
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (polynomialShearExp symbolicD P) =
      polynomialShearExp orbitD (patchParameterSpecialization t P) :=
  polynomialShearExp_intertwine (patchParameterSpecialization t) symbolicD orbitD
    (polynomialShearOrbitSymbolicDerivation_specialization w s hw g t) P

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module VectorPolynomial
open scoped TensorProduct

section Coordinates

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}
variable (s : ℕ) (hw : ∀ i, w i ≤ s) (weight : σ → ℕ)

theorem weightedPolynomialShearReal_adapted_iff_coordinate_support
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)) :
    (polynomialShearFiltration w s hw).realification.Adapted weight p ↔
      ∀ a : PolynomialShearIndex w,
        VectorPolynomial.coordinate
          (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p ∈
          weightedSupportLE weight (polynomialShearDeficit w a) := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  constructor
  · intro hp a α hα
    change α ∈ (VectorPolynomial.coordinate
      (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p).support at hα
    by_contra hdeg
    have hc := ((polynomialShearFiltration w s hw).real_mem_layer_iff_basis_coordinates
      (polynomialShearBasis (R := ℚ) w) (polynomialShearDeficit w)
      (fun j => polynomialShearLayer_span w j) _ _).mp (hp α) a hdeg
    apply (MvPolynomial.mem_support_iff.mp hα)
    rw [VectorPolynomial.coeff_coordinate]
    exact hc
  · intro hp α
    apply ((polynomialShearFiltration w s hw).real_mem_layer_iff_basis_coordinates
      (polynomialShearBasis (R := ℚ) w) (polynomialShearDeficit w)
      (fun j => polynomialShearLayer_span w j) _ _).mpr
    intro a ha
    change (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a)
      (VectorPolynomial.coefficients p α) = 0
    have hc : (VectorPolynomial.coordinate
        (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom p).coeff α = 0 := by
      by_contra hne
      exact ha (hp a (MvPolynomial.mem_support_iff.mpr hne))
    exact (VectorPolynomial.coeff_coordinate _ p α).symm.trans hc

noncomputable def weightedPolynomialShearOrbitParameterCoordinates
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit weight)
    (a : PolynomialShearIndex w) : MvPolynomial σ ℝ :=
  VectorPolynomial.coordinate
    (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom g.log

theorem weightedPolynomialShearOrbitParameterCoordinates_degree
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit weight)
    (a : PolynomialShearIndex w) :
    weightedPolynomialShearOrbitParameterCoordinates s hw weight g a ∈
      weightedSupportLE weight (polynomialShearDeficit w a) :=
  (weightedPolynomialShearReal_adapted_iff_coordinate_support s hw weight g.log).mp g.adapted a

theorem weightedPolynomialShearOrbitParameterCoordinates_eval
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit weight)
    (t : σ → ℝ) (a : PolynomialShearIndex w) :
    MvPolynomial.eval t (weightedPolynomialShearOrbitParameterCoordinates s hw weight g a) =
      ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr
        ((polynomialShearFiltration w s hw).realification.polynomialOrbitRealEval
          weight t g).coord a := by
  exact (VectorPolynomial.coordinate_eval₂
    (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a) t g.log).symm

theorem weightedPolynomialShearOrbitParameterCoordinates_reconstruct
    [Fintype (PolynomialShearIndex w)]
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit weight) :
    VectorPolynomial.ofCoordinates ((polynomialShearBasis (R := ℚ) w).baseChange ℝ)
      (weightedPolynomialShearOrbitParameterCoordinates s hw weight g) = g.log :=
  VectorPolynomial.ofCoordinates_coordinate _ _

end Coordinates

variable {σ : Type*} {d : ℕ}

variable (w : Fin d → ℕ) [Fintype (PolynomialShearIndex w)]
variable (s : ℕ) (hw : ∀ i, w i ≤ s) (weight : σ → ℕ)
variable (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit weight)
variable (t : σ → ℝ)

local notation "orbitD" => polynomialShearRealificationEquiv w
  (NilpotentLieBCHGroup.coord
    (NilpotentLieFiltration.polynomialOrbitRealEval
      (NilpotentLieFiltration.realification (polynomialShearFiltration w s hw))
      weight t g))
local notation "symbolicD" => polynomialSymbolicShearDerivation w
  (weightedPolynomialShearOrbitParameterCoordinates s hw weight g)

theorem weightedPolynomialShearOrbitSymbolicDerivation_X_slot_specialization (i : Fin d) :
    patchParameterSpecialization t ((symbolicD).val (X (Sum.inr i))) = (orbitD).val (X i) := by
  rw [polynomialSymbolicShearDerivation_X_slot, polynomialSymbolicShearSlot_specialization,
    polynomialShearBasis_coordinate_eval]
  apply Finset.sum_congr rfl
  intro a ha
  rw [weightedPolynomialShearOrbitParameterCoordinates_eval, polynomialShearRealificationEquiv_repr]
  split_ifs <;> rfl

theorem weightedPolynomialShearOrbitSymbolicDerivation_specialization
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t ((symbolicD).val P) =
      (orbitD).val (patchParameterSpecialization t P) := by
  apply polynomialDerivation_intertwine_of_X (patchParameterSpecialization t) (symbolicD).val (orbitD).val
  intro i
  cases i with
  | inl i =>
    rw [polynomialSymbolicShearDerivation_X_parameter, map_zero]
    simp only [patchParameterSpecialization, aeval_X, Sum.elim_inl, MvPolynomial.derivation_C]
  | inr i =>
    rw [patchParameterSpecialization_X_slot]
    exact weightedPolynomialShearOrbitSymbolicDerivation_X_slot_specialization w s hw weight g t i

theorem weightedPolynomialShearOrbitSymbolicExp_specialization
    (P : MvPolynomial (σ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (polynomialShearExp symbolicD P) =
      polynomialShearExp orbitD (patchParameterSpecialization t P) :=
  polynomialShearExp_intertwine (patchParameterSpecialization t) symbolicD orbitD
    (weightedPolynomialShearOrbitSymbolicDerivation_specialization w s hw weight g t) P

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LayerSamplingRankAffine
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem monomialScale_const_mul_degree {I : Type*} (T : I → ℝ) (c : ℝ) (α : I →₀ ℕ) :
    monomialScale (fun i => c * T i) α = c ^ α.degree * monomialScale T α := by
  classical
  simp only [monomialScale, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem monomialScale_le_const_mul {I : Type*} (N L : I → ℝ)
    (hN : ∀ i, 0 ≤ N i) (c : ℝ) (hNL : ∀ i, N i ≤ c * L i) (α : I →₀ ℕ) :
    monomialScale N α ≤ c ^ α.degree * monomialScale L α := by
  rw [← monomialScale_const_mul_degree]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hN i) _)
    (fun i _ => pow_le_pow_left₀ (hN i) (hNL i) _)

theorem PolynomialRationalApproximation.homogeneous_dilation_pullback {I : Type*}
    (N L : I → ℝ) (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q h : ℕ) (hq : 0 < q) (K : ℝ) (_hK : 1 ≤ K)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (R R' : ℝ) (hden : (q : ℝ) ^ h * R ≤ R') (hslow : K ^ h * R ≤ R')
    (P : MvPolynomial I ℝ) (hP : P.IsHomogeneous h)
    (happrox : PolynomialRationalApproximation L R (C ((q : ℝ) ^ h) * P)) :
    PolynomialRationalApproximation N R' P := by
  classical
  obtain ⟨D, hD, hDR, Q, hQ⟩ := happrox
  have hR : 0 ≤ R := (Nat.cast_nonneg D).trans hDR
  have hqpow : 0 < (q : ℝ) ^ h := pow_pos (by exact_mod_cast hq) h
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hR' : 0 ≤ R' := (mul_nonneg hqpow.le hR).trans hden
  refine ⟨q ^ h * D, Nat.mul_pos (Nat.pow_pos hq) hD, ?_,
    homogeneousComponent h Q, ?_⟩
  · push_cast
    exact (mul_le_mul_of_nonneg_left hDR hqpow.le).trans hden
  · intro α
    by_cases hα : α.degree = h
    · rw [coeff_homogeneousComponent, ite_eq_left hα]
      have hid : P.coeff α - ((Q.coeff α : ℤ) : ℝ) / (q ^ h * D : ℕ) =
          ((q : ℝ) ^ h * P.coeff α - ((Q.coeff α : ℤ) : ℝ) / D) / (q : ℝ) ^ h := by
        push_cast
        field_simp
      rw [hid, abs_div, abs_of_pos hqpow]
      have hscale := monomialScale_le_const_mul N L (fun i => (hN i).le) (K * q) hNL α
      rw [hα, mul_pow] at hscale
      have hscaleN := monomialScale_pos N hN α
      have hscaleL := monomialScale_pos L hL α
      calc
        _ ≤ (R / monomialScale L α) / (q : ℝ) ^ h :=
          div_le_div_of_nonneg_right (by simpa only [coeff_C_mul] using hQ α) hqpow.le
        _ ≤ K ^ h * R / monomialScale N α := by
          rw [div_div]
          apply (div_le_div_iff₀ (mul_pos hscaleL hqpow) hscaleN).mpr
          calc
            R * monomialScale N α ≤ R * (K ^ h * (q : ℝ) ^ h * monomialScale L α) :=
              mul_le_mul_of_nonneg_left hscale hR
            _ = (K ^ h * R) * (monomialScale L α * (q : ℝ) ^ h) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hslow hscaleN.le
    · rw [hP.coeff_eq_zero hα, coeff_homogeneousComponent, ite_eq_right hα, Int.cast_zero,
        zero_div, sub_zero, abs_zero]
      exact div_nonneg hR' (monomialScale_pos N hN α).le

theorem PolynomialRationalApproximation.homogeneous_dilation_pullback_max {I : Type*}
    (N L : I → ℝ) (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q h : ℕ) (hq : 0 < q) (K : ℝ) (hK : 1 ≤ K)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (R : ℝ) (P : MvPolynomial I ℝ) (hP : P.IsHomogeneous h)
    (happrox : PolynomialRationalApproximation L R (C ((q : ℝ) ^ h) * P)) :
    PolynomialRationalApproximation N (max ((q : ℝ) ^ h) (K ^ h) * R) P := by
  have hR : 0 ≤ R := by
    obtain ⟨D, _, hDR, _⟩ := happrox
    exact (Nat.cast_nonneg D).trans hDR
  exact happrox.homogeneous_dilation_pullback N L hN hL q h hq K hK hNL R _
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR) P hP

theorem PolynomialRationalApproximation.affine_pullback {I : Type*}
    (N L : I → ℝ) (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q h : ℕ) (hq : 0 < q) (r : I → ℤ) (K : ℝ) (hK : 1 ≤ K)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (R R' : ℝ) (hden : (q : ℝ) ^ h * R ≤ R') (hslow : K ^ h * R ≤ R')
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ h)
    (happrox : PolynomialRationalApproximation L R
      (homogeneousComponent h (residueAffinePolynomial q r P))) :
    PolynomialRationalApproximation N R' (homogeneousComponent h P) := by
  rw [residueAffinePolynomial_homogeneousComponent q h r P hP] at happrox
  exact happrox.homogeneous_dilation_pullback N L hN hL q h hq K hK hNL R R'
    hden hslow (homogeneousComponent h P) (homogeneousComponent_isHomogeneous _ _)

theorem PolynomialRationalApproximation.affine_pullback_max {I : Type*}
    (N L : I → ℝ) (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q h : ℕ) (hq : 0 < q) (r : I → ℤ) (K : ℝ) (hK : 1 ≤ K)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (R : ℝ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ h)
    (happrox : PolynomialRationalApproximation L R
      (homogeneousComponent h (residueAffinePolynomial q r P))) :
    PolynomialRationalApproximation N (max ((q : ℝ) ^ h) (K ^ h) * R)
      (homogeneousComponent h P) := by
  rw [residueAffinePolynomial_homogeneousComponent q h r P hP] at happrox
  exact happrox.homogeneous_dilation_pullback_max N L hN hL q h hq K hK hNL R
    (homogeneousComponent h P) (homogeneousComponent_isHomogeneous _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residueAffinePolynomial_eval_real {I : Type*} (q : ℕ) (r : I → ℤ)
    (x : I → ℝ) (P : MvPolynomial I ℝ) :
    MvPolynomial.eval x (residueAffinePolynomial q r P) =
      MvPolynomial.eval (fun i => (r i : ℝ) + (q : ℝ)*x i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [residueAffinePolynomial]
  | add P Q hP hQ =>
    simpa only [residueAffinePolynomial, map_add] using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [residueAffinePolynomial, map_mul, MvPolynomial.eval₂Hom_X', map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X] at *
    rw [hP]

namespace VectorPolynomial

noncomputable def residueAffine {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : ℕ) (r : I → ℤ) : VectorPolynomial I ℝ V →ₗ[ℝ] VectorPolynomial I ℝ V :=
  substitute (fun i => MvPolynomial.C (r i : ℝ) +
    MvPolynomial.C (q : ℝ) * MvPolynomial.X i)

theorem eval_residueAffine {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : ℕ) (r : I → ℤ) (x : I → ℝ) (P : VectorPolynomial I ℝ V) :
    eval x (residueAffine q r P) = eval (fun i => (r i : ℝ) + (q : ℝ)*x i) P := by
  simp only [residueAffine, eval_substitute, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]

theorem integerRowPolynomial_residueAffine {I J : Type*} [Fintype J]
    (a : J → ℤ) (q : ℕ) (r : I → ℤ) (P : VectorPolynomial I ℝ (J → ℝ)) :
    integerRowPolynomial a (residueAffine q r P) =
      residueAffinePolynomial q r (integerRowPolynomial a P) := by
  apply MvPolynomial.funext
  intro x
  rw [integerRowPolynomial_eval, eval_residueAffine,
    residueAffinePolynomial_eval_real, integerRowPolynomial_eval]

end VectorPolynomial

theorem HasLayerSamplingRank.residueAffine {I J : Type*} [Fintype J]
    {h : ℕ} {N L : I → ℝ} {Rbig Rsmall : ℝ}
    {W : Submodule ℝ (J → ℝ)} {P : VectorPolynomial I ℝ (J → ℝ)}
    (hrank : HasLayerSamplingRank h N Rbig W P)
    (hP : VectorPolynomial.DegreeLE (fun _ => 1) h P)
    (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q : ℕ) (hq : 0 < q) (r : I → ℤ) (K : ℝ)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (hrow : Rsmall ≤ Rbig)
    (hden : (q : ℝ)^h * Rsmall ≤ Rbig)
    (hslow : K^h * Rsmall ≤ Rbig) :
    HasLayerSamplingRank h L Rsmall W (VectorPolynomial.residueAffine q r P) := by
  intro a ha hw happ
  apply hrank a (fun j => (ha j).trans hrow) hw
  rw [VectorPolynomial.integerRowPolynomial_residueAffine] at happ
  have hcomparison (i : I) : N i ≤ max 1 K * (q : ℝ) * L i := by
    apply (hNL i).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Nat.cast_nonneg q)) (hL i).le
  have hslow' : (max 1 K)^h * Rsmall ≤ Rbig := by
    by_cases hK : K ≤ 1
    · simpa only [max_eq_left hK, one_pow, one_mul] using hrow
    · simpa only [max_eq_right (le_of_not_ge hK)] using hslow
  exact happ.affine_pullback N L hN hL q h hq r (max 1 K) (le_max_left _ _)
    hcomparison Rsmall Rbig hden hslow' (VectorPolynomial.integerRowPolynomial a P)
    (VectorPolynomial.integerRowPolynomial_totalDegree_le a hP)

theorem HasLayerSamplingRank.residueAffine_homogeneousPart {I J : Type*} [Fintype J]
    {h : ℕ} {N L : I → ℝ} {Rbig Rsmall : ℝ}
    {W : Submodule ℝ (J → ℝ)} {P : VectorPolynomial I ℝ (J → ℝ)}
    (hrank : HasLayerSamplingRank h N Rbig W P)
    (hP : VectorPolynomial.DegreeLE (fun _ => 1) h P)
    (hN : ∀ i, 0 < N i) (hL : ∀ i, 0 < L i)
    (q : ℕ) (hq : 0 < q) (r : I → ℤ) (K : ℝ)
    (hNL : ∀ i, N i ≤ K * (q : ℝ) * L i)
    (hrow : Rsmall ≤ Rbig)
    (hden : (q : ℝ)^h * Rsmall ≤ Rbig)
    (hslow : K^h * Rsmall ≤ Rbig) :
    HasLayerSamplingRank h L Rsmall W
      (VectorPolynomial.homogeneousPart h (VectorPolynomial.residueAffine q r P)) :=
  (hasLayerSamplingRank_homogeneousPart_iff h L Rsmall W _).mpr
    (hrank.residueAffine hP hN hL q hq r K hNL hrow hden hslow)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PolynomialShearNilmanifold
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) [Fintype (PolynomialShearIndex w)]

noncomputable def polynomialShearLayerBasis (r : ℕ) :
    Basis {j : Fin (Fintype.card (PolynomialShearIndex w)) // r ≤ polynomialShearOrderedWeight w j}
      ℚ (polynomialShearLayer (R := ℚ) w r) :=
  supportedSubmoduleBasis (polynomialShearOrderedBasis w) (polynomialShearLayer w r)
    {j | r ≤ polynomialShearOrderedWeight w j} (polynomialShearOrderedBasis_layers w r)

theorem polynomialShearLayerBasis_height (r : ℕ)
    (i : {j : Fin (Fintype.card (PolynomialShearIndex w)) // r ≤ polynomialShearOrderedWeight w j}) (j) :
    RationalHeightLE ((polynomialShearOrderedBasis w).repr
      (polynomialShearLayerBasis w r i).val j) 1 := by
  rw [polynomialShearLayerBasis, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one (polynomialShearOrderedBasis w) _ _

noncomputable def polynomialShearLayerIndexEquiv (r : ℕ) :
    {j : Fin (Fintype.card (PolynomialShearIndex w)) // r ≤ polynomialShearOrderedWeight w j} ≃
      Fin (finrank ℚ (polynomialShearLayer (R := ℚ) w r)) := by
  classical
  exact Fintype.equivFinOfCardEq (finrank_eq_card_basis (polynomialShearLayerBasis w r)).symm

noncomputable def polynomialShearLayerFinBasis (r : ℕ) :
    Basis (Fin (finrank ℚ (polynomialShearLayer (R := ℚ) w r)))
      ℚ (polynomialShearLayer (R := ℚ) w r) :=
  (polynomialShearLayerBasis w r).reindex (polynomialShearLayerIndexEquiv w r)

theorem polynomialShearLayerFinBasis_height (r : ℕ) (i j) :
    RationalHeightLE ((polynomialShearOrderedBasis w).repr
      (polynomialShearLayerFinBasis w r i).val j) 1 := by
  rw [polynomialShearLayerFinBasis, Basis.reindex_apply]
  exact polynomialShearLayerBasis_height w r _ _

noncomputable def polynomialShearNilmanifold (s : ℕ) (hw : ∀ i, w i ≤ s) :
    RationalFilteredNilmanifold (PolynomialShearLieAlgebra w ℚ) s
      (Fintype.card (PolynomialShearIndex w)) where
  filtration := polynomialShearFiltration w s hw
  basis := polynomialShearOrderedBasis w
  layerBasis i := polynomialShearLayerFinBasis w (i.val + 1)
  lattice := polynomialShearLattice w s hw
  grid := s.factorial
  grid_pos := Nat.factorial_pos s
  inner_grid := polynomialShearOrderedBasis_inner_grid w s hw
  outer_grid := polynomialShearOrderedBasis_outer_grid w s hw

theorem polynomialShearNilmanifold_complexity (s : ℕ) (hpos : ∀ i, 0 < w i)
    (hw : ∀ i, w i ≤ s) {p : ℝ} (hp : 0 ≤ p)
    (hd : (Fintype.card (PolynomialShearIndex w) : ℝ) ≤ p)
    (hf : (s.factorial : ℝ) ≤ Real.exp p)
    (hH : ((2 * s + 1 : ℕ) : ℝ) ≤ Real.exp p) :
    (polynomialShearNilmanifold w s hw).GeometryComplexityLE p := by
  refine ⟨hd, hf, ?_, ?_⟩
  · intro i j k
    exact rationalLogHeight_le_of_height (polynomialShearOrderedBasis_structure_height w s hpos hw i j k) hH
  · intro i j k
    exact rationalLogHeight_le_of_height (polynomialShearLayerFinBasis_height w (i.val + 1) j k)
      (by simpa using Real.one_le_exp_iff.mpr hp)

theorem polynomialShearNilmanifold_complexity_budget (s : ℕ) (hpos : ∀ i, 0 < w i)
    (hw : ∀ i, w i ≤ s) :
    (polynomialShearNilmanifold w s hw).GeometryComplexityLE
      ((Fintype.card (PolynomialShearIndex w) + s.factorial + 2 * s + 1 : ℕ) : ℝ) := by
  let n := Fintype.card (PolynomialShearIndex w) + s.factorial + 2 * s + 1
  have hn : (Fintype.card (PolynomialShearIndex w) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show Fintype.card (PolynomialShearIndex w) ≤ n by dsimp [n]; omega)
  have hf : (s.factorial : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show s.factorial ≤ n by dsimp [n]; omega)
  have hH : ((2 * s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * s + 1 ≤ n by dsimp [n]; omega)
  have he : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  exact polynomialShearNilmanifold_complexity w s hpos hw (Nat.cast_nonneg n) hn
    (hf.trans he) (hH.trans he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchShearOrbitConverse
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*}

theorem realPolynomialMass_weightedComponent_le (w : σ → ℕ) (n : ℕ) (P : MvPolynomial σ ℝ) :
    realPolynomialMass (weightedHomogeneousComponent w n P) ≤ realPolynomialMass P := by
  classical
  unfold realPolynomialMass
  rw [support_weightedHomogeneousComponent]
  calc
    _ = ∑ α ∈ P.support.filter (fun α => Finsupp.weight w α = n), |P.coeff α| := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [coeff_weightedHomogeneousComponent, ite_eq_left (Finset.mem_filter.mp hα).2]
    _ ≤ ∑ α ∈ P.support, |P.coeff α| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)

theorem realPolynomialMass_zeroParameterEval_le (P : MvPolynomial (σ ⊕ τ) ℝ) :
    realPolynomialMass (aeval (Sum.elim (fun _ : σ => (0 : MvPolynomial τ ℝ)) X) P) ≤
      realPolynomialMass P := by
  have h := realPolynomialMass_substitution_le P
    (Sum.elim (fun _ : σ => (0 : MvPolynomial τ ℝ)) X) (M := 1) le_rfl (by
      intro a
      cases a with
      | inl i => simpa only [Sum.elim_inl, realPolynomialMass_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
      | inr i => simp only [Sum.elim_inr, realPolynomialMass_X, le_refl]) le_rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
  simpa only [one_pow, mul_one, MvPolynomial.coe_eval₂Hom] using h

namespace PolynomialSlots

variable {d : ℕ} {w : Fin d → ℕ}

theorem topPart_specializeCenter_mass_le (A : PolynomialSlots σ d w) (i : Fin d) :
    realPolynomialMass (rename (earlierSlot i) (A.topPart.specializeCenter 0 i)) ≤
      realPolynomialMass (A.center i) := by
  apply (realPolynomialMass_rename_le _ _).trans
  have hs : A.topPart.specializeCenter 0 i =
      aeval (Sum.elim (fun _ : σ => (0 : MvPolynomial (Fin i.val) ℝ)) X) (A.topPart.center i) := by
    simp only [specializeCenter, Pi.zero_apply, map_zero]
  rw [hs]
  exact (realPolynomialMass_zeroParameterEval_le _).trans
    (realPolynomialMass_weightedComponent_le _ _ _)

theorem center_mass_le_of_normalized [Fintype σ] (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s)
    (hA : ∀ i α, |(A.center i).coeff α| ≤ 1 / 2) (i : Fin d) :
    realPolynomialMass (A.center i) ≤ ((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ) := by
  have hdegree : (A.center i).totalDegree ≤ s :=
    (totalDegree_le_of_positive_weightedSupport (patchVariableWeight w i) (by
      intro a
      cases a with
      | inl j => exact le_rfl
      | inr j => exact hpos (earlierSlot i j)) (A.degree i)).trans (hw i)
  have hmass : realPolynomialMass (A.center i) ≤ ((A.center i).support.card : ℝ) := by
    unfold realPolynomialMass
    calc
      _ ≤ ∑ _α ∈ (A.center i).support, (1 : ℝ) :=
        Finset.sum_le_sum (fun α _ => (hA i α).trans (by norm_num))
      _ = _ := by simp
  apply hmass.trans
  have hcard := polynomial_support_card_le (A.center i) hdegree
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  exact_mod_cast hcard.trans (Nat.mul_le_mul_left (s + 1)
    (Nat.pow_le_pow_left (by omega : Fintype.card σ + i.val + 1 ≤ Fintype.card σ + d + 1) s))

end PolynomialSlots
end Erdos3

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def shearTransformedSlots (A : PolynomialSlots σ d w)
    (hw : Monotone w) (e : WeightedLoweringAut w ℝ) : TriangularSlots d where
  center x i := x i - aeval (polynomialSubstitutionPoint e.val.toAlgHom x)
    (A.topResidualEquiv (X i))
  lower i x y hxy := by
    have hd := weightedLoweringSubstitution_difference e hw i x y hxy
    have htop :
        aeval (polynomialSubstitutionPoint e.val.toAlgHom x)
            (rename (earlierSlot i) (A.topPart.specializeCenter 0 i)) =
        aeval (polynomialSubstitutionPoint e.val.toAlgHom y)
            (rename (earlierSlot i) (A.topPart.specializeCenter 0 i)) := by
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
      apply congrArg (fun f : Fin i.val → ℝ => aeval f (A.topPart.specializeCenter 0 i))
      funext j
      exact weightedLoweringSubstitution_prefix e hw i x y hxy (earlierSlot i j) j.isLt
    rw [A.topResidualEquiv_X, map_sub, map_sub, aeval_X, aeval_X, htop]
    linarith

theorem shearTransformedSlots_residual (A : PolynomialSlots σ d w)
    (hw : Monotone w) (e : WeightedLoweringAut w ℝ) (b : Fin d → ℤ) :
    (A.shearTransformedSlots hw e).residual b =
      fun i => aeval (polynomialSubstitutionPoint e.val.toAlgHom (fun j => (b j : ℝ)))
        (A.topResidualEquiv (X i)) := by
  funext i
  change (b i : ℝ) - ((b i : ℝ) - _) = _
  ring

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialPatch

variable {σ : Type*} {s d : ℕ}

theorem shearSummand_eq_residual (A : PolynomialPatch σ s d)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.Group) (b : Fin d → ℤ) :
    A.shearKernel (polynomialShearRealPointAction A.weight s A.weight_le g (fun i => (b i : ℝ))) =
      A.kernel.value ((A.form.shearTransformedSlots A.weight_mono
        (polynomialShearRealAutEquiv A.weight s A.weight_le g)⁻¹).residual b) := by
  rw [PolynomialSlots.shearTransformedSlots_residual]
  rfl

theorem shearSummand_unique (A : PolynomialPatch σ s d)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.Group)
    {b c : Fin d → ℤ}
    (hb : A.shearKernel (polynomialShearRealPointAction A.weight s A.weight_le g
      (fun i => (b i : ℝ))) ≠ 0)
    (hc : A.shearKernel (polynomialShearRealPointAction A.weight s A.weight_le g
      (fun i => (c i : ℝ))) ≠ 0) : b = c := by
  rw [A.shearSummand_eq_residual] at hb hc
  exact TriangularSlots.contributing_unique _ A.kernel hb hc

theorem shearOrbitSum_eq_patchValue (A : PolynomialPatch σ s d)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.Group) :
    polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel g =
      (A.form.shearTransformedSlots A.weight_mono
        (polynomialShearRealAutEquiv A.weight s A.weight_le g)⁻¹).patchValue A.kernel := by
  unfold polynomialShearOrbitSum TriangularSlots.patchValue
  exact tsum_congr (A.shearSummand_eq_residual g)

theorem shearObservable_mem_Icc (A : PolynomialPatch σ s d)
    (x : (polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) : A.shearObservable x ∈ Set.Icc (0 : ℝ) 1 := by
  refine Quotient.inductionOn x ?_
  intro g
  change polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel g ∈ Set.Icc (0 : ℝ) 1
  rw [A.shearOrbitSum_eq_patchValue]
  exact TriangularSlots.patchValue_mem_Icc _ A.kernel

theorem abs_shearObservable_le_one (A : PolynomialPatch σ s d)
    (x : (polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) : |A.shearObservable x| ≤ 1 := by
  rw [abs_of_nonneg (A.shearObservable_mem_Icc x).1]
  exact (A.shearObservable_mem_Icc x).2

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*} {s d : ℕ}

noncomputable def symbolicShearPrefixSubstitution (i : Fin d) :
    τ ⊕ Fin d → MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a))
    (fun j => if h : j.val < i.val then X (Sum.inr ⟨j.val, h⟩) else 0)

theorem symbolicShearPrefixSubstitution_degree (w : Fin d → ℕ) (i : Fin d)
    (v : τ ⊕ Fin d) :
    symbolicShearPrefixSubstitution i v ∈
      weightedSupportLE (patchVariableWeight w i) (Sum.elim (fun _ : τ => 1) w v) := by
  classical
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
      dsimp only [symbolicShearPrefixSubstitution, Sum.elim_inr]
      split_ifs with h
      · have hj : earlierSlot i ⟨j.val, h⟩ = j := Fin.ext rfl
        have hx := weightedSupportLE_X (R := ℝ)
          (patchVariableWeight (σ := τ) w i) (Sum.inr ⟨j.val, h⟩)
        change _ ∈ weightedSupportLE _ (w (earlierSlot i ⟨j.val, h⟩)) at hx
        rw [hj] at hx
        exact hx
      · exact Submodule.zero_mem _

namespace PolynomialPatch

variable (A : PolynomialPatch σ s d)
  (f : MvPolynomial (τ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (τ ⊕ Fin d) ℝ)

noncomputable def symbolicShearFullCenter (i : Fin d) : MvPolynomial (τ ⊕ Fin d) ℝ :=
  X (Sum.inr i) - f (rename Sum.inr (A.form.topResidualEquiv (X i)))

variable
  (hdegree : ∀ {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ},
    P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 1) A.weight) n →
    f P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 1) A.weight) n)

include hdegree in
theorem symbolicShearFullCenter_degree (i : Fin d) :
    A.symbolicShearFullCenter f i ∈
      weightedSupportLE (Sum.elim (fun _ : τ => 1) A.weight) (A.weight i) := by
  apply (weightedSupportLE _ _).sub_mem (weightedSupportLE_X _ (Sum.inr i))
  apply hdegree
  apply polynomialHom_preserves_weightedDegree A.weight _ (rename Sum.inr) _
    (A.form.topResidualEquiv_degree (weightedSupportLE_X A.weight i))
  intro j
  rw [rename_X]
  exact weightedSupportLE_X _ (Sum.inr j)

noncomputable def symbolicShearForm : PolynomialSlots τ d A.weight where
  center i := aeval (symbolicShearPrefixSubstitution i) (A.symbolicShearFullCenter f i)
  degree i := weightedSupportLE_aeval _ _ _
    (symbolicShearPrefixSubstitution_degree A.weight i)
    (A.symbolicShearFullCenter_degree f hdegree i)

noncomputable def symbolicShearPatch : PolynomialPatch τ s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.symbolicShearForm f hdegree
  kernel := A.kernel

variable (e : (τ → ℝ) → WeightedLoweringAut A.weight ℝ)
  (hspecialize : ∀ t P, patchParameterSpecialization t (f P) =
    (e t).val (patchParameterSpecialization t P))

include hspecialize in
theorem symbolicShearFullCenter_eval (t : τ → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    aeval (Sum.elim t x) (A.symbolicShearFullCenter f i) =
      (A.form.shearTransformedSlots A.weight_mono (e t)).center x i := by
  rw [symbolicShearFullCenter, map_sub, aeval_X]
  change x i - _ = x i - _
  congr 1
  rw [← patchParameterSpecialization_eval, hspecialize]
  have hsp : patchParameterSpecialization t
      (rename Sum.inr (A.form.topResidualEquiv (X i))) = A.form.topResidualEquiv (X i) := by
    rw [patchParameterSpecialization, MvPolynomial.aeval_rename]
    exact MvPolynomial.aeval_X_left_apply _
  rw [hsp]
  exact (polynomialSubstitutionPoint_aeval (e t).val.toAlgHom x
    (A.form.topResidualEquiv (X i))).symm

include hspecialize in
theorem symbolicShearForm_slots (t : τ → ℝ) :
    (A.symbolicShearForm f hdegree).slots t =
      A.form.shearTransformedSlots A.weight_mono (e t) := by
  classical
  apply TriangularSlots.ext
  intro x i
  let y : Fin d → ℝ := fun j => if j.val < i.val then x j else 0
  have hy : ∀ j : Fin d, j < i → y j = x j := by
    intro j hj
    exact ite_eq_left hj
  have heval :
      (fun v => aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (symbolicShearPrefixSubstitution i v)) = Sum.elim t y := by
    funext v
    cases v with
    | inl a => simp [symbolicShearPrefixSubstitution]
    | inr j =>
        dsimp only [symbolicShearPrefixSubstitution, Sum.elim_inr, y]
        split_ifs with h
        · exact aeval_X _ _
        · exact map_zero _
  change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
    (aeval (symbolicShearPrefixSubstitution i) (A.symbolicShearFullCenter f i)) = _
  rw [MvPolynomial.comp_aeval_apply, heval,
    A.symbolicShearFullCenter_eval f e hspecialize]
  exact (A.form.shearTransformedSlots A.weight_mono (e t)).lower i y x hy

include hspecialize in
theorem symbolicShearPatch_value (t : τ → ℝ) :
    (A.symbolicShearPatch f hdegree).value t =
      ∑' b : Fin d → ℤ, A.kernel.value
        (fun i => aeval (polynomialSubstitutionPoint (e t).val.toAlgHom
          (fun j => (b j : ℝ))) (A.form.topResidualEquiv (X i))) := by
  change ((A.symbolicShearForm f hdegree).slots t).patchValue A.kernel = _
  rw [A.symbolicShearForm_slots f hdegree e hspecialize]
  simp only [TriangularSlots.patchValue, PolynomialSlots.shearTransformedSlots_residual]

include hspecialize in
theorem symbolicShearPatch_value_eq_observable
    (g : (τ → ℝ) → (polynomialShearFiltration A.weight s A.weight_le).realification.Group)
    (he : ∀ t, e t = (polynomialShearRealAutEquiv A.weight s A.weight_le (g t))⁻¹)
    (t : τ → ℝ) :
    (A.symbolicShearPatch f hdegree).value t =
      A.shearObservable (QuotientGroup.mk (g t)) := by
  rw [A.symbolicShearPatch_value f hdegree e hspecialize]
  unfold shearObservable polynomialShearQuotientSum
  change _ = polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel (g t)
  rw [he t]
  rfl

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem topResidualEquiv_X_mass (A : PolynomialSlots σ d w)
    {M : ℝ} (hA : ∀ i, realPolynomialMass (A.center i) ≤ M) (i : Fin d) :
    realPolynomialMass (A.topResidualEquiv (X i)) ≤ 1 + M := by
  rw [A.topResidualEquiv_X]
  exact (realPolynomialMass_sub_le _ _).trans
    (by simpa only [realPolynomialMass_X] using
      add_le_add (le_refl (1 : ℝ)) ((A.topPart_specializeCenter_mass_le i).trans (hA i)))

theorem topResidualEquiv_inverse_mass (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i, realPolynomialMass (A.center i) ≤ M)
    {n : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ weightedSupportLE w n) :
    realPolynomialMass (A.topResidualEquiv.symm P) ≤ realPolynomialMass P * (1 + M) ^ (n * d) := by
  apply triangularPolynomialEquiv_inverse_mass w hpos _ A.topResidualShift_degree hM _ hP
  intro i
  rw [map_neg, realPolynomialMass_neg]
  exact (A.topPart_specializeCenter_mass_le i).trans (hA i)

theorem topResidualEquiv_inverse_X_mass (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, realPolynomialMass (A.center i) ≤ M) (i : Fin d) :
    realPolynomialMass (A.topResidualEquiv.symm (X i)) ≤ (1 + M) ^ (s * d) := by
  have h := A.topResidualEquiv_inverse_mass hpos hM hA (weightedSupportLE_X w i)
  rw [realPolynomialMass_X, one_mul] at h
  exact h.trans (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right d (hw i)))

theorem topResidualEquiv_inverse_eval_bound (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, realPolynomialMass (A.center i) ≤ M)
    (y : Fin d → ℝ) (hy : ∀ i, |y i| ≤ 1) (i : Fin d) :
    |aeval y (A.topResidualEquiv.symm (X i))| ≤ (1 + M) ^ (s * d) :=
  (mvPolynomial_eval_abs_le_sum_coeff (A.topResidualEquiv.symm (X i)) y hy).trans
    (A.topResidualEquiv_inverse_X_mass hpos s hw hM hA i)

theorem topResidualPoint_preimage_bound (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, realPolynomialMass (A.center i) ≤ M)
    (x : Fin d → ℝ) (hx : ∀ i, |aeval x (A.topResidualEquiv (X i))| ≤ 1) (i : Fin d) :
    |x i| ≤ (1 + M) ^ (s * d) := by
  have hinv : aeval (polynomialSubstitutionPoint A.topResidualEquiv.toAlgHom x)
      (A.topResidualEquiv.symm (X i)) = x i := by
    rw [polynomialSubstitutionPoint_aeval]
    change aeval x (A.topResidualEquiv (A.topResidualEquiv.symm (X i))) = x i
    rw [AlgEquiv.apply_symm_apply, aeval_X]
  rw [← hinv]
  exact A.topResidualEquiv_inverse_eval_bound hpos s hw hM hA _ hx i

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

theorem shearKernel_support_bound (A : PolynomialPatch σ s d)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M)
    (x : Fin d → ℝ) (hx : A.shearKernel x ≠ 0) (i : Fin d) :
    |x i| ≤ (1 + M) ^ (s * d) := by
  apply A.form.topResidualPoint_preimage_bound A.weight_pos s A.weight_le hM hA x _ i
  intro j
  have h := A.kernel.support _ hx j
  exact h.trans (by norm_num)

theorem normalized_shearKernel_support_bound [Fintype σ] (A : PolynomialPatch σ s d)
    (hA : ∀ i α, |(A.form.center i).coeff α| ≤ 1 / 2)
    (x : Fin d → ℝ) (hx : A.shearKernel x ≠ 0) (i : Fin d) :
    |x i| ≤ (1 + (((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ) : ℝ)) ^ (s * d) := by
  apply A.shearKernel_support_bound (by positivity) _ x hx i
  exact A.form.center_mass_le_of_normalized A.weight_pos s A.weight_le hA

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*} {s d : ℕ}

theorem symbolicShearPrefixSubstitution_slot_degree (w : Fin d → ℕ) (i : Fin d)
    (v : τ ⊕ Fin d) :
    symbolicShearPrefixSubstitution i v ∈
      weightedSupportLE (patchSlotWeight w i) (Sum.elim (fun _ : τ => 0) w v) := by
  classical
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
      dsimp only [symbolicShearPrefixSubstitution, Sum.elim_inr]
      split_ifs with h
      · have hj : earlierSlot i ⟨j.val, h⟩ = j := Fin.ext rfl
        have hx := weightedSupportLE_X (R := ℝ)
          (patchSlotWeight (σ := τ) w i) (Sum.inr ⟨j.val, h⟩)
        change _ ∈ weightedSupportLE _ (w (earlierSlot i ⟨j.val, h⟩)) at hx
        rw [hj] at hx
        exact hx
      · exact Submodule.zero_mem _

namespace PolynomialPatch

variable (A : PolynomialPatch σ s d)

noncomputable def symbolicShearTopCenter (i : Fin d) : MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  aeval (Sum.elim (fun _ : σ => 0) (fun j => X (Sum.inr j))) (A.form.topPart.center i)

theorem symbolicShearTopCenter_eq (i : Fin d) :
    A.symbolicShearTopCenter (τ := τ) i =
      rename Sum.inr (A.form.topPart.specializeCenter 0 i) := by
  unfold symbolicShearTopCenter PolynomialSlots.specializeCenter
  rw [MvPolynomial.rename_eq_aeval, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun v => aeval v (A.form.topPart.center i))
  funext v
  cases v <;> simp

theorem symbolicShearTopCenter_homogeneous (i : Fin d) :
    (A.symbolicShearTopCenter (τ := τ) i).IsWeightedHomogeneous
      (patchSlotWeight A.weight i) (A.weight i) := by
  apply isWeightedHomogeneous_algHom (patchSlotWeight A.weight i)
    (patchSlotWeight A.weight i) _ _ (A.form.topPart_homogeneous i)
  intro v
  rw [aeval_X]
  cases v with
  | inl a => exact isWeightedHomogeneous_zero ℝ _ _
  | inr j => exact isWeightedHomogeneous_X ℝ _ (Sum.inr j)

theorem symbolicShearPrefix_topResidual (i : Fin d) :
    aeval (symbolicShearPrefixSubstitution (τ := τ) i)
      (X (Sum.inr i) - rename Sum.inr (A.form.topResidualEquiv (X i))) =
      A.symbolicShearTopCenter i := by
  classical
  simp only [PolynomialSlots.topResidualEquiv_X, map_sub, rename_X, sub_sub_cancel]
  rw [A.symbolicShearTopCenter_eq]
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename,
    MvPolynomial.rename_eq_aeval]
  apply congrArg (fun v => aeval v (A.form.topPart.specializeCenter 0 i))
  funext j
  simp only [Function.comp_apply, symbolicShearPrefixSubstitution, Sum.elim_inr,
    earlierSlot, dite_eq_left j.isLt]

variable
  (f : MvPolynomial (τ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (τ ⊕ Fin d) ℝ)
  (hdegree : ∀ {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ},
    P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 1) A.weight) n →
    f P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 1) A.weight) n)
  (hlower : ∀ {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ},
    P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 0) A.weight) n →
    f P - P ∈ weightedSupportLT (Sum.elim (fun _ : τ => 0) A.weight) n)

include hlower in
theorem symbolicShearForm_center_sub_top_lower (i : Fin d) :
    (A.symbolicShearForm f hdegree).center i - A.symbolicShearTopCenter i ∈
      weightedSupportLT (patchSlotWeight A.weight i) (A.weight i) := by
  have hP : rename (Sum.inr : Fin d → τ ⊕ Fin d) (A.form.topResidualEquiv (X i)) ∈
      weightedSupportLE (Sum.elim (fun _ : τ => 0) A.weight) (A.weight i) := by
    apply polynomialHom_preserves_weightedDegree A.weight _ (rename Sum.inr) _
      (A.form.topResidualEquiv_degree (weightedSupportLE_X A.weight i))
    intro j
    rw [rename_X]
    exact weightedSupportLE_X _ (Sum.inr j)
  have hh := (weightedSupportLT _ _).neg_mem (hlower hP)
  have he : A.symbolicShearFullCenter f i -
      (X (Sum.inr i) - rename Sum.inr (A.form.topResidualEquiv (X i))) =
      -(f (rename Sum.inr (A.form.topResidualEquiv (X i))) -
        rename Sum.inr (A.form.topResidualEquiv (X i))) := by
    unfold symbolicShearFullCenter
    abel
  rw [← he] at hh
  have h := weightedSupportLT_map (Sum.elim (fun _ : τ => 0) A.weight)
    (patchSlotWeight A.weight i) (aeval (symbolicShearPrefixSubstitution i))
    (fun v => by
      rw [aeval_X]
      exact symbolicShearPrefixSubstitution_slot_degree A.weight i v) hh
  rw [map_sub, A.symbolicShearPrefix_topResidual] at h
  exact h

include hlower in
theorem symbolicShearForm_topPart_center (i : Fin d) :
    (A.symbolicShearForm f hdegree).topPart.center i = A.symbolicShearTopCenter i := by
  exact weightedHomogeneousComponent_eq_of_sub_lower
    (patchSlotWeight A.weight i)
    (A.symbolicShearForm_center_sub_top_lower f hdegree hlower i)
    (A.symbolicShearTopCenter_homogeneous i)

include hlower in
theorem symbolicShearForm_topPart_specializeCenter (i : Fin d) :
    (A.symbolicShearForm f hdegree).topPart.specializeCenter 0 i =
      A.form.topPart.specializeCenter 0 i := by
  unfold PolynomialSlots.specializeCenter
  rw [A.symbolicShearForm_topPart_center f hdegree hlower,
    A.symbolicShearTopCenter_eq, MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply _

include hlower in
theorem symbolicShearForm_topResidualEquiv :
    (A.symbolicShearForm f hdegree).topResidualEquiv = A.form.topResidualEquiv := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  change (A.symbolicShearForm f hdegree).topResidualEquiv (X i) =
    A.form.topResidualEquiv (X i)
  rw [PolynomialSlots.topResidualEquiv_X, PolynomialSlots.topResidualEquiv_X,
    A.symbolicShearForm_topPart_specializeCenter f hdegree hlower]

variable (e : (τ → ℝ) → WeightedLoweringAut A.weight ℝ)
  (hspecialize : ∀ t P, patchParameterSpecialization t (f P) =
    (e t).val (patchParameterSpecialization t P))

include hspecialize in
theorem symbolicShearForm_specialized_residualHom (t : τ → ℝ) :
    (patchParameterSpecialization t).comp (A.symbolicShearForm f hdegree).residualHom =
      (e t).val.toAlgHom.comp A.form.topResidualEquiv.toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro x
  simp only [AlgHom.comp_apply, ← MvPolynomial.aeval_eq_eval]
  rw [patchParameterSpecialization_eval, PolynomialSlots.residualHom_X,
    PolynomialSlots.residualCoordinate_eval,
    A.symbolicShearForm_slots f hdegree e hspecialize]
  change x i - (x i - aeval (polynomialSubstitutionPoint (e t).val.toAlgHom x)
    (A.form.topResidualEquiv (X i))) = aeval x ((e t).val (A.form.topResidualEquiv (X i)))
  rw [sub_sub_cancel]
  exact polynomialSubstitutionPoint_aeval (e t).val.toAlgHom x _

include hlower hspecialize in
theorem symbolicShearForm_loweringAt (t : τ → ℝ) :
    (A.symbolicShearForm f hdegree).loweringAt t = e t := by
  have hc := (A.symbolicShearForm f hdegree).loweringAt_comp_top t
  rw [A.symbolicShearForm_topResidualEquiv f hdegree hlower,
    A.symbolicShearForm_specialized_residualHom f hdegree e hspecialize] at hc
  apply Subtype.ext
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext
  intro P
  have h := congrArg (fun F : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ =>
    F (A.form.topResidualEquiv.symm P)) hc
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using h

include hlower hspecialize in
theorem symbolicShearForm_shearGroupLift
    (g : (τ → ℝ) → (polynomialShearFiltration A.weight s A.weight_le).realification.Group)
    (he : ∀ t, e t = (polynomialShearRealAutEquiv A.weight s A.weight_le (g t))⁻¹)
    (t : τ → ℝ) :
    (A.symbolicShearForm f hdegree).shearGroupLift s A.weight_le t = g t := by
  unfold PolynomialSlots.shearGroupLift
  rw [A.symbolicShearForm_loweringAt f hdegree hlower e hspecialize, he t, inv_inv,
    MulEquiv.symm_apply_apply]

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial

variable {X Y : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem shearPatchValue_dist (A : PolynomialSlots X d w) (B : PolynomialSlots Y d w)
    (hw : Monotone w) (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hs : ∀ i, w i ≤ s)
    (Φ : PatchKernel d) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : ε < 1 / 4)
    (hA : ∀ i, realPolynomialMass (A.center i) ≤ M)
    (hB : ∀ i, realPolynomialMass (B.center i) ≤ M)
    (hclose : ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ (1 + M) ^ (s * d)) →
      dist (polynomialSubstitutionPoint A.topResidualEquiv.toAlgHom x)
        (polynomialSubstitutionPoint B.topResidualEquiv.toAlgHom x) ≤ ε)
    (e : WeightedLoweringAut w ℝ) :
    dist ((A.shearTransformedSlots hw e).patchValue Φ)
      ((B.shearTransformedSlots hw e).patchValue Φ) ≤ Φ.lip * ε := by
  apply TriangularSlots.patchValue_dist_of_residuals_close _ _ Φ hε hsmall
  intro b hb
  let x := polynomialSubstitutionPoint e.val.toAlgHom (fun j => (b j : ℝ))
  have hx : ∀ i, |x i| ≤ (1 + M) ^ (s * d) := by
    rcases hb with hb | hb
    · apply A.topResidualPoint_preimage_bound hpos s hs hM hA x
      intro i
      have hi := Φ.support _ hb i
      rw [shearTransformedSlots_residual] at hi
      exact hi.trans (by norm_num)
    · apply B.topResidualPoint_preimage_bound hpos s hs hM hB x
      intro i
      have hi := Φ.support _ hb i
      rw [shearTransformedSlots_residual] at hi
      exact hi.trans (by norm_num)
  rw [shearTransformedSlots_residual, shearTransformedSlots_residual]
  exact hclose x hx

end Erdos3.PolynomialSlots

end

section

namespace Erdos3
open MvPolynomial

variable {τ : Type*} {d s : ℕ} {w : Fin d → ℕ}
variable [Fintype (PolynomialShearIndex w)]

noncomputable def polynomialShearOrbitSymbolicHom (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : τ => 1)) :
    MvPolynomial (τ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (τ ⊕ Fin d) ℝ :=
  polynomialShearExpHom (polynomialSymbolicShearDerivation w
    (polynomialShearOrbitParameterCoordinates s hw g))

theorem polynomialShearOrbitSymbolicHom_degree (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : τ => 1))
    {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 1) w) n) :
    polynomialShearOrbitSymbolicHom hw g P ∈
      weightedSupportLE (Sum.elim (fun _ : τ => 1) w) n :=
  polynomialSymbolicShearExp_total_degree w _
    (polynomialShearOrbitParameterCoordinates_degree s hw g) hP

theorem polynomialShearOrbitSymbolicHom_specialization (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : τ => 1))
    (t : τ → ℝ) (P : MvPolynomial (τ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (polynomialShearOrbitSymbolicHom hw g P) =
      (polynomialShearRealAutEquiv w s hw
        ((polynomialShearFiltration w s hw).realification.polynomialOrbitRealEval
          (fun _ : τ => 1) t g)).val (patchParameterSpecialization t P) :=
  polynomialShearOrbitSymbolicExp_specialization w s hw g t P

theorem polynomialShearOrbitSymbolicHom_lower (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : τ => 1))
    {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 0) w) n) :
    polynomialShearOrbitSymbolicHom hw g P - P ∈
      weightedSupportLT (Sum.elim (fun _ : τ => 0) w) n :=
  polynomialShearExp_sub_lower _ hP

namespace PolynomialPatch
variable {σ : Type*} (A : PolynomialPatch σ s d)

noncomputable def ofShearOrbit
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) : PolynomialPatch τ s d := by
  letI := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.symbolicShearPatch (polynomialShearOrbitSymbolicHom A.weight_le g⁻¹)
    (polynomialShearOrbitSymbolicHom_degree A.weight_le g⁻¹)

@[simp] theorem ofShearOrbit_weight
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) : (A.ofShearOrbit g).weight = A.weight := rfl

@[simp] theorem ofShearOrbit_kernel
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) : (A.ofShearOrbit g).kernel = A.kernel := rfl

theorem ofShearOrbit_value_real
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) (t : τ → ℝ) :
    (A.ofShearOrbit g).value t = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        (fun _ : τ => 1) t g)) := by
  let _ := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.symbolicShearPatch_value_eq_observable
    (polynomialShearOrbitSymbolicHom A.weight_le g⁻¹)
    (polynomialShearOrbitSymbolicHom_degree A.weight_le g⁻¹)
    (fun t => polynomialShearRealAutEquiv A.weight s A.weight_le
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        (fun _ : τ => 1) t g⁻¹))
    (polynomialShearOrbitSymbolicHom_specialization A.weight_le g⁻¹)
    (fun t => (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
      (fun _ : τ => 1) t g)
    (fun t => by rw [map_inv, map_inv]) t

theorem ofShearOrbit_value_integer
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) (t : τ → ℤ) :
    (A.ofShearOrbit g).value (fun i => (t i : ℝ)) = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
        (fun _ : τ => 1) t g)) := by
  rw [ofShearOrbit_value_real, NilpotentLieFiltration.polynomialOrbitRealEval_integer]

theorem ofShearOrbit_shearGroupLift_real
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) (t : τ → ℝ) :
    (A.ofShearOrbit g).form.shearGroupLift s A.weight_le t =
      (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        (fun _ : τ => 1) t g := by
  let _ := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.symbolicShearForm_shearGroupLift
    (polynomialShearOrbitSymbolicHom A.weight_le g⁻¹)
    (polynomialShearOrbitSymbolicHom_degree A.weight_le g⁻¹)
    (polynomialShearOrbitSymbolicHom_lower A.weight_le g⁻¹)
    (fun t => polynomialShearRealAutEquiv A.weight s A.weight_le
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        (fun _ : τ => 1) t g⁻¹))
    (polynomialShearOrbitSymbolicHom_specialization A.weight_le g⁻¹)
    (fun t => (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
      (fun _ : τ => 1) t g)
    (fun t => by rw [map_inv, map_inv]) t

theorem ofShearOrbit_shearGroupLift_integer
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) (t : τ → ℤ) :
    (A.ofShearOrbit g).form.shearGroupLift s A.weight_le (fun i => (t i : ℝ)) =
      (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
        (fun _ : τ => 1) t g := by
  rw [ofShearOrbit_shearGroupLift_real, NilpotentLieFiltration.polynomialOrbitRealEval_integer]

theorem exists_patch_of_shear_orbit
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : τ => 1)) :
    ∃ B : PolynomialPatch τ s d, B.weight = A.weight ∧ B.kernel = A.kernel ∧
      ∀ t : τ → ℤ, B.value (fun i => (t i : ℝ)) = A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fun _ : τ => 1) t g)) :=
  ⟨A.ofShearOrbit g, rfl, rfl, A.ofShearOrbit_value_integer g⟩

end PolynomialPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialAffineDegree
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

theorem degreeLE_finset_sum {I A R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (weight : I → ℕ) (h : ℕ) (s : Finset A) (p : A → VectorPolynomial I R W)
    (hp : ∀ a ∈ s, DegreeLE weight h (p a)) : DegreeLE weight h (∑ a ∈ s, p a) := by
  intro d hd
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun a ha => hp a ha d hd)

theorem degreeLE_tmul_totalDegree {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (P : MvPolynomial I R) (w : W) {h : ℕ} (hP : P.totalDegree ≤ h) :
    DegreeLE (1 : I → ℕ) h (P ⊗ₜ[R] w) := by
  intro d hd
  have hsum : h < ∑ i ∈ d.support, d i := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_def, smul_eq_mul, mul_one] using hd
  rw [coefficients_tmul, MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hP.trans_lt hsum), zero_smul]

theorem degreeLE_substitute_affine {I K R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {h : ℕ}
    (f : I → MvPolynomial K R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : VectorPolynomial I R W) (hp : DegreeLE (1 : I → ℕ) h p) :
    DegreeLE (1 : K → ℕ) h (substitute f p) := by
  classical
  rw [← sum_monomial_coefficients p, Finsupp.sum, map_sum]
  apply degreeLE_finset_sum
  intro d hd
  rw [monomial, substitute_tmul]
  apply degreeLE_tmul_totalDegree
  have hb : d.sum (fun _ n => n) ≤ h := by
    simpa only [Finsupp.weight_apply, Pi.one_def, smul_eq_mul, mul_one] using
      (degreeLE_iff (1 : I → ℕ) h p).mp hp d hd
  simpa only [Nat.mul_one] using aeval_polynomial_totalDegree_le (MvPolynomial.monomial d (1 : R)) f
    ((MvPolynomial.totalDegree_monomial_le d 1).trans hb) hf

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem residueAffine_degreeLE {I V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : ℕ} (q : ℕ) (r : I → ℤ) (P : VectorPolynomial I ℝ V)
    (hP : DegreeLE (fun _ => 1) h P) :
    DegreeLE (fun _ => 1) h (residueAffine q r P) := by
  apply degreeLE_substitute_affine _ _ P hP
  intro i
  change (MvPolynomial.C (r i : ℝ) +
    MvPolynomial.C (q : ℝ) * MvPolynomial.X i).totalDegree ≤ 1
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearParameterBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem shifted_power_le_fixed_base {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := le_power_budget hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_natPolynomial_fixed_power_budget (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (shifted_power_le_fixed_base hp C hC)

theorem exists_natPolynomial_affine_budget (P : Polynomial ℕ) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) * (p + 1)) ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (P.comp (Polynomial.C A * (Polynomial.X + 1)))
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [Polynomial.eval₂_comp] using hbound p hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def relativeInductionBudgetPolynomial (b₀ c : ℕ) : ℕ → Polynomial ℕ
  | 0 => (Polynomial.X + 2) ^ b₀
  | q + 1 => (2 + (2 + Polynomial.X +
      (relativeInductionBudgetPolynomial b₀ c q).comp ((Polynomial.X + 2) ^ c)) ^ c) ^ c

@[simp] theorem relativeInductionBudgetPolynomial_eval_zero (b₀ c : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c 0).eval₂ (Nat.castRingHom ℝ) p = (p + 2) ^ b₀ := by
  simp [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow]

@[simp] theorem relativeInductionBudgetPolynomial_eval_succ (b₀ c q : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c (q + 1)).eval₂ (Nat.castRingHom ℝ) p =
      (2 + (2 + p + (relativeInductionBudgetPolynomial b₀ c q).eval₂
        (Nat.castRingHom ℝ) ((p + 2) ^ c)) ^ c) ^ c := by
  simp only [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_comp]

theorem relativeInductionBudgetPolynomial_nonneg (b₀ c q : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p :=
  natPolynomial_eval_nonneg _ hp

theorem exists_relativeInductionPolynomialBudget (b₀ c maxstage : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ q : ℕ, q ≤ maxstage → ∀ p : ℝ, 0 ≤ p →
      0 ≤ (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p ∧
      (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ E := by
  let majorant : Polynomial ℕ :=
    ∑ q ∈ Finset.range (maxstage + 1), relativeInductionBudgetPolynomial b₀ c q
  obtain ⟨E, hE, hbound⟩ := exists_natPolynomial_fixed_power_budget majorant
  refine ⟨E, hE, ?_⟩
  intro q hq p hp
  refine ⟨relativeInductionBudgetPolynomial_nonneg b₀ c q hp, ?_⟩
  apply le_trans _ (hbound p hp)
  dsimp only [majorant]
  rw [Polynomial.eval₂_finsetSum]
  exact Finset.single_le_sum (fun i _ => relativeInductionBudgetPolynomial_nonneg b₀ c i hp)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))

noncomputable def relativeInductionBudgetValue (b₀ c q : ℕ) (p : ℝ) : ℝ :=
  (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p

@[simp] theorem relativeInductionBudgetValue_zero (b₀ c : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c 0 p = (p + 2) ^ b₀ :=
  relativeInductionBudgetPolynomial_eval_zero b₀ c p

@[simp] theorem relativeInductionBudgetValue_succ (b₀ c q : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c (q + 1) p =
      (2 + (2 + p + relativeInductionBudgetValue b₀ c q ((p + 2) ^ c)) ^ c) ^ c :=
  relativeInductionBudgetPolynomial_eval_succ b₀ c q p

theorem relativeInductionBudgetValue_majorizes (b₀ c maxstage : ℕ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ q p, 0 ≤ p → 0 ≤ F q p)
    (hbase : ∀ p, 0 ≤ p → F 0 p ≤ (p + 2) ^ b₀)
    (hstep : ∀ q, q < maxstage → ∀ p, 0 ≤ p →
      F (q + 1) p ≤ (2 + (2 + p + F q ((p + 2) ^ c)) ^ c) ^ c) :
    ∀ q, q ≤ maxstage → ∀ p, 0 ≤ p → F q p ≤ relativeInductionBudgetValue b₀ c q p := by
  intro q
  induction q with
  | zero =>
    intro _ p hp
    simpa only [relativeInductionBudgetValue_zero] using hbase p hp
  | succ q ih =>
    intro hq p hp
    have hchild : 0 ≤ (p + 2) ^ c := by positivity
    have hFchild := hF q ((p + 2) ^ c) hchild
    have hrec := ih (Nat.le_of_succ_le hq) ((p + 2) ^ c) hchild
    apply (hstep q (Nat.lt_of_succ_le hq) p hp).trans
    rw [relativeInductionBudgetValue_succ]
    apply pow_le_pow_left₀ (by positivity)
    apply add_le_add le_rfl
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl hrec

theorem exists_relativeInductionBudget_majorization (b₀ c maxstage : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ F : ℕ → ℝ → ℝ,
      (∀ q p, 0 ≤ p → 0 ≤ F q p) →
      (∀ p, 0 ≤ p → F 0 p ≤ (p + 2) ^ b₀) →
      (∀ q, q < maxstage → ∀ p, 0 ≤ p →
        F (q + 1) p ≤ (2 + (2 + p + F q ((p + 2) ^ c)) ^ c) ^ c) →
      ∀ q, q ≤ maxstage → ∀ p, 0 ≤ p → F q p ≤ (p + 2) ^ E := by
  obtain ⟨E, hE, hbudget⟩ := exists_relativeInductionPolynomialBudget b₀ c maxstage
  refine ⟨E, hE, ?_⟩
  intro F hF hbase hstep q hq p hp
  exact (relativeInductionBudgetValue_majorizes b₀ c maxstage F hF hbase hstep q hq p hp).trans
    (hbudget q hq p hp).2

end Erdos3

end

section

namespace Erdos3

theorem polynomialBudget_four_slack (A : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p+2)^A+4 ≤ (p+2)^(A+3) := by
  have hbase : (2 : ℝ) ≤ p+2 := by linarith
  have hA : (1 : ℝ) ≤ (p+2)^A := one_le_pow₀ (by linarith)
  have hcube : (8 : ℝ) ≤ (p+2)^3 := by
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbase 3
  calc
    _ ≤ (p+2)^A*8 := by linarith
    _ ≤ (p+2)^A*(p+2)^3 := mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem quarterAccuracy_polynomial_budget (A : ℕ) {p τ : ℝ} (hp : 0 ≤ p)
    (hτ : τ⁻¹ ≤ Real.exp ((p+2)^A)) :
    (τ/4)⁻¹ ≤ Real.exp ((p+2)^(A+3)) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ = 4*τ⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ 4*Real.exp ((p+2)^A) := mul_le_mul_of_nonneg_left hτ (by norm_num)
    _ ≤ Real.exp 4*Real.exp ((p+2)^A) :=
      mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp ((p+2)^A+4) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr (polynomialBudget_four_slack A hp)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} [Fintype σ] {w : σ → ℕ}

theorem polynomialShearExp_sub_mass (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hD : ∀ i, realPolynomialMass (D.val (X i)) ≤ A * δ)
    {P : MvPolynomial σ ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    realPolynomialMass (polynomialShearExp D P - P) ≤
      n * δ * (1 + Fintype.card σ * A * n) ^ n * realPolynomialMass P := by
  classical
  let B : ℝ := Fintype.card σ * A * n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpow (k : ℕ) (hk : k < n) :
      realPolynomialMass ((D.val.toLinearMap ^ (k + 1)) P) ≤
        δ * (1 + B) ^ n * realPolynomialMass P := by
    have hmass := polynomialShear_pow_mass D hpos (mul_nonneg hA hδ) hD hP (k + 1)
    have he : (Fintype.card σ : ℝ) * (A * δ) * n = B * δ := by dsimp [B]; ring
    rw [he, mul_pow] at hmass
    apply hmass.trans
    apply mul_le_mul_of_nonneg_right _ (realPolynomialMass_nonneg P)
    have hd : δ ^ (k + 1) ≤ δ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hδ (pow_le_one₀ hδ hδone)
    have hb : B ^ (k + 1) ≤ (1 + B) ^ n :=
      (pow_le_pow_left₀ hB (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc
      _ ≤ (1 + B) ^ n * δ := mul_le_mul hb hd (pow_nonneg hδ _) (by positivity)
      _ = _ := mul_comm _ _
  rw [polynomialShearExp_eq_sum D hP, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Module.End.one_apply,
    one_smul, add_sub_cancel_right]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range n, δ * (1 + B) ^ n * realPolynomialMass P := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← Rat.cast_smul_eq_qsmul ℝ, realPolynomialMass_smul]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      have hf : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
      have hc : |((k + 1).factorial : ℝ)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ hf
      calc
        _ ≤ 1 * realPolynomialMass ((D.val.toLinearMap ^ (k + 1)) P) :=
          mul_le_mul_of_nonneg_right hc (realPolynomialMass_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hpow k (Finset.mem_range.mp hk)
    _ = _ := by simp [B]; ring

theorem polynomialShearExp_displacement (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {A δ B : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hδone : δ ≤ 1) (hB : 1 ≤ B)
    (hD : ∀ i, realPolynomialMass (D.val (X i)) ≤ A * δ)
    {P : MvPolynomial σ ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ B) :
    |aeval x (polynomialShearExp D P) - aeval x P| ≤
      n * δ * (1 + Fintype.card σ * A * n) ^ n * realPolynomialMass P * B ^ n := by
  rw [← map_sub]
  have hdegree := totalDegree_le_of_positive_weightedSupport w hpos
    ((weightedSupportLE w n).sub_mem (polynomialShearExp_degree D hP) hP)
  exact (abs_aeval_le_mass_box _ x hB hx hdegree).trans
    (mul_le_mul_of_nonneg_right (polynomialShearExp_sub_mass D hpos hA hδ hδone hD hP)
      (pow_nonneg (by linarith) _))

theorem polynomialShearExp_X_displacement (D : PolynomialShearLieAlgebra w ℝ)
    (hpos : ∀ i, 1 ≤ w i) {s : ℕ} (hw : ∀ i, w i ≤ s)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1) (hB : 1 ≤ B)
    (hD : ∀ a, |(polynomialShearBasis (R := ℝ) w).repr D a| ≤ δ)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ B) (i : σ) :
    |aeval x (polynomialShearExp D (X i)) - x i| ≤
      s * δ * (1 + Fintype.card σ * ((s + 1) * (Fintype.card σ + 1) ^ s : ℕ) * s) ^ s * B ^ s := by
  have h := polynomialShearExp_displacement D hpos (by positivity) hδ hδone hB
    (polynomialShear_X_mass_of_coordinates D hpos hw hδ hD)
    (weightedSupportLE_mono (hw i) (weightedSupportLE_X w i)) x hx
  simpa only [aeval_X, realPolynomialMass_X, mul_one] using h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module
open scoped NNReal TensorProduct

variable {σ : Type*} [Fintype σ] (w : σ → ℕ)

def polynomialShearDisplacementBound (s d : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  s * (1 + d * ((s + 1) * (d + 1) ^ s : ℕ) * s) ^ s * B ^ s

theorem polynomialShearRealPointAction_eq_exp (s : ℕ) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.Group) (x : σ → ℝ) (i : σ) :
    polynomialShearRealPointAction w s hw g x i =
      aeval x (polynomialShearExp (-(polynomialShearRealificationEquiv w g.coord)) (X i)) := by
  change aeval x ((polynomialShearRealAutEquiv w s hw g).val.symm (X i)) = _
  have he := congrArg (fun e : WeightedLoweringAut w ℝ => aeval x (e.val (X i)))
    (polynomialShearRealAutEquiv_apply w s hw g⁻¹)
  simpa only [map_inv, Subgroup.coe_inv, AlgEquiv.aut_inv, NilpotentLieBCHGroup.coord_inv,
    map_neg, polynomialShearExpAut_apply] using he

theorem polynomialShearRealPointAction_displacement (s : ℕ)
    (hpos : ∀ i, 1 ≤ w i) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.Group) (B : ℝ≥0) (hB : 1 ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hg : ∀ a, |(polynomialShearBasis (R := ℝ) w).repr (polynomialShearRealificationEquiv w g.coord) a| ≤ δ)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ B) :
    dist (polynomialShearRealPointAction w s hw g x) x ≤
      (polynomialShearDisplacementBound s (Fintype.card σ) B : ℝ) * δ := by
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) hδ)).mpr
  intro i
  rw [Real.dist_eq, polynomialShearRealPointAction_eq_exp]
  have hgn (a) : |(polynomialShearBasis (R := ℝ) w).repr (-(polynomialShearRealificationEquiv w g.coord)) a| ≤ δ := by
    simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hg a
  have h := polynomialShearExp_X_displacement (-(polynomialShearRealificationEquiv w g.coord))
    hpos hw hδ hδone (show (1 : ℝ) ≤ B from hB) hgn x hx i
  convert h using 1
  simp only [polynomialShearDisplacementBound, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  ring

variable [Fintype (PolynomialShearIndex w)]

theorem polynomialShearRealification_ordered_repr
    (D : ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) (a : PolynomialShearIndex w) :
    (polynomialShearBasis (R := ℝ) w).repr (polynomialShearRealificationEquiv w D) a =
      ((polynomialShearOrderedBasis w).baseChange ℝ).repr D (polynomialShearIndexOrder w a) := by
  rw [polynomialShearRealificationEquiv_repr]
  have he : (polynomialShearOrderedBasis w).baseChange ℝ =
      ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).reindex (polynomialShearIndexOrder w) := by
    ext j
    simp only [polynomialShearOrderedBasis, Basis.baseChange_apply, Basis.reindex_apply]
  rw [he, Basis.repr_reindex_apply, Equiv.symm_apply_apply]

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) [Fintype (PolynomialShearIndex w)]
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]

theorem polynomialShearRealPointAction_near_one (s : ℕ)
    (hpos : ∀ i, 1 ≤ w i) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.Group)
    (B : ℝ≥0) (hB : 1 ≤ B) (x : σ → ℝ) (hx : ∀ i, |x i| ≤ B) :
    letI := rightMetricSpace
      (hnil := (polynomialShearFiltration w s hw).realification.lowerCentralSeries_eq_bot)
      ((polynomialShearOrderedBasis w).baseChange ℝ)
    let C := bchLogMetricConstant s (Fintype.card (PolynomialShearIndex w)) (2 * s + 1) 1
    (C : ℝ) * dist 1 g < 1 →
      dist (polynomialShearRealPointAction w s hw g x) x ≤
        (polynomialShearDisplacementBound s (Fintype.card σ) B * C : ℝ≥0) * dist 1 g := by
  let := rightMetricSpace
    (hnil := (polynomialShearFiltration w s hw).realification.lowerCentralSeries_eq_bot)
    ((polynomialShearOrderedBasis w).baseChange ℝ)
  let C := bchLogMetricConstant s (Fintype.card (PolynomialShearIndex w)) (2 * s + 1) 1
  dsimp only
  intro hnear
  have hc := polynomialShearOrderedBasis_structure_height w s (fun i => lt_of_lt_of_le Nat.zero_lt_one (hpos i)) hw
  have hlog : ‖basisHomeomorph ((polynomialShearOrderedBasis w).baseChange ℝ) g‖ ≤
      (C : ℝ) * dist 1 g := by
    have hr := norm_coordinates_le_of_near_one
      (hnil := (polynomialShearFiltration w s hw).realification.lowerCentralSeries_eq_bot)
      ((polynomialShearOrderedBasis w).baseChange ℝ)
      (lieStructureConstants (polynomialShearOrderedBasis w))
      (fun i j k => (realLieBasis_structure (polynomialShearOrderedBasis w) i j k).symm)
      hc 1 le_rfl g
    simp only [Fintype.card_fin, NNReal.coe_one] at hr
    exact hr hnear
  have hg (a : PolynomialShearIndex w) :
      |(polynomialShearBasis (R := ℝ) w).repr (polynomialShearRealificationEquiv w g.coord) a| ≤
        (C : ℝ) * dist 1 g := by
    rw [polynomialShearRealification_ordered_repr]
    have h := (norm_le_pi_norm
      (basisHomeomorph ((polynomialShearOrderedBasis w).baseChange ℝ) g)
      (polynomialShearIndexOrder w a)).trans hlog
    simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs] using h
  have h := polynomialShearRealPointAction_displacement w s hpos hw g B hB
    (mul_nonneg C.coe_nonneg dist_nonneg) hnear.le hg x hx
  simpa only [NNReal.coe_mul, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

theorem topResidualPoint_lipschitzOn_box (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s) (M B : ℝ≥0)
    (hB : 1 ≤ B) (hA : ∀ i, realPolynomialMass (A.center i) ≤ M) :
    LipschitzOnWith ((1 + M) * d * s * B ^ (s * (d + 1)))
      (polynomialSubstitutionPoint A.topResidualEquiv.toAlgHom)
      {x | ∀ i, |x i| ≤ B} := by
  have hmass (i : Fin d) : realPolynomialMass (A.topResidualEquiv (X i)) ≤ (1 + M : ℝ≥0) := by
    exact A.topResidualEquiv_X_mass hA i
  have hdegree (i : Fin d) : (A.topResidualEquiv (X i)).totalDegree ≤ s :=
    (totalDegree_le_of_positive_weightedSupport w hpos
      (A.topResidualEquiv_degree (weightedSupportLE_X w i))).trans (hw i)
  change LipschitzOnWith ((1 + M) * d * s * B ^ (s * (d + 1)))
    (fun x : Fin d → ℝ => fun i => aeval x (A.topResidualEquiv (X i))) _
  simpa only [Fintype.card_fin] using
    lipschitzOn_realPolynomialVector_mass_box (fun i : Fin d => A.topResidualEquiv (X i))
      (1 + M) B hB hmass hdegree

theorem topResidualInversePoint_lipschitzOn_box (A : PolynomialSlots σ d w)
    (hpos : ∀ i, 1 ≤ w i) (s : ℕ) (hw : ∀ i, w i ≤ s) (M B : ℝ≥0)
    (hB : 1 ≤ B) (hA : ∀ i, realPolynomialMass (A.center i) ≤ M) :
    LipschitzOnWith ((1 + M) ^ (s * d) * d * s * B ^ (s * (d + 1)))
      (polynomialSubstitutionPoint A.topResidualEquiv.symm.toAlgHom)
      {x | ∀ i, |x i| ≤ B} := by
  have hmass (i : Fin d) : realPolynomialMass (A.topResidualEquiv.symm (X i)) ≤
      ((1 + M) ^ (s * d) : ℝ≥0) := by
    exact A.topResidualEquiv_inverse_X_mass hpos s hw M.coe_nonneg hA i
  have hdegree (i : Fin d) : (A.topResidualEquiv.symm (X i)).totalDegree ≤ s :=
    (totalDegree_le_of_positive_weightedSupport w hpos
      (A.topResidualEquiv_inverse_degree (weightedSupportLE_X w i))).trans (hw i)
  change LipschitzOnWith ((1 + M) ^ (s * d) * d * s * B ^ (s * (d + 1)))
    (fun x : Fin d → ℝ => fun i => aeval x (A.topResidualEquiv.symm (X i))) _
  simpa only [Fintype.card_fin] using
    lipschitzOn_realPolynomialVector_mass_box (fun i : Fin d => A.topResidualEquiv.symm (X i))
      ((1 + M) ^ (s * d)) B hB hmass hdegree

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

theorem shearKernel_lipschitzOn_box (A : PolynomialPatch σ s d) (M B : ℝ≥0)
    (hB : 1 ≤ B) (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    LipschitzOnWith (A.kernel.lip * ((1 + M) * d * s * B ^ (s * (d + 1)))) A.shearKernel
      {x | ∀ i, |x i| ≤ B} := by
  exact A.kernel.lipschitz.comp_lipschitzOnWith
    (A.form.topResidualPoint_lipschitzOn_box A.weight_pos s A.weight_le M B hB hA)

noncomputable def shearKernelLipBound (A : PolynomialPatch σ s d) (M : ℝ≥0) : ℝ≥0 :=
  max 1 (A.kernel.lip * ((1 + M) * d * s *
    ((1 + M) ^ (s * d) + 1) ^ (s * (d + 1))))

theorem shearKernel_lipschitz (A : PolynomialPatch σ s d) (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    LipschitzWith (A.shearKernelLipBound M) A.shearKernel := by
  unfold shearKernelLipBound
  apply lipschitzWith_of_unit_range_support_box A.shearKernel ((1 + M) ^ (s * d))
    (A.kernel.lip * ((1 + M) * d * s * ((1 + M) ^ (s * d) + 1) ^ (s * (d + 1))))
  · intro x
    exact A.kernel.nonneg _
  · intro x
    exact A.kernel.le_one _
  · intro x hx i
    simpa only [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one] using
      A.shearKernel_support_bound M.coe_nonneg hA x hx i
  · simpa only [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one] using
      A.shearKernel_lipschitzOn_box M ((1 + M) ^ (s * d) + 1) (le_add_of_nonneg_left zero_le) hA

theorem normalized_shearKernel_lipschitz [Fintype σ] (A : PolynomialPatch σ s d)
    (hA : ∀ i α, |(A.form.center i).coeff α| ≤ 1 / 2) :
    let M : ℝ≥0 := ((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ)
    LipschitzWith (A.shearKernelLipBound M) A.shearKernel := by
  dsimp only
  apply A.shearKernel_lipschitz
  intro i
  simpa only [NNReal.coe_natCast] using
    A.form.center_mass_le_of_normalized A.weight_pos s A.weight_le hA i

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {σ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)
  [Fintype (PolynomialShearIndex A.weight)]

noncomputable def shearObservableLipBound (M : ℝ≥0) : ℝ≥0 :=
  let C := bchLogMetricConstant s (Fintype.card (PolynomialShearIndex A.weight)) (2 * s + 1) 1
  max C (A.shearKernelLipBound M *
    polynomialShearDisplacementBound s d ((1 + M) ^ (s * d)) * C)

variable [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]

theorem shearSummand_lipschitz (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) (b : Fin d → ℝ) :
    letI := rightMetricSpace
      (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot)
      ((polynomialShearOrderedBasis A.weight).baseChange ℝ)
    LipschitzWith (A.shearObservableLipBound M)
      (fun g => A.shearKernel (polynomialShearRealPointAction A.weight s A.weight_le g b)) := by
  let := rightMetricSpace
    (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot)
    ((polynomialShearOrderedBasis A.weight).baseChange ℝ)
  let C := bchLogMetricConstant s (Fintype.card (PolynomialShearIndex A.weight)) (2 * s + 1) 1
  let R : ℝ≥0 := (1 + M) ^ (s * d)
  let T := polynomialShearDisplacementBound s d R
  let K := A.shearKernelLipBound M
  let ρ := polynomialShearRealPointAction A.weight s A.weight_le
  change LipschitzWith (max C (K * T * C)) (fun g => A.shearKernel (ρ g b))
  apply lipschitzWith_of_unit_range_near_nonzero _ C (K * T * C)
    (fun _ => A.kernel.nonneg _) (fun _ => A.kernel.le_one _)
  intro g h hg hnear
  let z := h * g⁻¹
  have hdist : dist 1 z = dist g h := by
    simpa only [mul_inv_cancel] using
      (rightMetricSpace_isometry_mul_right ((polynomialShearOrderedBasis A.weight).baseChange ℝ) g⁻¹).dist_eq g h
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right zero_le)
  have hx (i : Fin d) : |ρ g b i| ≤ R := by
    simpa only [R, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one] using
      A.shearKernel_support_bound M.coe_nonneg hA (ρ g b) hg i
  have hmove := polynomialShearRealPointAction_near_one A.weight s A.weight_pos A.weight_le
    z R hR (ρ g b) hx (by simpa only [hdist] using hnear)
  have hz : ρ z (ρ g b) = ρ h b := by
    simp only [z, map_mul, map_inv, Equiv.Perm.mul_apply]
    exact congrArg (ρ h) ((ρ g).symm_apply_apply b)
  change dist (ρ z (ρ g b)) (ρ g b) ≤
    (polynomialShearDisplacementBound s (Fintype.card (Fin d)) R * C : ℝ≥0) * dist 1 z at hmove
  rw [hz, hdist, Fintype.card_fin, dist_comm (ρ h b) (ρ g b)] at hmove
  have hkernel := (A.shearKernel_lipschitz M hA).dist_le_mul (ρ g b) (ρ h b)
  rw [Real.dist_eq] at hkernel
  apply hkernel.trans
  simpa only [NNReal.coe_mul, mul_assoc] using mul_le_mul_of_nonneg_left hmove K.coe_nonneg

theorem shearOrbitSum_lipschitz (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    letI := rightMetricSpace
      (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot)
      ((polynomialShearOrderedBasis A.weight).baseChange ℝ)
    LipschitzWith (A.shearObservableLipBound M)
      (polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel) := by
  let := rightMetricSpace
    (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot)
    ((polynomialShearOrderedBasis A.weight).baseChange ℝ)
  exact separated_tsum_lipschitz
    (fun (b : Fin d → ℤ) g => A.shearKernel
      (polynomialShearRealPointAction A.weight s A.weight_le g (fun i => (b i : ℝ))))
    (fun b => A.shearSummand_lipschitz M hA (fun i => (b i : ℝ)))
    (fun _ _ => A.kernel.nonneg _)
    (fun g _ _ hb hc => A.shearSummand_unique g hb hc)

theorem shearObservable_lipschitz (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    letI : MetricSpace ((polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) :=
      (polynomialShearNilmanifold A.weight s A.weight_le).metricSpace
    LipschitzWith (A.shearObservableLipBound M) A.shearObservable := by
  let e := (polynomialShearOrderedBasis A.weight).baseChange ℝ
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ) := e.finiteDimensional_of_finite
  let := rightMetricSpace
    (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot) e
  let := rightMetricSpace_isIsometricSMul
    (hnil := (polynomialShearFiltration A.weight s A.weight_le).realification.lowerCentralSeries_eq_bot) e
  exact rightCosetMetricSpace_lipschitz_lift (polynomialShearRealLattice s A.weight_le)
    (polynomialShearRealLattice_closed_discrete s A.weight_le).1 A.shearObservable
    (A.shearOrbitSum_lipschitz M hA)

theorem normalized_shearObservable_lipschitz [Fintype σ]
    (hA : ∀ i α, |(A.form.center i).coeff α| ≤ 1 / 2) :
    let M : ℝ≥0 := ((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ)
    letI : MetricSpace ((polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) :=
      (polynomialShearNilmanifold A.weight s A.weight_le).metricSpace
    LipschitzWith (A.shearObservableLipBound M) A.shearObservable := by
  dsimp only
  apply A.shearObservable_lipschitz (((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ) : ℝ≥0)
  intro i
  simpa only [NNReal.coe_natCast] using
    A.form.center_mass_le_of_normalized A.weight_pos s A.weight_le hA i

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open scoped NNReal

def shearKernelLogBudget (s d : ℕ) (M u : ℝ) : ℝ :=
  u + M + d + s + ((s * d : ℕ) * M + 1) * (s * (d + 1) : ℕ)

def shearActionLogBudget (s d : ℕ) (M : ℝ) : ℝ :=
  s + s * ((d * ((s + 1) * (d + 1) ^ s) * s : ℕ) : ℝ) +
    s * ((s * d : ℕ) * M)

theorem shearKernelLogBudget_nonneg (s d : ℕ) {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    0 ≤ shearKernelLogBudget s d M u := by unfold shearKernelLogBudget; positivity

theorem shearActionLogBudget_nonneg (s d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ shearActionLogBudget s d M := by unfold shearActionLogBudget; positivity

theorem shearRadius_le_exp (s d : ℕ) (M : ℝ≥0) :
    (((1 + M) ^ (s * d) : ℝ≥0) : ℝ) ≤ Real.exp ((s * d : ℕ) * (M : ℝ)) := by
  simp only [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one]
  calc
    _ ≤ (Real.exp (M : ℝ)) ^ (s * d) := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (M : ℝ)]
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem shearKernelLipBound_le_exp {σ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)
    (M : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) (hA : (A.kernel.lip : ℝ) ≤ Real.exp u) :
    (A.shearKernelLipBound M : ℝ) ≤ Real.exp (shearKernelLogBudget s d M u) := by
  have hM : 1 + (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
  have hd : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hs : (s : ℝ) ≤ Real.exp (s : ℝ) := by linarith [Real.add_one_le_exp (s : ℝ)]
  have hR : (((1 + M) ^ (s * d) + 1 : ℝ≥0) : ℝ) ≤
      Real.exp ((s * d : ℕ) * (M : ℝ) + 1) := by
    have h := add_le_exp_add_one (by positivity : 0 ≤ (s * d : ℕ) * (M : ℝ))
      (le_refl (0 : ℝ)) (shearRadius_le_exp s d M) (by simp : (1 : ℝ) ≤ Real.exp 0)
    simpa only [NNReal.coe_add, NNReal.coe_one, add_zero] using h
  change max (1 : ℝ) ((A.kernel.lip : ℝ) *
    ((1 + M) * d * s * ((((1 + M) ^ (s * d) + 1 : ℝ≥0) : ℝ) ^ (s * (d + 1))))) ≤ _
  apply max_le (Real.one_le_exp (shearKernelLogBudget_nonneg s d M.coe_nonneg hu))
  calc
    _ ≤ Real.exp u * (Real.exp (M : ℝ) * Real.exp (d : ℝ) * Real.exp (s : ℝ) *
        (Real.exp ((s * d : ℕ) * (M : ℝ) + 1)) ^ (s * (d + 1))) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      unfold shearKernelLogBudget
      ring

theorem shearDisplacementBound_le_exp (s d : ℕ) (M : ℝ≥0) :
    (polynomialShearDisplacementBound s d ((1 + M) ^ (s * d)) : ℝ) ≤
      Real.exp (shearActionLogBudget s d M) := by
  have hs : (s : ℝ) ≤ Real.exp (s : ℝ) := by linarith [Real.add_one_le_exp (s : ℝ)]
  let J : ℝ := d * ((s + 1) * (d + 1) ^ s) * s
  have hB : 1 + J ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have hR := shearRadius_le_exp s d M
  have he : (polynomialShearDisplacementBound s d ((1 + M) ^ (s * d)) : ℝ) =
      (s : ℝ) * (1 + J) ^ s * ((((1 + M) ^ (s * d) : ℝ≥0) : ℝ) ^ s) := by
    simp [polynomialShearDisplacementBound, J]
  rw [he]
  calc
    _ ≤ Real.exp (s : ℝ) * (Real.exp J) ^ s *
        (Real.exp ((s * d : ℕ) * (M : ℝ))) ^ s := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [J, shearActionLogBudget]
      push_cast
      ring

theorem shearObservable_log_bound {σ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)
    [Fintype (PolynomialShearIndex A.weight)] (M : ℝ≥0) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : (A.kernel.lip : ℝ) ≤ Real.exp u)
    (hC : (bchLogMetricConstant s (Fintype.card (PolynomialShearIndex A.weight)) (2 * s + 1) 1 : ℝ) ≤ Real.exp v) :
    Real.log (3 + (A.shearObservableLipBound M : ℝ)) ≤
      shearKernelLogBudget s d M u + shearActionLogBudget s d M + v + 3 := by
  let E := shearKernelLogBudget s d M u + shearActionLogBudget s d M + v
  have hk := shearKernelLipBound_le_exp A M hu hA
  have ht := shearDisplacementBound_le_exp s d M
  have hE : 0 ≤ E := add_nonneg
    (add_nonneg (shearKernelLogBudget_nonneg s d M.coe_nonneg hu)
      (shearActionLogBudget_nonneg s d M.coe_nonneg)) hv
  have hL : (A.shearObservableLipBound M : ℝ) ≤ Real.exp E := by
    change max _ _ ≤ _
    apply max_le
    · apply hC.trans (Real.exp_le_exp.mpr ?_)
      dsimp [E]
      linarith [shearKernelLogBudget_nonneg s d M.coe_nonneg hu, shearActionLogBudget_nonneg s d M.coe_nonneg]
    · calc
        _ ≤ Real.exp (shearKernelLogBudget s d M u) * Real.exp (shearActionLogBudget s d M) * Real.exp v := by
          exact mul_le_mul (mul_le_mul hk ht (NNReal.coe_nonneg _) (Real.exp_nonneg _))
            hC (NNReal.coe_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 4 * Real.exp E := by linarith [Real.one_le_exp hE]
    _ ≤ Real.exp 3 * Real.exp E := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [E]; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_shear_parameter_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n d D : ℕ) (p : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (d : ℝ) ≤ p → D ≤ d * (d + 1) ^ s →
      let M : ℝ := ((s + 1) * (n + d + 1) ^ s : ℕ)
      ∃ t : ℝ, 0 ≤ t ∧ p ≤ t ∧
        (D + s.factorial + 2 * s + 1 : ℕ) ≤ t ∧ M ≤ t ∧
        t + shearKernelLogBudget s d M p + shearActionLogBudget s d M + (t + a) ^ a + 4 ≤
          (p + 2) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := 1 + X + Polynomial.C (s.factorial + 2 * s + 1) +
    X * (X + 1) ^ s + Polynomial.C (s + 1) * (2 * X + 1) ^ s
  let K := Q + Q + Q + Polynomial.C s +
    (Polynomial.C s * Q * Q + 1) * (Polynomial.C s * (Q + 1))
  let T := Polynomial.C s + Polynomial.C s *
    (Q * (Polynomial.C (s + 1) * (Q + 1) ^ s) * Polynomial.C s) +
    Polynomial.C s * (Polynomial.C s * Q * Q)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (Q + K + T + (Q + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro n d D p hp hn hd hD
  dsimp only
  let M : ℝ := ((s + 1) * (n + d + 1) ^ s : ℕ)
  let t : ℝ := 1 + p + (s.factorial + 2 * s + 1 : ℕ) +
    p * (p + 1) ^ s + (s + 1) * (2 * p + 1) ^ s
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    have h1 : 0 ≤ p * (p + 1) ^ s := by positivity
    have h2 : 0 ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by positivity
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (s.factorial + 2 * s + 1)]
  have hdt : (d : ℝ) ≤ t := hd.trans hpt
  have hDb : (D : ℝ) ≤ p * (p + 1) ^ s := by
    apply (Nat.cast_le.mpr hD).trans
    push_cast
    gcongr
  have hMt : M ≤ t := by
    have hm : M ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by
      dsimp [M]
      push_cast
      gcongr
      linarith
    have h1 : 0 ≤ p * (p + 1) ^ s := by positivity
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (s.factorial + 2 * s + 1)]
  have hgeo : ((D + s.factorial + 2 * s + 1 : ℕ) : ℝ) ≤ t := by
    have h2 : 0 ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by positivity
    dsimp [t]
    push_cast at *
    linarith
  have hK : shearKernelLogBudget s d M p ≤
      t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1)) := by
    unfold shearKernelLogBudget
    push_cast
    gcongr
  have hT : shearActionLogBudget s d M ≤
      s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t) := by
    unfold shearActionLogBudget
    push_cast
    gcongr
  have htotal : t +
      (t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1))) +
      (s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t)) + (t + a) ^ a + 4 ≤ (p + 2) ^ C := by
    simpa [X, Q, K, T, t, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul] using hbound p hp
  refine ⟨t, ht0, hpt, hgeo, hMt, ?_⟩
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchAmplification
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def relativePatchComplexity {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) : ℝ :=
  (d : ℝ) + Real.log (1 + (A.kernel.lip : ℝ))

noncomputable def relativePatchDistinctWeights {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) : ℕ :=
  (Finset.univ.image A.weight).card

noncomputable def relativePatchBoxScore {X : Type*} [Fintype X] [DecidableEq X]
    {s d : ℕ} (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s d) : ℝ :=
  𝔼 x ∈ integerBox N, (f x - a) * A.value (fun i => (x i : ℝ))

noncomputable def relativePatchSliceScore {X : Type*} [Fintype X] {s d q : ℕ}
    {N : X → ℕ} (S : ResidueBoxSlice N q) (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s d) : ℝ :=
  𝔼 x : ∀ i, Fin (S.length i),
    (f (fun i => ((S.point x i).val : ℤ)) - a) * A.value (fun i => ((x i).val : ℝ))

def RelativePatchSliceConclusion {X : Type*} [Fintype X] (s : ℕ)
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ) (rankBound : ℕ) (cost : ℝ) : Prop :=
  ∃ (q : ℕ), 0 < q ∧ ∃ (S : ResidueBoxSlice N q) (d : ℕ)
    (A : PolynomialPatch X s d),
    (∀ i, Real.exp (-cost) * (N i : ℝ) ≤ (S.length i : ℝ)) ∧
    d ≤ rankBound ∧ relativePatchComplexity A ≤ cost ∧
    Real.exp (-cost) ≤ relativePatchSliceScore S f target A

def RelativePatchAbsoluteRule (s n₀ : ℕ) (p a Λ : ℝ) (d₀ : ℕ) : Prop :=
  ∀ (N : Fin n₀ → ℕ),
    (∀ i, (N i).Prime) → Function.Injective N →
    (∀ i j, N i ≤ 2 ^ (n₀ + 1) * N j) →
    (∀ i, Real.exp p ≤ (N i : ℝ)) →
    ∀ (f : (Fin n₀ → ℤ) → ℝ),
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
      a ≤ (𝔼 x ∈ integerBox N, f x) →
      RelativePatchSliceConclusion s N f Λ d₀ p

def RelativePatchInductionRule (s n₀ stage : ℕ) (τ : ℝ)
    (cutoff cost : ℝ → ℝ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X],
      (Fintype.card X : ℝ) ≤ p →
      ∀ (N : X → ℕ), (∀ i, Real.exp (cutoff p) ≤ (N i : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ),
        (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        ∀ (d : ℕ) (A : PolynomialPatch X s d),
          relativePatchComplexity A ≤ p → relativePatchDistinctWeights A ≤ stage →
          Real.exp (-p) ≤ relativePatchBoxScore N f a A →
          RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage + 1) * Λ)
            (d₀ + s * d) (cost p)

def RelativePatchPowerInductionRule (s n₀ stage : ℕ) (τ : ℝ) (E : ℕ) : Prop :=
  RelativePatchInductionRule s n₀ stage τ (fun p => (p + 2) ^ E) (fun p => (p + 2) ^ E)

theorem relativePatchComplexity_rank_le {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) : (d : ℝ) ≤ relativePatchComplexity A := by
  have hlog : 0 ≤ Real.log (1 + (A.kernel.lip : ℝ)) :=
    Real.log_nonneg (by linarith [A.kernel.lip.coe_nonneg])
  exact le_add_of_nonneg_right hlog

theorem relativePatchDistinctWeights_eq_zero_iff {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) : relativePatchDistinctWeights A = 0 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hm : A.weight i ∈ Finset.univ.image A.weight :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have he : Finset.univ.image A.weight = ∅ := Finset.card_eq_zero.mp h
    simp only [he, Finset.notMem_empty] at hm
  · rintro rfl
    simp [relativePatchDistinctWeights]

theorem RelativePatchSliceConclusion.mono {X : Type*} [Fintype X] {s : ℕ}
    {N : X → ℕ} {f : (X → ℤ) → ℝ} {target : ℝ} {rankBound rankBound' : ℕ}
    {cost cost' : ℝ} (h : RelativePatchSliceConclusion s N f target rankBound cost)
    (hrank : rankBound ≤ rankBound') (hcost : cost ≤ cost') :
    RelativePatchSliceConclusion s N f target rankBound' cost' := by
  obtain ⟨q, hq, S, d, A, hlength, hd, hcomplexity, hscore⟩ := h
  have he : Real.exp (-cost') ≤ Real.exp (-cost) :=
    Real.exp_le_exp.mpr (neg_le_neg hcost)
  exact ⟨q, hq, S, d, A, fun i =>
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (hlength i),
    hd.trans hrank, hcomplexity.trans hcost, he.trans hscore⟩

theorem RelativePatchInductionRule.mono {s n₀ stage : ℕ} {τ : ℝ}
    {cutoff cost cutoff' cost' : ℝ → ℝ}
    (h : RelativePatchInductionRule s n₀ stage τ cutoff cost)
    (hcutoff : ∀ p, 2 ≤ p → cutoff p ≤ cutoff' p)
    (hcost : ∀ p, 2 ≤ p → cost p ≤ cost' p) :
    RelativePatchInductionRule s n₀ stage τ cutoff' cost' := by
  intro p a Λ d₀ hp ha haΛ hΛ habsolute X _ _ _ hX N hN f hf hfree d A hA hstage hscore
  have hN' : ∀ i, Real.exp (cutoff p) ≤ (N i : ℝ) :=
    fun i => (Real.exp_le_exp.mpr (hcutoff p hp)).trans (hN i)
  exact (h p a Λ d₀ hp ha haΛ hΛ habsolute X hX N hN' f hf hfree d A hA hstage hscore).mono
    (le_refl _) (hcost p hp)

end Erdos3

end

section

namespace Erdos3

theorem recursive_discount_target_mem_Icc {discount Λ : ℝ}
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1) (hΛ : Λ ∈ Set.Icc (0 : ℝ) 1)
    (stage : ℕ) : (1 - discount) ^ (stage + 1) * Λ ∈ Set.Icc (0 : ℝ) 1 := by
  have hbase : 0 ≤ 1 - discount := sub_nonneg.mpr hdiscount.2
  have hbase1 : 1 - discount ≤ 1 := by linarith only [hdiscount.1]
  have hpow : (1 - discount) ^ (stage + 1) ≤ 1 := pow_le_one₀ hbase hbase1
  exact ⟨mul_nonneg (pow_nonneg hbase _) hΛ.1,
    (mul_le_mul hpow hΛ.2 hΛ.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem RelativePatchSliceConclusion.cost_nonneg {X : Type*} [Fintype X]
    {s rank : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {target cost : ℝ}
    (h : RelativePatchSliceConclusion s N f target rank cost) : 0 ≤ cost := by
  obtain ⟨q, hq, slice, d, patch, hlength, hrank, hcomplexity, hscore⟩ := h
  exact (Nat.cast_nonneg d).trans ((relativePatchComplexity_rank_le patch).trans hcomplexity)

theorem frozen_side_le_exp_of_keep_threshold {ι : Type*}
    (sides : ι → ℕ) (keep : ι → Prop) (H : ℕ) {cost : ℝ}
    (hkeep : ∀ i, keep i ↔ H ≤ sides i) (hH : (H : ℝ) ≤ Real.exp cost) :
    ∀ i : {i // ¬keep i}, (sides i.val : ℝ) ≤ Real.exp cost := by
  intro i
  have hside : sides i.val < H := Nat.lt_of_not_ge (fun h => i.property ((hkeep i.val).mpr h))
  exact (Nat.cast_le.mpr hside.le).trans hH

end Erdos3

end

section

namespace Erdos3

theorem RelativePatchAbsoluteRule.mono {s n₀ d₀ : ℕ} {p p' a Λ : ℝ}
    (h : RelativePatchAbsoluteRule s n₀ p a Λ d₀) (hpp : p ≤ p') :
    RelativePatchAbsoluteRule s n₀ p' a Λ d₀ := by
  intro N hprime hinj hratio hsize f hf hfree hmean
  exact (h N hprime hinj hratio
    (fun i => (Real.exp_le_exp.mpr hpp).trans (hsize i)) f hf hfree hmean).mono le_rfl hpp

end Erdos3

end

section

namespace Erdos3

theorem exists_relativePatch_finite_stage_power_assembly (s n₀ b₀ c : ℕ) (τ : ℝ) :
    ∃ E : ℕ, 2 ≤ E ∧
      let budget := fun q p => (relativeInductionBudgetPolynomial b₀ c q).eval₂
        (Nat.castRingHom ℝ) p
      RelativePatchInductionRule s n₀ 0 τ (budget 0) (budget 0) →
      (∀ q < s,
        RelativePatchInductionRule s n₀ q τ (budget q) (budget q) →
        RelativePatchInductionRule s n₀ (q+1) τ (budget (q+1)) (budget (q+1))) →
      ∀ q ≤ s, RelativePatchPowerInductionRule s n₀ q τ E := by
  obtain ⟨E, hE, hbound⟩ := exists_relativeInductionPolynomialBudget b₀ c s
  refine ⟨E, hE, ?_⟩
  intro budget hbase hstep
  have hstages : ∀ q ≤ s,
      RelativePatchInductionRule s n₀ q τ (budget q) (budget q) := by
    intro q
    induction q with
    | zero => intro _; exact hbase
    | succ q ih =>
      intro hq
      exact hstep q (by omega) (ih (by omega))
  intro q hq
  apply (hstages q hq).mono
  · intro p hp
    exact (hbound q hq p (by linarith)).2
  · intro p hp
    exact (hbound q hq p (by linarith)).2

theorem exists_relativePatch_majorized_stage_power_assembly (s n₀ b₀ c : ℕ) (τ : ℝ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ budget : ℕ → ℝ → ℝ,
      (∀ q p, 0 ≤ p → 0 ≤ budget q p) →
      (∀ p, 0 ≤ p → budget 0 p ≤ (p+2)^b₀) →
      (∀ q < s, ∀ p, 0 ≤ p →
        budget (q+1) p ≤ (2+(2+p+budget q ((p+2)^c))^c)^c) →
      RelativePatchInductionRule s n₀ 0 τ (budget 0) (budget 0) →
      (∀ q < s,
        RelativePatchInductionRule s n₀ q τ (budget q) (budget q) →
        RelativePatchInductionRule s n₀ (q+1) τ (budget (q+1)) (budget (q+1))) →
      ∀ q ≤ s, RelativePatchPowerInductionRule s n₀ q τ E := by
  obtain ⟨E,hE,hbound⟩ := exists_relativeInductionBudget_majorization b₀ c s
  refine ⟨E,hE,?_⟩
  intro budget hnonneg hbasecost hstepcost hbase hstep
  have hstages : ∀ q ≤ s,
      RelativePatchInductionRule s n₀ q τ (budget q) (budget q) := by
    intro q
    induction q with
    | zero => intro _; exact hbase
    | succ q ih => intro hq; exact hstep q (by omega) (ih (by omega))
  intro q hq
  apply (hstages q hq).mono
  · intro p hp
    exact hbound budget hnonneg hbasecost hstepcost q hq p (by linarith)
  · intro p hp
    exact hbound budget hnonneg hbasecost hstepcost q hq p (by linarith)

end Erdos3

end

section

namespace Erdos3

theorem relativePatchComplexity_kernel_bound {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) {U : ℝ} (hA : relativePatchComplexity A ≤ U) :
    (A.kernel.lip : ℝ) + 1 ≤ Real.exp U := by
  have hlog : Real.log (1 + (A.kernel.lip : ℝ)) ≤ U := by
    unfold relativePatchComplexity at hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hpos : 0 < 1 + (A.kernel.lip : ℝ) := by positivity
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at h
  linarith

theorem log_length_lower_of_exp_slice {N M : ℕ} {U : ℝ}
    (hN : 0 < N) (hM : Real.exp (-U) * (N : ℝ) ≤ M) :
    0 < M ∧ Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod := mul_pos (Real.exp_pos (-U)) hNreal
  have hMreal : (0 : ℝ) < M := hprod.trans_le hM
  refine ⟨by exact_mod_cast hMreal, ?_⟩
  have h := Real.log_le_log hprod hM
  rw [Real.log_mul (Real.exp_pos _).ne' hNreal.ne', Real.log_exp] at h
  linarith

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem relativePatchBoxScore_rank_zero {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s 0) :
    relativePatchBoxScore N f a A = (𝔼 x ∈ integerBox N, (f x - a)) * A.kernel.value 0 := by
  simp only [relativePatchBoxScore, PolynomialPatch.value_rank_zero, ← Finset.expect_mul]

theorem relativePatch_mean_increment_of_zero_weights
    {X : Type*} [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s d) (hweights : relativePatchDistinctWeights A ≤ 0)
    {gain : ℝ} (hgain : 0 < gain) (hscore : gain ≤ relativePatchBoxScore N f a A) :
    gain ≤ 𝔼 x ∈ integerBox N, (f x - a) := by
  have hd : d = 0 := (relativePatchDistinctWeights_eq_zero_iff A).mp (by omega)
  subst d
  rw [relativePatchBoxScore_rank_zero] at hscore
  have hmean : 0 ≤ 𝔼 x ∈ integerBox N, (f x - a) := by
    by_contra! hneg
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg.le (A.kernel.nonneg 0)
    linarith only [hgain, hscore, hnonpos]
  exact hscore.trans (mul_le_of_le_one_right hmean (A.kernel.le_one 0))

theorem relativePatch_density_increment_of_zero_weights
    {X : Type*} [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s d) (hweights : relativePatchDistinctWeights A ≤ 0)
    {gain : ℝ} (hgain : 0 < gain) (hscore : gain ≤ relativePatchBoxScore N f a A) :
    a + gain ≤ 𝔼 x ∈ integerBox N, f x := by
  have h := relativePatch_mean_increment_of_zero_weights N f a A hweights hgain hscore
  rw [Finset.expect_sub_distrib, Finset.expect_const hbox] at h
  linarith only [h]

end Erdos3

end

section

namespace Erdos3

namespace ResidueBoxSlice

variable {I : Type*} {N : I → ℕ} {q : ℕ}

def identity (N : I → ℕ) : ResidueBoxSlice N 1 where
  start _ := 0
  length := N
  inside _ _ hj := by simpa using hj

def comp (S : ResidueBoxSlice N q) {r : ℕ} (T : ResidueBoxSlice S.length r) :
    ResidueBoxSlice N (q * r) where
  start i := S.start i + q * T.start i
  length := T.length
  inside i j hj := by
    have h := S.inside i (T.start i + r * j) (T.inside i j hj)
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using h

@[simp] theorem comp_point (S : ResidueBoxSlice N q) {r : ℕ}
    (T : ResidueBoxSlice S.length r) (x : ∀ i, Fin (T.length i)) :
    (S.comp T).point x = S.point (T.point x) := by
  ext i
  simp [comp, point, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

noncomputable def polynomial (S : ResidueBoxSlice N q) (i : I) : MvPolynomial I ℝ :=
  MvPolynomial.C (S.start i : ℝ) + MvPolynomial.C (q : ℝ) * MvPolynomial.X i

theorem polynomial_degree (S : ResidueBoxSlice N q) (i : I) :
    (S.polynomial i).totalDegree ≤ 1 := by
  dsimp only [polynomial]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp only [MvPolynomial.totalDegree_C, zero_le]
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])

@[simp] theorem polynomial_eval (S : ResidueBoxSlice N q)
    (x : ∀ i, Fin (S.length i)) (i : I) :
    MvPolynomial.aeval (R := ℝ) (fun i => ((x i).val : ℝ)) (S.polynomial i) =
      ((S.point x i).val : ℝ) := by
  simp [polynomial, point, Nat.cast_add, Nat.cast_mul]

end ResidueBoxSlice

namespace VectorPolynomial

theorem coefficients_substitute_mem {I K V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (f : I → MvPolynomial K ℝ) (p : VectorPolynomial I ℝ V)
    (hp : ∀ α, coefficients p α ∈ W) :
    ∀ α, coefficients (substitute f p) α ∈ W := by
  intro α
  rw [coefficients_substitute]
  exact W.sum_mem (fun β _ => W.smul_mem _ (hp β))

theorem eval_slice_substitute {I V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : I → ℕ} {q : ℕ} (S : ResidueBoxSlice N q) (p : VectorPolynomial I ℝ V)
    (x : ∀ i, Fin (S.length i)) :
    eval (fun i => ((x i).val : ℝ)) (substitute S.polynomial p) =
      eval (fun i => ((S.point x i).val : ℝ)) p := by
  simp only [eval_substitute, ResidueBoxSlice.polynomial_eval]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

variable {I : Type*} {N : I → ℕ} {q r : ℕ}

theorem comp_length_exp_lower
    (A : ResidueBoxSlice N q) (B : ResidueBoxSlice A.length r) {u v : ℝ}
    (hA : ∀ i, Real.exp (-u) * (N i : ℝ) ≤ A.length i)
    (hB : ∀ i, Real.exp (-v) * (A.length i : ℝ) ≤ B.length i) :
    ∀ i, Real.exp (-(u + v)) * (N i : ℝ) ≤ (A.comp B).length i := by
  intro i
  change Real.exp (-(u + v)) * (N i : ℝ) ≤ (B.length i : ℝ)
  calc
    Real.exp (-(u + v)) * (N i : ℝ) =
        Real.exp (-v) * (Real.exp (-u) * (N i : ℝ)) := by
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ Real.exp (-v) * (A.length i : ℝ) :=
      mul_le_mul_of_nonneg_left (hA i) (Real.exp_pos _).le
    _ ≤ (B.length i : ℝ) := hB i

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3

open scoped BigOperators Classical

namespace ResidueBoxSlice

variable {X : Type*} {N : X → ℕ} {q : ℕ}

def integerAffine (S : ResidueBoxSlice N q) (x : X → ℤ) : X → ℤ :=
  fun i => (S.start i : ℤ) + (q : ℤ) * x i

def integerPullback (S : ResidueBoxSlice N q) (f : (X → ℤ) → ℝ) :
    (X → ℤ) → ℝ := fun x => f (S.integerAffine x)

@[simp] theorem integerAffine_finPoint (S : ResidueBoxSlice N q)
    (x : ∀ i, Fin (S.length i)) :
    S.integerAffine (fun i => ((x i).val : ℤ)) =
      fun i => ((S.point x i).val : ℤ) := by
  funext i
  simp [integerAffine, point, Nat.cast_add, Nat.cast_mul]

theorem integerAffine_mem_integerBox [Fintype X] [DecidableEq X]
    (S : ResidueBoxSlice N q) {x : X → ℤ} (hx : x ∈ integerBox S.length) :
    S.integerAffine x ∈ integerBox N := by
  have hx' := (mem_integerBox S.length x).mp hx
  apply (mem_integerBox N _).mpr
  intro i
  have hnat : (x i).toNat < S.length i := by
    have := hx' i
    omega
  have hin := S.inside i (x i).toNat hnat
  have hcast : (S.start i : ℤ) + (q : ℤ) * ((x i).toNat : ℤ) < (N i : ℤ) := by
    exact_mod_cast hin
  rw [Int.toNat_of_nonneg (hx' i).1] at hcast
  exact ⟨add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (hx' i).1),
    hcast⟩

theorem pullback_mem_Icc [Fintype X] [DecidableEq X]
    (S : ResidueBoxSlice N q) {f : (X → ℤ) → ℝ}
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ integerBox S.length, S.integerPullback f x ∈ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  exact hf _ (S.integerAffine_mem_integerBox hx)

theorem pullback_apFree [Fintype X] [DecidableEq X]
    (S : ResidueBoxSlice N q) (hq : 0 < q) {f : (X → ℤ) → ℝ} {k : ℕ}
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k) :
    IntegerVectorAPFree
      {x | x ∈ integerBox S.length ∧ S.integerPullback f x ≠ 0} k := by
  intro a d hd
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hstep : (fun j => (q : ℤ) * d j) ≠ 0 := by
    intro he
    apply hd
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_left hq0
  obtain ⟨i, hi⟩ := hfree (S.integerAffine a) (fun j => (q : ℤ) * d j) hstep
  refine ⟨i, ?_⟩
  rintro ⟨hx, hf⟩
  apply hi
  have he : S.integerAffine a + (i.val : ℤ) • (fun j => (q : ℤ) * d j) =
      S.integerAffine (a + (i.val : ℤ) • d) := by
    funext j
    simp only [integerAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact ⟨S.integerAffine_mem_integerBox hx, hf⟩

@[simp] theorem integerAffine_comp (S : ResidueBoxSlice N q) {r : ℕ}
    (T : ResidueBoxSlice S.length r) (x : X → ℤ) :
    (S.comp T).integerAffine x = S.integerAffine (T.integerAffine x) := by
  funext i
  simp only [integerAffine, comp, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] theorem integerPullback_comp (S : ResidueBoxSlice N q) {r : ℕ}
    (T : ResidueBoxSlice S.length r) (f : (X → ℤ) → ℝ) :
    (S.comp T).integerPullback f = T.integerPullback (S.integerPullback f) := by
  funext x
  simp only [integerPullback, integerAffine_comp]

end ResidueBoxSlice

theorem relativePatchBoxScore_pullback {X : Type*} [Fintype X] [DecidableEq X]
    {s d q : ℕ} {N : X → ℕ} (S : ResidueBoxSlice N q)
    (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d) :
    relativePatchBoxScore S.length (S.integerPullback f) a A =
      relativePatchSliceScore S f a A := by
  classical
  symm
  unfold relativePatchSliceScore relativePatchBoxScore
  apply Finset.expect_bij (fun t _ i => ((t i).val : ℤ))
  · intro t _
    exact (mem_integerBox S.length _).mpr (fun i =>
      ⟨Int.natCast_nonneg _, by exact_mod_cast (t i).isLt⟩)
  · intro t _
    simp only [ResidueBoxSlice.integerPullback, ResidueBoxSlice.integerAffine_finPoint,
      Int.cast_natCast]
  · intro t _ u _ h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h i
  · intro x hx
    have hx' := (mem_integerBox S.length x).mp hx
    refine ⟨fun i => ⟨(x i).toNat, by have := hx' i; omega⟩, by simp only [Finset.mem_univ], ?_⟩
    funext i
    exact Int.toNat_of_nonneg (hx' i).1

theorem relativePatchSliceScore_comp {X : Type*} [Fintype X]
    {s d q r : ℕ} {N : X → ℕ} (S : ResidueBoxSlice N q)
    (T : ResidueBoxSlice S.length r) (f : (X → ℤ) → ℝ)
    (a : ℝ) (A : PolynomialPatch X s d) :
    relativePatchSliceScore T (S.integerPullback f) a A =
      relativePatchSliceScore (S.comp T) f a A := by
  unfold relativePatchSliceScore
  apply Finset.expect_congr rfl
  intro x _
  simp only [ResidueBoxSlice.integerPullback, ResidueBoxSlice.integerAffine_finPoint,
    ResidueBoxSlice.comp_point]

theorem RelativePatchSliceConclusion.comp {X : Type*} [Fintype X]
    {s q : ℕ} {N : X → ℕ} (S : ResidueBoxSlice N q) (hq : 0 < q)
    {f : (X → ℤ) → ℝ} {target : ℝ} {rankBound : ℕ} {u v : ℝ}
    (hu : 0 ≤ u)
    (hlength : ∀ i, Real.exp (-u) * (N i : ℝ) ≤ S.length i)
    (h : RelativePatchSliceConclusion s S.length (S.integerPullback f)
      target rankBound v) :
    RelativePatchSliceConclusion s N f target rankBound (u + v) := by
  obtain ⟨r, hr, T, d, A, hT, hd, hcomplexity, hscore⟩ := h
  refine ⟨q * r, Nat.mul_pos hq hr, S.comp T, d, A,
    S.comp_length_exp_lower T hlength hT, hd, ?_, ?_⟩
  · exact hcomplexity.trans (by linarith)
  · rw [← relativePatchSliceScore_comp]
    exact (Real.exp_le_exp.mpr (by linarith : -(u + v) ≤ -v)).trans hscore

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem relativePatchDistinctWeights_le_degree {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) : relativePatchDistinctWeights A ≤ s := by
  have hsub : Finset.univ.image A.weight ⊆ Finset.Icc 1 s := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_Icc.mpr ⟨A.weight_pos i, A.weight_le i⟩
  have h := Finset.card_le_card hsub
  simpa only [relativePatchDistinctWeights, Nat.card_Icc, Nat.add_sub_cancel] using h

def LowDensityRelativeAbsoluteRule (s n₀ : ℕ) (p H : ℝ) (D : ℕ) (x : ℝ) : Prop :=
  ∀ a : ℝ, Real.exp (-p) ≤ a → LowDensityThreshold H a →
    RelativePatchAbsoluteRule s n₀ x a (H * a) D

theorem RelativePatchPowerInductionRule.amplify
    {s n₀ E D : ℕ} [NeZero n₀] {τ x H a : ℝ}
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hx : 2 ≤ x) (hn : (n₀ : ℝ) ≤ x) (hH : 1 ≤ H)
    (ha : Real.exp (-x) ≤ a) (hraw : H * (H * a) ≤ 1)
    (hfirst : RelativePatchAbsoluteRule s n₀ x a (H * a) D)
    (hsecond : RelativePatchAbsoluteRule s n₀ x (H * a) (H * (H * a)) D) :
    RelativePatchAbsoluteRule s n₀ (x + (x + 2) ^ E) a
      (((1 - τ) ^ (s + 1) * H ^ 2) * a) ((s + 1) * D) := by
  intro N hprime hinj hratio hsize f hf hfree hmean
  have hx0 : 0 ≤ x := by linarith
  have hcost : 0 ≤ (x + 2) ^ E := pow_nonneg (by linarith) _
  obtain ⟨q, hq, S, d, A, hlength, hd, hcomplexity, hscore⟩ :=
    hfirst N hprime hinj hratio
      (fun i => (Real.exp_le_exp.mpr (le_add_of_nonneg_right hcost)).trans (hsize i))
      f hf hfree hmean
  have hlength' : ∀ i, Real.exp ((x + 2) ^ E) ≤ (S.length i : ℝ) := by
    intro i
    calc
      Real.exp ((x + 2) ^ E) = Real.exp (-x) * Real.exp (x + (x + 2) ^ E) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-x) * (N i : ℝ) :=
        mul_le_mul_of_nonneg_left (hsize i) (Real.exp_pos _).le
      _ ≤ (S.length i : ℝ) := hlength i
  have ha0 : 0 ≤ a := (Real.exp_pos _).le.trans ha
  have hab : a ≤ H * a := by nlinarith
  have hbb : H * a ≤ H * (H * a) := by
    exact mul_le_mul_of_nonneg_left hab (by linarith)
  have hnew := hrelative x (H * a) (H * (H * a)) D hx (ha.trans hab) hbb hraw
    hsecond (Fin n₀) (by simpa using hn) S.length hlength'
    (S.integerPullback f) (S.pullback_mem_Icc hf) (S.pullback_apFree hq hfree)
    d A hcomplexity (relativePatchDistinctWeights_le_degree A)
    (by rw [relativePatchBoxScore_pullback]; exact hscore)
  have hcomposed := hnew.comp S hq hx0 hlength
  have hrank : D + s * d ≤ (s + 1) * D := by nlinarith
  convert hcomposed.mono hrank le_rfl using 1
  ring

theorem LowDensityRelativeAbsoluteRule.amplify
    {s n₀ E D : ℕ} [NeZero n₀] {τ p x H : ℝ}
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hprevious : LowDensityRelativeAbsoluteRule s n₀ p H D x)
    (hx : 2 ≤ x) (hn : (n₀ : ℝ) ≤ x) (hpx : p ≤ x) (hH : 1 < H)
    (hdiscount : 1 ≤ ((1 - τ) ^ (s + 1)) ^ 2 * H) :
    LowDensityRelativeAbsoluteRule s n₀ p ((1 - τ) ^ (s + 1) * H ^ 2)
      ((s + 1) * D) (x + (x + 2) ^ E) := by
  intro a ha hlow
  obtain ⟨hlow₁, hab⟩ := hlow.of_next hH hdiscount
  have hlow₂ := hlow.mul_of_next hH hdiscount
  exact hrelative.amplify hx hn hH.le
    ((Real.exp_le_exp.mpr (neg_le_neg hpx)).trans ha)
    (hlow₂.raw_target_lt_one hH).le
    (hprevious a ha hlow₁) (hprevious (H * a) (ha.trans hab) hlow₂)

theorem LowDensityRelativeAbsoluteRule.amplify_power
    {s n₀ E D : ℕ} [NeZero n₀] {τ p x H : ℝ}
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hprevious : LowDensityRelativeAbsoluteRule s n₀ p H D x)
    (hx : 2 ≤ x) (hn : (n₀ : ℝ) ≤ x) (hpx : p ≤ x) (hH : 1 < H)
    (hdiscount : 1 ≤ ((1 - τ) ^ (s + 1)) ^ 2 * H) :
    LowDensityRelativeAbsoluteRule s n₀ p ((1 - τ) ^ (s + 1) * H ^ 2)
      ((s + 1) * D) ((2 + x) ^ (E + 1)) := by
  intro a ha hlow
  exact ((LowDensityRelativeAbsoluteRule.amplify hrelative hprevious hx hn hpx hH hdiscount) a ha hlow).mono
    (by simpa only [add_comm x 2] using amplificationResource_room (by linarith : 0 ≤ x) E)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RelativeFullSliceLaw
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical
namespace ResidueBoxSlice
variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q s d : ℕ}

noncomputable def fullSliceInverseParameters (S : ResidueBoxSlice N q) (i : X) : MvPolynomial X ℝ :=
  (q : ℝ)⁻¹ • (MvPolynomial.X i - MvPolynomial.C (S.start i : ℝ))

omit [Fintype X] [DecidableEq X] in
theorem fullSliceInverseParameters_degree (S : ResidueBoxSlice N q) (i : X) :
    S.fullSliceInverseParameters i ∈ weightedSupportLE (fun _ => 1) 1 :=
  (weightedSupportLE _ _).smul_mem _ ((weightedSupportLE _ _).sub_mem
    (weightedSupportLE_X _ _) (weightedSupportLE_C _ _ _))

noncomputable def fullSliceReinsertPatch (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch X s d) : PolynomialPatch X s d :=
  Q.reparam S.fullSliceInverseParameters S.fullSliceInverseParameters_degree

omit [Fintype X] [DecidableEq X] in
theorem fullSliceReinsertPatch_point_value (S : ResidueBoxSlice N q)
    (Q : PolynomialPatch X s d) (hq : 0 < q) (u : ∀ i, Fin (S.length i)) :
    (S.fullSliceReinsertPatch Q).value (fun i => ((S.point u i).val : ℝ)) =
      Q.value (fun i => ((u i).val : ℝ)) := by
  rw [fullSliceReinsertPatch, PolynomialPatch.reparam_value]
  congr 1
  funext i
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [fullSliceInverseParameters, map_smul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    point, Nat.cast_add, Nat.cast_mul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  field_simp
  ring

def fullSlicePointInIntegerBox (S : ResidueBoxSlice N q) (u : ∀ i, Fin (S.length i)) : integerBox N :=
  ⟨fun i => ((S.point u i).val : ℤ), (mem_integerBox _ _).mpr
    (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (S.point u i).isLt⟩)⟩

noncomputable def fullSliceLaw (S : ResidueBoxSlice N q) (hlen : ∀ i, 0 < S.length i) :
    FiniteProbabilityWeights (integerBox N) := by
  letI : ∀ i, Nonempty (Fin (S.length i)) := fun i => ⟨⟨0,hlen i⟩⟩
  exact (FiniteProbabilityWeights.uniform (∀ i, Fin (S.length i))).finitePushforward S.fullSlicePointInIntegerBox

theorem fullSliceLaw_mean (S : ResidueBoxSlice N q) (hlen : ∀ i, 0 < S.length i)
    (f : integerBox N → ℝ) :
    (S.fullSliceLaw hlen).mean f = 𝔼 u, f (S.fullSlicePointInIntegerBox u) := by
  let : ∀ i, Nonempty (Fin (S.length i)) := fun i => ⟨⟨0,hlen i⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_mean _ _

theorem fullSliceLaw_score (S : ResidueBoxSlice N q) (hlen : ∀ i, 0 < S.length i)
    (hq : 0 < q) (Q : PolynomialPatch X s d) (f : (X → ℤ) → ℝ) (target : ℝ) :
    (S.fullSliceLaw hlen).mean (fun x => (f x.val-target) *
      (S.fullSliceReinsertPatch Q).value (fun i => (x.val i : ℝ))) =
      relativePatchSliceScore S f target Q := by
  rw [fullSliceLaw_mean]
  unfold relativePatchSliceScore
  congr 1
  · ext u
    simp
  · funext u
    change (f _-target) * (S.fullSliceReinsertPatch Q).value (fun i => ((S.point u i).val : ℝ)) = _
    rw [fullSliceReinsertPatch_point_value S Q hq]
    rfl
end ResidueBoxSlice

theorem RelativePatchSliceConclusion.exists_full_law
    {X : Type*} [Fintype X] [DecidableEq X] {s rankBound : ℕ} {N : X → ℕ}
    {f : (X → ℤ) → ℝ} {target cost : ℝ} (hN : ∀ i, 0 < N i)
    (h : RelativePatchSliceConclusion s N f target rankBound cost) :
    ∃ (d : ℕ) (Q : PolynomialPatch X s d) (law : FiniteProbabilityWeights (integerBox N)),
      d ≤ rankBound ∧ relativePatchComplexity Q ≤ cost ∧ (Q.kernel.lip : ℝ) ≤ Real.exp cost ∧
      Real.exp (-cost) ≤ law.mean (fun x => (f x.val-target) * Q.value (fun i => (x.val i : ℝ))) ∧
      ∃ q, 0 < q ∧ ∃ (S : ResidueBoxSlice N q) (hlen : ∀ i, 0 < S.length i),
        (∀ i, Real.exp (-cost) * (N i : ℝ) ≤ (S.length i : ℝ)) ∧ law = S.fullSliceLaw hlen := by
  obtain ⟨q,hq,S,d,Q,hlength,hd,hcost,hscore⟩ := h
  have hlen : ∀ i, 0 < S.length i := by
    intro i
    exact_mod_cast (mul_pos (Real.exp_pos (-cost)) (Nat.cast_pos.mpr (hN i))).trans_le (hlength i)
  have hlog : Real.log (1+(Q.kernel.lip : ℝ)) ≤ cost := by
    have := Nat.cast_nonneg (α := ℝ) d
    dsimp only [relativePatchComplexity] at hcost
    linarith
  have hlip : (Q.kernel.lip : ℝ) ≤ Real.exp cost := by
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity : 0 < 1+(Q.kernel.lip : ℝ))] at he
    linarith
  refine ⟨d,S.fullSliceReinsertPatch Q,S.fullSliceLaw hlen,hd,hcost,hlip,?_,q,hq,S,hlen,hlength,rfl⟩
  rwa [S.fullSliceLaw_score hlen hq Q f target]
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineMeshRetention
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem interval_event_probability (a b : ℤ) (hab : a < b) (E : ℤ → Prop)
    [DecidablePred E] :
    (intervalUniformWeights a b hab).eventProbability (fun x => E (x : ℤ)) =
      ((Finset.filter E (Finset.Ico a b)).card : ℝ) / ((b - a : ℤ) : ℝ) := by
  unfold FiniteProbabilityWeights.eventProbability
  rw [intervalUniformWeights_mean]
  convert integerInterval_indicator_expect a b hab.le E using 1
  congr 1
  funext x
  split_ifs <;> rfl

theorem interval_near_probability (a b v : ℤ) (hab : a < b) (r : ℕ) :
    (intervalUniformWeights a b hab).eventProbability (fun x => |(x : ℤ) - v| ≤ (r : ℤ)) ≤
      (2 * (r : ℝ) + 1) / ((b - a : ℤ) : ℝ) := by
  rw [interval_event_probability a b hab (fun x => |x - v| ≤ (r : ℤ))]
  have hsub : (Finset.filter (fun x => |x - v| ≤ (r : ℤ)) (Finset.Ico a b)) ⊆
      Finset.Icc (v - (r : ℤ)) (v + (r : ℤ)) := by
    intro x hx
    have h := abs_le.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have he : (Finset.Icc (v - (r : ℤ)) (v + (r : ℤ))).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  have hc : ((Finset.filter (fun x => |x - v| ≤ (r : ℤ)) (Finset.Ico a b)).card : ℝ) ≤
      2 * (r : ℝ) + 1 := by
    have h := Finset.card_le_card hsub
    rw [he] at h
    exact_mod_cast h
  exact div_le_div_of_nonneg_right hc (by exact_mod_cast (sub_pos.mpr hab).le)

theorem integer_box_near_probability {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) (v : J → ℤ) (r : ℕ) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
        (fun y => ∀ j, |(y j : ℤ) - v j| ≤ (r : ℤ)) ≤
      ∏ j, (2 * (r : ℝ) + 1) / ((hi j - lo j : ℤ) : ℝ) := by
  rw [integerBoxUniformWeights, FiniteProbabilityWeights.eventProbability_pi
    (fun j => intervalUniformWeights (lo j) (hi j) (hlen j))
    (fun j (y : Finset.Ico (lo j) (hi j)) => |(y : ℤ) - v j| ≤ (r : ℤ))]
  apply Finset.prod_le_prod₀
  · intro j _
    exact FiniteProbabilityWeights.eventProbability_nonneg _ _
  · intro j _
    exact interval_near_probability (lo j) (hi j) (v j) (hlen j) r

theorem integer_box_pair_near_probability {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j) (r : ℕ) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => ∀ j, |(xy.2 j : ℤ) - (xy.1 j : ℤ)| ≤ (r : ℤ)) ≤
      ∏ j, (2 * (r : ℝ) + 1) / ((hi j - lo j : ℤ) : ℝ) := by
  unfold FiniteProbabilityWeights.eventProbability
  rw [FiniteProbabilityWeights.mean_prod]
  apply (FiniteProbabilityWeights.mean_mono _ ?_).trans_eq (FiniteProbabilityWeights.mean_const _ _)
  intro x
  exact integer_box_near_probability lo hi hlen (fun j => (x j : ℤ)) r

theorem integer_box_pair_near_probability_of_lengths {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (r : ℕ) {L : ℝ} (hL : 0 < L) (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => ∀ j, |(xy.2 j : ℤ) - (xy.1 j : ℤ)| ≤ (r : ℤ)) ≤
      ((2 * (r : ℝ) + 1) / L) ^ Fintype.card J := by
  apply (integer_box_pair_near_probability lo hi hlen r).trans
  calc
    _ ≤ ∏ _j : J, (2 * (r : ℝ) + 1) / L := by
      apply Finset.prod_le_prod₀
      · intro j _
        have hj : (0 : ℝ) < ((hi j - lo j : ℤ) : ℝ) := hL.trans_le (hside j)
        positivity
      · intro j _
        exact div_le_div_of_nonneg_left (by positivity) hL (hside j)
    _ = _ := by simp [div_pow]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integer_vector_content_natAbs_scale {J : Type*} [Fintype J]
    (D : ℕ) (z : J → ℤ) :
    (BohrLattice.Primitive.content (fun j => (D : ℤ) * z j)).natAbs =
      D * (BohrLattice.Primitive.content z).natAbs := by
  simp only [BohrLattice.Primitive.content, Finset.gcd_mul_left, Int.normalize_coe_nat,
    Int.natAbs_mul, Int.natAbs_natCast]

theorem affine_parameter_difference_gcd {J : Type*} [Fintype J]
    (D : ℕ) (a x y : J → ℤ) :
    (BohrLattice.Primitive.content (fun j => (a j + (D : ℤ) * y j) -
      (a j + (D : ℤ) * x j))).natAbs =
      D * (BohrLattice.Primitive.content (fun j => y j - x j)).natAbs := by
  have he : (fun j => (a j + (D : ℤ) * y j) - (a j + (D : ℤ) * x j)) =
      (fun j => (D : ℤ) * (y j - x j)) := by funext j; ring
  rw [he, integer_vector_content_natAbs_scale]

theorem integer_box_pair_gcd_probability {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (B R : ℕ) (hB : 0 < B) (hdim : 2 ≤ Fintype.card J)
    {L : ℝ} (hL : 0 < L) (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ))
    (hwidth : ∀ j, hi j - lo j ≤ (R : ℤ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => B < (BohrLattice.Primitive.content
          (fun j => (xy.2 j : ℤ) - (xy.1 j : ℤ))).natAbs) ≤
      2 ^ (Fintype.card J - 1) *
        (1 / (B : ℝ) ^ (Fintype.card J - 1) + (R : ℝ) / L ^ Fintype.card J) := by
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans
    (integer_box_pair_nonzero_large_divisor_probability lo hi hlen B R hB hdim hL hside hwidth)
  intro xy h
  refine ⟨?_, (BohrLattice.Primitive.content (fun j => (xy.2 j : ℤ) - (xy.1 j : ℤ))).natAbs, h, ?_⟩
  · intro he
    have hz : Finset.univ.gcd (fun _ : J => (0 : ℤ)) = 0 :=
      Finset.gcd_eq_zero_iff.mpr (fun _ _ => rfl)
    simp [he, BohrLattice.Primitive.content, hz] at h
  · intro j
    exact Int.natAbs_dvd.mpr (BohrLattice.Primitive.content_dvd _ j)

theorem affine_parameter_pair_gcd_probability {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (D Q B R : ℕ) (a : J → ℤ) (hBQ : D * B ≤ Q) (hB : 0 < B)
    (hdim : 2 ≤ Fintype.card J) {L : ℝ} (hL : 0 < L)
    (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ))
    (hwidth : ∀ j, hi j - lo j ≤ (R : ℤ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
        (fun xy => Q < (BohrLattice.Primitive.content
          (fun j => (a j + (D : ℤ) * (xy.2 j : ℤ)) -
            (a j + (D : ℤ) * (xy.1 j : ℤ)))).natAbs) ≤
      2 ^ (Fintype.card J - 1) *
        (1 / (B : ℝ) ^ (Fintype.card J - 1) + (R : ℝ) / L ^ Fintype.card J) := by
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans
    (integer_box_pair_gcd_probability lo hi hlen B R hB hdim hL hside hwidth)
  intro xy h
  rw [affine_parameter_difference_gcd] at h
  exact Nat.lt_of_mul_lt_mul_left (hBQ.trans_lt h)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerBoxUniformWeights_mean {J : Type*} [Fintype J] [DecidableEq J]
    (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (f : (∀ j, Finset.Ico (lo j) (hi j)) → ℝ) :
    (integerBoxUniformWeights lo hi hlen).mean f = 𝔼 x, f x := by
  let : ∀ j, Nonempty (Finset.Ico (lo j) (hi j)) :=
    fun j => ⟨⟨lo j, Finset.mem_Ico.mpr ⟨le_rfl, hlen j⟩⟩⟩
  have he : integerBoxUniformWeights lo hi hlen =
      FiniteProbabilityWeights.uniform (∀ j, Finset.Ico (lo j) (hi j)) := by
    apply FiniteProbabilityWeights.eq_of_weight_eq
    intro x
    change (∏ j, (Fintype.card (Finset.Ico (lo j) (hi j)) : ℝ)⁻¹) =
      (Fintype.card (∀ j, Finset.Ico (lo j) (hi j)) : ℝ)⁻¹
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [he, FiniteProbabilityWeights.uniform_mean]

theorem finite_event_probability_or_le {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (A B : X → Prop) :
    p.eventProbability (fun x => A x ∨ B x) ≤ p.eventProbability A + p.eventProbability B := by
  have hpoint (x : X) : (@ite ℝ (A x ∨ B x) (Classical.propDecidable _) 1 0) ≤
      (@ite ℝ (A x) (Classical.propDecidable _) 1 0) +
      (@ite ℝ (B x) (Classical.propDecidable _) 1 0) := by
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]
  exact (p.mean_mono hpoint).trans_eq (p.mean_add _ _)

def affineParameterBadPair {J : Type*} [Fintype J]
    (D Q r : ℕ) (a x y : J → ℤ) : Prop :=
  Q < (BohrLattice.Primitive.content
    (fun j => (a j + (D : ℤ) * y j) - (a j + (D : ℤ) * x j))).natAbs ∨
    ∀ j, |y j - x j| ≤ (r : ℤ)

noncomputable def integerBoxBadPairBudget (d B R r : ℕ) (L : ℝ) : ℝ :=
  2 ^ (d - 1) * (1 / (B : ℝ) ^ (d - 1) + (R : ℝ) / L ^ d) +
    ((2 * (r : ℝ) + 1) / L) ^ d

theorem affine_parameter_bad_pair_probability {J : Type*}
    [Fintype J] [DecidableEq J] (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (D Q B R r : ℕ) (a : J → ℤ) (hBQ : D * B ≤ Q) (hB : 0 < B)
    (hdim : 2 ≤ Fintype.card J) {L : ℝ} (hL : 0 < L)
    (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ))
    (hwidth : ∀ j, hi j - lo j ≤ (R : ℤ)) :
    ((integerBoxUniformWeights lo hi hlen).prod (integerBoxUniformWeights lo hi hlen)).eventProbability
      (fun xy => affineParameterBadPair D Q r a
        (fun j => (xy.1 j : ℤ)) (fun j => (xy.2 j : ℤ))) ≤
      integerBoxBadPairBudget (Fintype.card J) B R r L := by
  unfold affineParameterBadPair integerBoxBadPairBudget
  apply (finite_event_probability_or_le _ _ _).trans
  exact add_le_add
    (affine_parameter_pair_gcd_probability lo hi hlen D Q B R a hBQ hB hdim hL hside hwidth)
    (integer_box_pair_near_probability_of_lengths lo hi hlen r hL hside)

theorem sampled_affine_integer_box_error {Ω J : Type*}
    [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights Ω) (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (D Q B R r : ℕ) (a : J → ℤ) (hBQ : D * B ≤ Q) (hB : 0 < B)
    (hdim : 2 ≤ Fintype.card J) {L : ℝ} (hL : 0 < L)
    (hside : ∀ j, L ≤ ((hi j - lo j : ℤ) : ℝ))
    (hwidth : ∀ j, hi j - lo j ≤ (R : ℤ))
    (e : Ω → (∀ j, Finset.Ico (lo j) (hi j)) → ℝ)
    {C epsilon : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (henergy : ∀ t, p.mean (fun x => e x t ^ 2) ≤ C)
    (hgood : ∀ (t u : ∀ j, Finset.Ico (lo j) (hi j)), ¬ affineParameterBadPair D Q r a (fun j => (t j : ℤ)) (fun j => (u j : ℤ)) →
      |p.mean (fun x => e x t * e x u)| ≤ epsilon)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    |p.mean (fun x => w x * (𝔼 t, e x t))| ≤
      Real.sqrt (C * integerBoxBadPairBudget (Fintype.card J) B R r L + epsilon) := by
  have h := sampled_weighted_error_of_energy p (integerBoxUniformWeights lo hi hlen) e
    (fun tu => affineParameterBadPair D Q r a (fun j => (tu.1 j : ℤ)) (fun j => (tu.2 j : ℤ)))
    hC hepsilon henergy
    (affine_parameter_bad_pair_probability lo hi hlen D Q B R r a hBQ hB hdim hL hside hwidth)
    (fun tu htu => hgood tu.1 tu.2 htu) w hw
  simpa only [integerBoxUniformWeights_mean] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_le_of_dependent_coordinate_slices {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (i : I) (f : (∀ j, X j) → ℝ) (C : ℝ)
    (hslice : ∀ x : ∀ j, X j, (𝔼 a : X i, f (Function.update x i a)) ≤ C) :
    (𝔼 x : ∀ j, X j, f x) ≤ C := by
  let e := Equiv.piSplitAt i X
  have he := Fintype.expect_equiv e f (fun p => f (e.symm p)) (fun x => by simp)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  let x : ∀ j, X j := e.symm (Classical.choice inferInstance, r)
  have hupdate (a : X i) : e.symm (a, r) = Function.update x i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e, Equiv.piSplitAt]
    · simp [e, x, Equiv.piSplitAt, hj]
  simpa only [hupdate] using hslice x

theorem integer_box_affine_near_probability {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (lo hi : Option J × I → ℤ) (hlen : ∀ j, lo j < hi j)
    (t : J → ℤ) (i : I) (b : ℤ) (r : ℕ) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
      (fun z => |smoothAffineSample t (fun j => (z j : ℤ)) i - b| ≤ (r : ℤ)) ≤
      (2 * (r : ℝ) + 1) / ((hi (none, i) - lo (none, i) : ℤ) : ℝ) := by
  let : ∀ j, Nonempty (Finset.Ico (lo j) (hi j)) :=
    fun j => ⟨⟨lo j, Finset.mem_Ico.mpr ⟨le_rfl, hlen j⟩⟩⟩
  unfold FiniteProbabilityWeights.eventProbability
  rw [integerBoxUniformWeights_mean]
  apply expect_le_of_dependent_coordinate_slices (none, i)
  intro z
  have h := interval_near_probability (lo (none, i)) (hi (none, i))
    (b - ∑ j, t j * (z (some j, i) : ℤ)) (hlen (none, i)) r
  unfold FiniteProbabilityWeights.eventProbability at h
  rw [intervalUniformWeights_mean] at h
  convert h using 1
  apply Finset.expect_congr rfl
  intro a _
  have he : smoothAffineSample t (fun j => ((Function.update z (none, i) a) j : ℤ)) i - b =
      (a : ℤ) - (b - ∑ j, t j * (z (some j, i) : ℤ)) := by
    simp [smoothAffineSample, Function.update]
    ring
  dsimp only
  simp only [he]
  split_ifs <;> rfl

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q : ℕ}

theorem fullSliceLaw_mean_eq_rectangle (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (f : (X → ℤ) → ℝ) :
    (S.fullSliceLaw hlen).mean (fun x => f x.val) =
      (integerBoxUniformWeights (fun _ : X => 0) (fun i => (S.length i : ℤ))
        (fun i => by exact_mod_cast hlen i)).mean
        (fun t => f (fun i => (S.start i : ℤ) + (q : ℤ) * (t i).val)) := by
  rw [fullSliceLaw_mean, integerBoxUniformWeights_mean]
  let forward (u : ∀ i, Fin (S.length i)) :
      ∀ i, Finset.Ico (0 : ℤ) (S.length i : ℤ) := fun i =>
    ⟨((u i).val : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast (u i).isLt⟩⟩
  apply Finset.expect_bij (fun u _ => forward u)
  · intro u _
    exact Finset.mem_univ _
  · intro u _
    simp only [forward, fullSlicePointInIntegerBox, point, Nat.cast_add, Nat.cast_mul]
  · intro u _ v _ he
    funext i
    apply Fin.ext
    have hi := congrArg (fun t => (t i).val) he
    dsimp only [forward] at hi
    exact_mod_cast hi
  · intro t _
    let u : ∀ i, Fin (S.length i) := fun i =>
      ⟨(t i).val.toNat, by have := Finset.mem_Ico.mp (t i).property; omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    funext i
    apply Subtype.ext
    change (((t i).val.toNat : ℕ) : ℤ) = (t i).val
    exact Int.toNat_of_nonneg (Finset.mem_Ico.mp (t i).property).1

omit [Fintype X] [DecidableEq X] in
theorem fullSliceRectangle_endpoint_bounds (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) {L C : ℝ} (hL : 0 < L)
    (hN : ∀ i, (N i : ℝ) ≤ C * L) (i : X) :
    |(S.start i : ℝ) / L| ≤ C ∧
      |((S.start i : ℝ) + (q : ℝ) * S.length i) / L| ≤ C + q / L := by
  have hstart : S.start i < N i := by simpa using S.inside i 0 (hlen i)
  have hlast := S.inside i (S.length i - 1) (by have := hlen i; omega)
  have hend : S.start i + q * S.length i < N i + q := by
    have he : S.start i + q * S.length i =
        (S.start i + q * (S.length i - 1)) + q := by
      have hl : S.length i = (S.length i - 1) + 1 := by have := hlen i; omega
      conv_lhs => rw [hl]
      ring
    rw [he]
    omega
  have hstartR : (S.start i : ℝ) < N i := by exact_mod_cast hstart
  have hendR : (S.start i : ℝ) + (q : ℝ) * S.length i < (N i : ℝ) + q := by
    exact_mod_cast hend
  constructor
  · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le)]
    exact (div_le_iff₀ hL).mpr (hstartR.le.trans (hN i))
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hL).mpr
    rw [add_mul, div_mul_cancel₀ _ hL.ne']
    linarith [hN i]

omit [Fintype X] [DecidableEq X] in
theorem fullSliceRectangle_endpoint_bounds_two (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 2 ≤ S.length i) {L C : ℝ} (hL : 0 < L)
    (hN : ∀ i, (N i : ℝ) ≤ C * L) (i : X) :
    |(S.start i : ℝ) / L| ≤ C ∧
      |((S.start i : ℝ) + (q : ℝ) * S.length i) / L| ≤ 2 * C := by
  have hbase := fullSliceRectangle_endpoint_bounds S (fun i => by have := hlen i; omega) hL hN i
  have hqN : q < N i := by
    have h := S.inside i 1 (by have := hlen i; omega)
    omega
  have hqR : (q : ℝ) ≤ C * L :=
    (show (q : ℝ) ≤ (N i : ℝ) by exact_mod_cast hqN.le).trans (hN i)
  have hqL : (q : ℝ) / L ≤ C := (div_le_iff₀ hL).mpr hqR
  exact ⟨hbase.1, hbase.2.trans (by linarith)⟩

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3

theorem integerBoxBadPairBudget_nonneg (d B R r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ integerBoxBadPairBudget d B R r M := by
  unfold integerBoxBadPairBudget
  positivity

theorem integerBoxBadPairBudget_le_separated (d B R r : ℕ) {M C nu : ℝ}
    (hd : 2 ≤ d) (hB : 0 < B) (hBM : (B : ℝ) ≤ M) (hC : 0 ≤ C)
    (hR : (R : ℝ) ≤ C * M) (hr : (r : ℝ) ≤ nu * M)
    (hinv : 1 / M ≤ nu) :
    integerBoxBadPairBudget d B R r M ≤
      2 ^ (d - 1) * (1 + C) / (B : ℝ) ^ (d - 1) + (3 * nu) ^ d := by
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hM : 0 < M := hBp.trans_le hBM
  have hpow : (B : ℝ) ^ (d - 1) ≤ M ^ (d - 1) :=
    pow_le_pow_left₀ hBp.le hBM _
  have hR' : (R : ℝ) / M ^ d ≤ C / (B : ℝ) ^ (d - 1) := by
    calc
      _ ≤ (C * M) / M ^ d := div_le_div_of_nonneg_right hR (by positivity)
      _ = C / M ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        field_simp
      _ ≤ C / (B : ℝ) ^ (d - 1) := div_le_div_of_nonneg_left hC (by positivity) hpow
  have hnear : (2 * (r : ℝ) + 1) / M ≤ 3 * nu := by
    have hrr : (r : ℝ) / M ≤ nu := (div_le_iff₀ hM).mpr hr
    calc
      _ = 2 * ((r : ℝ) / M) + 1 / M := by ring
      _ ≤ 3 * nu := by linarith
  unfold integerBoxBadPairBudget
  calc
    _ ≤ 2 ^ (d - 1) * (1 / (B : ℝ) ^ (d - 1) + C / (B : ℝ) ^ (d - 1)) +
        (3 * nu) ^ d := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR') (by positivity))
      (pow_le_pow_left₀ (by positivity) hnear d)
    _ = _ := by ring

theorem integerBoxBadPairBudget_le_linear (d B R r : ℕ) {M C nu : ℝ}
    (hd : 2 ≤ d) (hB : 0 < B) (hBM : (B : ℝ) ≤ M) (hC : 0 ≤ C)
    (hR : (R : ℝ) ≤ C * M) (hr : (r : ℝ) ≤ nu * M)
    (hinv : 1 / M ≤ nu) (hnu : nu ≤ 1) :
    integerBoxBadPairBudget d B R r M ≤
      2 ^ (d - 1) * (1 + C) / (B : ℝ) + 3 ^ d * nu := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hM : 0 < M := hBp.trans_le hBM
  have hnu0 : 0 ≤ nu := (by positivity : 0 ≤ 1 / M).trans hinv
  have hpow : (B : ℝ) ≤ (B : ℝ) ^ (d - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hB1 (show 1 ≤ d - 1 by omega)
  have hnpow : nu ^ d ≤ nu := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hnu0 hnu) hnu0).trans_eq (one_mul nu)
  apply (integerBoxBadPairBudget_le_separated d B R r hd hB hBM hC hR hr hinv).trans
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) hBp hpow
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hnpow (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerBox_weighted_joint_mean
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo hi : I → ℤ) (hsource : ∀ i, lo i < hi i)
    (parLo parHi : J → ℤ) (hparam : ∀ j, parLo j < parHi j)
    (w : (I → ℤ) → ℝ) (f : (I → ℤ) → (∀ j, Finset.Ico (parLo j) (parHi j)) → ℝ) :
    ((integerBoxUniformWeights parLo parHi hparam).prod
      (integerBoxUniformWeights lo hi hsource)).mean
        (fun tx => w (fun i => (tx.2 i).val) * f (fun i => (tx.2 i).val) tx.1) =
      𝔼 z ∈ Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)), w z * (𝔼 t, f z t) := by
  rw [FiniteProbabilityWeights.mean_prod, FiniteProbabilityWeights.mean_comm]
  simp only [FiniteProbabilityWeights.mean_const_mul, integerBoxUniformWeights_mean]
  rw [← finiteBoxPoints_expect (fun i => Finset.Ico (lo i) (hi i)) (fun z => w z * (𝔼 t, f z t))]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_coe]
  congr 1
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ] using
    Finset.sum_coe_sort (Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)))
      (fun z => w z * (𝔼 t, f z t))

theorem integerBox_joint_error_of_window_tests
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo hi : I → ℤ) (hsource : ∀ i, lo i < hi i)
    (parLo parHi : J → ℤ) (hparam : ∀ j, parLo j < parHi j)
    (f : (I → ℤ) → (∀ j, Finset.Ico (parLo j) (parHi j)) → ℝ) (accuracy : ℝ)
    (htest : ∀ v : (I → ℤ) → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) →
      |𝔼 z ∈ Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)), v z * (𝔼 t, f z t)| ≤ accuracy)
    (w : (I → ℤ) → ℝ)
    (hw : ∀ z : (∀ i, Finset.Ico (lo i) (hi i)),
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1) :
    |((integerBoxUniformWeights parLo parHi hparam).prod
      (integerBoxUniformWeights lo hi hsource)).mean
        (fun tx => w (fun i => (tx.2 i).val) * f (fun i => (tx.2 i).val) tx.1)| ≤ accuracy := by
  let W := Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i))
  have hwW (z) (hz : z ∈ W) : 0 ≤ w z ∧ w z ≤ 1 := by
    exact hw (fun i => ⟨z i, Fintype.mem_piFinset.mp hz i⟩)
  have h := htest (realZeroExtendFinset W w) (realZeroExtendFinset_unit W w hwW)
  rw [integerBox_weighted_joint_mean lo hi hsource parLo parHi hparam w f]
  convert h using 2
  apply Finset.expect_congr rfl
  intro z hz
  rw [realZeroExtendFinset_on W w hz]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def physicalBoundaryBudget {I : Type*} [Fintype I]
    (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i)) (r : I → ℕ) (width : I → ℝ) : ℝ :=
  ∑ i, 2 * (Fintype.card (P i).Label : ℝ) * (2 * (r i : ℝ) + 1) / width i

theorem integer_box_physical_boundary_probability {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ j, sourceLo j < sourceHi j)
    (t : J → ℤ) (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (r : I → ℕ) :
    (integerBoxUniformWeights sourceLo sourceHi hsource).eventProbability
      (fun z => physicalBoundaryNear lo N P r (smoothAffineSample t (fun j => (z j : ℤ)))) ≤
      physicalBoundaryBudget N P r (fun i => ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ)) := by
  let p := integerBoxUniformWeights sourceLo sourceHi hsource
  let E := fun (e : Σ i, (P i).Label) (z : ∀ j, Finset.Ico (sourceLo j) (sourceHi j)) =>
    |smoothAffineSample t (fun j => (z j : ℤ)) e.1 - intervalCellLower (lo e.1) (P e.1) e.2| ≤ (r e.1 : ℤ) ∨
    |smoothAffineSample t (fun j => (z j : ℤ)) e.1 - intervalCellUpper (lo e.1) (P e.1) e.2| ≤ (r e.1 : ℤ)
  have hE (e : Σ i, (P i).Label) : p.eventProbability (E e) ≤
      2 * ((2 * (r e.1 : ℝ) + 1) / ((sourceHi (none, e.1) - sourceLo (none, e.1) : ℤ) : ℝ)) := by
    apply (p.eventProbability_or_le _ _).trans
    have hleft := integer_box_affine_near_probability sourceLo sourceHi hsource t e.1
      (intervalCellLower (lo e.1) (P e.1) e.2) (r e.1)
    have hright := integer_box_affine_near_probability sourceLo sourceHi hsource t e.1
      (intervalCellUpper (lo e.1) (P e.1) e.2) (r e.1)
    linarith
  have hcover (z : ∀ j, Finset.Ico (sourceLo j) (sourceHi j))
      (h : physicalBoundaryNear lo N P r (smoothAffineSample t (fun j => (z j : ℤ)))) : ∃ e, E e z := by
    obtain ⟨i, c, hc⟩ := h
    exact ⟨⟨i, c⟩, hc⟩
  apply (p.eventProbability_union_bound _ E hcover).trans
  calc
    _ ≤ ∑ e : Σ i, (P i).Label,
        2 * ((2 * (r e.1 : ℝ) + 1) / ((sourceHi (none, e.1) - sourceLo (none, e.1) : ℤ) : ℝ)) :=
      Finset.sum_le_sum (fun e _ => hE e)
    _ = _ := by
      rw [Fintype.sum_sigma]
      unfold physicalBoundaryBudget
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem sampled_physical_boundary_probability {J I T : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype T]
    (parameterLaw : FiniteProbabilityWeights T) (parameter : T → J → ℤ)
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ j, sourceLo j < sourceHi j)
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i)) (r : I → ℕ) :
    (parameterLaw.prod (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (fun tz => physicalBoundaryNear lo N P r (smoothAffineSample (parameter tz.1) (fun j => (tz.2 j : ℤ)))) ≤
      physicalBoundaryBudget N P r (fun i => ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ)) := by
  unfold FiniteProbabilityWeights.eventProbability
  rw [FiniteProbabilityWeights.mean_prod]
  apply (parameterLaw.mean_mono (fun t =>
    integer_box_physical_boundary_probability sourceLo sourceHi hsource (parameter t) lo N P r)).trans_eq
  exact parameterLaw.mean_const _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def physicalMeshCrossing {I X M : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (mesh : X → M) (location : X → I → ℤ) (x : X) : Prop :=
  ∃ y, mesh y = mesh x ∧ physicalBoxClassify lo N P (location x) ≠ physicalBoxClassify lo N P (location y)

theorem retained_mesh_cell_constant {I X M : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (mesh : X → M) (location : X → I → ℤ) (x : X)
    (hx : ¬ physicalMeshCrossing lo N P mesh location x) :
    ∀ y, mesh y = mesh x → physicalBoxClassify lo N P (location y) = physicalBoxClassify lo N P (location x) := by
  intro y hy
  by_contra h
  exact hx ⟨y, hy, Ne.symm h⟩

theorem physicalMeshCrossing_congr {I X M : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (mesh : X → M) (location : X → I → ℤ) {x y : X} (hxy : mesh x = mesh y) :
    physicalMeshCrossing lo N P mesh location x ↔ physicalMeshCrossing lo N P mesh location y := by
  have transfer (u v : X) (huv : mesh u = mesh v)
      (hu : physicalMeshCrossing lo N P mesh location u) : physicalMeshCrossing lo N P mesh location v := by
    obtain ⟨z, hz, huz⟩ := hu
    by_cases hvz : physicalBoxClassify lo N P (location v) = physicalBoxClassify lo N P (location z)
    · exact ⟨u, huv, fun hvu => huz (hvu.symm.trans hvz)⟩
    · exact ⟨z, hz.trans huv, hvz⟩
  exact ⟨transfer x y hxy, transfer y x hxy.symm⟩

theorem physicalMeshCrossing_subset_boundary {I X M : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (mesh : X → M) (location : X → I → ℤ) (r : I → ℕ)
    (hmove : ∀ x y, mesh y = mesh x → ∀ i, |location x i - location y i| ≤ (r i : ℤ))
    (x : X) (hx : physicalMeshCrossing lo N P mesh location x) :
    physicalBoundaryNear lo N P r (location x) := by
  by_contra hn
  obtain ⟨y, hy, hxy⟩ := hx
  exact hxy (physicalBoxClassify_stable lo N P hstep hpos r (location x) (location y) (hmove x y hy) hn)

theorem affine_mesh_crossing_probability {J I T SCell TCell : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype T]
    (parameterLaw : FiniteProbabilityWeights T) (parameter : T → J → ℤ)
    (sourceLo sourceHi : Option J × I → ℤ) (hsource : ∀ j, sourceLo j < sourceHi j)
    (sourceCell : (∀ j, Finset.Ico (sourceLo j) (sourceHi j)) → SCell) (parameterCell : T → TCell)
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (r : I → ℕ) (r0 rV V : I → ℝ) (Tcap rt : ℝ) (hT : 0 ≤ Tcap) (hV : ∀ i, 0 ≤ V i)
    (ht : ∀ t j, |(parameter t j : ℝ)| ≤ Tcap)
    (hv : ∀ (z : ∀ j, Finset.Ico (sourceLo j) (sourceHi j)) j i, |((z (some j, i) : ℤ) : ℝ)| ≤ V i)
    (hbase : ∀ z w, sourceCell w = sourceCell z → ∀ i,
      |((z (none, i) : ℤ) : ℝ) - ((w (none, i) : ℤ) : ℝ)| ≤ r0 i)
    (hdir : ∀ z w, sourceCell w = sourceCell z → ∀ j i,
      |((z (some j, i) : ℤ) : ℝ) - ((w (some j, i) : ℤ) : ℝ)| ≤ rV i)
    (hparam : ∀ t u, parameterCell u = parameterCell t → ∀ j,
      |(parameter t j : ℝ) - parameter u j| ≤ rt)
    (hbudget : ∀ i, r0 i + (Fintype.card J : ℝ) * (Tcap * rV i + V i * rt) ≤ (r i : ℝ)) :
    (parameterLaw.prod (integerBoxUniformWeights sourceLo sourceHi hsource)).eventProbability
      (physicalMeshCrossing lo N P
        (fun tz => (sourceCell tz.2, parameterCell tz.1))
        (fun tz => smoothAffineSample (parameter tz.1) (fun j => (tz.2 j : ℤ)))) ≤
      physicalBoundaryBudget N P r (fun i => ((sourceHi (none, i) - sourceLo (none, i) : ℤ) : ℝ)) := by
  let mesh := fun tz : T × (∀ j, Finset.Ico (sourceLo j) (sourceHi j)) =>
    (sourceCell tz.2, parameterCell tz.1)
  let location := fun tz : T × (∀ j, Finset.Ico (sourceLo j) (sourceHi j)) =>
    smoothAffineSample (parameter tz.1) (fun j => (tz.2 j : ℤ))
  have hmove (x y : T × (∀ j, Finset.Ico (sourceLo j) (sourceHi j))) (he : mesh y = mesh x) (i : I) :
      |location x i - location y i| ≤ (r i : ℤ) := by
    have hs : sourceCell y.2 = sourceCell x.2 := congrArg Prod.fst he
    have hp : parameterCell y.1 = parameterCell x.1 := congrArg Prod.snd he
    have h := (smoothAffineSample_variation (parameter x.1) (parameter y.1)
      (fun j => (x.2 j : ℤ)) (fun j => (y.2 j : ℤ)) i hT (hV i) (ht x.1) (fun j => hv y.2 j i)
      (hbase x.2 y.2 hs i) (fun j => hdir x.2 y.2 hs j i) (hparam x.1 y.1 hp)).trans (hbudget i)
    exact_mod_cast h
  apply (FiniteProbabilityWeights.eventProbability_mono _ _ _
    (physicalMeshCrossing_subset_boundary lo N P hstep hpos mesh location r hmove)).trans
  exact sampled_physical_boundary_probability parameterLaw parameter sourceLo sourceHi hsource lo N P r

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.UniformBoxResidueMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def affinePairLocations {I : Type*} (v : I → Fin 2 → ℤ) : (I → ℤ) × (I → ℤ) :=
  (fun i => v i 0, fun i => v i 1)

def affinePairRowsOfLocations {I : Type*} (xy : (I → ℤ) × (I → ℤ)) : I → Fin 2 → ℤ :=
  fun i => ![xy.1 i, xy.2 i]

theorem affinePairLocations_rows {I : Type*} (xy : (I → ℤ) × (I → ℤ)) :
    affinePairLocations (affinePairRowsOfLocations xy) = xy := rfl

theorem affinePairRows_locations {I : Type*} (v : I → Fin 2 → ℤ) :
    affinePairRowsOfLocations (affinePairLocations v) = v := by
  funext i j
  fin_cases j <;> rfl

theorem affinePairLocations_injective {I : Type*} :
    Function.Injective (affinePairLocations (I := I)) := by
  intro x y h
  have he := congrArg affinePairRowsOfLocations h
  simpa only [affinePairRows_locations] using he

theorem smoothAffinePairRows_locations {J I : Type*} [Fintype J]
    (t u : J → ℤ) (z : Option J × I → ℤ) :
    affinePairLocations (smoothAffinePairRows t u z) = (smoothAffineSample t z, smoothAffineSample u z) := by
  apply Prod.ext
  · funext i
    change smoothAffinePairRows t u z i 0 = _
    rw [smoothAffinePairRows_apply]
    rfl
  · funext i
    change smoothAffinePairRows t u z i 1 = _
    rw [smoothAffinePairRows_apply]
    rfl

theorem affinePair_joint_probability {J I : Type*} [Fintype J]
    (p : PMF (Option J × I → ℤ)) (t u : J → ℤ) (x y : I → ℤ) :
    p.map (fun z => (smoothAffineSample t z, smoothAffineSample u z)) (x, y) =
      p.map (smoothAffinePairRows t u) (affinePairRowsOfLocations (x, y)) := by
  have he : (p.map (smoothAffinePairRows t u)).map affinePairLocations =
      p.map (fun z => (smoothAffineSample t z, smoothAffineSample u z)) := by
    rw [PMF.map_comp]
    congr 1
    funext z
    exact smoothAffinePairRows_locations t u z
  rw [← he]
  have h := pmf_map_injective_at (p.map (smoothAffinePairRows t u)) affinePairLocations
    affinePairLocations_injective (affinePairRowsOfLocations (x, y))
  simpa only [affinePairLocations_rows] using h

theorem smoothSource_pair_correlation {J I : Type*} [Fintype J] [Fintype I]
    (a S : Option J × I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (t u : J → ℤ) (T U : Finset (I → ℤ)) (e d : (I → ℤ) → ℝ)
    (he : ∀ x ∉ T, e x = 0) (hd : ∀ y ∉ U, d y = 0) :
    (smoothSourceFiniteWeights a S hS hZ).mean
        (fun z => e (smoothAffineSample t z.val) * d (smoothAffineSample u z.val)) =
      ∑ x ∈ T, ∑ y ∈ U,
        ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u)
          (affinePairRowsOfLocations (x, y))).toReal * (e x * d y) := by
  classical
  rw [smoothSourceFiniteWeights_mean a S hS hZ
    (fun z => e (smoothAffineSample t z) * d (smoothAffineSample u z))]
  rw [pmf_pair_supported_real_mean (shiftedSmoothProductPMF a S hS hZ)
    (rectangularWeightIndices a S 1) (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)
    (smoothAffineSample t) (smoothAffineSample u) T U e d he hd]
  simp_rw [affinePair_joint_probability]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def integerVectorResidue {I : Type*} (m : ℕ) (x : I → ℤ) : I → ZMod m :=
  fun i => (x i : ZMod m)

theorem integerVectorResidue_eq_iff {I : Type*} (m : ℕ) (x y : I → ℤ) :
    integerVectorResidue m x = integerVectorResidue m y ↔ ∀ i, (m : ℤ) ∣ y i - x i := by
  simp only [funext_iff, integerVectorResidue, ZMod.intCast_eq_intCast_iff_dvd_sub]

theorem integerVectorResidue_surjective {I : Type*} (m : ℕ) :
    Function.Surjective (integerVectorResidue (I := I) m) := by
  intro r
  choose x hx using fun i => ZMod.intCast_surjective (r i)
  exact ⟨x, funext hx⟩

theorem integerVectorResidue_card (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) [NeZero m] :
    Fintype.card (I → ZMod m) = m ^ Fintype.card I := by simp

def affinePairModulus {J : Type*} [Fintype J] (t u : J → ℤ) : ℕ :=
  (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs

theorem affinePairModulus_pos {J : Type*} [Fintype J] (t u : J → ℤ) (k : J)
    (hne : u k - t k ≠ 0) : 0 < affinePairModulus t u := by
  apply Int.natAbs_pos.mpr
  apply BohrLattice.Primitive.content_ne_zero
  intro h
  exact hne (congrFun h k)

theorem affinePairModulus_residue_iff {J I : Type*} [Fintype J]
    (t u : J → ℤ) (x y : I → ℤ) :
    integerVectorResidue (affinePairModulus t u) x = integerVectorResidue (affinePairModulus t u) y ↔
      ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ y i - x i := by
  rw [integerVectorResidue_eq_iff]
  simp only [affinePairModulus, Int.natAbs_dvd]

theorem affinePairPMF_zero_off_residue {J I : Type*} [Fintype J]
    (p : PMF (Option J × I → ℤ)) (t u : J → ℤ) (x y : I → ℤ)
    (hxy : integerVectorResidue (affinePairModulus t u) x ≠
      integerVectorResidue (affinePairModulus t u) y) :
    p.map (smoothAffinePairRows t u) (affinePairRowsOfLocations (x, y)) = 0 := by
  apply affinePairPMF_zero_off_congruence
  intro h
  apply hxy
  apply (affinePairModulus_residue_iff t u x y).mpr
  simpa only [affinePairRowsOfLocations, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerBox_residue_fiberLaw_weight_eq_count
    {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (q : ℕ) [NeZero q] (v : I → ℤ) :
    (((integerBoxUniformWeights lo hi hlen).fiberLaw
      (fun x => integerVectorResidue q (fun i => (x i).val))).weight
        (integerVectorResidue q v)) =
      (rectangularResidueCount lo hi (fun _ => (q : ℤ)) v : ℝ) /
        integerRectangleVolume lo hi := by
  change (integerBoxUniformWeights lo hi hlen).eventProbability
    (fun x => integerVectorResidue q (fun i => (x i).val) = integerVectorResidue q v) = _
  have heq :
      (fun x : ∀ i, Finset.Ico (lo i) (hi i) =>
        integerVectorResidue q (fun i => (x i).val) = integerVectorResidue q v) =
      (fun x => ∀ i, (x i : ℤ) ≡ v i [ZMOD (q : ℤ)]) := by
    funext x
    exact propext (by simp only [integerVectorResidue_eq_iff, Int.modEq_iff_dvd])
  rw [heq, integerBoxUniformWeights,
    FiniteProbabilityWeights.eventProbability_pi
      (fun i => intervalUniformWeights (lo i) (hi i) (hlen i))
      (fun i x => (x : ℤ) ≡ v i [ZMOD (q : ℤ)])]
  have hprob (i : I) :
      (intervalUniformWeights (lo i) (hi i) (hlen i)).eventProbability
        (fun x => (x : ℤ) ≡ v i [ZMOD (q : ℤ)]) =
      (integerResidueCount (lo i) (hi i) q (v i) : ℝ) /
        ((hi i - lo i : ℤ) : ℝ) := by
    unfold FiniteProbabilityWeights.eventProbability
    rw [intervalUniformWeights_mean,
      @integerInterval_indicator_expect (lo i) (hi i) (hlen i).le
        (fun x : ℤ => x ≡ v i [ZMOD (q : ℤ)])
        (fun _ => Classical.propDecidable _)]
    congr 2
    apply congrArg Finset.card
    ext x
    simp
  simp_rw [hprob]
  simp only [Finset.prod_div_distrib, rectangularResidueCount, Nat.cast_prod,
    integerRectangleVolume]

theorem integerBox_residue_fiberLaw_relative_error
    {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (q : ℕ) [NeZero q]
    (r : I → ZMod q)
    (hsmall : (∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ)) ≤ 1 / 2) :
    |(q : ℝ) ^ Fintype.card I *
      (((integerBoxUniformWeights lo hi hlen).fiberLaw
        (fun x => integerVectorResidue q (fun i => (x i).val))).weight r) - 1| ≤
      2 * ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ) := by
  obtain ⟨v, rfl⟩ := integerVectorResidue_surjective q r
  rw [integerBox_residue_fiberLaw_weight_eq_count]
  have hV : 0 < integerRectangleVolume lo hi := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast sub_pos.mpr (hlen i)
  have hbound := rectangularResidueCount_relative_error lo hi (fun _ => (q : ℤ)) v
    hlen (fun _ => by exact_mod_cast NeZero.pos q) (by simpa using hsmall)
  simp only [Int.cast_natCast, Finset.prod_const, Finset.card_univ] at hbound
  calc
    _ = |((q : ℝ) ^ Fintype.card I *
        (rectangularResidueCount lo hi (fun _ => (q : ℤ)) v : ℝ) -
          integerRectangleVolume lo hi) / integerRectangleVolume lo hi| := by
      congr 1
      field_simp
    _ = |(q : ℝ) ^ Fintype.card I *
        (rectangularResidueCount lo hi (fun _ => (q : ℤ)) v : ℝ) -
          integerRectangleVolume lo hi| / integerRectangleVolume lo hi := by
      rw [abs_div, abs_of_pos hV]
    _ ≤ _ := (div_le_iff₀ hV).mpr hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem affineInterval_normalized_cap (D : ℕ) (a lo hi x : ℤ) {L C : ℝ}
    (hL : 0 < L) (hx : x ∈ Finset.Ico lo hi)
    (hlow : |((a + (D : ℤ) * lo : ℤ) : ℝ) / L| ≤ C)
    (hhigh : |((a + (D : ℤ) * hi : ℤ) : ℝ) / L| ≤ C) :
    |((a + (D : ℤ) * x : ℤ) : ℝ) / L| ≤ C := by
  have hx' := Finset.mem_Ico.mp hx
  have hleft : ((a + (D : ℤ) * lo : ℤ) : ℝ) ≤ ((a + (D : ℤ) * x : ℤ) : ℝ) := by
    exact_mod_cast add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx'.1 (Int.natCast_nonneg D))
  have hright : ((a + (D : ℤ) * x : ℤ) : ℝ) ≤ ((a + (D : ℤ) * hi : ℤ) : ℝ) := by
    exact_mod_cast add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx'.2.le (Int.natCast_nonneg D))
  exact abs_le.mpr ⟨(abs_le.mp hlow).1.trans (div_le_div_of_nonneg_right hleft hL.le),
    (div_le_div_of_nonneg_right hright hL.le).trans (abs_le.mp hhigh).2⟩

theorem normalized_pair_mesh_bound (x y : ℤ) {L H C δ : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hx : |(x : ℝ) / L| ≤ C) (hy : |(y : ℝ) / L| ≤ C)
    (hmesh : 2 * C * L ^ 2 / H ≤ δ) : ((y - x).natAbs : ℝ) * L / H ≤ δ := by
  have hx' : |(x : ℝ)| ≤ C * L := (div_le_iff₀ hL).mp (by simpa only [abs_div, abs_of_pos hL] using hx)
  have hy' : |(y : ℝ)| ≤ C * L := (div_le_iff₀ hL).mp (by simpa only [abs_div, abs_of_pos hL] using hy)
  have hd : ((y - x).natAbs : ℝ) ≤ 2 * C * L := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith)
  apply le_trans _ hmesh
  apply (div_le_div_iff_of_pos_right hH).mpr
  nlinarith [mul_le_mul_of_nonneg_right hd hL.le]

theorem retained_affine_pair_geometry {J : Type*} [Fintype J]
    (D Q r : ℕ) (a x y : J → ℤ) {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hgap : κ * L ≤ (D : ℝ) * (r + 1 : ℕ))
    (hgood : ¬ affineParameterBadPair D Q r a x y) :
    affinePairModulus (fun j => a j + (D : ℤ) * x j) (fun j => a j + (D : ℤ) * y j) ≤ Q ∧
      ∃ k : J, (a k + (D : ℤ) * y k) - (a k + (D : ℤ) * x k) ≠ 0 ∧
        κ ≤ |(((a k + (D : ℤ) * y k) - (a k + (D : ℤ) * x k) : ℤ) : ℝ) / L| := by
  constructor
  · exact le_of_not_gt (fun h => hgood (Or.inl h))
  · have hnear : ¬ ∀ j, |y j - x j| ≤ (r : ℤ) := fun h => hgood (Or.inr h)
    push Not at hnear
    obtain ⟨k, hk⟩ := hnear
    have hr : ((r + 1 : ℕ) : ℝ) ≤ |((y k - x k : ℤ) : ℝ)| := by
      have h : (r + 1 : ℕ) ≤ |y k - x k| := by omega
      exact_mod_cast h
    have heq : (((a k + (D : ℤ) * y k) - (a k + (D : ℤ) * x k) : ℤ) : ℝ) =
        (D : ℝ) * ((y k - x k : ℤ) : ℝ) := by push_cast; ring
    have hbound : κ ≤ |(((a k + (D : ℤ) * y k) - (a k + (D : ℤ) * x k) : ℤ) : ℝ) / L| := by
      rw [heq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg D), abs_of_pos hL]
      apply (le_div_iff₀ hL).mpr
      exact hgap.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg D))
    refine ⟨k, ?_, hbound⟩
    intro hz
    rw [hz, Int.cast_zero, zero_div, abs_zero] at hbound
    linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integer_box_residue_probability {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (m : ℕ) (hm : 0 < m) (r : I → ZMod m) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
      (fun x => integerVectorResidue m (fun i => (x i).val) = r) ≤
      ∏ i, (1 / (m : ℝ) + 1 / ((hi i - lo i : ℤ) : ℝ)) := by
  obtain ⟨v, hv⟩ := integerVectorResidue_surjective m r
  have heq : (fun x : ∀ i, Finset.Ico (lo i) (hi i) =>
      integerVectorResidue m (fun i => (x i).val) = r) =
      (fun x => ∀ i, (m : ℤ) ∣ (x i).val - v i) := by
    funext x
    apply propext
    rw [← hv, eq_comm, integerVectorResidue_eq_iff]
  rw [heq]
  exact integer_box_divisor_probability lo hi hlen (m : ℤ) (by exact_mod_cast hm) v

theorem integer_box_residue_probability_of_lengths {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (m : ℕ) (hm : 0 < m)
    (hwidth : ∀ i, (m : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) (r : I → ZMod m) :
    (integerBoxUniformWeights lo hi hlen).eventProbability
      (fun x => integerVectorResidue m (fun i => (x i).val) = r) ≤
      (2 : ℝ) ^ Fintype.card I / (m : ℝ) ^ Fintype.card I := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply (integer_box_residue_probability lo hi hlen m hm r).trans
  calc
    _ ≤ ∏ _i : I, 2 / (m : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (one_div_nonneg.mpr hmR.le)
          (one_div_nonneg.mpr (hmR.le.trans (hwidth i)))
      · intro i _
        have h := one_div_le_one_div_of_le hmR (hwidth i)
        calc
          _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add le_rfl h
          _ = _ := by ring
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, div_pow]

theorem uniform_interval_box_residue_bound {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i)
    [Nonempty (Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)))]
    (m : ℕ) (hm : 0 < m) (hwidth : ∀ i, (m : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ))
    (r : I → ZMod m) :
    (FiniteProbabilityWeights.uniform (Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)))).eventProbability
      (fun x => integerVectorResidue m x.val = r) ≤
      (2 : ℝ) ^ Fintype.card I / (m : ℝ) ^ Fintype.card I := by
  classical
  have h := integer_box_residue_probability_of_lengths lo hi hlen m hm hwidth r
  unfold FiniteProbabilityWeights.eventProbability at h ⊢
  rw [FiniteProbabilityWeights.uniform_mean]
  rw [integerBoxUniformWeights_mean] at h
  apply le_of_eq_of_le ?_ h
  apply Fintype.expect_equiv (finiteBoxPointsEquiv (fun i => Finset.Ico (lo i) (hi i))).symm
  intro x
  split_ifs <;> first | rfl | contradiction

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RationalPolynomialForecastBoxError
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def tupleResidueReduction {A : Type*} {q N : ℕ} (hq : q ∣ N) :
    (A → ZMod N) →+ (A → ZMod q) where
  toFun x a := ZMod.castHom hq (ZMod q) (x a)
  map_zero' := by ext a; simp
  map_add' := by
    intro x y
    ext a
    exact map_add (ZMod.castHom hq (ZMod q)) (x a) (y a)

theorem tupleResidueReduction_surjective {A : Type*} {q N : ℕ} (hq : q ∣ N) :
    Function.Surjective (tupleResidueReduction (A := A) hq) := by
  intro y
  choose x hx using fun a => ZMod.castHom_surjective hq (y a)
  exact ⟨x, funext hx⟩

theorem uniform_residue_reduction_complexMean {A : Type*} [Fintype A] [DecidableEq A]
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N) (f : (A → ZMod q) → ℂ) :
    (𝔼 x : A → ZMod N, f (tupleResidueReduction hq x)) = 𝔼 y : A → ZMod q, f y := by
  have hlaw : (FiniteProbabilityWeights.uniform (A → ZMod N)).fiberLaw (tupleResidueReduction hq) =
      FiniteProbabilityWeights.uniform (A → ZMod q) := by
    apply FiniteProbabilityWeights.eq_of_weight_eq
    intro y
    have hh := uniform_mean_surjective_hom_fiber (tupleResidueReduction hq)
      (tupleResidueReduction_surjective hq) y
    change _ = (Fintype.card (A → ZMod q) : ℝ)⁻¹
    convert hh using 1
    unfold FiniteProbabilityWeights.fiberLaw FiniteProbabilityWeights.fiberMean
    congr 1
  have h := (FiniteProbabilityWeights.uniform (A → ZMod N)).fiberLaw_complexMean
    (tupleResidueReduction hq) f
  rw [hlaw] at h
  simpa only [FiniteProbabilityWeights.uniform_complexMean] using h.symm

noncomputable def integerLongPolynomialOutput {A I J : Type*} (poly : J → MvPolynomial (A ⊕ I) ℤ)
    (inactive : I → ℤ) (N : ℕ) (t : A → ZMod N) : J → ℤ :=
  fun j => MvPolynomial.eval (Sum.elim (fun a => ((t a).val : ℤ)) inactive) (poly j)

theorem integerLongPolynomialOutput_reduce {A I J : Type*}
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactive : I → ℤ)
    {q N : ℕ} [NeZero N] (hq : q ∣ N) (t : A → ZMod N) :
    (fun j => (integerLongPolynomialOutput poly inactive N t j : ZMod q)) =
      fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim (tupleResidueReduction hq t) (fun i => (inactive i : ZMod q))) (poly j) := by
  funext j
  rw [integerLongPolynomialOutput, integerPolynomial_eval_residue]
  congr 1
  funext v
  cases v with
  | inl a =>
    change (((t a).val : ℤ) : ZMod q) = ZMod.castHom hq (ZMod q) (t a)
    have h := congrArg (ZMod.castHom hq (ZMod q)) (ZMod.natCast_zmod_val (t a))
    simpa only [map_natCast, Int.cast_natCast] using h
  | inr i => rfl

theorem rationalPolynomialForecast_marginal {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactive : I → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N) (test : (J → ZMod q) → ℂ) :
    (𝔼 b : J → ZMod N,
      (rationalOutputDensity (FiniteProbabilityWeights.uniform (A → ZMod N))
        (integerLongPolynomialOutput poly inactive N) N b : ℂ) *
        test (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      𝔼 t : A → ZMod q, test (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim t (fun i => (inactive i : ZMod q))) (poly j)) := by
  rw [rationalOutputDensity_divisor_test _ _ hq, FiniteProbabilityWeights.uniform_complexMean]
  simp_rw [integerLongPolynomialOutput_reduce poly inactive hq]
  exact uniform_residue_reduction_complexMean (A := A) (q := q) (N := N) hq
    (fun t => test (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim t (fun i => (inactive i : ZMod q))) (poly j)))

theorem rationalInactivePolynomialForecast_marginal
    {Ω A I J Z : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] [Fintype Z]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactiveCoord : Ω → I → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑ z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive
        (fun _ => FiniteProbabilityWeights.uniform (A → ZMod N)) gridPoint
        (fun i => integerLongPolynomialOutput poly (inactiveCoord i) N)
        N gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => 𝔼 t : A → ZMod q,
        test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j))) := by
  rw [rationalInactiveForecast_divisor_test _ _ _ _ hq hV]
  congr 1
  funext i
  rw [FiniteProbabilityWeights.uniform_complexMean]
  simp_rw [integerLongPolynomialOutput_reduce poly (inactiveCoord i) hq]
  exact uniform_residue_reduction_complexMean (A := A) (q := q) (N := N) hq
    (fun t => test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j)))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

private theorem norm_complexMean_sub_uniform_of_relative_error
    {X : Type*} [Fintype X] [Nonempty X] (p : FiniteProbabilityWeights X)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {E : ℝ}
    (hweight : ∀ x, |(Fintype.card X : ℝ) * p.weight x - 1| ≤ E) :
    ‖p.complexMean f - (𝔼 x, f x)‖ ≤ E := by
  rw [← FiniteProbabilityWeights.uniform_complexMean]
  apply (FiniteProbabilityWeights.norm_complexMean_sub_le_weight_l1
    p (FiniteProbabilityWeights.uniform X) f hf).trans
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  calc
    (∑ x, |p.weight x - (FiniteProbabilityWeights.uniform X).weight x|) ≤
        ∑ _x : X, E / (Fintype.card X : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      change |p.weight x - (Fintype.card X : ℝ)⁻¹| ≤ _
      have he : p.weight x - (Fintype.card X : ℝ)⁻¹ =
          ((Fintype.card X : ℝ) * p.weight x - 1) / Fintype.card X := by
        field_simp
      rw [he, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (hweight x) hc.le
    _ = E := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ E hc.ne'

theorem integerBox_residue_test_error {A : Type*} [Fintype A] [DecidableEq A]
    (lo hi : A → ℤ) (hlen : ∀ a, lo a < hi a)
    (q : ℕ) [NeZero q] (test : (A → ZMod q) → ℂ) (htest : ∀ r, ‖test r‖ ≤ 1)
    (hsmall : (∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ)) ≤ 1 / 2) :
    ‖(integerBoxUniformWeights lo hi hlen).complexMean
      (fun x => test (integerVectorResidue q (fun a => (x a).val))) -
        (𝔼 r : A → ZMod q, test r)‖ ≤
      2 * ∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ) := by
  rw [← FiniteProbabilityWeights.fiberLaw_complexMean]
  apply norm_complexMean_sub_uniform_of_relative_error _ test htest
  intro r
  simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using
    integerBox_residue_fiberLaw_relative_error lo hi hlen q r hsmall

theorem rationalPolynomialForecast_box_error
    {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (lo hi : A → ℤ) (hlen : ∀ a, lo a < hi a)
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactive : I → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    (test : (J → ZMod q) → ℂ) (htest : ∀ r, ‖test r‖ ≤ 1)
    (hsmall : (∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ)) ≤ 1 / 2) :
    ‖(integerBoxUniformWeights lo hi hlen).complexMean
      (fun x => test (fun j => (MvPolynomial.eval
        (Sum.elim (fun a => (x a).val) inactive) (poly j) : ZMod q))) -
      (𝔼 b : J → ZMod N,
        (rationalOutputDensity (FiniteProbabilityWeights.uniform (A → ZMod N))
          (integerLongPolynomialOutput poly inactive N) N b : ℂ) *
            test (fun j => ZMod.castHom hq (ZMod q) (b j)))‖ ≤
      2 * ∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ) := by
  rw [rationalPolynomialForecast_marginal poly inactive hq test]
  have he (x : ∀ a, Finset.Ico (lo a) (hi a)) :
      (fun j => (MvPolynomial.eval (Sum.elim (fun a => (x a).val) inactive)
        (poly j) : ZMod q)) =
      fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim (integerVectorResidue q (fun a => (x a).val))
          (fun i => (inactive i : ZMod q))) (poly j) := by
    funext j
    rw [integerPolynomial_eval_residue]
    congr 1
    funext v
    cases v <;> rfl
  simp_rw [he]
  exact integerBox_residue_test_error lo hi hlen q
    (fun r => test (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim r (fun i => (inactive i : ZMod q))) (poly j))) (fun _ => htest _) hsmall

theorem rationalInactivePolynomialForecast_box_error
    {Ω A I J Z : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] [Fintype Z]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (lo hi : A → ℤ) (hlen : ∀ a, lo a < hi a)
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactiveCoord : Ω → I → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : Z → (J → ZMod q) → ℂ) (htest : ∀ z r, ‖test z r‖ ≤ 1)
    (hsmall : (∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ)) ≤ 1 / 2) :
    ‖inactive.complexMean (fun i => (integerBoxUniformWeights lo hi hlen).complexMean
      (fun x => test (gridPoint i) (fun j => (MvPolynomial.eval
        (Sum.elim (fun a => (x a).val) (inactiveCoord i)) (poly j) : ZMod q)))) -
      (∑ z, 𝔼 b : J → ZMod N,
        ((rationalInactiveForecast inactive
          (fun _ => FiniteProbabilityWeights.uniform (A → ZMod N)) gridPoint
          (fun i => integerLongPolynomialOutput poly (inactiveCoord i) N)
          N gridVolume z b / gridVolume : ℝ) : ℂ) *
            test z (fun j => ZMod.castHom hq (ZMod q) (b j)))‖ ≤
      2 * ∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ) := by
  rw [rationalInactiveForecast_divisor_test _ _ _ _ hq hV]
  apply (inactive.norm_complexMean_sub_le _ _ (fun _ =>
    2 * ∑ a, (q : ℝ) / ((hi a - lo a : ℤ) : ℝ)) ?_).trans_eq
      (inactive.mean_const _)
  intro i _
  rw [← rationalOutputDensity_divisor_test
    (FiniteProbabilityWeights.uniform (A → ZMod N))
    (integerLongPolynomialOutput poly (inactiveCoord i) N) hq (test (gridPoint i))]
  exact rationalPolynomialForecast_box_error lo hi hlen poly (inactiveCoord i) hq
    (test (gridPoint i)) (htest _) hsmall

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalForecastCoefficientPeriod
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_character_order_reduction {J : Type*} [Fintype J]
    (N : ℕ) [NeZero N] (χ : AddChar (J → ZMod N) ℂ) :
    ∃ (hq : orderOf χ ∣ N) (ψ : AddChar (J → ZMod (orderOf χ)) ℂ),
      characterPullback (zmodPiReduction hq) ψ = χ := by
  have hann (x : J → ZMod N) : N • x = 0 := by
    ext j
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have hq := finiteCharacter_order_dvd_of_annihilation N hann χ
  obtain ⟨ψ, hψ, _⟩ := exists_zmodPiReduction_character hq χ (pow_orderOf_eq_one χ)
  exact ⟨hq, ψ, hψ⟩

theorem character_integerTuple_congr_order {J : Type*} [Fintype J]
    (N : ℕ) [NeZero N] (χ : AddChar (J → ZMod N) ℂ) (x y : J → ℤ)
    (hxy : ∀ j, (x j : ZMod (orderOf χ)) = (y j : ZMod (orderOf χ))) :
    χ (fun j => (x j : ZMod N)) = χ (fun j => (y j : ZMod N)) := by
  obtain ⟨hq, ψ, hψ⟩ := exists_character_order_reduction N χ
  rw [← hψ]
  change ψ (fun j => ZMod.castHom hq (ZMod (orderOf χ)) (x j : ZMod N)) =
    ψ (fun j => ZMod.castHom hq (ZMod (orderOf χ)) (y j : ZMod N))
  simp only [map_intCast]
  congr 1
  exact funext hxy

theorem integerLongPolynomial_characteristic_inactive_congr
    {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) (v w : I → ℤ)
    (hvw : ∀ i, (v i : ZMod (orderOf χ)) = (w i : ZMod (orderOf χ))) :
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly v N t j : ZMod N)) χ =
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly w N t j : ZMod N)) χ := by
  unfold finiteImageCharacteristic
  congr 1
  funext t
  apply character_integerTuple_congr_order
  intro j
  apply integerPolynomial_eval_congr
  funext a
  cases a with
  | inl a => rfl
  | inr i => exact hvw i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RationalForecastResidueMass
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

local instance characterOrderNeZero (N : ℕ) [NeZero N]
    (χ : AddChar (J → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

omit [Fintype I] [DecidableEq I] in

theorem integerLongPolynomial_characteristic_residue_representative
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) (v : I → ℤ) :
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly v N t j : ZMod N)) χ =
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly
        (fun i => (((v i : ZMod (orderOf χ)).val : ℕ) : ℤ)) N t j : ZMod N)) χ := by
  apply integerLongPolynomial_characteristic_inactive_congr
  intro i
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem integerLongPolynomial_characteristic_inactive_split
    {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (v : Ω → I → ℤ) (poly : J → MvPolynomial (A ⊕ I) ℤ)
    (N : ℕ) [NeZero N] (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) (z : Z) :
    inactive.complexMean (fun i => if gridPoint i = z then
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly (v i) N t j : ZMod N)) χ else 0) =
    ∑ r : I → ZMod (orderOf χ),
      (inactive.fiberMean (fun i j => (v i j : ZMod (orderOf χ))) r
        (fun i => if gridPoint i = z then 1 else 0) : ℂ) *
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly
          (fun i => ((r i).val : ℤ)) N t j : ZMod N)) χ := by
  let : NeZero (orderOf χ) := ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩
  have h := inactive.complexMean_fiber_factor
    (fun i j => (v i j : ZMod (orderOf χ)))
    (fun i => if gridPoint i = z then 1 else 0)
    (fun r => finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly
        (fun i => ((r i).val : ℤ)) N t j : ZMod N)) χ)
  rw [← h]
  congr 1
  funext i
  by_cases hi : gridPoint i = z
  · simp only [hi, ite_true, Complex.ofReal_one, one_mul]
    exact integerLongPolynomial_characteristic_residue_representative poly N p χ (v i)
  · simp only [hi, ite_false, Complex.ofReal_zero, zero_mul]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem inactiveResidueCoefficient_mass_le
    {Ω Z R : Type*} [Fintype Ω] [Fintype R]
    (p : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z) (residue : Ω → R)
    (a : R → ℂ) (ha : ∀ r, ‖a r‖ ≤ 1) (z : Z) :
    (∑ r, ‖(p.fiberMean residue r (fun i => if gridPoint i = z then 1 else 0) : ℂ) * a r‖) ≤
      p.fiberMean gridPoint z (fun _ => 1) := by
  have hnonneg (r : R) :
      0 ≤ p.fiberMean residue r (fun i => if gridPoint i = z then 1 else 0) :=
    p.fiberMean_nonneg residue r _ (fun _ => by split_ifs <;> norm_num)
  calc
    _ ≤ ∑ r, p.fiberMean residue r (fun i => if gridPoint i = z then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg r)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha r) (hnonneg r)
    _ = _ := p.sum_fiberMean residue _

theorem rationalInactiveResidueCoefficient_mass_le
    {Ω A I J Z : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z) (v : Ω → I → ℤ)
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (N q : ℕ) [NeZero N] [NeZero q]
    (p : FiniteProbabilityWeights (A → ZMod N)) (χ : AddChar (J → ZMod N) ℂ) (z : Z) :
    (∑ r : I → ZMod q,
      ‖(inactive.fiberMean (fun i j => (v i j : ZMod q)) r
        (fun i => if gridPoint i = z then 1 else 0) : ℂ) *
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly (fun i => ((r i).val : ℤ)) N t j : ZMod N)) χ‖)
      ≤ inactive.fiberMean gridPoint z (fun _ => 1) := by
  apply inactiveResidueCoefficient_mass_le
  intro r
  exact finiteImageCharacteristic_norm_le_one p _ χ

theorem rationalForecast_order_residue_term_count
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (N : ℕ) [NeZero N] (T : ℕ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T),
      (orderOf χ) ^ Fintype.card I) ≤ T ^ (Fintype.card J + Fintype.card I + 1) := by
  let S := Finset.univ.filter (fun χ : AddChar (J → ZMod N) ℂ => orderOf χ ≤ T)
  have hcount : S.card ≤ T ^ (Fintype.card J + 1) :=
    finiteCharacter_boundedOrder_card_le (integerResidueTuple N)
      (integerResidueTuple_surjective N) T
  calc
    _ ≤ ∑ _χ ∈ S, T ^ Fintype.card I := by
      apply Finset.sum_le_sum
      intro χ hχ
      exact Nat.pow_le_pow_left (Finset.mem_filter.mp hχ).2 _
    _ = S.card * T ^ Fintype.card I := by simp
    _ ≤ T ^ (Fintype.card J + 1) * T ^ Fintype.card I :=
      Nat.mul_le_mul_right _ hcount
    _ = _ := by rw [← pow_add]; congr 1; omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastModularCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

theorem forecastJointGridPrefactor_le_exp (dout dj dc d : ℕ)
    (hdout : dout ≤ d) (hdj : dj ≤ d) (hdc : dc ≤ d)
    {P E T D L C K : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hT : 1 ≤ T) (hTexp : T ≤ Real.exp (P + E + 5))
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hDexp : D ≤ Real.exp P) (hLexp : L ≤ Real.exp P)
    (hCexp : C ≤ Real.exp P) (hKexp : K ≤ Real.exp P) :
    (T ^ (dout + 1) * (2 * 8 ^ dj * (L + C * K)) +
      (D / T) * (8 ^ dj * L)) * 6 ^ dc ≤
      Real.exp (((d : ℝ) + 1) * (P + E + 5) + 6 * d + 2 * P + 4) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h6 : (6 : ℝ) ≤ Real.exp 3 := (by norm_num : (6 : ℝ) ≤ 8).trans h8
  have hR : 0 ≤ P + E + 5 := by linarith
  have hdoutR : (dout : ℝ) ≤ d := by exact_mod_cast hdout
  have hdjR : (dj : ℝ) ≤ d := by exact_mod_cast hdj
  have hdcR : (dc : ℝ) ≤ d := by exact_mod_cast hdc
  have hTp : T ^ (dout + 1) ≤ Real.exp (((d : ℝ) + 1) * (P + E + 5)) := by
    calc
      _ ≤ (Real.exp (P + E + 5)) ^ (dout + 1) :=
        pow_le_pow_left₀ (by linarith) hTexp _
      _ = Real.exp (((dout : ℝ) + 1) * (P + E + 5)) := by
        rw [← Real.exp_nat_mul]
        simp
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hR)
  have hjp : (8 : ℝ) ^ dj ≤ Real.exp (3 * (d : ℝ)) := by
    calc
      _ ≤ (Real.exp 3) ^ dj := pow_le_pow_left₀ (by norm_num) h8 _
      _ = Real.exp ((dj : ℝ) * 3) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hcp : (6 : ℝ) ^ dc ≤ Real.exp (3 * (d : ℝ)) := by
    calc
      _ ≤ (Real.exp 3) ^ dc := pow_le_pow_left₀ (by norm_num) h6 _
      _ = Real.exp ((dc : ℝ) * 3) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsum : L + C * K ≤ Real.exp (2 * P + 1) := by
    have hCK : C * K ≤ Real.exp (2 * P) := by
      calc
        _ ≤ Real.exp P * Real.exp P := mul_le_mul hCexp hKexp hK (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hL2 := hLexp.trans (Real.exp_le_exp.mpr (show P ≤ 2 * P by linarith))
    calc
      _ ≤ 2 * Real.exp (2 * P) := by linarith
      _ ≤ Real.exp 1 * Real.exp (2 * P) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hDT : D / T ≤ Real.exp P :=
    (div_le_self hD hT).trans hDexp
  let H := ((d : ℝ) + 1) * (P + E + 5) + 6 * d + 2 * P + 2
  have hfirst : T ^ (dout + 1) * (2 * 8 ^ dj * (L + C * K)) * 6 ^ dc ≤
      Real.exp H := by
    calc
      _ ≤ Real.exp (((d : ℝ) + 1) * (P + E + 5)) *
          (Real.exp 1 * Real.exp (3 * d) * Real.exp (2 * P + 1)) * Real.exp (3 * d) := by
        gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; dsimp [H]; ring
  have hsecond : (D / T) * (8 ^ dj * L) * 6 ^ dc ≤ Real.exp H := by
    calc
      _ ≤ Real.exp P * (Real.exp (3 * d) * Real.exp P) * Real.exp (3 * d) := by
        gcongr
      _ = Real.exp (6 * (d : ℝ) + 2 * P) := by
        simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hp : 0 ≤ ((d : ℝ) + 1) * (P + E + 5) := mul_nonneg (by positivity) hR
        dsimp [H]
        linarith)
  rw [add_mul]
  calc
    _ ≤ 2 * Real.exp H := by linarith
    _ ≤ Real.exp 1 * Real.exp H := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = Real.exp (H + 1) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [H]; linarith)

end Erdos3

end

section

namespace Erdos3

theorem exists_rationalForecast_order_cutoff {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ Real.exp (P + E + 2) ∧
      ∀ C : ℝ, C ≤ Real.exp P → C / T ≤ Real.exp (-E) := by
  let T := ⌈Real.exp (P + E)⌉₊
  have hlow : Real.exp (P + E) ≤ (T : ℝ) := Nat.le_ceil _
  have hT : 0 < T := by exact_mod_cast (Real.exp_pos (P + E)).trans_le hlow
  have hupp : (T : ℝ) ≤ Real.exp (P + E) + 1 := (Nat.ceil_lt_add_one
    (Real.exp_nonneg (P + E))).le
  have hbase : 1 ≤ Real.exp (P + E) := Real.one_le_exp (by linarith)
  have hexp2 : 2 ≤ Real.exp (2 : ℝ) := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  refine ⟨T, hT, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (P + E) + 1 := hupp
      _ ≤ Real.exp (P + E) * Real.exp 2 := by nlinarith
      _ = _ := (Real.exp_add _ _).symm
  · intro C hC
    apply (div_le_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T)).mpr
    calc
      _ ≤ Real.exp P := hC
      _ = Real.exp (-E) * Real.exp (P + E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg _)

theorem rationalForecast_cutoff_power_bound {P E : ℝ} {T : ℕ}
    (hT : (T : ℝ) ≤ Real.exp (P + E + 2)) (d : ℕ) :
    (T : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (P + E + 2)) := by
  calc
    _ ≤ (Real.exp (P + E + 2)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg T) hT d
    _ = _ := by rw [← Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

theorem exists_forecast_approximation_parameters (d : ℕ)
    {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    ∃ (T : ℕ) (ε : ℝ),
      0 < T ∧ (T : ℝ) ≤ Real.exp (P + E + 3) ∧
      0 < ε ∧ ε ≤ 1 ∧
      ε⁻¹ ≤ Real.exp (E + 1 + d * (P + E + 3)) ∧
      ∀ C : ℝ, C ≤ Real.exp P →
        C / T + (T : ℝ) ^ d * ε ≤ Real.exp (-E) := by
  obtain ⟨T, hT, hTbound, htail⟩ := exists_rationalForecast_order_cutoff hP
    (show 0 ≤ E + 1 by linarith)
  have hTbound' : (T : ℝ) ≤ Real.exp (P + E + 3) := by
    convert hTbound using 1
    congr 1
    ring
  let Q := E + 1 + d * (P + E + 3)
  let ε := Real.exp (-Q)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ)
  have hεinv : ε⁻¹ ≤ Real.exp Q := by
    dsimp only [ε]
    rw [← Real.exp_neg, neg_neg]
  have hcount : (T : ℝ) ^ d * ε ≤ Real.exp (-(E + 1)) := by
    calc
      _ ≤ (Real.exp (P + E + 3)) ^ d * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hTbound' d) hε.le
      _ = Real.exp (-(E + 1)) := by
        rw [← Real.exp_nat_mul]
        dsimp only [ε, Q]
        rw [← Real.exp_add]
        congr 1
        ring
  refine ⟨T, ε, hT, hTbound', hε, hε1, hεinv, ?_⟩
  intro C hC
  calc
    _ ≤ Real.exp (-(E + 1)) + Real.exp (-(E + 1)) := add_le_add (htail C hC) hcount
    _ = 2 * Real.exp (-(E + 1)) := (two_mul _).symm
    _ ≤ Real.exp 1 * Real.exp (-(E + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (Real.exp_nonneg _)
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

theorem exists_forecast_weighted_approximation_parameters (d : ℕ)
    {Psm Pin Pdec E : ℝ} (hPsm : 0 ≤ Psm) (hPin : 0 ≤ Pin)
    (hPdec : 0 ≤ Pdec) (hE : 0 ≤ E) :
    ∃ (T : ℕ) (ε : ℝ),
      0 < T ∧ (T : ℝ) ≤ Real.exp (Pin + Pdec + (E + Psm) + 3) ∧
      0 < ε ∧ ε ≤ 1 ∧
      ε⁻¹ ≤ Real.exp (E + Psm + 1 + d * (Pin + Pdec + (E + Psm) + 3)) ∧
      ∀ H I C : ℝ, 0 ≤ H → 0 ≤ C → H ≤ Real.exp Psm → I ≤ Real.exp Pin →
        C ≤ Real.exp Pdec →
        H * (I * (C / T) + (T : ℝ) ^ d * ε) ≤ Real.exp (-E) := by
  obtain ⟨T, ε, hT, hTbound, hε, hε1, hεinv, herr⟩ :=
    exists_forecast_approximation_parameters d (add_nonneg hPin hPdec) (add_nonneg hE hPsm)
  refine ⟨T, ε, hT, hTbound, hε, hε1, hεinv, ?_⟩
  intro H I C hH hC hHcap hIcap hCcap
  have hIC : I * C ≤ Real.exp (Pin + Pdec) := by
    rw [Real.exp_add]
    exact mul_le_mul hIcap hCcap hC (Real.exp_nonneg _)
  have herror := herr (I * C) hIC
  rw [mul_div_assoc] at herror
  calc
    _ ≤ H * Real.exp (-(E + Psm)) := mul_le_mul_of_nonneg_left herror hH
    _ ≤ Real.exp Psm * Real.exp (-(E + Psm)) :=
      mul_le_mul_of_nonneg_right hHcap (Real.exp_nonneg _)
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

noncomputable def forecastJointGridCutoff (P E : ℝ) : ℕ :=
  ⌈Real.exp (P + E + 4)⌉₊

theorem forecastJointGridCutoff_lower (P E : ℝ) :
    Real.exp (P + E + 4) ≤ (forecastJointGridCutoff P E : ℝ) := Nat.le_ceil _

theorem forecastJointGridCutoff_pos_unconditional (P E : ℝ) : 0 < forecastJointGridCutoff P E := by
  exact_mod_cast (Real.exp_pos (P + E + 4)).trans_le (forecastJointGridCutoff_lower P E)

theorem forecastJointGridCutoff_one_le (P E : ℝ) : 1 ≤ forecastJointGridCutoff P E :=
  forecastJointGridCutoff_pos_unconditional P E

theorem forecastJointGridCutoff_pos {P E : ℝ} (_hP : 0 ≤ P) (_hE : 0 ≤ E) :
    0 < forecastJointGridCutoff P E := forecastJointGridCutoff_pos_unconditional P E

theorem forecastJointGridCutoff_le_exp {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    (forecastJointGridCutoff P E : ℝ) ≤ Real.exp (P + E + 5) := by
  calc
    _ ≤ Real.exp (P + E + 4) + 1 := (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
    _ = 1 + Real.exp (P + E + 4) := add_comm _ _
    _ ≤ Real.exp ((P + E + 4) + 1) :=
      one_add_le_exp_succ (by linarith) le_rfl
    _ = _ := by congr 1; ring

theorem forecastJointGridCutoff_div_bound {P E D : ℝ} (hD : D ≤ Real.exp P) :
    D / forecastJointGridCutoff P E ≤ Real.exp (-(E + 4)) := by
  have hpos : (0 : ℝ) < forecastJointGridCutoff P E := by
    exact_mod_cast forecastJointGridCutoff_pos_unconditional P E
  apply (div_le_iff₀ hpos).mpr
  calc
    D ≤ Real.exp P := hD
    _ = Real.exp (-(E + 4)) * Real.exp (P + E + 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (forecastJointGridCutoff_lower P E) (Real.exp_nonneg _)

theorem forecastJointGridCutoff_tail_le {P E D : ℝ} (_hP : 0 ≤ P) (_hE : 0 ≤ E)
    (hD : D ≤ Real.exp P) :
    D / forecastJointGridCutoff P E ≤ Real.exp (-(E + 4)) :=
  forecastJointGridCutoff_div_bound hD

end Erdos3

end

section

namespace Erdos3

theorem exists_forecast_mesh_floor {P V E : ℝ}
    (hP : 0 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    ∃ Lmin : ℕ, 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (P + V + E + 2) ∧
      ∀ {K : ℝ} {q S : ℕ}, 0 ≤ K → K ≤ Real.exp P →
        (q : ℝ) ≤ Real.exp V → Lmin ≤ S →
        K * ((q : ℝ) / S) ≤ Real.exp (-E) := by
  obtain ⟨Lmin, hL, hbound, herror⟩ :=
    exists_rationalForecast_order_cutoff (add_nonneg hP hV) hE
  refine ⟨Lmin, hL, hbound, ?_⟩
  intro K q S hK hKP hq hS
  have hKq : K * (q : ℝ) ≤ Real.exp (P + V) := by
    rw [Real.exp_add]
    exact mul_le_mul hKP hq (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hsmall := herror (K * q) hKq
  have hLr : (0 : ℝ) < Lmin := by exact_mod_cast hL
  have hSr : (Lmin : ℝ) ≤ S := by exact_mod_cast hS
  calc
    _ = (K * q) / S := (mul_div_assoc _ _ _).symm
    _ ≤ (K * q) / Lmin := div_le_div_of_nonneg_left (by positivity) hLr hSr
    _ ≤ _ := hsmall

theorem exists_active_residue_mesh_floor {D V E : ℝ}
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    ∃ Lmin : ℕ, 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (D + V + E + 4) ∧
      ∀ {d q S : ℕ}, (d : ℝ) ≤ Real.exp D → (q : ℝ) ≤ Real.exp V → Lmin ≤ S →
        4 * d * ((q : ℝ) / S) ≤ Real.exp (-E) := by
  obtain ⟨Lmin, hL, hbound, herror⟩ := exists_forecast_mesh_floor
    (show 0 ≤ D + 2 by linarith) hV hE
  refine ⟨Lmin, hL, ?_, ?_⟩
  · convert hbound using 1
    congr 1
    ring
  · intro d q S hd hq hS
    apply herror (by positivity) _ hq hS
    have hfour : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h
      linarith
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 4 by norm_num),
      mul_le_mul_of_nonneg_left hfour (Real.exp_nonneg D)]

end Erdos3

end

section

namespace Erdos3

def modularForecastRankConstant (s D : ℕ) : ℕ :=
  (D + 2) * (2 ^ s * s.factorial) * 2 ^ s

theorem modularForecastRankConstant_decay (s D : ℕ) :
    modularRankDecayExponent s (modularForecastRankConstant s D : ℝ) = (D + 2 : ℕ) := by
  unfold modularRankDecayExponent modularForecastRankConstant
  push_cast
  have htwo : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hfac : (s.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem modularForecastRankConstant_dimension (s D d : ℕ) (hd : d ≤ D) :
    ((d + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s (modularForecastRankConstant s D : ℝ) := by
  rw [modularForecastRankConstant_decay]
  exact_mod_cast Nat.add_le_add_right hd 2

end Erdos3

end

section

namespace Erdos3

noncomputable def forecastJointGridError
    (dout dj dc cutoff : ℕ) (D L C K δ : ℝ) : ℝ :=
  (((cutoff : ℝ) ^ (dout + 1) * (2 * (8 : ℝ) ^ dj * (L + C * K) * δ) +
    (D / cutoff) * ((8 : ℝ) ^ dj * L * δ)) * (6 : ℝ) ^ dc) + 2 * (D / cutoff)

noncomputable def forecastJointGridMeshLog (d : ℕ) (P E : ℝ) : ℝ :=
  ((d : ℝ) + 1) * (P + E + 5) + 6 * d + 2 * P + E + 8

noncomputable def forecastJointGridMesh (d : ℕ) (P E : ℝ) : ℝ :=
  Real.exp (-forecastJointGridMeshLog d P E)

theorem forecastJointGridMeshLog_nonneg (d : ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) : 0 ≤ forecastJointGridMeshLog d P E := by
  unfold forecastJointGridMeshLog
  positivity

theorem forecastJointGridMesh_bounds (d : ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 < forecastJointGridMesh d P E ∧ forecastJointGridMesh d P E ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (forecastJointGridMeshLog_nonneg d hP hE))⟩

theorem forecastJointGridError_absorb
    (dout dj dc d cutoff : ℕ) (hdout : dout ≤ d) (hdj : dj ≤ d) (hdc : dc ≤ d)
    {P E D L C K δ : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcutoff : 1 ≤ cutoff) (hTexp : (cutoff : ℝ) ≤ Real.exp (P + E + 5))
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hDexp : D ≤ Real.exp P) (hLexp : L ≤ Real.exp P)
    (hCexp : C ≤ Real.exp P) (hKexp : K ≤ Real.exp P)
    (htail : D / cutoff ≤ Real.exp (-(E + 4)))
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ forecastJointGridMesh d P E) :
    forecastJointGridError dout dj dc cutoff D L C K δ ≤ Real.exp (-E) := by
  have hpref := forecastJointGridPrefactor_le_exp dout dj dc d hdout hdj hdc
    hP hE (by exact_mod_cast hcutoff) hTexp hD hL hC hK hDexp hLexp hCexp hKexp
  let H := ((d : ℝ) + 1) * (P + E + 5) + 6 * d + 2 * P + 4
  have hmesh : Real.exp H * δ ≤ Real.exp (-(E + 4)) := by
    calc
      _ ≤ Real.exp H * forecastJointGridMesh d P E :=
        mul_le_mul_of_nonneg_left hδsmall (Real.exp_nonneg _)
      _ = _ := by
        unfold forecastJointGridMesh forecastJointGridMeshLog H
        rw [← Real.exp_add]
        congr 1
        ring
  have hpre : forecastJointGridError dout dj dc cutoff D L C K δ ≤
      Real.exp H * δ + 2 * (D / cutoff) := by
    have hh := mul_le_mul_of_nonneg_right hpref hδ
    unfold forecastJointGridError
    dsimp only [H]
    nlinarith only [hh]
  have htotal : forecastJointGridError dout dj dc cutoff D L C K δ ≤
      3 * Real.exp (-(E + 4)) := by linarith only [hpre, hmesh, htail]
  have hthree : (3 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
  refine htotal.trans ?_
  calc
    _ ≤ Real.exp 4 * Real.exp (-(E + 4)) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem forecastJointGridErrorBudget (d : ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) :
    1 ≤ forecastJointGridCutoff P E ∧
    (forecastJointGridCutoff P E : ℝ) ≤ Real.exp (P + E + 5) ∧
    0 < forecastJointGridMesh d P E ∧ forecastJointGridMesh d P E ≤ 1 ∧
    ∀ {dout dj dc : ℕ}, dout ≤ d → dj ≤ d → dc ≤ d →
    ∀ {D L C K δ : ℝ}, 0 ≤ D → 0 ≤ L → 0 ≤ C → 0 ≤ K →
    D ≤ Real.exp P → L ≤ Real.exp P → C ≤ Real.exp P → K ≤ Real.exp P →
    0 ≤ δ → δ ≤ forecastJointGridMesh d P E →
    forecastJointGridError dout dj dc (forecastJointGridCutoff P E) D L C K δ ≤
      Real.exp (-E) := by
  have hm := forecastJointGridMesh_bounds d hP hE
  refine ⟨forecastJointGridCutoff_one_le P E, forecastJointGridCutoff_le_exp hP hE,
    hm.1, hm.2, ?_⟩
  intro dout dj dc hdout hdj hdc D L C K δ hD hL hC hK hDexp hLexp hCexp hKexp hδ hδsmall
  exact forecastJointGridError_absorb dout dj dc d (forecastJointGridCutoff P E)
    hdout hdj hdc hP hE (forecastJointGridCutoff_one_le P E)
    (forecastJointGridCutoff_le_exp hP hE) hD hL hC hK hDexp hLexp hCexp hKexp
    (forecastJointGridCutoff_tail_le hP hE hDexp) hδ hδsmall

end Erdos3

end

section

namespace Erdos3

theorem forecastModularCharge_exp_bound (m D Rbad Qpres : ℕ)
    {Pbad Ppres : ℝ} (hR : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hQ : (Qpres : ℝ) ≤ Real.exp Ppres) :
    ((Rbad * Qpres : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m D : ℝ) *
        modularRankChargeFactor m) ≤
      Real.exp ((Pbad + Ppres) * ((D + 2 : ℕ) : ℝ) * modularRankChargeFactor m) := by
  rw [modularForecastRankConstant_decay]
  have hbase : ((Rbad * Qpres : ℕ) : ℝ) ≤ Real.exp (Pbad + Ppres) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hR hQ (Nat.cast_nonneg _) (Real.exp_nonneg _)
  calc
    _ ≤ (Real.exp (Pbad + Ppres)) ^
        (((D + 2 : ℕ) : ℝ) * modularRankChargeFactor m) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hbase (by positivity)
    _ = _ := by rw [← Real.exp_mul, mul_assoc]

theorem exists_forecast_modular_approximation_parameters (m D d : ℕ)
    {Psm Pin Pbad Ppres E : ℝ}
    (hPsm : 0 ≤ Psm) (hPin : 0 ≤ Pin) (hPbad : 0 ≤ Pbad)
    (hPpres : 0 ≤ Ppres) (hE : 0 ≤ E) :
    let Pdec := (Pbad + Ppres) * ((D + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    ∃ (T : ℕ) (ε : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < ε ∧ ε ≤ 1 ∧ ε⁻¹ ≤ Real.exp (E + Psm + 1 + d * V) ∧
      ∀ (Rbad Qpres : ℕ) (H I : ℝ),
        0 ≤ H → H ≤ Real.exp Psm → I ≤ Real.exp Pin →
        (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
        H * (I * ((((Rbad * Qpres : ℕ) : ℝ) ^
          (modularRankDecayExponent m (modularForecastRankConstant m D : ℝ) *
            modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * ε) ≤ Real.exp (-E) := by
  intro Pdec V
  have hPdec : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  obtain ⟨T, ε, hT, hTb, hε, hε1, hεb, herror⟩ :=
    exists_forecast_weighted_approximation_parameters d hPsm hPin hPdec hE
  refine ⟨T, ε, hT, hTb, hε, hε1, hεb, ?_⟩
  intro Rbad Qpres H I hH hHcap hIcap hR hQ
  exact herror H I _ hH (Real.rpow_nonneg (Nat.cast_nonneg _) _) hHcap hIcap
    (forecastModularCharge_exp_bound m D Rbad Qpres hR hQ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogenizedModeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem homogeneous_degreeLE {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {h : ℕ} {p : VectorPolynomial I R W} (hp : Homogeneous h p) : DegreeLE (1 : I → ℕ) h p := by
  apply (degreeLE_iff _ _ _).mpr
  intro d hd
  have he := homogeneous_support_degree hp hd
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using he.le

theorem dehomogenize_degreeLE {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {h : ℕ} {p : VectorPolynomial (Option I) R W} (hp : Homogeneous h p) :
    DegreeLE (1 : I → ℕ) h (substitute dehomogenizingSubstitution p) := by
  classical
  apply degreeLE_substitute_affine _ _ p (homogeneous_degreeLE hp)
  intro i
  cases i with
  | none => simp [dehomogenizingSubstitution]
  | some i =>
    change (MvPolynomial.monomial (Finsupp.single i 1) (1 : R)).totalDegree ≤ 1
    simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)

theorem siteEvaluation_homogenize {I S R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (site : S → I → R) (h : ℕ) (p : VectorPolynomial I R W) :
    siteEvaluation (fun s (i : Option I) => i.elim 1 (site s)) (homogenize h p) = siteEvaluation site p := by
  funext s
  exact eval_homogenize h p (site s)

theorem siteEvaluation_dehomogenize {I S R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (site : S → I → R) (p : VectorPolynomial (Option I) R W) :
    siteEvaluation site (substitute dehomogenizingSubstitution p) =
      siteEvaluation (fun s (i : Option I) => i.elim 1 (site s)) p := by
  funext s
  change eval (site s) (substitute dehomogenizingSubstitution p) = _
  rw [eval_substitute]
  apply congrArg (fun x => eval x p)
  funext i
  cases i <;> simp [dehomogenizingSubstitution]

theorem homogeneous_site_factorization_iff {I S R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) (site : S → I → R) (Λ : VectorPolynomial I R W →ₗ[R] R)
    (M : (S → W) →ₗ[R] R) :
    (∀ p, Homogeneous h p → Λ (substitute dehomogenizingSubstitution p) =
      M (siteEvaluation (fun s (i : Option I) => i.elim 1 (site s)) p)) ↔
    (∀ p, DegreeLE (1 : I → ℕ) h p → Λ p = M (siteEvaluation site p)) := by
  constructor
  · intro hf p hp
    have he := hf (homogenize h p) (homogenize_homogeneous h p hp)
    rwa [dehomogenize_homogenize, siteEvaluation_homogenize] at he
  · intro hf p hp
    have he := hf (substitute dehomogenizingSubstitution p) (dehomogenize_degreeLE hp)
    rwa [siteEvaluation_dehomogenize] at he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FixedPathSlicedGridMeshBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

noncomputable def scalarCubeGridHistogram (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) : (Option I → ℝ) → ℝ :=
  rectangularWeightHistogram (scalarCubeIndicator I) a S 1

noncomputable def scalarCubeGridBoundaryConstant (I : Type*) [Fintype I] : ℝ :=
  Fintype.card (Bool × Finset I) * (4 : ℝ)^Fintype.card I * 2 * (Fintype.card I + 1)

theorem scalarCubeGridHistogram_eq (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) (x : Option I → ℝ) :
    scalarCubeGridHistogram I a S x = scalarCubeIndicator I (rectangularLatticeSample a S x) :=
  rectangularWeightHistogram_eq _ a S hS (scalarCubeIndicator_zero_outside I) x

theorem scalarCubeGridHistogram_integrable (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) : Integrable (scalarCubeGridHistogram I a S) :=
  rectangularWeightHistogram_integrable _ a S 1

theorem scalarCubeGridHistogram_point_error (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ) (x : Option I → ℝ) :
    |scalarCubeGridHistogram I a S x - scalarCubeIndicator I x| ≤
      ∑ i : Bool × Finset I, (scalarCubeFaceSlab i ((Fintype.card I + 1 : ℝ)*δ)).indicator
        (fun _ => (1 : ℝ)) x := by
  rw [scalarCubeGridHistogram_eq I a S hS]
  have hnonneg (i : Bool × Finset I) : 0 ≤
      (scalarCubeFaceSlab i ((Fintype.card I + 1 : ℝ)*δ)).indicator (fun _ => (1 : ℝ)) x := by
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases heq : scalarCubeIndicator I (rectangularLatticeSample a S x) = scalarCubeIndicator I x
  · rw [heq, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun i _ => hnonneg i)
  · obtain ⟨i, hi⟩ := scalarCubeIndicator_disagreement x (rectangularLatticeSample a S x)
      hδ hδ1 (rectangularLatticeSample_error a S hS hδ hmesh x) heq
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Bool × Finset I))) => hnonneg j)
      (Finset.mem_univ i)
    rw [Set.indicator_of_mem hi] at hle
    have h₁ := scalarCubeIndicator_range I (rectangularLatticeSample a S x)
    have h₂ := scalarCubeIndicator_range I x
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hle

theorem scalarCubeGridHistogram_l1_error (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ) :
    (∫ x, |scalarCubeGridHistogram I a S x - scalarCubeIndicator I x|) ≤
      scalarCubeGridBoundaryConstant I * δ := by
  let u := (Fintype.card I + 1 : ℝ)*δ
  have hi (i : Bool × Finset I) : Integrable ((scalarCubeFaceSlab i u).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (scalarCubeFaceSlab_finite i u)).integrable_indicator (scalarCubeFaceSlab_measurable i u)
  have h := integral_mono ((scalarCubeGridHistogram_integrable I a S).sub (scalarCubeIndicator_integrable I)).abs
    (integrable_finsetSum _ (fun i _ => hi i)) (scalarCubeGridHistogram_point_error I a S hS hδ hδ1 hmesh)
  calc
    _ ≤ ∫ x, ∑ i : Bool × Finset I, (scalarCubeFaceSlab i u).indicator (fun _ => (1 : ℝ)) x := h
    _ = ∑ i : Bool × Finset I, volume.real (scalarCubeFaceSlab i u) := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator_one (scalarCubeFaceSlab_measurable i u)
    _ ≤ ∑ _i : Bool × Finset I, (4 : ℝ)^Fintype.card I * (2*u) :=
      Finset.sum_le_sum (fun i _ => scalarCubeFaceSlab_volume_le i (by dsimp [u]; positivity))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, u, scalarCubeGridBoundaryConstant]; ring

theorem scalarCubeGridHistogram_mass_error (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ) :
    |(∫ x, scalarCubeGridHistogram I a S x) - volume.real (scalarCubeDomain I)| ≤
      scalarCubeGridBoundaryConstant I * δ := by
  rw [← scalarCubeIndicator_integral I, ← integral_sub (scalarCubeGridHistogram_integrable I a S)
    (scalarCubeIndicator_integrable I)]
  exact (abs_integral_le_integral_abs).trans (scalarCubeGridHistogram_l1_error I a S hS hδ hδ1 hmesh)

theorem scalarCubeGridHistogram_mass_pos (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : scalarCubeGridBoundaryConstant I * δ < volume.real (scalarCubeDomain I)) :
    0 < ∫ x, scalarCubeGridHistogram I a S x := by
  have h := (abs_le.mp (scalarCubeGridHistogram_mass_error I a S hS hδ hδ1 hmesh)).1
  linarith

theorem scalarCubeGridHistogram_normalized_l1 (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ) (hpos : 0 < ∫ x, scalarCubeGridHistogram I a S x) :
    (∫ x, |scalarCubeGridHistogram I a S x / (∫ y, scalarCubeGridHistogram I a S y) -
      scalarCubeIndicator I x / volume.real (scalarCubeDomain I)|) ≤
      2 * scalarCubeGridBoundaryConstant I * δ / volume.real (scalarCubeDomain I) := by
  have hV : 0 < volume.real (scalarCubeDomain I) := by
    exact ENNReal.toReal_pos (scalarCubeDomain_volume_pos I).ne' (scalarCubeDomain_volume_lt_top I).ne
  have hn := normalized_density_l1 volume (scalarCubeIndicator I) (scalarCubeGridHistogram I a S)
    (scalarCubeIndicator_integrable I) (scalarCubeGridHistogram_integrable I a S)
    (fun x => by rw [scalarCubeGridHistogram_eq I a S hS]; exact (scalarCubeIndicator_range I _).1)
    (by rwa [scalarCubeIndicator_integral I]) hpos
  rw [scalarCubeIndicator_integral I] at hn
  have he := scalarCubeGridHistogram_l1_error I a S hS hδ hδ1 hmesh
  have hn' : (∫ x, |scalarCubeGridHistogram I a S x / (∫ y, scalarCubeGridHistogram I a S y) -
      scalarCubeIndicator I x / volume.real (scalarCubeDomain I)|) ≤
      2 * (∫ x, |scalarCubeGridHistogram I a S x - scalarCubeIndicator I x|) /
        volume.real (scalarCubeDomain I) := by
    simpa only [abs_sub_comm] using hn
  apply hn'.trans
  calc
    _ ≤ 2 * (scalarCubeGridBoundaryConstant I * δ) / volume.real (scalarCubeDomain I) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hV.le
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

noncomputable def scalarCubeGridSet (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) : Finset (Option I → ℤ) :=
  (rectangularWeightIndices a S 1).filter (fun k =>
    rectangularLatticePoint a S k ∈ halfOpenScalarCubeDomain I)

theorem mem_scalarCubeGridSet {I : Type*} [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) (k : Option I → ℤ) :
    k ∈ scalarCubeGridSet I a S ↔ rectangularLatticePoint a S k ∈ halfOpenScalarCubeDomain I := by
  rw [scalarCubeGridSet, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hk
    refine ⟨?_, hk⟩
    by_contra hn
    have h := rectangularWeight_zero_off_indices (scalarCubeIndicator I) a S hS
      (scalarCubeIndicator_zero_outside I) k hn
    change scalarCubeIndicator I (rectangularLatticePoint a S k) = 0 at h
    simp only [scalarCubeIndicator, hk, ite_true] at h
    exact one_ne_zero h

theorem scalarCubeGridHistogram_finite (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) : scalarCubeGridHistogram I a S =
      finiteRectangularHistogram (scalarCubeGridSet I a S) (fun _ => 1) a S := by
  funext x
  unfold scalarCubeGridHistogram rectangularWeightHistogram finiteRectangularHistogram scalarCubeGridSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : rectangularLatticePoint a S k ∈ halfOpenScalarCubeDomain I
  · simp only [rectangularWeight, scalarCubeIndicator, hk, ite_true]
  · simp only [rectangularWeight, scalarCubeIndicator, hk, ite_false, Set.indicator_zero]

theorem scalarCubeGridHistogram_mass (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) :
    (∫ x, scalarCubeGridHistogram I a S x) = (scalarCubeGridSet I a S).card / (∏ i, S i) := by
  rw [scalarCubeGridHistogram_finite, finiteRectangularHistogram_integral _ _ a S hS]
  simp

theorem scalarCubeGridSet_nonempty (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i)
    (hpos : 0 < ∫ x, scalarCubeGridHistogram I a S x) : (scalarCubeGridSet I a S).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  rw [scalarCubeGridHistogram_mass I a S hS, he, Finset.card_empty, Nat.cast_zero, zero_div] at hpos
  exact lt_irrefl 0 hpos

theorem scalarCubeGridHistogram_mean (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) (φ : (Option I → ℝ) → ℝ) :
    (∫ x, (scalarCubeGridHistogram I a S x / (∫ y, scalarCubeGridHistogram I a S y)) *
      φ (rectangularLatticeSample a S x)) =
      𝔼 k ∈ scalarCubeGridSet I a S, φ (rectangularLatticePoint a S k) := by
  rw [scalarCubeGridHistogram_finite]
  exact finiteRectangularHistogram_normalized_mean (scalarCubeGridSet I a S)
    (fun k => φ (rectangularLatticePoint a S k)) a S hS

theorem scalarCubeIndicator_test (I : Type*) [Fintype I] [DecidableEq I]
    (φ : (Option I → ℝ) → ℝ) :
    (∫ x, (scalarCubeIndicator I x / volume.real (scalarCubeDomain I)) * φ x) =
      ∫ x, φ x ∂scalarCubeMeasure I := by
  rw [scalarCubeMeasure_integral]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  have he : (fun x => scalarCubeIndicator I x * φ x) =ᵐ[volume]
      (scalarCubeDomain I).indicator φ := by
    filter_upwards [halfOpenScalarCubeDomain_ae I] with x hx
    have hx' : (x ∈ halfOpenScalarCubeDomain I) = (x ∈ scalarCubeDomain I) := propext hx
    simp only [scalarCubeIndicator, hx']
    by_cases h : x ∈ scalarCubeDomain I
    · simp only [h, ite_true, one_mul, Set.indicator_of_mem h]
    · simp only [h, ite_false, zero_mul, Set.indicator_of_notMem h]
  rw [integral_congr_ae he, integral_indicator (scalarCubeDomain_isOpen I).measurableSet]
  simp only [scalarCubeDomainDensity, div_eq_mul_inv, mul_comm]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem scalarCubeGrid_comparison (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ i, 1 / S i ≤ δ) (hpos : 0 < ∫ x, scalarCubeGridHistogram I a S x)
    (φ : (Option I → ℝ) → ℝ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(𝔼 k ∈ scalarCubeGridSet I a S, φ (rectangularLatticePoint a S k)) -
      ∫ x, φ x ∂scalarCubeMeasure I| ≤
      B * (2 * scalarCubeGridBoundaryConstant I * δ / volume.real (scalarCubeDomain I)) + K*δ := by
  have hV := scalarCubeDomain_volumeReal_pos I
  have hmass : (∫ x, scalarCubeIndicator I x / volume.real (scalarCubeDomain I)) = 1 := by
    rw [integral_div, scalarCubeIndicator_integral I, div_self hV.ne']
  have h := density_rounding_test_error volume
    (fun x => scalarCubeGridHistogram I a S x / (∫ y, scalarCubeGridHistogram I a S y))
    (fun x => scalarCubeIndicator I x / volume.real (scalarCubeDomain I))
    ((scalarCubeGridHistogram_integrable I a S).div_const _)
    ((scalarCubeIndicator_integrable I).div_const _)
    (fun x => div_nonneg (scalarCubeIndicator_range I x).1 hV.le) hmass
    (rectangularLatticeSample a S) (rectangularLatticeSample_measurable a S) hB
    (scalarCubeGridHistogram_normalized_l1 I a S hS hδ hδ1 hmesh hpos)
    (fun x => by simpa only [dist_eq_norm] using rectangularLatticeSample_error a S hS hδ hmesh x)
    φ hφ hb
  rwa [scalarCubeGridHistogram_mean I a S hS φ, scalarCubeIndicator_test I φ] at h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem fixedPathSlicedGrid_ratio_le {S H q : ℕ} {cost : ℝ}
    (hS : 0 < S) (hH : Real.exp (-cost) * S ≤ (H : ℝ)) :
    (q : ℝ) / H ≤ Real.exp cost * ((q : ℝ) / S) := by
  have hs : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  calc
    _ ≤ (q : ℝ) / (Real.exp (-cost) * S) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (Real.exp_pos _) hs) hH
    _ = _ := by rw [Real.exp_neg]; field_simp

theorem fixedPathSlicedGrid_sum_ratio_le {Input : Type*} [Fintype Input]
    {D cost : ℝ} {S q : ℕ} (H : Input → ℕ)
    (hcard : (Fintype.card Input : ℝ) ≤ D) (hS : 0 < S)
    (hH : ∀ i, Real.exp (-cost) * S ≤ (H i : ℝ)) :
    (∑ i, (q : ℝ) / H i) ≤ D * Real.exp cost * ((q : ℝ) / S) := by
  calc
    _ ≤ ∑ _ : Input, Real.exp cost * ((q : ℝ) / S) :=
      Finset.sum_le_sum (fun i _ => fixedPathSlicedGrid_ratio_le hS (hH i))
    _ = (Fintype.card Input : ℝ) * (Real.exp cost * ((q : ℝ) / S)) := by simp
    _ ≤ D * (Real.exp cost * ((q : ℝ) / S)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

noncomputable def fixedPathSlicedGridMeshLog (D C V cost E : ℝ) : ℝ :=
  Real.log (D + C + 8) + V + cost + E + 2

noncomputable def fixedPathSlicedGridMeshFloor (D C V cost E : ℝ) : ℕ :=
  ⌈Real.exp (fixedPathSlicedGridMeshLog D C V cost E)⌉₊

theorem fixedPathSlicedGridMeshFloor_lower (D C V cost E : ℝ) :
    Real.exp (fixedPathSlicedGridMeshLog D C V cost E) ≤
      (fixedPathSlicedGridMeshFloor D C V cost E : ℝ) := Nat.le_ceil _

theorem fixedPathSlicedGridMeshFloor_pos (D C V cost E : ℝ) :
    0 < fixedPathSlicedGridMeshFloor D C V cost E := by
  exact_mod_cast (Real.exp_pos _).trans_le (fixedPathSlicedGridMeshFloor_lower D C V cost E)

theorem fixedPathSlicedGridMeshFloor_le_exp {D C V cost E : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hV : 0 ≤ V) (hc : 0 ≤ cost) (hE : 0 ≤ E) :
    (fixedPathSlicedGridMeshFloor D C V cost E : ℝ) ≤
      Real.exp (fixedPathSlicedGridMeshLog D C V cost E + 1) := by
  have hlog : 0 ≤ fixedPathSlicedGridMeshLog D C V cost E := by
    unfold fixedPathSlicedGridMeshLog
    have := Real.log_nonneg (show (1 : ℝ) ≤ D + C + 8 by linarith)
    linarith
  calc
    _ ≤ Real.exp (fixedPathSlicedGridMeshLog D C V cost E) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
    _ = 1 + Real.exp (fixedPathSlicedGridMeshLog D C V cost E) := add_comm _ _
    _ ≤ _ := by
      rw [Real.exp_add]
      have hbase := Real.one_le_exp hlog
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith

theorem fixedPathSlicedGridMeshLog_le {D C P V cost E : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hP : 0 ≤ P) (hCP : C ≤ Real.exp P) :
    fixedPathSlicedGridMeshLog D C V cost E ≤ D + P + V + cost + E + 11 := by
  have hp : (0 : ℝ) < D + C + 8 := by linarith
  have hbase : D + 8 ≤ Real.exp (D + P + 8) := by
    linarith [Real.add_one_le_exp (D + P + 8)]
  have hcb : C ≤ Real.exp (D + P + 8) :=
    hCP.trans (Real.exp_le_exp.mpr (by linarith))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : D + C + 8 ≤ Real.exp (D + P + 9) := by
    calc
      _ ≤ 2 * Real.exp (D + P + 8) := by linarith
      _ ≤ Real.exp 1 * Real.exp (D + P + 8) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hl : Real.log (D + C + 8) ≤ D + P + 9 := by
    exact (Real.log_le_iff_le_exp hp).mpr hsum
  unfold fixedPathSlicedGridMeshLog
  linarith

theorem fixedPathSlicedGridMeshFloor_le_exp_of_prefactor {D C P V cost E : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hP : 0 ≤ P) (hCP : C ≤ Real.exp P)
    (hV : 0 ≤ V) (hc : 0 ≤ cost) (hE : 0 ≤ E) :
    (fixedPathSlicedGridMeshFloor D C V cost E : ℝ) ≤
      Real.exp (D + P + V + cost + E + 12) := by
  apply (fixedPathSlicedGridMeshFloor_le_exp hD hC hV hc hE).trans
  apply Real.exp_le_exp.mpr
  linarith [fixedPathSlicedGridMeshLog_le (V := V) (cost := cost) (E := E) hD hC hP hCP]

theorem fixedPathSlicedGridMesh_prefactor {D C V cost E : ℝ} {q S : ℕ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : fixedPathSlicedGridMeshFloor D C V cost E ≤ S) :
    (D + C + 8) * (Real.exp cost * ((q : ℝ) / S)) ≤ Real.exp (-(E + 2)) := by
  have hp : (0 : ℝ) < D + C + 8 := by linarith
  have hS := (fixedPathSlicedGridMeshFloor_lower D C V cost E).trans
    (show (fixedPathSlicedGridMeshFloor D C V cost E : ℝ) ≤ S by exact_mod_cast hfloor)
  have hs : (0 : ℝ) < S := (Real.exp_pos _).trans_le hS
  have hnum : (D + C + 8) * Real.exp cost * (q : ℝ) ≤
      Real.exp (Real.log (D + C + 8) + V + cost) := by
    calc
      _ ≤ (D + C + 8) * Real.exp cost * Real.exp V :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg hp.le (Real.exp_nonneg _))
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hp]; ring
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ Real.exp (Real.log (D + C + 8) + V + cost) := by simpa only [mul_assoc] using hnum
    _ = Real.exp (-(E + 2)) * Real.exp (fixedPathSlicedGridMeshLog D C V cost E) := by
      rw [← Real.exp_add]
      congr 1
      unfold fixedPathSlicedGridMeshLog
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (Real.exp_nonneg _)

theorem fixedPathSlicedGridMesh_of_floor {D C V cost E : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hE : 0 ≤ E)
    {Input : Type*} [Fintype Input] (H : Input → ℕ)
    (hcard : (Fintype.card Input : ℝ) ≤ D) {q S : ℕ}
    (hq0 : 0 < q) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : fixedPathSlicedGridMeshFloor D C V cost E ≤ S)
    (hH : ∀ i, Real.exp (-cost) * S ≤ (H i : ℝ))
    (mesh : Input → ℝ) (hmesh : ∀ i, mesh i ≤ 2 * Real.exp cost / S) :
    (∑ i, (q : ℝ) / H i) ≤ Real.exp (-E) ∧
      (∀ i, C * ((q : ℝ) / H i) ≤ Real.exp (-E)) ∧
      (∀ i, mesh i ≤ Real.exp (-E)) ∧
      ∀ i, 2 ≤ H i ∧ q ≤ H i ∧
        scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H i) < 1 := by
  have hS := (fixedPathSlicedGridMeshFloor_pos D C V cost E).trans_le hfloor
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let r := Real.exp cost * ((q : ℝ) / S)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hbound := fixedPathSlicedGridMesh_prefactor hD hC hq hfloor
  have hsmall : Real.exp (-(E + 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : Real.exp (-(E + 2)) ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith)
  have hmajor {a : ℝ} (ha : a ≤ D + C + 8) : a * r ≤ Real.exp (-(E + 2)) :=
    (mul_le_mul_of_nonneg_right ha hr).trans hbound
  have hratio (i : Input) : (q : ℝ) / H i ≤ r := fixedPathSlicedGrid_ratio_le hS (hH i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum := fixedPathSlicedGrid_sum_ratio_le (q := q) H hcard hS hH
    have hsummajor : D * Real.exp cost * ((q : ℝ) / S) ≤ Real.exp (-(E + 2)) := by
      simpa only [mul_assoc, r] using hmajor (show D ≤ D + C + 8 by linarith)
    exact hsum.trans (hsummajor.trans he)
  · intro i
    exact ((mul_le_mul_of_nonneg_left (hratio i) hC).trans
      (hmajor (show C ≤ D + C + 8 by linarith))).trans he
  · intro i
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have htwo : 2 * Real.exp cost / S ≤ 2 * r := by
      dsimp only [r]
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (Real.exp_nonneg _) hq1) hSr.le
    exact ((hmesh i).trans htwo).trans
      ((hmajor (show (2 : ℝ) ≤ D + C + 8 by linarith)).trans he)
  · intro i
    have hHi : (0 : ℝ) < H i := (mul_pos (Real.exp_pos _) hSr).trans_le (hH i)
    have hfour : 4 * ((q : ℝ) / H i) < 1 :=
      ((mul_le_mul_of_nonneg_left (hratio i) (by norm_num : (0 : ℝ) ≤ 4)).trans
        (hmajor (show (4 : ℝ) ≤ D + C + 8 by linarith))).trans_lt hsmall
    have hratio1 : (q : ℝ) / H i < 1 := by
      have hn : (0 : ℝ) ≤ (q : ℝ) / H i := by positivity
      linarith
    have hqH : q < H i := Nat.cast_lt.mp ((div_lt_one hHi).mp hratio1)
    refine ⟨by omega, hqH.le, ?_⟩
    have hconst : scalarCubeGridBoundaryConstant Empty = 4 := by
      norm_num [scalarCubeGridBoundaryConstant]
    rwa [hconst]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FactoredPolynomialCharacter
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

theorem factored_polynomial_mode_character {I K S W : Type*} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (site : S → K → ℝ)
    (Λ : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (M : (S → W) →ₗ[ℝ] ℝ)
    (hfactor : ∀ q, DegreeLE (1 : K → ℕ) h q → Λ q = M (siteEvaluation site q))
    (p : VectorPolynomial I ℝ W) (hp : DegreeLE (1 : I → ℕ) h p)
    (f : I → MvPolynomial K ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    character (Λ (substitute f p) : CircleFourier.Circle) =
      ∏ s, siteFunctionalCharacter M s (eval (fun i => MvPolynomial.aeval (site s) (f i)) p) := by
  rw [hfactor _ (degreeLE_substitute_affine f hf p hp), character_linear_site_sum]
  apply Finset.prod_congr rfl
  intro s _
  change siteFunctionalCharacter M s (eval (site s) (substitute f p)) = _
  rw [eval_substitute]

theorem homogeneously_factored_polynomial_character {I K S W : Type*} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (site : S → K → ℝ)
    (Λ : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (M : (S → W) →ₗ[ℝ] ℝ)
    (hfactor : ∀ q, Homogeneous h q → Λ (substitute dehomogenizingSubstitution q) =
      M (siteEvaluation (fun s (i : Option K) => i.elim 1 (site s)) q))
    (p : VectorPolynomial I ℝ W) (hp : DegreeLE (1 : I → ℕ) h p)
    (f : I → MvPolynomial K ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    character (Λ (substitute f p) : CircleFourier.Circle) =
      ∏ s, siteFunctionalCharacter M s (eval (fun i => MvPolynomial.aeval (site s) (f i)) p) :=
  factored_polynomial_mode_character h site Λ M
    ((homogeneous_site_factorization_iff h site Λ M).mp hfactor) p hp f hf

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSiteAbsorption
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

theorem exists_absorbed_polynomial_site_tests {A I K S G : Type*} {W : A → Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    [∀ a, AddCommGroup (W a)] [∀ a, Module ℝ (W a)]
    (h : A → ℕ) (site : S → K → ℝ)
    (Λ : ∀ a, VectorPolynomial K ℝ (W a) →ₗ[ℝ] ℝ)
    (hfactor : ∀ a, ∃ M : (S → W a) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (h a) q → Λ a (substitute dehomogenizingSubstitution q) =
        M (siteEvaluation (fun s (i : Option K) => i.elim 1 (site s)) q))
    (p : ∀ a, VectorPolynomial I ℝ (W a)) (hp : ∀ a, DegreeLE (1 : I → ℕ) (h a) (p a))
    (f : G → I → MvPolynomial K ℝ) (hf : ∀ g i, (f g i).totalDegree ≤ 1)
    (low : G → ℝ) (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) :
    ∃ test' : S → (I → ℝ) → ℂ, (∀ s x, ‖test' s x‖ ≤ 1) ∧ ∀ g,
      character ((low g + ∑ a, Λ a (substitute (f g) (p a)) : ℝ) : CircleFourier.Circle) *
        (∏ s, test s (fun i => MvPolynomial.aeval (site s) (f g i))) =
      character (low g : CircleFourier.Circle) *
        (∏ s, test' s (fun i => MvPolynomial.aeval (site s) (f g i))) := by
  classical
  choose M hM using hfactor
  let χ : A → S → (I → ℝ) → ℂ := fun a s x => siteFunctionalCharacter (M a) s (eval x (p a))
  refine ⟨absorbedSiteTests χ test, ?_, ?_⟩
  · intro s x
    rw [absorbedSiteTests_norm χ (fun a s x => siteFunctionalCharacter_norm _ _ _) test]
    exact htest s x
  · intro g
    apply absorb_factored_phases χ test
      (fun g s i => MvPolynomial.aeval (site s) (f g i))
      (fun a g => Λ a (substitute (f g) (p a))) _ low g
    intro a g
    exact homogeneously_factored_polynomial_character (h a) site (Λ a) (M a) (hM a) (p a) (hp a) (f g) (hf g)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.EmptyLayerChartBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators

variable {E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def normalizedOrthogonalChart (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ) :
    E ≃L[ℝ] W × (Fin n → ℝ) := orthogonalBasisChart W (normalizedAxisBasis b)

theorem normalizedOrthogonalChart_apply (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ) (x : E) :
    normalizedOrthogonalChart W b x = (W.orthogonalProjectionOnto x,
      fun i => b.equivFun (Wᗮ.orthogonalProjectionOnto x) i / (basisAxisScale b i : ℝ)) := by
  rw [normalizedOrthogonalChart, orthogonalBasisChart_apply]
  refine Prod.ext rfl ?_
  funext i
  exact normalizedAxisBasis_coordinates b _ i

theorem normalizedOrthogonalChart_integer_coordinates (W : Submodule ℝ E)
    (b : Basis (Fin n) ℝ Wᗮ) (x : E)
    (hx : Wᗮ.orthogonalProjectionOnto x ∈ span ℤ (Set.range b)) :
    ∃ z : Fin n → ℤ, ∀ i,
      (normalizedOrthogonalChart W b x).2 i = (z i : ℝ) / (basisAxisScale b i : ℝ) := by
  have h := (b.mem_span_iff_repr_mem ℤ _).mp hx
  choose z hz using h
  refine ⟨z, ?_⟩
  intro i
  rw [normalizedOrthogonalChart_apply]
  change b.repr (Wᗮ.orthogonalProjectionOnto x) i / (basisAxisScale b i : ℝ) = _
  rw [← hz i]
  simp

variable [MeasurableSpace E] [BorelSpace E]

theorem normalizedOrthogonalChart_norm_le (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ)
    (o : OrthonormalBasis (Fin n) ℝ Wᗮ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hb : ∀ i, ‖b i‖ ≤ B)
    (hprod : (∏ i, ‖b i‖) ≤ D * ZLattice.covolume (span ℤ (Set.range b))) (x : E) :
    ‖normalizedOrthogonalChart W b x‖ ≤
      (1 + (n : ℝ) * n.factorial * (B + 1) ^ (n - 1) * D) * ‖x‖ := by
  apply orthogonalBasisChart_norm_le W (normalizedAxisBasis b) (by positivity)
  exact normalizedAxisBasis_coordinates_bound o b hB hD hb hprod

omit [MeasurableSpace E] [BorelSpace E] in
theorem normalizedOrthogonalChart_symm_norm_le (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (p : W × (Fin n → ℝ)) :
    ‖(normalizedOrthogonalChart W b).symm p‖ ≤ (1 + (n : ℝ) * (B + 1)) * ‖p‖ := by
  apply orthogonalBasisChart_symm_norm_le W (normalizedAxisBasis b) (by positivity)
  exact normalizedAxisBasis_synthesis_bound b hb

end Erdos3

end

section

namespace Erdos3

open Module

variable {D : Type*} [Fintype D] [IsEmpty D] {n : ℕ}

theorem normalizedOrthogonalChart_norm_le_zero_of_isEmpty
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (x : EuclideanSpace ℝ D) :
    ‖normalizedOrthogonalChart W b x‖ ≤ 0 * ‖x‖ := by
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

theorem normalizedOrthogonalChart_symm_norm_le_zero_of_isEmpty
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (x : W × (Fin n → ℝ)) :
    ‖(normalizedOrthogonalChart W b).symm x‖ ≤ 0 * ‖x‖ := by
  have hx : (normalizedOrthogonalChart W b).symm x = 0 := Subsingleton.elim _ _
  simp [hx]

theorem hasLayerSamplingRank_of_isEmpty {I J : Type*} [Fintype J] [IsEmpty J]
    (h : ℕ) (T : I → ℝ) (R : ℝ) (W : Submodule ℝ (J → ℝ))
    (p : VectorPolynomial I ℝ (J → ℝ)) : HasLayerSamplingRank h T R W p := by
  intro a ha hw
  obtain ⟨w, hw⟩ := hw
  simp at hw

theorem VectorPolynomial.degreeLE_of_subsingleton
    {σ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Subsingleton V]
    (w : σ → ℕ) (d : ℕ) (p : VectorPolynomial σ R V) : DegreeLE w d p := by
  intro α hα
  exact Subsingleton.elim _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointRationalSpaceGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem exists_real_kernel_generators {J V : Type*} [Fintype J] [Fintype V]
    (A : Matrix V J ℚ) {H : ℕ} (hH : 1 ≤ H) (hA : ∀ v j, RationalHeightLE (A v j) H) :
    ∃ P : Matrix J J ℚ,
      (∀ i j, RationalHeightLE (P i j) (imageDefiningHeight (Fintype.card V) (Fintype.card V) H)) ∧
      LinearMap.range (Matrix.of (fun i j => (P i j : ℝ))).mulVecLin =
        LinearMap.ker (Matrix.of (fun v j => (A v j : ℝ))).mulVecLin := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  let P : Matrix J J ℚ := 1 - S * A
  have hSr := real_matrix_image_section A S hS
  have hPr : Matrix.of (fun i j => (P i j : ℝ)) =
      1 - Matrix.of (fun i v => (S i v : ℝ)) * Matrix.of (fun v j => (A v j : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [P, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, hij]
  refine ⟨P, ?_, ?_⟩
  · intro i j
    have hI : RationalHeightLE ((1 : Matrix J J ℚ) i j) 1 := by
      by_cases hij : i = j
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
    have hprod := rationalHeightLE_matrix_mul S A hSH hA i j
    simpa only [P, Matrix.sub_apply, imageDefiningHeight, mul_one, one_mul, mul_comm] using hI.sub hprod
  · ext x
    change (∃ y, Matrix.of (fun i j => (P i j : ℝ)) *ᵥ y = x) ↔
      Matrix.of (fun v j => (A v j : ℝ)) *ᵥ x = 0
    rw [hPr]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSr,
        sub_self, Matrix.zero_mulVec]
    · intro hx
      refine ⟨x, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]

def jointSpaceGeneratorHeight (ambient columns rows H R : ℕ) : ℕ :=
  imageDefiningHeight (ambient + rows) (ambient + rows)
    (max (imageDefiningHeight columns ambient H) R)

namespace VectorPolynomial

theorem exists_jointRationalSpace_generators {J C V : Type*}
    [Fintype J] [Fintype C] [Fintype V]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) {H R : ℕ}
    (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hB : ∀ i j, RationalHeightLE (B i j) H) (hA : ∀ v j, RationalHeightLE (A v j) R) :
    ∃ P : Matrix J J ℚ,
      (∀ i j, RationalHeightLE (P i j)
        (jointSpaceGeneratorHeight (Fintype.card J) (Fintype.card C) (Fintype.card V) H R)) ∧
      LinearMap.range (Matrix.of (fun i j => (P i j : ℝ))).mulVecLin = jointRationalSpace B A := by
  obtain ⟨Q, hQ, hQker⟩ := exists_real_span_defining_matrix B hH hB
  let A' : Matrix (J ⊕ V) J ℚ := Matrix.of (fun v j => Sum.elim (fun i => Q i j) (fun v => A v j) v)
  have hA' : ∀ v j, RationalHeightLE (A' v j) (max (imageDefiningHeight (Fintype.card C) (Fintype.card J) H) R) := by
    intro v j
    cases v with
    | inl i => exact (hQ i j).mono (le_max_left _ _)
    | inr v => exact (hA v j).mono (le_max_right _ _)
  obtain ⟨P, hP, hPker⟩ := exists_real_kernel_generators A' (hR.trans (le_max_right _ _)) hA'
  refine ⟨P, ?_, hPker.trans ?_⟩
  · simpa only [Fintype.card_sum, jointSpaceGeneratorHeight] using hP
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
      exact ⟨funext (fun i => congrFun hx (.inl i)), funext (fun v => congrFun hx (.inr v))⟩
    · rintro ⟨hQx, hAx⟩
      ext v
      cases v with
      | inl i => exact congrFun hQx i
      | inr v => exact congrFun hAx v

end VectorPolynomial

theorem jointSpaceGeneratorHeight_le_exp (ambient columns rows H R : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (ha : (ambient : ℝ) ≤ p) (hc : (columns : ℝ) ≤ p) (hr : (rows : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hR : (R : ℝ) ≤ Real.exp p) :
    (jointSpaceGeneratorHeight ambient columns rows H R : ℝ) ≤ Real.exp ((p + 2) ^ 120) := by
  have hfirst := imageDefiningHeight_le_exp columns ambient H hp hc ha hH
  have hpp := le_power_budget hp (by decide : 1 ≤ 10)
  have hmax : ((max (imageDefiningHeight columns ambient H) R : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 10) := by
    rw [Nat.cast_max]
    exact max_le hfirst (hR.trans (Real.exp_le_exp.mpr hpp))
  have hsum : ((ambient + rows : ℕ) : ℝ) ≤ (p + 2) ^ 10 := by
    have hpow : (p + 2) ^ 2 ≤ (p + 2) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    push_cast
    nlinarith
  have hsecond := imageDefiningHeight_le_exp (ambient + rows) (ambient + rows)
    (max (imageDefiningHeight columns ambient H) R) (by positivity) hsum hsum hmax
  exact hsecond.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 10 10))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuotientTopSymbol
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def quotientTopPolynomialMap : F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆
    F.quotientTop.adaptedLieSubalgebra w :=
  F.filteredPolynomialMap F.quotientTop (lieQuotientMap (F.layerIdeal (s + 1)))
    (fun _ _ hx => F.quotientLie_mem _ le_rfl hx) w

noncomputable def quotientTopSymbolMap : F.PolynomialSymbol w →ₗ⁅ℚ⁆
    F.quotientTop.PolynomialSymbol w :=
  F.filteredPolynomialSymbolMap F.quotientTop (lieQuotientMap (F.layerIdeal (s + 1)))
    (fun _ _ hx => F.quotientLie_mem _ le_rfl hx) w

@[simp] theorem quotientTopSymbolMap_symbol (p : F.adaptedLieSubalgebra w) :
    F.quotientTopSymbolMap w (F.polynomialSymbolMap w p) =
      F.quotientTop.polynomialSymbolMap w (F.quotientTopPolynomialMap w p) := rfl

theorem quotientTopPolynomialMap_surjective : Function.Surjective (F.quotientTopPolynomialMap w) :=
  F.filteredPolynomialMap_surjective _ _ _ w (fun _ _ hy => hy)

theorem quotientTopSymbolMap_surjective : Function.Surjective (F.quotientTopSymbolMap w) :=
  F.filteredPolynomialSymbolMap_surjective _ _ _ w (fun _ _ hy => hy)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FilteredSubalgebraCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def subalgebraLayerFamily (e : Basis ι ℚ L) (v : κ → L)
    (ω : ι → ℕ) (j : ℕ) : κ ⊕ ι → L :=
  Sum.elim v (fun i => if j ≤ ω i then e i else 0)

omit [Fintype ι] in
theorem subalgebraLayerFamily_height (e : Basis ι ℚ L) (v : κ → L)
    (ω : ι → ℕ) (j : ℕ) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ z i, RationalHeightLE (e.repr (v z) i) H) (z : κ ⊕ ι) (i : ι) :
    RationalHeightLE (e.repr (subalgebraLayerFamily e v ω j z) i) H := by
  classical
  cases z with
  | inl z => exact hv z i
  | inr z =>
    by_cases h : j ≤ ω z
    · by_cases he : z = i
      · subst i
        simpa [subalgebraLayerFamily, h] using rationalHeightLE_one hH
      · simpa [subalgebraLayerFamily, h, he] using rationalHeightLE_zero hH
    · simpa [subalgebraLayerFamily, h] using rationalHeightLE_zero hH

namespace NilpotentLieFiltration

variable {s : ℕ} (F : NilpotentLieFiltration L s)

omit [Fintype ι] in
theorem real_subalgebra_layer_eq_span (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hv : Submodule.span ℚ (Set.range v) = U.toSubmodule) (j : ℕ) :
    (realificationLieSubalgebra U).toSubmodule ⊔ (F.realLayer j).toSubmodule =
      Submodule.span ℝ (Set.range (fun z => rationalLieInclusion (subalgebraLayerFamily e v ω j z))) := by
  have hlayer : Submodule.span ℚ (Set.range (fun i => if j ≤ ω i then e i else 0)) = F.layer j :=
    (span_conditional_basis e {i | j ≤ ω i}).trans (hlayers j).symm
  rw [subalgebraLayerFamily, real_span_sum_family,
    real_span_rational_family U.toSubmodule v hv,
    real_span_rational_family (F.layer j) _ hlayer]
  rfl

theorem real_subalgebra_layer_mem_iff_coordinates (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hv : Submodule.span ℚ (Set.range v) = U.toSubmodule) (j : ℕ) (x : ℝ ⊗[ℚ] L) :
    x ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer j ↔
      (e.baseChange ℝ).equivFun x ∈ Submodule.span ℝ
        (Set.range (fun z i => (e.repr (subalgebraLayerFamily e v ω j z) i : ℝ))) := by
  change x ∈ (realificationLieSubalgebra U).toSubmodule.restrictScalars ℚ ⊔
    (F.realLayer j).toSubmodule.restrictScalars ℚ ↔ _
  rw [← Submodule.restrictScalars_sup]
  change x ∈ (realificationLieSubalgebra U).toSubmodule ⊔ (F.realLayer j).toSubmodule ↔ _
  rw [F.real_subalgebra_layer_eq_span e ω hlayers U v hv j]
  exact real_span_family_mem_iff_coordinates e _ x

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeCentralSeed
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_central_character_extension (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ T : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (hT : ∀ z ∈ T, ∀ v : L, ⁅z.coord, v⁆ = 0)
    (η : L →ₗ[ℝ] ℝ) (A : ℝ≥0) (hη : ∀ x, |η x| ≤ A * ‖e.equivFun x‖)
    (hint : ∀ γ ∈ Γ, ∃ n : ℤ, η γ.coord = n) :
    letI := quotientMetricSpace e Γ hΓ
    ∃ f : NilpotentLieBCHGroup L s hnil ⧸ Γ → ℂ,
      LipschitzWith (2 * logCharacterMetricConstant s (Fintype.card ι) H A) f ∧
      (∀ z ∈ T, f (QuotientGroup.mk z) = logCharacter η z) ∧ ∀ x, ‖f x‖ ≤ 2 := by
  let := quotientMetricSpace e Γ hΓ
  obtain ⟨f, hf, heq, hbound⟩ := exists_complex_extension_along_map
    (fun z : T => (QuotientGroup.mk z.val : _ ⧸ Γ)) (fun z : T => logCharacter η z.val)
    (logCharacterMetricConstant s (Fintype.card ι) H A) 1
    (central_logCharacter_coset_dist_le e c hstructure hc Γ T hΓ hT η A hη hint)
    (fun z => (logCharacter_norm η z.val).le)
  exact ⟨f, hf, fun z hz => heq ⟨z, hz⟩, by simpa only [NNReal.coe_one, mul_one] using hbound⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def realifyFunctional (η : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    ((Algebra.linearMap ℚ ℝ).comp η))

@[simp]
theorem realifyFunctional_tmul (η : L →ₗ[ℚ] ℚ) (r : ℝ) (v : L) :
    realifyFunctional η (r ⊗ₜ[ℚ] v) = r * (η v : ℝ) := by
  simp [realifyFunctional]

noncomputable def basisFrequency {ι : Type*} (b : Basis ι ℚ L) (S : Set ι)
    [Fintype S] (N : ℕ) (n : S → ℤ) : L →ₗ[ℚ] ℚ :=
  ∑ j : S, ((n j : ℚ) / (N : ℚ)) • b.coord j

theorem basisFrequency_apply {ι : Type*} (b : Basis ι ℚ L) (S : Set ι)
    [Fintype S] (N : ℕ) (n : S → ℤ) (v : L) :
    basisFrequency b S N n v = ∑ j : S, ((n j : ℚ) / (N : ℚ)) * b.repr v j := by
  simp [basisFrequency, Basis.coord_apply]

theorem basisFrequency_basis {ι : Type*} (b : Basis ι ℚ L) (S : Set ι)
    [Fintype S] (N : ℕ) (n : S → ℤ) (j : S) :
    basisFrequency b S N n (b j) = (n j : ℚ) / (N : ℚ) := by
  classical
  rw [basisFrequency_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : (j : ι) ≠ i := fun h => hij (Subtype.ext h.symm)
    simp [Basis.repr_self, hval]
  · simp

theorem realify_basisFrequency_direction {ι : Type*} (b : Basis ι ℚ L) (S : Set ι)
    [Fintype S] (N : ℕ) (hN : 0 < N) (n : S → ℤ) (j : S) :
    realifyFunctional (basisFrequency b S N n) ((N : ℝ) • b.baseChange ℝ j) = n j := by
  simp only [map_smul, Basis.baseChange_apply, realifyFunctional_tmul,
    basisFrequency_basis, one_mul, smul_eq_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact mul_div_cancel₀ _ (by exact_mod_cast hN.ne')

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_central_seed (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.RealGroup, z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ f : D.Space → ℂ, (letI := D.metricSpace; LipschitzWith K f) ∧
        (∀ x, ‖f x‖ ≤ 2) ∧ ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
          f (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z := by
  obtain ⟨a, _, hcost⟩ := exists_logCharacterMetricConstant_exp_bound s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget ((2 * X + 1 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD η hη hint
  let := D.metricSpace
  let H := ⌈Real.exp p⌉₊
  let A : ℝ≥0 := d * H
  have hlinear (x : ℝ ⊗[ℚ] L) : |realifyFunctional η x| ≤
      A * ‖(D.basis.baseChange ℝ).equivFun x‖ := by
    have h := abs_linearMap_le_basis_bound (D.basis.baseChange ℝ) (realifyFunctional η)
      (H : ℝ≥0) (fun i => by
        simpa only [Basis.baseChange_apply, realifyFunctional_tmul, one_mul, NNReal.coe_natCast] using
          (rationalHeightLE_ceil_exp (hη i)).abs_real_le) x
    simpa only [Fintype.card_fin, A, NNReal.coe_mul, NNReal.coe_natCast] using h
  obtain ⟨f, hf, hseed, hnorm⟩ := exists_central_character_extension (D.basis.baseChange ℝ)
    (lieStructureConstants D.basis) (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    D.realLattice (D.filtration.realification.subgroup s) D.realLattice_closed_discrete.1
    (fun z hz v => D.filtration.realification.top_layer_central hz v)
    (realifyFunctional η) A hlinear hint
  let K := 2 * logCharacterMetricConstant s d H A
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hA : (A : ℝ) ≤ Real.exp (2 * p + 1) := by
    have hd : (d : ℝ) ≤ Real.exp p := hD.1.trans (by linarith [Real.add_one_le_exp p])
    calc
      _ ≤ Real.exp p * Real.exp (p + 1) := mul_le_mul hd hH (Nat.cast_nonneg H) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hK : (K : ℝ) ≤ Real.exp ((2 * p + 1 + a) ^ a) :=
    hcost d H A (2 * p + 1) (by positivity) (hD.1.trans (by linarith))
      (hH.trans (Real.exp_le_exp.mpr (by linarith))) hA
  have hpc : (2 * p + 1 + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hpoly p hp
  refine ⟨K, hK.trans (Real.exp_le_exp.mpr hpc), f, ?_, hnorm, hseed⟩
  simp only [Fintype.card_fin] at hf
  convert hf using 1
  rfl

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.EmbeddingCoordinateHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

theorem embedding_basis_coordinate_height {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L) (hφ : Function.Injective φ)
    {H : ℕ} (hH : 1 ≤ H) (hB : ∀ i j, RationalHeightLE (e.repr (φ (b j)) i) H)
    (x : M) {K : ℕ} (hx : ∀ i, RationalHeightLE (e.repr (φ x) i) K) (j : κ) :
    RationalHeightLE (b.repr x j)
      ((Fintype.card ι + 1) * (rationalSolveHeight (Fintype.card κ) H * K) ^ Fintype.card ι) := by
  classical
  let B := LinearMap.toMatrix b e φ
  obtain ⟨P, hPB, hP⟩ := exists_bounded_rational_left_inverse B
    (Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ hφ)) hH
    (by simpa only [B, LinearMap.toMatrix_apply] using hB)
  have hretract : P *ᵥ e.repr (φ x) = b.repr x := by
    rw [← LinearMap.toMatrix_mulVec_repr b e φ x, Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec]
  rw [← congrFun hretract j]
  exact rationalHeightLE_sum (fun i => P j i * e.repr (φ x) i)
    (fun i => (hP j i).mul (hx i))

theorem embedding_coordinate_height_budget (n d H K : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) :
    (((n + 1) * (rationalSolveHeight d H * K) ^ n : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
  have hproduct : ((rationalSolveHeight d H * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 6) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 5) * Real.exp p :=
        mul_le_mul (rationalSolveHeight_le_budget d H hp hd hH) hK (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((p + 2) ^ 5 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hpp : p ≤ (p + 2) ^ 5 := le_power_budget hp (by decide)
        calc
          _ ≤ 2 * (p + 2) ^ 5 := by linarith
          _ ≤ (p + 2) * (p + 2) ^ 5 := by gcongr; linarith
          _ = (p + 2) ^ 6 := by ring
  exact rational_sum_cost_le_exp n _ hp 6 1 hproduct (by simpa only [pow_one] using hn.trans (by linarith))

end Erdos3

end

end OAI
end

