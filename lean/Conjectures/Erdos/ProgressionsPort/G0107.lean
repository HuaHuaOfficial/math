import Conjectures.Erdos.ProgressionsPort.G0102
import Conjectures.Erdos.ProgressionsPort.G0103
import Conjectures.Erdos.ProgressionsPort.G0104

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.StepOneScalarPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_stepOne_row_phase_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d N : ℕ} [NeZero N]
      (D : RationalFilteredNilmanifold L 1 d) {p : ℝ}, 0 ≤ p →
      ∀ T : D.Niltest (fun _ : Fin 2 => 1), T.ComplexityLE p →
      ∀ F : ZMod N → ZMod N → ℂ, (∀ h n, ‖F h n‖ ≤ 1) →
      Real.exp (-p) ≤ (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
      ∃ α β : ℝ, Real.exp (-((p + C) ^ C)) ≤
        (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n *
          star (character ((((h.val : ℝ) * α + (n.val : ℝ) * β) : ℝ) : CircleFourier.Circle))‖) := by
  obtain ⟨A, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (2 * X + 2 + Polynomial.C A) ^ A + (2 * X + 2) + 2)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d N _ D p hp T hT F hF hmass
  let r := 2 * p + 2
  let δ := Real.exp (-(p + 2))
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hδ : 0 < δ := Real.exp_pos _
  have hδr : δ⁻¹ ≤ Real.exp r := by
    dsimp [δ]
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (by dsimp [r]; linarith)
  obtain ⟨J, inst, η, U, hcard, _, hU, hchar, _, _, _, herr⟩ :=
    T.exists_controlled_vertical_decomposition hr (hT.mono hpr) δ hδ hδr
  let := inst
  have hrow (h : ZMod N) :
      ‖𝔼 n : ZMod N, F h n * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖ ≤
        (∑ j : J, ‖𝔼 n : ZMod N, F h n * star ((U j).eval ![(h.val : ℤ), (n.val : ℤ)])‖) + δ := by
    apply (norm_correlation_partition_bound (F h)
      (fun n => T.eval ![(h.val : ℤ), (n.val : ℤ)])
      (fun j n => (U j).eval ![(h.val : ℤ), (n.val : ℤ)]) (hF h)).trans
    apply add_le_add le_rfl
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    simpa only [norm_sub_rev] using herr ![(h.val : ℤ), (n.val : ℤ)]
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hrow h)
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm, Fintype.expect_const] at hm
  have htwo : 2 * δ ≤ Real.exp (-p) := by
    calc
      _ ≤ Real.exp 2 * δ := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hδ.le
      _ = _ := by dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
  have hs : δ ≤ ∑ j : J, (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star ((U j).eval ![(h.val : ℤ), (n.val : ℤ)])‖) := by
    linarith
  obtain ⟨j, hj⟩ := exists_large_nonnegative_weighted_term (fun _ : J => (1 : ℝ))
    (fun j => 𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star ((U j).eval ![(h.val : ℤ), (n.val : ℤ)])‖)
    (fun _ => by norm_num) (fun _ => Finset.expect_nonneg (fun _ _ => norm_nonneg _))
    hδ (Real.exp_pos _) (by simpa using hcard) (by simpa only [one_mul] using hs)
  let θ (k : Fin 2) := realifyFunctional (η j) (VectorPolynomial.coefficients (U j).orbit.log (Finsupp.single k 1))
  let γ := realifyFunctional (η j) (VectorPolynomial.coefficients (U j).orbit.log 0)
  let a := (U j).observable (QuotientGroup.mk (1 : D.RealGroup)) * character (γ : CircleFourier.Circle)
  let P (h n : ZMod N) := character ((((h.val : ℝ) * θ 0 + (n.val : ℝ) * θ 1) : ℝ) : CircleFourier.Circle)
  have heval (h n : ZMod N) : (U j).eval ![(h.val : ℤ), (n.val : ℤ)] = a * P h n := by
    rw [D.stepOne_niltest_eval_affine (U j) (η j) (hchar j)]
    simp only [a, P, γ, θ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, AddCircle.coe_add, character_add]
    ring
  have ha : ‖a‖ ≤ Real.exp r := by
    dsimp [a]
    rw [norm_mul, norm_character, mul_one]
    apply ((U j).norm_le _).trans
    have h := (U j).observable_budget (hU j).1
    have hl := (U j).lipBound.coe_nonneg
    linarith
  have hmean (h : ZMod N) :
      (𝔼 n : ZMod N, F h n * star ((U j).eval ![(h.val : ℤ), (n.val : ℤ)])) =
        star a * (𝔼 n : ZMod N, F h n * star (P h n)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    rw [heval, star_mul]
    ring
  have hupper : (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star ((U j).eval ![(h.val : ℤ), (n.val : ℤ)])‖) ≤
      Real.exp r * (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star (P h n)‖) := by
    simp only [hmean, norm_mul, norm_star, ← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_right ha (Finset.expect_nonneg (fun _ _ => norm_nonneg _))
  have hchosen : Real.exp (-(p + 2 + verticalDecompositionBudget r)) ≤
      Real.exp r * (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star (P h n)‖) := by
    have hexp : δ / Real.exp (verticalDecompositionBudget r) = Real.exp (-(p + 2 + verticalDecompositionBudget r)) := by
      dsimp [δ]
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp] at hj
    exact hj.trans hupper
  have hlower : Real.exp (-(p + verticalDecompositionBudget r + r + 2)) ≤
      (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star (P h n)‖) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos r)).mp
    calc
      Real.exp r * Real.exp (-(p + verticalDecompositionBudget r + r + 2)) =
          Real.exp (-(p + 2 + verticalDecompositionBudget r)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp r * (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, F h n * star (P h n)‖) := hchosen
  have hcost : p + verticalDecompositionBudget r + r + 2 ≤ (p + C) ^ C := by
    have hh : p + (r + A) ^ A + r + 2 ≤ (p + C) ^ C := by
      simpa [X, r, Polynomial.eval₂_pow] using hbudget p hp
    linarith [hvertical r hr]
  exact ⟨θ 0, θ 1, (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hlower⟩

theorem exists_fourier_of_stepOne_cross_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d N : ℕ} [NeZero N]
      (D : RationalFilteredNilmanifold L 1 d) {p : ℝ}, 0 ≤ p →
      ∀ T : D.Niltest (fun _ : Fin 2 => 1), T.ComplexityLE p →
      ∀ f g : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) →
      Real.exp (-p) ≤ (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, (f n * star (g (n + h))) *
        star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
      ∃ χ : AddChar (ZMod N) ℂ, Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff g χ‖ := by
  obtain ⟨C, hC, hphase⟩ := exists_stepOne_row_phase_budget
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d N _ D p hp T hT f g hf hg hmass
  obtain ⟨α, β, hcorr⟩ := hphase D hp T hT (fun h n => f n * star (g (n + h)))
    (fun shift point => by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf point)).trans (hg _)) hmass
  let u (n : ZMod N) := f n * star (character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle))
  have hu (n : ZMod N) : ‖u n‖ ≤ 1 := by
    simpa only [u, norm_mul, norm_star, norm_character, mul_one] using hf n
  have hrow (h : ZMod N) :
      ‖𝔼 n : ZMod N, (f n * star (g (n + h))) *
        star (character ((((h.val : ℝ) * α + (n.val : ℝ) * β) : ℝ) : CircleFourier.Circle))‖ =
      ‖𝔼 n : ZMod N, u n * star (g (n + h))‖ := by
    have heq : (𝔼 n : ZMod N, (f n * star (g (n + h))) *
        star (character ((((h.val : ℝ) * α + (n.val : ℝ) * β) : ℝ) : CircleFourier.Circle))) =
        star (character (((h.val : ℝ) * α : ℝ) : CircleFourier.Circle)) *
          (𝔼 n : ZMod N, u n * star (g (n + h))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      simp only [u, AddCircle.coe_add, character_add, star_mul]
      ring
    rw [heq, norm_mul, norm_star, norm_character, one_mul]
  simp only [hrow] at hcorr
  obtain ⟨χ, hχ⟩ := exists_large_fourier_of_mean_cross_correlation u g hu
  exact ⟨χ, hcorr.trans hχ⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_stepOne_scalar_phase_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d N : ℕ} [NeZero N]
      (D : RationalFilteredNilmanifold L 1 d) {p : ℝ}, 0 ≤ p →
      ∀ T : D.Niltest (fun _ : Unit => 1), T.ComplexityLE p →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 n, f n * star (T.evalCyclic N (fun _ => n))‖ →
      ∃ β : ℝ, Real.exp (-((p + C) ^ C)) ≤
        ‖𝔼 n : ZMod N, f n * star (character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle))‖ := by
  obtain ⟨C, hC, hphase⟩ := exists_stepOne_row_phase_budget
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d N _ D p hp T hT f hf hcorr
  let projection : Unit → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let U := T.linearPullbackHom projection
  have hU (h n : ZMod N) : U.eval ![(h.val : ℤ), (n.val : ℤ)] =
      T.evalCyclic N (fun _ => n) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom]
    rfl
  have hmass : Real.exp (-p) ≤ 𝔼 h : ZMod N,
      ‖𝔼 n : ZMod N, f n * star (U.eval ![(h.val : ℤ), (n.val : ℤ)])‖ := by
    simpa only [hU, Fintype.expect_const] using hcorr
  obtain ⟨α, β, hresult⟩ := hphase D hp U hT (fun _ n => f n) (fun _ => hf) hmass
  have hrow (h : ZMod N) :
      ‖𝔼 n : ZMod N, f n * star (character
        ((((h.val : ℝ) * α + (n.val : ℝ) * β) : ℝ) : CircleFourier.Circle))‖ =
      ‖𝔼 n : ZMod N, f n * star (character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle))‖ := by
    have heq : (𝔼 n : ZMod N, f n * star (character
        ((((h.val : ℝ) * α + (n.val : ℝ) * β) : ℝ) : CircleFourier.Circle))) =
        star (character (((h.val : ℝ) * α : ℝ) : CircleFourier.Circle)) *
          (𝔼 n : ZMod N, f n * star (character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      simp only [AddCircle.coe_add, character_add, star_mul]
      ring
    rw [heq, norm_mul, norm_star, norm_character, one_mul]
  exact ⟨β, by simpa only [hrow, Fintype.expect_const] using hresult⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedIdealRefinedPointwise
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)

include h

theorem AllocatedComparisonDimensions.active_outputs
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P] :
    (Fintype.card (Σ a : {a // ¬P a}, O a.val.1) : ℝ) ≤ D := by
  let emb : (Σ a : {a // ¬P a}, O a.val.1) ↪ (Σ a : LayerSamplerAxis I n, O a.1) :=
    Function.Embedding.sigmaMap (Function.Embedding.subtype (fun a => ¬P a))
      (fun a => Function.Embedding.refl (O a.val.1))
  have hc := Fintype.card_le_of_embedding emb
  exact (Nat.cast_le.mpr hc).trans h.outputs

theorem allocatedMaskPower_le_exp {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hCw : C ≤ Real.exp w) :
    C ^ Fintype.card (LayerSamplerAxis I n) ≤ Real.exp (D * w) := by
  calc
    _ ≤ (Real.exp w) ^ Fintype.card (LayerSamplerAxis I n) := pow_le_pow_left₀ hC hCw _
    _ = Real.exp ((Fintype.card (LayerSamplerAxis I n) : ℝ) * w) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.axes hw)

theorem allocatedPhysicalIdeal_error_le
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
    {T : Type*} [Fintype T] (select : T ↪ (Σ a : {a // ¬P a}, O a.val.1))
    (R : Fin m → ℝ) (hR : ∀ j, 0 ≤ R j)
    {δ : ℝ≥0} {p e w E C η ε mesh : ℝ}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e)
    (hCw : C ≤ Real.exp w)
    (hη : η ≤ physicalIdealErrorShare E (allocatedIdealVolumeEnvelope m D p))
    (hε : ε ≤ physicalIdealErrorShare E (D * w))
    (hmesh : mesh ≤ physicalIdealErrorShare E (D * w + allocatedIdealMeshEnvelope m D p e)) :
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩
    let Kp : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound *
      bound ^ Fintype.card (LayerSamplerAxis I n)
    let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬P a}, O a.val.1), R q.1.val.1)⁻¹‖₊ *
      (affineProductProfileLip (Σ a : {a // ¬P a}, O a.val.1) δ *
        NNReal.mk (Real.exp p) (Real.exp_pos p).le)
    let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O p))
      (Real.exp p * (partitionedIdealRadius α m + 1)))
    (2 * Real.exp (allocatedJetSupportLog (G := G) B α O p) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * η +
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
          ((2 * (Ro : ℝ) + 2) ^ Fintype.card T * ((Kp : ℝ) + Ki) * mesh)) ≤
      Real.exp (-E) := by
  have hc := allocatedIdealGridAllowance_le_exp B h hp select
    (fun q => R q.1.val.1) (fun q => hR q.1.val.1) he
    (h.active_outputs B P) (fun q => hRi q.1.val.1) hδ
  dsimp only at hc ⊢
  have herr := physicalIdeal_three_errors_le
    (by positivity)
    (pow_nonneg hC (Fintype.card (LayerSamplerAxis I n)))
    (mixedOutputGridAllowance_nonneg select (NNReal.coe_nonneg _) (by positivity))
    (allocatedCoefficientErrorVolume_le_exp B h hp)
    (allocatedMaskPower_le_exp B h hC hw hCw) hc hη hε hmesh
  simpa only [mixedOutputGridAllowance, mul_assoc] using herr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def allocatedPhysicalIdealLengthEnvelope {A : Type*} [Semiring A]
    (m : ℕ) (D p e w E : A) : A :=
  allocatedTestLengthEnvelope m D p (E + 3) +
    (E + D * w + allocatedIdealMeshEnvelope m D p e + 3)

theorem allocatedPhysicalIdealLengthEnvelope_nonneg (m : ℕ) {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ allocatedPhysicalIdealLengthEnvelope m D p e w E := by
  have ht := allocatedTestLengthEnvelope_nonneg m hD hp (show 0 ≤ E + 3 by positivity)
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  unfold allocatedPhysicalIdealLengthEnvelope allocatedIdealMeshEnvelope
  positivity

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D p e w E : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)
variable (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)

include h hp he hw hE

theorem allocatedPhysicalIdealLengthEnvelope_bounds :
    allocatedJointLengthLog (G := G) B α O p
        (E + allocatedIdealVolumeEnvelope m D p + 3) ≤
      allocatedPhysicalIdealLengthEnvelope m D p e w E ∧
    E + D * w + allocatedIdealMeshEnvelope m D p e + 3 ≤
      allocatedPhysicalIdealLengthEnvelope m D p e w E := by
  have hD := h.nonneg
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  have hm : 0 ≤ E + D * w + allocatedIdealMeshEnvelope m D p e + 3 := by
    unfold allocatedIdealMeshEnvelope; positivity
  have ht := allocatedTestLengthEnvelope_nonneg m hD hp (show 0 ≤ E + 3 by positivity)
  have heq : E + allocatedIdealVolumeEnvelope m D p + 3 =
      allocatedTestEnvelope m D p (E + 3) := by
    unfold allocatedIdealVolumeEnvelope allocatedTestEnvelope
    ring
  constructor
  · apply (allocatedJointLengthLog_le_envelope B h hp
      (show 0 ≤ E + allocatedIdealVolumeEnvelope m D p + 3 by
        unfold allocatedIdealVolumeEnvelope; positivity)).trans
    rw [heq]
    change allocatedTestLengthEnvelope m D p (E + 3) ≤
      allocatedTestLengthEnvelope m D p (E + 3) + _
    exact le_add_of_nonneg_right hm
  · exact le_add_of_nonneg_left ht

theorem allocatedPhysicalIdealLength_spec (degree : ℕ) {S : ℝ}
    (hS : Real.exp (allocatedPhysicalIdealLengthEnvelope m D p e w E) ≤ S) :
    Real.exp (allocatedJointLengthLog (G := G) B α O p
        (E + allocatedIdealVolumeEnvelope m D p + 3)) ≤ S ∧
    1 / S ^ (degree + 1) ≤
      physicalIdealErrorShare E (D * w + allocatedIdealMeshEnvelope m D p e) := by
  have hb := allocatedPhysicalIdealLengthEnvelope_bounds B h hp he hw hE
  have hD := h.nonneg
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  refine ⟨(Real.exp_le_exp.mpr hb.1).trans hS, ?_⟩
  apply physicalIdealErrorShare_scale_mesh degree hE
    (show 0 ≤ D * w + allocatedIdealMeshEnvelope m D p e by
      unfold allocatedIdealMeshEnvelope; positivity)
  have heq : E + (D * w + allocatedIdealMeshEnvelope m D p e) + 3 =
      E + D * w + allocatedIdealMeshEnvelope m D p e + 3 := by ring
  rw [heq]
  exact (Real.exp_le_exp.mpr hb.2).trans hS

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def allocatedIdealScaleInput {A : Type*} [Semiring A]
    (m : ℕ) (D p e w E : A) : A :=
  D + p + allocatedPhysicalIdealLengthEnvelope m D p e w E + 1

def allocatedIdealScaleLog {A : Type*} [Semiring A]
    (m : ℕ) (D p e w E : A) : A :=
  let Q := allocatedIdealScaleInput m D p e w E
  (1 + Q ^ 2) * (5 * Q + 49)

theorem allocatedIdealScaleInput_bounds (m : ℕ) {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    let L := allocatedPhysicalIdealLengthEnvelope m D p e w E
    let Q := allocatedIdealScaleInput m D p e w E
    0 ≤ L ∧ 0 ≤ Q ∧ D ≤ Q ∧ p ≤ Q ∧ L + 1 ≤ Q ∧
      Q ≤ allocatedIdealScaleLog m D p e w E := by
  have hL := allocatedPhysicalIdealLengthEnvelope_nonneg m hD hp he hw hE
  have hQ : 0 ≤ allocatedIdealScaleInput m D p e w E := by
    unfold allocatedIdealScaleInput
    positivity
  refine ⟨hL, hQ, ?_, ?_, ?_, le_allocatedScaleLog hQ⟩
  all_goals dsimp only [allocatedIdealScaleInput]; linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem AllocatedComparisonDimensions.integer_axes {D : ℝ}
    (h : AllocatedComparisonDimensions (G := G) B α O D) (j : Fin m) :
    (n j : ℝ) ≤ D := by
  have hi : Function.Injective (fun i : Fin (n j) =>
      (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) := by
    intro a b hab
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Sum.inr.injEq] using hab
  have hc := Fintype.card_le_of_injective _ hi
  exact (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using hc)).trans h.axes

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedIdealScale (D p e w E : ℝ) :
    LayerSamplerScale (G := G) B U basis R σ :=
  selectedLayerSamplerScale B U basis R σ hR hσ
    ⌈Real.exp (allocatedPhysicalIdealLengthEnvelope m D p e w E)⌉₊

theorem allocatedIdealScale_lower (D p e w E : ℝ) :
    Real.exp (allocatedPhysicalIdealLengthEnvelope m D p e w E) ≤
      ((allocatedIdealScale (G := G) B U basis hR hσ D p e w E).value : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (selectedLayerSamplerScale_bounds B U basis R σ hR hσ _).1)

theorem allocatedIdealScale_upper {D p e w E : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) :
    ((allocatedIdealScale (G := G) B U basis hR hσ D p e w E).value : ℝ) ≤
      Real.exp (allocatedIdealScaleLog m D p e w E) := by
  obtain ⟨hL, hQ, hDQ, hpQ, hLQ, _⟩ :=
    allocatedIdealScaleInput_bounds m hdim.nonneg hp he hw hE
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (allocatedIdealScaleInput m D p e w E) :=
    (hdim.profile.trans hDQ).trans (by linarith [Real.add_one_le_exp (allocatedIdealScaleInput m D p e w E)])
  have hL₀ : (⌈Real.exp (allocatedPhysicalIdealLengthEnvelope m D p e w E)⌉₊ : ℝ) ≤
      Real.exp (allocatedIdealScaleInput m D p e w E) :=
    (natCeil_le_exp_succ_of_le hL le_rfl).trans (Real.exp_le_exp.mpr hLQ)
  exact selectedLayerSamplerScale_exp_bound B U basis R σ hR hσ _ hQ
    (hdim.degree.trans hDQ) (fun j => (hdim.integer_axes B j).trans hDQ)
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpQ))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpQ))
    (fun j => (hdim.coefficients j).trans hDQ) hA hL₀

theorem allocatedIdealScale_ready {D p e w E : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    let S := allocatedIdealScale (G := G) B U basis hR hσ D p e w E
    Real.exp (allocatedJointLengthLog (G := G) B α O p
        (E + allocatedIdealVolumeEnvelope m D p + 3)) ≤ S.value ∧
      1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤
        physicalIdealErrorShare E (D * w + allocatedIdealMeshEnvelope m D p e) :=
  allocatedPhysicalIdealLength_spec B hdim hp he hw hE (layerTailDegree m)
    (allocatedIdealScale_lower B U basis hR hσ D p e w E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedPhysicalIdealLengthEnvelope_ge_parameter (m : ℕ) {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    p ≤ allocatedPhysicalIdealLengthEnvelope m D p e w E := by
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  have hr : p ≤ allocatedIdealRadiusEnvelope m D p := by
    have hm : 0 ≤ ((m + 1 : ℕ) : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
    unfold allocatedIdealRadiusEnvelope
    norm_cast at hm ⊢
    linarith
  have hpg := hr.trans (allocatedIdealGridEnvelope_bounds m hD hp he).1
  have hmesh : p ≤ allocatedIdealMeshEnvelope m D p e := by
    have hd : 0 ≤ D * (allocatedIdealGridEnvelope m D p e + 4) := by positivity
    unfold allocatedIdealMeshEnvelope
    linarith
  have ht := allocatedTestLengthEnvelope_nonneg m hD hp (show 0 ≤ E + 3 by positivity)
  have hdw : 0 ≤ D * w := mul_nonneg hD hw
  unfold allocatedPhysicalIdealLengthEnvelope
  linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedIdealScale_principal_profile_le {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hRP : ∀ j, R j ≤ Real.exp p) (j : Fin m) (i : Fin (n j)) :
    principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) ≤
      ((allocatedIdealScale (G := G) B U basis hR hσ D p e w E).value : ℝ) := by
  have hprofile : principalProfileSize (R j)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) ≤ R j := by
    unfold principalProfileSize
    apply div_le_self (hR j).le
    have hc : (0 : ℝ) ≤ Finset.card (layerIntegerPrincipalSlots (G := G) B j i) := Nat.cast_nonneg _
    linarith
  exact hprofile.trans ((hRP j).trans
    ((Real.exp_le_exp.mpr (allocatedPhysicalIdealLengthEnvelope_ge_parameter m hD hp he hw hE)).trans
      (allocatedIdealScale_lower B U basis hR hσ D p e w E)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedIdealMeshEnvelope_ge_input (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) :
    p ≤ allocatedIdealMeshEnvelope m D p e := by
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have hproxy : 0 ≤ allocatedProxyLipEnvelope m D p := by
    unfold allocatedProxyLipEnvelope
    positivity
  have hideal : 0 ≤ allocatedIdealLipEnvelope D p e := by
    unfold allocatedIdealLipEnvelope
    positivity
  have hrest : 0 ≤ allocatedSupportEnvelope m D p + (m + 1 : ℕ) * D + 2 +
      allocatedProxyLipEnvelope m D p + allocatedIdealLipEnvelope D p e + 1 := by positivity
  have hgrid : p ≤ allocatedIdealGridEnvelope m D p e := by
    dsimp only [allocatedIdealGridEnvelope, allocatedIdealRadiusEnvelope]
    push_cast at hrest
    linarith
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  have hfront : 0 ≤ D * (allocatedIdealGridEnvelope m D p e + 4) := by positivity
  unfold allocatedIdealMeshEnvelope
  linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedIdeal_refined_length_bound {D p e w E T : ℝ} (N : ℕ)
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hstride : (N : ℝ) * T ≤ p) :
    allocatedRefinedJointLengthLog (G := G) B α O p
      (E + allocatedIdealVolumeEnvelope m D p + 3) ((m + 1 : ℕ) * p + N * T) ≤
      allocatedPhysicalIdealLengthEnvelope m D p e w E := by
  have hD := hdim.nonneg
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hvol : 0 ≤ allocatedIdealVolumeEnvelope m D p := by
    unfold allocatedIdealVolumeEnvelope
    positivity
  have hjoint := allocatedJointLengthLog_le_envelope B hdim hp
    (show 0 ≤ E + allocatedIdealVolumeEnvelope m D p + 3 by positivity)
  have heq : E + allocatedIdealVolumeEnvelope m D p + 3 =
      allocatedTestEnvelope m D p (E + 3) := by
    unfold allocatedIdealVolumeEnvelope allocatedTestEnvelope
    ring
  rw [heq] at hjoint
  have hmesh := hstride.trans (allocatedIdealMeshEnvelope_ge_input m hD hp he)
  have hDw : 0 ≤ D * w := mul_nonneg hD hw
  apply (allocatedRefinedJointLengthLog_stride_cost (G := G) B α O p
    (E + allocatedIdealVolumeEnvelope m D p + 3) N hT).trans
  change _ ≤ allocatedTestLengthEnvelope m D p (E + 3) + _
  change _ ≤ allocatedTestLengthEnvelope m D p (E + 3) at hjoint
  rw [heq]
  linarith

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedIdealScale_refined_threshold {D p e w E T : ℝ} (N : ℕ)
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hstride : (N : ℝ) * T ≤ p) :
    Real.exp (allocatedRefinedJointLengthLog (G := G) B α O p
      (E + allocatedIdealVolumeEnvelope m D p + 3) ((m + 1 : ℕ) * p + N * T)) ≤
      ((allocatedIdealScale (G := G) B U b hR hσ D p e w E).value : ℝ) :=
  (Real.exp_le_exp.mpr (allocatedIdeal_refined_length_bound B N hdim hp he hw hE hT hstride)).trans
    (allocatedIdealScale_lower B U b hR hσ D p e w E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable {D p e w E : ℝ}

theorem allocatedIdealScale_refined_pointwise
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp p)
    (hRP : ∀ j, R j ≤ Real.exp p) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) :
    let S := allocatedIdealScale (G := G) B U b hR hσ D p e w E
    let grid := allocatedGridAxis (I := I) U b S.value
    let sides := allocatedPrincipalSides B U b S
    ∀ (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
    {M : ℕ} (_hM : 0 < M) (_hMP : (M : ℝ) ≤ Real.exp p)
    (selection : α ↪ G) (_hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (_hq : Fintype.card α ≤ m + 1) (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j z, (rows j z).card ≤ j.val + 1) (hσ1 : ∀ j, σ j ≤ 1)
    {N : ℕ} {T : ℝ} (_hT : 0 ≤ T) (_hstride : (N : ℝ) * T ≤ p)
    (modulus : ℕ)
    (_hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
    (refined : ℕ) (hRefined : 0 < refined)
    (_hbound : (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * p + N * T))
    (u : PrincipalAxisTuples (α := α) grid sides)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined)
    (hsize : ∀ a, (Fintype.card α + 1) * refined ≤
      principalAxisLength (fun a => ¬grid a) sides a)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (_hr : ∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j),
    ∀ z : AllocatedLongJetRows B U b S O,
      |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
          (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
            allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤
          physicalIdealErrorShare E (allocatedIdealVolumeEnvelope m D p) := by
  intro S grid sides x rows M hM hMP selection hx hq hinj hrows hσ1 N T hT hstride
    modulus hperiod s hA hi refined hRefined hbound u r hsize residue hr
  have hs := allocatedSupportEnvelope_nonneg m hdim.nonneg hp
  have hD := hdim.nonneg
  have hvol : 0 ≤ allocatedIdealVolumeEnvelope m D p := by
    unfold allocatedIdealVolumeEnvelope
    positivity
  exact allocatedFixedKernel_refined_pointwise (P := p)
    (E := E + allocatedIdealVolumeEnvelope m D p + 3) (T := (m + 1 : ℕ) * p + N * T)
    (η := physicalIdealErrorShare E (allocatedIdealVolumeEnvelope m D p))
    B U b hR hσ S x rows hM selection hx hq hinj hrows hσ1
    hp (by positivity) (by positivity)
    (physicalIdealErrorShare_pos _ _) (physicalIdealErrorShare_le_one hE hvol)
    hMP hRP hRi hσi hcount (physicalIdealErrorShare_inv _ _).le
    (allocatedIdealScale_refined_threshold B U b hR hσ N hdim hp he hw hE hT hstride)
    modulus hperiod s hA hi refined hRefined hbound u r hsize residue hr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedGoodKernelSpatialDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_prescribed_spatial_density {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedJointLengthLog (G := G) B α O P E) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus),
      let : NeZero modulus := ⟨hm.ne'⟩
      modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*modulus ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel modulus reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S modulus hm r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
        {K : Fin m → Type*} [∀ j, Fintype (K j)]
        (bW : ∀ j, Module.Basis (K j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides → EuclideanJetLayers U O → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
            (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w)) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))
        {D N : Type*} [Fintype D] [Fintype N] [DecidableEq N]
        (c : D → N → ℤ) (index : D → N → PrincipalTupleIndex B (layerSamplerDegree I n))
        (spatialRoot : G → ℤ) (_hroot : ∀ j, |spatialRoot j| ≤ (S.value : ℤ))
        (H : D → ℝ) (Q : D → N → ℝ) (hH : ∀ t, 0 < H t) (hQ : ∀ t j, 0 < Q t j)
        {ρ ξ mesh : ℝ} (_hξ0 : 0 ≤ ξ) (_hξ1 : ξ ≤ 1)
        (_hwidth : ∀ t j, ((|c t j| : ℤ)+(sides (index t j) : ℤ) : ℝ)*Q t j ≤ ξ*H t)
        (_hρ : 0 < ρ) (_hscale : ∀ t, ρ ≤ H t/S.value) (_hscaleQ : ∀ t j, ρ ≤ Q t j)
        (_hmeshSize : smoothSpatialMeshThreshold α G N S.value ≤ ρ) (_hmesh : 0 < mesh)
        (tv : Finset (D → (Unit ⊕ α) → ℤ))
        (_htv : ∀ v ∈ tv, ∀ t i, |((spatialStar (v t) i : ℤ) : ℝ)/H t| ≤ 1)
        (point : (D → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
        (test : (D → (Unit ⊕ α) → ℤ) → ℂ) (_htest : ∀ v ∈ tv, ‖test v‖ ≤ 1)
        (cap : (D → (Unit ⊕ α) → ℤ) → ℝ)
        (_hcap : ∀ w, (allocatedLongResidueWeights B U b S modulus hm r hsize).weight w ≠ 0 →
          ∀ v ∈ tv, g w (point v) ≤ cap v)
        {Z : ℝ} (_hZ : 0 < Z),
        let hSpatialPivot := goodScalarKernelTuple_spatial_det_ne_zero selection x spatialRoot
          (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
        let spatialScale := (∏ t, ∏ _i : Unit ⊕ α, H t : ℝ)
        let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
        let chart := mixedCoveredJetChart U o b hb bW d
        let region := mixedCoveredJetRegion (O := O) (E := K) U o b d
          (fun j _ => standardLatticeClosedQuarterBox (J j))
        let spatialProxy := fun v => allocatedSpatialProxy B U b S u c index x spatialRoot selection
          hSpatialPivot H hH modulus r mesh v / (spatialScale : ℂ)
        let δ := smoothVectorSpatialError D N selection M S.value modulus ρ ξ mesh / spatialScale
        let proxy := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O K n d =>
          allocatedCoveredFixedFactor B U b hR hσ S x u reference rows K d z.1 z.2 *
            (allocatedLongJetProxy B U b S x u rows s hA modulus residue
              (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
        let error := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O K n d =>
          allocatedCoveredFixedFactor B U b hR hσ S x u reference rows K d z.1 z.2 * (η / coefficientScale))
        ‖(allocatedLongResidueWeights B U b S modulus hm r hsize).complexMean
          (fun w => ∑ v : tv, test v.val *
            (((allocatedSpatialOutputLaw B U b S u c index x spatialRoot H Q hH hQ w v.val).toReal : ℂ) *
              (g w (point v.val) : ℂ))) / (Z : ℂ) -
          (∑ v : tv, test v.val * (spatialProxy v.val * (proxy (point v.val) : ℂ))) / (Z : ℂ)‖ ≤
          (∑ v : tv, (δ * cap v.val + ‖spatialProxy v.val‖ * error (point v.val))) / Z := by
  obtain ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, hsize, hdata⟩ :=
    allocatedGoodKernel_prescribed_spatial_data B U b hR hσ S x rows hM selection hx
      hq hinj hrows hσ1 hP hE hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  let : NeZero modulus := ⟨hm.ne'⟩
  refine ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, hsize, ?_⟩
  intro u r
  obtain ⟨reference, residue, href, hr, hpoint⟩ := hdata u r
  refine ⟨reference, residue, href, hr, ?_⟩
  intro _ _ _ _ hb o C hC hchart hsmall K _ bW d _ μ _ _ ν _ _ g hg hg0 hlaw
    D N _ _ _ c index spatialRoot hroot H Q hH hQ ρ ξ mesh hξ0 hξ1 hwidth hρ hscale hscaleQ hmeshSize hmesh
    tv htv point test htest cap hcap Z hZ hSpatialPivot
  exact allocatedSpatialLaw_density_comparison B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw c index spatialRoot selection hSpatialPivot H Q hH hQ
    hM hx hroot modulus hm (hspatial spatialRoot) r hsize reference href hperiod residue hpoint
    hξ0 hξ1 hwidth hρ hscale hscaleQ hmeshSize hmesh tv htv point test htest cap hcap hZ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedActualProfileBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem diagonalProfileCap_le_exp {Q : Type*} [Fintype Q]
    (R : Q → ℝ) (hR : ∀ q, 0 ≤ R q) {D p e : ℝ} {δ : ℝ≥0}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hcard : (Fintype.card Q : ℝ) ≤ D)
    (hRi : ∀ q, (R q)⁻¹ ≤ Real.exp p) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e) :
    (‖(∏ q, R q)⁻¹‖₊ * δ⁻¹ ^ Fintype.card Q : ℝ≥0) ≤ Real.exp (D * (p + e)) := by
  have hJ : ‖(∏ q, R q)⁻¹‖ ≤ Real.exp (D * p) :=
    (inverseProduct_norm_le_exp R hR hRi).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard hp))
  have hpow : ((δ : ℝ)⁻¹) ^ Fintype.card Q ≤ Real.exp (D * e) :=
    pow_le_exp_mul_of_le_exp (inv_nonneg.mpr δ.coe_nonneg) hδ he _ hcard
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, coe_nnnorm]
  calc
    _ ≤ Real.exp (D * p) * Real.exp (D * e) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedActualProfileInput {A : Type*} [Semiring A] (m : ℕ) (D p e g s : A) : A :=
  D + p + g + (layerTailDegree m + 1 : ℕ) * s +
    D * allocatedDensityEnvelope m D p + D * (p + e) +
    allocatedProxyLipEnvelope m D p + allocatedIdealLipEnvelope D p e

theorem allocatedActualProfileInput_bounds (m : ℕ) {D p e g s : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    let T := allocatedActualProfileInput m D p e g s
    0 ≤ T ∧ D ≤ T ∧ p ≤ T ∧ g ≤ T ∧ (layerTailDegree m + 1 : ℕ) * s ≤ T ∧
      D * allocatedDensityEnvelope m D p ≤ T ∧ D * (p + e) ≤ T ∧
      allocatedProxyLipEnvelope m D p ≤ T ∧ allocatedIdealLipEnvelope D p e ≤ T := by
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have hdc : 0 ≤ D * allocatedDensityEnvelope m D p := mul_nonneg hD hd
  have hic : 0 ≤ D * (p + e) := by positivity
  have hsc : 0 ≤ ((layerTailDegree m + 1 : ℕ) : ℝ) * s := by positivity
  have hpl : 0 ≤ allocatedProxyLipEnvelope m D p := by unfold allocatedProxyLipEnvelope; positivity
  have hil : 0 ≤ allocatedIdealLipEnvelope D p e := by unfold allocatedIdealLipEnvelope; positivity
  dsimp only [allocatedActualProfileInput]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

include h

theorem allocatedActualProfile_fourier_budget
    {p e g s δF : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (hR : ∀ j, 0 ≤ R j) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    {δ : ℝ≥0} (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp g)
    (hS : (S.value : ℝ) ≤ Real.exp s)
    (C V : Fin m → ℝ≥0) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hδF : δF⁻¹ ≤ Real.exp p) :
    let active := {a // ¬allocatedGridAxis (I := I) U b S.value a}
    let output := Σ a : active, O a.val.1
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩
    let Cp : ℝ≥0 := bound ^ Fintype.card (LayerSamplerAxis I n)
    let Ci : ℝ≥0 := ‖(∏ q : output, R q.1.val.1)⁻¹‖₊ * δ⁻¹ ^ Fintype.card output
    let Kp : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound *
      bound ^ Fintype.card (LayerSamplerAxis I n)
    let Ki : ℝ≥0 := ‖(∏ q : output, R q.1.val.1)⁻¹‖₊ *
      (affineProductProfileLip output δ * NNReal.mk (Real.exp p) (Real.exp_pos p).le)
    let T := allocatedActualProfileInput m D p e g s
    let L := allocatedProfileFourierInput T
    let Q := allocatedProfileFourierOutput T
    0 ≤ L ∧ p ≤ Q ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧
      δF⁻¹ ≤ Real.exp L ∧
      (allocatedProfileErrorLip B U b S (O := O) A Cp Ci Kp Ki C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp Q ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := O) A Cp Ci V ≤ Real.exp Q := by
  dsimp only
  obtain ⟨hT, hDT, hpT, hgT, hsT, hcpT, hciT, hkpT, hkiT⟩ :=
    allocatedActualProfileInput_bounds m h.nonneg hp he hg hs
  have hcp : (Real.exp (allocatedDensityLog (G := G) B α O p)) ^ Fintype.card (LayerSamplerAxis I n) ≤
      Real.exp (D * allocatedDensityEnvelope m D p) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right h.axes (allocatedDensityLog_bounds (G := G) B α O hp).1).trans
      (mul_le_mul_of_nonneg_left (allocatedDensityLog_le_envelope B h hp) h.nonneg)
  have hci := diagonalProfileCap_le_exp
    (fun q : (Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) => R q.1.val.1)
    (fun q => hR q.1.val.1) hp he (h.active_outputs B _) (fun q => hRi q.1.val.1) hδ
  have hki := diagonalProfileLip_le_exp
    (fun q : (Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) => R q.1.val.1)
    (fun q => hR q.1.val.1) hp he (h.active_outputs B _) h.profile (fun q => hRi q.1.val.1) hδ
  have hk : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp (allocatedActualProfileInput m D p e g s) := by
    calc
      _ ≤ Real.exp s ^ (layerTailDegree m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS _
      _ = Real.exp ((layerTailDegree m + 1 : ℕ) * s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsT
  have hbudget := allocatedProfileError_fourier_budget B U b S A
    ((⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩ : ℝ≥0) ^
      Fintype.card (LayerSamplerAxis I n)) _ _ _ C V hT
    (h.degree.trans hDT) (h.axes.trans hDT) (h.outputs.trans hDT)
    (fun j => (h.rows j).trans hDT) (fun j => (hJ j).trans hDT)
    (hA.trans (Real.exp_le_exp.mpr hgT)) hk
    (fun j => (hC j).trans (Real.exp_le_exp.mpr hpT))
    (fun j => (hV j).trans (Real.exp_le_exp.mpr hpT))
    (hcp.trans (Real.exp_le_exp.mpr hcpT))
    (hci.trans (Real.exp_le_exp.mpr hciT))
    ((allocatedProxyLip_le_exp B h hp).trans (Real.exp_le_exp.mpr hkpT))
    (hki.trans (Real.exp_le_exp.mpr hkiT))
    (hδF.trans (Real.exp_le_exp.mpr hpT))
  exact ⟨hbudget.1, hpT.trans hbudget.2.1, hbudget.2.2⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedReferenceIdealBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def physicalIdealSmoothingLog (h : D → ℕ) (A T : ℝ≥0) (E W : ℝ) : ℝ :=
  2 * booleanRegularizationInputLog (B := B) (O := O) (α := α) h
    (unitProfileCoefficientLog (B := B) A T) (E + W + 4) + 2

noncomputable def physicalIdealTailLog (G Z : Type*) [Fintype G] [Fintype Z]
    (h : D → ℕ) (A T : ℝ≥0) (degree : ℕ) (E W : ℝ) : ℝ :=
  6 * booleanMassInputLog (B := B) (O := O) (α := α) h degree
    (unitProfileCoefficientLog (B := B) A T) (E + W + 4)
    (samplerParameterLog G Z α (B := B) h) + 8

theorem physicalIdealSmoothingLog_nonneg (h : D → ℕ) (A T : ℝ≥0)
    {E W : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) :
    0 ≤ physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T E W := by
  have hb := booleanRegularizationInputLog_nonneg (B := B) (O := O) (α := α) h
    (unitProfileCoefficientLog_nonneg (B := B) A T) (show 0 ≤ E + W + 4 by positivity)
  unfold physicalIdealSmoothingLog
  positivity

theorem physicalIdealTailLog_nonneg (G Z : Type*) [Fintype G] [Fintype Z]
    (h : D → ℕ) (A T : ℝ≥0) (degree : ℕ)
    {E W : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) :
    0 ≤ physicalIdealTailLog (B := B) (O := O) (α := α) G Z h A T degree E W := by
  have hb := booleanMassInputLog_nonneg (B := B) (O := O) (α := α) h degree
    (unitProfileCoefficientLog_nonneg (B := B) A T) (show 0 ≤ E + W + 4 by positivity)
    (samplerParameterLog_nonneg (B := B) G Z α h)
  unfold physicalIdealTailLog
  positivity

theorem physicalIdeal_smoothing_inverse_le_exp [DecidableEq α] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (A T : ℝ≥0)
    {E W : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) :
    (booleanRegularizationRadius (B := B) (O := O) (α := α) h
      (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
      A T (physicalIdealErrorShare E W / 2))⁻¹ ≤
      Real.exp (physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T E W) :=
  uniformProfileRadius_inverse_le_exp h hh A T
    (div_pos (physicalIdealErrorShare_pos E W) (by norm_num))
    (by positivity) (physicalIdealErrorShare_half_inverse_le E W)

theorem physicalIdeal_tail_inverse_le_exp [DecidableEq α] [∀ d, Nonempty (O d)]
    (G Z : Type*) [Fintype G] [Fintype Z]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (A T : ℝ≥0) (degree : ℕ)
    {E W : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) :
    (booleanMassPerturbationScale (B := B) (O := O) (α := α)
      (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h
      (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
      A T degree 1 (physicalIdealErrorShare E W / 2))⁻¹ ≤
      Real.exp (physicalIdealTailLog (B := B) (O := O) (α := α) G Z h A T degree E W) :=
  uniformProfileScale_inverse_le_exp G Z α h hh A T degree
    (div_pos (physicalIdealErrorShare_pos E W) (by norm_num))
    (by positivity) (physicalIdealErrorShare_half_inverse_le E W)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedErrorPrimitiveLog {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  let D := allocatedComparisonDimension m p
  D + D ^ 3 + (layerTailDegree m + 1 : ℕ) * p + D ^ 3 * ((m + 1 : ℕ) * p)

theorem allocatedErrorPrimitiveLog_bounds (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let D := allocatedComparisonDimension m p
    let T := allocatedErrorPrimitiveLog m p
    0 ≤ T ∧ p ≤ T ∧ D ≤ T ∧ D ^ 3 ≤ T ∧
      (layerTailDegree m + 1 : ℕ) * p ≤ T ∧ D ^ 3 * ((m + 1 : ℕ) * p) ≤ T := by
  obtain ⟨hD, _, hpD, _⟩ := allocatedComparisonDimension_bounds m hp
  have hD3 : 0 ≤ (allocatedComparisonDimension m p) ^ 3 := pow_nonneg hD _
  have hS : 0 ≤ ((layerTailDegree m + 1 : ℕ) : ℝ) * p := by positivity
  have hA : 0 ≤ (allocatedComparisonDimension m p) ^ 3 * ((m + 1 : ℕ) * p) := by positivity
  dsimp only [allocatedErrorPrimitiveLog]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedErrorPrimitive_constants
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1))
    (η : ℝ≥0) (C V : Fin m → ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hη : η ≤ 1) (hM : (M : ℝ) ≤ Real.exp p) (hS : (S.value : ℝ) ≤ Real.exp p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p) :
    let T := allocatedErrorPrimitiveLog m p
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period)
    (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ T ∧
      (allocatedErrorKernelCap B U b S (O := O) η A V : ℝ) ≤ Real.exp (allocatedErrorKernelLog T) ∧
      (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp (allocatedErrorKernelLog T) := by
  let D := allocatedComparisonDimension m p
  let T := allocatedErrorPrimitiveLog m p
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  obtain ⟨hT, hpT, hDT, hD3T, hST, hAT⟩ := allocatedErrorPrimitiveLog_bounds m hp
  have hpD : p ≤ D := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hQD (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ D :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans ((hJ j).trans hpD)
  have hper : (period : ℝ) ≤ Real.exp ((m + 1 : ℕ) * p) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
      _ ≤ Real.exp p ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul p (m + 1)).symm
  have hA : (Real.toNNReal (coefficientDeckPeriodCap O Q period) : ℝ) ≤ Real.exp T := by
    rw [Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
    exact (coefficientDeckPeriodCap_exp_bound O Q period hd.nonneg (by positivity)
      hd.degree hd.rows hQD hper).trans (Real.exp_le_exp.mpr hAT)
  have hK : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp p ^ (layerTailDegree m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS _
      _ = Real.exp ((layerTailDegree m + 1 : ℕ) * p) :=
        (Real.exp_nat_mul p (layerTailDegree m + 1)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hST
  have he := Real.exp_le_exp.mpr hpT
  exact ⟨(jetAmbientIndex_card_le O J hd.nonneg hd.degree hd.rows
    (fun j => (hJ j).trans hpD)).trans hD3T,
    allocatedErrorKernel_exp_bounds B U b S η _ C V hT (hd.degree.trans hDT)
      (hd.axes.trans hDT) (hd.outputs.trans hDT) (fun j => (hd.rows j).trans hDT)
      (fun j => (hJ j).trans hpT) hη hA hK (fun j => (hC j).trans he) (fun j => (hV j).trans he)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

def allocatedProfileGainLog {A : Type*} [Semiring A] (m : ℕ) (D p w : A) : A :=
  D ^ 3 * ((m + 1 : ℕ) * p) + D * w

theorem allocatedProfileGainLog_nonneg (m : ℕ) {D p w : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    0 ≤ allocatedProfileGainLog m D p w := by
  unfold allocatedProfileGainLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)

include h

theorem allocatedProfileGain_le_exp {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ D)
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1)) (Cm : ℝ≥0)
    {p w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hM : (M : ℝ) ≤ Real.exp p) (hCm : (Cm : ℝ) ≤ Real.exp w) :
    (Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      Cm ^ Fintype.card (LayerSamplerAxis I n) : ℝ≥0) ≤
      Real.exp (allocatedProfileGainLog m D p w) := by
  have hper : (period : ℝ) ≤ Real.exp ((m + 1 : ℕ) * p) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
      _ ≤ Real.exp p ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul p (m + 1)).symm
  have hd := coefficientDeckPeriodCap_exp_bound O Q period h.nonneg (by positivity)
    h.degree h.rows hQ hper
  have hm := allocatedMaskPower_le_exp B h Cm.coe_nonneg hw hCm
  simp only [NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
  exact (mul_le_mul hd hm (pow_nonneg Cm.coe_nonneg _) (Real.exp_pos _).le).trans_eq
    ((Real.exp_add _ _).symm)

theorem allocatedProfileError_mass_budget
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
    {T : Type*} [Fintype T] (select : T ↪ (Σ a : {a // ¬P a}, O a.val.1))
    (R : Fin m → ℝ) (hR : ∀ j, 0 ≤ R j)
    {δ : ℝ≥0} {p e gain E A ε mesh : ℝ}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hA : 0 ≤ A)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e)
    (hAg : A ≤ Real.exp gain)
    (hε : ε ≤ physicalIdealErrorShare E gain)
    (hmesh : mesh ≤ physicalIdealErrorShare E (gain + allocatedIdealMeshEnvelope m D p e)) :
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩
    let Kp : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound *
      bound ^ Fintype.card (LayerSamplerAxis I n)
    let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬P a}, O a.val.1), R q.1.val.1)⁻¹‖₊ *
      (affineProductProfileLip (Σ a : {a // ¬P a}, O a.val.1) δ *
        NNReal.mk (Real.exp p) (Real.exp_pos p).le)
    let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O p))
      (Real.exp p * (partitionedIdealRadius α m + 1)))
    A * (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
      ((2 * (Ro : ℝ) + 2) ^ Fintype.card T * ((Kp : ℝ) + Ki) * mesh)) ≤ Real.exp (-E) := by
  have hc := allocatedIdealGridAllowance_le_exp B h hp select
    (fun q => R q.1.val.1) (fun q => hR q.1.val.1) he
    (h.active_outputs B P) (fun q => hRi q.1.val.1) hδ
  dsimp only at hc ⊢
  have herr := physicalIdeal_three_errors_le
    (a := 0) (η := 0) (V := 0)
    (by norm_num) hA
    (mixedOutputGridAllowance_nonneg select (NNReal.coe_nonneg _) (by positivity))
    (by positivity) hAg hc (physicalIdealErrorShare_pos E 0).le hε hmesh
  simpa only [zero_mul, zero_add, mixedOutputGridAllowance, mul_assoc] using herr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedSiteErrorPrimitiveLog {A : Type*} [Semiring A]
    (m : ℕ) (p w v : A) : A :=
  allocatedErrorPrimitiveLog m p + allocatedComparisonDimension m p * w + v

theorem allocatedSiteErrorPrimitiveLog_bounds (m : ℕ) {p w v : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    let D := allocatedComparisonDimension m p
    let T := allocatedSiteErrorPrimitiveLog m p w v
    0 ≤ T ∧ p ≤ T ∧ D ≤ T ∧ D ^ 3 ≤ T ∧
      (layerTailDegree m + 1 : ℕ) * p ≤ T ∧
      allocatedProfileGainLog m D p w + v ≤ T := by
  obtain ⟨hbase, hpbase, hDbase, hD3base, hSbase, hAbase⟩ :=
    allocatedErrorPrimitiveLog_bounds m hp
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hmask : 0 ≤ allocatedComparisonDimension m p * w := mul_nonneg hD hw
  dsimp only [allocatedSiteErrorPrimitiveLog, allocatedProfileGainLog]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedSiteErrorPrimitive_constants
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1))
    (η CM Cf : ℝ≥0) (C V : Fin m → ℝ≥0) {p w v : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hη : η ≤ 1) (hM : (M : ℝ) ≤ Real.exp p) (hS : (S.value : ℝ) ≤ Real.exp p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hCM : (CM : ℝ) ≤ Real.exp w) (hCf : (Cf : ℝ) ≤ Real.exp v) :
    let T := allocatedSiteErrorPrimitiveLog m p w v
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ T ∧
      (allocatedErrorKernelCap B U b S (O := O) η A V : ℝ) ≤ Real.exp (allocatedErrorKernelLog T) ∧
      (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp (allocatedErrorKernelLog T) := by
  let D := allocatedComparisonDimension m p
  let T := allocatedSiteErrorPrimitiveLog m p w v
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  obtain ⟨hT, hpT, hDT, hD3T, hST, hAT⟩ := allocatedSiteErrorPrimitiveLog_bounds m hp hw hv
  have hpD : p ≤ D := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hQD (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ D :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans ((hJ j).trans hpD)
  have hgain := allocatedProfileGain_le_exp B hd hQD M period hperiod CM hp hw hM hCM
  have hA : ((Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp (allocatedProfileGainLog m D p w) * Real.exp v :=
        mul_le_mul hgain hCf Cf.coe_nonneg (Real.exp_pos _).le
      _ = Real.exp (allocatedProfileGainLog m D p w + v) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hAT
  have hK : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp p ^ (layerTailDegree m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS _
      _ = Real.exp ((layerTailDegree m + 1 : ℕ) * p) :=
        (Real.exp_nat_mul p (layerTailDegree m + 1)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hST
  have he := Real.exp_le_exp.mpr hpT
  exact ⟨(jetAmbientIndex_card_le O J hd.nonneg hd.degree hd.rows
    (fun j => (hJ j).trans hpD)).trans hD3T,
    allocatedErrorKernel_exp_bounds B U b S η _ C V hT (hd.degree.trans hDT)
      (hd.axes.trans hDT) (hd.outputs.trans hDT) (fun j => (hd.rows j).trans hDT)
      (fun j => (hJ j).trans hpT) hη hA hK (fun j => (hC j).trans he) (fun j => (hV j).trans he)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def profileReferenceErrorLog {A : Type*} [Semiring A] (P E : A) : A :=
  coefficientErrorSpatialLog P + E + 4

noncomputable def profileReferenceAccuracy (P E : ℝ) : ℝ :=
  Real.exp (-profileReferenceErrorLog P E)

theorem profileReferenceAccuracy_bounds {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 < profileReferenceAccuracy P E ∧ profileReferenceAccuracy P E ≤ 1 ∧
      (profileReferenceAccuracy P E)⁻¹ = Real.exp (profileReferenceErrorLog P E) := by
  have hs := coefficientErrorSpatialLog_nonneg hP
  have hl : 0 ≤ profileReferenceErrorLog P E := by unfold profileReferenceErrorLog; linarith
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl), by
    rw [profileReferenceAccuracy, ← Real.exp_neg, neg_neg]⟩

theorem profileReferenceAccuracy_normalized_error {P E S M δ ε Z : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ Real.exp (coefficientErrorSpatialLog P))
    (hM : M ≤ profileReferenceAccuracy P E)
    (hδ : δ ≤ profileReferenceAccuracy P E) (hε : ε ≤ profileReferenceAccuracy P E)
    (hZ : 1 / 2 ≤ Z) :
    S * (M + 2 * δ + ε) / Z ≤ Real.exp (-E) := by
  have ha : 0 < profileReferenceAccuracy P E := Real.exp_pos _
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  apply coefficientError_normalized_exp_bound (E := E) ?_ hZ
  calc
    _ ≤ S * (4 * profileReferenceAccuracy P E) := mul_le_mul_of_nonneg_left (by linarith) hS0
    _ ≤ Real.exp (coefficientErrorSpatialLog P) * (4 * profileReferenceAccuracy P E) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 4 * Real.exp (-(E + 1) - 3) := by
      unfold profileReferenceAccuracy profileReferenceErrorLog
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp 3 * Real.exp (-(E + 1) - 3) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_profileReferenceErrorLog_bound :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P E : ℝ}, 0 ≤ P → 0 ≤ E →
      profileReferenceErrorLog P E ≤ (P + E + a) ^ a := by
  let poly : Polynomial ℕ := profileReferenceErrorLog Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P E hP hE
  have hmono : profileReferenceErrorLog P E ≤ profileReferenceErrorLog (P + E) (P + E) := by
    have hPQ : P ≤ P + E := le_add_of_nonneg_right hE
    have hEQ : E ≤ P + E := le_add_of_nonneg_left hP
    unfold profileReferenceErrorLog coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  apply hmono.trans
  simpa [poly, profileReferenceErrorLog, coefficientErrorSpatialLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, Polynomial.eval₂_pow] using hbound (P + E) (add_nonneg hP hE)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def allocatedReferenceIdealError {A : Type*} [Semiring A]
    (m : ℕ) (D P E : A) : A :=
  profileReferenceErrorLog P E + D ^ 3 * ((m + 1 : ℕ) * P)

theorem allocatedReferenceIdealError_nonneg (m : ℕ) {D P E : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ allocatedReferenceIdealError m D P E := by
  have hs := coefficientErrorSpatialLog_nonneg hP
  unfold allocatedReferenceIdealError profileReferenceErrorLog
  positivity

theorem allocatedReferenceIdealError_add_mask (m : ℕ) (D P E w : ℝ) :
    allocatedReferenceIdealError m D P E + D * w =
      profileReferenceErrorLog P E + allocatedProfileGainLog m D P w := by
  unfold allocatedReferenceIdealError allocatedProfileGainLog
  ring

theorem allocatedReferenceIdealError_share (m : ℕ) (D P E w : ℝ) :
    physicalIdealErrorShare (allocatedReferenceIdealError m D P E) (D * w) =
      physicalIdealErrorShare (profileReferenceErrorLog P E) (allocatedProfileGainLog m D P w) := by
  unfold physicalIdealErrorShare
  rw [allocatedReferenceIdealError_add_mask]

theorem allocatedReferenceIdealLength_mesh (m : ℕ) {D P E p e w : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hp : 0 ≤ p) :
    profileReferenceErrorLog P E + (allocatedProfileGainLog m D P w +
        allocatedIdealMeshEnvelope m D p e) + 3 ≤
      allocatedPhysicalIdealLengthEnvelope m D p e w (allocatedReferenceIdealError m D P E) := by
  have htarget := allocatedReferenceIdealError_nonneg m hD hP hE
  have ht := allocatedTestLengthEnvelope_nonneg m hD hp
    (show 0 ≤ allocatedReferenceIdealError m D P E + 3 by positivity)
  rw [show profileReferenceErrorLog P E + (allocatedProfileGainLog m D P w +
      allocatedIdealMeshEnvelope m D p e) + 3 =
      allocatedReferenceIdealError m D P E + D * w + allocatedIdealMeshEnvelope m D p e + 3 by
    rw [allocatedReferenceIdealError_add_mask]
    ring]
  exact le_add_of_nonneg_left ht

open scoped NNReal

variable {Ω α : Type*} [Fintype Ω] [Fintype α]
variable {B O : Ω → Type*} [∀ a, Fintype (B a)] [∀ a, Fintype (O a)]

theorem allocatedReferenceIdealSmoothing_eq (h : Ω → ℕ) (A T : ℝ≥0)
    (m : ℕ) (D P E w : ℝ) :
    physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T
        (allocatedReferenceIdealError m D P E) (D * w) =
      physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T
        (profileReferenceErrorLog P E) (allocatedProfileGainLog m D P w) := by
  unfold physicalIdealSmoothingLog
  rw [allocatedReferenceIdealError_add_mask]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedErrorSampledMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedMajorantRawDensity (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : ℝ :=
  allocatedGridJetDensity B U b hR hσ S x u v rows (fun a => coefficientJetAxisEquiv O I n z a.val) *
    ((η : ℝ) * A / scale) * smallBoxCutoff (mixedJetAmbientPoint U b o z)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedErrorAmbientKernel_mixed_point (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A (mixedJetAmbientPoint U b o z) =
      allocatedMajorantRawDensity B U b S o hR hσ x u v rows η A z / coveredJetArrayScale (O := O) U := by
  rw [allocatedErrorAmbientKernel, allocatedGridAmbientCoordinates_point,
    allocatedGridJetInterpolation_grid, ← allocatedGridLongJetScale_covolume B U b S]
  change (η : ℝ) * A * (allocatedGridJetScale B U b S (O := O) * scale * coveredJetArrayScale (O := O) U)⁻¹ *
    (smallBoxCutoff _ * (allocatedGridJetScale B U b S (O := O) * _)) = _
  unfold allocatedMajorantRawDensity
  have hg := (allocatedGridJetScale_pos B U b S (O := O)).ne'
  have hl : scale ≠ 0 := (Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S (O := O) a)).ne'
  have hc := (coveredJetArrayScale_pos (O := O) U).ne'
  field_simp

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))

theorem allocatedCoefficientErrorMajorant_chart (η A : ℝ≥0) :
    allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d =
      restrictedChartDensity chart region 1
        (fun z => allocatedMajorantRawDensity B U b S o hR hσ x u v rows η A z.1 /
          coveredJetArrayScale (O := O) U) := by
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Subset.rfl))
  · intro z hz
    change allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A
      (coveredJetAmbientTorus U d (chart z)) = _
    rw [coveredJetAmbientTorus_chart, allocatedErrorTorusKernel,
      smallBoxTorusKernel_local _ (allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows η A)]
    · exact allocatedErrorAmbientKernel_mixed_point B U b S o hR hσ x u v rows η A z.1
    · intro a
      exact (hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2
  · intro y hy
    by_contra h
    obtain ⟨z, hz, hzn⟩ := smallBoxTorusKernel_recover
      (allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A)
      (coveredJetAmbientTorus U d y) h
    exact hy (coveredJetAmbientTorus_smallBox_mem_chart U b hb o bW d y z hz
      (allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows η A z hzn))

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hb bW in
theorem allocatedCoefficientErrorMajorant_lintegral (η A : ℝ≥0) :
    (∫⁻ y, ENNReal.ofReal (allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d y)
      ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) =
    ∫⁻ z in region, ENNReal.ofReal (allocatedMajorantRawDensity B U b S o hR hσ x u v rows η A z.1)
      ∂mixedCoveredJetRawReference (I := I) (O := O) (E := Q) (n := n) d := by
  rw [allocatedCoefficientErrorMajorant_chart B U b S o hR hσ x u v rows hb bW d]
  exact mixedCoveredJet_normalized_lintegral U o b hb bW d ν _
    (fun j _ => (standardLatticeSmallBox_isOpen (J j)).measurableSet) (fun _ _ => Subset.rfl) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

include hb bW

theorem allocatedCoefficientErrorMajorant_mass_of_box (η A : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T)
    (hbox : ∀ z ∈ region, (split z.1).2 ∈ allocatedLongJetBox B U b S O T) :
    (∫⁻ y, ENNReal.ofReal (allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d y) ∂haar) ≤
      ENNReal.ofReal ((η : ℝ) * A * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let μf := allocatedFrozenJetReference B U b S O
  let μl := allocatedLongJetReference B U b S O
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let μraw := (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod μd
  let box := allocatedLongJetBox B U b S O T
  let fg := allocatedGridJetDensity B U b hR hσ S x u v rows
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let k := box.indicator (fun _ => (η : ℝ) * A / scale)
  let F := fun z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d) => fg z.1.1 * k z.1.2 * (1 : ℝ)
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hfg : Integrable fg μf ∧ (∫ z, fg z ∂μf) = 1 :=
    allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows
  have hfg0 (z) : 0 ≤ fg z := (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows z).1
  have hki : Integrable k μl := (integrableOn_const (allocatedLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator
    (allocatedLongJetBox_measurable B U b S O T)
  have hFi : Integrable F ((μf.prod μl).prod μd) := (hfg.1.mul_prod hki).mul_prod (integrable_const 1)
  have hk0 (z) : 0 ≤ k z := Set.indicator_nonneg (fun _ _ => by positivity) z
  have hF0 (z) : 0 ≤ F z := mul_nonneg (mul_nonneg (hfg0 _) (hk0 _)) zero_le_one
  have hone : (∫ _ : (∀ j, O j → Q j → ZMod d), (1 : ℝ) ∂μd) = 1 := by simp
  have hFm : (∫ z, F z ∂(μf.prod μl).prod μd) = ((η : ℝ) * A / scale) * μl.real box := by
    dsimp only [F]
    rw [integral_prod_mul (μ := μf.prod μl) (ν := μd)
      (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => fg z.1 * k z.2)
      (fun _ : (∀ j, O j → Q j → ZMod d) => (1 : ℝ)),
      hone, integral_prod_mul (μ := μf) (ν := μl) fg k, hfg.2, one_mul, mul_one]
    dsimp only [k]
    rw [integral_indicator (allocatedLongJetBox_measurable B U b S O T), setIntegral_const, smul_eq_mul]
    ring
  have hbound : ((η : ℝ) * A / scale) * μl.real box ≤
      (η : ℝ) * A * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    calc
      _ ≤ ((η : ℝ) * A / scale) * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * scale) :=
        mul_le_mul_of_nonneg_left (allocatedLongJetBox_measure_bound B U b S O hT) (by positivity)
      _ = _ := by field_simp [hscale.ne']
  have he : MeasurePreserving e μraw ((μf.prod μl).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  have hregion : MeasurableSet region :=
    (coveredJetSourceRegion_measurable U b d _ (fun j _ => (standardLatticeSmallBox_isOpen (J j)).measurableSet)).preimage
      (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  rw [allocatedCoefficientErrorMajorant_lintegral B U b S o hR hσ x u v rows hb bW d ν]
  calc
    _ ≤ ∫⁻ z in region, ENNReal.ofReal (F (e z)) ∂μraw := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hregion] with z hz
      apply ENNReal.ofReal_le_ofReal
      change fg ((split z.1).1) * ((η : ℝ) * A / scale) * smallBoxCutoff (mixedJetAmbientPoint U b o z.1) ≤
        fg ((split z.1).1) * k ((split z.1).2) * 1
      dsimp only [k]
      rw [Set.indicator_of_mem (hbox z hz), mul_one]
      exact mul_le_of_le_one_right (mul_nonneg (hfg0 _) (by positivity)) (smallBoxCutoff_range _).2
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (e z)) ∂μraw := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(μf.prod μl).prod μd :=
      he.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (F z))
    _ = ENNReal.ofReal (((η : ℝ) * A / scale) * μl.real box) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0), hFm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

theorem allocatedCoefficientErrorMajorant_mass (η A : ℝ≥0) (C : Fin m → ℝ)
    (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖) :
    (∫⁻ y, ENNReal.ofReal (allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d y) ∂haar) ≤
      ENNReal.ofReal ((η : ℝ) * A *
        (2 * (∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let T := ∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => mul_nonneg (hC j) (by positivity))
  have hCT (j) : C j * ((Fintype.card (J j) : ℝ) + 1) ≤ T :=
    Finset.single_le_sum (f := fun i => C i * ((Fintype.card (J i) : ℝ) + 1))
      (fun i _ => mul_nonneg (hC i) (by positivity)) (Finset.mem_univ j)
  apply allocatedCoefficientErrorMajorant_mass_of_box B U b S o hR hσ x u v rows hb bW d ν η A hT
  intro z hz
  apply allocatedAmbient_long_rows_box B U b S O o hC hT hchart hCT z.1
  intro a
  exact ((hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2).le.trans (by norm_num)

theorem allocatedCoefficientErrorMajorant_integrable_mass (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Integrable (allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d) haar ∧
    (∫ y, allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d y ∂haar) ≤
      (η : ℝ) * A * (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
  let g := allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d
  have hp := allocatedErrorTorusKernel_bounds B U b S o hR hσ x u v rows η A C V hC hV
  have hg0 (y) : 0 ≤ g y := (hp.1 (coveredJetAmbientTorus U d y)).1
  have hgc : Continuous g :=
    allocatedCoefficientErrorMajorant_continuous B U b S o hR hσ x u v rows η A d C V hC hV
  have hgi : Integrable g haar := by
    apply (integrable_const (allocatedErrorKernelCap B U b S (O := O) η A V : ℝ)).mono'
      hgc.measurable.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
    exact (hp.1 (coveredJetAmbientTorus U d y)).2
  refine ⟨hgi, ?_⟩
  have hmass := allocatedCoefficientErrorMajorant_mass B U b S o hR hσ x u v rows hb bW d ν η A
    (fun j => (C j : ℝ)) (fun j => (C j).coe_nonneg) hC
  change (∫⁻ y, ENNReal.ofReal (g y) ∂haar) ≤ _ at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_error_sampled_mass (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin q)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin q) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR₀ : ∀ j, 0 < R₀ j) (hσ : ∀ j, 0 < σ j)
    {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
      (allocatedPrincipalSides B U b S))
    (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (period : ℕ) [NeZero period]
    (_hperiod : ∀ j, integerScalarLattice (BoundedBooleanJet (Fin q) (j.val + 1)) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (η : ℝ≥0) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period)
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P →
    let g := allocatedCoefficientErrorMajorant B U b S o hR₀ hσ x u v rows η A d
    let error := restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR₀ hσ S x u v rows Q d z.1 z.2 *
          ((η : ℝ) / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)))
    let M := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => g (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε ∧
      selectedResidueDensityMass stride cells W
        (fun z => error (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
  obtain ⟨K, hK, htest⟩ := exists_physical_jet_integral_comparison m q
  refine ⟨K, hK, ?_⟩
  intro X _ _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth
    G _ I _ n B _ b R₀ σ S o hR₀ hσ α _ x u v rows _ hb Q _ bW period _ hperiod
    η C V hC hV δ L hδ hL hamb hδL O A hLip hfreqP hcoeffP g error M
  obtain ⟨F, inst, frequency, c, _hcard, hfreq, hsum, happrox⟩ :=
    exists_allocated_error_standard_fourier B U b S o hR₀ hσ x u v rows 1 η A C V
      hC hV hδ hL hamb hLip hδL
  let _ := inst
  simp only [Nat.cast_one, mul_one] at hfreq
  let g₁ := allocatedCoefficientErrorMajorant B U b S o hR₀ hσ x u v rows η A 1
  have hmass := allocatedCoefficientErrorMajorant_integrable_mass B U b S o hR₀ hσ x u v rows
    hb bW 1 ν η A C V hC hV
  obtain ⟨hZ, hclose⟩ := htest hP hn hdim U μ ν (by positivity) hfreqP frequency hfreq c
    (by positivity) hcoeffP hsum p hp hm 1 Nat.zero_lt_one (by simpa only [Nat.cast_one] using Real.one_le_exp hP) stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth g₁ hmass.1 hδ.le happrox
  have hbound : selectedResidueDensityMass stride cells W
      (fun z => g (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
    have he := (abs_le.mp hclose).2
    have hm' : (∫ y, g₁ y ∂(Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))) ≤ M := hmass.2
    dsimp only [g]
    simp_rw [allocatedCoefficientErrorMajorant_sample B U b S o hR₀ hσ x u v rows η A d p hm]
    change selectedResidueDensityMass stride cells W
      (fun z => g₁ (physicalCubeEuclideanSample U 1 p hm (standardPhysicalCubeOutput z))) ≤ _
    linarith
  refine ⟨hZ, hbound, ?_⟩
  apply (selectedResidueDensityMass_mono stride cells W hW hZ (fun z => ?_)).trans hbound
  exact allocatedCoefficientError_le_majorant B U b S o hR₀ hσ x u v rows hb bW d period
    hperiod η C V hC hV _

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedMassTupleComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "whole" => principalTupleWeights B (layerSamplerDegree I n) sides
  (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := α) B U b S
local notation "long" => allocatedLongTupleWeights (α := α) B U b S

variable (period : ℕ) [NeZero period] (hp : 0 < period)
variable (hsize : ∀ t, (Fintype.card α + 1) * period ≤
  principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S) t)
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (f : X → PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S) → ℂ)
variable (hf : ∀ y, Integrable (fun p => f p y) μ)

include hf

theorem allocatedTuple_integral_residues :
    (∫ p, (whole).complexMean (f p) ∂μ) =
      (frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel period)).complexMean
        (fun r => ∫ p, (allocatedLongResidueWeights B U b S period hp r hsize).complexMean
          (fun v => f p (principalAxisJoin grid u v)) ∂μ)) := by
  have hi (u) (r) := (allocatedLongResidueWeights B U b S period hp r hsize).complexMean_integrable
    μ (fun p v => f p (principalAxisJoin grid u v)) (fun v => hf (principalAxisJoin grid u v))
  calc
    _ = ∫ p, (frozen).complexMean (fun u =>
        ((long).fiberLaw (principalResidueLabel period)).complexMean (fun r =>
          (allocatedLongResidueWeights B U b S period hp r hsize).complexMean
            (fun v => f p (principalAxisJoin grid u v)))) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun p => principalTupleWeights_partition_residues grid sides
        (allocatedPrincipalSides_pos B U b S) period hp hsize (f p))
    _ = (frozen).complexMean (fun u => ∫ p,
        ((long).fiberLaw (principalResidueLabel period)).complexMean (fun r =>
          (allocatedLongResidueWeights B U b S period hp r hsize).complexMean
            (fun v => f p (principalAxisJoin grid u v))) ∂μ) :=
      (frozen).integral_complexMean μ _ (fun u =>
        ((long).fiberLaw (principalResidueLabel period)).complexMean_integrable μ _ (hi u))
    _ = _ := congrArg (frozen).complexMean (funext (fun u =>
      ((long).fiberLaw (principalResidueLabel period)).integral_complexMean μ _ (hi u)))

theorem allocatedTuple_integral_comparison
    (target : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℂ)
    {ε : ℝ}
    (he : ∀ u r, ‖(∫ p, (allocatedLongResidueWeights B U b S period hp r hsize).complexMean
      (fun v => f p (principalAxisJoin grid u v)) ∂μ) - target u r‖ ≤ ε) :
    ‖(∫ p, (whole).complexMean (f p) ∂μ) -
      (frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel period)).complexMean
        (target u))‖ ≤ ε := by
  rw [allocatedTuple_integral_residues B U b S period hp hsize μ f hf]
  apply ((frozen).norm_complexMean_sub_le _ _ (fun _ => ε) ?_).trans_eq ((frozen).mean_const ε)
  intro u _
  exact (((long).fiberLaw (principalResidueLabel period)).norm_complexMean_sub_le _ _
    (fun _ => ε) (fun r _ => he u r)).trans_eq
      (((long).fiberLaw (principalResidueLabel period)).mean_const ε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem complexMean_div_const {A : Type*} [Fintype A]
    (p : FiniteProbabilityWeights A) (f : A → ℂ) (Z : ℂ) :
    p.complexMean (fun a => f a / Z) = p.complexMean f / Z := by
  simp only [complexMean, mul_div_assoc, Finset.sum_div]

end Erdos3.FiniteProbabilityWeights

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "whole" => principalTupleWeights B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := α) B U b S
local notation "long" => allocatedLongTupleWeights (α := α) B U b S

variable (period : ℕ) [NeZero period] (hp : 0 < period)
variable (hsize : ∀ t, (Fintype.card α + 1) * period ≤
  principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S) t)

theorem allocatedTuple_mean_residue_comparison
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides → ℂ)
    (target : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℂ)
    (error : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℝ)
    (he : ∀ u r, ‖(allocatedLongResidueWeights B U b S period hp r hsize).complexMean
      (fun v => f (principalAxisJoin grid u v)) - target u r‖ ≤ error u r) :
    ‖(whole).complexMean f - (frozen).complexMean
      (fun u => ((long).fiberLaw (principalResidueLabel period)).complexMean (target u))‖ ≤
      (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel period)).mean (error u)) := by
  rw [principalTupleWeights_partition_residues grid sides (allocatedPrincipalSides_pos B U b S)
    period hp hsize f]
  apply (frozen).norm_complexMean_sub_le
  intro u _
  exact ((long).fiberLaw (principalResidueLabel period)).norm_complexMean_sub_le _ _ (error u)
    (fun r _ => he u r)

theorem allocatedTuple_normalized_residue_comparison
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides → ℂ)
    (target : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℂ)
    (error : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℝ)
    (Z : ℂ)
    (he : ∀ u r, ‖(allocatedLongResidueWeights B U b S period hp r hsize).complexMean
      (fun v => f (principalAxisJoin grid u v)) / Z - target u r / Z‖ ≤ error u r) :
    ‖(whole).complexMean f / Z - ((frozen).complexMean
      (fun u => ((long).fiberLaw (principalResidueLabel period)).complexMean (target u))) / Z‖ ≤
      (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel period)).mean (error u)) := by
  have h := allocatedTuple_mean_residue_comparison B U b S period hp hsize
    (fun y => f y / Z) (fun u r => target u r / Z) error
    (by simpa only [FiniteProbabilityWeights.complexMean_div_const] using he)
  simpa only [FiniteProbabilityWeights.complexMean_div_const] using h

variable {D N : Type*} [Fintype D] [Fintype N]
variable (x : G → IntegerScalarCubeBox α S.value) (spatialRoot : G → ℤ)
variable (c : D → N → ℤ) (index : D → N → PrincipalTupleIndex B (layerSamplerDegree I n))
variable (H : D → ℝ) (Q : D → N → ℝ) (hH : ∀ t, 0 < H t) (hQ : ∀ t j, 0 < Q t j)

noncomputable def allocatedOriginalSpatialOutputLaw
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides) : PMF (D → (Unit ⊕ α) → ℤ) :=
  smoothVectorSpatialOutputLaw spatialRoot (scalarCubeDifferenceMatrix x)
    (fun t => principalSpatialColumns (c t) (index t) y) H S.value Q hH
    (Nat.cast_pos.mpr S.positive) hQ

omit [DecidableEq α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedOriginalSpatialOutputLaw_join
    (u : PrincipalAxisTuples (α := α) grid sides)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    allocatedOriginalSpatialOutputLaw B U b S x spatialRoot c index H Q hH hQ (principalAxisJoin grid u v) =
      allocatedSpatialOutputLaw B U b S u c index x spatialRoot H Q hH hQ v := rfl

theorem allocatedOriginalTuple_spatial_density_comparison
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides → (D → (Unit ⊕ α) → ℤ) → ℝ)
    (tv : Finset (D → (Unit ⊕ α) → ℤ)) (test : (D → (Unit ⊕ α) → ℤ) → ℂ)
    (target : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℂ)
    (error : PrincipalAxisTuples (α := α) grid sides →
      (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option α → ZMod period) → ℝ)
    (Z : ℂ)
    (he : ∀ u r, ‖(allocatedLongResidueWeights B U b S period hp r hsize).complexMean
      (fun w => ∑ v : tv, test v.val *
        (((allocatedSpatialOutputLaw B U b S u c index x spatialRoot H Q hH hQ w v.val).toReal : ℂ) *
          (g (principalAxisJoin grid u w) v.val : ℂ))) / Z - target u r / Z‖ ≤ error u r) :
    ‖(whole).complexMean (fun y => ∑ v : tv, test v.val *
        (((allocatedOriginalSpatialOutputLaw B U b S x spatialRoot c index H Q hH hQ y v.val).toReal : ℂ) *
          (g y v.val : ℂ))) / Z - ((frozen).complexMean
      (fun u => ((long).fiberLaw (principalResidueLabel period)).complexMean (target u))) / Z‖ ≤
      (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel period)).mean (error u)) := by
  apply allocatedTuple_normalized_residue_comparison B U b S period hp hsize _ target error Z
  simpa only [allocatedOriginalSpatialOutputLaw_join] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := α) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := α) B U b S
local notation "long" => allocatedLongTupleWeights (α := α) B U b S

theorem allocatedGoodKernel_original_refined_tuple_density {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus),
      let : NeZero modulus := ⟨hm.ne'⟩
      modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (q : X → ℕ), (∀ d, 0 < q d) → (∀ d, (q d : ℝ) ≤ Real.exp T) →
      let refined := residueRefinedPeriod modulus q
      ∃ hRefined : 0 < refined,
      let : NeZero refined := ⟨hRefined.ne'⟩
      (∀ d, q d * modulus ∣ refined) ∧
      (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*P + Fintype.card X*T) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d,
      ∃ (reference : PrincipalAxisTuples (α := α) grid sides →
          (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
            (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined) →
          PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : PrincipalAxisTuples (α := α) grid sides →
          (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
            (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined) →
          ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
        (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j) ∧
        ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Module.Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides → EuclideanJetLayers U O → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
            (allocatedPhysicalCubeDirections B U b S x w) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))
        (N : X → ℕ) (hN : ∀ t, 0 < N t)
    {W τ C₀ ρ ξ δ mesh : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (_hρ : 0 < ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (hξ : 0 < ξ) (_hξ1 : ξ ≤ 1)
    (_hphysicalSize : ∀ t, 8*(1+W)*(q t : ℝ)*ρ ≤ (ξ*τ)*(N t : ℝ))
    (_hmeshSize : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (_hρ8 : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hδ : 0 ≤ δ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ*ρ)
    (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (point : (X → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
    (test : (X → (Unit ⊕ α) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
    {Cg Z : ℝ} (_hCg : 0 ≤ Cg) (_hZ : 0 < Z)
    (_hcap : ∀ y v, g y (point v) ≤ Cg),
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ α) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale α (H t) (T t) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M (1/(M : ℝ)) C₀ ρ ξ
    let Γ := (modulus : ℝ)^Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*δ
    let Esite := Fintype.card X*(E₁ + 4*Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*mesh)*
      (1 + Γ*anisotropicSpatialDensityCap selection (1/(M : ℝ)) + E₁)^Fintype.card X
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let spatialBudget := fun u r (w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) =>
      Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option (LayerSamplerVariables G I n B) × X)/ρ)/Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a *
          ((Esite/A) * ∑ v ∈ window, ‖test (F u r a v)‖ *
            g (principalAxisJoin grid u w) (point (F u r a v)))) / Z
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let error := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 * (η/coefficientScale))
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    let target := fun u r => ∑ t : cells × window,
      factor u r t * (proxy u r (point (F u r t.1 t.2.val)) : ℂ)
    let budget := fun u r =>
      (allocatedLongResidueWeights B U b S refined hRefined r hsize).mean (spatialBudget u r) +
        (∑ t : cells × window, ‖factor u r t‖ * error u r (point (F u r t.1 t.2.val))) / Z
    ‖(whole).complexMean source / (Z : ℂ) -
      ((frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel refined)).complexMean (target u))) /
        (Z : ℂ)‖ ≤
      (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel refined)).mean (budget u)) := by
  classical
  obtain ⟨modulus, hm, hdata⟩ := allocatedGoodKernel_prescribed_refined_density B U b hR hσ S x rows X
    hM selection hx hq hinj hrows hσ1 hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  let : NeZero modulus := ⟨hm.ne'⟩
  rcases hdata with ⟨hmod, hspatial, hperiod, s, hA, hi, hstrideData⟩
  refine ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, ?_⟩
  intro q hqpos hqbound
  obtain ⟨hRefined, hstride, hbound, hsize, hcompare⟩ := hstrideData q hqpos hqbound
  let : NeZero (residueRefinedPeriod modulus q) := ⟨hRefined.ne'⟩
  choose reference residue href hr hcomparison using hcompare
  refine ⟨hRefined, hstride, hbound, hsize, reference, residue, href, hr, ?_⟩
  intro _ _ _ _ hb o C hC hchart hsmall Kcov _ bW d _ μ _ _ ν _ _ g hg hg0 hlaw
    N hN W τ C₀ ρ ξ δ mesh hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hphysicalSize hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass point test htest Cg Z hCg hZ hcap
    coefficientScale chart region H T V hV hp f ψ A E₀ Γ E₁ Esite window F spatialBudget factor proxy error source target budget
  apply allocatedTuple_normalized_residue_comparison B U b S (residueRefinedPeriod modulus q)
    hRefined hsize source target budget (Z : ℂ)
  intro u r
  exact hcomparison u r hb o C hC hchart hsmall bW d μ ν
    (fun w => g (principalAxisJoin grid u w)) (fun w => hg (principalAxisJoin grid u w))
    (fun w => hg0 (principalAxisJoin grid u w)) (fun w => hlaw (principalAxisJoin grid u w))
    N hN hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hphysicalSize hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass point test htest hCg hZ
    (fun w _ v => hcap (principalAxisJoin grid u w) v)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z η : ℝ)

def allocatedRefinedTupleMassEstimate : Prop :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ (Fin dim)) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M (1/(M : ℝ)) C₀ ρ ξ
    let Γ := (modulus : ℝ)^Fintype.card (Unit ⊕ (Fin dim))
    let E₁ := E₀ + Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*δ
    let Esite := Fintype.card X*(E₁ + 4*Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*mesh)*
      (1 + Γ*anisotropicSpatialDensityCap selection (1/(M : ℝ)) + E₁)^Fintype.card X
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let error := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 * (η/coefficientScale))
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    let target := fun u r => ∑ t : cells × window,
      factor u r t * (proxy u r (point (F u r t.1 t.2.val)) : ℂ)
    let budget := fun u r =>
      Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option (LayerSamplerVariables G I n B) × X)/ρ)/Z +
        Esite * coarseReferenceMassConstant dim X W S.value / Z +
        (∑ t : cells × window, ‖factor u r t‖ * error u r (point (F u r t.1 t.2.val))) / Z
    ‖(whole).complexMean source / (Z : ℂ) -
      ((frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (target u))) /
        (Z : ℂ)‖ ≤
      (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean (budget u))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

def allocatedMassTupleStatement {M : ℕ} (_hM : 0 < M)
    (selection : (Fin dim) ↪ G) (_hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (_hq : Fintype.card (Fin dim) ≤ m+1) (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j o, (rows j o).card ≤ j.val+1) (_hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (_hP : 0 ≤ P) (_hE : 0 ≤ E) (_hT : 0 ≤ T) (_hη : 0 < η) (_hη1 : η ≤ 1)
    (_hMP : (M : ℝ) ≤ Real.exp P) (_hRP : ∀ j, R j ≤ Real.exp P)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (_hηE : η⁻¹ ≤ Real.exp E)
    (_hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) : Prop :=
    ∃ (modulus : ℕ) (hm : 0 < modulus),
      let : NeZero modulus := ⟨hm.ne'⟩
      modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ (Fin dim)) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (q : X → ℕ), (∀ d, 0 < q d) → (∀ d, (q d : ℝ) ≤ Real.exp T) →
      let refined := residueRefinedPeriod modulus q
      ∃ hRefined : 0 < refined,
      let : NeZero refined := ⟨hRefined.ne'⟩
      (∀ d, q d * modulus ∣ refined) ∧
      (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*P + Fintype.card X*T) ∧
      ∃ hsize : ∀ d, (Fintype.card (Fin dim)+1)*refined ≤ lengths d,
      ∃ (reference : PrincipalAxisTuples (α := Fin dim) grid sides →
          (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
            (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
          PrincipalAxisTuples (α := Fin dim) (fun a => ¬grid a) sides)
        (residue : PrincipalAxisTuples (α := Fin dim) grid sides →
          (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
            (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
          ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
        (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j) ∧
        ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) C 1 j)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Module.Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides → EuclideanJetLayers U O → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
            (allocatedPhysicalCubeDirections B U b S x w) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))
        (N : X → ℕ) (hN : ∀ t, 0 < N t)
    {W τ C₀ ρ ξ δ mesh : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (_hρ : 0 < ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (hξ : 0 < ξ) (_hξ1 : ξ ≤ 1)
    (_hphysicalSize : ∀ t, 8*(1+W)*(q t : ℝ)*ρ ≤ (ξ*τ)*(N t : ℝ))
    (_hmeshSize : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (_hρ8 : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hδ : 0 ≤ δ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ*ρ)
    (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (point : (X → (Unit ⊕ (Fin dim)) → ℤ) → EuclideanJetLayers U O)
    (test : (X → (Unit ⊕ (Fin dim)) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
    {Cg Z : ℝ} (_hCg : 0 ≤ Cg) (_hZ : 0 < Z)
    (_hcap : ∀ y v, g y (point v) ≤ Cg)
    (_hreferenceMass : ∀ y y₀ (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q),
      (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g y (point (physicalResidueReconstruction
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
          (allocatedPhysicalCubeDirections B U b S x y₀) base
          (boundedColumnResidueRepresentative q a) q v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t)),
    allocatedRefinedTupleMassEstimate B U b hR hσ S x rows X _hM selection _hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z η

theorem allocatedGoodKernel_original_mass_tuple_density {M : ℕ} (hM : 0 < M)
    (selection : (Fin dim) ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card (Fin dim) ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) :
    allocatedMassTupleStatement B U b hR hσ S x rows X hM selection hx hq hinj hrows hσ1
      hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge := by
  unfold allocatedMassTupleStatement
  classical
  obtain ⟨modulus, hm, hdata⟩ := allocatedGoodKernel_original_refined_tuple_density B U b hR hσ S x rows X
    hM selection hx hq hinj hrows hσ1 hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  let : NeZero modulus := ⟨hm.ne'⟩
  rcases hdata with ⟨hmod, hspatial, hperiod, s, hA, hi, hstrideData⟩
  refine ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, ?_⟩
  intro q hqpos hqbound
  obtain ⟨hRefined, hstride, hbound, hsize, reference, residue, href, hr, hcompare⟩ :=
    hstrideData q hqpos hqbound
  let : NeZero (residueRefinedPeriod modulus q) := ⟨hRefined.ne'⟩
  refine ⟨hRefined, hstride, hbound, hsize, reference, residue, href, hr, ?_⟩
  intro _ _ _ _ hb o C hC hchart hsmall Kcov _ bW d _ μ _ _ ν _ _ g hg hg0 hlaw
    N hN W τ C₀ ρ ξ δ mesh hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hphysicalSize hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass point test htest Cg Z hCg hZ
    hcap hreferenceMass
  unfold allocatedRefinedTupleMassEstimate
  intro coefficientScale chart region H T V hV hp f ψ A E₀ Γ E₁ Esite
    window F factor proxy error source target budget
  have hcomparison := hcompare hb o C hC hchart hsmall bW d μ ν g hg hg0 hlaw
    N hN hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hphysicalSize hmeshSize hρ8 hδ
    hρshift hρmove hmesh base cells hmass point test htest hCg hZ hcap
  have hκ : 0 ≤ 1 / (M : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le
  have hE₀ : 0 ≤ E₀ := anisotropicSpatialError_nonneg selection _ M hκ
    (zero_le_one.trans hC₀) hρ.le hξ.le
  have hcap₀ := anisotropicSpatialDensityCap_nonneg selection hκ
  have hlip := anisotropicSpatialDensityLip_nonneg selection hκ
  have hEsite : 0 ≤ Esite := by dsimp only [Esite, E₁, Γ]; positivity
  have hApos : 0 < A := by
    apply Finset.prod_pos
    intro t _
    apply Finset.prod_pos
    intro i _
    have hscale := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hqpos t)
    exact physicalSpatialOutputScale_pos (Fin dim) hscale.1 hscale.2 (Nat.cast_pos.mpr S.positive) i
  apply hcomparison.trans
  apply (frozen).mean_mono
  intro u
  apply ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean_mono
  intro r
  have h := coarse_reference_mean_spatial_budget
    (allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hsize)
    q cells V hV hmass
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r)))
    (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r)))
    base H T (Nat.cast_ne_zero.mpr S.positive.ne') (fun t => trimmedSpatial_scale_ratio hW N q t)
    hApos point (fun w => g (principalAxisJoin grid u w))
    (fun w => hg0 (principalAxisJoin grid u w)) test htest
    (offset := Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option (LayerSamplerVariables G I n B) × X)/ρ)/Z)
    hEsite hZ (fun w _ a => hreferenceMass (principalAxisJoin grid u w)
      (principalAxisJoin grid u (reference u r)) a.val)
  exact add_le_add h le_rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedIdealCoefficientFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

include h

theorem allocatedIdealCoefficient_fourier_budget
    {p e g s δF : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (η A : ℝ≥0) (hη : η ≤ 1) (hA : (A : ℝ) ≤ Real.exp g)
    (hS : (S.value : ℝ) ≤ Real.exp s)
    (C V : Fin m → ℝ≥0) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    (hV : ∀ j, (V j : ℝ) ≤ Real.exp p) (hδF : δF⁻¹ ≤ Real.exp p) :
    let T := allocatedActualProfileInput m D p e g s
    let L := allocatedProfileFourierInput T
    let Q := allocatedProfileFourierOutput T
    0 ≤ L ∧ p ≤ Q ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧
      δF⁻¹ ≤ Real.exp L ∧
      (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp Q ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp Q := by
  dsimp only
  obtain ⟨hT, hDT, hpT, hgT, hsT, _hcap, _hideal, _hproxyLip, _hidealLip⟩ :=
    allocatedActualProfileInput_bounds m h.nonneg hp he hg hs
  have hk : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤
      Real.exp (allocatedActualProfileInput m D p e g s) := by
    calc
      _ ≤ Real.exp s ^ (layerTailDegree m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS _
      _ = Real.exp ((layerTailDegree m + 1 : ℕ) * s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsT
  obtain ⟨hL, hQ, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedProfileError_fourier_budget B U b S (O := O) A 1 0 0 0 C V hT
      (h.degree.trans hDT) (h.axes.trans hDT) (h.outputs.trans hDT)
      (fun j => (h.rows j).trans hDT) (fun j => (hJ j).trans hDT)
      (hA.trans (Real.exp_le_exp.mpr hgT)) hk
      (fun j => (hC j).trans (Real.exp_le_exp.mpr hpT))
      (fun j => (hV j).trans (Real.exp_le_exp.mpr hpT))
      (Real.one_le_exp hT) (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _)
      (hδF.trans (Real.exp_le_exp.mpr hpT))
  simp only [allocatedProfileErrorLip, add_zero, zero_add, zero_mul, mul_zero, one_mul] at hLip
  simp only [allocatedProfileErrorCap, add_zero, mul_one] at hcoeff
  have hLipMono : allocatedErrorKernelLip B U b S (O := O) η A C V ≤
      allocatedErrorKernelLip B U b S (O := O) 1 A C V := by
    dsimp only [allocatedErrorKernelLip]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη zero_le) zero_le)
      zero_le
  have hCapMono : allocatedErrorKernelCap B U b S (O := O) η A V ≤
      allocatedErrorKernelCap B U b S (O := O) 1 A V := by
    dsimp only [allocatedErrorKernelCap]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη zero_le) zero_le)
      zero_le
  exact ⟨hL, hpT.trans hQ, hamb, hδL, (NNReal.coe_le_coe.mpr hLipMono).trans hLip,
    hfreq, (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hCapMono)
      (Real.exp_pos _).le).trans hcoeff⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedIdealCoefficientMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D)

include h

theorem allocatedIdealCoefficientVolume_bound
    (J : Fin m → Type*) [∀ j, Fintype (J j)] (C : Fin m → ℝ≥0)
    {p : ℝ} (hp : 0 ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) :
    (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) ≤
      Real.exp (allocatedIdealVolumeEnvelope m D p) := by
  have hD := h.nonneg
  have hsupport := allocatedSupportEnvelope_nonneg m hD hp
  by_cases hm : m = 0
  · subst m
    have hcard : Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) = 0 := by
      simp [LayerSamplerAxis]
    rw [hcard, pow_zero]
    apply Real.one_le_exp
    unfold allocatedIdealVolumeEnvelope
    positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hsum : (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) ≤
      Real.exp (p + 2 * D) := by
    calc
      _ ≤ ∑ _j : Fin m, Real.exp p * Real.exp D := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hC j) (by linarith [hJ j, Real.add_one_le_exp D])
          (by positivity) (Real.exp_pos _).le)
      _ = (m : ℝ) * (Real.exp p * Real.exp D) := by simp
      _ ≤ Real.exp D * (Real.exp p * Real.exp D) :=
        mul_le_mul_of_nonneg_right (h.degree.trans (by linarith [Real.add_one_le_exp D]))
          (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hbox : 2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1 ≤
      Real.exp (p + 2 * D + 3) := by
    have htwice : 2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) ≤
        Real.exp (p + 2 * D + 2) := by
      calc
        _ ≤ Real.exp 2 * Real.exp (p + 2 * D) :=
          mul_le_mul (by linarith [Real.add_one_le_exp (2 : ℝ)]) hsum
            (by positivity) (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hb := one_add_le_exp_succ (by positivity : 0 ≤ p + 2 * D + 2) htwice
    calc
      _ = 1 + 2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) := add_comm _ _
      _ ≤ Real.exp (p + 2 * D + 2 + 1) := hb
      _ = _ := by congr 1; ring
  have hden : 1 + p ≤ allocatedDensityEnvelope m D p := by
    have ho := kernelOutputEnvelope_nonneg hD (show 0 ≤ 4 * (p + 8) by positivity)
    have hfirst := mul_nonneg (Nat.cast_nonneg m (α := ℝ)) ho
    have hsecond : 0 ≤ (m : ℝ) * (D + 3 * D * D + D * (D + 1)) := by positivity
    unfold allocatedDensityEnvelope
    linarith
  have hdim : 2 * D ≤ (m : ℝ) * (D + D * (D + 1)) := by
    calc
      _ ≤ D + D * (D + 1) := by nlinarith [sq_nonneg D]
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hm1 (show 0 ≤ D + D * (D + 1) by positivity)
  have hvolume : p + 2 * D + 3 ≤ allocatedSupportEnvelope m D p + 2 := by
    unfold allocatedSupportEnvelope
    linarith
  apply (pow_le_exp_mul_of_le_exp (by positivity) hbox
    (show 0 ≤ p + 2 * D + 3 by positivity) _ h.outputs).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hvolume hD

theorem allocatedIdealCoefficientMass_bound
    (J Q : Fin m → Type*) [∀ j, Fintype (J j)] [∀ j, Fintype (Q j)]
    (C : Fin m → ℝ≥0) {p P E : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ D)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1)) (hM : (M : ℝ) ≤ Real.exp P) :
    physicalIdealErrorShare (allocatedReferenceIdealError m D P E) (allocatedIdealVolumeEnvelope m D p) *
        coefficientDeckPeriodCap O Q period *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) ≤
      profileReferenceAccuracy P E := by
  have hper : (period : ℝ) ≤ Real.exp ((m + 1 : ℕ) * P) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
      _ ≤ Real.exp P ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul P (m + 1)).symm
  have hdeck := coefficientDeckPeriodCap_exp_bound O Q period h.nonneg
    (show 0 ≤ ((m + 1 : ℕ) : ℝ) * P by positivity) h.degree h.rows hQ hper
  have hvol := allocatedIdealCoefficientVolume_bound B h J C hp hJ hC
  have hη := (physicalIdealErrorShare_pos (allocatedReferenceIdealError m D P E)
    (allocatedIdealVolumeEnvelope m D p)).le
  calc
    _ ≤ physicalIdealErrorShare (allocatedReferenceIdealError m D P E) (allocatedIdealVolumeEnvelope m D p) *
        Real.exp (D ^ 3 * ((m + 1 : ℕ) * P)) * Real.exp (allocatedIdealVolumeEnvelope m D p) := by
      gcongr
    _ = Real.exp (-profileReferenceErrorLog P E - 3) := by
      unfold physicalIdealErrorShare allocatedReferenceIdealError
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedIdealReferenceTail
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_weighted_error_tail (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {Ksp : Type*} [Fintype Ksp]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ N x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) N R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (root : Ksp → ℤ) (D : Matrix (Fin q) Ksp ℤ) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option Ksp) X stride))
    (W₀ : Option Ksp × X → ℝ) (_hW₀ : ∀ z, 0 < W₀ z)
    (_hZ₀ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W₀ z)
    (H T : X → ℝ) (_hH : ∀ x, 0 < H x) (_hT : ∀ x, 0 < T x)
    {Wsp Lsp : ℝ} (_hLsp : 0 < Lsp) (_hsc : ∀ x, H x = (1 + Wsp) * T x)
    (_hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (_hwidth : ∀ x, ρ * N x ≤ 20 * (stride x : ℝ) * H x)
    (_hprofile : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (ψ : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) {Cψ : ℝ} (_hCψ : 0 ≤ Cψ)
    (_hψ : ∀ w ∈ spatialWindow H 4, ‖ψ w‖ ≤ Cψ)
    (test : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) (_htest : ∀ w, ‖test w‖ ≤ 1)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR₀ : ∀ j, 0 < R₀ j) (hσ : ∀ j, 0 < σ j)
    {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
      (allocatedPrincipalSides B U b S))
    (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (period : ℕ) [NeZero period]
    (_hperiod : ∀ j, integerScalarLattice (BoundedBooleanJet (Fin q) (j.val + 1)) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (η : ℝ≥0) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period)
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P →
    let error := restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR₀ hσ S x u v rows Q d z.1 z.2 *
          ((η : ℝ) / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)))
    let M := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    let volumeFactor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (((1 + Wsp) / Lsp) ^ q) ^ Fintype.card X
    let scale := ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) Lsp i
    let window := spatialWindow H 4
    let reconstruct := fun a : cells => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative stride a.val) stride
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells W₀ t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val)‖ *
          error (physicalCubeEuclideanSample U d p hm (reconstruct t.1 t.2.val))) ≤
      Cψ * (volumeFactor * (M + 2 * δ + ε)) := by
  obtain ⟨K, hK, hsample⟩ := exists_allocated_error_sampled_mass m q
  refine ⟨K, hK, ?_⟩
  intro X _ _ Ksp _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize hrank hR root D base cells W₀ hW₀ hZ₀
    H T hH hT Wsp Lsp hLsp hsc hrows hwidth hprofile ψ Cψ hCψ hψ test htest
    G _ I _ n B _ b R₀ σ S o hR₀ hσ α _ x u v rows _ hb Q _ bW period _ hperiod
    η C V hC hV δ L hδ hL hamb hδL O A hLip hfreqP hcoeffP error M volumeFactor scale window reconstruct
  let g := allocatedCoefficientErrorMajorant B U b S o hR₀ hσ x u v rows η A d
  let p₀ := fun j => translate (fun x => (base x : ℝ)) (p j)
  have hp₀ (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (p₀ j) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have hm₀ (j e) : coefficients (p₀ j) e ∈ U j :=
    coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j) e
  have hrank₀ (j) : HasLayerSamplingRank (j.val + 1) N R (U j) (p₀ j) :=
    (hasLayerSamplingRank_translate_iff _ _ N R (U j) (p j) (hp j)).mpr (hrank j)
  let V₁ := referenceJetEnvelopeWidths (q := q) stride H
  have hV₁ := referenceJetEnvelopeWidths_pos (q := q) stride hs H hH
  have hg0 (y) : 0 ≤ g y :=
    ((allocatedErrorTorusKernel_bounds B U b S o hR₀ hσ x u v rows η A C V hC hV).1
      (coveredJetAmbientTorus U d y)).1
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin q) (hH x) (hT x) hLsp i))
  have hmass (a : cells) :
      (∑ w ∈ window, g (physicalCubeEuclideanSample U d p hm (reconstruct a w))) ≤
        (volumeFactor * (M + 2 * δ + ε)) * scale := by
    let r := boundedColumnResidueRepresentative stride a.val
    let target := columnResiduePattern stride
      (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 r))
    obtain ⟨hZ, hmean, _⟩ := hsample hP hn hdim U μ ν p₀ hp₀ hm₀ d stride hs
      hS hSP hρ hε hρP hεP hstride N hsize hrank₀ hR
      {target} (Finset.singleton_nonempty _) V₁ hV₁ (fun z => hwidth z.2)
      B b S o hR₀ hσ x u v rows hb bW period hperiod η C V hC hV hδ hL hamb hδL
      hLip hfreqP hcoeffP
    let f := fun w => g (physicalCubeEuclideanSample U d p₀ hm₀ w)
    have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root D a.val
      H hH hrows hprofile f (fun _ => hg0 _) hZ
    have hvol : ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V₁ i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) = volumeFactor * scale :=
      referenceJetEnvelope_anisotropic_volume stride hs H T hLsp.ne' hsc
    have hvol0 : 0 ≤ (3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V₁ i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) := by
      exact div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
        (Finset.prod_nonneg (fun i _ => (residueProfileWidth_pos stride V₁ hs hV₁ i).le)))
        (pow_pos smoothProbabilityProfile_pos_zero _).le
    have hfinal := hraw.trans (mul_le_mul_of_nonneg_left hmean hvol0)
    rw [hvol] at hfinal
    dsimp only [f, p₀] at hfinal
    simp_rw [physicalCubeEuclideanSample_translate U d p hm base,
      ← physicalResidueReconstruction_translate root D base] at hfinal
    change (∑ w ∈ window, g (physicalCubeEuclideanSample U d p hm (reconstruct a w))) ≤
      (volumeFactor * scale) * (M + 2 * δ + ε) at hfinal
    exact hfinal.trans_eq (by ring)
  have hdom (y) : error y ≤ g y :=
    allocatedCoefficientError_le_majorant B U b S o hR₀ hσ x u v rows hb bW d period hperiod η C V hC hV y
  calc
    _ ≤ ∑ t : cells × window,
        ‖(selectedResidueCellWeight stride cells W₀ t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
          test (reconstruct t.1 t.2.val)‖ *
            g (physicalCubeEuclideanSample U d p hm (reconstruct t.1 t.2.val)) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hdom _) (norm_nonneg _))
    _ ≤ _ := selectedResidue_coefficient_tail_of_window_mass stride cells W₀ hW₀ hZ₀ window ψ
      (fun a w => test (reconstruct a w))
      (fun a w => g (physicalCubeEuclideanSample U d p hm (reconstruct a w)))
      hscale hCψ hψ (fun a w => htest _) (fun a w => hg0 _) hmass

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z η : ℝ)

def allocatedRefinedReferenceTailBound (Etail : ℝ) : Prop :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ (Fin dim)) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let error := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 * (η/coefficientScale))
    ∀ u r, (∑ t : cells × window, ‖factor u r t‖ * error u r (point (F u r t.1 t.2.val))) ≤ Etail

def allocatedRefinedTupleScalarEstimate (Etail : ℝ) : Prop :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ (Fin dim)) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M (1/(M : ℝ)) C₀ ρ ξ
    let Γ := (modulus : ℝ)^Fintype.card (Unit ⊕ (Fin dim))
    let E₁ := E₀ + Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*δ
    let Esite := Fintype.card X*(E₁ + 4*Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*mesh)*
      (1 + Γ*anisotropicSpatialDensityCap selection (1/(M : ℝ)) + E₁)^Fintype.card X
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    let target := fun u r => ∑ t : cells × window,
      factor u r t * (proxy u r (point (F u r t.1 t.2.val)) : ℂ)
    ‖(whole).complexMean source / (Z : ℂ) -
      ((frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (target u))) /
        (Z : ℂ)‖ ≤
      Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option (LayerSamplerVariables G I n B) × X)/ρ)/Z +
        Esite * coarseReferenceMassConstant dim X W S.value / Z + Etail / Z

omit [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
  [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedRefinedTupleMassEstimate_scalar {Etail : ℝ} (hZ : 0 < Z)
    (hestimate : allocatedRefinedTupleMassEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z η)
    (htail : allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ) B U b hR hσ S x rows X hM selection hx modulus
      q reference hb o bW d N hW mesh base cells point test η Etail) :
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z Etail := by
  unfold allocatedRefinedTupleMassEstimate at hestimate
  unfold allocatedRefinedTupleScalarEstimate
  dsimp only at hestimate ⊢
  refine hestimate.trans ?_
  refine ((frozen).mean_mono (g := fun _ => _) (fun u => ?_)).trans_eq ((frozen).mean_const _)
  refine (((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean_mono
    (g := fun _ => _) (fun r => ?_)).trans_eq
      (((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean_const _)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (htail u r) hZ.le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_reference_tail_bound :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (modulus : ℕ) [NeZero modulus]
    (_hspatialPeriod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    {mesh : ℝ} (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ z, ‖test z‖ ≤ 1)
    {P Rrank ε : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    (η : ℝ≥0) {δf L : ℝ} (_hδf : 0 < δf) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ L) (_hδL : δf⁻¹ ≤ Real.exp L),
    let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus)
    (allocatedErrorKernelLip B U b S (O := jets) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := jets) η A V ≤ Real.exp P →
    let Cψ := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Merr := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ) B U b hR hσ S x jetRows X hM selection hx modulus
      q reference hb o bW d N hW mesh base cells (physicalCubeEuclideanSample U d p hm) test η
        (Cψ * (Vsp * (Merr + 2 * δf + ε))) := by
  obtain ⟨K, hK, htail⟩ := exists_allocated_weighted_error_tail m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x _ hb o Q _ bW d _ C V hC hV ν _ _
    M hM selection hx modulus _ hspatialPeriod hperiod X _ _ q hq reference N hN
    W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget mesh hmesh base cells hmass
    p hp hm test htest P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    η δf L hδf hL hamb hδL A hLip hfreqP hcoeffP Cψ Vsp Merr
  let _ := coefficientTorus_compact_of_lattice (K := Fin dim) U
  let _ : MeasurableSpace (CoefficientTorus (K := Fin dim) U) := borel _
  let _ : BorelSpace (CoefficientTorus (K := Fin dim) U) := ⟨rfl⟩
  unfold allocatedRefinedReferenceTailBound
  intro coefficientScale chart region H T Vs hpivot f ψ scale window F factor error u r
  let y := principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u (reference u r)
  have hgeo (t : X) := allocatedNarrow_reference_jet_geometry B U b S (fun _ => 0) x y N q hN hq
    hW hτ hξ1 hρ hsizeSp hρ8 hρshift t
  have hH (t) : 0 < H t := (hgeo t).1
  have hT (t) : 0 < T t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2
  have hCψ : 0 ≤ Cψ := pow_nonneg (mul_nonneg (by positivity)
    (anisotropicSpatialDensityCap_nonneg selection (by positivity))) _
  have hψ (w) (hw : w ∈ window) : ‖ψ u r w‖ ≤ Cψ :=
    allocatedReferenceSpatialProxy_bound B U b S x y hM selection hx modulus hspatialPeriod H hH hW hbudget hmesh w hw
  have h := htail hP hX hdim U (probabilityAddHaar _) ν p hp hm d q hq
    (Real.exp_pos P).le le_rfl hτ hε hτP hεP hstride (fun t => (N t : ℝ)) hsize hrank hRank
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y) (allocatedPhysicalCubeDirections B U b S x y)
    base cells Vs (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass H T hH hT
    (Nat.cast_pos.mpr S.positive) (trimmedSpatial_scale_ratio hW N q)
    (fun t => (hgeo t).2.1) (fun t => (hgeo t).2.2.1) (fun t => (hgeo t).2.2.2)
    (ψ u r) hCψ hψ test htest B b S o hR hσ x u (reference u r) jetRows hb bW modulus hperiod
    η C V hC hV hδf hL hamb hδL hLip hfreqP hcoeffP
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z η : ℝ)

omit [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
  [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedRefinedTupleScalarEstimate_mono {Ea Eb : ℝ} (hZ : 0 ≤ Z)
    (hestimate : allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z Ea)
    (herror : Ea ≤ Eb) :
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z Eb := by
  unfold allocatedRefinedTupleScalarEstimate at hestimate ⊢
  dsimp only at hestimate ⊢
  exact hestimate.trans (add_le_add le_rfl (div_le_div_of_nonneg_right herror hZ))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

def AllocatedIdealReferenceTailAt (K : ℕ) : Prop :=
    ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (modulus : ℕ) [NeZero modulus]
    (_hspatialPeriod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    {mesh : ℝ} (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ z, ‖test z‖ ≤ 1)
    {D Psp pNum E e w lengthLog Rrank : ℝ}
    (_hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (_hPsp : 0 ≤ Psp) (_hpNum : 0 ≤ pNum) (_hE : 0 ≤ E)
    (_he : 0 ≤ e) (_hw : 0 ≤ w) (_hlengthLog : 0 ≤ lengthLog)
    (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp) (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (_hX : (Fintype.card X : ℝ) ≤ pNum)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ pNum)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hτP : 1 / τ ≤ Real.exp pNum) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp pNum)
    (_herrorNum : profileReferenceErrorLog Psp E ≤ pNum)
    (_hmodulus : modulus ≤ M ^ (m + 1)) (_hMP : (M : ℝ) ≤ Real.exp Psp)
    (_hS : (S.value : ℝ) ≤ Real.exp lengthLog)
    {Dsp : ℝ} (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let gainLog := allocatedProfileGainLog m D Psp w
    let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
    let Pout := allocatedProfileFourierOutput input
    (∀ t, Real.exp ((Pout + K) ^ K) ≤ (N t : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j)) →
    Real.exp ((Pout + K) ^ K) ≤ Rrank →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ) B U b hR hσ S x jetRows X hM selection hx modulus
      q reference hb o bW d N hW mesh base cells (physicalCubeEuclideanSample U d p hm) test
      (physicalIdealErrorShare (allocatedReferenceIdealError m D Psp E) (allocatedIdealVolumeEnvelope m D pNum))
      (Z * Real.exp (-E))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_ideal_reference_tail (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ AllocatedIdealReferenceTailAt m dim K := by
  obtain ⟨K, hK, htail⟩ := exists_allocated_reference_tail_bound m dim
  refine ⟨K, hK, ?_⟩
  unfold AllocatedIdealReferenceTailAt
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x _ hb o Q _ bW d _ C V hC hV ν _ _
    M hM selection hx modulus _ hspatialPeriod hperiod X _ _ q hq reference N hN
    W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget mesh hmesh base cells hmass
    p hp hm test htest D Psp pNum E e w lengthLog Rrank hd hPsp hpNum hE he hw hlengthLog
    hmPsp hdimPsp hGPsp hXPsp hX hdim hCP hVP hτP hstride herrorNum hmodulus hMP hS
    Dsp hDsp hWscale gainLog input Pout hsize hrank hRank Z hZ
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let accuracy := profileReferenceAccuracy Psp E
  have hacc := profileReferenceAccuracy_bounds hPsp hE
  have haccInv : accuracy⁻¹ ≤ Real.exp pNum := hacc.2.2.le.trans (Real.exp_le_exp.mpr herrorNum)
  have hJQ := allocatedProfile_dimensions U b o B hd hb bW
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hd.nonneg hPsp hw
  have herror := allocatedReferenceIdealError_nonneg m hd.nonneg hPsp hE
  have hvolume : 0 ≤ allocatedIdealVolumeEnvelope m D pNum := by
    have hs := allocatedSupportEnvelope_nonneg m hd.nonneg hpNum
    unfold allocatedIdealVolumeEnvelope
    exact mul_nonneg hd.nonneg (by linarith)
  let η : ℝ≥0 := ⟨physicalIdealErrorShare (allocatedReferenceIdealError m D Psp E)
    (allocatedIdealVolumeEnvelope m D pNum), (physicalIdealErrorShare_pos _ _).le⟩
  have hη : η ≤ 1 := physicalIdealErrorShare_le_one herror hvolume
  let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus)
  have hA : (A : ℝ) ≤ Real.exp gainLog := by
    have h := allocatedProfileGain_le_exp B hd hJQ.2 M modulus hmodulus 1 hPsp hw
      hMP (Real.one_le_exp hw)
    simpa only [one_pow, mul_one] using h
  obtain ⟨hL, hpOut, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedIdealCoefficient_fourier_budget B hd U b S hpNum he hgain hlengthLog hJQ.1
      η A hη hA hS C V hCP hVP haccInv
  have hPout : 0 ≤ Pout := hpNum.trans hpOut
  have hraw := htail B U b hR hσ S x hb o bW d C V hC hV ν hM selection hx modulus
    hspatialPeriod hperiod q hq reference N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget
    hmesh base cells hmass p hp hm test htest hPout (hX.trans hpOut) (hdim.trans hpOut)
    (hτP.trans (Real.exp_le_exp.mpr hpOut))
    (fun t => (hstride t).trans (Real.exp_le_exp.mpr hpOut)) hacc.1
    (by simpa only [one_div] using haccInv.trans (Real.exp_le_exp.mpr hpOut))
    hsize hrank hRank η hacc.1 hL hamb hδL hLip hfreq hcoeff
  let Cψ := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
  let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
    (((1 + W) / S.value) ^ dim) ^ Fintype.card X
  let Merr := (η : ℝ) * A *
    (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
      Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)
  have hMerr : Merr ≤ accuracy := by
    dsimp only [Merr, A]
    rw [Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg jets Q modulus)]
    exact allocatedIdealCoefficientMass_bound B hd J Q C hpNum hPsp hJQ.1 hJQ.2 hCP
      M modulus hmodulus hMP
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast (Nat.succ_le_iff.mpr S.positive)
  have hper := coefficientErrorPeriod_exp_sq hPsp hmPsp hMP hmodulus
  have hspatial := coefficientErrorSpatialFactor_exp_bound dim X selection hPsp hM hMP hper
    hdimPsp hGPsp hXPsp hS1 hW hDsp hWscale
  have hsmall : (Cψ * (Vsp * (Merr + 2 * accuracy + accuracy))) / Z ≤ Real.exp (-E) := by
    simpa only [Cψ, Vsp, mul_assoc] using profileReferenceAccuracy_normalized_error
      hspatial.1 hspatial.2 hMerr (le_refl accuracy) (le_refl accuracy) hZ
  have hZpos : 0 < Z := by linarith
  have htotal : Cψ * (Vsp * (Merr + 2 * accuracy + accuracy)) ≤ Z * Real.exp (-E) := by
    simpa only [mul_comm] using (div_le_iff₀ hZpos).mp hsmall
  dsimp only [allocatedRefinedReferenceTailBound] at hraw ⊢
  intro u r
  exact (hraw u r).trans htotal

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCenteredJointSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

noncomputable def allocatedTupleSpatialError {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (selection : I ↪ J) (N : Type*) [Fintype N] (M period : ℕ)
    (Czero rho xi W delta mesh : ℝ) : ℝ :=
  let gamma := (period : ℝ) ^ Fintype.card (Unit ⊕ I)
  let K := anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * (1 + W)
  let Eone := anisotropicSpatialError selection N M (1 / (M : ℝ)) Czero rho xi + gamma * K * delta
  (n : ℝ) * (Eone + 4 * gamma * K * mesh) *
    (1 + gamma * anisotropicSpatialDensityCap selection (1 / (M : ℝ)) + Eone) ^ n

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

noncomputable def allocatedRefinedTupleDifference : ℂ :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ (Fin dim)) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    let target := fun u r => ∑ t : cells × window,
      factor u r t * (proxy u r (point (F u r t.1 t.2.val)) : ℂ)
    (whole).complexMean source / (Z : ℂ) -
      ((frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (target u))) /
        (Z : ℂ)

omit [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
  [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedRefinedTupleScalarEstimate_iff {Etail : ℝ} :
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z Etail ↔
    ‖allocatedRefinedTupleDifference B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass point test Z‖ ≤
      Cg * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ) / Z +
      allocatedTupleSpatialError (Fintype.card X) selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus
        C₀ ρ ξ W δ mesh * coarseReferenceMassConstant dim X W S.value / Z + Etail / Z := Iff.rfl

omit [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
  [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedRefinedTupleDifference_exp_bound {E : ℝ}
    (hZ : 1 / 2 ≤ Z)
    (hestimate : allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z
        (Z * normalizedSpatialShare E))
    (hboundary : Cg * (24 * (probabilityProfileLipschitz : ℝ) *
      Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ) ≤ normalizedSpatialShare E / 2)
    (hspatial : allocatedTupleSpatialError (Fintype.card X) selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus
      C₀ ρ ξ W δ mesh * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare E / 2) :
    ‖allocatedRefinedTupleDifference B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass point test Z‖ ≤ Real.exp (-E) := by
  have hZpos : 0 < Z := by linarith
  have hshare : 0 < normalizedSpatialShare E := Real.exp_pos _
  have hscaled := mul_le_mul_of_nonneg_left hZ hshare.le
  have hfirst : Cg * (24 * (probabilityProfileLipschitz : ℝ) *
      Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ) / Z ≤ normalizedSpatialShare E := by
    apply (div_le_iff₀ hZpos).mpr
    linarith
  have hsecond : allocatedTupleSpatialError (Fintype.card X) selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus
      C₀ ρ ξ W δ mesh * coarseReferenceMassConstant dim X W S.value / Z ≤ normalizedSpatialShare E := by
    apply (div_le_iff₀ hZpos).mpr
    linarith
  have hthird : Z * normalizedSpatialShare E / Z = normalizedSpatialShare E := by field_simp
  have h := (allocatedRefinedTupleScalarEstimate_iff B U b hR hσ S x rows X hM selection hx modulus s hA
    q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass point test Cg Z).mp hestimate
  rw [hthird] at h
  have hthree : 3 * normalizedSpatialShare E ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp 2 * normalizedSpatialShare E := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hshare.le
      _ = _ := by unfold normalizedSpatialShare; rw [← Real.exp_add]; congr 1; ring
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem allocatedTupleSpatialError_mono_mesh {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (selection : I ↪ J) (N : Type*) [Fintype N] (M period : ℕ)
    {Czero rho xi W delta mesh small : ℝ}
    (hC : 0 ≤ Czero) (hρ : 0 ≤ rho) (hξ : 0 ≤ xi) (hW : 0 ≤ W)
    (hδ : 0 ≤ delta) (hmesh : small ≤ mesh) :
    allocatedTupleSpatialError n selection N M period Czero rho xi W delta small ≤
      allocatedTupleSpatialError n selection N M period Czero rho xi W delta mesh := by
  have hκ : 0 ≤ 1 / (M : ℝ) := by positivity
  have hE := anisotropicSpatialError_nonneg selection N M hκ hC hρ hξ
  have hcap := anisotropicSpatialDensityCap_nonneg selection hκ
  have hlip := anisotropicSpatialDensityLip_nonneg selection hκ
  unfold allocatedTupleSpatialError
  dsimp only
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_left
    · apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hmesh (by positivity)
    · positivity
  · positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

noncomputable def allocatedProjectedTupleSource : ℂ :=
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    (whole).complexMean source / (Z : ℂ)

noncomputable def allocatedOriginalTupleSource
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j) : ℂ :=
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let source := fun y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (density (affineSampleCoefficientTorus U
            (fun j => translate (fun t => (base t : ℝ)) (poly j))
            (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (poly j) (hmem j))
            (fun k t => (z (k, t) : ℝ))) : ℂ))
    (whole).complexMean source / (Z : ℂ)

noncomputable def allocatedRefinedTupleReference : ℂ :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun u r (v : X → (Unit ⊕ (Fin dim)) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r))) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let factor := fun u r (t : cells × window) =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ u r t.2.val / (A : ℂ)) * test (F u r t.1 t.2.val)
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let target := fun u r => ∑ t : cells × window,
      factor u r t * (proxy u r (point (F u r t.1 t.2.val)) : ℂ)
    ((frozen).complexMean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (target u))) /
        (Z : ℂ)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (L₀ : ℕ) (hS : S = selectedLayerSamplerScale B U b R σ hR hσ L₀)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
variable (c : ∀ j, U j)
variable (hc : coefficientConstantCenter U center =
  -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
    (constantCoefficientArray U (fun s => c s.1))))
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "density" => jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center
local notation "hdensity" => jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ poly hmem center
local notation "Z" => selectedJointDensityMass bases stride cells widths density
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "centeredPoly" => (fun j => subtractConstant (Subtype.val (c j)) (poly j))
local notation "centeredMem" => (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (hZ : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center))
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "jointMean" =>
  FiniteProbabilityWeights.complexMean
    (FiniteProbabilityWeights.prod whole
      (selectedJointFiniteLaw bases hbases stride cells widths hwidths hmass density hdensity hZ))
    (fun z => test (physicalCubeRootDifferences
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (Prod.fst z))
      (allocatedPhysicalCubeDirections B U b S x (Prod.fst z))
      (Subtype.val (Prod.fst (Prod.snd z))) (Subtype.val (Prod.snd (Prod.snd z)))))
local notation "source" => (fun a =>
  allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ a cells hmass
    test Z centeredPoly centeredMem)

include hS hc in
set_option maxHeartbeats 535000 in
theorem allocatedOriginalTupleSource_centered_jointMean :
    jointMean = 𝔼 a ∈ bases, source a := by
  have hmatch (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :=
    allocatedJointDensity_subtractConstant B U b hb o R σ hR hσ L₀ S hS poly hmem center c hc a z
  have hlocal (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) :
      (selectedJointFiniteLaw bases hbases stride cells widths hwidths hmass density hdensity hZ).complexMean
        (fun z => test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val)) =
        (𝔼 a ∈ bases, ∑' z, ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
          (test (physicalCubeRootDifferences
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) a z) * (density a z : ℂ))) / (Z : ℂ) := by
    let f := fun a z => test (physicalCubeRootDifferences
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U b S x y) a z)
    rw [selectedJointFiniteLaw_complexMean bases hbases stride cells widths hwidths hmass
      density hdensity hZ f, FiniteProbabilityWeights.normalizedDensityTest,
      selectedJointReference_densityMass, selectedJointReference,
      FiniteProbabilityWeights.complexMean_prod]
    rw [FiniteProbabilityWeights.uniformFinset_complexMean bases hbases
      (fun a => (selectedResidueFiniteLaw stride cells widths hwidths hmass).complexMean
        (fun z => (density a z.val : ℂ) * f a z.val))]
    refine congrArg (fun v : ℂ => v / (Z : ℂ)) ?_
    apply Finset.expect_congr rfl
    intro a _
    rw [selectedResidueFiniteLaw_complexMean stride cells widths hwidths hmass
      (fun z => (density a z : ℂ) * f a z)]
    apply tsum_congr
    intro z
    change _ * ((density a z : ℂ) * f a z) = _ * (f a z * (density a z : ℂ))
    rw [mul_comm (density a z : ℂ) (f a z)]
  rw [FiniteProbabilityWeights.complexMean_prod]
  simp_rw [hlocal]
  rw [FiniteProbabilityWeights.complexMean_div_const, FiniteProbabilityWeights.complexMean_finset_expect]
  simp only [allocatedOriginalTupleSource, hmatch, Finset.expect_eq_sum_div_card,
    Finset.sum_div, div_div, mul_comm]

include hS hc in
theorem allocatedCenteredJointSource_comparison (reference : (X → ℤ) → ℂ) {ε : ℝ}
    (hcomparison : ∀ a ∈ bases, ‖source a - reference a‖ ≤ ε) :
    ‖jointMean - (𝔼 a ∈ bases, reference a)‖ ≤ ε := by
  rw [allocatedOriginalTupleSource_centered_jointMean B U b hR hσ S L₀ hS x X hb o
    poly hmem center c hc N hN hW hτ hξ stride cells bases hbases hmass hZ test,
    ← Finset.expect_sub_distrib]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le hbases hcomparison)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedProfileErrorStandardFourier
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin q) ((j : ℕ) + 1))

local notation "output" => (Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets (Sigma.fst (Subtype.val a)))

theorem exists_allocated_profile_error_standard_fourier (d : ℕ) (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ P)
    (hLip : (allocatedProfileErrorLip B U b S (O := jets) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j e, e.degree ≤ j.val + 1 → ∀ i,
        |(frequency a j e i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4) * d) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedProfileErrorCap B U b S (O := jets) A Cf Cg V ∧
      ∀ y, ‖(allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d
        (standardPhysicalJetMap U y) : ℂ) - coefficientTorusFourierSum U frequency c y‖ ≤ δ := by
  obtain ⟨F, inst, frequency, c, hcard, hfreq, hsum, herr⟩ :=
    exists_allocated_profile_error_fourier B U b S o hR hσ x u v rows A f g hf hg hfb hgb C V hC hV hδ hP hdim hLip hδP
  let _ : Fintype F := inst
  refine ⟨F, inst, fun a => standardJetFrequency d (frequency a), c, hcard, ?_, hsum, ?_⟩
  · intro a j e he i
    exact standardJetFrequency_bound d (frequency a) (hfreq a) j e he i
  · intro y
    change ‖(allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g
      (coveredJetAmbientTorus U d (standardPhysicalJetMap U y)) : ℂ) -
        ∑ a, c a * coefficientTorusCharacter U (standardJetFrequency d (frequency a)) y‖ ≤ δ
    simpa only [standardJetFrequency_character] using
      herr (coveredJetAmbientTorus U d (standardPhysicalJetMap U y))

theorem allocatedProfileErrorMajorant_sample {X : Type*} (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : X → (Unit ⊕ Fin q) → ℤ) :
    allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d
        (physicalCubeEuclideanSample U d p hm z) =
      allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g 1
        (physicalCubeEuclideanSample U 1 p hm z) := by
  unfold allocatedProfileErrorMajorant
  rw [coveredJetAmbientTorus_sample]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSiteEnvelopeGain
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def allocatedSiteEnvelopeGain {A : Type*} [Semiring A] (m : ℕ) (D p : A) : A :=
  allocatedProfileGainLog m D p ((m * 2 ^ (m + 1) : ℕ) * p)

def allocatedSiteEnvelopeMassLog {A : Type*} [Semiring A] (m : ℕ) (D p : A) : A :=
  allocatedSiteEnvelopeGain m D p + D * ((m + 3 : ℕ) * D + 6) + 1

theorem allocatedSiteEnvelopeGain_nonneg (m : ℕ) {D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) : 0 ≤ allocatedSiteEnvelopeGain m D p :=
  allocatedProfileGainLog_nonneg m hD hp (mul_nonneg (Nat.cast_nonneg _) hp)

theorem allocatedSiteEnvelope_sample_mass_le (m : ℕ) {D p A : ℝ} {N q : ℕ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hN : (N : ℝ) ≤ D) (hq : (q : ℝ) ≤ D)
    (hA : A ≤ Real.exp (allocatedSiteEnvelopeGain m D p)) :
    A * Real.exp ((N : ℝ) * (((m : ℝ) + 3) * q + 6)) + 2 * (1 / 4 : ℝ) + 1 / 4 ≤
      Real.exp (allocatedSiteEnvelopeMassLog m D p) := by
  let shape : ℝ := D * (((m : ℝ) + 3) * D + 6)
  have hs : 0 ≤ shape := by dsimp only [shape]; positivity
  have hg := allocatedSiteEnvelopeGain_nonneg m hD hp
  have hshape : (N : ℝ) * (((m : ℝ) + 3) * q + 6) ≤ shape := by
    dsimp only [shape]
    exact mul_le_mul hN (by gcongr) (by positivity) hD
  have hterm : A * Real.exp ((N : ℝ) * (((m : ℝ) + 3) * q + 6)) ≤
      Real.exp (allocatedSiteEnvelopeGain m D p + shape) := by
    calc
      _ ≤ Real.exp (allocatedSiteEnvelopeGain m D p) *
          Real.exp ((N : ℝ) * (((m : ℝ) + 3) * q + 6)) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
      _ ≤ Real.exp (allocatedSiteEnvelopeGain m D p) * Real.exp shape :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshape) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hunit : 1 ≤ Real.exp (allocatedSiteEnvelopeGain m D p + shape) :=
    Real.one_le_exp_iff.mpr (add_nonneg hg hs)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 2 * Real.exp (allocatedSiteEnvelopeGain m D p + shape) := by linarith
    _ ≤ Real.exp 1 * Real.exp (allocatedSiteEnvelopeGain m D p + shape) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      simp only [allocatedSiteEnvelopeMassLog, shape, Nat.cast_add, Nat.cast_ofNat]
      ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedReferenceSpatialRemeshing
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

theorem canonicalSpatialSiteDensity_lipschitz_ratio {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L κ : ℝ} (hW : 0 ≤ W) (hL : 0 < L) (hκ : 0 < κ)
    (hr : ∀ j, |(root j : ℝ)| ≤ 1 + W) (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    {Q : ℝ≥0} (hQ : 1 ≤ Q) (hratio : (1 + W) / L ≤ Q) :
    LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ) * Q)
      (canonicalSpatialSiteDensity s root D hp W L hW hL) := by
  have ha : 0 < 1 + W := by linarith
  have h := anisotropicSpatialKernelDensity_bounds root D s ha zero_lt_one hL hκ
    (fun j => by simpa only [mul_one] using hr j) hD hminor
  have hlip : LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ))
      (canonicalSpatialKernelDensity s root D hp W L hW hL) := h.2
  apply coordinateRescaledDensity_lipschitz _ _ hlip
  intro i
  cases i with
  | inl i =>
    change |(1 + W) / (1 + W)| ≤ (Q : ℝ)
    rw [div_self ha.ne', abs_one]
    exact_mod_cast hQ
  | inr i =>
    change |(1 + W) / (L * 1)| ≤ (Q : ℝ)
    rw [mul_one, abs_of_pos (div_pos ha hL)]
    exact hratio

theorem canonicalSpatialSiteDensity_lipschitz_linear_width {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    (n : ℕ) {L κ : ℝ} (hL : 0 < L) (hL1 : 1 ≤ L) (hκ : 0 < κ)
    (hr : ∀ j, |(root j : ℝ)| ≤ 1 + n * L) (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ) * (n + 1))
      (canonicalSpatialSiteDensity s root D hp (n * L) L (by positivity) hL) := by
  apply canonicalSpatialSiteDensity_lipschitz_ratio s root D hp (by positivity) hL hκ hr hD hminor
  · exact le_add_of_nonneg_left zero_le
  · push_cast
    apply (div_le_iff₀ hL).mpr
    nlinarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

noncomputable def allocatedRefinedSpatialKernel :=
    let H := trimmedSpatialRootScale τ N q
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    fun u r (v : X → (Unit ⊕ Fin dim) → ℤ) => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus)))
        modulus f (H t) 4 mesh (v t)

noncomputable def allocatedRefinedReferenceReconstruction :=
    fun u r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r)))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q

noncomputable def allocatedRefinedReferenceProfile :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r)
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))

noncomputable def allocatedRefinedReferenceSpatialMass : ℝ :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let window := spatialWindow H 4
    let F := fun u r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u (reference u r)))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u (reference u r))) base
      (boundedColumnResidueRepresentative q a.val) q
    let proxy := fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r)
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let mass := fun u r => ∑ t : cells × window,
      selectedResidueCellWeight q cells V t.1 * |proxy u r (point (F u r t.1 t.2.val))| / A
    (frozen).mean (fun u => ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean (mass u)) / Z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRefinedReferenceSpatialMass_nonneg
    (hvolume : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i)
    (hZ : 0 < Z) :
    0 ≤ allocatedRefinedReferenceSpatialMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d N base cells point Z := by
  unfold allocatedRefinedReferenceSpatialMass
  dsimp only
  apply div_nonneg _ hZ.le
  apply FiniteProbabilityWeights.mean_nonneg
  intro u
  apply FiniteProbabilityWeights.mean_nonneg
  intro r
  apply Finset.sum_nonneg
  intro t _
  exact div_nonneg
    (mul_nonneg (selectedResidueCellWeight_nonneg _ _ _ _) (abs_nonneg _)) hvolume.le

theorem allocatedRefinedTupleReference_mesh_error (coarse E : ℝ)
    (hvolume : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i)
    (hZ : 0 < Z) (hE : 0 ≤ E) (htest : ∀ v, ‖test v‖ ≤ 1)
    (hspatial : ∀ u r v, v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4 →
      ‖allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh u r v -
        allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW coarse u r v‖ ≤ E) :
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW mesh base cells point test Z -
      allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW coarse base cells point test Z‖ ≤
      E * allocatedRefinedReferenceSpatialMass (τ := τ) (ξ := ξ) (W := W)
        B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d N base cells point Z := by
  classical
  let H := trimmedSpatialRootScale τ N q
  let T := trimmedSpatialSlopeScale W τ N q
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
  let index := cells × spatialWindow (α := Fin dim) H 4
  let F := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells
  let profile := allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d
  let fineKernel := allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh
  let coarseKernel := allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW coarse
  have h := norm_nested_spatial_reference_sub
    (allocatedFrozenTupleWeights (α := Fin dim) B U b S)
    ((allocatedLongTupleWeights (α := Fin dim) B U b S).fiberLaw
      (principalResidueLabel (residueRefinedPeriod modulus q)))
    (fun t : index => selectedResidueCellWeight q cells V t.1)
    (fun u r (t : index) => profile u r (point (F u r t.1 t.2.val)))
    (fun u r (t : index) => fineKernel u r t.2.val)
    (fun u r (t : index) => coarseKernel u r t.2.val)
    (fun u r (t : index) => test (F u r t.1 t.2.val))
    (A := A) hvolume hE hZ
    (fun _ => selectedResidueCellWeight_nonneg _ _ _ _)
    (fun _ _ _ => htest _) (fun u r t => hspatial u r t.2.val t.2.property)
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (q : X → ℕ)

variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (mesh : ℝ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

include hN hτ in
theorem allocatedRefinedSpatialKernel_remesh (Q : ℝ≥0) (hQ : 1 ≤ Q)
    (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hq : ∀ t, 0 < q t) (hmesh : 0 < mesh) (coarse : ℝ) (hcoarse : 0 < coarse) :
    ∀ u r v, v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4 →
      ‖allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh u r v -
        allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW coarse u r v‖ ≤
      Fintype.card X *
        (4 * (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (mesh + coarse)) *
        (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X := by
  intro u r v hv
  let root := fun g => (0 : ℤ) + (x g none : ℤ)
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection
  let C := Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)
    (liftResidueMatrix (integerResidueMatrix
      (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u (reference u r))) modulus))
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x root hκ hx
  let f := canonicalSpatialSiteDensity selection root (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  have hL1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hroot' : ∀ g, |(root g : ℝ)| ≤ 1 + W := by
    intro g
    simpa only [root, zero_add] using hroot g
  have hD : ∀ i g, |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value := by
    intro i g
    have hg := Finset.mem_Ico.mp (x g (some i)).property
    change |((x g (some i) : ℤ) : ℝ)| ≤ S.value
    exact_mod_cast abs_le.mpr ⟨hg.1, hg.2.le⟩
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := canonicalSpatialSiteDensity_lipschitz_ratio selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hκ hroot' hD hminor hQ hratio
  have hcap := (canonicalSpatialSiteDensity_bounds selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hL1 hκ hroot' hD hminor).1
  have hfull : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤ pivotFullImage A C := by
    dsimp only [A, C]
    rw [pivotFullImage_split]
    exact hperiod.trans le_sup_left
  have hi : ((pivotFullImage A C).toAddSubgroup.index : ℝ) ≤
      (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) := by
    exact_mod_cast residueLatticeImage_index_le _ modulus hfull
  have hH : ∀ t, 0 < trimmedSpatialRootScale τ N q t :=
    fun t => (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
  have hv' := (mem_spatialWindow_scaled_iff (trimmedSpatialRootScale τ N q) hH 4 v).mp hv
  have h := vectorSpatialSiteApprox_remesh A (fun _ : X => C) modulus (fun _ => hfull)
    (fun _ => f) (fun _ => hf) (trimmedSpatialRootScale τ N q) (by positivity)
    (anisotropicSpatialDensityCap_nonneg selection hκ.le) (fun _ => hi) (fun _ => hcap)
    (by norm_num : (0 : ℝ) < 4) hmesh hcoarse v hv'
  simpa only [allocatedRefinedSpatialKernel, f, A, C, root, hp, NNReal.coe_mul,
    Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg selection hκ.le)] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SiteReferenceErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def siteReferenceMassLog {A : Type*} [Semiring A] (m : ℕ) (D P : A) : A :=
  coefficientErrorSpatialLog P + allocatedSiteEnvelopeMassLog m D P

def siteReferenceErrorLog {A : Type*} [Semiring A] (m : ℕ) (D P E : A) : A :=
  siteReferenceMassLog m D P + E + 2

noncomputable def siteReferenceAccuracy (m : ℕ) (D P E : ℝ) : ℝ :=
  Real.exp (-siteReferenceErrorLog m D P E)

theorem siteReferenceAccuracy_pos (m : ℕ) (D P E : ℝ) :
    0 < siteReferenceAccuracy m D P E := Real.exp_pos _

theorem siteReferenceMassLog_nonneg (m : ℕ) {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    0 ≤ siteReferenceMassLog m D P := by
  have hs := coefficientErrorSpatialLog_nonneg hP
  have hg := allocatedSiteEnvelopeGain_nonneg m hD hP
  unfold siteReferenceMassLog allocatedSiteEnvelopeMassLog
  positivity

theorem siteReference_error_le (m : ℕ) {D P E ε Z : ℝ}
    (hε : ε ≤ siteReferenceAccuracy m D P E) (hZ : 1 / 2 ≤ Z) :
    (ε * Real.exp (siteReferenceMassLog m D P)) / Z ≤ Real.exp (-E) := by
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  have hid : siteReferenceAccuracy m D P E * Real.exp (siteReferenceMassLog m D P) =
      Real.exp (-E - 2) := by
    rw [siteReferenceAccuracy, ← Real.exp_add]
    congr 1
    unfold siteReferenceErrorLog
    ring
  have hsmall : ε * Real.exp (siteReferenceMassLog m D P) ≤ Real.exp (-E - 2) :=
    (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le).trans_eq hid
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp : 2 * Real.exp (-E - 2) ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (-E - 2) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hzexp := mul_le_mul_of_nonneg_right hZ (Real.exp_pos (-E)).le
  apply (div_le_iff₀ hZ0).mpr
  nlinarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedSiteEnvelopeKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

theorem allocatedSiteEnvelope_kernel_gain {D p : ℝ}
    (h : AllocatedComparisonDimensions (G := G) B α O D)
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ D) (hp : 0 ≤ p)
    {M : ℕ} {κ : ℝ} (hM : 0 < M) (hMp : (M : ℝ) ≤ Real.exp p)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j z, (rows j z).card ≤ j.val + 1)
    (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hperiod_size : period ≤ M ^ (m + 1))
    (d : ℕ) [NeZero d] (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) :
    let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * p
    let Cm : ℝ≥0 := ⟨Real.exp w, (Real.exp_pos w).le⟩
    let A : ℝ≥0 := Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      Cm ^ Fintype.card (LayerSamplerAxis I n)
    (A : ℝ) ≤ Real.exp (allocatedSiteEnvelopeGain m D p) ∧
      ∀ (z : AllocatedLongJetRows B U b S O) (r : ∀ j, O j → Q j → ZMod d),
        |∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)| *
          coefficientDeckJetDensity root dirs rows d r ≤ A := by
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * p
  let Cm : ℝ≥0 := ⟨Real.exp w, (Real.exp_pos w).le⟩
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hp
  have hCm : 1 ≤ (Cm : ℝ) := Real.one_le_exp_iff.mpr hw
  have hm (j : Fin m) (z : O j → ℤ) :
      0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ Cm :=
    ⟨(allocatedIntegerKernelMask_bound B U b S x rows hM selection hx hq hinj hrows j modulus (residue j) z).1,
      allocatedIntegerKernelMask_le_exp B U b S x rows hM selection hx hq hinj hrows hMp j modulus (residue j) z⟩
  constructor
  · exact allocatedProfileGain_le_exp B h hQ M period hperiod_size Cm hp hw hMp le_rfl
  · intro z r
    have hphysical (j : Fin m) : integerScalarLattice (O j) (period : ℤ) ≤
        (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).mulVecLin.range := by
      rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
      exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
    have hd := coefficientDeckJetDensity_period_bound root dirs rows d period hphysical r
    have hmask := allocatedLongJetMask_product_bound B U b S x rows modulus residue hCm hm z
    change _ ≤ ((Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      Cm ^ Fintype.card (LayerSamplerAxis I n) : ℝ≥0) : ℝ)
    simp only [NNReal.coe_mul, NNReal.coe_pow,
      Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
    exact (mul_le_mul hmask hd (coefficientDeckJetDensity_nonneg root dirs rows d r)
      (pow_nonneg Cm.coe_nonneg _)).trans_eq (mul_comm _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedSpatialProjectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

noncomputable def spatialProjectionBudget {T : Type*} [Semiring T] (q : ℕ) (P : T) : T :=
  let j : T := q + 1
  let b := j * (P + 2) + j ^ 2 + j + (P + 2) + 2 * (P + 1) + comparisonProfileBound + 2
  2 * j ^ 2 + (2 * j + 4) * b + (j + 2 * (P + 1)) * (b + 4) + 4 + 4 * P + 12

theorem spatialProjectionBudget_nonneg (q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ spatialProjectionBudget q P := by
  unfold spatialProjectionBudget
  positivity

theorem physicalSpatialLogAllowance_le_projection_budget {K : Type*} [Fintype K]
    {q : ℕ} (s : Fin q ↪ K) {P : ℝ} (hP : 0 ≤ P) (hK : (Fintype.card K : ℝ) ≤ P) :
    physicalSpatialLogAllowance s (P + 2) + 4 * P + 12 ≤ spatialProjectionBudget q P := by
  have hj : (Fintype.card (Unit ⊕ Fin q) : ℝ) = q + 1 := by simp [Nat.cast_add, add_comm]
  have hn : (Fintype.card (Option K) : ℝ) ≤ P + 1 := by
    simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hK 1
  have hd : (Fintype.card (UnselectedColumn (physicalCubePivotIndex s)) : ℝ) ≤ P + 1 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hn
  have hf : (probabilityProfileLipschitz : ℝ) ≤ comparisonProfileBound := by
    apply (Nat.le_ceil _).trans
    unfold comparisonProfileBound
    push_cast
    linarith
  let b : ℝ := (q + 1) * (P + 2) + (q + 1) ^ 2 + (q + 1) +
    (P + 2) + 2 * (P + 1) + comparisonProfileBound + 2
  have hb : physicalSpatialCommonBudget (Fintype.card (Unit ⊕ Fin q))
      (Fintype.card (UnselectedColumn (physicalCubePivotIndex s))) (Fintype.card (Option K)) (P + 2) ≤ b := by
    unfold physicalSpatialCommonBudget affineProfileLogBound
    rw [hj]
    dsimp [b]
    nlinarith
  have hb0 : 0 ≤ physicalSpatialCommonBudget (Fintype.card (Unit ⊕ Fin q))
      (Fintype.card (UnselectedColumn (physicalCubePivotIndex s))) (Fintype.card (Option K)) (P + 2) :=
    (by linarith : 0 ≤ P + 2).trans (physicalSpatialCommonBudget_bounds _ _ _ (by linarith)).1
  unfold physicalSpatialLogAllowance coefficientLogAllowance spatialProjectionBudget
  dsimp only
  rw [hj]
  change 2 * ((q : ℝ) + 1) ^ 2 + (2 * ((q : ℝ) + 1) + 4) * _ +
    (((q : ℝ) + 1) + 2 * (Fintype.card (UnselectedColumn (physicalCubePivotIndex s)) : ℝ)) *
      (_ + 4) + 4 + 4 * P + 12 ≤ _
  gcongr

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedPositiveSpatialComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [DecidableEq (LayerSamplerVariables G I n B)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
variable (selection : α ↪ G)
variable {X : Type*} (W τ : ℝ) (N q : X → ℕ) (d : X)
variable (r : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)

local notation "vars" => LayerSamplerVariables G I n B
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "sel" => selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B)
local notation "A₀" => trimmedSpatialRootScale τ N q d
local notation "R₀" => trimmedSpatialSlopeScale W τ N q d
local notation "inp" => physicalSpatialInputScale (LayerSamplerVariables G I n B) A₀ R₀
local notation "out" => physicalSpatialOutputScale α A₀ R₀ (LayerSamplerScale.value S)
local notation "center" => (fun k : Option (LayerSamplerVariables G I n B) =>
  residueProfileCenter (boundedColumnResidueRepresentative q r) q (k, d))
local notation "C₀" => allocatedPhysicalEntryBudget B U basis S c

theorem allocatedTrimmedSpatial_comparison {κ ρ : ℝ} {M : ℕ}
    (hκ : 0 < κ) (hx : GoodScalarKernelTuple selection κ M x)
    (hW : 0 ≤ W) (hτ : 0 < τ) (hN : 0 < N d) (hq : ∀ e, 0 < q e)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W) (hρ : 1 ≤ ρ)
    (hsize : 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : physicalSpatialMeshCost sel C₀ 2 (affineProductProfileLip (Option vars) 1) ≤ ρ) :
    ∃ (hi : ∀ k, 0 < inp k) (ho : ∀ i, 0 < out i)
      (hp : ((physicalCubeCoefficient root dirs).submatrix id (physicalCubePivotIndex sel)).det ≠ 0)
      (hZ : 0 < shiftedSmoothProductMass center inp),
      ∀ v, |(∏ i, out i) *
          (((shiftedSmoothProductPMF center inp hi hZ).map
            (fun z => physicalCubeCoefficient root dirs *ᵥ z)) v).toReal -
        coefficientImageMask (physicalCubeCoefficient root dirs) out
          (Erdos3.selectedCoefficientDensity (physicalCubeCoefficient root dirs) (physicalCubePivotIndex sel)
            hp inp out hi ho (shiftedUnitProfile center inp)) v| ≤
        physicalSpatialErrorConstant sel M κ C₀ 2 1 (affineProductProfileLip (Option vars) 1) / ρ := by
  have hpos := trimmedSpatial_scales_pos hW hτ N q d hN (hq d)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hlow := trimmedSpatial_scale_lower hW hρ0.le N q d (hq d) hsize
  have hL : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hr : ∀ k, |(root k : ℝ)| * R₀ ≤ A₀ := fun k =>
    trimmedSpatial_root_control hW hτ N q d hN (hq d) root
      ((allocatedPhysicalCube_root_sum B U basis S c x y).trans hbudget) k
  have hd := allocatedPhysicalCube_directions_bound B U basis S x y
  have hkernel := allocatedPhysicalCube_good_kernel B U basis S x y selection hx
  have hcenter : ∀ k, |center k| ≤ inp k := by
    intro k
    have hb := boundedColumnResidueRepresentative_bounds q hq r (k, d)
    have hq0 : (0 : ℝ) < q d := by exact_mod_cast hq d
    have hb0 : (0 : ℝ) ≤ boundedColumnResidueRepresentative q r (k, d) := by exact_mod_cast hb.1
    have ha : |center k| ≤ 1 := by
      change |-(boundedColumnResidueRepresentative q r (k, d) : ℝ) / (q d : ℝ)| ≤ 1
      rw [abs_div, abs_neg, abs_of_pos hq0, abs_of_nonneg hb0]
      apply (div_le_one hq0).mpr
      exact_mod_cast hb.2.le
    apply ha.trans (hρ.trans ?_)
    cases k
    · exact hlow.1
    · exact hlow.2
  have hctrl := physicalCube_pivot_control root dirs sel hpos.1 hpos.2 hL hκ hr hd hkernel.1
  obtain ⟨hZ, he⟩ := physicalCube_shifted_comparison root dirs sel hpos.1 hpos.2 hL hκ hρ0
    (allocatedPhysicalEntryBudget_one_le B U basis S c) hlow.1 hlow.2 hr hd
    (allocatedPhysicalCube_root_entry_bound B U basis S c x y)
    (allocatedPhysicalCube_direction_entry_bound B U basis S c x y) hkernel.1 hkernel.2 center hcenter hmesh
  exact ⟨physicalSpatialInputScale_pos vars hpos.1 hpos.2,
    physicalSpatialOutputScale_pos α hpos.1 hpos.2 hL, hctrl.1, hZ, he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [DecidableEq (LayerSamplerVariables G I n B)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
variable (selection : α ↪ G)
variable {X : Type*} (W τ : ℝ) (N q : X → ℕ) (d : X)
variable (r : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)

local notation "vars" => LayerSamplerVariables G I n B
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "sel" => selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B)
local notation "inp" => physicalSpatialInputScale (LayerSamplerVariables G I n B)
  (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d)
local notation "out" => physicalSpatialOutputScale α
  (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d) (LayerSamplerScale.value S)
local notation "center" => (fun k : Option (LayerSamplerVariables G I n B) =>
  residueProfileCenter (boundedColumnResidueRepresentative q r) q (k, d))
local notation "C₀" => allocatedPhysicalEntryBudget B U basis S c

omit [DecidableEq G] [DecidableEq (LayerSamplerVariables G I n B)] in
theorem allocatedPhysicalEntryBudget_le_exp {b : ℝ} (hb : 0 ≤ b)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hW : W ≤ Real.exp b) (hL : (S.value : ℝ) ≤ Real.exp b) :
    C₀ ≤ Real.exp (b + 2) := by
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 3 * Real.exp b := by
      unfold allocatedPhysicalEntryBudget
      linarith [Real.one_le_exp hb]
    _ ≤ Real.exp b * Real.exp 2 := by nlinarith [Real.exp_nonneg b]
    _ = _ := (Real.exp_add _ _).symm

theorem allocatedTrimmedSpatial_tolerance {κ ε b : ℝ} {M : ℕ}
    (hb : 0 ≤ b) (hκ : 0 < κ) (hε : 0 < ε) (hx : GoodScalarKernelTuple selection κ M x)
    (hW : 0 ≤ W) (hτ : 0 < τ) (hq : ∀ e, 0 < q e)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hWexp : W ≤ Real.exp b) (hLexp : (S.value : ℝ) ≤ Real.exp b)
    (hMexp : (M : ℝ) ≤ Real.exp b) (hκexp : κ⁻¹ ≤ Real.exp b)
    (hqexp : (q d : ℝ) ≤ Real.exp b) (hτexp : τ⁻¹ ≤ Real.exp b) (hεexp : ε⁻¹ ≤ Real.exp b)
    (hsize : Real.exp (physicalSpatialLogAllowance sel (b + 2) + 4 * b + 12) ≤ (N d : ℝ)) :
    ∃ (hi : ∀ k, 0 < inp k) (ho : ∀ i, 0 < out i)
      (hp : ((physicalCubeCoefficient root dirs).submatrix id (physicalCubePivotIndex sel)).det ≠ 0)
      (hZ : 0 < shiftedSmoothProductMass center inp),
      ∀ v, |(∏ i, out i) *
          (((shiftedSmoothProductPMF center inp hi hZ).map
            (fun z => physicalCubeCoefficient root dirs *ᵥ z)) v).toReal -
        coefficientImageMask (physicalCubeCoefficient root dirs) out
          (Erdos3.selectedCoefficientDensity (physicalCubeCoefficient root dirs) (physicalCubePivotIndex sel)
            hp inp out hi ho (shiftedUnitProfile center inp)) v| ≤ ε := by
  let E := physicalSpatialLogAllowance sel (b + 2)
  let ρ := Real.exp (E + b + 2)
  have hb' : 0 ≤ b + 2 := by linarith
  have hbb : Real.exp b ≤ Real.exp (b + 2) := Real.exp_le_exp.mpr (by linarith)
  have hC := allocatedPhysicalEntryBudget_le_exp B U basis S c W hb hbudget hWexp hLexp
  have hconstants := physicalSpatial_constants_le_exp sel hb' hκ
    (zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U basis S c))
    (hMexp.trans hbb) (hκexp.trans hbb) hC
  have hnumerics := physicalSpatial_tolerance_numerics hb
    (physicalSpatialLogAllowance_nonneg sel hb') hW (Nat.cast_nonneg (q d))
    hτ hWexp hqexp hτexp hεexp hsize
  have hρ : 0 < ρ := Real.exp_pos _
  have htolerance := enormousCoefficient_tolerance_arithmetic (Real.exp_nonneg E) hρ hε hnumerics.2.1
  have hN : 0 < N d := by
    exact_mod_cast (Real.exp_pos (E + 4 * b + 12)).trans_le hsize
  obtain ⟨hi, ho, hp, hZ, he⟩ := allocatedTrimmedSpatial_comparison B U basis S c x y selection
    W τ N q d r hκ hx hW hτ hN hq hbudget hnumerics.1 hnumerics.2.2
    (hconstants.1.trans htolerance.1)
  refine ⟨hi, ho, hp, hZ, fun v => (he v).trans ?_⟩
  exact (div_le_div_of_nonneg_right hconstants.2 hρ.le).trans htolerance.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [DecidableEq (LayerSamplerVariables G I n B)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
variable (selection : α ↪ G)
variable {X : Type*} [Fintype X] (W τ : ℝ) (N q : X → ℕ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "sel" => selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B)
local notation "V" => trimmedSpatialWidths (K := vars) W τ N
local notation "width" => residueProfileWidth q V
local notation "out" => (fun d => physicalSpatialOutputScale α
  (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d) (LayerSamplerScale.value S))
local notation "center" => (fun r => residueProfileCenter (boundedColumnResidueRepresentative q r) q)
local notation "mat" => physicalCubeCoefficient root dirs
local notation "pivot" => physicalCubePivotIndex sel

theorem allocatedTrimmedSpatial_product_data {κ ε b : ℝ} {M : ℕ}
    (hb : 0 ≤ b) (hκ : 0 < κ) (hε : 0 < ε) (hx : GoodScalarKernelTuple selection κ M x)
    (hW : 0 ≤ W) (hτ : 0 < τ) (hq : ∀ d, 0 < q d)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hWexp : W ≤ Real.exp b) (hLexp : (S.value : ℝ) ≤ Real.exp b)
    (hMexp : (M : ℝ) ≤ Real.exp b) (hκexp : κ⁻¹ ≤ Real.exp b)
    (hqexp : ∀ d, (q d : ℝ) ≤ Real.exp b) (hτexp : τ⁻¹ ≤ Real.exp b) (hεexp : ε⁻¹ ≤ Real.exp b)
    (hsize : ∀ d, Real.exp (physicalSpatialLogAllowance sel (b + 2) + 4 * b + 12) ≤ (N d : ℝ)) :
    ∃ (hV : ∀ z, 0 < V z) (hP : ∀ d i, 0 < out d i) (hp : ((mat).submatrix id pivot).det ≠ 0),
      (∀ d i, 1 ≤ out d i) ∧
      (∀ r z, |center r z| ≤ width z) ∧
      (∀ d i k, |normalizedIntegerColumns mat (fun k => width (k, d)) (out d) i k| ≤ 1) ∧
      ∀ r, ∃ hc : 0 < shiftedSmoothProductMass (center r) width,
        ∀ d v, |(∏ i, out d i) *
          (((shiftedSmoothProductPMF (fun k => center r (k, d)) (fun k => width (k, d))
            (fun k => residueProfileWidth_pos q V hq hV (k, d))
            (shiftedSmoothProductMass_slice_pos (center r) width
              (residueProfileWidth_pos q V hq hV) hc d)).map (fun z => mat *ᵥ z)) v).toReal -
          coefficientImageMask mat (out d)
            (Erdos3.selectedCoefficientDensity mat pivot hp (fun k => width (k, d)) (out d)
              (fun k => residueProfileWidth_pos q V hq hV (k, d)) (hP d)
              (shiftedUnitProfile (fun k => center r (k, d)) (fun k => width (k, d)))) v| ≤ ε := by
  have hN (d) : 0 < N d := by
    exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
  have hscales (d) := trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)
  have hL : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hL1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hP (d) := physicalSpatialOutputScale_pos α (hscales d).1 (hscales d).2 hL
  have hroot (k) : |(root k : ℝ)| * 1 ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U basis S c x y k).trans hbudget
    linarith
  have hp := (physicalCube_pivot_control root dirs sel (by linarith : 0 < 1 + W) zero_lt_one hL hκ
    hroot (allocatedPhysicalCube_directions_bound B U basis S x y)
    (allocatedPhysicalCube_good_kernel B U basis S x y selection hx).1).1
  have hlower (d) : 1 ≤ trimmedSpatialRootScale τ N q d ∧ 1 ≤ trimmedSpatialSlopeScale W τ N q d := by
    have hn := physicalSpatial_tolerance_numerics hb
      (physicalSpatialLogAllowance_nonneg sel (by linarith : 0 ≤ b + 2)) hW (Nat.cast_nonneg (q d))
      hτ hWexp (hqexp d) hτexp hεexp (hsize d)
    have hl := trimmedSpatial_scale_lower hW (zero_le_one.trans hn.1) N q d (hq d) hn.2.2
    exact ⟨hn.1.trans hl.1, hn.1.trans hl.2⟩
  have hw1 (z : Option vars × X) : 1 ≤ width z := by
    have he := congrFun (trimmedSpatial_residue_scale (K := vars) W τ N q z.2) z.1
    rw [he]
    cases z.1
    · exact (hlower z.2).1
    · exact (hlower z.2).2
  have hlocal (r) (d) := allocatedTrimmedSpatial_tolerance B U basis S c x y selection W τ N q d r
    hb hκ hε hx hW hτ hq hbudget hWexp hLexp hMexp hκexp (hqexp d) hτexp hεexp (hsize d)
  refine ⟨hV, hP, hp, ?_, ?_, ?_, ?_⟩
  · intro d i
    cases i
    · exact (hlower d).1
    · exact one_le_mul_of_one_le_of_one_le hL1 (hlower d).2
  · intro r z
    have hr := boundedColumnResidueRepresentative_bounds q hq r z
    have hq0 : (0 : ℝ) < q z.2 := by exact_mod_cast hq z.2
    have hr0 : (0 : ℝ) ≤ boundedColumnResidueRepresentative q r z := by exact_mod_cast hr.1
    apply le_trans (b := 1) _ (hw1 z)
    change |-(boundedColumnResidueRepresentative q r z : ℝ) / (q z.2 : ℝ)| ≤ 1
    rw [abs_div, abs_neg, abs_of_pos hq0, abs_of_nonneg hr0]
    exact (div_le_one hq0).mpr (by exact_mod_cast hr.2.le)
  · intro d i k
    rw [trimmedSpatial_residue_scale]
    exact physicalCube_normalized_entry_bound root dirs (hscales d).1 (hscales d).2 hL
      (fun k => trimmedSpatial_root_control hW hτ N q d (hN d) (hq d) root
        ((allocatedPhysicalCube_root_sum B U basis S c x y).trans hbudget) k)
      (allocatedPhysicalCube_directions_bound B U basis S x y) i k
  · intro r
    have hc : 0 < shiftedSmoothProductMass (center r) width := by
      rw [shiftedSmoothProductMass_grouped _ _ (residueProfileWidth_pos q V hq hV)]
      apply Finset.prod_pos
      intro d _
      obtain ⟨_, _, _, hz, _⟩ := hlocal r d
      simpa only [trimmedSpatial_residue_scale] using hz
    refine ⟨hc, ?_⟩
    intro d v
    obtain ⟨hi, ho, hp', hz, he⟩ := hlocal r d
    have hden : Erdos3.selectedCoefficientDensity mat pivot hp (fun k => width (k, d)) (out d)
        (fun k => residueProfileWidth_pos q V hq hV (k, d)) (hP d) =
      Erdos3.selectedCoefficientDensity mat pivot hp'
        (physicalSpatialInputScale vars (trimmedSpatialRootScale τ N q d)
          (trimmedSpatialSlopeScale W τ N q d)) (out d) hi ho := by
      congr 1
      exact trimmedSpatial_residue_scale W τ N q d
    rw [hden]
    simp_rw [trimmedSpatial_residue_scale]
    exact he v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [DecidableEq (LayerSamplerVariables G I n B)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
variable (selection : α ↪ G)
variable {X : Type*} [Fintype X] (W τ : ℝ) (N q : X → ℕ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "sel" => selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B)
local notation "V" => trimmedSpatialWidths (K := vars) W τ N
local notation "width" => residueProfileWidth q V
local notation "out" => (fun d => physicalSpatialOutputScale α
  (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d) (LayerSamplerScale.value S))
local notation "center" => (fun r => residueProfileCenter (boundedColumnResidueRepresentative q r) q)
local notation "mat" => physicalCubeCoefficient root dirs
local notation "pivot" => physicalCubePivotIndex sel

theorem allocatedTrimmedSpatial_product_comparison {κ ε b : ℝ} {M : ℕ}
    (hb : 0 ≤ b) (hκ : 0 < κ) (hε : 0 < ε) (hx : GoodScalarKernelTuple selection κ M x)
    (hW : 0 ≤ W) (hτ : 0 < τ) (hq : ∀ d, 0 < q d)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hWexp : W ≤ Real.exp b) (hLexp : (S.value : ℝ) ≤ Real.exp b)
    (hMexp : (M : ℝ) ≤ Real.exp b) (hκexp : κ⁻¹ ≤ Real.exp b)
    (hqexp : ∀ d, (q d : ℝ) ≤ Real.exp b) (hτexp : τ⁻¹ ≤ Real.exp b) (hεexp : ε⁻¹ ≤ Real.exp b)
    (hsize : ∀ d, Real.exp (physicalSpatialLogAllowance sel (b + 2) + 4 * b + 12) ≤ (N d : ℝ))
    (T : Finset (ColumnResiduePattern (Option vars) X q)) (hT : T.Nonempty)
    (base : X → ℤ)
    (hsmall : (∑ _d : X, shiftedMatrixCountFactor (Unit ⊕ α) (Option vars) * ε) ≤ 1)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ v, ‖φ v‖ ≤ C) :
    ∃ (hV : ∀ z, 0 < V z) (hP : ∀ d i, 0 < out d i)
      (hp : ((mat).submatrix id pivot).det ≠ 0)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z),
      ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root dirs base z)) -
        ∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
          ∫ v, (shiftedProductGridProxy (fun _ : X => mat) (fun _ => pivot) (fun _ => hp)
            (center r.val) width out (residueProfileWidth_pos q V hq hV) hP v : ℂ) *
            φ (physicalResidueReconstruct root dirs base
              (boundedColumnResidueRepresentative q r.val) q v) ∂Measure.count‖ ≤
        C * (2 * ∑ _d : X, shiftedMatrixCountFactor (Unit ⊕ α) (Option vars) * ε) := by
  obtain ⟨hV, hP, hp, hP1, ha, hentry, hcells⟩ :=
    allocatedTrimmedSpatial_product_data B U basis S c x y selection W τ N q
      hb hκ hε hx hW hτ hq hbudget hWexp hLexp hMexp hκexp hqexp hτexp hεexp hsize
  choose hc he using hcells
  have hmass (r : T) : 0 < ∑' z,
      residueSmoothWeight (columnResidueRepresentative q r.val) q V z := by
    rw [← residueSmoothWeight_mass _ q hq V hV,
      residueSmoothMass_congr _ _ q hq V hV (boundedColumnResidueRepresentative_congr q r.val)]
    exact hc r.val
  have hZ := selectedResidueSmoothWeight_mass_pos q T hT V hV hmass
  refine ⟨hV, hP, hp, hZ, ?_⟩
  have h := selectedResidue_physical_product_test_error root dirs base pivot hp q hq T V hV hZ
    (fun r => hc r.val) out hP hP1 (fun r => ha r.val) hentry (fun _ _ => ε)
    (fun r => he r.val) (fun _ => hsmall) φ hC hφ
  simpa only [← Finset.sum_mul, selectedResidueCellWeight_sum q T V hV hZ, one_mul] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators

theorem exists_allocated_positive_spatial_comparison (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P W κ : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P) (_hW : 0 ≤ W)
    (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    (selection : Fin q ↪ G) (_hκ : 0 < κ) {M : ℕ}
    (_hx : GoodScalarKernelTuple selection κ M x) (_hMP : (M : ℝ) ≤ Real.exp P)
    (_hκP : κ⁻¹ ≤ Real.exp P)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S))
    {X : Type*} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    {F : Type*} [Fintype F]
    (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P)
    (coeff : F → ℂ) (_hcoeff : (∑ a, ‖coeff a‖) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : X → ℤ)
    (stride : X → ℕ) (hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ δ ε : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P) (_hε : 0 < ε) (_hεP : ε⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    (_hsmall : (∑ _d : X, shiftedMatrixCountFactor (Unit ⊕ Fin q)
      (Option (LayerSamplerVariables G I n B)) * ε) ≤ 1)
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (test : Finset (Fin q) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (density : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ)
    (D : ℕ) (f : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {cap : ℝ} (_hcap : ∀ z, f z ∈ Set.Icc (0 : ℝ) cap)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ v, ‖(density v : ℂ) - coefficientTorusFourierSum U frequency coeff v‖ ≤ η) {Z : ℝ} (_hZnorm : 0 < Z),
    let V := trimmedSpatialWidths (K := LayerSamplerVariables G I n B) W τ N
    let root := allocatedPhysicalCubeRoot B U basis S c x y
    let dirs := allocatedPhysicalCubeDirections B U basis S x y
    let pa := fun j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    let sel := selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B)
    let out := fun d => physicalSpatialOutputScale (Fin q)
      (trimmedSpatialRootScale τ N stride d) (trimmedSpatialSlopeScale W τ N stride d) S.value
    ∀ (_hpositive : ∀ z : Option (LayerSamplerVariables G I n B) × X → ℤ,
      ‖affineCubeFourierProjection U root dirs frequency pa coeff (fun k d => (z (k, d) : ℝ)) -
        (f (euclideanCoefficientJetMap U root dirs
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
          (affineCoefficientCoverSample U pa hma D (fun k d => (z (k, d) : ℝ)))) : ℂ)‖ ≤ η),
    ∃ (hV : ∀ z, 0 < V z) (hOut : ∀ d i, 0 < out d i)
      (hpivot : ((physicalCubeCoefficient root dirs).submatrix id (physicalCubePivotIndex sel)).det ≠ 0)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T V z),
      ‖(∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences root dirs base z) *
          (density (affineSampleCoefficientTorus U pa hma (fun k d => (z (k, d) : ℝ))) : ℂ))) / (Z : ℂ) -
        (∑ r : T, (selectedResidueCellWeight stride T V r : ℂ) *
          ∫ v, (shiftedProductGridProxy (fun _ : X => physicalCubeCoefficient root dirs)
            (fun _ => physicalCubePivotIndex sel) (fun _ => hpivot)
            (residueProfileCenter (boundedColumnResidueRepresentative stride r.val) stride)
            (residueProfileWidth stride V) out (residueProfileWidth_pos stride V hs hV) hOut v : ℂ) *
            physicalCubePositiveTest U D p hm f test
              (physicalResidueReconstruct root dirs base
                (boundedColumnResidueRepresentative stride r.val) stride v) ∂Measure.count) / (Z : ℂ)‖ ≤
          (2 * η + δ + cap * (2 * ∑ _d : X,
            shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option (LayerSamplerVariables G I n B)) * ε)) / Z := by
  classical
  obtain ⟨A₀, _, hprojection⟩ := exists_affine_cube_fourier_projection m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    ((4 * Polynomial.X + Polynomial.C (q + 130 + A₀)) ^ A₀ + spatialProjectionBudget q Polynomial.X)
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ n B _ _ J _ U basis R σ S c x P W κ hP hK hW hroot hWP hL
    selection hκ M hx hMP hκP y X _ _ hX hdim F _ frequency hfrequency
    coeff hcoeff p hp hm base stride hs hsP τ δ ε hτ hτP hδ hδP hε hεP
    N hsize hsmall rank hrank hRank test htest T hT density D f cap hcap η hη happrox Z hZnorm
    V root dirs pa hma sel out hpositive
  let Q := spatialSamplingBudget P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := by
    dsimp [Q, spatialSamplingBudget]
    linarith [Nat.cast_nonneg (α := ℝ) (q + 2)]
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hsiteQ : P + (q + 2 : ℕ) ≤ Q := by dsimp [Q, spatialSamplingBudget]; linarith
  have heval : Q + A₀ = 4 * P + (q + 130 + A₀ : ℕ) := by
    dsimp [Q, spatialSamplingBudget]
    push_cast
    ring
  have hsum : (Q + A₀) ^ A₀ + spatialProjectionBudget q P ≤ (P + A) ^ A := by
    rw [heval]
    simpa [spatialProjectionBudget, Polynomial.eval₂_pow] using hbudget P hP
  have hprojcost : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    linarith [spatialProjectionBudget_nonneg q hP]
  have hspatialcost : spatialProjectionBudget q P ≤ (P + A) ^ A := by
    linarith [pow_nonneg (add_nonneg hQ (Nat.cast_nonneg A₀)) A₀]
  have hExp := Real.exp_le_exp.mpr hPQ
  obtain ⟨a, ha, _, hperiod⟩ := hx.2
  have hlin : LinearIndependent ℝ (fun i k => (dirs i k : ℝ)) :=
    linearIndependent_of_fixed_kernel_period (scalarCubeDifferenceMatrix x) dirs Sum.inl
      (fun _ _ => rfl) (by exact_mod_cast ha.ne') hperiod
  have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa j) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have hra (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa j) :=
    (hasLayerSamplingRank_translate_iff (fun d => (base d : ℝ)) (j.val + 1)
      (fun d => (N d : ℝ)) rank (U j) (p j) (hp j)).mpr (hrank j)
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hV : ∀ z, 0 < V z := trimmedSpatialWidths_pos hW hτ N hN
  have hρP : 1 / spatialWidthFraction P τ ≤ Real.exp Q :=
    (spatialWidthFraction_inv_le hP hτ hτP).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  obtain ⟨hZ, hraw⟩ := hprojection hQ (hX.trans hPQ) (hdim.trans hPQ) U root dirs hlin
    (Real.exp_nonneg Q) (Real.exp_nonneg Q) le_rfl le_rfl
    (fun s k => (allocatedPhysicalCube_site_le_exp B U basis S c x y (hroot.trans hWP) hL s k).trans
      (Real.exp_le_exp.mpr hsiteQ)) frequency (fun a j d hd t => (hfrequency a j d hd t).trans hExp)
    coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans hExp) pa hpa hma stride hs
    (Real.exp_nonneg Q) le_rfl (spatialWidthFraction_pos P hτ) hδ hρP
    (by simpa only [one_div] using hδP.trans hExp) (fun d => (hsP d).trans hExp)
    (fun d => (N d : ℝ)) (fun d => (Real.exp_le_exp.mpr hprojcost).trans (hsize d)) hra
    ((Real.exp_le_exp.mpr hprojcost).trans hRank) 0 (by simp)
    (fun s u => test s ((fun d => (base d : ℝ)) + u)) (fun s u => htest s _)
    T hT V hV (spatialWidthFraction_le_allocated_width hP hW hWP hτ.le N)
  have hweight (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      layeredSiteWeight 0 (fun s => affineSite root dirs s)
        (fun s u => test s ((fun d => (base d : ℝ)) + u)) (fun k d => (z (k, d) : ℝ)) =
        physicalCubeSiteTest test (physicalCubeRootDifferences root dirs base z) :=
    layeredSiteWeight_physicalCube root dirs base test z
  have hdirs : Matrix.of dirs = dirs := rfl
  have hfirst := selectedResidue_positive_density_projection_error U root dirs D p hp hm
    frequency coeff test htest base stride T V hV hZ density f hη happrox hpositive
    (by simpa only [hweight, hdirs, pa] using hraw)
  simp only [hdirs] at hfirst
  have hspatial (d) : Real.exp (physicalSpatialLogAllowance sel (P + 2) + 4 * P + 12) ≤ (N d : ℝ) :=
    (Real.exp_le_exp.mpr ((physicalSpatialLogAllowance_le_projection_budget sel hP hK).trans
      hspatialcost)).trans (hsize d)
  have hcap0 : 0 ≤ cap := (hcap 0).1.trans (hcap 0).2
  obtain ⟨hV', hOut, hpivot, hZ', hsecond⟩ :=
    allocatedTrimmedSpatial_product_comparison B U basis S c x y selection W τ N stride
      hP hκ hε hx hW hτ hs hroot hWP hL hMP hκP hsP hτP hεP hspatial T hT base hsmall
      (physicalCubePositiveTest U D p hm f test) hcap0
      (fun v => physicalCubePositiveTest_norm_le U D p hm f hcap test htest v)
  refine ⟨hV, hOut, hpivot, hZ, ?_⟩
  have h := (norm_sub_le_norm_sub_add_norm_sub _
    (∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
      physicalCubePositiveTest U D p hm f test (physicalCubeRootDifferences root dirs base z)) _).trans
        (add_le_add hfirst hsecond)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZnorm]
  exact div_le_div_of_nonneg_right h hZnorm.le

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedErrorFourierBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedErrorFourierInput {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  allocatedErrorPrimitiveLog m p + allocatedErrorKernelLog (allocatedErrorPrimitiveLog m p)

noncomputable def allocatedErrorFourierOutput {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  let L := allocatedErrorFourierInput m p
  p + 2 * L * (2 * L + 2) ^ 4 + L + (2 * L + 2) ^ 4

theorem allocatedErrorFourier_budgets (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let T := allocatedErrorPrimitiveLog m p
    let L := allocatedErrorFourierInput m p
    let P := allocatedErrorFourierOutput m p
    0 ≤ L ∧ p ≤ L ∧ T ≤ L ∧ allocatedErrorKernelLog T ≤ L ∧ p ≤ P ∧
      (2 * L + 2) ^ 4 ≤ P ∧ 2 * L * (2 * L + 2) ^ 4 + L ≤ P := by
  have hT := (allocatedErrorPrimitiveLog_bounds m hp).1
  have hpT := (allocatedErrorPrimitiveLog_bounds m hp).2.1
  have hlog := allocatedErrorKernelLog_nonneg hT
  have hL : 0 ≤ allocatedErrorFourierInput m p := add_nonneg hT hlog
  have hf : 0 ≤ (2 * allocatedErrorFourierInput m p + 2) ^ 4 := by positivity
  have hc : 0 ≤ 2 * allocatedErrorFourierInput m p * (2 * allocatedErrorFourierInput m p + 2) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) hL) hf
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p ≤ allocatedErrorPrimitiveLog m p + allocatedErrorKernelLog (allocatedErrorPrimitiveLog m p)
    linarith
  · exact le_add_of_nonneg_right hlog
  · exact le_add_of_nonneg_left hT
  all_goals dsimp only [allocatedErrorFourierOutput]; linarith

theorem exists_allocatedErrorFourierOutput_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedErrorFourierOutput m p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedErrorFourierOutput m Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedErrorFourierOutput, allocatedErrorFourierInput, allocatedErrorPrimitiveLog,
    allocatedErrorKernelLog, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedErrorPrimitive_fourier_budget
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1))
    (η : ℝ≥0) (C V : Fin m → ℝ≥0) {p δ : ℝ} (hp : 0 ≤ p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hη : η ≤ 1) (hM : (M : ℝ) ≤ Real.exp p) (hS : (S.value : ℝ) ≤ Real.exp p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hδ : δ⁻¹ ≤ Real.exp p) :
    let L := allocatedErrorFourierInput m p
    let P := allocatedErrorFourierOutput m p
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period)
    0 ≤ L ∧ p ≤ P ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧ δ⁻¹ ≤ Real.exp L ∧
      (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P := by
  obtain ⟨hamb, hcap, hlip⟩ := allocatedErrorPrimitive_constants B U b S rows hq hinj hb bW M period
    hperiod η C V hp hvars hI hn hJ hη hM hS hC hV
  obtain ⟨hL, hpL, hTL, hlogL, hpP, hfreq, hcoeff⟩ := allocatedErrorFourier_budgets m hp
  have he := Real.exp_le_exp.mpr hlogL
  refine ⟨hL, hpP, hamb.trans hTL, hδ.trans (Real.exp_le_exp.mpr hpL), hlip.trans he,
    Real.exp_le_exp.mpr hfreq, ?_⟩
  calc
    _ ≤ Real.exp (2 * allocatedErrorFourierInput m p * (2 * allocatedErrorFourierInput m p + 2) ^ 4) *
        Real.exp (allocatedErrorFourierInput m p) :=
      mul_le_mul_of_nonneg_left (hcap.trans he) (Real.exp_pos _).le
    _ = Real.exp (2 * allocatedErrorFourierInput m p * (2 * allocatedErrorFourierInput m p + 2) ^ 4 +
        allocatedErrorFourierInput m p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hcoeff

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedScalarSamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedScalarSamplingBudget (m dim A : ℕ) (P Perr : ℝ) : ℝ :=
  allocatedJetFourierBudget m dim A P + allocatedErrorFourierOutput m Perr

theorem allocatedScalarSamplingBudget_bounds (m dim A : ℕ) {P Perr : ℝ}
    (hP : 0 ≤ P) (hPerr : 0 ≤ Perr) :
    0 ≤ allocatedScalarSamplingBudget m dim A P Perr ∧
      allocatedJetFourierBudget m dim A P ≤ allocatedScalarSamplingBudget m dim A P Perr ∧
      allocatedErrorFourierOutput m Perr ≤ allocatedScalarSamplingBudget m dim A P Perr ∧
      Perr ≤ allocatedScalarSamplingBudget m dim A P Perr := by
  have hjet := allocatedJetFourierBudget_nonneg m dim A hP
  obtain ⟨_, _, _, _, herr, _, _⟩ := allocatedErrorFourier_budgets m hPerr
  have he := hPerr.trans herr
  unfold allocatedScalarSamplingBudget
  exact ⟨add_nonneg hjet he, le_add_of_nonneg_right he, le_add_of_nonneg_left hjet,
    herr.trans (le_add_of_nonneg_left hjet)⟩

theorem exists_allocatedScalarSamplingThreshold_bound (m dim A K : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P Perr p : ℝ}, 0 ≤ P → 0 ≤ Perr → P ≤ p → Perr ≤ p →
      (allocatedScalarSamplingBudget m dim A P Perr + K) ^ K ≤ (p + a) ^ a := by
  obtain ⟨b, _hb, hjet⟩ := exists_allocatedJetFourierBudget_bound m dim A
  obtain ⟨c, _hc, herr⟩ := exists_allocatedErrorFourierOutput_bound m
  let poly : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C b) ^ b + (Polynomial.X + Polynomial.C c) ^ c + Polynomial.C K) ^ K
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P Perr p hP hPerr hPp hPerrp
  have h1 : allocatedJetFourierBudget m dim A P ≤ (p + b) ^ b :=
    (hjet P hP).trans (pow_le_pow_left₀ (show 0 ≤ P + (b : ℝ) by positivity)
      (show P + (b : ℝ) ≤ p + b by linarith) b)
  have h2 : allocatedErrorFourierOutput m Perr ≤ (p + c) ^ c :=
    (herr Perr hPerr).trans (pow_le_pow_left₀ (show 0 ≤ Perr + (c : ℝ) by positivity)
      (show Perr + (c : ℝ) ≤ p + c by linarith) c)
  have hbudget := (allocatedScalarSamplingBudget_bounds m dim A hP hPerr).1
  calc
    _ ≤ ((p + b) ^ b + (p + c) ^ c + K) ^ K :=
      pow_le_pow_left₀ (add_nonneg hbudget (Nat.cast_nonneg K))
        (add_le_add (add_le_add h1 h2) le_rfl) _
    _ ≤ _ := by simpa [poly, Polynomial.eval₂_pow] using hbound p (hP.trans hPp)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedNormalizedScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedNormalizedInitialLog {A : Type*} [Semiring A]
    (m : ℕ) (p Pc E T : A) : A :=
  allocatedJointLengthEnvelope m (allocatedComparisonDimension m p) Pc
    (coefficientErrorAccuracyLog (allocatedComparisonDimension m p + 1) (E + 3)) + p * T

noncomputable def allocatedNormalizedScaleInput {A : Type*} [Semiring A]
    (m : ℕ) (p Pc E T : A) : A :=
  allocatedComparisonDimension m p + allocatedNormalizedInitialLog m p Pc E T + Pc + 1

noncomputable def allocatedNormalizedScaleLog {A : Type*} [Semiring A]
    (m : ℕ) (p Pc E T : A) : A :=
  let Q := allocatedNormalizedScaleInput m p Pc E T
  (1 + Q ^ 2) * (5 * Q + 49)

theorem allocatedCoefficientAccuracyLog_nonneg (m : ℕ) {p E : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) : 0 ≤ allocatedCoefficientAccuracyLog m p E := by
  have hD : 0 ≤ allocatedComparisonDimension m p + 1 :=
    add_nonneg (allocatedComparisonDimension_bounds m hp).1 zero_le_one
  have hs := coefficientErrorSpatialLog_nonneg hD
  have hm := coefficientMajorantMassLog_nonneg hD
  unfold allocatedCoefficientAccuracyLog coefficientErrorAccuracyLog
  positivity

theorem allocatedJointLengthEnvelope_nonneg (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) :
    0 ≤ allocatedJointLengthEnvelope m D p e := by
  have hi := kernelInverseEnvelope_nonneg hD hp
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  dsimp only [allocatedJointLengthEnvelope, allocatedFrontEnvelope,
    allocatedKernelEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope]
  positivity

theorem allocatedNormalizedScaleBudget_bounds (m : ℕ) {p Pc E T : ℝ}
    (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    let D := allocatedComparisonDimension m p
    let L := allocatedNormalizedInitialLog m p Pc E T
    let Q := allocatedNormalizedScaleInput m p Pc E T
    0 ≤ L ∧ 0 ≤ Q ∧ D ≤ Q ∧ Pc ≤ Q ∧ L + 1 ≤ Q ∧
      Q ≤ allocatedNormalizedScaleLog m p Pc E T := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have he := allocatedCoefficientAccuracyLog_nonneg m hp (show 0 ≤ E + 3 by positivity)
  have hJ := allocatedJointLengthEnvelope_nonneg m hD hPc he
  have hL : 0 ≤ allocatedNormalizedInitialLog m p Pc E T :=
    add_nonneg hJ (mul_nonneg hp hT)
  have hQ : 0 ≤ allocatedNormalizedScaleInput m p Pc E T := by
    unfold allocatedNormalizedScaleInput
    positivity
  refine ⟨hL, hQ, ?_, ?_, ?_, le_allocatedScaleLog hQ⟩
  all_goals dsimp only [allocatedNormalizedScaleInput]; linarith

theorem allocatedRefinedLengthLog_le_normalizedInitial
    {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j))
    (X : Type*) [Fintype X] {p Pc E T : ℝ}
    (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) :
    allocatedRefinedJointLengthLog (G := G) B α O Pc
      (allocatedCoefficientAccuracyLog m p (E + 3))
      ((m + 1 : ℕ) * Pc + Fintype.card X * T) ≤
        allocatedNormalizedInitialLog m p Pc E T := by
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  have he := allocatedCoefficientAccuracyLog_nonneg m hp (show 0 ≤ E + 3 by positivity)
  have hlength := allocatedJointLengthLog_le_envelope B hd hPc he
  exact (allocatedRefinedJointLengthLog_stride_cost B α O Pc
    (allocatedCoefficientAccuracyLog m p (E + 3)) (Fintype.card X) hT).trans
      (add_le_add hlength (mul_le_mul_of_nonneg_right hX hT))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalRowCoverCancellation
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped Classical

variable {X : Type*} {m dim : ℕ} {J O : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) [NeZero d]
variable (rows : ∀ j, O j → Finset (Fin dim))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

theorem physicalCubeRowSample_cover (v : X → (Unit ⊕ Fin dim) → ℤ) :
    d • physicalCubeRowSample U d rows p hm v = physicalCubeRowSample U 1 rows p hm v := by
  unfold physicalCubeRowSample
  rw [← map_nsmul, ← map_nsmul, physicalCubeCoveredSample_cover]

theorem coveredJetAmbientTorus_rowSample (v : X → (Unit ⊕ Fin dim) → ℤ) :
    coveredJetAmbientTorus U d (physicalCubeRowSample U d rows p hm v) =
      coveredJetAmbientTorus U 1 (physicalCubeRowSample U 1 rows p hm v) := by
  rw [coveredJetAmbientTorus_nsmul, physicalCubeRowSample_cover]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedModularGeneralLateFloorScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedModularGeneralLateFloorScale_budget (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P Qw Pmin geometryBudget : ℝ},
      0 ≤ P → 0 ≤ Qw → 0 ≤ Pmin → 0 ≤ geometryBudget →
      geometryBudget ≤ (P + A) ^ A →
      allocatedWitnessScaleLog geometryBudget Qw + (1 + geometryBudget ^ 2) * Pmin ≤
        (P + Qw + Pmin + C) ^ C := by
  let U : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  let poly : Polynomial ℕ :=
    (1 + U ^ 2) * (5 * U + 49) + U ^ 2 * Polynomial.X +
      (1 + U ^ 2) * Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P Qw Pmin geometryBudget hP hQw hPmin hgeometry hbound
  have hsum : 0 ≤ P + Qw + Pmin := by positivity
  have hPsum : P ≤ P + Qw + Pmin := by linarith
  have hQsum : Qw ≤ P + Qw + Pmin := by linarith
  have hminsum : Pmin ≤ P + Qw + Pmin := by linarith
  have hgeometry' : geometryBudget ≤ (P + Qw + Pmin + A) ^ A :=
    hbound.trans (pow_le_pow_left₀ (show 0 ≤ P + (A : ℝ) by positivity)
      (by linarith only [hPsum]) A)
  have hpoly := hbudget (P + Qw + Pmin) hsum
  have hmono : allocatedWitnessScaleLog geometryBudget Qw + (1 + geometryBudget ^ 2) * Pmin ≤
      (1 + ((P + Qw + Pmin + A) ^ A) ^ 2) *
        (5 * (P + Qw + Pmin + A) ^ A + 49) +
      ((P + Qw + Pmin + A) ^ A) ^ 2 * (P + Qw + Pmin) +
      (1 + ((P + Qw + Pmin + A) ^ A) ^ 2) * (P + Qw + Pmin) := by
    unfold allocatedWitnessScaleLog allocatedScaleLog
    gcongr
  apply hmono.trans
  simpa [poly, U, Polynomial.eval₂_pow] using hpoly

end Erdos3.VectorPolynomial

end

end OAI
end

