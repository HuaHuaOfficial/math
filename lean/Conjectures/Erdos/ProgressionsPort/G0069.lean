import Conjectures.Erdos.ProgressionsPort.G0066
import Conjectures.Erdos.ProgressionsPort.G0067

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialGridValues
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_slow_polynomial_metric_budget (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d n H : ℕ) (p M : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (n : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      0 ≤ M → M ≤ Real.exp ((p + 2) ^ r) →
      ∃ B : ℝ≥0, 1 ≤ B ∧
        ((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * M ≤ B ∧
        (bchBoxMetricConstant s d H B : ℝ) *
          (((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * M * n * s) ≤
            Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let P := Polynomial.C s * (X + 1) + (X + 2) ^ r
  obtain ⟨a, _, hP⟩ := exists_natPolynomial_eval_budget P
  obtain ⟨b, _, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s a
  let Q := (X + Polynomial.C a + Polynomial.C b) ^ b + P + X + Polynomial.C s
  obtain ⟨C, hC, hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro d n H p M hp hd hn hH hM hMp
  let q : ℝ := s * (p + 1) + (p + 2) ^ r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let B : ℝ≥0 := ⟨Real.exp q, (Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hq
  have hn1 : (n : ℝ) + 1 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hAM : ((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * M ≤ Real.exp q := by
    calc
      _ ≤ Real.exp s * (Real.exp p) ^ s * Real.exp ((p + 2) ^ r) :=
        mul_le_mul (mul_le_mul (Real.add_one_le_exp (s : ℝ))
          (pow_le_pow_left₀ (by positivity) hn1 _) (by positivity) (Real.exp_pos _).le)
          hMp hM (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [q]; ring
  have hpA : p ≤ p + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hBa : (B : ℝ) ≤ Real.exp (((p + a) + 2) ^ a) := by
    apply Real.exp_le_exp.mpr
    have h := hP p hp
    have h' : q ≤ (p + a) ^ a := by simpa [P, X, q, Polynomial.eval₂_pow] using h
    exact h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hBC : (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + a + b) ^ b) :=
    hbox d H B (p + a) (hp.trans hpA) (hd.trans hpA)
      (hH.trans (Real.exp_le_exp.mpr hpA)) hBa
  have hnexp : (n : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hsexp : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  refine ⟨B, hB, hAM, ?_⟩
  calc
    _ ≤ Real.exp ((p + a + b) ^ b) * (Real.exp q * Real.exp p * Real.exp s) := by
      apply mul_le_mul hBC
        (mul_le_mul (mul_le_mul hAM hnexp (Nat.cast_nonneg _) (Real.exp_pos _).le)
          hsexp (Nat.cast_nonneg _) (by positivity))
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (((p + a + b) ^ b) + q + p + s) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((p + C) ^ C) := by
      apply Real.exp_le_exp.mpr
      simpa [Q, P, X, q, Polynomial.eval₂_pow] using hQ p hp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

theorem adaptedPolynomial_coordinate_totalDegree (hw : ∀ i, 0 < w i)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (i : ι) :
    (coordinate (((b.baseChange ℝ).coord i).toAddMonoidHom)
      (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))).totalDegree ≤ s := by
  classical
  apply (degreeLE_one_iff_basis_totalDegree (b.baseChange ℝ) s _).mp ?_ i
  have hd := (F.realification.adaptedBCHToOrbit w g).degreeLE
  intro α hα
  apply hd α
  apply hα.trans_le
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one]
  exact Finset.sum_le_sum (fun j _ => Nat.le_mul_of_pos_right _ (hw j))

theorem polynomialSlowBound_value [Fintype σ] (hw : ∀ i, 0 < w i)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) (v : σ → ℝ) (hv : ∀ i, |v i| ≤ T i) (i : ι) :
    |(b.baseChange ℝ).repr (F.adaptedPolynomialRealValueHom w v g).coord i| ≤
      ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M := by
  let P := coordinate (((b.baseChange ℝ).coord i).toAddMonoidHom)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  have hdegree : P.totalDegree ≤ s := F.adaptedPolynomial_coordinate_totalDegree b w hw g i
  have hcoeff (α : σ →₀ ℕ) : |P.coeff α| ≤ M / monomialScale T α := by
    dsimp only [P]
    rw [coeff_coordinate]
    exact hg α i
  have hcard : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s := by
    exact_mod_cast polynomial_support_card_le P hdegree
  change |((b.baseChange ℝ).coord i) (eval₂ v (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))| ≤ _
  rw [coordinate_eval₂]
  exact (abs_eval_le_scaled_box_bound P T v hT hM hcoeff hv).trans
    (mul_le_mul_of_nonneg_right hcard hM)

theorem polynomialSlowBound_difference [Fintype σ] (hw : ∀ i, 0 < w i)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) (v z : σ → ℝ)
    (hv : ∀ i, |v i| ≤ T i) (hz : ∀ i, |z i| ≤ T i)
    (hvz : ∀ i, |v i - z i| ≤ T i * δ) (i : ι) :
    |(b.baseChange ℝ).repr (F.adaptedPolynomialRealValueHom w v g).coord i -
      (b.baseChange ℝ).repr (F.adaptedPolynomialRealValueHom w z g).coord i| ≤
      ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M * Fintype.card σ * s * δ := by
  let P := coordinate (((b.baseChange ℝ).coord i).toAddMonoidHom)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  have hdegree : P.totalDegree ≤ s := F.adaptedPolynomial_coordinate_totalDegree b w hw g i
  have hcoeff (α : σ →₀ ℕ) : |P.coeff α| ≤ M / monomialScale T α := by
    dsimp only [P]
    rw [coeff_coordinate]
    exact hg α i
  have hcard : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s := by
    exact_mod_cast polynomial_support_card_le P hdegree
  change |((b.baseChange ℝ).coord i) (eval₂ v (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) -
    ((b.baseChange ℝ).coord i) (eval₂ z (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))| ≤ _
  rw [coordinate_eval₂, coordinate_eval₂]
  apply (abs_eval_sub_eval_scaled_box_bound P T v z hT hM hδ hcoeff hv hz hvz hdegree).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hM) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) hδ

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module MvPolynomial
open scoped TensorProduct

theorem exists_rational_polynomial_of_grid {σ : Type*} (P : MvPolynomial σ ℝ)
    (q : ℕ) (hq : 0 < q)
    (hP : ∀ α, ∃ a : ℤ, (a : ℝ) = (q : ℝ) * P.coeff α) :
    ∃ Q : MvPolynomial σ ℚ,
      Q.map (algebraMap ℚ ℝ) = P ∧ Q.totalDegree = P.totalDegree ∧
      ∀ α, (Q.coeff α).den ∣ q := by
  classical
  choose a ha using hP
  let Q : MvPolynomial σ ℚ := ∑ α ∈ P.support, monomial α ((a α : ℚ) / q)
  have hcoeff (α : σ →₀ ℕ) : Q.coeff α = if α ∈ P.support then (a α : ℚ) / q else 0 := by
    simp [Q, coeff_monomial]
  have hcast (α : σ →₀ ℕ) : (((a α : ℚ) / q : ℚ) : ℝ) = P.coeff α := by
    push_cast
    apply (div_eq_iff (show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hq.ne')).mpr
    simpa only [mul_comm] using ha α
  have hmap : Q.map (algebraMap ℚ ℝ) = P := by
    ext α
    rw [coeff_map, hcoeff]
    by_cases hα : α ∈ P.support
    · rw [ite_eq_left hα]
      exact hcast α
    · rw [ite_eq_right hα, map_zero, notMem_support_iff.mp hα]
  refine ⟨Q, hmap, ?_, ?_⟩
  · rw [← hmap, totalDegree, totalDegree,
      support_map_of_injective Q (algebraMap ℚ ℝ).injective]
  · intro α
    rw [hcoeff]
    split_ifs
    · have h := Rat.den_dvd (a α) (q : ℤ)
      rw [Rat.divInt_eq_div, Int.cast_natCast] at h
      exact Int.natCast_dvd_natCast.mp h
    · simp

namespace NilpotentLieFiltration

open VectorPolynomial

theorem polynomialRationalGrid_exists_coordinates {σ ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (q : ℕ) (hq : 0 < q)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w q g) :
    ∃ P : ι → MvPolynomial σ ℚ,
      (∀ i, (P i).totalDegree ≤ s) ∧ (∀ i α, ((P i).coeff α).den ∣ q) ∧
      ∀ x : σ → ℝ,
        realPolynomialBCHMap (hnil := F.realification.lowerCentralSeries_eq_bot)
          (b.baseChange ℝ) P x = F.adaptedPolynomialRealValueHom w x g := by
  classical
  let R := fun i => coordinate (((b.baseChange ℝ).coord i).toAddMonoidHom)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  obtain ⟨a, ha⟩ := hg
  have hR (i : ι) : ∀ α, ∃ z : ℤ, (z : ℝ) = (q : ℝ) * (R i).coeff α := by
    intro α
    refine ⟨a (α, i), ?_⟩
    dsimp only [R]
    rw [coeff_coordinate]
    exact congrFun ha (α, i)
  choose P hmap hdeg hden using fun i => exists_rational_polynomial_of_grid (R i) q hq (hR i)
  refine ⟨P, fun i => (hdeg i).le.trans (F.adaptedPolynomial_coordinate_totalDegree b w hw g i), hden, ?_⟩
  intro x
  apply NilpotentLieBCHGroup.ext
  apply (b.baseChange ℝ).equivFun.injective
  rw [realPolynomialBCHMap_coordinates]
  funext i
  change aeval x (P i) = ((b.baseChange ℝ).coord i)
    (VectorPolynomial.eval₂ x (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))
  rw [coordinate_eval₂]
  change aeval x (P i) = MvPolynomial.eval x (R i)
  rw [← hmap i, MvPolynomial.eval_map]
  rfl

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

theorem polynomialSlowBound_dist_le (hw : ∀ i, 0 < w i)
    (H : ℕ) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (B : ℝ≥0) (hB : 1 ≤ B)
    (hMB : ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M ≤ B)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) (v z : σ → ℝ)
    (hv : ∀ i, |v i| ≤ T i) (hz : ∀ i, |z i| ≤ T i)
    (hvz : ∀ i, |v i - z i| ≤ T i * δ) :
    letI := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
    dist (F.adaptedPolynomialRealValueHom w v g) (F.adaptedPolynomialRealValueHom w z g) ≤
      (bchBoxMetricConstant s (Fintype.card ι) H B : ℝ) *
        (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M * Fintype.card σ * s) * δ := by
  let := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
  have h := dist_le_bchBoxMetricConstant (b.baseChange ℝ) (lieStructureConstants b)
    (fun i j k => (realLieBasis_structure b i j k).symm) hc B hB
    (show 0 ≤ ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M * Fintype.card σ * s * δ by positivity)
    (F.adaptedPolynomialRealValueHom w v g) (F.adaptedPolynomialRealValueHom w z g)
    (fun i => (F.polynomialSlowBound_value b w hw T hT hM g hg v hv i).trans hMB)
    (fun i => (F.polynomialSlowBound_value b w hw T hT hM g hg z hz i).trans hMB)
    (fun i => F.polynomialSlowBound_difference b w hw T hT hM hδ g hg v z hv hz hvz i)
  simpa only [mul_assoc] using h

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_polynomialSlowBound_dist_exp (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
        D.filtration.PolynomialSlowBound D.basis w T (Real.exp ((p + 2) ^ r)) g →
        ∀ (v z : σ → ℝ) (δ : ℝ), 0 ≤ δ →
          (∀ i, |v i| ≤ T i) → (∀ i, |z i| ≤ T i) →
          (∀ i, |v i - z i| ≤ T i * δ) →
          letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
          dist (D.filtration.adaptedPolynomialRealValueHom w v g)
            (D.filtration.adaptedPolynomialRealValueHom w z g) ≤ Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨a, _, hbound⟩ := exists_slow_polynomial_metric_budget s r
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 1 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hD hσ T hT g hg v z δ hδ hv hz hvz
  let H := ⌈Real.exp p⌉₊
  have hpp : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨B, hB, hMB, hK⟩ := hbound d (Fintype.card σ) H (p + 1)
    (Real.exp ((p + 2) ^ r)) (by linarith) (hD.1.trans hpp) (hσ.trans hpp)
    (ceil_exp_le_exp_add_one hp) (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _))
  have hdist := D.filtration.polynomialSlowBound_dist_le D.basis w hw H
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) T hT (Real.exp_pos _).le
    hδ B hB hMB g hg v z hv hz hvz
  have hK' : (bchBoxMetricConstant s (Fintype.card (Fin d)) H B : ℝ) *
      (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * Real.exp ((p + 2) ^ r) * Fintype.card σ * s) ≤
        Real.exp ((p + C) ^ C) := by
    rw [Fintype.card_fin]
    apply hK.trans (Real.exp_le_exp.mpr _)
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  exact hdist.trans (mul_le_mul_of_nonneg_right hK' hδ)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module MvPolynomial
open scoped TensorProduct

theorem polynomial_integer_value_common_denominator {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (q : ℕ)
    (hP : ∀ α, ∃ a : ℤ, (a : ℝ) = (q : ℝ) * P.coeff α) (x : σ → ℤ) :
    ∃ a : ℤ, (a : ℝ) = (q : ℝ) * eval (fun j => (x j : ℝ)) P := by
  classical
  choose a ha using hP
  refine ⟨∑ α ∈ P.support, a α * ∏ j, x j ^ α j, ?_⟩
  rw [eval_eq', Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]
  apply Finset.sum_congr rfl
  intro α _
  rw [ha α]
  ring

namespace NilpotentLieFiltration

open VectorPolynomial

theorem polynomialRationalGrid_value {σ ι L : Type*} [Fintype σ] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ) (q : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w q g) (x : σ → ℤ) :
    (b.baseChange ℝ).equivFun
      (F.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g).coord ∈ realDenominatorGrid q := by
  classical
  let P := fun i => coordinate (((b.baseChange ℝ).coord i).toAddMonoidHom)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  obtain ⟨a, ha⟩ := hg
  have hP (i : ι) : ∀ α, ∃ z : ℤ, (z : ℝ) = (q : ℝ) * (P i).coeff α := by
    intro α
    refine ⟨a (α, i), ?_⟩
    dsimp only [P]
    rw [coeff_coordinate]
    exact congrFun ha (α, i)
  choose z hz using fun i => polynomial_integer_value_common_denominator (P i) q (hP i) x
  refine ⟨z, funext fun i => ?_⟩
  change (z i : ℝ) = (q : ℝ) * ((b.baseChange ℝ).coord i)
    (eval₂ (fun j => (x j : ℝ)) (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))
  rw [coordinate_eval₂]
  exact hz i

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeModelOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s d)
  (h : D.rationalModelCoordinates = E.rationalModelCoordinates)

noncomputable def rationalModelEquiv : L ≃ₗ⁅ℚ⁆ M :=
  { D.basis.repr.trans E.basis.repr.symm with
    map_lie' {x y} := by
      apply E.basis.repr.injective
      ext k
      change E.basis.repr (E.basis.repr.symm (D.basis.repr ⁅x, y⁆)) k = _
      rw [LinearEquiv.apply_symm_apply, lie_coordinate_formula, lie_coordinate_formula]
      apply Finset.sum_congr rfl
      intro ij _
      have hc : lieStructureConstants D.basis ij.1 ij.2 k =
          lieStructureConstants E.basis ij.1 ij.2 k := congrFun h (.inl (ij.1, ij.2, k))
      change lieStructureConstants D.basis ij.1 ij.2 k * D.basis.repr x ij.1 * D.basis.repr y ij.2 =
        lieStructureConstants E.basis ij.1 ij.2 k *
          E.basis.repr (E.basis.repr.symm (D.basis.repr x)) ij.1 *
          E.basis.repr (E.basis.repr.symm (D.basis.repr y)) ij.2
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hc] }

theorem rationalModelEquiv_repr (x : L) :
    E.basis.repr (D.rationalModelEquiv E h x) = D.basis.repr x :=
  E.basis.repr.apply_symm_apply _

theorem rationalModelEquiv_basis (i : Fin d) :
    D.rationalModelEquiv E h (D.basis i) = E.basis i := by
  apply E.basis.repr.injective
  rw [rationalModelEquiv_repr]
  simp only [Basis.repr_self]

theorem rationalModelEquiv_paddedLayerVector (i : Fin (s + 1)) (k : Fin d) :
    D.rationalModelEquiv E h (D.paddedLayerVector i k) = E.paddedLayerVector i k := by
  apply E.basis.repr.injective
  rw [rationalModelEquiv_repr]
  ext j
  exact congrFun h (.inr (i, k, j))

theorem rationalModelEquiv_layer_succ (i : Fin (s + 1)) :
    (D.filtration.layer (i.val + 1)).map (D.rationalModelEquiv E h).toLinearEquiv.toLinearMap =
      E.filtration.layer (i.val + 1) := by
  rw [← D.paddedLayerVector_span i, ← E.paddedLayerVector_span i,
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext k
  exact D.rationalModelEquiv_paddedLayerVector E h i k

theorem rationalModelEquiv_layer (n : ℕ) :
    (D.filtration.layer n).map (D.rationalModelEquiv E h).toLinearEquiv.toLinearMap =
      E.filtration.layer n := by
  by_cases hn : n = 0
  · subst n
    have hD : D.filtration.layer 0 = ⊤ :=
      top_unique (D.filtration.one_eq_top ▸ D.filtration.antitone (by omega : 0 ≤ 1))
    have hE : E.filtration.layer 0 = ⊤ :=
      top_unique (E.filtration.one_eq_top ▸ E.filtration.antitone (by omega : 0 ≤ 1))
    rw [hD, hE]
    rw [Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    exact (D.rationalModelEquiv E h).surjective
  · by_cases hns : n ≤ s + 1
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        D.rationalModelEquiv_layer_succ E h ⟨n - 1, by omega⟩
    · have hD : D.filtration.layer n = ⊥ :=
        bot_unique ((D.filtration.antitone (by omega : s + 1 ≤ n)).trans D.filtration.terminal.le)
      have hE : E.filtration.layer n = ⊥ :=
        bot_unique ((E.filtration.antitone (by omega : s + 1 ≤ n)).trans E.filtration.terminal.le)
      rw [hD, hE, Submodule.map_bot]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s d)
  (h : D.rationalModelCoordinates = E.rationalModelCoordinates)

noncomputable def rationalModelGroupEquiv : D.filtration.Group ≃* E.filtration.Group :=
  { NilpotentLieBCHGroup.map (D.rationalModelEquiv E h).toLieHom with
    invFun := fun g => ⟨(D.rationalModelEquiv E h).symm g.coord⟩
    left_inv g := by
      apply NilpotentLieBCHGroup.ext
      exact (D.rationalModelEquiv E h).symm_apply_apply g.coord
    right_inv g := by
      apply NilpotentLieBCHGroup.ext
      exact (D.rationalModelEquiv E h).apply_symm_apply g.coord }

theorem rationalModelGroupEquiv_coordinates (g : D.filtration.Group) :
    E.basis.equivFun (D.rationalModelGroupEquiv E h g).coord = D.basis.equivFun g.coord := by
  funext k
  exact congrArg (fun v => v k) (D.rationalModelEquiv_repr E h g.coord)

theorem rationalModelGroupEquiv_mem_layer (n : ℕ) (g : D.filtration.Group) :
    D.rationalModelGroupEquiv E h g ∈ E.filtration.subgroup n ↔ g ∈ D.filtration.subgroup n := by
  change D.rationalModelEquiv E h g.coord ∈ E.filtration.layer n ↔ g.coord ∈ D.filtration.layer n
  rw [← D.rationalModelEquiv_layer E h n]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxg : x = g.coord := (D.rationalModelEquiv E h).injective heq
    change x ∈ D.filtration.layer n at hx
    exact hxg ▸ hx
  · intro hx
    exact ⟨g.coord, hx, rfl⟩

theorem rationalModelGroupEquiv_mem_integral_lattice
    (Λ : Subgroup D.filtration.Group) (Γ : Subgroup E.filtration.Group) (B : ℕ)
    (hΛ : bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B)
    (hΓ : bchSubgroupCoordinates E.basis Γ = scaledIntegerGrid B) (g : D.filtration.Group) :
    D.rationalModelGroupEquiv E h g ∈ Γ ↔ g ∈ Λ := by
  rw [← bchSubgroupCoordinates_repr E.basis Γ (D.rationalModelGroupEquiv E h g),
    ← bchSubgroupCoordinates_repr D.basis Λ g, hΛ, hΓ,
    rationalModelGroupEquiv_coordinates]

theorem rationalModelGroupEquiv_map_integral_lattice
    (Λ : Subgroup D.filtration.Group) (Γ : Subgroup E.filtration.Group) (B : ℕ)
    (hΛ : bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B)
    (hΓ : bchSubgroupCoordinates E.basis Γ = scaledIntegerGrid B) :
    Λ.map (D.rationalModelGroupEquiv E h).toMonoidHom = Γ := by
  ext g
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (D.rationalModelGroupEquiv_mem_integral_lattice E h Λ Γ B hΛ hΓ x).mpr hx
  · intro hg
    refine ⟨(D.rationalModelGroupEquiv E h).symm g, ?_,
      (D.rationalModelGroupEquiv E h).apply_symm_apply g⟩
    apply (D.rationalModelGroupEquiv_mem_integral_lattice E h Λ Γ B hΛ hΓ _).mp
    simpa only [MulEquiv.apply_symm_apply] using hg

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s d)

structure NativeModelEquiv where
  toLieEquiv : L ≃ₗ⁅ℚ⁆ M
  map_basis : ∀ i, toLieEquiv (D.basis i) = E.basis i
  mem_layer : ∀ n x, toLieEquiv x ∈ E.filtration.layer n ↔ x ∈ D.filtration.layer n
  mem_lattice : ∀ g : D.filtration.Group,
    NilpotentLieBCHGroup.map toLieEquiv.toLieHom g ∈ E.lattice ↔ g ∈ D.lattice

namespace NativeModelEquiv

variable {D E} (e : NativeModelEquiv D E)

noncomputable def symm : NativeModelEquiv E D where
  toLieEquiv := e.toLieEquiv.symm
  map_basis i := by
    apply e.toLieEquiv.injective
    change e.toLieEquiv (e.toLieEquiv.symm (E.basis i)) = e.toLieEquiv (D.basis i)
    rw [LieEquiv.apply_symm_apply, e.map_basis]
  mem_layer n x := by
    have h := e.mem_layer n (e.toLieEquiv.symm x)
    rw [LieEquiv.apply_symm_apply] at h
    exact h.symm
  mem_lattice g := by
    have h := e.mem_lattice (⟨e.toLieEquiv.symm g.coord⟩ : D.filtration.Group)
    have heq : NilpotentLieBCHGroup.map (hM := E.filtration.lowerCentralSeries_eq_bot)
        e.toLieEquiv.toLieHom (⟨e.toLieEquiv.symm g.coord⟩ : D.filtration.Group) = g := by
      apply NilpotentLieBCHGroup.ext
      exact e.toLieEquiv.apply_symm_apply g.coord
    rw [heq] at h
    exact h.symm

end NativeModelEquiv

noncomputable def nativeModelEquivOfCoordinates
    (h : D.rationalModelCoordinates = E.rationalModelCoordinates) (B : ℕ)
    (hD : bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B)
    (hE : bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid B) : NativeModelEquiv D E where
  toLieEquiv := D.rationalModelEquiv E h
  map_basis := D.rationalModelEquiv_basis E h
  mem_layer n x := D.rationalModelGroupEquiv_mem_layer E h n ⟨x⟩
  mem_lattice := D.rationalModelGroupEquiv_mem_integral_lattice E h D.lattice E.lattice B hD hE

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3

open scoped TensorProduct

theorem realificationLieEquiv_inverse
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (e : L ≃ₗ⁅ℚ⁆ M) (x : ℝ ⊗[ℚ] L) :
    realificationLieHom e.symm.toLieHom (realificationLieHom e.toLieHom x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change a ⊗ₜ[ℚ] e.symm (e x) = a ⊗ₜ[ℚ] x
    rw [LieEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M s d}
  (e : NativeModelEquiv D E)

noncomputable def realGroupEquiv : D.RealGroup ≃* E.RealGroup :=
  { realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) e.toLieEquiv.toLieHom with
    invFun := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) e.toLieEquiv.symm.toLieHom
    left_inv g := by
      apply NilpotentLieBCHGroup.ext
      exact realificationLieEquiv_inverse e.toLieEquiv g.coord
    right_inv g := by
      apply NilpotentLieBCHGroup.ext
      exact realificationLieEquiv_inverse e.toLieEquiv.symm g.coord }

theorem symm_realGroupEquiv_apply (g : D.RealGroup) :
    e.symm.realGroupEquiv (e.realGroupEquiv g) = g :=
  e.realGroupEquiv.symm_apply_apply g

theorem map_real_layer (n : ℕ) (g : D.RealGroup)
    (hg : g ∈ D.filtration.realification.subgroup n) :
    e.realGroupEquiv g ∈ E.filtration.realification.subgroup n :=
  D.filtration.realificationLieHom_mem_layer E.filtration e.toLieEquiv.toLieHom
    (fun j x hx => (e.mem_layer j x).mpr hx) n g.coord hg

theorem real_lattice_le : D.realLattice ≤ E.realLattice.comap e.realGroupEquiv.toMonoidHom := by
  apply realificationMap_subgroup e.toLieEquiv.toLieHom D.lattice E.lattice
  intro g hg
  exact (e.mem_lattice g).mpr hg

noncomputable def spaceMap : D.Space → E.Space :=
  cosetMap D.realLattice E.realLattice e.realGroupEquiv.toMonoidHom e.real_lattice_le

theorem spaceMap_mk (g : D.RealGroup) :
    e.spaceMap (QuotientGroup.mk g) = QuotientGroup.mk (e.realGroupEquiv g) := rfl

theorem spaceMap_smul (g : D.RealGroup) (x : D.Space) :
    e.spaceMap (g • x) = e.realGroupEquiv g • e.spaceMap x :=
  cosetMap_smul D.realLattice E.realLattice e.realGroupEquiv.toMonoidHom e.real_lattice_le g x

theorem symm_spaceMap_apply (x : D.Space) : e.symm.spaceMap (e.spaceMap x) = x := by
  induction x using Quotient.inductionOn with
  | _ g =>
    rw [e.spaceMap_mk, e.symm.spaceMap_mk, e.symm_realGroupEquiv_apply]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem spaceMap_lipschitz :
    letI := D.metricSpace
    letI := E.metricSpace
    LipschitzWith (coordinateLipschitzBound d d 1) e.spaceMap := by
  have hmatrix : ∀ k i, RationalHeightLE (E.basis.repr (e.toLieEquiv (D.basis i)) k) 1 := by
    intro k i
    rw [e.map_basis]
    simp only [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num [RationalHeightLE]
  have hh :=
    lipschitz_realificationMap_quotient D.basis E.basis e.toLieEquiv.toLieHom
      D.lattice E.lattice (fun g hg => (e.mem_lattice g).mpr hg)
      D.grid E.grid D.grid_pos E.grid_pos D.outer_grid E.outer_grid 1 hmatrix
  simp only [Fintype.card_fin, Nat.cast_one] at hh
  convert hh using 1
  rfl

end Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

end

section

namespace Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

open NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M s d}
  (e : NativeModelEquiv D E) {w : σ → ℕ}

noncomputable def mapOrbit (g : D.filtration.realification.PolynomialOrbit w) :
    E.filtration.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog
    (VectorPolynomial.map ((realificationLieHom e.toLieEquiv.toLieHom).toLinearMap.restrictScalars ℚ) g.log)
    (D.filtration.realification.adapted_map E.filtration.realification
      ((realificationLieHom e.toLieEquiv.toLieHom).toLinearMap.restrictScalars ℚ)
      (D.filtration.realificationLieHom_mem_layer E.filtration e.toLieEquiv.toLieHom
        (fun n x hx => (e.mem_layer n x).mpr hx)) w g.adapted)

theorem mapOrbit_log (g : D.filtration.realification.PolynomialOrbit w) :
    (e.mapOrbit g).log =
      VectorPolynomial.map ((realificationLieHom e.toLieEquiv.toLieHom).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem mapOrbit_eval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    E.filtration.realification.polynomialOrbitEval w x (e.mapOrbit g) =
      e.realGroupEquiv (D.filtration.realification.polynomialOrbitEval w x g) := by
  apply NilpotentLieBCHGroup.ext
  exact eval_map (fun i => (x i : ℚ))
    ((realificationLieHom e.toLieEquiv.toLieHom).toLinearMap.restrictScalars ℚ) g.log

theorem mapOrbit_realEval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℝ) :
    E.filtration.realification.polynomialOrbitRealEval w x (e.mapOrbit g) =
      e.realGroupEquiv (D.filtration.realification.polynomialOrbitRealEval w x g) := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_map (realificationLieHom e.toLieEquiv.toLieHom).toLinearMap x g.log

end Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonRationalModelCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_common_rational_model_coordinates
    {G : Type*} {L : G → Type*} [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
    {s d : ℕ} (D : ∀ h, RationalFilteredNilmanifold (L h) s d)
    (H : Finset G) (hH : H.Nonempty) {p : ℝ} (hp : 0 ≤ p)
    (hD : ∀ h ∈ H, (D h).GeometryComplexityLE p) :
    ∃ h₀ ∈ H, ∃ H' : Finset G, H' ⊆ H ∧ h₀ ∈ H' ∧
      (∀ h ∈ H', (D h).rationalModelCoordinates = (D h₀).rationalModelCoordinates) ∧
      Real.exp (-(3 * (d ^ 3 + (s + 1) * d ^ 2 : ℕ) * (p + 2))) * H.card ≤ (H'.card : ℝ) := by
  let S : Set (RationalModelCoordinateIndex s d → ℚ) :=
    {c | ∀ z, rationalLogHeight (c z) ≤ p}
  obtain ⟨hfinite, hcount⟩ := finite_card_bounded_height_arrays S ⌈Real.exp p⌉₊
    (fun _ hc z => rationalHeightLE_ceil_exp (hc z))
  have hcount' : (S.ncard : ℝ) ≤ Real.exp (3 * (d ^ 3 + (s + 1) * d ^ 2 : ℕ) * (p + 2)) := by
    have hh := (Nat.cast_le.mpr hcount).trans
      (rational_log_height_count_exp_bound (Fintype.card (RationalModelCoordinateIndex s d)) hp)
    have hdim : Fintype.card (RationalModelCoordinateIndex s d) = d ^ 3 + (s + 1) * d ^ 2 := by
      simp only [RationalModelCoordinateIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    simpa only [hdim] using hh
  obtain ⟨c, _, H', hsub, hnonempty, hcode, hlarge⟩ :=
    exists_exponential_constant_fiber H hH (fun h => (D h).rationalModelCoordinates)
      S hfinite (fun h hh => (D h).rationalModelCoordinates_height hp (hD h hh)) hcount'
  obtain ⟨h₀, hh₀⟩ := hnonempty
  exact ⟨h₀, hsub hh₀, H', hsub, hh₀,
    (fun h hh => (hcode h hh).trans (hcode h₀ hh₀).symm), hlarge⟩

theorem exists_common_rational_model_power (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)] {d : ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s d) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h ∈ H, (D h).GeometryComplexityLE p) →
      ∃ h₀ ∈ H, ∃ H' : Finset G, H' ⊆ H ∧ h₀ ∈ H' ∧
        (∀ h ∈ H', (D h).rationalModelCoordinates = (D h₀).rationalModelCoordinates) ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (3 * (X ^ 3 + Polynomial.C (s + 1) * X ^ 2) * (X + 2))
  refine ⟨C, hC, ?_⟩
  intro G L _ _ d D H hH p hp hD
  obtain ⟨h₀, hh₀, H', hsub, hh₀', heq, hlarge⟩ :=
    exists_common_rational_model_coordinates D H hH hp hD
  have hd := (hD h₀ hh₀).1
  have hb : 3 * (d ^ 3 + (s + 1) * d ^ 2 : ℕ) * (p + 2) ≤ (p + C) ^ C := by
    have hb' : 3 * (p ^ 3 + (s + 1 : ℕ) * p ^ 2) * (p + 2) ≤ (p + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget p hp
    apply le_trans _ hb'
    push_cast
    gcongr
  exact ⟨h₀, hh₀, H', hsub, hh₀', heq,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hb))
      (Nat.cast_nonneg _)).trans hlarge⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonIntegralModelEquivalences
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {α ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  (e : Basis ι ℚ L) (S : Finset α) (hS : S.Nonempty) (K : α → LieSubalgebra ℚ L)

include hS in
theorem exists_common_height_bounded_subalgebra (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ a ∈ S, K a ∈ heightBoundedLieSubalgebras e m ⌈Real.exp A⌉₊) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-(3 * (m : ℝ) * Fintype.card ι * (A + 2))) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨U, _, T, hTS, hT, hU, hlarge⟩ := exists_exponential_constant_fiber S hS K
    (heightBoundedLieSubalgebras e m ⌈Real.exp A⌉₊)
    (finite_card_heightBoundedLieSubalgebras e m ⌈Real.exp A⌉₊).1 hK
    (heightBoundedLieSubalgebras_ncard_exp_bound e m hA)
  obtain ⟨a₀, ha₀⟩ := hT
  exact ⟨a₀, hTS ha₀, T, hTS, ha₀, fun a ha => (hU a ha).trans (hU a₀ ha₀).symm, hlarge⟩

include hS in
theorem exists_common_log_height_subalgebra (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ A) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-(3 * (m : ℝ) * Fintype.card ι * (A + 2))) * S.card ≤ (T.card : ℝ) := by
  apply exists_common_height_bounded_subalgebra e S hS K m hA
  intro a ha
  obtain ⟨v, hv, hh⟩ := hK a ha
  exact (mem_heightBoundedSubspaces e m ⌈Real.exp A⌉₊ (K a).toSubmodule).mpr
    ⟨v, hv, fun i j => rationalHeightLE_ceil_exp (hh i j)⟩

include hS in
theorem exists_common_log_height_basis_subalgebra {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ a ∈ S, ∃ b : Basis (Fin (Module.finrank ℚ (K a))) ℚ (K a),
      ∀ i j, rationalLogHeight (e.repr (b i : L) j) ≤ A) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-(3 * (Fintype.card ι : ℝ) * Fintype.card ι * (A + 2))) * S.card ≤ (T.card : ℝ) := by
  apply exists_common_height_bounded_subalgebra e S hS K (Fintype.card ι) hA
  intro a ha
  obtain ⟨b, hb⟩ := hK a ha
  exact bounded_spanning_mem_heightBoundedLieSubalgebras e (K a) b b.span_eq (one_le_ceil_exp A)
    (fun i j => rationalHeightLE_ceil_exp (hb i j))

theorem common_subalgebra_cost_le_budget (m d : ℕ) {A p : ℝ} (hp : 0 ≤ p)
    (hm : (m : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hA : 0 ≤ A) (hAp : A ≤ p) :
    3 * (m : ℝ) * d * (A + 2) ≤ (p + 2) ^ 5 := by
  have hm' : (m : ℝ) ≤ p + 2 := by linarith
  have hd' : (d : ℝ) ≤ p + 2 := by linarith
  calc
    _ ≤ 3 * (p + 2) * (p + 2) * (p + 2) := by gcongr
    _ = 3 * (p + 2) ^ 3 := by ring
    _ ≤ (p + 2) ^ 2 * (p + 2) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = (p + 2) ^ 5 := by ring

include hS in
theorem exists_common_fast_subalgebra (m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-((p + 2) ^ 5)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hlarge⟩ :=
    exists_common_log_height_subalgebra e S hS K m hp hK
  refine ⟨a₀, ha₀, T, hTS, haT, hcommon, ?_⟩
  apply le_trans _ hlarge
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (common_subalgebra_cost_le_budget m (Fintype.card ι) hp hm hd hp le_rfl)

include hS in
theorem exists_common_fast_basis_subalgebra {p : ℝ} (hp : 0 ≤ p)
    (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ b : Basis (Fin (Module.finrank ℚ (K a))) ℚ (K a),
      ∀ i j, rationalLogHeight (e.repr (b i : L) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-((p + 2) ^ 5)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hlarge⟩ :=
    exists_common_log_height_basis_subalgebra e S hS K hp hK
  refine ⟨a₀, ha₀, T, hTS, haT, hcommon, ?_⟩
  apply le_trans _ hlarge
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (common_subalgebra_cost_le_budget (Fintype.card ι) (Fintype.card ι) hp hd hd hp le_rfl)

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {α σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (e : Basis ι ℚ (F.squareFiltration.PolynomialSymbol w))

include hw in
theorem exists_common_fast_relative (S : Finset α) (hS : S.Nonempty)
    (K : α → LieSubalgebra ℚ (F.squareFiltration.PolynomialSymbol w))
    (g : α → F.squareFiltration.PolynomialSymbolGroup w)
    (hg : ∀ a ∈ S, (g a).coord ∈ K a)
    (x : F.PolynomialSymbolGroup w) (hdiag : ∀ a ∈ S, F.squareSndSymbolHom w (g a) = x)
    (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → F.squareFiltration.PolynomialSymbol w,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      (∀ a ∈ T, (F.squareRelativeGroupPart w (g a)).coord -
        (F.squareRelativeGroupPart w (g a₀)).coord ∈ F.squareFastRelativeSubmodule w (K a₀)) ∧
      Real.exp (-((p + 2) ^ 5)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hlarge⟩ :=
    exists_common_fast_subalgebra e S hS K m hp hm hd hK
  refine ⟨a₀, ha₀, T, hTS, haT, hcommon, ?_, hlarge⟩
  intro a ha
  have hga : (g a).coord ∈ K a₀ := by
    rw [← hcommon a ha]
    exact hg a (hTS ha)
  exact F.squareRelative_same_diagonal_mod_kernel w hw (K a₀) hga (hg a₀ ha₀)
    ((hdiag a (hTS ha)).trans (hdiag a₀ ha₀).symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

theorem exists_common_bounded_moduli {G κ : Type*} [Fintype κ]
    (S : Finset G) (hS : S.Nonempty) (moduli : G → κ → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hmoduli : ∀ a ∈ S, ∀ i, (moduli a i : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset G, T ⊆ S ∧ a₀ ∈ T ∧
      (∀ a ∈ T, moduli a = moduli a₀) ∧
      Real.exp (-((p + 1) * Fintype.card κ)) * S.card ≤ (T.card : ℝ) := by
  classical
  let N := ⌊Real.exp p⌋₊
  let tag : G → κ → Fin (N + 1) := fun a i =>
    ⟨min (moduli a i) N, (min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩
  have htag : ∀ a ∈ S, ∀ i, (tag a i).val = moduli a i := by
    intro a ha i
    exact min_eq_left (Nat.le_floor (hmoduli a ha i))
  have hbase : ((N + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
    have h1 : 1 ≤ Real.exp p := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hp
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (N : ℝ) + 1 ≤ Real.exp p + Real.exp p :=
        add_le_add (Nat.floor_le (Real.exp_pos p).le) h1
      _ = Real.exp p * 2 := by ring
      _ ≤ Real.exp p * Real.exp 1 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos p).le
      _ = _ := (Real.exp_add p 1).symm
  have hcount : ((Set.univ : Set (κ → Fin (N + 1))).ncard : ℝ) ≤
      Real.exp ((p + 1) * Fintype.card κ) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (p + 1) ^ Fintype.card κ := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨q, _, T, hTS, hT, hconstant, hlarge⟩ := exists_exponential_constant_fiber
    S hS tag Set.univ Set.finite_univ (fun _ _ => Set.mem_univ _) hcount
  obtain ⟨a₀, ha₀⟩ := hT
  refine ⟨a₀, hTS ha₀, T, hTS, ha₀, ?_, hlarge⟩
  intro a ha
  funext i
  have h := congrArg (fun f : κ → Fin (N + 1) => (f i).val)
    ((hconstant a ha).trans (hconstant a₀ ha₀).symm)
  simpa only [htag a (hTS ha) i, htag a₀ (hTS ha₀) i] using h

theorem exists_common_subalgebra_and_moduli {G ι κ L : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] (e : Basis ι ℚ L)
    (S : Finset G) (hS : S.Nonempty) (W : G → LieSubalgebra ℚ L) (moduli : G → κ → ℕ)
    (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hd : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hW : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (W a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hmoduli : ∀ a ∈ S, ∀ i, (moduli a i : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset G, T ⊆ S ∧ a₀ ∈ T ∧
      (∀ a ∈ T, W a = W a₀ ∧ moduli a = moduli a₀) ∧
      Real.exp (-((p + 3) ^ 6)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨a₁, _, U, hUS, ha₁, hWU, hUlarge⟩ :=
    exists_common_fast_subalgebra e S hS W m hp hm hd hW
  obtain ⟨a₀, ha₀, T, hTU, haT, hmodT, hTlarge⟩ :=
    exists_common_bounded_moduli U ⟨a₁, ha₁⟩ moduli hp (fun a ha => hmoduli a (hUS ha))
  refine ⟨a₀, hUS ha₀, T, hTU.trans hUS, haT, ?_, ?_⟩
  · intro a ha
    exact ⟨(hWU a (hTU ha)).trans (hWU a₀ ha₀).symm, hmodT a ha⟩
  · have hcost : (p + 2) ^ 5 + (p + 1) * Fintype.card κ ≤ (p + 3) ^ 6 := by
      have hsmall : (p + 1) * Fintype.card κ ≤ (p + 2) ^ 5 := by
        calc
          _ ≤ (p + 1) * p := mul_le_mul_of_nonneg_left hκ (by positivity)
          _ ≤ (p + 2) ^ 2 := by nlinarith
          _ ≤ (p + 2) ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        _ ≤ 2 * (p + 2) ^ 5 := by linarith
        _ ≤ (p + 3) * (p + 3) ^ 5 := by gcongr <;> linarith
        _ = (p + 3) ^ 6 := by ring
    calc
      Real.exp (-((p + 3) ^ 6)) * S.card ≤
          Real.exp (-((p + 2) ^ 5 + (p + 1) * Fintype.card κ)) * S.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost)) (Nat.cast_nonneg _)
      _ = Real.exp (-((p + 1) * Fintype.card κ)) *
          (Real.exp (-((p + 2) ^ 5)) * S.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((p + 1) * Fintype.card κ)) * U.card :=
        mul_le_mul_of_nonneg_left hUlarge (Real.exp_pos _).le
      _ ≤ T.card := hTlarge

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {α σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (e : Basis ι ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

include hw in
theorem exists_common_reduced_fast_relative (S : Finset α) (hS : S.Nonempty)
    (K : α → LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : α → F.squareFiltration.quotientTop.PolynomialSymbolGroup w)
    (hg : ∀ a ∈ S, (g a).coord ∈ K a)
    (x : F.quotientTop.PolynomialSymbolGroup w) (hdiag : ∀ a ∈ S, F.reducedSquareSndSymbolHom w (g a) = x)
    (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → F.squareFiltration.quotientTop.PolynomialSymbol w,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      (∀ a ∈ T, (F.reducedSquareRelativeGroupPart w (g a)).coord -
        (F.reducedSquareRelativeGroupPart w (g a₀)).coord ∈ F.reducedSquareFastRelativeSubmodule w (K a₀)) ∧
      Real.exp (-((p + 2) ^ 5)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hlarge⟩ :=
    exists_common_fast_subalgebra e S hS K m hp hm hd hK
  refine ⟨a₀, ha₀, T, hTS, haT, hcommon, ?_, hlarge⟩
  intro a ha
  have hga : (g a).coord ∈ K a₀ := by
    rw [← hcommon a ha]
    exact hg a (hTS ha)
  exact F.reducedSquareRelative_same_diagonal_mod_kernel w hw (K a₀) hga (hg a₀ ha₀)
    ((hdiag a (hTS ha)).trans (hdiag a₀ ha₀).symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

theorem exists_common_positive_nat {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (n : α → ℕ) {p : ℝ} (hn : ∀ a ∈ S, 0 < n a ∧ (n a : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, n a = n a₀) ∧
      Real.exp (-p) * S.card ≤ (T.card : ℝ) := by
  let A := Finset.Icc 1 ⌊Real.exp p⌋₊
  have hA : ((A : Set ℕ).ncard : ℝ) ≤ Real.exp p := by
    simpa only [A, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] using
      (Nat.floor_le (Real.exp_nonneg p))
  obtain ⟨k, _, T, hTS, hT, hk, hlarge⟩ := exists_exponential_constant_fiber S hS n
    (A : Set ℕ) A.finite_toSet
    (fun a ha => Finset.mem_Icc.mpr ⟨(hn a ha).1, Nat.le_floor (hn a ha).2⟩) hA
  obtain ⟨a₀, ha₀⟩ := hT
  exact ⟨a₀, hTS ha₀, T, hTS, ha₀, fun a ha => (hk a ha).trans (hk a₀ ha₀).symm, hlarge⟩

theorem exists_common_fast_subalgebra_and_denominator
    {α ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (S : Finset α) (hS : S.Nonempty)
    (K : α → LieSubalgebra ℚ L) (n : α → ℕ) (m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hn : ∀ a ∈ S, 0 < n a ∧ (n a : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧
      (∀ a ∈ T, K a = K a₀ ∧ n a = n a₀) ∧
      Real.exp (-((p + 2) ^ 5 + p)) * S.card ≤ (T.card : ℝ) := by
  obtain ⟨b, _, U, hUS, hbU, hKsame, hUlarge⟩ :=
    exists_common_fast_subalgebra e S hS K m hp hm hd hK
  obtain ⟨a₀, haU, T, hTU, haT, hnsame, hTlarge⟩ :=
    exists_common_positive_nat U ⟨b, hbU⟩ n (fun a ha => hn a (hUS ha))
  refine ⟨a₀, hUS haU, T, hTU.trans hUS, haT, ?_, ?_⟩
  · intro a ha
    exact ⟨(hKsame a (hTU ha)).trans (hKsame a₀ haU).symm, hnsame a ha⟩
  · calc
      Real.exp (-((p + 2) ^ 5 + p)) * S.card =
          Real.exp (-p) * (Real.exp (-((p + 2) ^ 5)) * S.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-p) * U.card := mul_le_mul_of_nonneg_left hUlarge (Real.exp_pos _).le
      _ ≤ T.card := hTlarge

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem mem_reduced_fast_diagonal_iff (x : F.quotientTop.PolynomialSymbolGroup w) :
    x.coord ∈ F.reducedSquareFastDiagonalSubalgebra w W ↔
      x ∈ (NilpotentLieBCHGroup.subgroup W).map (F.reducedSquareSndSymbolHom w) := by
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨⟨a⟩, ha, ?_⟩
    apply NilpotentLieBCHGroup.ext
    exact hax
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.coord, ha, rfl⟩

theorem exists_synchronized_reduced_fast_factors
    (E P R : F.squareFiltration.quotientTop.PolynomialSymbolGroup w)
    (A D : F.quotientTop.PolynomialSymbolGroup w) (hP : P.coord ∈ W)
    (hleft : (A⁻¹ * F.reducedSquareSndSymbolHom w E).coord ∈
      F.reducedSquareFastDiagonalSubalgebra w W)
    (hright : (F.reducedSquareSndSymbolHom w R * D⁻¹).coord ∈
      F.reducedSquareFastDiagonalSubalgebra w W) :
    ∃ a d : F.squareFiltration.quotientTop.PolynomialSymbolGroup w,
      a.coord ∈ W ∧ d.coord ∈ W ∧
      F.reducedSquareSndSymbolHom w a = A⁻¹ * F.reducedSquareSndSymbolHom w E ∧
      F.reducedSquareSndSymbolHom w d = F.reducedSquareSndSymbolHom w R * D⁻¹ ∧
      (E * a⁻¹) * (a * P * d) * (d⁻¹ * R) = E * P * R ∧
      (a * P * d).coord ∈ W ∧
      F.reducedSquareSndSymbolHom w (E * a⁻¹) = A ∧
      F.reducedSquareSndSymbolHom w (d⁻¹ * R) = D ∧
      F.reducedSquareSndSymbolHom w (a * P * d) =
        A⁻¹ * F.reducedSquareSndSymbolHom w (E * P * R) * D⁻¹ :=
  exists_synchronized_splitting (F.reducedSquareSndSymbolHom w)
    (NilpotentLieBCHGroup.subgroup W) E P R A D hP
    ((F.mem_reduced_fast_diagonal_iff w W _).mp hleft)
    ((F.mem_reduced_fast_diagonal_iff w W _).mp hright)

theorem synchronized_reduced_fast_relative (hw : ∀ i, 0 < w i)
    (E P R a d Z : F.squareFiltration.quotientTop.PolynomialSymbolGroup w)
    (A D : F.quotientTop.PolynomialSymbolGroup w)
    (hP : P.coord ∈ W) (ha : a.coord ∈ W) (hd : d.coord ∈ W) (hZ : Z.coord ∈ W)
    (haq : F.reducedSquareSndSymbolHom w a = A⁻¹ * F.reducedSquareSndSymbolHom w E)
    (hdq : F.reducedSquareSndSymbolHom w d = F.reducedSquareSndSymbolHom w R * D⁻¹)
    (hZq : F.reducedSquareSndSymbolHom w Z =
      A⁻¹ * F.reducedSquareSndSymbolHom w (E * P * R) * D⁻¹) :
    (F.reducedSquareRelativeGroupPart w (a * P * d)).coord -
      (F.reducedSquareRelativeGroupPart w Z).coord ∈ F.reducedSquareFastRelativeSubmodule w W := by
  obtain ⟨_, hmiddle, _, _, hmiddleq⟩ :=
    synchronize_splitting_projection (F.reducedSquareSndSymbolHom w)
      (NilpotentLieBCHGroup.subgroup W) E P R a d A D hP ha hd haq hdq
  exact F.reducedSquareRelative_same_diagonal_mod_kernel w hw W hmiddle hZ
    (hmiddleq.trans hZq.symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

theorem exists_common_integral_models (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)] {d : ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s d) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h, (D h).GeometryComplexityLE p) →
      ∃ (B : G → ℕ) (Λ : ∀ h, Subgroup (D h).filtration.Group)
        (hB : ∀ h, 0 < B h)
        (hin : ∀ h, scaledIntegerGrid (B h) ⊆ bchSubgroupCoordinates (D h).basis (Λ h))
        (hout : ∀ h, bchSubgroupCoordinates (D h).basis (Λ h) ⊆ denominatorGrid (B h)),
        (∀ h, (B h : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ h ≤ (D h).lattice ∧
          bchSubgroupCoordinates (D h).basis (Λ h) = scaledIntegerGrid (B h) ∧
          ((D h).withLattice (Λ h) (B h) (hB h) (hin h) (hout h)).GeometryComplexityLE ((p + C) ^ C)) ∧
        ∃ h₀ ∈ H, ∃ H' : Finset G, H' ⊆ H ∧ h₀ ∈ H' ∧
          (∀ h ∈ H', B h = B h₀ ∧ (D h).rationalModelCoordinates = (D h₀).rationalModelCoordinates) ∧
          Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) := by
  classical
  obtain ⟨c, _, hcover⟩ := exists_native_integral_model_cover s
  obtain ⟨k, _, hmodel⟩ := exists_common_rational_model_power s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C c) ^ c + (X + Polynomial.C k) ^ k + X)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ d D H hH p hp hD
  let q := (p + c) ^ c
  let r := (p + k) ^ k
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hbud : q + r + p ≤ (p + C) ^ C := by
    simpa [q, r, X, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hqrC : q + r ≤ (p + C) ^ C := by linarith
  choose B Λ hB hin hout hBb hΛ hcoords hgeom using fun h => hcover (D h) hp (hD h)
  obtain ⟨h₁, _, H₁, hsub₁, hh₁, hcodes, hlarge₁⟩ :=
    hmodel D H hH hp (fun h _ => hD h)
  obtain ⟨h₀, hh₀, H', hsub₂, hh₀', hmoduli, hlarge₂⟩ :=
    exists_common_positive_nat H₁ ⟨h₁, hh₁⟩ B (p := q)
      (fun h _ => ⟨hB h, hBb h⟩)
  refine ⟨B, Λ, hB, hin, hout, ?_, h₀, hsub₁ hh₀, H', hsub₂.trans hsub₁, hh₀', ?_, ?_⟩
  · intro h
    exact ⟨(hBb h).trans (Real.exp_le_exp.mpr hqC), hΛ h, hcoords h,
      (hgeom h).mono _ hqC⟩
  · intro h hh
    exact ⟨hmoduli h hh, (hcodes h (hsub₂ hh)).trans (hcodes h₀ hh₀).symm⟩
  · calc
      Real.exp (-((p + C) ^ C)) * H.card ≤ Real.exp (-(q + r)) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqrC)) (Nat.cast_nonneg _)
      _ = Real.exp (-q) * (Real.exp (-r) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q) * H₁.card := mul_le_mul_of_nonneg_left hlarge₁ (Real.exp_pos _).le
      _ ≤ H'.card := hlarge₂

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

theorem exists_common_integral_model_equivalences (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)] {d : ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s d) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h, (D h).GeometryComplexityLE p) →
      ∃ (B : G → ℕ) (Λ : ∀ h, Subgroup (D h).filtration.Group)
        (hB : ∀ h, 0 < B h)
        (hin : ∀ h, scaledIntegerGrid (B h) ⊆ bchSubgroupCoordinates (D h).basis (Λ h))
        (hout : ∀ h, bchSubgroupCoordinates (D h).basis (Λ h) ⊆ denominatorGrid (B h)),
        (∀ h, (B h : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ h ≤ (D h).lattice ∧
          bchSubgroupCoordinates (D h).basis (Λ h) = scaledIntegerGrid (B h) ∧
          ((D h).withLattice (Λ h) (B h) (hB h) (hin h) (hout h)).GeometryComplexityLE ((p + C) ^ C)) ∧
        ∃ h₀ ∈ H, ∃ H' : Finset G, H' ⊆ H ∧ h₀ ∈ H' ∧
          (∀ h ∈ H', ∃ e : (D h).filtration.Group ≃* (D h₀).filtration.Group,
            (∀ g, (D h₀).basis.equivFun (e g).coord = (D h).basis.equivFun g.coord) ∧
            (∀ n g, e g ∈ (D h₀).filtration.subgroup n ↔ g ∈ (D h).filtration.subgroup n) ∧
            (Λ h).map e.toMonoidHom = Λ h₀) ∧
          Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) := by
  obtain ⟨C, hC, hmodels⟩ := exists_common_integral_models s
  refine ⟨C, hC, ?_⟩
  intro G L _ _ d D H hH p hp hD
  obtain ⟨B, Λ, hB, hin, hout, hcover, h₀, hh₀, H', hsub, hh₀', hsame, hlarge⟩ :=
    hmodels D H hH hp hD
  refine ⟨B, Λ, hB, hin, hout, hcover, h₀, hh₀, H', hsub, hh₀', ?_, hlarge⟩
  intro h hh
  let e := (D h).rationalModelGroupEquiv (D h₀) (hsame h hh).2
  refine ⟨e, (D h).rationalModelGroupEquiv_coordinates (D h₀) (hsame h hh).2,
    (D h).rationalModelGroupEquiv_mem_layer (D h₀) (hsame h hh).2, ?_⟩
  apply (D h).rationalModelGroupEquiv_map_integral_lattice (D h₀) (hsame h hh).2
    (Λ h) (Λ h₀) (B h) (hcover h).2.2.1
  rw [(hsame h hh).1]
  exact (hcover h₀).2.2.1

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CommonVariableDimensionNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

open Module CircleFourier
open scoped TensorProduct NNReal

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M s d}
  (e : NativeModelEquiv D E) {w : σ → ℕ}

noncomputable def transport (T : D.Niltest w) : E.Niltest w where
  orbit := e.mapOrbit T.orbit
  observable := T.observable ∘ e.symm.spaceMap
  normBound := T.normBound
  lipBound := T.lipBound * coordinateLipschitzBound d d 1
  norm_le x := T.norm_le _
  lipschitz := by
    let := D.metricSpace
    let := E.metricSpace
    exact T.lipschitz.comp e.symm.spaceMap_lipschitz

theorem transport_orbit (T : D.Niltest w) : (e.transport T).orbit = e.mapOrbit T.orbit := rfl

theorem transport_normBound (T : D.Niltest w) : (e.transport T).normBound = T.normBound := rfl

theorem transport_eval (T : D.Niltest w) (x : σ → ℤ) : (e.transport T).eval x = T.eval x := by
  change T.observable (e.symm.spaceMap
    (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval w x (e.mapOrbit T.orbit)))) = _
  rw [e.mapOrbit_eval, ← e.spaceMap_mk, e.symm_spaceMap_apply]
  rfl

theorem transport_evalCyclic (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (e.transport T).evalCyclic N x = T.evalCyclic N x := e.transport_eval T _

theorem transport_unit_interval (T : D.Niltest w) (hT : T.UnitIntervalValued) :
    (e.transport T).UnitIntervalValued := fun x => hT (e.symm.spaceMap x)

theorem transport_complexity (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hT : T.ComplexityLE p) (hE : E.GeometryComplexityLE p) :
    (e.transport T).ComplexityLE (p + (p + 2) ^ 2) := by
  have hK : (coordinateLipschitzBound d d 1 : ℝ) ≤ Real.exp ((p + 2) ^ 2) :=
    coordinateLipschitzBound_le_exp d d 1 hp hT.1.1 hE.1 (Real.one_le_exp_iff.mpr hp)
  have h1 : 1 ≤ Real.exp ((p + 2) ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  refine ⟨hE.mono E (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * coordinateLipschitzBound d d 1) ≤ p + (p + 2) ^ 2
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * coordinateLipschitzBound d d 1 ≤
        (2 + (T.normBound : ℝ)) * Real.exp ((p + 2) ^ 2) +
          (T.lipBound : ℝ) * Real.exp ((p + 2) ^ 2) :=
      add_le_add (le_mul_of_one_le_right (by positivity) h1)
        (mul_le_mul_of_nonneg_left hK T.lipBound.coe_nonneg)
    _ = (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * Real.exp ((p + 2) ^ 2) := by ring
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (Niltest.observable_budget hT) (Real.exp_pos _).le
    _ = Real.exp (p + (p + 2) ^ 2) := (Real.exp_add _ _).symm

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] in
theorem transported_frequency_basis (eta : L →ₗ[ℚ] ℚ) (i : Fin d) :
    (eta.comp e.toLieEquiv.symm.toLieHom.toLinearMap) (E.basis i) = eta (D.basis i) := by
  change eta (e.symm.toLieEquiv (E.basis i)) = _
  rw [e.symm.map_basis]

theorem transport_vertical (T : D.Niltest w) (eta : L →ₗ[ℚ] ℚ)
    (hT : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      T.observable (z • x) = character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup s) (x : E.Space) :
    (e.transport T).observable (z • x) =
      character ((realifyFunctional (eta.comp e.toLieEquiv.symm.toLieHom.toLinearMap) z.coord : ℝ) : CircleFourier.Circle) *
        (e.transport T).observable x := by
  change T.observable (e.symm.spaceMap (z • x)) = _
  rw [e.symm.spaceMap_smul]
  have heq : realifyFunctional (eta.comp e.toLieEquiv.symm.toLieHom.toLinearMap) z.coord =
      realifyFunctional eta (e.symm.realGroupEquiv z).coord := by
    calc
      _ = realifyFunctional eta
          (e.toLieEquiv.symm.toLieHom.toLinearMap.baseChange ℝ z.coord) :=
        realifyFunctional_comp eta e.toLieEquiv.symm.toLieHom.toLinearMap z.coord
      _ = _ := rfl
  rw [heq]
  exact hT _ (e.symm.map_real_layer s z hz) _

theorem transport_kernel_invariant (T : D.Niltest w) {J : Type*} (eta : J → L →ₗ[ℚ] ℚ)
    (hT : ∀ z, z ∈ D.filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, T.observable (z • x) = T.observable x)
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup s)
    (hzero : ∀ j, realifyFunctional ((eta j).comp e.toLieEquiv.symm.toLieHom.toLinearMap) z.coord = 0)
    (x : E.Space) : (e.transport T).observable (z • x) = (e.transport T).observable x := by
  change T.observable (e.symm.spaceMap (z • x)) = T.observable (e.symm.spaceMap x)
  rw [e.symm.spaceMap_smul]
  apply hT _ (e.symm.map_real_layer s z hz) _ _
  intro j
  calc
    _ = realifyFunctional (eta j)
        (e.toLieEquiv.symm.toLieHom.toLinearMap.baseChange ℝ z.coord) := rfl
    _ = realifyFunctional ((eta j).comp e.toLieEquiv.symm.toLieHom.toLinearMap) z.coord :=
      (realifyFunctional_comp (eta j) e.toLieEquiv.symm.toLieHom.toLinearMap z.coord).symm
    _ = 0 := hzero j

end Erdos3.RationalFilteredNilmanifold.NativeModelEquiv

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_common_native_niltest_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G σ : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s d) {w : σ → ℕ}
      (T : ∀ h, (D h).Niltest w) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h, (T h).ComplexityLE p) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s d,
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (H' : Finset G) (S : G → E.Niltest w),
          H' ⊆ H ∧ h₀ ∈ H' ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', (S h).ComplexityLE ((p + C) ^ C) ∧ (S h).normBound = (T h).normBound ∧
            (∀ x : σ → ℤ, (S h).eval x = (T h).eval x) ∧
            ((T h).UnitIntervalValued → (S h).UnitIntervalValued) := by
  classical
  obtain ⟨c, _, hmodels⟩ := exists_common_integral_models s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro G σ L _ _ _ _ _ _ d D w T H hH p hp hT
  let q := p + (p + c) ^ c
  have hc0 : 0 ≤ (p + c) ^ c := by positivity
  have hpq : p ≤ q := le_add_of_nonneg_right hc0
  have hcq : (p + c) ^ c ≤ q := le_add_of_nonneg_left hp
  have hq0 : 0 ≤ q := hp.trans hpq
  have hbud : q + (q + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hbud
  obtain ⟨B, Λ, hB, hin, hout, hcover, h₀, hh₀, H', hsub, hh₀', hsame, hlarge⟩ :=
    hmodels D H hH hp (fun h => (hT h).1)
  let E₀ := (D h₀).withLattice (Λ h₀) (B h₀) (hB h₀) (hin h₀) (hout h₀)
  have hE₀ : E₀.GeometryComplexityLE q := (hcover h₀).2.2.2.mono E₀ hcq
  have hbuild (h : {h // h ∈ H'}) : ∃ S : E₀.Niltest w,
      S.ComplexityLE ((p + C) ^ C) ∧ S.normBound = (T h.val).normBound ∧
      (∀ x : σ → ℤ, S.eval x = (T h.val).eval x) ∧
      ((T h.val).UnitIntervalValued → S.UnitIntervalValued) := by
    let E₁ := (D h.val).withLattice (Λ h.val) (B h.val) (hB h.val) (hin h.val) (hout h.val)
    have hE₁ : E₁.GeometryComplexityLE q := (hcover h.val).2.2.2.mono E₁ hcq
    have hcode : E₁.rationalModelCoordinates = E₀.rationalModelCoordinates := (hsame h.val h.property).2
    have hcoords₁ : bchSubgroupCoordinates E₁.basis E₁.lattice = scaledIntegerGrid (B h₀) := by
      change bchSubgroupCoordinates (D h.val).basis (Λ h.val) = _
      rw [(hcover h.val).2.2.1, (hsame h.val h.property).1]
    let e := nativeModelEquivOfCoordinates E₁ E₀ hcode (B h₀) hcoords₁ (hcover h₀).2.2.1
    let T₁ := (T h.val).onSublattice (Λ h.val) (B h.val) (hB h.val)
      (hin h.val) (hout h.val) (hcover h.val).2.1
    have hT₁ : T₁.ComplexityLE q := (T h.val).onSublattice_complexity
      (Λ h.val) (B h.val) (hB h.val) (hin h.val) (hout h.val) (hcover h.val).2.1
      ((hT h.val).mono hpq) hE₁
    refine ⟨e.transport T₁, (e.transport_complexity T₁ hq0 hT₁ hE₀).mono hbud, rfl, ?_, ?_⟩
    · intro x
      exact e.transport_eval T₁ x
    · intro ht
      apply e.transport_unit_interval
      exact (T h.val).onSublattice_unit_interval (Λ h.val) (B h.val) (hB h.val)
        (hin h.val) (hout h.val) (hcover h.val).2.1 ht
  choose S hS using hbuild
  let S₀ : G → E₀.Niltest w := fun h =>
    if hh : h ∈ H' then S ⟨h, hh⟩ else Niltest.const E₀ w 0
  refine ⟨h₀, hh₀, E₀, hE₀.mono E₀ hqC, H', S₀, hsub, hh₀', ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hcq.trans hqC)))
      (Nat.cast_nonneg _)).trans hlarge
  · intro h hh
    simpa only [S₀, dite_eq_left hh] using hS ⟨h, hh⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_common_variable_dimension_niltest_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G σ : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : G → ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s (d h)) {w : σ → ℕ}
      (T : ∀ h, (D h).Niltest w) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h, (T h).ComplexityLE p) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s (d h₀),
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (H' : Finset G) (S : G → E.Niltest w),
          H' ⊆ H ∧ h₀ ∈ H' ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', (S h).ComplexityLE ((p + C) ^ C) ∧ (S h).normBound = (T h).normBound ∧
            (∀ x : σ → ℤ, (S h).eval x = (T h).eval x) ∧
            ((T h).UnitIntervalValued → (S h).UnitIntervalValued) := by
  classical
  obtain ⟨c, _, hmodels⟩ := exists_common_native_niltest_model s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C c) ^ c + X + 1)
  refine ⟨C, hC, ?_⟩
  intro G σ L _ _ _ _ _ _ d D w T H hH p hp hT
  let q := (p + c) ^ c
  have hbud : q + p + 1 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hpexp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  obtain ⟨hbase, _, H₀, hsub₀, hhbase, hsame, hlarge₀⟩ :=
    exists_common_bounded_moduli H hH (fun h (_ : Unit) => d h) hp
      (fun h _ _ => (hT h).1.1.trans hpexp)
  have hdim (h : {h // h ∈ H₀}) : d h.val = d hbase := congrFun (hsame h.val h.property) ()
  let D₀ := fun h : {h // h ∈ H₀} => (D h.val).castDimension (hdim h)
  let T₀ := fun h : {h // h ∈ H₀} => (T h.val).castDimension (hdim h)
  have hT₀ (h : {h // h ∈ H₀}) : (T₀ h).ComplexityLE p :=
    ((T h.val).castDimension_complexity (hdim h) p).mpr (hT h.val)
  obtain ⟨a, _, E₀, hE₀, H₁, S₁, _, ha, hlarge₁, hS₁⟩ :=
    hmodels D₀ T₀ Finset.univ ⟨⟨hbase, hhbase⟩, Finset.mem_univ _⟩ hp hT₀
  let E := E₀.castDimension (hdim a).symm
  let H' := H₁.image Subtype.val
  let S : G → E.Niltest w := fun h => if hh : h ∈ H₀ then
    (S₁ ⟨h, hh⟩).castDimension (hdim a).symm else Niltest.const E w 0
  have hcard : H'.card = H₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hcard₀ : (Finset.univ : Finset {h // h ∈ H₀}).card = H₀.card := by simp
  have hlarge₀' : Real.exp (-(p + 1)) * H.card ≤ (H₀.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hlarge₀
  have hlarge₁' : Real.exp (-q) * H₀.card ≤ (H'.card : ℝ) := by
    rw [hcard]
    simpa only [hcard₀] using hlarge₁
  refine ⟨a.val, hsub₀ a.property, E,
    (E₀.castDimension_geometry (hdim a).symm _).mpr (hE₀.mono E₀ hqC), H', S, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hh
    exact hsub₀ g.property
  · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · calc
      Real.exp (-((p + C) ^ C)) * H.card ≤ Real.exp (-(q + (p + 1))) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (by linarith))) (Nat.cast_nonneg _)
      _ = Real.exp (-q) * (Real.exp (-(p + 1)) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q) * H₀.card := mul_le_mul_of_nonneg_left hlarge₀' (Real.exp_pos _).le
      _ ≤ H'.card := hlarge₁'
  · intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
    have hSg := hS₁ g hg
    dsimp only [S]
    rw [dite_eq_left g.property]
    refine ⟨((S₁ g).castDimension_complexity (hdim a).symm _).mpr (hSg.1.mono hqC), ?_, ?_, ?_⟩
    · calc
        _ = (S₁ g).normBound := (S₁ g).castDimension_normBound _
        _ = (T₀ g).normBound := hSg.2.1
        _ = (T g.val).normBound := (T g.val).castDimension_normBound _
    · intro x
      calc
        _ = (S₁ g).eval x := (S₁ g).castDimension_eval _ x
        _ = (T₀ g).eval x := hSg.2.2.1 x
        _ = (T g.val).eval x := (T g.val).castDimension_eval _ x
    · intro ht
      apply ((S₁ g).castDimension_unit_interval (hdim a).symm).mpr
      apply hSg.2.2.2
      exact ((T g.val).castDimension_unit_interval (hdim g)).mpr ht

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientJetDensityFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

variable {I Z O J : Type*} [Fintype I] [Fintype Z]
variable [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
variable (A : Matrix O J ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)

noncomputable def integerMatrixImagePMF (p : J → PMF ℤ) : PMF (O → ℤ) :=
  (independentProductPMF p).map (fun z => A *ᵥ z)

omit [Fintype O] [DecidableEq O] [DecidableEq J] in
theorem integerMatrixImagePMF_law (p : J → PMF ℤ) :
    (Measure.pi (fun j => (p j).toMeasure)).map (fun z => A *ᵥ z) =
      (integerMatrixImagePMF A p).toMeasure := by
  rw [integerMatrixImagePMF, ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  congr 1
  exact (Measure.toPMF_toMeasure _).symm

noncomputable def mixedArrayImageDensity (c w : I → J → ℝ) (p : Z → J → PMF ℤ)
    (x : (I → O → ℝ) × (Z → O → ℤ)) : ℝ :=
  (∏ i, integerMatrixRealDensity A s hA (affineProductProfile (c i) (w i)) (x.1 i)) *
    ∏ z, (integerMatrixImagePMF A (p z) (x.2 z)).toReal

theorem mixedArrayImageDensity_measurable (c w : I → J → ℝ) (p : Z → J → PMF ℤ) :
    Measurable (mixedArrayImageDensity A s hA c w p) := by
  apply Measurable.mul
  · exact Finset.measurable_prod _ (fun i _ =>
      (integerMatrixRealDensity_measurable A s hA
        (affineProductProfile_contDiff (c i) (w i)).continuous.measurable).comp
          ((measurable_pi_apply i).comp measurable_fst))
  · exact (measurable_of_countable (fun x : Z → O → ℤ =>
      ∏ z, (integerMatrixImagePMF A (p z) (x z)).toReal)).comp measurable_snd

theorem mixedArrayImageDensity_nonneg (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (p : Z → J → PMF ℤ) (x : (I → O → ℝ) × (Z → O → ℤ)) :
    0 ≤ mixedArrayImageDensity A s hA c w p x :=
  mul_nonneg (Finset.prod_nonneg (fun i _ => integerMatrixRealDensity_nonneg A s hA
    (affineProductProfile_nonneg (c i) (w i) (hw i)) _))
      (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))

theorem mixedArrayImageDensity_integrable (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (p : Z → J → PMF ℤ) :
    Integrable (mixedArrayImageDensity A s hA c w p) (mixedArrayReference I Z O) := by
  have hr := Integrable.fintype_prod_dep (fun i => integerMatrixRealDensity_integrable A s hA
    (affineProductProfile_integrable (c i) (w i) (hw i)))
  have hz := Integrable.fintype_prod_dep (fun z => pmf_real_integrable (integerMatrixImagePMF A (p z)))
  rw [pi_count_measure] at hz
  exact hr.mul_prod hz

theorem mixedArrayImageDensity_law (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (p : Z → J → PMF ℤ) :
    (mixedScalarArrayLaw c w p).map (mixedArrayIntegerImage A) =
      realDensityMeasure (mixedArrayReference I Z O) (mixedArrayImageDensity A s hA c w p) := by
  let : ∀ i j, IsProbabilityMeasure (affineCoefficientMeasure (c i j) (w i j)) :=
    fun i j => affineCoefficientMeasure_probability _ (hw i j)
  have hR : Measurable (fun x : J → ℝ => A.map (Int.cast : ℤ → ℝ) *ᵥ x) :=
    (matrixSupCLM _).continuous.measurable
  have hZ : Measurable (fun z : J → ℤ => A *ᵥ z) := measurable_of_countable _
  have hr : (Measure.pi (fun i => Measure.pi (fun j =>
        affineCoefficientMeasure (c i j) (w i j)))).map
      (fun x i => A.map (Int.cast : ℤ → ℝ) *ᵥ x i) =
      realDensityMeasure volume (fun x : I → O → ℝ =>
        ∏ i, integerMatrixRealDensity A s hA (affineProductProfile (c i) (w i)) (x i)) := by
    rw [Measure.pi_map_pi (fun _ => hR.aemeasurable)]
    simp_rw [integerMatrixRealDensity_affine_law A s hA _ _ (hw _)]
    exact realDensityMeasure_pi (fun _ => volume) _
      (fun i => integerMatrixRealDensity_integrable A s hA
        (affineProductProfile_integrable (c i) (w i) (hw i)))
      (fun i => integerMatrixRealDensity_nonneg A s hA
        (affineProductProfile_nonneg (c i) (w i) (hw i)))
  have hz : (Measure.pi (fun z => Measure.pi (fun j => (p z j).toMeasure))).map
      (fun x z => A *ᵥ x z) =
      realDensityMeasure Measure.count (fun x : Z → O → ℤ =>
        ∏ z, (integerMatrixImagePMF A (p z) (x z)).toReal) := by
    rw [Measure.pi_map_pi (fun _ => hZ.aemeasurable)]
    simp_rw [integerMatrixImagePMF_law, pmf_realDensity_count]
    rw [realDensityMeasure_pi _ _ (fun z => pmf_real_integrable (integerMatrixImagePMF A (p z)))
      (fun _ _ => ENNReal.toReal_nonneg), pi_count_measure]
    rfl
  change ((Measure.pi (fun i => Measure.pi (fun j => affineCoefficientMeasure (c i j) (w i j)))).prod
    (Measure.pi (fun z => Measure.pi (fun j => (p z j).toMeasure)))).map
      (Prod.map (fun x i => A.map (Int.cast : ℤ → ℝ) *ᵥ x i) (fun x z => A *ᵥ x z)) = _
  have hRa : Measurable (fun x : I → J → ℝ => fun i => A.map (Int.cast : ℤ → ℝ) *ᵥ x i) :=
    Measurable.of_eval (fun index => hR.comp (measurable_pi_apply index))
  have hZa : Measurable (fun x : Z → J → ℤ => fun z => A *ᵥ x z) :=
    Measurable.of_eval (fun index => hZ.comp (measurable_pi_apply index))
  rw [← Measure.map_prod_map _ _ hRa hZa, hr, hz]
  apply binaryDensity_measure
  · exact Finset.measurable_prod _ (fun i _ =>
      (integerMatrixRealDensity_measurable A s hA
        (affineProductProfile_contDiff (c i) (w i)).continuous.measurable).comp (measurable_pi_apply i))
  · exact measurable_of_countable _
  · intro x
    exact Finset.prod_nonneg (fun i _ => integerMatrixRealDensity_nonneg A s hA
      (affineProductProfile_nonneg (c i) (w i) (hw i)) _)

theorem mixedArrayImageDensity_probability (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (p : Z → J → PMF ℤ) :
    IsProbabilityMeasure (realDensityMeasure (mixedArrayReference I Z O)
      (mixedArrayImageDensity A s hA c w p)) := by
  let := mixedScalarArrayLaw_probability c w hw p
  rw [← mixedArrayImageDensity_law A s hA c w hw p]
  infer_instance

theorem mixedArrayImageDensity_mass (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (p : Z → J → PMF ℤ) :
    (∫ x, mixedArrayImageDensity A s hA c w p x ∂mixedArrayReference I Z O) = 1 := by
  let := mixedArrayImageDensity_probability A s hA c w hw p
  have h := realDensityMeasure_real_univ (mixedArrayReference I Z O)
    (mixedArrayImageDensity A s hA c w p) (mixedArrayImageDensity_integrable A s hA c w hw p)
    (mixedArrayImageDensity_nonneg A s hA c w hw p)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using h.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {I Q : Type*} [Fintype I] [Fintype Q] {Y : I → Type*} {X : Q → Type*}
variable [∀ i, MeasurableSpace (Y i)] [∀ q, Countable (X q)]
variable [∀ q, MeasurableSpace (X q)] [∀ q, MeasurableSingletonClass (X q)]

noncomputable def jointMixedCoefficientDensity (g : ∀ i, Y i → ℝ) (p : ∀ q, PMF (X q))
    (v : (∀ i, Y i) × (∀ q, X q)) : ℝ :=
  (∏ i, g i (v.1 i)) * (dependentProductPMF p v.2).toReal

omit [∀ i, MeasurableSpace (Y i)] in
theorem jointMixedCoefficientDensity_expand (g : ∀ i, Y i → ℝ) (p : ∀ q, PMF (X q))
    (v : (∀ i, Y i) × (∀ q, X q)) :
    jointMixedCoefficientDensity g p v = (∏ i, g i (v.1 i)) * ∏ q, (p q (v.2 q)).toReal := by
  simp only [jointMixedCoefficientDensity, dependentProductPMF_apply, ENNReal.toReal_prod]

theorem jointMixedCoefficientDensity_measurable (g : ∀ i, Y i → ℝ)
    (p : ∀ q, PMF (X q)) (hg : ∀ i, Measurable (g i)) :
    Measurable (jointMixedCoefficientDensity g p) := by
  exact (Finset.measurable_prod _ (fun i _ =>
    (hg i).comp ((measurable_pi_apply i).comp measurable_fst))).mul
      ((measurable_of_countable (fun x => (dependentProductPMF p x).toReal)).comp measurable_snd)

omit [∀ i, MeasurableSpace (Y i)] in
theorem jointMixedCoefficientDensity_nonneg (g : ∀ i, Y i → ℝ)
    (p : ∀ q, PMF (X q)) (hg : ∀ i y, 0 ≤ g i y) (v : (∀ i, Y i) × (∀ q, X q)) :
    0 ≤ jointMixedCoefficientDensity g p v :=
  mul_nonneg (Finset.prod_nonneg (fun i _ => hg i _)) ENNReal.toReal_nonneg

theorem jointMixedCoefficientDensity_integrable (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (g : ∀ i, Y i → ℝ) (p : ∀ q, PMF (X q)) (hg : ∀ i, Integrable (g i) (ν i)) :
    Integrable (jointMixedCoefficientDensity g p) ((Measure.pi ν).prod Measure.count) :=
  (Integrable.fintype_prod_dep hg).mul_prod (pmf_real_integrable (dependentProductPMF p))

theorem jointMixedCoefficientDensity_law (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (g : ∀ i, Y i → ℝ) (p : ∀ q, PMF (X q))
    (hgm : ∀ i, Measurable (g i)) (hgi : ∀ i, Integrable (g i) (ν i))
    (hg0 : ∀ i y, 0 ≤ g i y) :
    (Measure.pi (fun i => realDensityMeasure (ν i) (g i))).prod
      (Measure.pi (fun q => (p q).toMeasure)) =
        realDensityMeasure ((Measure.pi ν).prod Measure.count) (jointMixedCoefficientDensity g p) := by
  have hp : Measure.pi (fun q => (p q).toMeasure) = (dependentProductPMF p).toMeasure := by
    exact (Measure.toPMF_toMeasure _).symm
  rw [realDensityMeasure_pi ν g hgi hg0, hp, pmf_realDensity_count]
  exact binaryDensity_measure _ _ _ _
    (Finset.measurable_prod _ (fun i _ => (hgm i).comp (measurable_pi_apply i)))
    (measurable_of_countable _) (fun y => Finset.prod_nonneg (fun i _ => hg0 i (y i)))

omit [∀ i, MeasurableSpace (Y i)] in
theorem jointMixedCoefficientDensity_scaled (g : ∀ i, Y i → ℝ) (p : ∀ q, PMF (X q))
    (S : Q → ℝ) (v : (∀ i, Y i) × (∀ q, X q)) :
    (∏ q, S q) * jointMixedCoefficientDensity g p v =
      (∏ i, g i (v.1 i)) * ∏ q, S q*(p q (v.2 q)).toReal := by
  rw [jointMixedCoefficientDensity, mul_left_comm, dependentProductPMF_scaled]

theorem jointMixedCoefficientDensity_test_mean {Ω : Type*} [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (g : Ω → ∀ i, Y i → ℝ) (p : Ω → ∀ q, PMF (X q))
    (hgm : ∀ ω i, Measurable (g ω i)) (hgi : ∀ ω i, Integrable (g ω i) (ν i))
    (hg0 : ∀ ω i y, 0 ≤ g ω i y)
    (φ : (∀ i, Y i) × (∀ q, X q) → ℂ) (hφ : Measurable φ)
    {B : ℝ} (hbound : ∀ v, ‖φ v‖ ≤ B) :
    outer.complexMean (fun ω => ∫ v, φ v ∂
      (Measure.pi (fun i => realDensityMeasure (ν i) (g ω i))).prod
        (Measure.pi (fun q => (p ω q).toMeasure))) =
      ∫ v, (outer.mean (fun ω => jointMixedCoefficientDensity (g ω) (p ω) v) : ℂ) * φ v
        ∂(Measure.pi ν).prod Measure.count := by
  simp_rw [jointMixedCoefficientDensity_law ν _ _ (hgm _) (hgi _) (hg0 _),
    realDensityMeasure_integral_complex _ _ (jointMixedCoefficientDensity_measurable _ _ (hgm _))
      (jointMixedCoefficientDensity_nonneg _ _ (hg0 _))]
  have hi (ω) : Integrable (fun v => (jointMixedCoefficientDensity (g ω) (p ω) v : ℂ) * φ v)
      ((Measure.pi ν).prod Measure.count) :=
    (jointMixedCoefficientDensity_integrable ν _ _ (hgi ω)).ofReal.mul_bdd
      hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  rw [← outer.integral_complexMean _ _ hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => outer.complexMean_ofReal_mul _ (φ v))

theorem mixedArrayImageDensity_eq_jointMixed {J O : Type*}
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (A : Matrix O J ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (c w : I → J → ℝ) (p : Q → J → PMF ℤ)
    (v : (I → O → ℝ) × (Q → O → ℤ)) :
    mixedArrayImageDensity A s hA c w p v =
      jointMixedCoefficientDensity
        (fun i => integerMatrixRealDensity A s hA (affineProductProfile (c i) (w i)))
        (fun q => integerMatrixImagePMF A (p q)) v := by
  rw [jointMixedCoefficientDensity_expand]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem coefficientPMF_smooth_eq {J : Type*} [Fintype J]
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → smoothProductProfile J x = 0)
    (hZ : 0 < coefficientWeightSum (smoothProductProfile J) S) :
    coefficientPMF (smoothProductProfile J) (fun x => (smoothProductProfile_range J x).1)
      S hS hs hZ = smoothProductPMF S hS := rfl

theorem coefficientImagePMF_smooth_eq {O J : Type*} [Fintype J]
    (A : Matrix O J ℤ) (S : J → ℝ) (hS : ∀ j, 0 < S j) {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → smoothProductProfile J x = 0)
    (hZ : 0 < coefficientWeightSum (smoothProductProfile J) S) :
    coefficientImagePMF A (smoothProductProfile J) (fun x => (smoothProductProfile_range J x).1)
      S hS hs hZ = smoothMatrixImagePMF A S hS := rfl

theorem integerMatrixImagePMF_smooth_eq {O J : Type*} [Fintype J]
    (A : Matrix O J ℤ) (S : J → ℝ) (hS : ∀ j, 0 < S j) :
    integerMatrixImagePMF A (fun j => smoothCoefficientPMF (S j) (hS j)) =
      smoothMatrixImagePMF A S hS := by
  unfold integerMatrixImagePMF smoothMatrixImagePMF
  congr 1
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [independentProductPMF_toReal, smoothProductPMF_apply]

theorem coefficientImagePMF_affine_eq {O J : Type*} [Fintype J]
    (A : Matrix O J ℤ) (c w S : J → ℝ) (hw : ∀ j, 0 < w j) (hS : ∀ j, 0 < S j)
    {R : ℝ} (hs : ∀ x, R < ‖x‖ → affineProductProfile c w x = 0)
    (hZ : 0 < coefficientWeightSum (affineProductProfile c w) S) :
    coefficientImagePMF A (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
      S hS hs hZ = integerMatrixImagePMF A (fun j =>
        shiftedSmoothCoefficientPMF (c j * S j) (w j * S j) (mul_pos (hw j) (hS j))
          (affineProfile_coordinate_sum_pos c w S hw hS hZ j)) := by
  unfold coefficientImagePMF integerMatrixImagePMF
  congr 1
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [affineCoefficientPMF_apply c w S hw hS hs hZ, independentProductPMF_toReal]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical Matrix

theorem pmf_map_injective_comp_apply {X Y Z : Type*} (p : PMF X)
    (f : X → Y) (g : Y → Z) (hg : Function.Injective g) (y : Y) :
    p.map (g ∘ f) (g y) = p.map f y := by
  simp only [PMF.map_apply, Function.comp_apply, hg.eq_iff]

theorem integerMatrixImagePMF_reindex_rows {O O' K : Type*} [Fintype K]
    (e : O' ≃ O) (A : Matrix O K ℤ) (p : K → PMF ℤ) (z : O → ℤ) :
    integerMatrixImagePMF (A.submatrix e id) p (z ∘ e) = integerMatrixImagePMF A p z := by
  exact pmf_map_injective_comp_apply (independentProductPMF p) (fun c => A *ᵥ c)
    (fun v => v ∘ e) (fun _ _ h => funext (fun i => by
      obtain ⟨i, rfl⟩ := e.surjective i
      exact congrFun h i)) z

namespace VectorPolynomial
variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O O' B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)] [∀ j, Fintype (B j)]

theorem coefficientDeckJetDensity_reindex_rows (e : ∀ j, O' j ≃ O j)
    (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (d : ℕ) [NeZero d] (r : ∀ j, O j → B j → ZMod d) :
    coefficientDeckJetDensity root A (fun j => rows j ∘ e j) d (fun j t => r j (e j t)) =
      coefficientDeckJetDensity root A rows d r := by
  let E : (∀ j, O j → B j → ZMod d) ≃ (∀ j, O' j → B j → ZMod d) :=
    Equiv.piCongrRight (fun j => (Equiv.piCongrLeft (fun _ : O j => B j → ZMod d) (e j)).symm)
  have hc : Fintype.card (∀ j, O' j → B j → ZMod d) =
      Fintype.card (∀ j, O j → B j → ZMod d) := Fintype.card_congr E.symm
  unfold coefficientDeckJetDensity
  rw [hc]
  congr 2
  exact pmf_map_injective_comp_apply _ (coefficientDeckJetMap root A rows d) E E.injective r

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical Matrix

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O I : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (I j)]
variable [∀ j, DecidableEq (O j)]
variable {n : Fin m → ℕ} (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)

noncomputable def canonicalCoefficientJetImageDensity
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (x : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : ℝ :=
  ∏ j, mixedArrayImageDensity (I := I j) (Z := Fin (n j)) (O := O j)
    (J := BoundedCoefficientExponent K (j.val + 1))
    (boundedCoefficientJetMatrix root A (j.val + 1) (rows j))
    (pivot j) (hpivot j) (c j) (w j) (p j) (x j)

theorem canonicalCoefficientJetImageDensity_measurable
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ) :
    Measurable (canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p) :=
  Finset.measurable_prod _ (fun j _ => (mixedArrayImageDensity_measurable _
    (pivot j) (hpivot j) (c j) (w j) (p j)).comp (measurable_pi_apply j))

theorem canonicalCoefficientJetImageDensity_nonneg
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (hw : ∀ j i e, 0 < w j i e)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ) (x) :
    0 ≤ canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p x :=
  Finset.prod_nonneg (fun j _ => mixedArrayImageDensity_nonneg _
    (pivot j) (hpivot j) (c j) (w j) (hw j) (p j) (x j))

theorem canonicalCoefficientJetImageDensity_integrable
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (hw : ∀ j i e, 0 < w j i e)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ) :
    Integrable (canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p)
      (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))) :=
  Integrable.fintype_prod_dep (fun j => mixedArrayImageDensity_integrable _
    (pivot j) (hpivot j) (c j) (w j) (hw j) (p j))

theorem canonicalCoefficientJetImageDensity_law
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (hw : ∀ j i e, 0 < w j i e)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ) :
    (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).map
      (canonicalCoefficientJetArrays root A rows) =
    realDensityMeasure (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j)))
      (canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p) := by
  let : ∀ j, IsProbabilityMeasure (mixedScalarArrayLaw (c j) (w j) (p j)) :=
    fun j => mixedScalarArrayLaw_probability _ _ (hw j) _
  unfold canonicalCoefficientJetArrays
  rw [Measure.pi_map_pi (fun j => (mixedArrayIntegerImage_measurable
    (boundedCoefficientJetMatrix root A (j.val + 1) (rows j))).aemeasurable)]
  simp_rw [mixedArrayImageDensity_law _ (pivot _) (hpivot _) _ _ (hw _) _]
  exact realDensityMeasure_pi _ _
    (fun j => mixedArrayImageDensity_integrable _ (pivot j) (hpivot j) (c j) (w j) (hw j) (p j))
    (fun j => mixedArrayImageDensity_nonneg _ (pivot j) (hpivot j) (c j) (w j) (hw j) (p j))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {K : Type*} [Fintype K] {m : ℕ}
variable {I O : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (O j)]
variable [∀ j, DecidableEq (O j)] {n : Fin m → ℕ}
variable (A : ∀ j, Matrix (O j) (BoundedCoefficientExponent K (j.val + 1)) ℤ)
variable (s : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hA : ∀ j, ((A j).submatrix id (s j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

noncomputable def coefficientJetDensityFactor :
    ∀ a : LayerSamplerAxis I n, CoefficientJetAxisRow O a → ℝ
  | ⟨j, .inl i⟩ => integerMatrixRealDensity (A j) (s j) (hA j) (affineProductProfile (c j i) (w j i))
  | ⟨j, .inr i⟩ => fun z => (integerMatrixImagePMF (A j) (p j i) z).toReal

theorem canonicalCoefficientJetImageDensity_axis_product
    {α : Type*} [DecidableEq α] (root : K → ℤ) (dirs : Matrix α K ℤ)
    (rows : ∀ j, O j → Finset α)
    (hp : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    canonicalCoefficientJetImageDensity root dirs rows s hp c w p z =
      ∏ a, coefficientJetDensityFactor
        (fun j => boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)) s hp c w p a
          (coefficientJetAxisEquiv O I n z a) := by
  simp only [canonicalCoefficientJetImageDensity, Fintype.prod_sigma, Fintype.prod_sum_type,
    coefficientJetDensityFactor, coefficientJetAxisEquiv_real, coefficientJetAxisEquiv_integer]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NormalizedIntegerBoxZeroCube
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def integerBoxCubeProductEquiv {I : Type*} [Fintype I] [DecidableEq I] (N : I → ℕ) (q : ℕ) :
    SupportedCube q (integerBox N : Set (I → ℤ)) ≃
      (∀ i, SupportedCube q (Set.Ico (0 : ℤ) (N i : ℤ))) where
  toFun c i := ⟨(fun j => c.val.1 j i, c.val.2 i), by
    intro ω
    have h := (mem_integerBox N _).mp (c.property ω) i
    simpa only [Set.mem_Ico, Pi.add_apply, cubeShift, Finset.sum_apply, ite_apply, Pi.zero_apply] using h⟩
  invFun c := ⟨(fun j i => (c i).val.1 j, fun i => (c i).val.2), by
    intro ω
    apply (mem_integerBox N _).mpr
    intro i
    have h := (c i).property ω
    simpa only [Set.mem_Ico, Pi.add_apply, cubeShift, Finset.sum_apply, ite_apply, Pi.zero_apply] using h⟩
  left_inv c := by apply Subtype.ext; rfl
  right_inv c := by funext i; apply Subtype.ext; rfl

theorem integerBoxCubeCount_eq_product {I : Type*} [Fintype I] [DecidableEq I] (N : I → ℕ) (q : ℕ) :
    integerBoxCubeCount N q = ∏ i, Nat.card (SupportedCube q (Set.Ico (0 : ℤ) (N i : ℤ))) := by
  classical
  rw [integerBoxCubeCount, Nat.card_congr (integerBoxCubeProductEquiv N q)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

theorem integerScalarCubeWeights_supported_complexMean (q L : ℕ) (hL : 0 < L)
    (f : ((Fin q → ℤ) × ℤ) → ℂ) :
    (integerScalarCubeWeights (Fin q) L hL).complexMean
        (fun x => f (fun i => (x (some i) : ℤ), (x none : ℤ))) =
      𝔼 p : SupportedCube q (Set.Ico (0 : ℤ) (L : ℤ)), f p.val := by
  apply Complex.ext
  · simpa only [FiniteProbabilityWeights.complexMean_re, expect_re] using
      integerScalarCubeWeights_supported_mean q L hL (fun p => (f p).re)
  · have h := integerScalarCubeWeights_supported_mean q L hL (fun p => (f p).im)
    simpa only [FiniteProbabilityWeights.complexMean, FiniteProbabilityWeights.mean,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, expect_im] using h

theorem FiniteProbabilityWeights.pi_uniform_complexMean
    {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (f : (∀ i, A i) → ℂ) :
    (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (A i))).complexMean f =
      𝔼 x, f x := by
  change (∑ x : ∀ i, A i, ((∏ i, (Fintype.card (A i) : ℝ)⁻¹ : ℝ) : ℂ) * f x) = _
  have hcard : (∏ i, (Fintype.card (A i) : ℝ)⁻¹) =
      (Fintype.card (∀ i, A i) : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    simp only [Fintype.card_pi, Nat.cast_prod]
  rw [hcard]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact mul_comm _ _

theorem integerScalarCubeProduct_complexMean {I : Type*} [Fintype I] [DecidableEq I] (N : I → ℕ)
    (hN : ∀ i, 0 < N i) (q : ℕ)
    (f : ((Fin q → I → ℤ) × (I → ℤ)) → ℂ) :
    (FiniteProbabilityWeights.pi (fun i => integerScalarCubeWeights (Fin q) (N i) (hN i))).complexMean
      (fun c => f (fun j i => (c i (some j) : ℤ), fun i => (c i none : ℤ))) =
      𝔼 c : SupportedCube q (integerBox N : Set (I → ℤ)), f c.val := by
  let : ∀ i, Nonempty (SupportedCube q (Set.Ico (0 : ℤ) (N i : ℤ))) := fun i =>
    ⟨⟨(0, 0), by
      intro ω
      simpa [cubeShift] using (show (0 : ℤ) < N i by exact_mod_cast hN i)⟩⟩
  let law := fun i => FiniteProbabilityWeights.uniform
    (SupportedCube q (Set.Ico (0 : ℤ) (N i : ℤ)))
  have hcoordinate (i : I) (g : ((Fin q → ℤ) × ℤ) → ℂ) :
      (integerScalarCubeWeights (Fin q) (N i) (hN i)).complexMean
        (fun c => g (fun j => (c (some j) : ℤ), (c none : ℤ))) =
      (law i).complexMean (fun c => g c.val) := by
    rw [FiniteProbabilityWeights.uniform_complexMean]
    exact integerScalarCubeWeights_supported_complexMean q (N i) (hN i) g
  calc
    _ = (FiniteProbabilityWeights.pi law).complexMean
        (fun c => f (fun j i => (c i).val.1 j, fun i => (c i).val.2)) :=
      FiniteProbabilityWeights.complexMean_pi_transport_fintype
        (fun i => integerScalarCubeWeights (Fin q) (N i) (hN i)) law
        (fun _ c => (fun j => (c (some j) : ℤ), (c none : ℤ)))
        (fun _ c => c.val) hcoordinate
        (fun c => f (fun j i => (c i).1 j, fun i => (c i).2))
    _ = 𝔼 c : (∀ i, SupportedCube q (Set.Ico (0 : ℤ) (N i : ℤ))),
        f (fun j i => (c i).val.1 j, fun i => (c i).val.2) :=
      FiniteProbabilityWeights.pi_uniform_complexMean _
    _ = (𝔼 c : SupportedCube q (integerBox N : Set (I → ℤ)), f c.val) := by
      exact (Fintype.expect_equiv (integerBoxCubeProductEquiv N q)
        (fun c => f c.val)
        (fun c => f (fun j i => (c i).val.1 j, fun i => (c i).val.2))
        (fun _ => rfl)).symm

theorem normalizedSupportedCubeSum_eq_scalarProduct {I : Type*} [Fintype I] [DecidableEq I] (N : I → ℕ)
    (hN : ∀ i, 0 < N i) (q : ℕ) (F : (Fin q → Bool) → (I → ℤ) → ℂ) :
    normalizedSupportedCubeSum q (integerBox N) F =
      (FiniteProbabilityWeights.pi (fun i => integerScalarCubeWeights (Fin q) (N i) (hN i))).complexMean
        (fun c => mixedCubeProduct F (fun j i => (c i (some j) : ℤ)) (fun i => (c i none : ℤ))) := by
  rw [integerScalarCubeProduct_complexMean N hN q (fun c => mixedCubeProduct F c.1 c.2)]
  simp only [normalizedSupportedCubeSum, supportedCubeSum,
    Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerScalarCubeWeights_zero_product_complexMean
    {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (f : (X → ℤ) → ℂ) :
    (FiniteProbabilityWeights.pi
      (fun i => integerScalarCubeWeights Empty (N i) (hN i))).complexMean
        (fun z => f (fun i => (z i none : ℤ))) =
      𝔼 u ∈ integerBox N, f u := by
  let : ∀ i, Nonempty (Finset.Ico (0 : ℤ) (N i : ℤ)) := fun i =>
    ⟨⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hN i⟩⟩⟩
  calc
    _ = (FiniteProbabilityWeights.pi
        (fun i => intervalUniformWeights 0 (N i : ℤ)
          (by exact_mod_cast hN i))).complexMean
            (fun z => f (fun i => (z i : ℤ))) :=
      FiniteProbabilityWeights.complexMean_pi_transport_fintype
        (fun i => integerScalarCubeWeights Empty (N i) (hN i))
        (fun i => intervalUniformWeights 0 (N i : ℤ) (by exact_mod_cast hN i))
        (fun _ z => (z none : ℤ)) (fun _ z => (z : ℤ))
        (fun i g => integerScalarCubeWeights_zero_complexMean Empty (N i) (hN i) g) f
    _ = 𝔼 z : (∀ i, Finset.Ico (0 : ℤ) (N i : ℤ)),
        f (fun i => (z i : ℤ)) := by
      exact FiniteProbabilityWeights.pi_uniform_complexMean _
    _ = 𝔼 z : integerBox N, f z.val :=
      Fintype.expect_equiv (finiteBoxPointsEquiv (fun i => Finset.Ico (0 : ℤ) (N i : ℤ)))
        _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_coe, Finset.sum_coe_sort]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialAffineLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {J V : Type*} [Fintype J]
variable (P : Finset J) (j₀ : J) (h K L s : ℕ)
variable (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (ρ γ ε : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
variable (hgap : L^h < K → (principalSamplingGapRatio γ*L)^h ≤ K)
variable (hεL : 8*(probabilityProfileLipschitz : ℝ) ≤ ε*L)
variable (ha : L^h < K) (henormous : L^(s+1) < K)
variable (hconst : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ*K)
variable (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
variable (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (L : ℝ)^h)

local notation "centers" => coefficientProfileCenter P γ
local notation "widths" => coefficientProfileWidth P j₀ ρ γ ε
local notation "scales" => fun j => (K : ℝ)/monomialScale T (e j)
local notation "laws" => integerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
  ρ γ ε hρ hγ hε hgap hεL

include hh hL hT hTL he hγ hε hgap hεL ha henormous hconst he₀ hprincipal in
omit [Fintype J] in
theorem integerPolynomialProfile_width_large (j : J) :
    8*(probabilityProfileLipschitz : ℝ) ≤ widths j * ((K : ℝ)/monomialScale T (e j)) := by
  classical
  by_cases hj : j = j₀
  · subst j
    simpa only [coefficientProfileWidth, ↓reduceIte, he₀, monomialScale_zero, div_one] using hconst
  · by_cases hp : j ∈ P
    · simpa only [coefficientProfileWidth, hj, hp, ↓reduceIte, hprincipal j hp] using
        integerAxisPrincipal_width hh hL hγ (hgap ha)
    · simp only [coefficientProfileWidth, hj, hp, ↓reduceIte]
      calc
        _ ≤ (ε/monomialScale T (e j))*(K : ℝ) :=
          integerAxisTail_width T hT hL hTL hε hεL (e j) (he j) henormous
        _ = _ := by ring

include ha henormous hj₀ he₀ hprincipal in
omit [Fintype J] in
theorem integerPolynomialCoordinatePMF_normalized
    (hwidth : ∀ j, 8*(probabilityProfileLipschitz : ℝ) ≤ widths j * ((K : ℝ)/monomialScale T (e j)))
    (j : J) :
    laws j = normalizedIntegerPMF ((K : ℝ)/monomialScale T (e j)) (centers j) (widths j)
      (div_pos (by exact_mod_cast hK) (monomialScale_pos T hT (e j)))
      (coefficientProfileWidth_pos P j₀ hρ hγ hε j) (hwidth j) := by
  classical
  by_cases hj : j = j₀
  · subst j
    have hc : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ*K := by
      simpa only [coefficientProfileWidth, ↓reduceIte, he₀, monomialScale_zero, div_one] using hwidth j₀
    simp only [integerPolynomialCoordinatePMF, ↓reduceIte, coefficientProfileCenter, hj₀,
      coefficientProfileWidth, he₀, monomialScale_zero, div_one]
    exact constantIntegerPMF_large _ _ _ _ hc
  · by_cases hp : j ∈ P
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte,
        integerAxisPrincipalPMF, ha, ↓reduceDIte, coefficientProfileCenter,
        coefficientProfileWidth, hprincipal j hp, principalIntegerPMF]
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte, integerAxisTailPMF,
        henormous, ↓reduceDIte, coefficientProfileCenter, coefficientProfileWidth]
      unfold normalizedIntegerPMF
      have hw : (ε/monomialScale T (e j))*(K : ℝ) = ε*((K : ℝ)/monomialScale T (e j)) := by ring
      simp only [zero_mul, hw]

include ha henormous hj₀ he₀ hprincipal in
theorem integerPolynomial_affinePMF
    (hwidth : ∀ j, 8*(probabilityProfileLipschitz : ℝ) ≤ widths j * ((K : ℝ)/monomialScale T (e j)))
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → affineProductProfile centers widths x = 0)
    (hZ : 0 < coefficientWeightSum (affineProductProfile centers widths) scales) :
    independentProductPMF laws =
      coefficientPMF (affineProductProfile centers widths)
        (affineProductProfile_nonneg centers widths (coefficientProfileWidth_pos P j₀ hρ hγ hε))
        scales (fun j => div_pos (by exact_mod_cast hK) (monomialScale_pos T hT (e j))) hsupport hZ := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [independentProductPMF_toReal, affineCoefficientPMF_apply centers widths scales
    (coefficientProfileWidth_pos P j₀ hρ hγ hε)
    (fun j => div_pos (by exact_mod_cast hK) (monomialScale_pos T hT (e j))) hsupport hZ]
  apply Finset.prod_congr rfl
  intro j _
  rw [integerPolynomialCoordinatePMF_normalized P j₀ h K L s hh hK hL T hT hTL e he
    ρ γ ε hρ hγ hε hgap hεL ha henormous hj₀ he₀ hprincipal hwidth j]
  rfl

include ha henormous hj₀ he₀ hprincipal in
theorem integerPolynomial_affineMeasure
    (hwidth : ∀ j, 8*(probabilityProfileLipschitz : ℝ) ≤ widths j * ((K : ℝ)/monomialScale T (e j)))
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → affineProductProfile centers widths x = 0)
    (hZ : 0 < coefficientWeightSum (affineProductProfile centers widths) scales) :
    Measure.pi (fun j => (laws j).toMeasure) =
      (coefficientPMF (affineProductProfile centers widths)
        (affineProductProfile_nonneg centers widths (coefficientProfileWidth_pos P j₀ hρ hγ hε))
        scales (fun j => div_pos (by exact_mod_cast hK) (monomialScale_pos T hT (e j))) hsupport hZ).toMeasure := by
  rw [← integerPolynomial_affinePMF P j₀ h K L s hh hK hL T hT hTL e he
    ρ γ ε hρ hγ hε hgap hεL ha henormous hj₀ he₀ hprincipal hwidth hsupport hZ]
  exact (Measure.toPMF_toMeasure _).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ContainedProgressionCubeLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace FiniteProbabilityWeights

theorem complexMean_pi_sum {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X : I ⊕ J → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (f : (∀ i, X i) → ℂ) :
    (pi p).complexMean f =
      (pi (fun i => p (.inl i))).complexMean (fun a =>
        (pi (fun j => p (.inr j))).complexMean (fun b => f (Sum.rec a b))) := by
  classical
  change (∑ x, ((∏ i, (p i).weight (x i) : ℝ) : ℂ) * f x) = _
  calc
    _ = ∑ ab : (∀ i, X (.inl i)) × (∀ j, X (.inr j)),
        ((∏ i, (p i).weight (Sum.rec ab.1 ab.2 i) : ℝ) : ℂ) *
          f (Sum.rec ab.1 ab.2) := by
      apply Fintype.sum_equiv (Equiv.sumPiEquivProdPi X)
      intro x
      have he : (fun i => Sum.rec (fun j => x (.inl j)) (fun j => x (.inr j)) i) = x := by
        funext i
        cases i <;> rfl
      change ((∏ i, (p i).weight (x i) : ℝ) : ℂ) * f x =
        ((∏ i, (p i).weight (Sum.rec (fun j => x (.inl j)) (fun j => x (.inr j)) i) : ℝ) : ℂ) *
          f (fun i => Sum.rec (fun j => x (.inl j)) (fun j => x (.inr j)) i)
      simp only [he]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.prod_sum_type,
        Complex.ofReal_mul, complexMean, pi, Finset.mul_sum, mul_assoc]

theorem complexMean_commute {I J : Type*} [Fintype I] [Fintype J]
    (p : FiniteProbabilityWeights I) (q : FiniteProbabilityWeights J) (f : I → J → ℂ) :
    p.complexMean (fun i => q.complexMean (f i)) =
      q.complexMean (fun j => p.complexMean (fun i => f i j)) := by
  simp only [complexMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end FiniteProbabilityWeights

theorem integerBox_cube_mean_split {G P : Type*} [Fintype G] [Fintype P]
    [DecidableEq G] [DecidableEq P] (S : ℕ) (hS : 0 < S)
    (L : P → ℕ) (hL : ∀ j, 0 < L j) (q : ℕ)
    (f : ((Fin q → G ⊕ P → ℤ) × (G ⊕ P → ℤ)) → ℂ) :
    (𝔼 c : SupportedCube q (integerBox (Sum.elim (fun _ : G => S) L) : Set (G ⊕ P → ℤ)),
      f c.val) =
    (FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights (Fin q) S hS)).complexMean
      (fun x => (FiniteProbabilityWeights.pi (fun j => integerScalarCubeWeights (Fin q) (L j) (hL j))).complexMean
        (fun y => f (fun i => Sum.elim (fun g => (x g (some i) : ℤ)) (fun j => (y j (some i) : ℤ)),
          Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ))))) := by
  rw [← integerScalarCubeProduct_complexMean _ (Sum.rec (fun _ => hS) hL) q f,
    FiniteProbabilityWeights.complexMean_pi_sum]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  apply Prod.ext
  · funext i j
    cases j <;> rfl
  · funext i
    cases i <;> rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))

noncomputable def containedProgressionTupleMap (v : PrincipalIntegerTuples B h α H) :
    PrincipalIntegerTuples B h α L :=
  fun j => containedProgressionCubeMap α (L j) (H j) (step j) (c j) (hL j) (hsubset j) (v j)

omit [DecidableEq D] [∀ d, DecidableEq (B d)] in
theorem containedProgressionTupleMap_normalized [DecidableEq D] [∀ d, DecidableEq (B d)]
    (v : PrincipalIntegerTuples B h α H)
    (hv : ∀ j, IntegerScalarCube (H j) (fun i => (v j i : ℤ))) :
    principalTupleNormalized L (containedProgressionTupleMap B h L H step c hL hsubset v) =
      principalTupleFlatten B h α
        (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j) := by
  funext a
  simp only [principalTupleNormalized, principalTupleIntegers, containedProgressionTupleMap,
    containedProgressionCubeMap_value _ _ _ _ _ _ _ _ (hv _), principalTupleFlatten_apply,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero]

theorem containedProgressionTupleLaw_mean
    (p : FiniteProbabilityWeights (PrincipalIntegerTuples B h α H))
    (hp : ∀ v, p.weight v ≠ 0 → ∀ j, IntegerScalarCube (H j) (fun i => (v j i : ℤ)))
    (f : (JointBlockParameter B h α → ℝ) → ℝ) :
    (p.fiberLaw (containedProgressionTupleMap B h L H step c hL hsubset)).mean
        (fun v => f (principalTupleNormalized L v)) =
      p.mean (fun v => f (principalTupleFlatten B h α
        (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j))) := by
  rw [p.fiberLaw_mean]
  apply p.mean_congr_on_support
  intro v hv
  rw [containedProgressionTupleMap_normalized B h L H step c hL hsubset v (hp v hv)]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {K α : Type*} [Fintype K] [DecidableEq K] [Fintype α] [DecidableEq α]
variable (L H step : K → ℕ) (c : K → ℤ) (hL : ∀ k, 0 < L k) (hH : ∀ k, 0 < H k)
variable (hsubset : ∀ k, integerProgressionSupport (c k) (step k : ℤ) (H k) ⊆
  Finset.Ico (0 : ℤ) (L k : ℤ))

noncomputable def containedProgressionCubeLaw :
    FiniteProbabilityWeights (∀ k, IntegerScalarCubeBox α (L k)) :=
  (FiniteProbabilityWeights.pi (fun k => integerScalarCubeWeights α (H k) (hH k))).fiberLaw
    (fun y k => containedProgressionCubeMap α (L k) (H k) (step k) (c k) (hL k) (hsubset k) (y k))

theorem containedProgressionCubeLaw_complexMean
    (f : (K → Option α → ℤ) → ℂ) :
    (containedProgressionCubeLaw (α := α) L H step c hL hH hsubset).complexMean
        (fun y => f (fun k i => (y k i : ℤ))) =
      (FiniteProbabilityWeights.pi (fun k => integerScalarCubeWeights α (H k) (hH k))).complexMean
        (fun y => f (fun k i => (if i = none then c k else 0) + (step k : ℤ) * (y k i : ℤ))) := by
  rw [containedProgressionCubeLaw, FiniteProbabilityWeights.fiberLaw_complexMean]
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro y hy
  apply congrArg f
  funext k i
  have hpos := lt_of_le_of_ne ((FiniteProbabilityWeights.pi
    (fun k => integerScalarCubeWeights α (H k) (hH k))).nonneg y) hy.symm
  have hk := FiniteProbabilityWeights.pi_weight_pos_component
    (fun k => integerScalarCubeWeights α (H k) (hH k)) y hpos k
  have hc := (mem_integerScalarCubeSet (H k) (y k)).mp
    ((FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ (y k)).mp hk).1
  exact containedProgressionCubeMap_value α (L k) (H k) (step k) (c k) (hL k) (hsubset k) (y k) hc i

theorem containedProgressionCubeLaw_sum
    {G P : Type*} [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    (L H step : G ⊕ P → ℕ) (c : G ⊕ P → ℤ)
    (hL : ∀ k, 0 < L k) (hH : ∀ k, 0 < H k)
    (hsubset : ∀ k, integerProgressionSupport (c k) (step k : ℤ) (H k) ⊆
      Finset.Ico (0 : ℤ) (L k : ℤ))
    (f : (∀ k, IntegerScalarCubeBox α (L k)) → ℂ) :
    (containedProgressionCubeLaw (α := α) L H step c hL hH hsubset).complexMean f =
      (containedProgressionCubeLaw (α := α) (fun g => L (.inl g)) (fun g => H (.inl g))
        (fun g => step (.inl g)) (fun g => c (.inl g))
        (fun g => hL (.inl g)) (fun g => hH (.inl g)) (fun g => hsubset (.inl g))).complexMean
      (fun x => (containedProgressionCubeLaw (α := α) (fun j => L (.inr j)) (fun j => H (.inr j))
        (fun j => step (.inr j)) (fun j => c (.inr j))
        (fun j => hL (.inr j)) (fun j => hH (.inr j)) (fun j => hsubset (.inr j))).complexMean
        (fun y => f (Sum.rec x y))) := by
  simp only [containedProgressionCubeLaw, FiniteProbabilityWeights.fiberLaw_complexMean]
  rw [FiniteProbabilityWeights.complexMean_pi_sum]
  congr 1
  funext x
  congr 1
  funext y
  apply congrArg f
  funext k
  cases k <;> rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientReindex
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {I J O : Type*} [Fintype I] [Fintype J]

theorem affineProductProfile_reindex (e : I ≃ J) (c w x : J → ℝ) :
    affineProductProfile (c ∘ e) (w ∘ e) (x ∘ e) = affineProductProfile c w x :=
  Equiv.prod_comp e (fun j => affineProbabilityProfile (c j) (w j) (x j))

theorem affineCoefficientWeight_reindex (e : I ≃ J) (c w S : J → ℝ) (z : J → ℤ) :
    coefficientWeight (affineProductProfile (c ∘ e) (w ∘ e)) (S ∘ e) (z ∘ e) =
      coefficientWeight (affineProductProfile c w) S z :=
  affineProductProfile_reindex e c w (fun j => (z j : ℝ)/S j)

theorem affineCoefficientWeightSum_reindex (e : I ≃ J) (c w S : J → ℝ) :
    coefficientWeightSum (affineProductProfile (c ∘ e) (w ∘ e)) (S ∘ e) =
      coefficientWeightSum (affineProductProfile c w) S := by
  let E : (J → ℤ) ≃ (I → ℤ) := Equiv.arrowCongr e.symm (Equiv.refl ℤ)
  calc
    _ = ∑' z : J → ℤ,
        coefficientWeight (affineProductProfile (c ∘ e) (w ∘ e)) (S ∘ e) (z ∘ e) :=
      (E.tsum_eq _).symm
    _ = _ := tsum_congr (fun z => affineCoefficientWeight_reindex e c w S z)

theorem coefficientPMF_affine_reindex (e : I ≃ J) (c w S : J → ℝ)
    (hw : ∀ j, 0 < w j) (hS : ∀ j, 0 < S j) {R : ℝ} (hR : 0 ≤ R)
    (hcw : ∀ j, |c j|+w j ≤ R) (hZ : 0 < coefficientWeightSum (affineProductProfile c w) S) :
    (coefficientPMF (affineProductProfile (c ∘ e) (w ∘ e))
      (affineProductProfile_nonneg _ _ (fun i => hw (e i))) (S ∘ e) (fun i => hS (e i))
      (affineProductProfile_zero_outside _ _ (fun i => hw (e i)) hR (fun i => hcw (e i)))
      (by rw [affineCoefficientWeightSum_reindex]; exact hZ)).map (fun z => z ∘ e.symm) =
    coefficientPMF (affineProductProfile c w) (affineProductProfile_nonneg c w hw) S hS
      (affineProductProfile_zero_outside c w hw hR hcw) hZ := by
  let E : (I → ℤ) ≃ (J → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  change (coefficientPMF _ _ _ _ _ _).map E = _
  ext z
  rw [pmf_map_equiv_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change ((coefficientPMF _ _ _ _ _ _) (z ∘ e)).toReal = _
  rw [coefficientPMF_apply, coefficientPMF_apply,
    affineCoefficientWeight_reindex, affineCoefficientWeightSum_reindex]

theorem coefficientImagePMF_affine_reindex (A : Matrix O J ℤ) (e : I ≃ J) (c w S : J → ℝ)
    (hw : ∀ j, 0 < w j) (hS : ∀ j, 0 < S j) {R : ℝ} (hR : 0 ≤ R)
    (hcw : ∀ j, |c j|+w j ≤ R) (hZ : 0 < coefficientWeightSum (affineProductProfile c w) S) :
    coefficientImagePMF (A.submatrix id e) (affineProductProfile (c ∘ e) (w ∘ e))
      (affineProductProfile_nonneg _ _ (fun i => hw (e i))) (S ∘ e) (fun i => hS (e i))
      (affineProductProfile_zero_outside _ _ (fun i => hw (e i)) hR (fun i => hcw (e i)))
      (by rw [affineCoefficientWeightSum_reindex]; exact hZ) =
    coefficientImagePMF A (affineProductProfile c w) (affineProductProfile_nonneg c w hw) S hS
      (affineProductProfile_zero_outside c w hw hR hcw) hZ := by
  unfold coefficientImagePMF
  rw [← coefficientPMF_affine_reindex e c w S hw hS hR hcw hZ, PMF.map_comp]
  congr 1
  funext z
  exact Matrix.submatrix_mulVec_equiv A z id e

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeMarkedKernelFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest
open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ L Q : Type*} [LieRing L] [LieAlgebra ℚ L] [Group Q] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem observable_freeze_marked_kernel_factors
    (T : D.Niltest w) (π : D.RealGroup →* Q) (ρ : Q → D.RealGroup)
    (hρ : Function.RightInverse ρ π)
    (a b r : D.RealGroup) (aF rF : Q)
    (kE kR : D.RealGroup) (hkE : π kE = 1) (hkR : π kR = 1)
    (hcoset : (QuotientGroup.mk ((ρ rF)⁻¹ * r) : D.Space) = QuotientGroup.mk kR) :
    π (kE * ρ aF) = aF ∧ π (ρ rF * kR) = rF ∧
      letI := rightMetricSpace
        (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      ‖T.observable (QuotientGroup.mk (a * b * r)) -
        T.observable (QuotientGroup.mk ((kE * ρ aF) * b * (ρ rF * kR)))‖ ≤
          (T.lipBound : ℝ) * dist (a * (ρ aF)⁻¹) kE := by
  let := rightMetricSpace
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have hright : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk (ρ rF * kR) := by
    have h := congrArg (fun x : D.Space => (ρ rF) • x) hcoset
    change QuotientGroup.mk (ρ rF * ((ρ rF)⁻¹ * r)) =
      (QuotientGroup.mk (ρ rF * kR) : D.Space) at h
    simpa only [mul_inv_cancel_left] using h
  refine ⟨by rw [map_mul, hkE, hρ, one_mul], by rw [map_mul, hkR, hρ, mul_one], ?_⟩
  have hfreeze := T.observable_freeze_factors a (kE * ρ aF) b r (ρ rF * kR) hright
  have hdist : dist a (kE * ρ aF) = dist (a * (ρ aF)⁻¹) kE := by
    rw [← dist_mul_right a (kE * ρ aF) (ρ aF)⁻¹, mul_inv_cancel_right]
  exact hfreeze.trans_eq (congrArg (fun z : ℝ => (T.lipBound : ℝ) * z) hdist)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeMarkedPolynomialFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module NilpotentLieBCHGroup
open scoped TensorProduct
variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)

theorem real_linear_section_rightInverse (φ : L →ₗ⁅ℚ⁆ M) (S : M →ₗ[ℚ] L)
    (hS : Function.RightInverse S φ) :
    Function.RightInverse (fun y : G.realification.Group =>
      (⟨S.baseChange ℝ y.coord⟩ : F.realification.Group))
      (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ) := by
  have hcomp : φ.toLinearMap.comp S = LinearMap.id := LinearMap.ext hS
  have hcompR := congrArg (fun f : M →ₗ[ℚ] M => f.baseChange ℝ) hcomp
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hcompR
  intro y
  apply NilpotentLieBCHGroup.ext
  exact DFunLike.congr_fun hcompR y.coord

variable (w : σ → ℕ)

noncomputable def frozenMarkedLeft (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (EF : (G.realification.adaptedPolynomialFiltration w).Group)
    (kE : F.realification.Group) :
    (F.realification.adaptedPolynomialFiltration w).Group :=
  F.realification.adaptedConstantGroupHom w kE *
    F.filteredRealPolynomialSection G w S hS EF

noncomputable def frozenMarkedRight (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (kR : F.realification.Group) :
    (F.realification.adaptedPolynomialFiltration w).Group :=
  F.filteredRealPolynomialSection G w S hS RF *
    F.realification.adaptedConstantGroupHom w kR

theorem frozenMarked_factors_mark
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (hsection : Function.RightInverse S φ)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (kE kR : F.realification.Group)
    (hkE : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kR = 1) :
    F.realPolynomialGroupMap G φ hφ w (F.frozenMarkedLeft G w S hS EF kE) = EF ∧
    F.realPolynomialGroupMap G φ hφ w (F.frozenMarkedRight G w S hS RF kR) = RF := by
  simp only [frozenMarkedLeft, frozenMarkedRight, map_mul,
    realPolynomialGroupMap_constant, hkE, hkR, map_one, one_mul, mul_one,
    realPolynomialGroupMap_filteredSection, hsection, and_self]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest
open NilpotentLieBCHGroup
open scoped TensorProduct NNReal
variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem observable_frozenMarked_polynomial_factors
    (T : D.Niltest w) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse S φ)
    (g E P R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (hfac : E * P * R = g)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (kE kR : D.RealGroup)
    (hkE : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kR = 1)
    (z : σ → ℝ)
    (hcoset : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w z
      ((D.filtration.filteredRealPolynomialSection G w S hS RF)⁻¹ * R)) : D.Space) =
        QuotientGroup.mk kR) :
    letI := rightMetricSpace
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    ‖T.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w z g)) -
      T.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w z
        (D.filtration.frozenMarkedLeft G w S hS EF kE * P *
          D.filtration.frozenMarkedRight G w S hS RF kR)))‖ ≤
      (T.lipBound : ℝ) * dist
        (D.filtration.adaptedPolynomialRealValueHom w z
          (E * (D.filtration.filteredRealPolynomialSection G w S hS EF)⁻¹)) kE := by
  let ρ := fun y : G.realification.Group =>
    (⟨S.baseChange ℝ y.coord⟩ : D.RealGroup)
  have he := D.filtration.filteredRealPolynomialSection_value G w S hS EF z
  have hr := D.filtration.filteredRealPolynomialSection_value G w S hS RF z
  have hc : (QuotientGroup.mk
      ((ρ (G.adaptedPolynomialRealValueHom w z RF))⁻¹ *
        D.filtration.adaptedPolynomialRealValueHom w z R) : D.Space) =
      QuotientGroup.mk kR := by
    simpa only [map_mul, map_inv, hr] using hcoset
  have hout := T.observable_freeze_marked_kernel_factors
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ) ρ
    (D.filtration.real_linear_section_rightInverse G φ S hsection)
    (D.filtration.adaptedPolynomialRealValueHom w z E)
    (D.filtration.adaptedPolynomialRealValueHom w z P)
    (D.filtration.adaptedPolynomialRealValueHom w z R)
    (G.adaptedPolynomialRealValueHom w z EF) (G.adaptedPolynomialRealValueHom w z RF)
    kE kR hkE hkR hc
  rw [← hfac]
  simpa only [NilpotentLieFiltration.frozenMarkedLeft,
    NilpotentLieFiltration.frozenMarkedRight, map_mul, map_inv,
    NilpotentLieFiltration.adaptedPolynomialRealValueHom_constant, he, hr] using hout.2.2

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FrozenMarkedLeftOrbitBound
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ η L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (w : σ → ℕ) (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)

noncomputable def frozenMarkedLeftOrbit
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group) :
    F.realification.PolynomialOrbit w :=
  (F.realification.polynomialOrbitCoordinates w).symm
    (F.frozenMarkedLeft G w S hS
      (G.realification.polynomialOrbitCoordinates w marked) center)

noncomputable def frozenMarkedRightOrbit
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group) :
    F.realification.PolynomialOrbit w :=
  (F.realification.polynomialOrbitCoordinates w).symm
    (F.frozenMarkedRight G w S hS
      (G.realification.polynomialOrbitCoordinates w marked) center)

theorem nativeFrozenMarkedOrbitCoordinates_realValue
    (g : F.realification.PolynomialOrbit w) (x : σ → ℝ) :
    F.adaptedPolynomialRealValueHom w x (F.realification.polynomialOrbitCoordinates w g) =
      F.realification.polynomialOrbitRealEval w x g := rfl

theorem nativeFrozenMarkedOrbitCoordinates_symm_realEval
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (x : σ → ℝ) :
    F.realification.polynomialOrbitRealEval w x
      ((F.realification.polynomialOrbitCoordinates w).symm g) =
      F.adaptedPolynomialRealValueHom w x g := rfl

theorem frozenMarkedLeftOrbit_realEval
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (x : σ → ℝ) :
    F.realification.polynomialOrbitRealEval w x
      (F.frozenMarkedLeftOrbit G w S hS marked center) =
      center * ⟨S.baseChange ℝ (G.realification.polynomialOrbitRealEval w x marked).coord⟩ := by
  rw [frozenMarkedLeftOrbit, F.nativeFrozenMarkedOrbitCoordinates_symm_realEval,
    frozenMarkedLeft, map_mul, F.adaptedPolynomialRealValueHom_constant,
    F.filteredRealPolynomialSection_value, G.nativeFrozenMarkedOrbitCoordinates_realValue]

theorem frozenMarkedRightOrbit_realEval
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (x : σ → ℝ) :
    F.realification.polynomialOrbitRealEval w x
      (F.frozenMarkedRightOrbit G w S hS marked center) =
      ⟨S.baseChange ℝ (G.realification.polynomialOrbitRealEval w x marked).coord⟩ * center := by
  rw [frozenMarkedRightOrbit, F.nativeFrozenMarkedOrbitCoordinates_symm_realEval,
    frozenMarkedRight, map_mul, F.adaptedPolynomialRealValueHom_constant,
    F.filteredRealPolynomialSection_value, G.nativeFrozenMarkedOrbitCoordinates_realValue]

theorem frozenMarkedLeftOrbit_realEval_eq_local
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (v : η → ℕ) (localMarked : (G.realification.adaptedPolynomialFiltration v).Group)
    (x : η → ℝ) (y : σ → ℝ)
    (hmarked : G.adaptedPolynomialRealValueHom v x localMarked =
      G.realification.polynomialOrbitRealEval w y marked) :
    F.realification.polynomialOrbitRealEval w y
      (F.frozenMarkedLeftOrbit G w S hS marked center) =
      F.adaptedPolynomialRealValueHom v x (F.frozenMarkedLeft G v S hS localMarked center) := by
  rw [F.frozenMarkedLeftOrbit_realEval, frozenMarkedLeft, map_mul,
    F.adaptedPolynomialRealValueHom_constant, F.filteredRealPolynomialSection_value, hmarked]

theorem frozenMarkedRightOrbit_realEval_eq_local
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (v : η → ℕ) (localMarked : (G.realification.adaptedPolynomialFiltration v).Group)
    (x : η → ℝ) (y : σ → ℝ)
    (hmarked : G.adaptedPolynomialRealValueHom v x localMarked =
      G.realification.polynomialOrbitRealEval w y marked) :
    F.realification.polynomialOrbitRealEval w y
      (F.frozenMarkedRightOrbit G w S hS marked center) =
      F.adaptedPolynomialRealValueHom v x (F.frozenMarkedRight G v S hS localMarked center) := by
  rw [F.frozenMarkedRightOrbit_realEval, frozenMarkedRight, map_mul,
    F.adaptedPolynomialRealValueHom_constant, F.filteredRealPolynomialSection_value, hmarked]

variable (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (hsection : Function.RightInverse S φ)

include hφ hsection

theorem frozenMarkedLeftOrbit_formal_mark
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (hcenter : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ center = 1) :
    map (realLieHomToRat (realificationLieHom φ)).toLinearMap
      (F.frozenMarkedLeftOrbit G w S hS marked center).log = marked.log := by
  have h := (F.frozenMarked_factors_mark G w φ hφ S hS hsection
    (G.realification.polynomialOrbitCoordinates w marked)
    (G.realification.polynomialOrbitCoordinates w marked) center center hcenter hcenter).1
  exact congrArg (fun q : (G.realification.adaptedPolynomialFiltration w).Group =>
    (q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M))) h

theorem frozenMarkedRightOrbit_formal_mark
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (hcenter : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ center = 1) :
    map (realLieHomToRat (realificationLieHom φ)).toLinearMap
      (F.frozenMarkedRightOrbit G w S hS marked center).log = marked.log := by
  have h := (F.frozenMarked_factors_mark G w φ hφ S hS hsection
    (G.realification.polynomialOrbitCoordinates w marked)
    (G.realification.polynomialOrbitCoordinates w marked) center center hcenter hcenter).2
  exact congrArg (fun q : (G.realification.adaptedPolynomialFiltration w).Group =>
    (q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M))) h

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ η L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {v : η → ℕ}

theorem observable_frozenMarked_outerOrbits
    (test : D.Niltest v) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse S φ)
    (g E P R : (D.filtration.realification.adaptedPolynomialFiltration v).Group)
    (hfac : E * P * R = g)
    (EF RF : (G.realification.adaptedPolynomialFiltration v).Group)
    (w : σ → ℕ) (leftMark rightMark : G.realification.PolynomialOrbit w)
    (kE kR : D.RealGroup)
    (hkE : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kR = 1)
    (x : η → ℝ) (y : σ → ℝ)
    (hleft : G.adaptedPolynomialRealValueHom v x EF =
      G.realification.polynomialOrbitRealEval w y leftMark)
    (hright : G.adaptedPolynomialRealValueHom v x RF =
      G.realification.polynomialOrbitRealEval w y rightMark)
    (hcoset : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom v x
      ((D.filtration.filteredRealPolynomialSection G v S hS RF)⁻¹ * R)) : D.Space) =
        QuotientGroup.mk kR) :
    letI := rightMetricSpace
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    ‖test.observable (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom v x g)) -
      test.observable (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitRealEval w y
            (D.filtration.frozenMarkedLeftOrbit G w S hS leftMark kE) *
          D.filtration.adaptedPolynomialRealValueHom v x P *
          D.filtration.realification.polynomialOrbitRealEval w y
            (D.filtration.frozenMarkedRightOrbit G w S hS rightMark kR)))‖ ≤
      (test.lipBound : ℝ) * dist
        (D.filtration.adaptedPolynomialRealValueHom v x
          (E * (D.filtration.filteredRealPolynomialSection G v S hS EF)⁻¹)) kE := by
  rw [D.filtration.frozenMarkedLeftOrbit_realEval_eq_local G w S hS leftMark kE v EF x y hleft,
    D.filtration.frozenMarkedRightOrbit_realEval_eq_local G w S hS rightMark kR v RF x y hright,
    ← map_mul, ← map_mul]
  exact test.observable_frozenMarked_polynomial_factors G φ S hS hsection
    g E P R hfac EF RF kE kR hkE hkR x hcoset

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_frozenMarkedLeftOrbit_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ ι κ L M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
        [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
        {t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
        (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ) (S : M →ₗ[ℚ] L)
        (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) (H HS : ℕ) (p : ℝ),
        0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
        (H : ℝ) ≤ Real.exp p → (HS : ℝ) ≤ Real.exp p →
        (∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) →
        (∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) HS) →
        ∀ (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
          (x : σ → ℤ),
          (∀ i, |(c.baseChange ℝ).repr
            (G.realification.polynomialOrbitEval w x marked).coord i| ≤ Real.exp p) →
          (∀ i, |(b.baseChange ℝ).repr center.coord i| ≤ Real.exp p) →
          ∀ i, |(b.baseChange ℝ).repr
            (F.realification.polynomialOrbitEval w x
              (F.frozenMarkedLeftOrbit G w S hS marked center)).coord i| ≤
                Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hproduct⟩ := exists_bch_fixed_product_exp_bound s 2 2
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ t F G b c w S hS H HS p hp hd hdmark hH hHS hb hSheight
    marked center x hmarked hcenter i
  have hmarkedNorm :
      ‖(c.baseChange ℝ).equivFun
        (G.realification.polynomialOrbitEval w x marked).coord‖ ≤ Real.exp p := by
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg p)).mpr
    intro j
    simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using hmarked j
  have hdim : (Fintype.card κ : ℝ) + 1 ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  have hheight : (HS : ℝ) + 1 ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp p * 2 := by linarith [Real.one_le_exp hp]
      _ ≤ Real.exp p * Real.exp 1 :=
        mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg p)
      _ = _ := (Real.exp_add _ _).symm
  have hsectionNorm :
      ‖(b.baseChange ℝ).equivFun
        (S.baseChange ℝ (G.realification.polynomialOrbitEval w x marked).coord)‖ ≤
          Real.exp ((p + 2) ^ 2) := by
    apply (realified_linear_coordinate_norm c b S hSheight _).trans
    calc
      _ ≤ (Real.exp p * Real.exp (p + 1)) * Real.exp p :=
        mul_le_mul (mul_le_mul hdim hheight (by positivity) (Real.exp_nonneg p))
          hmarkedNorm (norm_nonneg _) (by positivity)
      _ = Real.exp (3 * p + 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  let sectionValue : F.realification.Group :=
    ⟨S.baseChange ℝ (G.realification.polynomialOrbitEval w x marked).coord⟩
  have hsection (j : ι) :
      |(b.baseChange ℝ).repr sectionValue.coord j| ≤ Real.exp ((p + 2) ^ 2) := by
    have hj := norm_le_pi_norm ((b.baseChange ℝ).equivFun sectionValue.coord) j
    have hj' : |(b.baseChange ℝ).repr sectionValue.coord j| ≤
        ‖(b.baseChange ℝ).equivFun sectionValue.coord‖ := by
      simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using hj
    exact hj'.trans hsectionNorm
  have hcenter' (j : ι) :
      |(b.baseChange ℝ).repr center.coord j| ≤ Real.exp ((p + 2) ^ 2) :=
    (hcenter j).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p]))
  have hbound := hproduct (b.baseChange ℝ) (lieStructureConstants b) H p
    F.realification.lowerCentralSeries_eq_bot [center, sectionValue]
    (fun j k z => (realLieBasis_structure b j k z).symm) hp hd (by simp) hH hb
    (by
      intro a ha j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hcenter' j
      · exact hsection j) i
  rw [← polynomialOrbitRealEval_integer, frozenMarkedLeftOrbit_realEval,
    polynomialOrbitRealEval_integer]
  simpa only [List.prod_cons, List.prod_nil, mul_one] using hbound

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CoveredSamplerHaarDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical Matrix

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable [∀ j, DecidableEq (O j)]
variable [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

noncomputable def canonicalCoveredArrayDensity (d : ℕ) [NeZero d]
    (x : (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) : ℝ :=
  (canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p x.1 *
    coefficientDeckJetDensity root A rows d x.2) / coveredJetArrayScale (O := O) U

theorem canonicalCoveredArrayDensity_law (hw : ∀ j i e, 0 < w j i e) (d : ℕ) [NeZero d] :
    ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun x => (canonicalCoefficientJetArrays root A rows x.1,
        coefficientDeckJetMap root A rows d x.2)) =
    realDensityMeasure (coveredJetArrayReference U d)
      (canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d) := by
  let : ∀ j, IsProbabilityMeasure (mixedScalarArrayLaw (c j) (w j) (p j)) :=
    fun j => mixedScalarArrayLaw_probability _ _ (hw j) _
  have hF := canonicalCoefficientJetArrays_measurable (I := I) (n := n) root A rows
  have hR : Measurable (coefficientDeckJetMap (B := B) root A rows d) := measurable_of_finite _
  change Measure.map (Prod.map (canonicalCoefficientJetArrays root A rows)
    (coefficientDeckJetMap root A rows d)) _ = _
  rw [← Measure.map_prod_map _ _ hF hR,
    canonicalCoefficientJetImageDensity_law root A rows pivot hpivot c w hw p,
    PMF.toMeasure_map _ _ hR, coefficientDeckJetDensity_law]
  rw [binaryDensity_measure _ _ _ _
    (canonicalCoefficientJetImageDensity_measurable root A rows pivot hpivot c w p)
    (measurable_of_finite _)
    (canonicalCoefficientJetImageDensity_nonneg root A rows pivot hpivot c w hw p)]
  exact (coveredJetArrayReference_density U d _).symm

theorem canonicalCoefficientDeckSample_array_density [Fintype α]
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (B j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hw : ∀ j i e, 0 < w j i e) (d : ℕ) [NeZero d] :
    ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun x => euclideanCoefficientJetMap U root A rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2)) =
    (realDensityMeasure (coveredJetArrayReference U d)
      (canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d)).map
        (fun x => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) := by
  have hF := canonicalCoefficientJetArrays_measurable (I := I) (n := n) root A rows
  have hR : Measurable (coefficientDeckJetMap (B := B) root A rows d) := measurable_of_finite _
  have hq : Measurable (fun x => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) :=
    (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := B) (n := n) U o d)
  have hpair : Measurable (fun x : CoefficientSamplerArrays (K := K) I n ×
      CoefficientDeckResidues (K := K) B d =>
      (canonicalCoefficientJetArrays root A rows x.1, coefficientDeckJetMap root A rows d x.2)) :=
    hF.prodMap hR
  rw [← canonicalCoveredArrayDensity_law U root A rows pivot hpivot c w p hw d,
    Measure.map_map hq hpair]
  congr 1
  funext x
  exact canonicalCoefficientDeckSample_chart U o root A rows b hb bW d x.1 x.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical Matrix

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (d : ℕ) [NeZero d] (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))

noncomputable def canonicalSupportedArrayDensity :
    ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) → ℝ :=
  (mixedCoveredJetCoordinates U o d ⁻¹' coveredJetSourceRegion U b d Ω).indicator
    (canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d)

theorem canonicalCoveredArrayDensity_support (hw : ∀ j i e, 0 < w j i e)
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hs : ∀ j x, mixedArraySupported (c j) (w j) (p j) x → ∀ t,
      normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
          (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) x) t)) ∈ Ω j t) :
    ∀ᵐ x ∂realDensityMeasure (coveredJetArrayReference (B := B) U d)
      (canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d),
      mixedCoveredJetCoordinates U o d x ∈ coveredJetSourceRegion U b d Ω := by
  let μ := fun j => mixedScalarArrayLaw (c j) (w j) (p j)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j => mixedScalarArrayLaw_probability _ _ (hw j) _
  have hinput : ∀ᵐ x ∂Measure.pi μ, ∀ j, mixedArraySupported (c j) (w j) (p j) (x j) :=
    ae_all_iff.mpr (fun j => (Measure.quasiMeasurePreserving_eval μ j).ae
      (mixedScalarArrayLaw_support (c j) (w j) (hw j) (p j)))
  rw [← canonicalCoveredArrayDensity_law U root A rows pivot hpivot c w p hw d]
  have hF := canonicalCoefficientJetArrays_measurable (I := I) (n := n) root A rows
  have hR : Measurable (coefficientDeckJetMap (B := B) root A rows d) := measurable_of_finite _
  have hpair : Measurable (fun x : CoefficientSamplerArrays (K := K) I n ×
      CoefficientDeckResidues (K := K) B d =>
      (canonicalCoefficientJetArrays root A rows x.1, coefficientDeckJetMap root A rows d x.2)) :=
    hF.prodMap hR
  have hS := (coveredJetSourceRegion_measurable U b d Ω hΩm).preimage
    (mixedCoveredJetCoordinates_measurable (O := O) (B := B) (n := n) U o d)
  apply (ae_map_iff hpair.aemeasurable hS).mpr
  have hall : ∀ᵐ x ∂(Measure.pi μ).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure,
      ∀ j, mixedArraySupported (c j) (w j) (p j) (x.1 j) :=
    Measure.quasiMeasurePreserving_fst.ae hinput
  filter_upwards [hall] with x hx
  intro j _ t _
  exact ⟨hs j (x.1 j) (hx j) t, Set.mem_univ _⟩

theorem canonicalCoefficientDeckSample_haar_density [Fintype α]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (B j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hw : ∀ j i e, 0 < w j i e) (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
    (hs : ∀ j x, mixedArraySupported (c j) (w j) (p j) x → ∀ t,
      normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
          (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) x) t)) ∈ Ω j t) :
    ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun x => euclideanCoefficientJetMap U root A rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2)) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
      (restrictedChartDensity (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) 1
        (fun y => canonicalSupportedArrayDensity U root A rows pivot hpivot c w p o b d Ω
          ((mixedCoveredJetEquiv U o d).symm y))) := by
  have hS := (coveredJetSourceRegion_measurable U b d Ω hΩm).preimage
    (mixedCoveredJetCoordinates_measurable (O := O) (B := B) (n := n) U o d)
  have hrestrict := realDensityMeasure_eq_indicator_of_ae (coveredJetArrayReference U d)
    (canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d) hS
    (canonicalCoveredArrayDensity_support U root A rows pivot hpivot c w p o b d Ω hw hΩm hs)
  rw [canonicalCoefficientDeckSample_array_density U root A rows pivot hpivot c w p o b hb bW hw d,
    hrestrict]
  apply coveredJetArray_density_law U o b hb bW d ν Ω hΩm hΩ
  intro x hx
  apply Set.indicator_of_notMem
  exact hx

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerMatrixPMFSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {O J : Type*} [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]

omit [Fintype O] [DecidableEq O] [DecidableEq J] in
theorem integerMatrixImagePMF_preimage_of_toReal_ne_zero
    (A : Matrix O J ℤ) (p : J → PMF ℤ) (y : O → ℤ)
    (hy : (integerMatrixImagePMF A p y).toReal ≠ 0) :
    ∃ z : J → ℤ, (∀ j, z j ∈ (p j).support) ∧ A *ᵥ z = y := by
  have hy' : y ∈ (integerMatrixImagePMF A p).support := by
    apply (PMF.mem_support_iff _ _).mpr
    intro h
    exact hy (by rw [h, ENNReal.toReal_zero])
  obtain ⟨z, hz, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
  refine ⟨z, ?_, heq⟩
  intro j
  apply (PMF.mem_support_iff _ _).mpr
  intro h
  apply (PMF.mem_support_iff _ _).mp hz
  rw [independentProductPMF_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) h

omit [Fintype O] [DecidableEq O] [DecidableEq J] in
theorem integerMatrixImagePMF_scaled_support_bound
    (A : Matrix O J ℤ) (p : J → PMF ℤ) (T : J → ℝ) (hT : ∀ j, 0 < T j)
    {H M R : ℝ} (hM : 0 ≤ M)
    (hA : ∀ o j, |(A o j : ℝ)| / T j ≤ M)
    (hp : ∀ j z, z ∈ (p j).support → |(z : ℝ) / H| * T j ≤ R)
    (y : O → ℤ) (hy : (integerMatrixImagePMF A p y).toReal ≠ 0) (o : O) :
    |(y o : ℝ) / H| ≤ (Fintype.card J : ℝ) * M * R := by
  obtain ⟨z, hz, rfl⟩ := integerMatrixImagePMF_preimage_of_toReal_ne_zero A p y hy
  calc
    _ = |∑ j, (A o j : ℝ) * ((z j : ℝ) / H)| := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
    _ ≤ ∑ j, |(A o j : ℝ) * ((z j : ℝ) / H)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, M * R := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      calc
        _ ≤ (M * T j) * |(z j : ℝ) / H| :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ (hT j)).mp (hA o j)) (abs_nonneg _)
        _ = M * (|(z j : ℝ) / H| * T j) := by ring
        _ ≤ M * R := mul_le_mul_of_nonneg_left (hp j (z j) (hz j)) hM
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlowInverseControl
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_slow_inverse_control (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
        D.filtration.PolynomialSlowBound D.basis w T (Real.exp ((p + 2) ^ r)) g →
        (∀ (v : σ → ℝ), (∀ i, |v i| ≤ T i) → ∀ i,
          |(D.basis.baseChange ℝ).repr (D.filtration.adaptedPolynomialRealValueHom w v g)⁻¹.coord i| ≤
            Real.exp ((p + 2) ^ C)) ∧
        (∀ (v z : σ → ℝ) (δ : ℝ), 0 ≤ δ →
          (∀ i, |v i| ≤ T i) → (∀ i, |z i| ≤ T i) →
          (∀ i, |v i - z i| ≤ T i * δ) →
          letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
            (D.basis.baseChange ℝ)
          dist (D.filtration.adaptedPolynomialRealValueHom w v g)⁻¹
            (D.filtration.adaptedPolynomialRealValueHom w z g)⁻¹ ≤
              Real.exp ((p + 2) ^ C) * δ) := by
  obtain ⟨A, _, hmetric⟩ := exists_polynomialSlowBound_dist_exp s r
  let X : Polynomial ℕ := Polynomial.X
  let P := Polynomial.C s * (X + 1) + (X + 2) ^ r + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hD hσ T hT g hg
  have hinv := (D.filtration.polynomialSlowBound_inv_iff D.basis w T _ g).mpr hg
  have hsum : (s : ℝ) * (p + 1) + (p + 2) ^ r + (p + A) ^ A ≤ (p + 2) ^ C := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  have hcoord : (s : ℝ) * (p + 1) + (p + 2) ^ r ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  have hdist : (p + A) ^ A ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hsum
  constructor
  · intro v hv i
    have hvbound := D.filtration.polynomialSlowBound_value D.basis w hw T hT
      (Real.exp_pos _).le g⁻¹ hinv v hv i
    rw [map_inv] at hvbound
    apply hvbound.trans
    have hn1 : (Fintype.card σ : ℝ) + 1 ≤ Real.exp p := by
      linarith [Real.add_one_le_exp p]
    calc
      _ ≤ Real.exp s * (Real.exp p) ^ s * Real.exp ((p + 2) ^ r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.add_one_le_exp (s : ℝ))
            (pow_le_pow_left₀ (by positivity) hn1 _) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) * (p + 1) + (p + 2) ^ r) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hcoord
  · intro v z δ hδ hv hz hvz
    have hm := hmetric D w hw p hp hD hσ T hT g⁻¹ hinv v z δ hδ hv hz hvz
    simp only [map_inv] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdist) hδ)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ControlledPolynomialGroupMapBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ)

theorem polynomialRationalGrid_iff_coefficients [Finite ι] (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.PolynomialRationalGrid b w l g ↔ ∀ α,
      (b.baseChange ℝ).equivFun
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) ∈
          realDenominatorGrid l := by
  classical
  constructor
  · rintro ⟨a, ha⟩ α
    exact ⟨fun i => a (α, i), funext fun i => congrFun ha (α, i)⟩
  · intro h
    choose a ha using h
    exact ⟨fun z => a z.1 z.2, funext fun z => congrFun (ha z.1) z.2⟩

theorem polynomialRationalGrid_inv (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w l g) :
    F.PolynomialRationalGrid b w l g⁻¹ := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => -a z, funext fun z => ?_⟩
  change ((-a z : ℤ) : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
    (coefficients ((g⁻¹).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
  rw [coord_inv]
  change ((-a z : ℤ) : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
    (coefficients (-(g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) z.1) z.2
  simp only [map_neg, Finsupp.neg_apply, Int.cast_neg, mul_neg]
  exact congrArg Neg.neg (congrFun ha z)

theorem filteredRealPolynomialSection_rationalGrid [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) (l : ℕ)
    (g : (G.realification.adaptedPolynomialFiltration w).Group)
    (hg : G.PolynomialRationalGrid c w l g) :
    F.PolynomialRationalGrid b w
      (matrixDenominator (LinearMap.toMatrix c b S) * l)
      (F.filteredRealPolynomialSection G w S hS g) := by
  rw [F.polynomialRationalGrid_iff_coefficients]
  intro α
  have hc := (G.polynomialRationalGrid_iff_coefficients c w l g).mp hg α
  have ho := realified_linear_coordinate_grid c b S l _ hc
  change (b.baseChange ℝ).equivFun (coefficients
    (map ((S.baseChange ℝ).restrictScalars ℚ)
      (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M))) α) ∈ _
  simpa only [coefficients_map, LinearMap.restrictScalars_apply] using ho

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {σ ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (b : Basis ι ℚ L) (c : Basis κ ℚ M)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
  (w : σ → ℕ)

theorem realPolynomialGroupMap_slow_exp
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hsource : (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T A g) :
    G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ 3) * A)
      (F.realPolynomialGroupMap G φ hφ w g) := by
  classical
  let Q := LinearMap.toMatrix b c φ.toLinearMap
  have hQ : ∀ i j, RationalHeightLE (Q i j) H := by
    simpa only [Q, LinearMap.toMatrix_apply, LieHom.coe_toLinearMap] using hentries
  have hnum : ∀ i j, ((Q i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 1) := by
    intro i j
    exact (Nat.cast_le.mpr (hQ i j).1).trans
      (hHp.trans (Real.exp_le_exp.mpr (by simp)))
  intro α i
  change |(c.baseChange ℝ).repr (coefficients
    ((F.realPolynomialGroupMap G φ hφ w g).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) α) i| ≤ _
  rw [F.realPolynomialGroupMap_log G φ hφ w, coefficients_map]
  change |(c.baseChange ℝ).equivFun (φ.toLinearMap.baseChange ℝ
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α)) i| ≤ _
  exact rational_coordinate_map_weighted_exp (b.baseChange ℝ) (c.baseChange ℝ)
    (φ.toLinearMap.baseChange ℝ) Q (realified_linear_coordinate_matrix b c φ.toLinearMap)
    (fun _ : ι => ()) (fun _ : κ => ()) (fun _ _ h => (h rfl).elim)
    hp hsource 1 (by decide) hnum (fun _ : Unit => monomialScale T α)
    (fun _ => monomialScale_pos T hT α) hA
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) (hg α) i

theorem exists_realPolynomialGroupMap_grid
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hsource : (Fintype.card ι : ℝ) ≤ p)
    (htarget : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
        F.PolynomialRationalGrid b w l g →
        G.PolynomialRationalGrid c w m (F.realPolynomialGroupMap G φ hφ w g) := by
  classical
  let Q := LinearMap.toMatrix b c φ.toLinearMap
  have hQ : ∀ i j, RationalHeightLE (Q i j) H := by
    simpa only [Q, LinearMap.toMatrix_apply, LieHom.coe_toLinearMap] using hentries
  refine ⟨l * matrixDenominator Q, Nat.mul_pos hl (matrixDenominator_pos Q),
    matrixDenominator_allowance_le_exp Q l H hQ hp htarget hsource hHp hlp,
    dvd_mul_right l (matrixDenominator Q), ?_⟩
  intro g hg
  rw [G.polynomialRationalGrid_iff_coefficients]
  intro α
  have hc := (F.polynomialRationalGrid_iff_coefficients b w l g).mp hg α
  have ho := realified_linear_coordinate_grid b c φ.toLinearMap l _ hc
  rw [F.realPolynomialGroupMap_log G φ hφ w, coefficients_map]
  change (c.baseChange ℝ).equivFun (φ.toLinearMap.baseChange ℝ
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α)) ∈
      realDenominatorGrid (l * matrixDenominator Q)
  simpa only [Q, Nat.mul_comm] using ho

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteBoxDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem normalized_box_density_l1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (hfinite : μ S < ∞)
    (f g : X → ℝ) (hfm : Measurable f) (hgm : Measurable g) (hfi : Integrable f μ)
    (hf0 : ∀ x ∉ S, f x = 0) (hg0 : ∀ x ∉ S, g x = 0)
    {Q V ε : ℝ} (hQ : 0 < Q) (hε : 0 ≤ ε)
    (hvolume : μ.real S ≤ V*Q) (he : ∀ x, |Q*f x-g x| ≤ ε) :
    Integrable (fun x => g x/Q) μ ∧ (∫ x, |f x-g x/Q| ∂μ) ≤ V*ε := by
  let d := fun x => f x-g x/Q
  have hp (x) : |d x| ≤ ε/Q := by
    have hx : d x = (Q*f x-g x)/Q := by dsimp [d]; field_simp [hQ.ne']
    rw [hx, abs_div, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right (he x) hQ.le
  have hbound (x) : ‖d x‖ ≤ S.indicator (fun _ => ε/Q) x := by
    by_cases hx : x ∈ S
    · simpa only [Set.indicator_of_mem hx, Real.norm_eq_abs] using hp x
    · simp only [Set.indicator_of_notMem hx, d, hf0 x hx, hg0 x hx, zero_div, sub_self, norm_zero, le_refl]
  have hmajor : Integrable (S.indicator (fun _ : X => ε/Q)) μ :=
    (integrableOn_const hfinite.ne).integrable_indicator hS
  have hdi : Integrable d μ :=
    hmajor.mono' (hfm.sub (hgm.div_const Q)).aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hgi : Integrable (fun x => g x/Q) μ := by
    convert hfi.sub hdi using 1
    ext x
    dsimp [d]
    ring
  refine ⟨hgi, ?_⟩
  calc
    _ = ∫ x, ‖d x‖ ∂μ := by simp only [d, Real.norm_eq_abs]
    _ ≤ ∫ x, S.indicator (fun _ : X => ε/Q) x ∂μ :=
      integral_mono hdi.norm hmajor hbound
    _ = (ε/Q)*μ.real S := by rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    _ ≤ (ε/Q)*(V*Q) := mul_le_mul_of_nonneg_left hvolume (div_nonneg hε hQ.le)
    _ = V*ε := by field_simp [hQ.ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RetainedDensityNestedTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem retained_density_nested_test_error {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f g : X → ℝ) (hf : Integrable f ν) (hg : Integrable g ν)
    (φ : Z × X → ℂ) (hφ : Measurable φ) {B : ℝ} (hb : ∀ p, ‖φ p‖ ≤ B) :
    ‖(∫ z, ∫ x, (f x : ℂ) * φ (z, x) ∂ν ∂μ) -
      ∫ z, ∫ x, (g x : ℂ) * φ (z, x) ∂ν ∂μ‖ ≤ B * ∫ x, |f x - g x| ∂ν := by
  have hfi := integrable_snd_probability μ ν f hf
  have hgi := integrable_snd_probability μ ν g hg
  have hF : Integrable (fun p : Z × X => (f p.2 : ℂ) * φ p) (μ.prod ν) :=
    hfi.ofReal.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hG : Integrable (fun p : Z × X => (g p.2 : ℂ) * φ p) (μ.prod ν) :=
    hgi.ofReal.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  rw [← integral_prod _ hF, ← integral_prod _ hG]
  have he := density_bounded_complex_test_error (μ.prod ν) (fun p => f p.2) (fun p => g p.2)
    hfi hgi φ hφ hb
  rwa [integral_snd_probability μ ν (fun x => |f x - g x|) (hf.sub hg).abs] at he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicComparisonMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem CyclicNiltestUpperComparison.mean_le {s N : ℕ} [NeZero N] {P error : ℝ}
    {f g : ZMod N → ℝ} (h : CyclicNiltestUpperComparison.{0} s N P error f g)
    (hP : 2 ≤ P) : (𝔼 x, f x) ≤ (𝔼 x, g x) + error := by
  let D := RationalTorus.trivialNilmanifold 0
  let T := RationalFilteredNilmanifold.Niltest.const D (fun _ : Unit => 1) 1
  have hT : T.UnitIntervalValued := by intro z; norm_num [T, RationalFilteredNilmanifold.Niltest.const]
  have hTc : T.ComplexityLE P := RationalTorus.trivialNilmanifold_const_one_complexity 0 _ hP
  have htest := h D (Nat.zero_le s) T hT hTc
  have hd : (𝔼 x, (f x - g x)) ≤ error := by
    simpa only [T, RationalFilteredNilmanifold.Niltest.evalCyclic,
      RationalFilteredNilmanifold.Niltest.eval_const, Complex.one_re, mul_one] using htest
  rw [Finset.expect_sub_distrib] at hd
  linarith

theorem CyclicNiltestUpperComparison.mean_le_const {s N : ℕ} [NeZero N] {P error c : ℝ}
    {f : ZMod N → ℝ} (h : CyclicNiltestUpperComparison.{0} s N P error f (fun _ => c))
    (hP : 2 ≤ P) : (𝔼 x, f x) ≤ c + error := by
  simpa only [Fintype.expect_const] using CyclicNiltestUpperComparison.mean_le h hP

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedCubeUnitBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalizedSupportedCubeSum_norm_le_one {A : Type*} [AddCommGroup A]
    (j : ℕ) (Q : Finset A) (F : (Fin j → Bool) → A → ℂ)
    (hF : ∀ ω x, x ∈ Q → ‖F ω x‖ ≤ 1) :
    ‖normalizedSupportedCubeSum j Q F‖ ≤ 1 := by
  have hprod (c : SupportedCube j (Q : Set A)) :
      ‖mixedCubeProduct F c.val.1 c.val.2‖ ≤ 1 := by
    simp only [mixedCubeProduct, norm_prod, conjugationPower_norm]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hF ω _ (c.property ω))
  have hsum : ‖supportedCubeSum j (Q : Set A) F‖ ≤
      (Nat.card (SupportedCube j (Q : Set A)) : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card] using Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hprod c)
  rw [normalizedSupportedCubeSum, norm_div, Complex.norm_natCast]
  by_cases hc : Nat.card (SupportedCube j (Q : Set A)) = 0
  · simp only [hc, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < Nat.card (SupportedCube j (Q : Set A)) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hsum)

theorem finiteSupportGowersNorm_le_one_of_embedding
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    {φ : A →+ B} {Q : Finset A} (hφ : ReflectsPairSums φ (Q : Set A))
    (j : ℕ) (f : A → ℂ) (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) zero_le_one
  rw [one_pow, ← normalizedSupportedCubeSum_self_re hφ]
  exact (Complex.re_le_norm _).trans
    (normalizedSupportedCubeSum_norm_le_one (j + 1) Q (fun _ => f) (fun _ => hf))

theorem normalizedSupportedCubeSum_le_vertex
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    {φ : A →+ B} {Q : Finset A} (hφ : ReflectsPairSums φ (Q : Set A))
    (j : ℕ) (F : (Fin (j + 1) → Bool) → A → ℂ)
    (hF : ∀ ω x, x ∈ Q → ‖F ω x‖ ≤ 1) (ω₀ : Fin (j + 1) → Bool) :
    ‖normalizedSupportedCubeSum (j + 1) Q F‖ ≤ finiteSupportGowersNorm (j + 1) Q (F ω₀) := by
  have hnonneg (ω) : 0 ≤ finiteSupportGowersNorm (j + 1) Q (F ω) := by
    rw [finiteSupportGowersNorm_eq_restricted hφ]
    exact restrictedGowersNorm_nonneg _ _ _
  have hprod : (∏ ω, finiteSupportGowersNorm (j + 1) Q (F ω)) ≤
      ∏ ω, if ω = ω₀ then finiteSupportGowersNorm (j + 1) Q (F ω₀) else 1 := by
    apply Finset.prod_le_prod₀ (fun ω _ => hnonneg ω)
    intro ω _
    split_ifs with h
    · subst ω; exact le_rfl
    · exact finiteSupportGowersNorm_le_one_of_embedding hφ j (F ω) (hF ω)
  have hcs : ‖normalizedSupportedCubeSum (j + 1) Q F‖ ≤
      ∏ ω, finiteSupportGowersNorm (j + 1) Q (F ω) := by
    simpa only [normalizedSupportedCubeSum, norm_div, Complex.norm_natCast] using
      norm_supportedCubeSum_le_of_embedding hφ j F
  exact hcs.trans (by simpa using hprod)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityComparisonComposition
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem density_l1_le_of_complex_tests {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g μ) {ε : ℝ}
    (he : ∀ φ : X → ℂ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      ‖(∫ x, (f x : ℂ) * φ x ∂μ) - (∫ x, (g x : ℂ) * φ x ∂μ)‖ ≤ ε) :
    (∫ x, |f x - g x| ∂μ) ≤ ε := by
  apply density_l1_le_of_bounded_tests μ f g hf hg hfi hgi
  intro φ hφ hb
  have h := he (fun x => (φ x : ℂ)) hφ.complex_ofReal
    (fun x => by simpa only [Complex.norm_real] using hb x)
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using h

theorem density_l1_triangle_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g h : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, |f x - h x| ∂μ) ≤ (∫ x, |f x - g x| ∂μ) + ∫ x, |g x - h x| ∂μ := by
  rw [← integral_add (f := fun x => |f x - g x|) (g := fun x => |g x - h x|)
    (hf.sub hg).abs (hg.sub hh).abs]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun x => abs_sub_le (f x) (g x) (h x))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

theorem density_l1_triangle_bound_reverse {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g h : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    {A B : ℝ} (hfg : (∫ x, |f x - g x| ∂μ) ≤ A)
    (hhg : (∫ x, |h x - g x| ∂μ) ≤ B) :
    (∫ x, |f x - h x| ∂μ) ≤ A + B := by
  apply (density_l1_triangle_le μ f g h hf hg hh).trans
  apply add_le_add hfg
  simpa only [abs_sub_comm] using hhg

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexSampledSquarePerturbation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem complex_model_l1_le_of_bounded_tests {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g μ) {ε : ℝ}
    (he : ∀ φ : X → ℂ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      ‖(∫ x, f x * φ x ∂μ) - ∫ x, g x * φ x ∂μ‖ ≤ ε) :
    (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  let φ := fun x => (starRingEnd ℂ) (f x - g x) / (‖f x - g x‖ : ℂ)
  have hφ : Measurable φ := (Complex.continuous_conj.measurable.comp (hf.sub hg)).div (hf.sub hg).norm.complex_ofReal
  have hbound (x) : ‖φ x‖ ≤ 1 := by
    dsimp only [φ]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hidentity (x) : (f x - g x) * φ x = (‖f x - g x‖ : ℂ) := by
    dsimp only [φ]
    rw [← mul_div_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div]
    by_cases h : ‖f x - g x‖ = 0
    · simp [h]
    · rw [pow_two, mul_div_cancel_right₀ _ h]
  have hif := hfi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hig := hgi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have h := he φ hφ hbound
  rw [← integral_sub hif hig] at h
  simp_rw [← sub_mul, hidentity] at h
  rw [integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))] at h
  exact h

namespace FiniteProbabilityWeights

theorem complexMean_integral {Y X : Type*} [Fintype Y] [MeasurableSpace X]
    (law : FiniteProbabilityWeights Y) (μ : Measure X) (f : Y → X → ℂ)
    (hf : ∀ y, Integrable (f y) μ) :
    law.complexMean (fun y => ∫ x, f y x ∂μ) =
      ∫ x, law.complexMean (fun y => f y x) ∂μ := by
  simp only [complexMean]
  rw [integral_finsetSum _ (fun y _ => (hf y).const_mul _)]
  simp only [integral_const_mul]

theorem mean_density_test_integral {Y X : Type*} [Fintype Y] [MeasurableSpace X]
    (law : FiniteProbabilityWeights Y) (μ : Measure X) (g : Y → X → ℝ)
    (hgi : ∀ y, Integrable (g y) μ)
    (φ : X → ℂ) (hφ : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    law.complexMean (fun y => ∫ x, (g y x : ℂ) * φ x ∂μ) =
      ∫ x, (law.mean (fun y => g y x) : ℂ) * φ x ∂μ := by
  refine (law.complexMean_integral μ _ (fun y =>
    (hgi y).ofReal.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb))).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    law.complexMean_ofReal_mul (fun y => g y x) (φ x)))

end FiniteProbabilityWeights
end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

theorem complex_model_l2_le_of_l1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℂ)
    (hf : Measurable f) (hg : Measurable g) (Cf Cg : ℝ≥0)
    (hfb : ∀ x, ‖f x‖ ≤ Cf) (hgb : ∀ x, ‖g x‖ ≤ Cg) {E : ℝ}
    (hE : (∫ x, ‖f x - g x‖ ∂μ) ≤ E) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ (Cf + Cg : ℝ≥0) * E := by
  have hb (x) : ‖f x - g x‖ ≤ (Cf + Cg : ℝ≥0) :=
    (norm_sub_le _ _).trans (add_le_add (hfb x) (hgb x))
  have hi : Integrable (fun x => ‖f x - g x‖) μ :=
    Integrable.of_bound (hf.sub hg).norm.aestronglyMeasurable (Cf + Cg)
      (Filter.Eventually.of_forall (fun x => by simpa only [norm_norm, NNReal.coe_add] using hb x))
  have hs : Integrable (fun x => ‖f x - g x‖ ^ 2) μ :=
    Integrable.of_bound ((hf.sub hg).norm.pow_const 2).aestronglyMeasurable
      (((Cf + Cg : ℝ≥0) : ℝ) ^ 2)
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))
  calc
    _ ≤ ∫ x, ((Cf + Cg : ℝ≥0) : ℝ) * ‖f x - g x‖ ∂μ :=
      integral_mono hs (hi.const_mul _) (fun x => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    _ = ((Cf + Cg : ℝ≥0) : ℝ) * ∫ x, ‖f x - g x‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (NNReal.coe_nonneg _)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

theorem complex_norm_sub_sq_le {a b c : ℂ} :
    ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have ht : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]

theorem complex_square_integral_uniform_perturbation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f f' g : X → ℂ) (hf' : Measurable f') (hg : Measurable g)
    {δ E : ℝ} (happrox : ∀ x, ‖f' x - f x‖ ≤ δ)
    (hi : Integrable (fun x => ‖f x - g x‖ ^ 2) μ)
    (he : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ E) :
    (∫ x, ‖f' x - g x‖ ^ 2 ∂μ) ≤ 2 * δ ^ 2 + 2 * E := by
  have hb (x) : ‖f' x - g x‖ ^ 2 ≤ 2 * δ ^ 2 + 2 * ‖f x - g x‖ ^ 2 := by
    have ht := complex_norm_sub_sq_le (a := f' x) (b := f x) (c := g x)
    have hs := pow_le_pow_left₀ (norm_nonneg _) (happrox x) 2
    linarith
  have hdom : Integrable (fun x => 2 * δ ^ 2 + 2 * ‖f x - g x‖ ^ 2) μ :=
    (integrable_const _).add (hi.const_mul _)
  have hi' : Integrable (fun x => ‖f' x - g x‖ ^ 2) μ :=
    hdom.mono' ((hf'.sub hg).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hb x))
  calc
    _ ≤ ∫ x, 2 * δ ^ 2 + 2 * ‖f x - g x‖ ^ 2 ∂μ := integral_mono hi' hdom hb
    _ = 2 * δ ^ 2 + 2 * ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hi.const_mul _)]
      simp [integral_const_mul]
    _ ≤ _ := by linarith

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

theorem finiteComplex_norm_sq_expansion {A : Type*} [Fintype A]
    (c f : A → ℂ) :
    (‖∑ a, c a * f a‖ ^ 2 : ℂ) =
      ∑ a, ∑ b, (c a * star (c b)) * (f a * star (f b)) := by
  rw [← Complex.mul_conj']
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change c a * f a * (star (c b) * star (f b)) = _
  ring

theorem finiteComplex_quadratic_error_le {A : Type*} [Fintype A]
    (c : A → ℂ) (M N : A → A → ℂ) {ε : ℝ}
    (h : ∀ a b, ‖M a b - N a b‖ ≤ ε) :
    ‖(∑ a, ∑ b, (c a * star (c b)) * M a b) -
      ∑ a, ∑ b, (c a * star (c b)) * N a b‖ ≤ (∑ a, ‖c a‖) ^ 2 * ε := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ a, ∑ b, ‖(c a * star (c b)) * (M a b - N a b)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ a, ∑ b, (‖c a‖ * ‖c b‖) * ε := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simp only [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]

theorem finiteComplex_norm_sq_integral {A X : Type*} [Fintype A] [MeasurableSpace X]
    (μ : Measure X) (c : A → ℂ) (f : A → X → ℂ)
    (hi : ∀ a b, Integrable (fun x => f a x * star (f b x)) μ) :
    Complex.ofReal (∫ x, ‖∑ a, c a * f a x‖ ^ 2 ∂μ) =
      ∑ a, ∑ b, (c a * star (c b)) * ∫ x, f a x * star (f b x) ∂μ := by
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, finiteComplex_norm_sq_expansion]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hi a b).const_mul _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => (hi a b).const_mul _)]
  simp only [integral_const_mul]

theorem finiteComplex_l2_integral_comparison
    {A X Y : Type*} [Fintype A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (c : A → ℂ) (f : A → X → ℂ) (g : A → Y → ℂ)
    (hfi : ∀ a b, Integrable (fun x => f a x * star (f b x)) μ)
    (hgi : ∀ a b, Integrable (fun y => g a y * star (g b y)) ν) {ε : ℝ}
    (hpair : ∀ a b, ‖(∫ x, f a x * star (f b x) ∂μ) -
      ∫ y, g a y * star (g b y) ∂ν‖ ≤ ε) :
    |(∫ x, ‖∑ a, c a * f a x‖ ^ 2 ∂μ) -
      ∫ y, ‖∑ a, c a * g a y‖ ^ 2 ∂ν| ≤ (∑ a, ‖c a‖) ^ 2 * ε := by
  have h := finiteComplex_quadratic_error_le c _ _ hpair
  rw [← finiteComplex_norm_sq_integral μ c f hfi,
    ← finiteComplex_norm_sq_integral ν c g hgi,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

theorem complex_square_sub_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℂ)
    (hf : Measurable f) (hg : Measurable g) (Cf Cg : ℝ≥0)
    (hfb : ∀ x, ‖f x‖ ≤ Cf) (hgb : ∀ x, ‖g x‖ ≤ Cg) :
    Integrable (fun x => ‖f x - g x‖ ^ 2) μ := by
  apply Integrable.of_bound ((hf.sub hg).norm.pow_const 2).aestronglyMeasurable
    (((Cf + Cg : ℝ≥0) : ℝ) ^ 2)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hfb x) (hgb x))) 2

theorem complex_sampled_square_perturbation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f fa g : X → ℂ) (F Fa G : Y → ℂ)
    (hf : Measurable f) (hfa : Measurable fa) (hg : Measurable g)
    (hF : Measurable F) (hFa : Measurable Fa) (hG : Measurable G)
    (Cf Cg Ca : ℝ≥0)
    (hfb : ∀ x, ‖fa x‖ ≤ Ca) (hgb : ∀ x, ‖g x‖ ≤ Cg)
    (hFb : ∀ y, ‖F y‖ ≤ Cf) (hGb : ∀ y, ‖G y‖ ≤ Cg)
    {δ E ε : ℝ} (ha : ∀ x, ‖f x - fa x‖ ≤ δ)
    (hA : ∀ y, ‖F y - Fa y‖ ≤ δ)
    (hL1 : (∫ y, ‖F y - G y‖ ∂ν) ≤ E)
    (hsample : |(∫ x, ‖fa x - g x‖ ^ 2 ∂μ) - (∫ y, ‖Fa y - G y‖ ^ 2 ∂ν)| ≤ ε) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 6 * δ ^ 2 + 4 * (Cf + Cg : ℝ≥0) * E + 2 * ε := by
  have hi := complex_square_sub_integrable ν F G hF hG Cf Cg hFb hGb
  have hsq := complex_model_l2_le_of_l1 ν F G hF hG Cf Cg hFb hGb hL1
  have happrox := complex_square_integral_uniform_perturbation ν F Fa G hFa hG
    (fun y => by simpa only [norm_sub_rev] using hA y) hi hsq
  have he : (∫ x, ‖fa x - g x‖ ^ 2 ∂μ) ≤
      2 * δ ^ 2 + 2 * ((Cf + Cg : ℝ≥0) * E) + ε := by
    have ht := (le_abs_self ((∫ x, ‖fa x - g x‖ ^ 2 ∂μ) -
      (∫ y, ‖Fa y - G y‖ ^ 2 ∂ν))).trans hsample
    linarith
  have hs := complex_square_integral_uniform_perturbation μ fa f g hf hg ha
    (complex_square_sub_integrable μ fa g hfa hg Ca Cg hfb hgb) he
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CoefficientUniformPerturbationSampling
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_coefficient_ambient_cover_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (L B : ℝ≥0) (_hf : LipschitzWith L f) (_hb : ∀ y, ‖f y‖ ≤ B)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q)
    (_hLQ : (L : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) * B ≤ Real.exp P),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        f (coefficientAmbientTorus U (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ))))) -
      (∫ x, f (coefficientAmbientTorus U x) ∂μ)‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_cover_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U _ _ μ _ _ p hp hm q hq hqP stride hs R S ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f L B hf hb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP
  obtain ⟨F, inst, frequency, coeff, _, hfreq, hcoeff, happ⟩ :=
    exists_ambient_torus_fourier_approximation f L B hf hb hη hQ hdim hLQ hηQ
  let _ := inst
  have hcont : Continuous (coefficientAmbientTorus (K := K) U) := by
    apply continuous_pi
    intro a
    exact (continuous_apply a.2).comp ((subspaceAmbientTorus_continuous (U a.1.1)).comp
      ((continuous_apply a.1).comp (coefficientCoordinateTorus_continuous U)))
  have hi : Integrable (fun x => f (coefficientAmbientTorus U x)) μ :=
    Integrable.of_bound (hf.continuous.comp hcont).measurable.aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun x => hb _))
  have he (x) : ‖f (coefficientAmbientTorus U x) - coefficientTorusFourierSum U
      (fun a => coefficientSlotFrequency (fun s i => frequency a ⟨s,i⟩)) coeff x‖ ≤ η := by
    simpa only [coefficientAmbientTorus_character, coefficientTorusFourierSum] using happ (coefficientAmbientTorus U x)
  exact hcomparison hP hn hd U μ (Real.exp_nonneg _) hfreqP
    (fun a => coefficientSlotFrequency (fun s i => frequency a ⟨s,i⟩))
    (fun a => coefficientSlotFrequency_bound _ (fun s i => hfreq a ⟨s,i⟩)) coeff
    (mul_nonneg (Real.exp_nonneg _) B.coe_nonneg) hcoeffP hcoeff p hp hm q hq hqP stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    (fun x => f (coefficientAmbientTorus U x)) hi hη.le he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_coefficient_ambient_pair_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (a b D : ℕ) (_ha : 0 < a) (_hb : 0 < b) (_hD : 0 < D) (_hdiv : a * b ∣ D)
    (_hqP : ((a * b : ℕ) : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (Lf Lg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ 1) (_hgb : ∀ y, ‖g y‖ ≤ 1)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q)
    (_hLQ : ((Lf * b + Lg * a : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) ≤ Real.exp P),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (f (coefficientAmbientTorus U (affineCoefficientCoverSample U p _hm a (fun k j => (z (k, j) : ℝ)))) *
          star (g (coefficientAmbientTorus U (affineCoefficientCoverSample U p _hm b (fun k j => (z (k, j) : ℝ))))))) -
      (∫ x, f ((D / a) • coefficientAmbientTorus U x) * star (g ((D / b) • coefficientAmbientTorus U x)) ∂μ)‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_ambient_cover_sampling m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U _ _ _ μ _ _ p hp hm a b D ha hb hD hdiv hqP stride hs R S ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg hf hg hfb hgb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP
  let pair := fun z => f (b • z) * star (g (a • z))
  have hpair := ambient_pair_lipschitz b a f g hf hg hfb hgb
  obtain ⟨hZ, he⟩ := hsample hP hn hd U μ p hp hm (a * b) (Nat.mul_pos ha hb) hqP stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    pair (Lf * b + Lg * a) 1 hpair.1 hpair.2 hη hQ hdim hLQ hηQ hfreqP
    (by simpa only [NNReal.coe_one, mul_one] using hcoeffP)
  have hfa (z : Option K → I → ℝ) :
      b • coefficientAmbientTorus U (affineCoefficientCoverSample U p hm (a * b) z) =
        coefficientAmbientTorus U (affineCoefficientCoverSample U p hm a z) := by
    simpa only [coefficientAmbientTorus_cover, mul_comm b a] using
      congrArg (coefficientAmbientTorus U) (affineCoefficientCoverSample_product_projection U p hm b a hb z)
  have hgb' (z : Option K → I → ℝ) :
      a • coefficientAmbientTorus U (affineCoefficientCoverSample U p hm (a * b) z) =
        coefficientAmbientTorus U (affineCoefficientCoverSample U p hm b z) := by
    simpa only [coefficientAmbientTorus_cover] using
      congrArg (coefficientAmbientTorus U) (affineCoefficientCoverSample_product_projection U p hm a b ha z)
  refine ⟨hZ, ?_⟩
  rw [coefficientAmbient_pair_integral_divisors U μ D a b hD ha hb hdiv f g hf.continuous hg.continuous]
  simpa only [pair, hfa, hgb'] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_coefficient_ambient_square_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    {T : Type*} [Fintype T] (period : T → ℕ) (_hperiod : ∀ t, 0 < period t)
    (D : ℕ) (_hD : 0 < D) (_hdiv : ∀ a b, period a * period b ∣ D)
    (_hqP : ∀ a b, ((period a * period b : ℕ) : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (_hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x)
    (coeff : T → ℂ) (f : T → (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (L : T → ℝ≥0) (_hf : ∀ t, LipschitzWith (L t) (f t)) (_hfb : ∀ t y, ‖f t y‖ ≤ 1)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q)
    (_hLQ : ∀ a b, ((L a * period b + L b * period a : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) ≤ Real.exp P),
    |selectedResidueDensityMass stride G V (fun z =>
        ‖∑ t, coeff t * f t (coefficientAmbientTorus U
          (affineCoefficientCoverSample U p _hm (period t) (fun k j => (z (k,j) : ℝ))))‖ ^ 2) -
      ∫ x, ‖∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U x)‖ ^ 2 ∂μ| ≤
        (∑ t, ‖coeff t‖) ^ 2 * (2 * η + ε) := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_ambient_pair_sampling m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U _ _ _ μ _ _ p hp hm T _ period hperiod D hD hdiv hqP
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    hZ coeff f L hf hfb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP
  let law := selectedResidueSmoothPMF stride G V hV hZ
  let sampled := fun t (z : Option K × I → ℤ) => f t (coefficientAmbientTorus U
    (affineCoefficientCoverSample U p hm (period t) (fun k j => (z (k,j) : ℝ))))
  let reference := fun t (x : CoefficientTorus (K := K) U) =>
    f t ((D / period t) • coefficientAmbientTorus U x)
  have hsb (t z) : ‖sampled t z‖ ≤ 1 := hfb t _
  have hrb (t z) : ‖reference t z‖ ≤ 1 := hfb t _
  have hrc (t) : Continuous (reference t) :=
    (hf t).continuous.comp ((coefficientAmbientTorus_continuous U).nsmul (D / period t))
  have hsi (a b) : Integrable (fun z => sampled a z * star (sampled b z)) law.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by
        rw [norm_mul, norm_star]
        exact (mul_le_mul (hsb a z) (hsb b z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)))
  have hri (a b) : Integrable (fun z => reference a z * star (reference b z)) μ :=
    Integrable.of_bound ((hrc a).mul (hrc b).star).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by
        rw [norm_mul, norm_star]
        exact (mul_le_mul (hrb a z) (hrb b z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)))
  have hpair (a b) : ‖(∫ z, sampled a z * star (sampled b z) ∂law.toMeasure) -
      ∫ z, reference a z * star (reference b z) ∂μ‖ ≤ 2 * η + ε := by
    obtain ⟨_, he⟩ := hsample hP hn hd U μ p hp hm (period a) (period b) D
      (hperiod a) (hperiod b) hD (hdiv a b) (hqP a b) stride hs
      hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
      (f a) (f b) (L a) (L b) (hf a) (hf b) (hfb a) (hfb b)
      hη hQ hdim (hLQ a b) hηQ hfreqP hcoeffP
    rw [PMF.integral_eq_tsum law _ (hsi a b)]
    simpa only [Complex.real_smul] using he
  have hbound (z) : ‖∑ t, coeff t * sampled t z‖ ≤ ∑ t, ‖coeff t‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hsb t z)
  have hi : Integrable (fun z => ‖∑ t, coeff t * sampled t z‖ ^ 2) law.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((∑ t, ‖coeff t‖) ^ 2)
      (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2))
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hi]
  exact finiteComplex_l2_integral_comparison law.toMeasure μ coeff sampled reference hsi hri hpair

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

set_option maxHeartbeats 600000 in
theorem exists_coefficient_ambient_l1_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q)
    (_hLQ : ((Lf + Lg : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) * (Cf + Cg : ℝ≥0) ≤ Real.exp P)
    {E : ℝ} (_hmass : (∫ x, ‖f (coefficientAmbientTorus U x) -
      g (coefficientAmbientTorus U x)‖ ∂μ) ≤ E),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        ‖f (coefficientAmbientTorus U (affineCoefficientCoverSample U p _hm q
          (fun k j => (z (k,j) : ℝ)))) -
          g (coefficientAmbientTorus U (affineCoefficientCoverSample U p _hm q
            (fun k j => (z (k,j) : ℝ))))‖) ≤ E + 2 * η + ε := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_ambient_cover_sampling m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U _ _ μ _ _ p hp hm q hq hqP stride hs R S ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP E hmass
  let error := fun z => ‖f z - g z‖
  have hl : LipschitzWith (Lf + Lg) error := by
    simpa only [one_mul, Function.comp_def, Pi.sub_apply] using
      lipschitzWith_one_norm.comp (hf.sub hg)
  have hb (z) : error z ≤ (Cf + Cg : ℝ≥0) :=
    (norm_sub_le _ _).trans (add_le_add (hfb z) (hgb z))
  have hlc : LipschitzWith (Lf + Lg) (fun z => (error z : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Complex.isometry_ofReal.dist_eq]
    exact hl.dist_le_mul z w
  have hbc (z) : ‖(error z : ℂ)‖ ≤ (Cf + Cg : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ error z from norm_nonneg _)]
    exact hb z
  obtain ⟨hZ, he⟩ := hsample hP hn hd U μ p hp hm q hq hqP stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    (fun z => (error z : ℂ)) (Lf + Lg) (Cf + Cg) hlc hbc hη hQ hdim hLQ hηQ hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  let law := selectedResidueSmoothPMF stride G V hV hZ
  let sample := fun z : Option K × I → ℤ =>
    error (coefficientAmbientTorus U (affineCoefficientCoverSample U p hm q
      (fun k j => (z (k,j) : ℝ))))
  have hi : Integrable sample law.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Cf + Cg : ℝ≥0)
      (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hb _))
  have he' : ‖(∫ z, (sample z : ℂ) ∂law.toMeasure) -
      ∫ x, (error (coefficientAmbientTorus U x) : ℂ) ∂μ‖ ≤ 2 * η + ε := by
    rw [PMF.integral_eq_tsum law (fun z => (sample z : ℂ)) hi.ofReal]
    simpa only [Complex.real_smul] using he
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he'
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hi]
  have hle := (le_abs_self _).trans he'
  linarith only [hle, hmass]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_coefficient_ambient_perturbation_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    {T : Type*} [Fintype T] (period : T → ℕ) (_hperiod : ∀ t, 0 < period t)
    (D : ℕ) (_hD : 0 < D) (_hdiv : ∀ a b, period a * period b ∣ D)
    (_hqP : ∀ a b, ((period a * period b : ℕ) : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (_hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x)
    (coeff : T → ℂ) (f : T → (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (L : T → ℝ≥0) (_hf : ∀ t, LipschitzWith (L t) (f t)) (_hfb : ∀ t y, ‖f t y‖ ≤ 1)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q)
    (_hLQ : ∀ a b, ((L a * period b + L b * period a : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) ≤ Real.exp P)
    (actual : (Option K × I → ℤ) → ℂ)
    (reference : CoefficientTorus (K := K) U → ℂ)
    (_href : Integrable (fun z => ‖reference z‖ ^ 2) μ)
    {δ E : ℝ} (_hδ : 0 ≤ δ) (_hE : (∫ z, ‖reference z‖ ^ 2 ∂μ) ≤ E)
    (_hactual : ∀ z, ‖actual z - ∑ t, coeff t * f t (coefficientAmbientTorus U
      (affineCoefficientCoverSample U p _hm (period t) (fun k j => (z (k,j) : ℝ))))‖ ≤ δ)
    (_hreference : ∀ z, ‖reference z - ∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U z)‖ ≤ δ),
    selectedResidueDensityMass stride G V (fun z => ‖actual z‖ ^ 2) ≤
      6 * δ ^ 2 + 4 * E + 2 * (∑ t, ‖coeff t‖) ^ 2 * (2 * η + ε) := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_ambient_square_sampling m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U _ _ _ μ _ _ p hp hm T _ period hperiod D hD hdiv hqP
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    hZ coeff f L hf hfb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP
    actual reference href δ E hδ hE hactual hreference
  let law := selectedResidueSmoothPMF stride G V hV hZ
  let sampled := fun (z : Option K × I → ℤ) => ∑ t, coeff t * f t (coefficientAmbientTorus U
    (affineCoefficientCoverSample U p hm (period t) (fun k j => (z (k,j) : ℝ))))
  let referenceSum := fun z : CoefficientTorus (K := K) U =>
    ∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U z)
  have hrc : Continuous referenceSum := continuous_finsetSum _ (fun t _ =>
    continuous_const.mul ((hf t).continuous.comp ((coefficientAmbientTorus_continuous U).nsmul _)))
  have hbound (z) : ‖sampled z‖ ≤ ∑ t, ‖coeff t‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hfb t _)
  have hi : Integrable (fun z => ‖sampled z‖ ^ 2) law.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((∑ t, ‖coeff t‖) ^ 2)
      (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2))
  have hai : Integrable (fun z => ‖actual z‖ ^ 2) law.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      ((δ + ∑ t, ‖coeff t‖) ^ 2)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖actual z‖ ≤ ‖actual z - sampled z‖ + ‖sampled z‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (hactual z) (hbound z)
  have he := hsample hP hn hd U μ p hp hm period hperiod D hD hdiv hqP
    stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth hZ
    coeff f L hf hfb hη hQ hdim hLQ hηQ hfreqP hcoeffP
  change |selectedResidueDensityMass stride G V (fun z => ‖sampled z‖ ^ 2) -
    ∫ z, ‖referenceSum z‖ ^ 2 ∂μ| ≤ _ at he
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hi] at he
  have hr := complex_square_integral_uniform_perturbation μ reference referenceSum (fun _ => 0)
    hrc.measurable measurable_const
    (fun z => by simpa only [norm_sub_rev] using hreference z)
    (by simpa only [sub_zero] using href) (by simpa only [sub_zero] using hE)
  simp only [sub_zero] at hr
  have hsamp : (∫ z, ‖sampled z‖ ^ 2 ∂law.toMeasure) ≤
      2 * δ ^ 2 + 2 * E + (∑ t, ‖coeff t‖) ^ 2 * (2 * η + ε) := by
    have ht := (le_abs_self _).trans he
    linarith
  have ha := complex_square_integral_uniform_perturbation law.toMeasure sampled actual (fun _ => 0)
    (measurable_of_countable _) measurable_const hactual
    (by simpa only [sub_zero] using hi) (by simpa only [sub_zero] using hsamp)
  simp only [sub_zero] at ha
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hai]
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

noncomputable def coefficientSquareInputBudget {A : Type*} [Semiring A] (P : A) : A :=
  let Q := 2 * P + 4
  2 * Q * (2 * Q + 2) ^ 4 + 2 * P + 4

theorem exists_coefficient_uniform_square_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ}, 0 ≤ P → (Fintype.card I : ℝ) ≤ P →
    (Fintype.card (Option K × I) : ℝ) ≤ P →
    (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ P →
    ∀ (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
    (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
    ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {T : Type*} [Fintype T] (period : T → ℕ), (∀ t, 0 < period t) →
    (∀ t, (period t : ℝ) ≤ Real.exp P) →
    ∀ (D : ℕ), 0 < D → (∀ a b, period a * period b ∣ D) →
    ∀ (stride : I → ℕ), (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp P) →
    ∀ {R ρ ε : ℝ}, 0 < ρ → 0 < ε → 1 / ρ ≤ Real.exp P → 1 / ε ≤ Real.exp P →
    ∀ (H : I → ℝ), (∀ i, Real.exp ((P + A) ^ A) ≤ H i) →
    (∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j)) →
    Real.exp ((P + A) ^ A) ≤ R →
    ∀ (G : Finset (ColumnResiduePattern (Option K) I stride)), G.Nonempty →
    ∀ (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z), (∀ z, ρ * H z.2 ≤ V z) →
    (0 < ∑' z, selectedResidueSmoothWeight stride G V z) →
    ∀ (coeff : T → ℂ) (f : T → (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (L : T → ℝ≥0), (∀ t, LipschitzWith (L t) (f t)) → (∀ t z, ‖f t z‖ ≤ 1) →
    (∀ t, (L t : ℝ) ≤ Real.exp P) →
    |selectedResidueDensityMass stride G V (fun z =>
      ‖∑ t, coeff t * f t (coefficientAmbientTorus U (affineCoefficientCoverSample U p hm (period t)
        (fun k j => (z (k,j) : ℝ))))‖ ^ 2) -
      ∫ z, ‖∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U z)‖ ^ 2 ∂μ| ≤
      (∑ t, ‖coeff t‖) ^ 2 * ε := by
  obtain ⟨A₀, _, hsample⟩ := exists_coefficient_ambient_square_sampling m
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    ((coefficientSquareInputBudget (Polynomial.X : Polynomial ℕ) + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd hdim U _ _ _ μ _ _ p hp hm T _ period hperiod hperiodP D hD hdiv
    stride hs hstride R ρ ε hρ hε hρP hεP H hsize hrank hR G hG V hV hwidth hZ coeff f L hf hfb hLP
  let Q := 2 * P + 4
  let B := coefficientSquareInputBudget P
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPQ : P ≤ Q := by dsimp [Q]; linarith
  have hBeq : B = 2 * Q * (2 * Q + 2) ^ 4 + Q := by
    dsimp only [B, coefficientSquareInputBudget, Q]
    ring
  have hQB : Q ≤ B := by
    rw [hBeq]
    exact le_add_of_nonneg_left (by positivity)
  have hPB : P ≤ B := hPQ.trans hQB
  have hB : 0 ≤ B := hP.trans hPB
  have hePB := Real.exp_le_exp.mpr hPB
  have hfreq : (2 * Q + 2) ^ 4 ≤ B := by
    have hQ1 : 1 ≤ 2 * Q := by dsimp [Q]; linarith
    have hh := mul_le_mul_of_nonneg_right hQ1 (pow_nonneg (by linarith : 0 ≤ 2 * Q + 2) 4)
    dsimp [B, coefficientSquareInputBudget] at *
    dsimp [Q] at *
    nlinarith
  have hcoeff : 2 * Q * (2 * Q + 2) ^ 4 ≤ B := by
    rw [hBeq]
    exact le_add_of_nonneg_right hQ
  have hcost : (B + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [B, coefficientSquareInputBudget, Polynomial.eval₂_pow] using hbudget P hP
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hi4 : 1 / (ε / 4) ≤ Real.exp Q := by
    calc
      _ = 4 * (1 / ε) := by ring
      _ ≤ Real.exp 4 * Real.exp P := mul_le_mul h4 hεP (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 + P) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [Q]; linarith)
  have hi2 : 1 / (ε / 2) ≤ Real.exp B := by
    have hh : 1 / (ε / 2) ≤ 1 / (ε / 4) := by
      rw [one_div_div, one_div_div]
      exact div_le_div_of_nonneg_right (by norm_num) hε.le
    exact hh.trans (hi4.trans (Real.exp_le_exp.mpr hQB))
  have hpair (a b) : ((period a * period b : ℕ) : ℝ) ≤ Real.exp B := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul (hperiodP a) (hperiodP b) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [Q] at hQB; linarith)
  have hpairL (a b) : ((L a * period b + L b * period a : ℝ≥0) : ℝ) ≤ Real.exp Q := by
    have h1 := mul_le_mul (hLP a) (hperiodP b) (Nat.cast_nonneg _) (Real.exp_pos _).le
    have h2 := mul_le_mul (hLP b) (hperiodP a) (Nat.cast_nonneg _) (Real.exp_pos _).le
    calc
      _ ≤ 2 * (Real.exp P * Real.exp P) := by simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]; linarith
      _ ≤ Real.exp 4 * Real.exp (2 * P) := by
        rw [show Real.exp (2 * P) = Real.exp P * Real.exp P by rw [← Real.exp_add]; congr 1; ring]
        gcongr
        linarith
      _ = Real.exp Q := by rw [← Real.exp_add]; congr 1; dsimp [Q]; ring
  have hh := hsample hB (hn.trans hPB) (hd.trans hPB) U μ p hp hm period hperiod D hD hdiv hpair
    stride hs (Real.exp_pos P).le hePB hρ (by positivity : 0 < ε / 2) (hρP.trans hePB) hi2 hstride
    H (fun i => (Real.exp_le_exp.mpr hcost).trans (hsize i)) hrank
    ((Real.exp_le_exp.mpr hcost).trans hR) G hG V hV hwidth hZ coeff f L hf hfb
    (by positivity : 0 < ε / 4) hQ (hdim.trans hPQ) hpairL
    (by simpa only [one_div] using hi4) (Real.exp_le_exp.mpr hfreq) (Real.exp_le_exp.mpr hcoeff)
  convert hh using 1
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_coefficient_uniform_perturbation_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ}, 0 ≤ P → (Fintype.card I : ℝ) ≤ P →
    (Fintype.card (Option K × I) : ℝ) ≤ P →
    (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ P →
    ∀ (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
    (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
    ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {T : Type*} [Fintype T] (period : T → ℕ), (∀ t, 0 < period t) →
    (∀ t, (period t : ℝ) ≤ Real.exp P) →
    ∀ (D : ℕ), 0 < D → (∀ a b, period a * period b ∣ D) →
    ∀ (stride : I → ℕ), (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp P) →
    ∀ {R ρ ε : ℝ}, 0 < ρ → 0 < ε → 1 / ρ ≤ Real.exp P → 1 / ε ≤ Real.exp P →
    ∀ (H : I → ℝ), (∀ i, Real.exp ((P + A) ^ A) ≤ H i) →
    (∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j)) →
    Real.exp ((P + A) ^ A) ≤ R →
    ∀ (G : Finset (ColumnResiduePattern (Option K) I stride)), G.Nonempty →
    ∀ (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z), (∀ z, ρ * H z.2 ≤ V z) →
    (0 < ∑' z, selectedResidueSmoothWeight stride G V z) →
    ∀ (coeff : T → ℂ) (f : T → (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (L : T → ℝ≥0), (∀ t, LipschitzWith (L t) (f t)) → (∀ t z, ‖f t z‖ ≤ 1) →
    (∀ t, (L t : ℝ) ≤ Real.exp P) →
    ∀ (actual : (Option K × I → ℤ) → ℂ)
    (reference : CoefficientTorus (K := K) U → ℂ),
    Integrable (fun z => ‖reference z‖ ^ 2) μ →
    ∀ {δ E : ℝ}, (∫ z, ‖reference z‖ ^ 2 ∂μ) ≤ E →
    (∀ z, ‖actual z - ∑ t, coeff t * f t (coefficientAmbientTorus U
      (affineCoefficientCoverSample U p hm (period t) (fun k j => (z (k,j) : ℝ))))‖ ≤ δ) →
    (∀ z, ‖reference z - ∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U z)‖ ≤ δ) →
    selectedResidueDensityMass stride G V (fun z => ‖actual z‖ ^ 2) ≤
      6 * δ ^ 2 + 4 * E + 2 * (∑ t, ‖coeff t‖) ^ 2 * ε := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_uniform_square_sampling m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd hdim U _ _ _ μ _ _ p hp hm T _ period hperiod hperiodP D hD hdiv
    stride hs hstride R ρ ε hρ hε hρP hεP H hsize hrank hR G hG V hV hwidth hZ coeff f L hf hfb hLP
    actual reference href δ E hE hactual hreference
  let law := selectedResidueSmoothPMF stride G V hV hZ
  let sampled := fun (z : Option K × I → ℤ) => ∑ t, coeff t * f t (coefficientAmbientTorus U
    (affineCoefficientCoverSample U p hm (period t) (fun k j => (z (k,j) : ℝ))))
  let referenceSum := fun z : CoefficientTorus (K := K) U =>
    ∑ t, coeff t * f t ((D / period t) • coefficientAmbientTorus U z)
  have hrc : Continuous referenceSum := continuous_finsetSum _ (fun t _ =>
    continuous_const.mul ((hf t).continuous.comp ((coefficientAmbientTorus_continuous U).nsmul _)))
  have hbound (z) : ‖sampled z‖ ≤ ∑ t, ‖coeff t‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hfb t _)
  have hi : Integrable (fun z => ‖sampled z‖ ^ 2) law.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((∑ t, ‖coeff t‖) ^ 2)
      (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2))
  have hai : Integrable (fun z => ‖actual z‖ ^ 2) law.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      ((δ + ∑ t, ‖coeff t‖) ^ 2)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖actual z‖ ≤ ‖actual z - sampled z‖ + ‖sampled z‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (hactual z) (hbound z)
  have he := hsample hP hn hd hdim U μ p hp hm period hperiod hperiodP D hD hdiv
    stride hs hstride hρ hε hρP hεP H hsize hrank hR G hG V hV hwidth hZ coeff f L hf hfb hLP
  change |selectedResidueDensityMass stride G V (fun z => ‖sampled z‖ ^ 2) -
    ∫ z, ‖referenceSum z‖ ^ 2 ∂μ| ≤ _ at he
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hi] at he
  have hr := complex_square_integral_uniform_perturbation μ reference referenceSum (fun _ => 0)
    hrc.measurable measurable_const
    (fun z => by simpa only [norm_sub_rev] using hreference z)
    (by simpa only [sub_zero] using href) (by simpa only [sub_zero] using hE)
  simp only [sub_zero] at hr
  have hsamp : (∫ z, ‖sampled z‖ ^ 2 ∂law.toMeasure) ≤
      2 * δ ^ 2 + 2 * E + (∑ t, ‖coeff t‖) ^ 2 * ε := by
    have ht := (le_abs_self _).trans he
    linarith
  have ha := complex_square_integral_uniform_perturbation law.toMeasure sampled actual (fun _ => 0)
    (measurable_of_countable _) measurable_const hactual
    (by simpa only [sub_zero] using hi) (by simpa only [sub_zero] using hsamp)
  simp only [sub_zero] at ha
  rw [selectedResidueDensityMass_integral stride G V hV hZ _ hai]
  linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseSubboxCost
noncomputable section
namespace OAI

section

namespace Erdos3

theorem IsDenseCommonStrideBox.of_large_subbox {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → ℕ} {p : ℝ} {A B : Finset (I → ℤ)} (hB : IsDenseCommonStrideBox N p B)
    (hshape : ∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ),
      0 < m ∧ (∀ i, 0 < H i) ∧ A = commonStrideBox c m H)
    (hsub : A ⊆ B) (hloss : 2 * (1 - (A.card : ℝ) / B.card) ≤ 1) :
    IsDenseCommonStrideBox N (p + 1) A := by
  obtain ⟨c, m, H, hm, hH, hBsub, hBdense, rfl⟩ := hB
  obtain ⟨c', m', H', hm', hH', rfl⟩ := hshape
  have haxis (i : I) : (integerProgressionSupport (c i) m (H i)).Nonempty :=
    Finset.card_pos.mp (by simpa only [card_integerProgressionSupport _ _ _ hm] using hH i)
  have haxis' (i : I) : (integerProgressionSupport (c' i) m' (H' i)).Nonempty :=
    Finset.card_pos.mp (by simpa only [card_integerProgressionSupport _ _ _ hm'] using hH' i)
  refine ⟨c', m', H', hm', hH', ?_, ?_, rfl⟩
  · intro i
    exact (piFinset_axis_subset _ _ haxis' hsub i).trans (hBsub i)
  · intro i
    have hi := piFinset_card_ratio_le_axis _ _ haxis' haxis hsub i
    simp only [card_integerProgressionSupport _ _ _ hm, card_integerProgressionSupport _ _ _ hm'] at hi
    have hhalf : (1 / 2 : ℝ) ≤ (H' i : ℝ) / H i := by
      change ((commonStrideBox c' m' H').card : ℝ) / (commonStrideBox c m H).card ≤ _ at hi
      linarith
    have hlen : (H i : ℝ) ≤ 2 * H' i := by
      have ht := (le_div_iff₀ (by exact_mod_cast hH i : (0 : ℝ) < H i)).mp hhalf
      linarith
    have he : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
      simpa only [show -(p + 1) = -p - 1 by ring] using exp_sub_one_le_half_exp (-p)
    have hmul := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (N i))
    nlinarith [hBdense i]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SampledFullboxDetectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem natPolynomial_eval_mono_nonneg (P : Polynomial ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    P.eval₂ (Nat.castRingHom ℝ) p ≤ P.eval₂ (Nat.castRingHom ℝ) q := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp hpq n) (Nat.cast_nonneg _))

def sampledFullboxDetectionLog (s C n : ℕ) (p q : ℝ) : ℝ :=
  (5 * p + 20) * n + p + q + 2 + (2 ^ (s + 2) : ℕ) *
    denseBoxGowersTransferCost s n (p + 1) ((q + C) ^ C)

theorem exists_sampledFullboxDetection_budget (s C : ℕ) (P : Polynomial ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (p q : ℝ) (n : ℕ), 0 ≤ p → 0 ≤ q →
      (n : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q →
      sampledFullboxDetectionLog s C n p q ≤ (p + q + K) ^ K := by
  let X : Polynomial ℕ := Polynomial.X
  let H : Polynomial ℕ := (X + Polynomial.C C) ^ C
  let D : Polynomial ℕ := (H + (2 * X + 8) * P + 1) *
    (Polynomial.C (2 ^ (s + 2)) * P + 1) + (P + 3) * P
  let F : Polynomial ℕ := (5 * X + 20) * P + 2 * X + 2 + Polynomial.C (2 ^ (s + 2)) * D
  obtain ⟨K, hK, hbound⟩ := exists_natPolynomial_eval_budget F
  refine ⟨K, hK, ?_⟩
  intro p q n hp hq hn
  have hpq : 0 ≤ p + q := add_nonneg hp hq
  have hq' : q ≤ p + q := le_add_of_nonneg_left hp
  have hp' : p ≤ p + q := le_add_of_nonneg_right hq
  have hn' := hn.trans (natPolynomial_eval_mono_nonneg P hq hq')
  have hR := natPolynomial_eval_nonneg P hpq
  apply le_trans _ (hbound (p + q) hpq)
  dsimp only [sampledFullboxDetectionLog, denseBoxGowersTransferCost, F, D, H, X]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_one, Nat.coe_castRingHom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  have hbase : (q + C) ^ C ≤ (p + q + C) ^ C :=
    pow_le_pow_left₀ (by positivity) (by linarith) C
  have ha : (5 * p + 20) * n + p + q + 2 ≤
      (5 * (p + q) + 20) * P.eval₂ (Nat.castRingHom ℝ) (p + q) + 2 * (p + q) + 2 := by
    have hprod : (5 * p + 20) * n ≤
        (5 * (p + q) + 20) * P.eval₂ (Nat.castRingHom ℝ) (p + q) := by gcongr
    linarith
  have hb : ((q + C) ^ C + (2 * (p + 1) + 6) * n + 1) *
      ((2 ^ (s + 2) : ℕ) * n + 1) + ((n + 3) * n : ℕ) ≤
      ((p + q + C) ^ C + (2 * (p + q) + 8) * P.eval₂ (Nat.castRingHom ℝ) (p + q) + 1) *
        ((2 ^ (s + 2) : ℕ) * P.eval₂ (Nat.castRingHom ℝ) (p + q) + 1) +
          (P.eval₂ (Nat.castRingHom ℝ) (p + q) + 3) * P.eval₂ (Nat.castRingHom ℝ) (p + q) := by
    push_cast
    rw [show 2 * (p + 1) + 6 = 2 * p + 8 by ring]
    gcongr
  have hb' := hb
  push_cast at hb'
  exact add_le_add ha (mul_le_mul_of_nonneg_left hb' (by positivity))

theorem sampledFullboxDetection_exp_lower (s C n : ℕ) (p q α : ℝ)
    (hα : Real.exp (-q) ≤ α / 4) :
    Real.exp (-sampledFullboxDetectionLog s C n p q) ≤
      (Real.exp (-((5 * p + 20) * n + p + 2)) * (α / 2)) *
        Real.exp (-denseBoxGowersTransferCost s n (p + 1) ((q + C) ^ C)) ^ (2 ^ (s + 2)) := by
  have hhalf : Real.exp (-q) ≤ α / 2 := by linarith [Real.exp_pos (-q)]
  calc
    _ = (Real.exp (-((5 * p + 20) * n + p + 2)) * Real.exp (-q)) *
        Real.exp (-denseBoxGowersTransferCost s n (p + 1) ((q + C) ^ C)) ^ (2 ^ (s + 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold sampledFullboxDetectionLog
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf (Real.exp_nonneg _)) (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SampledDenseCommonBox
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_dense_common_sampled_box {Ω T X I : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    (e : T → I → ℤ) (he : Function.Injective e) {p : ℝ} (hp : 0 ≤ p) (N : I → ℕ)
    (hslice : ∀ z j, IsDenseCommonStrideBox N p ((S z j).image e))
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1)
    {α ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hlarge : ε + Fintype.card I * Real.exp (-p) + ρ < α)
    (hsmall : Fintype.card I * Real.exp (-p) ≤ 1)
    (hmean : α ≤ sampledSliceSeminorm μ F S w v) :
    ∃ A : Finset T, A.Nonempty ∧ IsDenseCommonStrideBox N (p + 1) (A.image e) ∧
      ∃ G : Finset Ω, ∃ j : ∀ z, J z,
        Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) *
          (α - ε - Fintype.card I * Real.exp (-p) - ρ) ≤ μ.mass G ∧
        ∀ z ∈ G, A ⊆ S z (j z) ∧
          2 * (1 - (A.card : ℝ) / (S z (j z)).card) ≤ Fintype.card I * Real.exp (-p) ∧
          ρ ≤ ‖𝔼 t ∈ A, v (F z t) * w z (j z) t‖ := by
  obtain ⟨A, hAn, hshape, G, j, hmass, hlocal⟩ := exists_common_sampled_box μ F S w e he hp N
    hslice hw v hv hε hρ hlarge hmean
  have hpos : 0 < μ.mass G := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by linarith)) hmass
  have hGn : G.Nonempty := by
    by_contra h
    have hz : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hz, FiniteProbabilityWeights.mass, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨z, hz⟩ := hGn
  refine ⟨A, hAn, ?_, G, j, hmass, hlocal⟩
  apply (hslice z (j z)).of_large_subbox hshape (Finset.image_subset_image (hlocal z hz).1)
  simpa only [Finset.card_image_of_injective _ he] using ((hlocal z hz).2.1.trans hsmall)

theorem exists_dense_common_sampled_box_of_seminorm {Ω T X I : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    (e : T → I → ℤ) (he : Function.Injective e) {p : ℝ} (hp : 0 ≤ p) (N : I → ℕ)
    (hslice : ∀ z j, IsDenseCommonStrideBox N p ((S z j).image e))
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1)
    {α : ℝ} (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card I * Real.exp (-p) ≤ α / 8)
    (hmean : α ≤ sampledSliceSeminorm μ F S w v) :
    ∃ A : Finset T, A.Nonempty ∧ IsDenseCommonStrideBox N (p + 1) (A.image e) ∧
      ∃ G : Finset Ω, ∃ j : ∀ z, J z,
        Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) * (α / 2) ≤ μ.mass G ∧
        ∀ z ∈ G, A ⊆ S z (j z) ∧ α / 4 ≤ ‖𝔼 t ∈ A, v (F z t) * w z (j z) t‖ := by
  obtain ⟨A, hAn, hAdense, G, j, hmass, hlocal⟩ := exists_dense_common_sampled_box μ F S w
    e he hp N hslice hw v hv (show 0 < α / 8 by positivity) (show 0 ≤ α / 4 by positivity)
    (show α / 8 + Fintype.card I * Real.exp (-p) + α / 4 < α by linarith)
    (show Fintype.card I * Real.exp (-p) ≤ 1 by linarith) hmean
  refine ⟨A, hAn, hAdense, G, j, ?_, fun z hz => ⟨(hlocal z hz).1, (hlocal z hz).2.2⟩⟩
  exact (mul_le_mul_of_nonneg_left (by linarith : α / 2 ≤
    α - α / 8 - Fintype.card I * Real.exp (-p) - α / 4) (Real.exp_nonneg _)).trans hmass

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ComplexDensityScaledQuadrature
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators

theorem density_complex_test_lipschitz {X : Type*} [PseudoMetricSpace X]
    (g : X → ℝ) (φ : X → ℂ) (C L K : ℝ≥0)
    (hg : LipschitzWith L g) (hφ : LipschitzWith K φ)
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    LipschitzWith (L + C * K) (fun x => (g x : ℂ) * φ x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have hg' : ‖(g x : ℂ) - g y‖ ≤ (L : ℝ) * dist x y := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] using hg.dist_le_mul x y
  have hφ' : ‖φ x - φ y‖ ≤ (K : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hφ.dist_le_mul x y
  calc
    _ = ‖((g x : ℂ) - g y) * φ x + (g y : ℂ) * (φ x - φ y)‖ := by congr 1; ring
    _ ≤ ‖((g x : ℂ) - g y) * φ x‖ + ‖(g y : ℂ) * (φ x - φ y)‖ := norm_add_le _ _
    _ ≤ ((L : ℝ) * dist x y) * 1 + C * ((K : ℝ) * dist x y) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul hg' (hbound x) (norm_nonneg _) (by positivity))
        (mul_le_mul (hcap y) hφ' (norm_nonneg _) C.coe_nonneg)
    _ = _ := by push_cast; ring

theorem scaledRectangular_density_complex_test_quadrature {J : Type*} [Fintype J]
    (g : (J → ℝ) → ℝ) (φ : (J → ℝ) → ℂ) (C L K : ℝ≥0)
    (hg : LipschitzWith L g) (hφ : LipschitzWith K φ)
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (c T : J → ℝ) {q : ℝ} (hq : 0 < q)
    (hT : ∀ j, 0 < T j) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hmesh : ∀ j, q / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖((q ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
        (∑' z : J → ℤ,
          (g (fun j => (c j + q * z j) / T j) : ℂ) *
            φ (fun j => (c j + q * z j) / T j)) -
        ∫ x, φ x ∂realDensityMeasure volume g‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ := by
  rw [realDensityMeasure_integral_complex volume g hg.continuous.measurable hg0]
  simpa only [NNReal.coe_add, NNReal.coe_mul] using
    scaledRectangular_complex_quadrature (fun x => (g x : ℂ) * φ x)
      (density_complex_test_lipschitz g φ C L K hg hφ hcap hbound)
      c T hq hT hR hδ hδ1 hmesh
      (fun x hx => by rw [hsupport x hx, Complex.ofReal_zero, zero_mul])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CenteredFiniteEventSupport
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure C) (law : C → FiniteProbabilityWeights Ω)
variable (hweight : ∀ x, Measurable (fun c => (law c).weight x))

theorem centeredFinite_event_measurableSet (event : Set (C × Ω))
    (hevent : ∀ x, MeasurableSet {c | (c,x) ∈ event}) : MeasurableSet event := by
  have hm : Measurable (fun z : C × Ω => if z ∈ event then (1 : ℝ) else 0) :=
    measurable_from_prod_countable_left
      (fun x => measurable_const.ite (hevent x) measurable_const)
  have he : event = (fun z : C × Ω => if z ∈ event then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext z
    by_cases hz : z ∈ event <;> simp [hz]
  rw [he]
  exact hm (measurableSet_singleton 1)

include hweight in

theorem centeredFiniteProbabilityMeasure_real_event_of_support [IsProbabilityMeasure μ]
    (event test : Set (C × Ω)) (htest : MeasurableSet test)
    (heq : ∀ c x, 0 < (law c).weight x → ((c,x) ∈ event ↔ (c,x) ∈ test)) :
    (centeredFiniteProbabilityMeasure μ law).real event =
      ∫ c, (law c).mean (fun x => if (c,x) ∈ event then 1 else 0) ∂μ := by
  have hae : event =ᵐ[centeredFiniteProbabilityMeasure μ law] test :=
    (centeredFiniteProbabilityMeasure_ae_positive_weight μ law hweight).mono
      (fun z hz => heq z.1 z.2 hz)
  rw [measureReal_def, measure_congr hae, ← measureReal_def,
    centeredFiniteProbabilityMeasure_real_event μ law hweight test htest]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  unfold FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (law c).weight x = 0
  · simp only [hx, zero_mul]
  · have hpos := lt_of_le_of_ne ((law c).nonneg x) (Ne.symm hx)
    simp only [heq c x hpos]

include hweight in

theorem centeredFiniteProbabilityMeasure_real_event_le_of_support [IsProbabilityMeasure μ]
    (event test : Set (C × Ω)) (htest : MeasurableSet test)
    (heq : ∀ c x, 0 < (law c).weight x → ((c,x) ∈ event ↔ (c,x) ∈ test))
    {ε : ℝ} (hbound : ∀ c, (law c).mean (fun x => if (c,x) ∈ event then 1 else 0) ≤ ε) :
    (centeredFiniteProbabilityMeasure μ law).real event ≤ ε := by
  rw [centeredFiniteProbabilityMeasure_real_event_of_support μ law hweight event test htest heq]
  calc
    _ ≤ ∫ _ : C, ε ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all μ (fun c => (law c).mean_nonneg (fun _ => by split_ifs <;> norm_num))
      · exact integrable_const ε
      · exact ae_of_all μ hbound
    _ = ε := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseCommonStrideCardRatio
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem IsDenseCommonStrideBox.card_ratio {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → ℕ} {p : ℝ} {A : Finset (I → ℤ)} (h : IsDenseCommonStrideBox N p A) :
    ((integerBox N).card : ℝ) / A.card ≤ Real.exp (p * Fintype.card I) := by
  obtain ⟨c, step, H, hstep, hH, _, hdense, rfl⟩ := h
  rw [commonStrideBox_card c hstep H, card_integerBox, Nat.cast_prod, Nat.cast_prod]
  apply (div_le_iff₀ (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hH i)))).mpr
  have haxis (i) : (N i : ℝ) ≤ Real.exp p * H i := by
    calc
      _ = Real.exp p * (Real.exp (-p) * (N i : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdense i) (Real.exp_nonneg _)
  calc
    _ ≤ ∏ i, (Real.exp p * (H i : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => haxis i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      rw [mul_comm (Fintype.card I : ℝ) p]

theorem dense_commonStride_slice_card_ratio {I T : Type*}
    [Fintype I] [DecidableEq I] [Fintype T]
    (e : T → I → ℤ) (he : Function.Injective e) {N : I → ℕ}
    (himage : Finset.univ.image e = integerBox N)
    {p : ℝ} {A : Finset T} (hA : IsDenseCommonStrideBox N p (A.image e)) :
    (Fintype.card T : ℝ) / A.card ≤ Real.exp (p * Fintype.card I) := by
  have hcard : (integerBox N).card = Fintype.card T := by
    rw [← himage, Finset.card_image_of_injective _ he, Finset.card_univ]
  simpa only [hcard, Finset.card_image_of_injective _ he] using hA.card_ratio

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalMajorSliceSites
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem productive_residueSlice_mass_le_sampledSliceSeminorm
    {Ω I X : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {J : Ω → Type*} (law : FiniteProbabilityWeights Ω) (good : Finset Ω)
    (N : I → ℕ) (hN : ∀ i, 0 < N i)
    (q : ∀ z, J z → ℕ) (A : ∀ z j, ResidueBoxSlice N (q z j))
    (physical : Ω → (∀ i, Fin (N i)) → X)
    (weight : ∀ z, J z → (I → ℤ) → ℂ)
    (signal : X → ℂ) (phase : ∀ z, J z → (I → ℤ) → ℂ)
    (cost δ : ℝ)
    (hdense : ∀ z j, IsDenseCommonStrideBox N cost (A z j).integerPoints)
    (hweight : ∀ z j x, ‖weight z j x‖ ≤ 1)
    (hphase : ∀ z j t, t ∈ (A z j).finiteSites →
      signal (physical z t) = phase z j (fun i => ((t i).val : ℤ)))
    (hcorr : ∀ z ∈ good, ∃ j : J z,
      δ ≤ ‖𝔼 x ∈ (A z j).integerPoints, phase z j x * weight z j x‖) :
    δ * law.mass good ≤ sampledSliceSeminorm law physical
      (fun z j => (A z j).finiteSites)
      (fun z j t => weight z j (fun i => ((t i).val : ℤ))) signal := by
  let : Nonempty (∀ i, Fin (N i)) := ⟨fun i => ⟨0, hN i⟩⟩
  apply productive_mass_mul_le_sampledSliceSeminorm law good physical
    (fun z j => (A z j).finiteSites)
    (fun z j t => weight z j (fun i => ((t i).val : ℤ)))
    (fun z j => (A z j).finiteSites_nonempty_of_integerPoints (hdense z j).nonempty)
    (fun z j t => hweight z j (fun i => ((t i).val : ℤ))) signal δ
  intro z hz
  obtain ⟨j, hj⟩ := hcorr z hz
  refine ⟨j, ?_⟩
  have he : (𝔼 t ∈ (A z j).finiteSites,
      signal (physical z t) * weight z j (fun i => ((t i).val : ℤ))) =
      (𝔼 x ∈ (A z j).integerPoints, phase z j x * weight z j x) := by
    calc
      _ = 𝔼 t ∈ (A z j).finiteSites,
          phase z j (fun i => ((t i).val : ℤ)) *
            weight z j (fun i => ((t i).val : ℤ)) := by
        apply Finset.expect_congr rfl
        intro t ht
        rw [hphase z j t ht]
      _ = _ := (A z j).expect_finiteSites (fun x => phase z j x * weight z j x)
  rwa [he]

theorem productive_localMajorSlice_mass_le_sampledSliceSeminorm
    {Ω I X L : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {J : Ω → Type*} (D : RationalFilteredNilmanifold L s d)
    (law : FiniteProbabilityWeights Ω) (good : Finset Ω)
    (N : I → ℕ) (hN : ∀ i, 0 < N i)
    (q : ∀ z, J z → ℕ) (A : ∀ z j, ResidueBoxSlice N (q z j))
    (tests : ∀ z, J z → D.Niltest (fun _ : I => 1))
    (physical : Ω → (∀ i, Fin (N i)) → X)
    (signal : X → ℂ) (phase : ∀ z, J z → (I → ℤ) → ℂ) (cost : ℝ)
    (hdense : ∀ z j, IsDenseCommonStrideBox N cost (A z j).integerPoints)
    (hcap : ∀ z j, ((tests z j).normBound : ℝ) ≤ 1)
    (hphase : ∀ z j t, t ∈ (A z j).finiteSites →
      signal (physical z t) = phase z j (fun i => ((t i).val : ℤ)))
    (hcorr : ∀ z ∈ good, ∃ j : J z,
      (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ (A z j).integerPoints,
        phase z j x * star ((tests z j).eval
          (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x))‖) :
    (9 / 10 : ℝ) * law.mass good ≤ sampledSliceSeminorm law physical
      (fun z j => (A z j).finiteSites)
      (fun z j t => star ((tests z j).eval
        (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j)
          (fun i => ((t i).val : ℤ))))) signal := by
  apply productive_residueSlice_mass_le_sampledSliceSeminorm law good N hN q A physical
    (fun z j x => star ((tests z j).eval
      (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x)))
    signal phase cost (9 / 10) hdense _ hphase hcorr
  intro z j x
  simpa only [norm_star] using ((tests z j).norm_eval_le
    (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x)).trans (hcap z j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueBoxSliceSubtypeSites
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → ℕ} {q : ℕ}

theorem integerPoints_subset_integerBox (A : ResidueBoxSlice N q) :
    A.integerPoints ⊆ integerBox N := by
  classical
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  apply (mem_integerBox N _).mpr
  intro i
  change 0 ≤ ((A.point j i).val : ℤ) ∧ ((A.point j i).val : ℤ) < (N i : ℤ)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (A.point j i).isLt⟩

noncomputable def subtypeSites (A : ResidueBoxSlice N q) : Finset ↥(integerBox N) := by
  classical
  exact Finset.univ.filter (fun x => x.val ∈ A.integerPoints)

@[simp] theorem mem_subtypeSites (A : ResidueBoxSlice N q) (x : integerBox N) :
    x ∈ A.subtypeSites ↔ x.val ∈ A.integerPoints := by
  classical
  simp only [subtypeSites, Finset.mem_filter, Finset.mem_univ, true_and]

theorem subtypeSites_image_val (A : ResidueBoxSlice N q) :
    A.subtypeSites.image Subtype.val = A.integerPoints := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact (A.mem_subtypeSites t).mp ht
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, A.integerPoints_subset_integerBox hx⟩,
      (A.mem_subtypeSites _).mpr hx, rfl⟩

theorem expect_subtypeSites (A : ResidueBoxSlice N q)
    {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : (I → ℤ) → V) :
    (𝔼 t ∈ A.subtypeSites, f t.val) = 𝔼 x ∈ A.integerPoints, f x := by
  classical
  rw [← A.subtypeSites_image_val]
  exact (Finset.expect_image Subtype.val_injective.injOn).symm

theorem subtypeSites_nonempty_of_integerPoints (A : ResidueBoxSlice N q)
    (h : A.integerPoints.Nonempty) : A.subtypeSites.Nonempty := by
  classical
  rw [← A.subtypeSites_image_val, Finset.image_nonempty] at h
  exact h

theorem subtypeSites_nonempty (A : ResidueBoxSlice N q) (hA : ∀ i, 0 < A.length i) :
    A.subtypeSites.Nonempty := by
  classical
  apply A.subtypeSites_nonempty_of_integerPoints
  let j : ∀ i, Fin (A.length i) := fun i => ⟨0, hA i⟩
  exact ⟨A.integerPoint j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

theorem subtypeSites_dense (A : ResidueBoxSlice N q) {cost : ℝ}
    (h : IsDenseCommonStrideBox N cost A.integerPoints) :
    IsDenseCommonStrideBox N cost (A.subtypeSites.image Subtype.val) := by
  classical
  rw [A.subtypeSites_image_val]
  exact h

end Erdos3.ResidueBoxSlice

namespace Erdos3

open scoped BigOperators TensorProduct

theorem productive_localMajorSubtypeSlice_mass_le_sampledSliceSeminorm
    {Ω I X L : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {J : Ω → Type*} (D : RationalFilteredNilmanifold L s d)
    (law : FiniteProbabilityWeights Ω) (good : Finset Ω)
    (N : I → ℕ) (hN : ∀ i, 0 < N i)
    (q : ∀ z, J z → ℕ) (A : ∀ z j, ResidueBoxSlice N (q z j))
    (tests : ∀ z, J z → D.Niltest (fun _ : I => 1))
    (physical : Ω → ↥(integerBox N) → X) (signal : X → ℂ) (cost : ℝ)
    (hdense : ∀ z j, IsDenseCommonStrideBox N cost (A z j).integerPoints)
    (hcap : ∀ z j, ((tests z j).normBound : ℝ) ≤ 1)
    (hcorr : ∀ z ∈ good, ∃ j : J z,
      (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ (A z j).subtypeSites,
        signal (physical z x) * star ((tests z j).eval
          (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x.val))‖) :
    (9 / 10 : ℝ) * law.mass good ≤ sampledSliceSeminorm law physical
      (fun z j => (A z j).subtypeSites)
      (fun z j x => star ((tests z j).eval
        (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x.val))) signal := by
  classical
  let : Nonempty ↥(integerBox N) := ⟨⟨fun _ => 0, (mem_integerBox N _).mpr
    (fun i => ⟨le_rfl, by exact_mod_cast hN i⟩)⟩⟩
  apply productive_mass_mul_le_sampledSliceSeminorm law good physical
    (fun z j => (A z j).subtypeSites)
    (fun z j x => star ((tests z j).eval
      (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x.val)))
    (fun z j => (A z j).subtypeSites_nonempty_of_integerPoints (hdense z j).nonempty)
    _ signal (9 / 10) hcorr
  intro z j x
  simpa only [norm_star] using ((tests z j).norm_eval_le
    (commonStrideIndex (fun i => ((A z j).start i : ℤ)) (q z j) x.val)).trans (hcap z j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CenteredFiniteNoiseEventBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Classical

theorem centeredFiniteProbabilityMeasure_noise_event_le
    {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (bad : Ω → Prop) {ε : ℝ}
    (hbound : ∀ c, (law c).mean (fun x => if bad x then 1 else 0) ≤ ε) :
    (centeredFiniteProbabilityMeasure μ law).real {z | bad z.2} ≤ ε := by
  have hevent : MeasurableSet {z : C × Ω | bad z.2} :=
    (Set.toFinite {x : Ω | bad x}).measurableSet.preimage measurable_snd
  rw [centeredFiniteProbabilityMeasure_real_event μ law hweight _ hevent]
  have hi := centeredFinite_mean_integrable μ law hweight
    (fun _ x => if bad x then (1 : ℝ) else 0) (fun _ => integrable_const _)
  calc
    _ ≤ ∫ _ : C, ε ∂μ := integral_mono hi (integrable_const ε) hbound
    _ = ε := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeMarkedQuotientHeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_nativeMarkedQuotientHeightBudget (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + A) ^ A ≤ (p + C) ^ C ∧
      quotientInducedMapHeightBudget ((p + A) ^ A) ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  let R : Polynomial ℕ := Q + (Q + 3) ^ 7 + 1
  let B : Polynomial ℕ := ((R + 2) ^ 4 + R + 2) ^ 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (Q + B)
  refine ⟨C, hC, fun p hp => ?_⟩
  have hsum : (p + A) ^ A + quotientInducedMapHeightBudget ((p + A) ^ A) ≤
      (p + C) ^ C := by
    simpa [Q, R, B, quotientInducedMapHeightBudget, Polynomial.eval₂_pow] using hbound p hp
  have hq : 0 ≤ (p + A) ^ A := pow_nonneg (add_nonneg hp (Nat.cast_nonneg A)) A
  have hb : 0 ≤ quotientInducedMapHeightBudget ((p + A) ^ A) := by
    unfold quotientInducedMapHeightBudget
    positivity
  exact ⟨(le_add_of_nonneg_right hb).trans hsum,
    (le_add_of_nonneg_left hq).trans hsum⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MarkedKernelRationalGrid
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module
open scoped TensorProduct

theorem exists_marked_kernel_rational_grid_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
      (b : Basis ι ℚ L) (c : Basis κ ℚ M) (ω : ι → ℕ)
      (_hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
        (l : ℕ), 0 < l →
      (by classical exact
        ((matrixDenominator (LinearMap.toMatrix c b S) * l : ℕ) : ℝ)) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (R : (F.realification.adaptedPolynomialFiltration w).Group)
          (RF : (G.realification.adaptedPolynomialFiltration w).Group),
          F.PolynomialRationalGrid b w l R → G.PolynomialRationalGrid c w l RF →
          F.PolynomialRationalGrid b w m
            ((F.filteredRealPolynomialSection G w S hS RF)⁻¹ * R) := by
  classical
  obtain ⟨C, hC, hprod⟩ := exists_polynomial_rational_product_bound s 2
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ t F G b c ω hlayers w hw H p hH hp hι hσ hHp hb S hS l hl hlp
  let q := matrixDenominator (LinearMap.toMatrix c b S) * l
  have hq : 0 < q := Nat.mul_pos (matrixDenominator_pos _) hl
  have hlq : l ∣ q := dvd_mul_left _ _
  obtain ⟨m, hm, hmp, hqm, hmul⟩ :=
    hprod F b ω hlayers w hw H p hH hp hι hσ hHp hb q hq hlp
  refine ⟨m, hm, hmp, hlq.trans hqm, ?_⟩
  intro R RF hR hRF
  have hs := F.filteredRealPolynomialSection_rationalGrid G b c w S hS l RF hRF
  have hi := F.polynomialRationalGrid_inv b w q _ hs
  have hr := F.polynomialRationalGrid_of_dvd b w hl hlq R hR
  have hout := hmul [(F.filteredRealPolynomialSection G w S hS RF)⁻¹, R]
    (by simp) (by intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr';
                  rcases hr' with rfl | rfl; exact hi; exact hr)
  simpa only [List.prod_cons, List.prod_nil, mul_one] using hout

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeFiniteMarkedFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest
open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ I J L M : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem observable_common_frozenMarked_family
    (T : D.Niltest w) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ G.layer j)
    (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse S φ)
    (g E P R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (hfac : E * P * R = g)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (left : I → D.RealGroup) (right : J → D.RealGroup)
    (hleft : ∀ i, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ (left i) = 1)
    (hright : ∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ (right j) = 1)
    (Q M₀ : ℕ) (hQ : 0 < Q) (sides : σ → ℝ) (hsides : ∀ i, 0 < sides i)
    (leftLabel : (σ → Fin (Q + 1)) → I) (rightLabel : (σ → ZMod M₀) → J)
    (ε : ℝ)
    (hslow :
      letI := rightMetricSpace
        (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      ∀ j (v : σ → ℝ), (∀ i, |v i| ≤ sides i) →
        (∀ i, |v i - normalizedRealBoxGrid sides Q j i| ≤ sides i * (2 / Q)) →
        dist (D.filtration.adaptedPolynomialRealValueHom w v
          (E * (D.filtration.filteredRealPolynomialSection G w S hS EF)⁻¹))
          (left (leftLabel j)) ≤ ε)
    (hrational : ∀ x : σ → ℤ, ∃ γ ∈ D.realLattice,
      D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
        ((D.filtration.filteredRealPolynomialSection G w S hS RF)⁻¹ * R) =
        right (rightLabel (fun i => (x i : ZMod M₀))) * γ) :
    (∀ i j,
      D.filtration.realPolynomialGroupMap G φ hφ w
        (D.filtration.frozenMarkedLeft G w S hS EF (left i)) = EF ∧
      D.filtration.realPolynomialGroupMap G φ hφ w
        (D.filtration.frozenMarkedRight G w S hS RF (right j)) = RF) ∧
    ∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ sides i) →
      ∃ j : σ → Fin (Q + 1),
        (∀ i, |(x i : ℝ) - normalizedRealBoxGrid sides Q j i| ≤ sides i * (2 / Q)) ∧
        ‖T.observable (QuotientGroup.mk
            (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) g)) -
          T.observable (QuotientGroup.mk
            (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
              (D.filtration.frozenMarkedLeft G w S hS EF (left (leftLabel j)) * P *
                D.filtration.frozenMarkedRight G w S hS RF
                  (right (rightLabel (fun i => (x i : ZMod M₀)))))))‖ ≤
          (T.lipBound : ℝ) * ε := by
  refine ⟨fun i j => D.filtration.frozenMarked_factors_mark G w φ hφ S hS hsection
    EF RF (left i) (right j) (hleft i) (hright j), ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := exists_normalizedRealBoxGrid_cell sides hsides hQ (fun i => (x i : ℝ)) hx
  refine ⟨j, hj, ?_⟩
  obtain ⟨γ, hγ, hfacR⟩ := hrational x
  have hcoset : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
      (fun i => (x i : ℝ)) ((D.filtration.filteredRealPolynomialSection G w S hS RF)⁻¹ * R)) :
      D.Space) = QuotientGroup.mk (right (rightLabel (fun i => (x i : ZMod M₀)))) := by
    rw [hfacR]
    exact QuotientGroup.mk_mul_of_mem _ hγ
  exact (T.observable_frozenMarked_polynomial_factors G φ S hS hsection g E P R hfac EF RF
    (left (leftLabel j)) (right (rightLabel (fun i => (x i : ZMod M₀))))
    (hleft _) (hright _) (fun i => (x i : ℝ)) hcoset).trans
      (mul_le_mul_of_nonneg_left (hslow j _ hx hj) (NNReal.coe_nonneg _))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RelativePatchWholeBoxConclusion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace ResidueBoxSlice

abbrev wholeBox {X : Type*} (N : X → ℕ) : ResidueBoxSlice N 1 where
  start _ := 0
  length := N
  inside _ _ hj := by simpa using hj

@[simp] theorem wholeBox_point {X : Type*} (N : X → ℕ)
    (x : ∀ i, Fin (N i)) : (wholeBox N).point x = x := by
  funext i
  apply Fin.ext
  simp [wholeBox, point]

@[simp] theorem wholeBox_integerPoint {X : Type*} (N : X → ℕ)
    (x : ∀ i, Fin (N i)) :
    (wholeBox N).integerPoint x = fun i => ((x i).val : ℤ) := by
  funext i
  change ((0 + 1 * (x i).val : ℕ) : ℤ) = ((x i).val : ℤ)
  simp

@[simp] theorem wholeBox_integerPoints {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) : (wholeBox N).integerPoints = integerBox N := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [wholeBox_integerPoint, mem_integerBox]
    intro i
    exact ⟨by positivity, by exact_mod_cast (j i).isLt⟩
  · intro hx
    have hx' := (mem_integerBox N x).mp hx
    let j : ∀ i, Fin (N i) := fun i => ⟨(x i).toNat, by
      have hi := hx' i
      omega⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rw [wholeBox_integerPoint]
    funext i
    exact Int.toNat_of_nonneg (hx' i).1

end ResidueBoxSlice

@[simp] theorem relativePatchSliceScore_wholeBox {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ)
    (A : PolynomialPatch X s d) :
    relativePatchSliceScore (ResidueBoxSlice.wholeBox N) f target A =
      relativePatchBoxScore N f target A := by
  have h := (ResidueBoxSlice.wholeBox N).expect_integerPoints (by decide : 0 < 1)
    (fun x => (f x - target) * A.value (fun i => (x i : ℝ)))
  rw [ResidueBoxSlice.wholeBox_integerPoints] at h
  simp only [ResidueBoxSlice.wholeBox_integerPoint, Int.cast_natCast] at h
  simp only [relativePatchSliceScore, relativePatchBoxScore,
    ResidueBoxSlice.wholeBox_point]
  convert h.symm using 1
  apply Finset.expect_congr
  · ext x
    simp
  · intro x _
    rfl

theorem relativePatchSliceConclusion_of_boxScore {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target cost : ℝ)
    (A : PolynomialPatch X s d) (hcost : 0 ≤ cost)
    (hcomplexity : relativePatchComplexity A ≤ cost)
    (hscore : Real.exp (-cost) ≤ relativePatchBoxScore N f target A) :
    RelativePatchSliceConclusion s N f target d cost := by
  refine ⟨1, by decide, ResidueBoxSlice.wholeBox N, d, A, ?_, le_rfl,
    hcomplexity, ?_⟩
  · intro i
    change Real.exp (-cost) * (N i : ℝ) ≤ (N i : ℝ)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  · simpa only [relativePatchSliceScore_wholeBox] using hscore

theorem relativePatchBoxScore_eq_subtype {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ)
    (A : PolynomialPatch X s d) :
    relativePatchBoxScore N f target A =
      (𝔼 x : ↥(integerBox N), (f x.val - target) * A.value (fun i => (x.val i : ℝ))) := by
  classical
  symm
  apply Finset.expect_nbij (fun x : ↥(integerBox N) => x.val)
  · intro x _
    exact x.property
  · intro x _
    rfl
  · intro x _ y _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩

theorem relativePatchSliceConclusion_of_subtypeScore {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target cost : ℝ)
    (A : PolynomialPatch X s d) (hcost : 0 ≤ cost)
    (hcomplexity : relativePatchComplexity A ≤ cost)
    (hscore : Real.exp (-cost) ≤
      (𝔼 x : ↥(integerBox N), (f x.val - target) * A.value (fun i => (x.val i : ℝ)))) :
    RelativePatchSliceConclusion s N f target d cost := by
  apply relativePatchSliceConclusion_of_boxScore N f target cost A hcost hcomplexity
  simpa only [relativePatchBoxScore_eq_subtype] using hscore

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialSliceInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {σ V : Type*} [Finite σ] [AddCommGroup V] [Module ℚ V]
  [Module ℝ V] [IsScalarTower ℚ ℝ V]

theorem eq_of_eval₂_eq_on_residueBoxSlice
    {N : σ → ℕ} {step : ℕ} (A : ResidueBoxSlice N step) (hstep : 0 < step)
    {d : ℕ} {p q : VectorPolynomial σ ℚ V}
    (hp : DegreeLE (fun _ => 1) d p) (hq : DegreeLE (fun _ => 1) d q)
    (hlen : ∀ i, d < A.length i)
    (heval : ∀ j : ∀ i, Fin (A.length i),
      eval₂ (fun i => (A.integerPoint j i : ℝ)) p =
        eval₂ (fun i => (A.integerPoint j i : ℝ)) q) :
    p = q := by
  refine eq_of_eval₂_eq_on_grid A.length
    (fun i j => ((A.start i + step * j.val : ℕ) : ℝ)) ?_ hp hq hlen ?_
  · intro i j k h
    apply Fin.ext
    dsimp only at h
    have hnat : A.start i + step * j.val = A.start i + step * k.val := by
      exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel hnat)
  · intro j
    simpa only [ResidueBoxSlice.integerPoint, ResidueBoxSlice.point, Int.cast_natCast]
      using heval j

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRefilteredSymbolConditions
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {L σ ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)
  (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem native_refiltered_symbol_conditions
    (q : (F.gradedRefiltration W).realification.PolynomialOrbit w)
    (middle : (F.realification.adaptedPolynomialFiltration w).Group)
    (hmap : VectorPolynomial.map
      (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) :
    (F.realPolynomialSymbolHom b ω hF w middle).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) ∧
    coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
      F.realGradedRefiltrationLayer W 1 := by
  have hcoeff : ∀ α,
      coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
        F.realGradedRefiltrationLayer W (Finsupp.weight w α) := by
    intro α
    rw [← hmap, coefficients_map]
    exact (F.mem_native_refiltration_layer W (Finsupp.weight w α) _).mp
      (((F.gradedRefiltration W).realification.adapted_iff_coefficients w q.log).mp
        q.adapted α)
  constructor
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W _).mpr
    exact (F.real_symbol_values_iff_refiltration_coefficients b ω hF w W middle.coord).mpr hcoeff
  · rw [← hmap, coefficients_map]
    apply (F.mem_native_refiltration_layer W 1 _).mp
    rw [(F.gradedRefiltration W).realification.one_eq_top]
    trivial

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProbabilityUniformResidualGood
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators Classical

theorem exists_uniformResidualGood
    {Ω Branch : Type*} [Fintype Ω] [Fintype Branch]
    (law : FiniteProbabilityWeights Ω) (H : Finset Ω)
    (error : Branch → Ω → ℝ) {ε δ : ℝ}
    (herror : ∀ b a, 0 ≤ error b a) (hmean : ∀ b, law.mean (error b) ≤ ε)
    (hH : 0 < law.mass H) (hδ : 0 < δ)
    (hbudget : (Fintype.card Branch : ℝ) * ε ≤ δ * law.mass H / 2) :
    ∃ K : Finset Ω, K ⊆ H ∧ law.mass H / 2 ≤ law.mass K ∧
      0 < law.mass K ∧ ∀ a ∈ K, ∀ b, error b a ≤ δ := by
  classical
  let good := fun a => ∀ b, error b a ≤ δ
  let K := H.filter good
  let B := H.filter (fun a => ¬ good a)
  have htotal (a : Ω) : 0 ≤ ∑ b, error b a := Finset.sum_nonneg (fun b _ => herror b a)
  have hbad (a : Ω) (ha : a ∈ B) : δ ≤ ∑ b, error b a := by
    have hnot : ¬ ∀ b, error b a ≤ δ := (Finset.mem_filter.mp ha).2
    obtain ⟨b, hb⟩ := not_forall.mp hnot
    exact (le_of_not_ge hb).trans
      (Finset.single_le_sum (fun j _ => herror j a) (Finset.mem_univ b))
  have hmeanSum : law.mean (fun a => ∑ b, error b a) ≤
      (Fintype.card Branch : ℝ) * ε := by
    calc
      _ = ∑ b, law.mean (error b) := by
        simp only [mean, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _b : Branch, ε := Finset.sum_le_sum (fun b _ => hmean b)
      _ = _ := by simp
  have hbadmass : δ * law.mass B ≤ (Fintype.card Branch : ℝ) * ε := by
    calc
      _ = ∑ a ∈ B, law.weight a * δ := by
        simp only [mass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ ∑ a ∈ B, law.weight a * ∑ b, error b a :=
        Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hbad a ha) (law.nonneg a))
      _ ≤ law.mean (fun a => ∑ b, error b a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun a _ _ => mul_nonneg (law.nonneg a) (htotal a))
      _ ≤ _ := hmeanSum
  have hsplit : law.mass K + law.mass B = law.mass H := by
    exact Finset.sum_filter_add_sum_filter_not H good law.weight
  have hhalf : law.mass H / 2 ≤ law.mass K := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    have hsplitδ := congrArg (fun t : ℝ => δ * t) hsplit
    nlinarith only [hbadmass, hbudget, hsplitδ]
  exact ⟨K, Finset.filter_subset good H, hhalf, (by positivity : 0 < law.mass H / 2).trans_le hhalf,
    fun a ha => (Finset.mem_filter.mp ha).2⟩

theorem uniformResidualGood_exp_budget {Branch : Type*} [Fintype Branch]
    {mass massLog branchLog Eres u : ℝ}
    (hmass : Real.exp (-massLog) ≤ mass)
    (hcard : (Fintype.card Branch : ℝ) ≤ Real.exp branchLog)
    (hu : branchLog + Eres + massLog + 2 ≤ u) :
    (Fintype.card Branch : ℝ) * Real.exp (-u) ≤ Real.exp (-Eres) * mass / 2 := by
  calc
    _ ≤ Real.exp branchLog * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = Real.exp (branchLog - u) := by rw [← Real.exp_add]; rfl
    _ ≤ Real.exp (-(Eres + massLog + 2)) := Real.exp_le_exp.mpr (by linarith only [hu])
    _ ≤ Real.exp (-(Eres + massLog)) / 2 := by
      simpa using VectorPolynomial.precenter_native_selection_model_error_budget 0 (Eres + massLog)
    _ = Real.exp (-Eres) * Real.exp (-massLog) / 2 := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _)) (by norm_num)

theorem exists_uniformSliceResidualGood
    {Ω Branch T X : Type*} [Fintype Ω] [Fintype Branch] [Fintype T] [Nonempty T]
    {J : Ω → Type*} (law : FiniteProbabilityWeights Ω) (H : Finset Ω)
    (physical : Ω → T → X) (slices : ∀ a, J a → Finset T)
    (tests : ∀ a, J a → T → ℂ) (signal : Branch → X → ℂ)
    {size ε δ : ℝ} (hS : ∀ a j, (slices a j).Nonempty)
    (hsize : ∀ a j, (Fintype.card T : ℝ) / (slices a j).card ≤ size)
    (htests : ∀ a j t, ‖tests a j t‖ ≤ 1)
    (hmean : ∀ b, sampledSliceSeminorm law physical slices tests (signal b) ≤ ε)
    (hH : 0 < law.mass H) (hδ : 0 < δ)
    (hbudget : (Fintype.card Branch : ℝ) * ε ≤ δ * law.mass H / 2) :
    ∃ K : Finset Ω, K ⊆ H ∧ law.mass H / 2 ≤ law.mass K ∧
      0 < law.mass K ∧ ∀ a ∈ K, ∀ b (j : J a),
        ‖𝔼 t ∈ slices a j, signal b (physical a t) * tests a j t‖ ≤ δ := by
  obtain ⟨K, hKH, hmass, hpos, hgood⟩ := law.exists_uniformResidualGood H
    (fun b => centeredFiniteSliceResidualEnvelope physical slices tests (signal b))
    (fun b => centeredFiniteSliceResidualEnvelope_nonneg physical slices tests (signal b))
    hmean hH hδ hbudget
  refine ⟨K, hKH, hmass, hpos, ?_⟩
  intro a ha b j
  exact (centeredFiniteSliceResidualEnvelope_dominates physical slices tests hS hsize htests
    (signal b) a j).trans (hgood a ha b)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ExternalUnitFamilyVerticalExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_uniform_controlled_vertical_decomposition {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (δ : ℝ) (hδ : 0 < δ) (hδp : δ⁻¹ ≤ Real.exp p) :
    letI := D.metricSpace
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ η : J → L →ₗ[ℚ] ℚ,
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (η j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      ∀ (f : D.Space → ℂ) (K B : ℝ≥0), LipschitzWith K f → (∀ x, ‖f x‖ ≤ B) →
        (K : ℝ) ≤ Real.exp p →
      ∃ v : J → D.Space → ℂ,
        (∀ j, LipschitzWith K (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
        (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          v j (z • x) = character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * v j x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, f (z • x) = c * f x) →
          ∀ j x, v j (z • x) = c * v j x) ∧
        ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let := D.metricSpace
  obtain ⟨b, w, N, hlayers, _, hbinv, hN, hNp, _, _, A, hcomm, horbit, hact⟩ :=
    D.exists_controlled_central_actions hp hD
  let S : Set (Fin (finrank ℚ L)) := {j | s ≤ w j}
  let q := centralActionBudget p
  have hq : 0 ≤ q := centralActionBudget_nonneg hp
  have hpq : p ≤ q := le_centralActionBudget hp
  have hd : (Fintype.card S : ℝ) ≤ p := by
    apply (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans
    simpa only [Fintype.card_fin, finrank_eq_card_basis D.basis] using hD.1
  let O : ℝ≥0 := ⟨Real.exp q, (Real.exp_pos q).le⟩
  obtain ⟨J, inst, ν, hcard, hν, hdecomp⟩ :=
    exists_uniform_controlled_commuting_circle_decomposition A hcomm O horbit δ q hδ hq
      (hd.trans hpq) le_rfl (hδp.trans (Real.exp_le_exp.mpr hpq))
  let η : J → L →ₗ[ℚ] ℚ := fun j => basisFrequency b S N (ν j)
  let R : ℝ := (2 * q + 2) ^ 4 + q + (p + 3) ^ 5
  have hpow : 0 ≤ (p + 3) ^ 5 := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hqR : q ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hfreq : (2 * q + 2) ^ 4 ≤ R := by dsimp [R]; linarith
  have hbas : (p + 3) ^ 5 ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hNq : (p + 3) ^ 9 ≤ q := by dsimp [q, centralActionBudget]; linarith
  have hterm : 2 * q * (2 * q + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ _ + (R + 2) ^ 4
    exact le_add_of_nonneg_right (by positivity)
  have hheight : (R + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ 2 * q * (2 * q + 2) ^ 4 + _
    have h : 0 ≤ 2 * q * (2 * q + 2) ^ 4 := by positivity
    linarith
  have hcentral (i : S) (z : L) : ⁅b i, z⁆ = 0 := by
    apply D.filtration.top_layer_central
    rw [hlayers s]
    exact Submodule.subset_span ⟨i, i.property, rfl⟩
  have hucentral (i : S) (z : ℝ ⊗[ℚ] L) : ⁅(N : ℝ) • b.baseChange ℝ i, z⁆ = 0 :=
    scaled_real_basis_central b i (hcentral i) N z
  refine ⟨J, inst, η, hcard.trans (Real.exp_le_exp.mpr hterm), ?_, ?_⟩
  · intro j i
    exact (basisFrequency_logHeight_le D.basis b S N hN (ν j) hR (hd.trans (hpq.trans hqR))
      (hNp.trans (Real.exp_le_exp.mpr (hNq.trans hqR)))
      (fun a => (hν j a).trans (Real.exp_le_exp.mpr hfreq))
      (fun a c => (hbinv a c).trans hbas) i).trans hheight
  · intro f K B hf hb hK
    obtain ⟨v, hv, hchar, hpres, herr⟩ :=
      hdecomp f K B hf hb (hK.trans (Real.exp_le_exp.mpr hpq))
    refine ⟨v, hv, ?_, ?_, herr⟩
    · intro j z hz x
      apply central_span_character (fun i : S => (N : ℝ) • b.baseChange ℝ i) hucentral
        (realifyFunctional (η j)) (v j) ?_ ?_ x
      · intro i r y
        have h := hchar j i (r : CircleFourier.Circle) y
        rw [hact] at h
        change _ = character ((r * realifyFunctional (basisFrequency b S N (ν j))
          ((N : ℝ) • b.baseChange ℝ i) : ℝ) : CircleFourier.Circle) * _
        rw [realify_basisFrequency_direction b S N hN (ν j) i]
        simpa only [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm] using h
      · exact D.filtration.realLayer_le_span_scaled_basis b s S (hlayers s) N hN hz
    · intro z c hc
      apply hpres (fun x => z • x) c ?_ hc
      intro i t x
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [hact, hact, ← mul_smul, ← mul_smul]
      rw [(realBCHLine_commute _ (hucentral i) r z).eq]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

private theorem externalFamily_integer_error {J : Type*} [Fintype J]
    (T : X → D.Niltest w) (U : J → X → D.Niltest w)
    (hU : ∀ j a, (U j a).orbit = (T a).orbit) (δ : ℝ)
    (herr : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) :
    ∀ a (x : σ → ℤ), ‖(T a).eval x - ∑ j, (U j a).eval x‖ ≤ δ := by
  intro a x
  simpa only [Niltest.eval, hU] using
    herr a (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x (T a).orbit))

private theorem externalFamily_real_error {J : Type*} [Fintype J]
    (T : X → D.Niltest w) (U : J → X → D.Niltest w)
    (hU : ∀ j a, (U j a).orbit = (T a).orbit) (δ : ℝ)
    (herr : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) :
    ∀ a (x : σ → ℝ), ‖(T a).evalReal x - ∑ j, (U j a).evalReal x‖ ≤ δ := by
  intro a x
  simpa only [Niltest.evalReal, hU] using
    herr a (QuotientGroup.mk (D.filtration.realification.polynomialOrbitRealEval w x (T a).orbit))

theorem exists_externalFamily_vertical_expansion {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (T : X → D.Niltest w)
    (hT : ∀ a, (T a).ComplexityLE p) (δ : ℝ) (hδ : 0 < δ)
    (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j a, (U j a).ComplexityLE p ∧ (U j a).orbit = (T a).orbit ∧
        (U j a).normBound = (T a).normBound ∧ (U j a).lipBound = (T a).lipBound) ∧
      (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j a).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (U j a).observable x) ∧
      (∀ j a, (∃ x, (U j a).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (eta j) z.coord = n) ∧
      (∀ a (z : D.RealGroup) (c : ℂ),
        (∀ x, (T a).observable (z • x) = c * (T a).observable x) →
          ∀ j x, (U j a).observable (z • x) = c * (U j a).observable x) ∧
      (∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) ∧
      (∀ a (x : σ → ℤ), ‖(T a).eval x - ∑ j, (U j a).eval x‖ ≤ δ) ∧
      ∀ a (x : σ → ℝ), ‖(T a).evalReal x - ∑ j, (U j a).evalReal x‖ ≤ δ := by
  classical
  let := D.metricSpace
  obtain ⟨J, inst, eta, hcard, hheight, hdecomp⟩ :=
    D.exists_uniform_controlled_vertical_decomposition hp hD δ hδ hδp
  have hK (a : X) : ((T a).lipBound : ℝ) ≤ Real.exp p := by
    have h := Niltest.observable_budget (hT a)
    have hB := (T a).normBound.coe_nonneg
    linarith
  choose v hv hchar hpres herr using fun a =>
    hdecomp (T a).observable (T a).lipBound (T a).normBound
      (T a).lipschitz (T a).norm_le (hK a)
  let U : J → X → D.Niltest w := fun j a =>
    { orbit := (T a).orbit
      observable := v a j
      normBound := (T a).normBound
      lipBound := (T a).lipBound
      norm_le := (hv a j).2
      lipschitz := (hv a j).1 }
  have herror : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ := by
    intro a x
    simpa only [norm_sub_rev] using herr a x
  refine ⟨J, inst, eta, U, hcard, hheight, fun _ a => ⟨hT a, rfl, rfl, rfl⟩,
    fun j a => hchar a j, ?_, hpres, herror,
    externalFamily_integer_error D T U (fun _ _ => rfl) δ herror,
    externalFamily_real_error D T U (fun _ _ => rfl) δ herror⟩
  intro j a hne z hz hGamma
  exact vertical_frequency_integral_on_lattice D.filtration D.realLattice (eta j) (v a j)
    (hchar a j) hne z hz hGamma

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {σ X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_externalUnitFamily_vertical_expansion {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (T : X → D.Niltest w)
    (hT : ∀ a, (T a).ComplexityLE p)
    (hunit : ∀ a x, ‖(T a).observable x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j a, (U j a).ComplexityLE p ∧ (U j a).orbit = (T a).orbit ∧
        (U j a).normBound ≤ 1 ∧ (U j a).lipBound = (T a).lipBound) ∧
      (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j a).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (U j a).observable x) ∧
      (∀ j a, (∃ x, (U j a).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (eta j) z.coord = n) ∧
      (∀ a (z : D.RealGroup) (c : ℂ),
        (∀ x, (T a).observable (z • x) = c * (T a).observable x) →
          ∀ j x, (U j a).observable (z • x) = c * (U j a).observable x) ∧
      (∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) ∧
      (∀ a (x : σ → ℤ), ‖(T a).eval x - ∑ j, (U j a).eval x‖ ≤ δ) ∧
      ∀ a (x : σ → ℝ), ‖(T a).evalReal x - ∑ j, (U j a).evalReal x‖ ≤ δ := by
  classical
  let T' : X → D.Niltest w := fun a =>
    { T a with
      normBound := min (T a).normBound 1
      norm_le := fun x => by
        simpa only [NNReal.coe_min, NNReal.coe_one] using
          le_min ((T a).norm_le x) (hunit a x) }
  have hT' (a : X) : (T' a).ComplexityLE p := by
    refine ⟨(hT a).1, ?_⟩
    apply le_trans _ (hT a).2
    apply Real.log_le_log (by positivity)
    change 2 + ((min (T a).normBound 1 : ℝ≥0) : ℝ) + ((T a).lipBound : ℝ) ≤
      2 + ((T a).normBound : ℝ) + ((T a).lipBound : ℝ)
    have hmin : ((min (T a).normBound 1 : ℝ≥0) : ℝ) ≤ (T a).normBound :=
      NNReal.coe_le_coe.mpr (min_le_left (T a).normBound 1)
    linarith only [hmin]
  obtain ⟨J, inst, eta, U, hcard, hheight, hcert, hvert, hint, hpres, herr, heval, hreal⟩ :=
    D.exists_externalFamily_vertical_expansion hp hD T' hT' δ hδ hδp
  refine ⟨J, inst, eta, U, hcard, hheight, ?_, hvert, hint, hpres, herr, heval, hreal⟩
  intro j a
  refine ⟨(hcert j a).1, (hcert j a).2.1, ?_, (hcert j a).2.2.2⟩
  rw [(hcert j a).2.2.1]
  exact min_le_right (T a).normBound 1

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.OrdinaryPolynomialPhaseCanonicalTopology
noncomputable section
namespace OAI

section

namespace Erdos3.OrdinaryPolynomialPhase

open PolynomialTranslationLie
open scoped TensorProduct

@[instance_reducible]
noncomputable def canonicalTopology (s : ℕ) :
    TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra weight s) :=
  moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)

theorem canonicalTopologicalAddGroup (s : ℕ) :
    letI := canonicalTopology s
    IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra weight s) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)
  exact IsModuleTopology.isTopologicalAddGroup ℝ _

theorem canonicalContinuousSMul (s : ℕ) :
    letI := canonicalTopology s
    ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)
  infer_instance

theorem canonicalT2Space (s : ℕ) :
    letI := canonicalTopology s
    T2Space (ℝ ⊗[ℚ] weightedSubalgebra weight s) :=
  realification_moduleTopology_t2 (nilmanifold s).basis

theorem withCanonicalTopology {P : Prop}
    (h : ∀ [∀ r, TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra weight r)]
      [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra weight r)]
      [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight r)]
      [∀ r, T2Space (ℝ ⊗[ℚ] weightedSubalgebra weight r)], P) : P := by
  let (r : ℕ) := canonicalTopology r
  let (r : ℕ) := canonicalTopologicalAddGroup r
  let (r : ℕ) := canonicalContinuousSMul r
  let (r : ℕ) := canonicalT2Space r
  exact h

end Erdos3.OrdinaryPolynomialPhase

end

end OAI
end

