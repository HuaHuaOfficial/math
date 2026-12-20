import Conjectures.Erdos.ProgressionsPort.G0003
import Conjectures.Erdos.ProgressionsPort.G0012

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.RationalMatrixSeparation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rational_abs_real_le_numerator (q : ℚ) :
    |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  have hdenabs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Rat.cast_def, abs_div, hdenabs]
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  simpa only [Nat.cast_natAbs, Int.cast_abs] using div_le_self (abs_nonneg (q.num : ℝ)) hden

theorem RationalHeightLE.abs_real_le {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) :
    |(q : ℝ)| ≤ H :=
  (rational_abs_real_le_numerator q).trans (Nat.cast_le.mpr hq.1)

variable {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

theorem boundedSpanCell_linear_bound (v : ι → V) (f : V →ₗ[ℝ] ℝ) {c H : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i, |f (v i)| ≤ H) {x : V} (hx : x ∈ boundedSpanCell v c) :
    |f x| ≤ Fintype.card ι * c * H := by
  classical
  obtain ⟨t, ht, rfl⟩ := hx
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, |t i * f (v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, c * H := by
      apply Finset.sum_le_sum
      intro i _
      have hi := ht i (Set.mem_univ i)
      rw [abs_mul, abs_of_nonneg hi.1]
      exact mul_le_mul hi.2 (hv i) (abs_nonneg _) hc
    _ = _ := by simp [mul_assoc]

theorem boundedSpanCell_coordinate_bound (e : Module.Basis κ ℝ V) (v : ι → V) {c H : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i j, |e.repr (v i) j| ≤ H) {x : V}
    (hx : x ∈ boundedSpanCell v c) (j : κ) :
    |e.repr x j| ≤ Fintype.card ι * c * H :=
  boundedSpanCell_linear_bound v (e.coord j) hc (fun i => hv i j) hx

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem real_matrix_denominator_grid (Q : Matrix ι κ ℚ) (l : ℕ) (x : κ → ℝ)
    (hx : x ∈ realDenominatorGrid l) :
    (fun i j => (Q i j : ℝ)) *ᵥ x ∈ realDenominatorGrid (matrixDenominator Q * l) := by
  classical
  obtain ⟨z, hz⟩ := hx
  have hcoef (i : ι) (j : κ) :
      ((clearedMatrix Q i j : ℤ) : ℝ) = (matrixDenominator Q : ℝ) * (Q i j : ℝ) := by
    have h := congrFun (congrFun (clearedMatrix_cast Q) i) j
    change ((clearedMatrix Q i j : ℤ) : ℚ) = (matrixDenominator Q : ℚ) * Q i j at h
    exact_mod_cast h
  refine ⟨clearedMatrix Q *ᵥ z, funext fun i => ?_⟩
  change (((clearedMatrix Q *ᵥ z) i : ℤ) : ℝ) =
    ((matrixDenominator Q * l : ℕ) : ℝ) * ((fun i j => (Q i j : ℝ)) *ᵥ x) i
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (z j : ℝ) = (l : ℝ) * x j := congrFun hz j
  rw [hcoef, hj]
  ring

omit [Fintype ι] in

theorem abs_matrix_mulVec_le (Q : Matrix ι κ ℝ) (H : ℝ≥0)
    (hQ : ∀ i j, |Q i j| ≤ H) (x : κ → ℝ) (i : ι) :
    |(Q *ᵥ x) i| ≤ ((Fintype.card κ : ℝ) + 1) * (H + 1) * ‖x‖ := by
  classical
  calc
    _ ≤ ∑ j, |Q i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, (H : ℝ) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hQ i j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _) H.coe_nonneg
    _ = (Fintype.card κ : ℝ) * H * ‖x‖ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr <;> linarith

theorem rational_matrix_kernel_separation (Q : Matrix ι κ ℚ) (H : ℝ≥0)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ H) (l : ℕ) (hl : 0 < l) (x y : κ → ℝ)
    (hx : x ∈ realDenominatorGrid l)
    (hy : (fun i j => (Q i j : ℝ)) *ᵥ y = 0)
    (hnear : ((matrixDenominator Q * l : ℕ) : ℝ) *
      (((Fintype.card κ : ℝ) + 1) * (H + 1)) * dist x y < 1) :
    (fun i j => (Q i j : ℝ)) *ᵥ x = 0 := by
  have hD : 0 < matrixDenominator Q * l := Nat.mul_pos (matrixDenominator_pos Q) hl
  apply eq_zero_of_mem_realDenominatorGrid_of_abs_lt hD (real_matrix_denominator_grid Q l x hx)
  intro i
  have hbound := abs_matrix_mulVec_le (fun i j => (Q i j : ℝ)) H hQ (x - y) i
  have heq := Matrix.mulVec_sub (fun i j => (Q i j : ℝ)) x y
  rw [hy, sub_zero] at heq
  rw [heq, ← dist_eq_norm] at hbound
  apply (lt_div_iff₀ (show (0 : ℝ) < ((matrixDenominator Q * l : ℕ) : ℝ) by exact_mod_cast hD)).mpr
  calc
    |((fun i j => (Q i j : ℝ)) *ᵥ x) i| * ((matrixDenominator Q * l : ℕ) : ℝ) ≤
        (((Fintype.card κ : ℝ) + 1) * (H + 1) * dist x y) * ((matrixDenominator Q * l : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ < 1 := by nlinarith [hnear]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialIntegerInputs
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def RationalPolynomialHeightLE {σ : Type*} (p : MvPolynomial σ ℚ) (H : ℕ) : Prop :=
  ∀ m, RationalHeightLE (p.coeff m) H

namespace RationalPolynomialHeightLE

variable {σ : Type*} {p : MvPolynomial σ ℚ} {H K : ℕ}

theorem mono (hp : RationalPolynomialHeightLE p H) (hHK : H ≤ K) :
    RationalPolynomialHeightLE p K := fun m => (hp m).mono hHK

theorem one_le (hp : RationalPolynomialHeightLE p H) : 1 ≤ H :=
  (Nat.one_le_iff_ne_zero.mpr (p.coeff 0).den_ne_zero).trans (hp 0).2

theorem zero (hH : 1 ≤ H) : RationalPolynomialHeightLE (0 : MvPolynomial σ ℚ) H := by
  intro m
  simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH

theorem C {q : ℚ} (hq : RationalHeightLE q H) :
    RationalPolynomialHeightLE (MvPolynomial.C q : MvPolynomial σ ℚ) H := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact hq
  · exact rationalHeightLE_zero
      ((Nat.one_le_iff_ne_zero.mpr q.den_ne_zero).trans hq.2)

theorem X (x : σ) : RationalPolynomialHeightLE (MvPolynomial.X x : MvPolynomial σ ℚ) 1 := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact rationalHeightLE_one le_rfl
  · exact rationalHeightLE_zero le_rfl

theorem C_mul {q : ℚ} (hq : RationalHeightLE q H)
    (hp : RationalPolynomialHeightLE p K) :
    RationalPolynomialHeightLE (MvPolynomial.C q * p) (H * K) := by
  intro m
  rw [coeff_C_mul]
  exact hq.mul (hp m)

theorem mul_X (hp : RationalPolynomialHeightLE p H) (x : σ) :
    RationalPolynomialHeightLE (p * MvPolynomial.X x) H := by
  classical
  intro m
  rw [coeff_mul_X']
  split_ifs
  · exact hp _
  · exact rationalHeightLE_zero hp.one_le

theorem sum {ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ ℚ)
    (hp : ∀ i, RationalPolynomialHeightLE (p i) H) :
    RationalPolynomialHeightLE (∑ i, p i) ((Fintype.card ι + 1) * H ^ Fintype.card ι) := by
  classical
  intro m
  rw [coeff_sum]
  exact rationalHeightLE_sum (fun i => (p i).coeff m) (fun i => hp i m)

theorem sum_finset {ι : Type*} (t : Finset ι) (p : ι → MvPolynomial σ ℚ)
    (hp : ∀ i ∈ t, RationalPolynomialHeightLE (p i) H) :
    RationalPolynomialHeightLE (∑ i ∈ t, p i) ((t.card + 1) * H ^ t.card) := by
  classical
  simpa only [Fintype.card_coe, Finset.sum_coe_sort] using
    sum (fun i : t => p i) (fun i => hp i i.property)

end RationalPolynomialHeightLE

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

noncomputable def polynomialDenominator (P : MvPolynomial σ ℚ) : ℕ :=
  arrayDenominator (fun m : P.support => P.coeff m.val)

theorem polynomialDenominator_pos (P : MvPolynomial σ ℚ) : 0 < polynomialDenominator P :=
  arrayDenominator_pos _

theorem polynomialDenominator_le (P : MvPolynomial σ ℚ) {H : ℕ}
    (hP : RationalPolynomialHeightLE P H) : polynomialDenominator P ≤ H ^ P.support.card := by
  simpa only [polynomialDenominator, Fintype.card_coe] using
    arrayDenominator_le (fun m : P.support => P.coeff m.val) (fun m => (hP m.val).2)

noncomputable def integralNumeratorPolynomial (P : MvPolynomial σ ℚ) (q s : ℕ) :
    MvPolynomial σ ℤ := by
  classical
  exact ∑ m : P.support, monomial m.val
    (clearedArray (fun n : P.support => P.coeff n.val) m * (q : ℤ) ^ (s - m.val.sum (fun _ n => n)))

theorem product_scaled_powers [Fintype σ] (x : σ → ℚ) (q : ℚ) (m : σ →₀ ℕ) :
    (∏ i, (q * x i) ^ m i) = q ^ m.sum (fun _ n => n) * ∏ i, x i ^ m i := by
  classical
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]

theorem integralNumeratorPolynomial_eval [Fintype σ] (P : MvPolynomial σ ℚ) (q s : ℕ)
    (hdegree : P.totalDegree ≤ s) (x : σ → ℚ) (z : σ → ℤ)
    (hz : ∀ i, (q : ℚ) * x i = (z i : ℚ)) :
    ((eval z (integralNumeratorPolynomial P q s) : ℤ) : ℚ) =
      (polynomialDenominator P : ℚ) * (q : ℚ) ^ s * eval x P := by
  classical
  rw [integralNumeratorPolynomial, map_sum]
  push_cast
  simp only [eval_monomial, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [eval_eq']
  rw [← Finset.sum_coe_sort P.support]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hm : m.val.sum (fun _ n => n) ≤ s := (le_totalDegree m.property).trans hdegree
  rw [clearedArray_cast]
  have hprod : ((m.val.prod (fun i n => z i ^ n) : ℤ) : ℚ) =
      (q : ℚ) ^ m.val.sum (fun _ n => n) * ∏ i, x i ^ m.val i := by
    rw [Finsupp.prod_pow]
    simp only [Int.cast_prod, Int.cast_pow]
    simp_rw [← hz]
    exact product_scaled_powers x (q : ℚ) m.val
  rw [hprod]
  change ((polynomialDenominator P : ℚ) * P.coeff m.val) * (q : ℚ) ^ (s - m.val.sum (fun _ n => n)) *
      ((q : ℚ) ^ m.val.sum (fun _ n => n) * ∏ i, x i ^ m.val i) = _
  calc
    _ = (polynomialDenominator P : ℚ) *
        ((q : ℚ) ^ (s - m.val.sum (fun _ n => n)) * (q : ℚ) ^ m.val.sum (fun _ n => n)) *
        (P.coeff m.val * ∏ i, x i ^ m.val i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hm]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem abs_aeval_le_box_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ)
    (v : σ → ℝ) {A B : ℝ} {s : ℕ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hcoeff : ∀ m, |((P.coeff m : ℚ) : ℝ)| ≤ A) (hv : ∀ i, |v i| ≤ B)
    (hdegree : P.totalDegree ≤ s) :
    |aeval v P| ≤ P.support.card * A * B ^ s := by
  classical
  change |P.eval₂ (algebraMap ℚ ℝ) v| ≤ _
  rw [eval₂_eq']
  calc
    _ ≤ ∑ m ∈ P.support, |algebraMap ℚ ℝ (P.coeff m) * ∏ i, v i ^ m i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ P.support, A * B ^ s := by
      apply Finset.sum_le_sum
      intro m hm
      rw [abs_mul, Finset.abs_prod]
      have hprod : (∏ i, |v i ^ m i|) ≤ B ^ s := by
        calc
          _ = ∏ i, |v i| ^ m i := by simp only [abs_pow]
          _ ≤ ∏ i, B ^ m i :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hv i) _)
          _ = B ^ (∑ i, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ B ^ s := by
            apply pow_le_pow_right₀ hB
            have hmdegree := (le_totalDegree hm).trans hdegree
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdegree
      exact mul_le_mul (hcoeff m) hprod (by positivity) hA
    _ = _ := by simp [mul_assoc]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

theorem abs_aeval_sub_aeval_box_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ)
    (v w : σ → ℝ) {A B δ : ℝ} {s : ℕ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hcoeff : ∀ m, |((P.coeff m : ℚ) : ℝ)| ≤ A)
    (hv : ∀ i, |v i| ≤ B) (hw : ∀ i, |w i| ≤ B) (hvw : ∀ i, |v i - w i| ≤ δ)
    (hdegree : P.totalDegree ≤ s) :
    |aeval v P - aeval w P| ≤
      P.support.card * A * Fintype.card σ * s * B ^ (s * (Fintype.card σ + 1)) * δ := by
  classical
  have hmonomial (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      |(∏ i, v i ^ m i) - ∏ i, w i ^ m i| ≤
        Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ := by
    have hmdeg (i : σ) : m i ≤ s :=
      (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hdegree)
    have hpow (u : σ → ℝ) (hu : ∀ i, |u i| ≤ B) (i : σ) : |u i ^ m i| ≤ B ^ s := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hu i) _).trans (pow_le_pow_right₀ hB (hmdeg i))
    simpa only [Finset.card_univ] using
      abs_finset_prod_sub_prod_le Finset.univ (fun i => v i ^ m i) (fun i => w i ^ m i)
        (one_le_pow₀ hB) (by positivity)
        (fun i _ => hpow v hv i) (fun i _ => hpow w hw i)
        (fun i _ => abs_pow_sub_pow_box_bound hB hδ (hv i) (hw i) (hvw i) (hmdeg i))
  change |P.eval₂ (algebraMap ℚ ℝ) v - P.eval₂ (algebraMap ℚ ℝ) w| ≤ _
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ P.support, |algebraMap ℚ ℝ (P.coeff m) * ∏ i, v i ^ m i -
          algebraMap ℚ ℝ (P.coeff m) * ∏ i, w i ^ m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ P.support, A * (Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hcoeff m) (hmonomial m hm) (abs_nonneg _) hA
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_add, Nat.mul_one, pow_add, pow_mul]
      ring

theorem lipschitzOn_mvPolynomial_aeval_box {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ)
    (A B : ℝ≥0) {s : ℕ} (hB : 1 ≤ B)
    (hcoeff : ∀ m, |((P.coeff m : ℚ) : ℝ)| ≤ A) (hdegree : P.totalDegree ≤ s) :
    LipschitzOnWith ((P.support.card : ℝ≥0) * A * Fintype.card σ * s *
      B ^ (s * (Fintype.card σ + 1))) (fun v : σ → ℝ => aeval v P)
      {v | ∀ i, |v i| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [Real.dist_eq]
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hdiff (i : σ) : |v i - w i| ≤ dist v w := by
    simpa only [Real.dist_eq] using dist_le_pi_dist v w i
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow] using
    abs_aeval_sub_aeval_box_bound P v w A.coe_nonneg hBr dist_nonneg hcoeff hv hw hdiff hdegree

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem monomialScale_mul_normalized_prod {σ : Type*} [Fintype σ]
    (T v : σ → ℝ) (hT : ∀ i, 0 < T i) (α : σ →₀ ℕ) :
    monomialScale T α * (∏ i, (v i / T i) ^ α i) = ∏ i, v i ^ α i := by
  classical
  rw [monomialScale, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow, mul_div_cancel₀ _ (hT i).ne']

theorem abs_eval_le_scaled_box_bound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (T v : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M)
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale T α)
    (hv : ∀ i, |v i| ≤ T i) :
    |eval v P| ≤ P.support.card * M := by
  classical
  have hv' (i : σ) : |v i / T i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hT i), div_le_one (hT i)]
    exact hv i
  change |P.eval₂ (RingHom.id ℝ) v| ≤ _
  rw [eval₂_eq']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _α ∈ P.support, M := by
      apply Finset.sum_le_sum
      intro α _
      change |P.coeff α * ∏ i, v i ^ α i| ≤ M
      rw [← monomialScale_mul_normalized_prod T v hT α, abs_mul,
        abs_mul, abs_of_pos (monomialScale_pos T hT α)]
      have hprod : |∏ i, (v i / T i) ^ α i| ≤ 1 := by
        rw [Finset.abs_prod]
        apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro i _
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hv' i)
      calc
        _ ≤ (M / monomialScale T α) * (monomialScale T α * 1) :=
          mul_le_mul (hcoeff α)
            (mul_le_mul_of_nonneg_left hprod (monomialScale_pos T hT α).le)
            (mul_nonneg (monomialScale_pos T hT α).le (abs_nonneg _))
            (div_nonneg hM (monomialScale_pos T hT α).le)
        _ = M := by rw [mul_one, div_mul_cancel₀ _ (monomialScale_pos T hT α).ne']
    _ = _ := by simp

theorem abs_eval_sub_eval_scaled_box_bound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (T v w : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M δ : ℝ} {s : ℕ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale T α)
    (hv : ∀ i, |v i| ≤ T i) (hw : ∀ i, |w i| ≤ T i)
    (hvw : ∀ i, |v i - w i| ≤ T i * δ) (hdegree : P.totalDegree ≤ s) :
    |eval v P - eval w P| ≤ P.support.card * M * Fintype.card σ * s * δ := by
  classical
  have hunit (u : σ → ℝ) (hu : ∀ i, |u i| ≤ T i) (i : σ) :
      |u i / T i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hT i), div_le_one (hT i)]
    exact hu i
  have hdiff (i : σ) : |v i / T i - w i / T i| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos (hT i), div_le_iff₀ (hT i), mul_comm]
    exact hvw i
  have hmonomial (α : σ →₀ ℕ) (hα : α ∈ P.support) :
      |(∏ i, (v i / T i) ^ α i) - ∏ i, (w i / T i) ^ α i| ≤
        Fintype.card σ * (δ * s) := by
    have hdeg (i : σ) : α i ≤ s :=
      (monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans hdegree)
    have hpow (u : σ → ℝ) (hu : ∀ i, |u i| ≤ T i) (i : σ) :
        |(u i / T i) ^ α i| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hunit u hu i)
    have hp (i : σ) : |(v i / T i) ^ α i - (w i / T i) ^ α i| ≤ δ * s := by
      simpa only [one_pow, mul_one] using abs_pow_sub_pow_box_bound
        (le_refl (1 : ℝ)) hδ (hunit v hv i) (hunit w hw i) (hdiff i) (hdeg i)
    simpa only [Finset.card_univ, one_pow, mul_one] using
      abs_finset_prod_sub_prod_le Finset.univ
        (fun i => (v i / T i) ^ α i) (fun i => (w i / T i) ^ α i)
        (le_refl (1 : ℝ)) (mul_nonneg hδ (Nat.cast_nonneg s))
        (fun i _ => hpow v hv i) (fun i _ => hpow w hw i) (fun i _ => hp i)
  change |P.eval₂ (RingHom.id ℝ) v - P.eval₂ (RingHom.id ℝ) w| ≤ _
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _α ∈ P.support, M * (Fintype.card σ * (δ * s)) := by
      apply Finset.sum_le_sum
      intro α hα
      change |P.coeff α * ∏ i, v i ^ α i - P.coeff α * ∏ i, w i ^ α i| ≤ _
      rw [← mul_sub, ← monomialScale_mul_normalized_prod T v hT α,
        ← monomialScale_mul_normalized_prod T w hT α, ← mul_sub,
        abs_mul, abs_mul, abs_of_pos (monomialScale_pos T hT α)]
      calc
        _ ≤ (M / monomialScale T α) *
            (monomialScale T α * (Fintype.card σ * (δ * s))) :=
          mul_le_mul (hcoeff α)
            (mul_le_mul_of_nonneg_left (hmonomial α hα) (monomialScale_pos T hT α).le)
            (mul_nonneg (monomialScale_pos T hT α).le (abs_nonneg _))
            (div_nonneg hM (monomialScale_pos T hT α).le)
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (monomialScale_pos T hT α).ne']
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem rational_polynomial_eval_sub_integer_multiple {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (q s l : ℕ) (hq : 0 < q) (hdegree : P.totalDegree ≤ s)
    (x y : σ → ℚ) (hx : x ∈ denominatorGrid q) (hy : y ∈ denominatorGrid q)
    (hxy : x - y ∈ scaledIntegerGrid (l * polynomialDenominator P * q ^ s)) :
    ∃ k : ℤ, eval x P - eval y P = (l : ℚ) * k := by
  classical
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  obtain ⟨v, hv⟩ := hxy
  let T := l * polynomialDenominator P * q ^ s
  let Q := integralNumeratorPolynomial P q s
  have hdiff : ∀ i, (T : ℤ) ∣ z i - w i := by
    intro i
    refine ⟨(q : ℤ) * v i, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hi := congrFun hv i
    change x i - y i = (T : ℚ) * (v i : ℚ) at hi
    have hzi : (q : ℚ) * x i = (z i : ℚ) := hz i
    have hwi : (q : ℚ) * y i = (w i : ℚ) := hw i
    rw [← hzi, ← hwi, ← mul_sub, hi]
    ring
  obtain ⟨k, hk⟩ := integer_polynomial_sub_dvd Q z w (T : ℤ) hdiff
  refine ⟨k, ?_⟩
  have hD : (polynomialDenominator P : ℚ) ≠ 0 := by exact_mod_cast (polynomialDenominator_pos P).ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ (mul_ne_zero hD (pow_ne_zero s hq'))
  calc
    (polynomialDenominator P : ℚ) * (q : ℚ) ^ s * (eval x P - eval y P) =
        ((eval z Q - eval w Q : ℤ) : ℚ) := by
      push_cast
      rw [integralNumeratorPolynomial_eval P q s hdegree x z hz,
        integralNumeratorPolynomial_eval P q s hdegree y w hw]
      ring
    _ = ((T : ℤ) * k : ℤ) := by rw [hk]
    _ = (polynomialDenominator P : ℚ) * (q : ℚ) ^ s * ((l : ℚ) * k) := by
      push_cast
      dsimp [T]
      push_cast
      ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {ι σ : Type*} [Fintype ι]

noncomputable def polynomialFamilyDenominator (P : ι → MvPolynomial σ ℚ) : ℕ :=
  ∏ i, polynomialDenominator (P i)

theorem polynomialFamilyDenominator_pos (P : ι → MvPolynomial σ ℚ) :
    0 < polynomialFamilyDenominator P :=
  Finset.prod_pos (fun i _ => polynomialDenominator_pos (P i))

theorem polynomialDenominator_dvd_family (P : ι → MvPolynomial σ ℚ) (i : ι) :
    polynomialDenominator (P i) ∣ polynomialFamilyDenominator P :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem polynomialDenominator_exp_bound (P : MvPolynomial σ ℚ) {p : ℝ}
    (hp : 0 ≤ p) (a c : ℕ)
    (hcoeff : ∀ m, ((P.coeff m).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hcard : (P.support.card : ℝ) ≤ (p + 2) ^ c) :
    (polynomialDenominator P : ℝ) ≤ Real.exp ((p + 2) ^ (a + c)) := by
  classical
  unfold polynomialDenominator arrayDenominator
  rw [Nat.cast_prod]
  apply product_exponential_budget _ _ hp a c
  · intro i _
    positivity
  · intro i _
    exact hcoeff i.val
  · simpa only [Finset.card_univ, Fintype.card_coe] using hcard

theorem polynomialFamilyDenominator_exp_bound (P : ι → MvPolynomial σ ℚ) {p : ℝ}
    (hp : 0 ≤ p) (a b c : ℕ)
    (hcoeff : ∀ i m, (((P i).coeff m).den : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hcard : ∀ i, ((P i).support.card : ℝ) ≤ (p + 2) ^ c)
    (hι : (Fintype.card ι : ℝ) ≤ (p + 2) ^ b) :
    (polynomialFamilyDenominator P : ℝ) ≤ Real.exp ((p + 2) ^ (a + c + b)) := by
  classical
  unfold polynomialFamilyDenominator
  rw [Nat.cast_prod]
  apply product_exponential_budget _ _ hp (a + c) b
  · intro i _
    positivity
  · intro i _
    exact polynomialDenominator_exp_bound (P i) hp a c (hcoeff i) (hcard i)
  · simpa only [Finset.card_univ] using hι

theorem rational_polynomial_family_eval_sub_mem_grid [Fintype σ]
    (P : ι → MvPolynomial σ ℚ) (q s l : ℕ) (hq : 0 < q)
    (hdegree : ∀ i, (P i).totalDegree ≤ s) (x y : σ → ℚ)
    (hx : x ∈ denominatorGrid q) (hy : y ∈ denominatorGrid q)
    (hxy : x - y ∈ scaledIntegerGrid (l * polynomialFamilyDenominator P * q ^ s)) :
    (fun i => eval x (P i) - eval y (P i)) ∈ scaledIntegerGrid l := by
  classical
  have h (i : ι) : ∃ k : ℤ, eval x (P i) - eval y (P i) = (l : ℚ) * k := by
    apply rational_polynomial_eval_sub_integer_multiple (P i) q s l hq (hdegree i) x y hx hy
    apply scaledIntegerGrid_subset_of_dvd _ hxy
    exact mul_dvd_mul (mul_dvd_mul dvd_rfl (polynomialDenominator_dvd_family P i)) dvd_rfl
  choose z hz using h
  exact ⟨z, funext hz⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem slowPolynomial_oscillation_on_slice {I : Type*} [Fintype I]
    (N : I → ℕ) {q : ℕ} (A : ResidueBoxSlice N q)
    (hA : ∀ i, 0 < A.length i) {ρ M : ℝ} {s : ℕ}
    (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hwidth : ∀ i, (q : ℝ) * A.length i ≤ ρ * N i)
    (P : MvPolynomial I ℝ) (hdegree : P.totalDegree ≤ s)
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (j : ∀ i, Fin (A.length i)) :
    |MvPolynomial.eval (fun i => ((A.point j i).val : ℝ)) P -
        MvPolynomial.eval (fun i => (A.start i : ℝ)) P| ≤
      ((s : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ s * M * Fintype.card I * s * ρ := by
  have hstart (i : I) : A.start i < N i := by
    simpa only [Nat.mul_zero, Nat.add_zero] using A.inside i 0 (hA i)
  have hN (i : I) : (0 : ℝ) < N i := by exact_mod_cast (Nat.zero_le _).trans_lt (hstart i)
  have hv (i : I) : |((A.point j i).val : ℝ)| ≤ (N i : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (A.point j i).isLt.le
  have hw (i : I) : |(A.start i : ℝ)| ≤ (N i : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (hstart i).le
  have hvw (i : I) : |((A.point j i).val : ℝ) - (A.start i : ℝ)| ≤ (N i : ℝ) * ρ := by
    change |((A.start i + q * (j i).val : ℕ) : ℝ) - (A.start i : ℝ)| ≤ _
    rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hj : ((j i).val : ℝ) ≤ A.length i := by exact_mod_cast (j i).isLt.le
    exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg q)).trans (by simpa [mul_comm] using hwidth i)
  have hbound := abs_eval_sub_eval_scaled_box_bound P (fun i => (N i : ℝ))
    (fun i => ((A.point j i).val : ℝ)) (fun i => (A.start i : ℝ)) hN hM hρ hcoeff hv hw hvw hdegree
  have hcard : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ s := by
    exact_mod_cast polynomial_support_card_le P hdegree
  exact hbound.trans (by gcongr)

theorem exists_slowPolynomial_residueSlice {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) {q : ℕ} (hq : 0 < q) {ρ M : ℝ} {s : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : 0 ≤ M)
    (hlarge : ∀ i, 4 * (q : ℝ) ≤ ρ * N i)
    (P : MvPolynomial I ℝ) (hdegree : P.totalDegree ≤ s)
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (f : (∀ i, Fin (N i)) → ℝ) :
    ∃ A : ResidueBoxSlice N q,
      (∀ i, 0 < A.length i ∧ ρ * N i ≤ 4 * q * A.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 j : (∀ i, Fin (A.length i)), f (A.point j)) ∧
      ∀ j : (∀ i, Fin (A.length i)),
        |MvPolynomial.eval (fun i => ((A.point j i).val : ℝ)) P -
            MvPolynomial.eval (fun i => (A.start i : ℝ)) P| ≤
          ((s : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ s * M * Fintype.card I * s * ρ := by
  obtain ⟨A, hA, hscore⟩ := exists_narrow_residueBoxSlice N hq hρ hρ1 hlarge f
  exact ⟨A, fun i => ⟨(hA i).1, (hA i).2.1⟩, hscore,
    slowPolynomial_oscillation_on_slice N A (fun i => (hA i).1) hρ.le hM
      (fun i => (hA i).2.2) P hdegree hcoeff⟩

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem polynomialFamilyDenominator_degree_budget {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℚ) (r : ℕ) {p : ℝ}
    (hdegree : ∀ i, (P i).totalDegree ≤ r) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p)
    (hcoeff : ∀ i m, (((P i).coeff m).den : ℝ) ≤ Real.exp p) :
    (polynomialFamilyDenominator P : ℝ) ≤ Real.exp ((p + (r + 3)) ^ (r + 3)) := by
  let t := p + (r + 3 : ℕ)
  have ht : 3 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hpT : p ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr : (r : ℝ) + 1 ≤ t := by dsimp [t]; push_cast; linarith
  have hvars : (Fintype.card σ : ℝ) + 1 ≤ t := by
    dsimp [t]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hcard : ∀ i, ((P i).support.card : ℝ) ≤ t ^ (r + 1) := by
    intro i
    have h := (Nat.cast_le (α := ℝ)).mpr (polynomial_support_card_le (P i) (hdegree i))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    apply h.trans
    calc
      _ ≤ t * t ^ r := mul_le_mul hr (pow_le_pow_left₀ (by positivity) hvars r) (by positivity) (by linarith)
      _ = t ^ (r + 1) := (pow_succ' _ _).symm
  have hD := polynomialFamilyDenominator_exp_bound P (p := t - 2) (by linarith) 1 1 (r + 1)
    (by intro i m; rw [sub_add_cancel, pow_one]; exact (hcoeff i m).trans (Real.exp_le_exp.mpr hpT))
    (by simpa only [sub_add_cancel] using hcard)
    (by rw [sub_add_cancel, pow_one]; exact hι.trans hpT)
  simpa only [sub_add_cancel, show 1 + (r + 1) + 1 = r + 3 by omega, t, Nat.cast_add, Nat.cast_ofNat] using hD

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem polynomial_integer_value_denominator {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (z : σ → ℤ) :
    ∃ a : ℤ, (polynomialDenominator P : ℚ) * eval (fun i => (z i : ℚ)) P = (a : ℚ) := by
  refine ⟨eval z (integralNumeratorPolynomial P 1 P.totalDegree), ?_⟩
  have h := integralNumeratorPolynomial_eval P 1 P.totalDegree le_rfl
    (fun i => (z i : ℚ)) z (by simp)
  simpa only [Nat.cast_one, one_pow, mul_one] using h.symm

theorem polynomial_family_integer_values_grid {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℚ) (z : σ → ℤ) :
    (fun i => eval (fun j => (z j : ℚ)) (P i)) ∈ denominatorGrid (polynomialFamilyDenominator P) := by
  classical
  have h (i : ι) : ∃ a : ℤ,
      (polynomialFamilyDenominator P : ℚ) * eval (fun j => (z j : ℚ)) (P i) = (a : ℚ) := by
    obtain ⟨k, hk⟩ := polynomialDenominator_dvd_family P i
    obtain ⟨a, ha⟩ := polynomial_integer_value_denominator (P i) z
    refine ⟨(k : ℤ) * a, ?_⟩
    rw [hk, Nat.cast_mul]
    calc
      _ = (k : ℚ) * ((polynomialDenominator (P i) : ℚ) * eval (fun j => (z j : ℚ)) (P i)) := by ring
      _ = _ := by rw [ha]; push_cast; rfl
  choose a ha using h
  exact ⟨a, ha⟩

theorem integer_difference_mem_grid {σ : Type*} (x y : σ → ℤ) (M : ℕ)
    (hxy : ∀ i, (M : ℤ) ∣ x i - y i) :
    (fun i => (x i : ℚ)) - (fun i => (y i : ℚ)) ∈ scaledIntegerGrid M := by
  classical
  choose z hz using hxy
  refine ⟨z, ?_⟩
  funext i
  have hi := congrArg (fun a : ℤ => (a : ℚ)) (hz i)
  push_cast at hi
  exact hi

theorem polynomial_family_integer_congruence {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℚ) (r l : ℕ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (x y : σ → ℤ) (hxy : ∀ j, ((l * polynomialFamilyDenominator P : ℕ) : ℤ) ∣ x j - y j) :
    (fun i => eval (fun j => (x j : ℚ)) (P i) - eval (fun j => (y j : ℚ)) (P i)) ∈
      scaledIntegerGrid l := by
  apply rational_polynomial_family_eval_sub_mem_grid P 1 r l (by omega) hdegree
  · exact ⟨x, by simp⟩
  · exact ⟨y, by simp⟩
  · simpa only [one_pow, mul_one] using integer_difference_mem_grid x y _ hxy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LieCoordinatePolynomials
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module

variable {ι X L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def lieStructureConstants (e : Basis ι ℚ L) (i j k : ι) : ℚ :=
  e.repr ⁅e i, e j⁆ k

theorem lie_coordinate_formula (e : Basis ι ℚ L) (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ ij : ι × ι, lieStructureConstants e ij.1 ij.2 k * e.repr a ij.1 * e.repr b ij.2 := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    lieStructureConstants, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def coordinateRightBracket (c : ι → ι → ι → ℚ) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ) (k : ι) : MvPolynomial (X × ι) ℚ :=
  ∑ ij : ι × ι, C (c ij.1 ij.2 k) * p ij.1 * MvPolynomial.X (x, ij.2)

noncomputable def coordinateBracketList (c : ι → ι → ι → ℚ) :
    List X → (ι → MvPolynomial (X × ι) ℚ) → (ι → MvPolynomial (X × ι) ℚ)
  | [], p => p
  | x :: xs, p => coordinateBracketList c xs (coordinateRightBracket c x p)

noncomputable def dynkinCoordinatePolynomial (c : ι → ι → ι → ℚ)
    (w : FreeSemigroup X) : ι → MvPolynomial (X × ι) ℚ :=
  coordinateBracketList c w.tail (fun i => MvPolynomial.X (w.head, i))

theorem coordinateRightBracket_eval (e : Basis ι ℚ L) (f : X → L)
    (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (x : X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
        (coordinateRightBracket (lieStructureConstants e) x p k) = e.repr ⁅a, f x⁆ k := by
  simp only [coordinateRightBracket, map_sum, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, hp]
  exact (lie_coordinate_formula e a (f x) k).symm

theorem coordinateBracketList_eval (e : Basis ι ℚ L) (f : X → L) (xs : List X)
    (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
        (coordinateBracketList (lieStructureConstants e) xs p k) =
      e.repr (rightBracketList f xs a) k := by
  induction xs generalizing p a with
  | nil => exact hp k
  | cons x xs ih =>
    exact ih (coordinateRightBracket (lieStructureConstants e) x p) ⁅a, f x⁆
      (coordinateRightBracket_eval e f p a hp x)

theorem dynkinCoordinatePolynomial_eval (e : Basis ι ℚ L) (f : X → L)
    (w : FreeSemigroup X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
        (dynkinCoordinatePolynomial (lieStructureConstants e) w k) =
      e.repr (dynkinWord f w) k := by
  apply coordinateBracketList_eval
  intro i
  simp only [aeval_X]

theorem coordinateRightBracket_totalDegree (c : ι → ι → ι → ℚ) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ n) (k : ι) :
    (coordinateRightBracket c x p k).totalDegree ≤ n + 1 := by
  apply totalDegree_finsetSum_le
  intro ij _
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_X]
    have h := totalDegree_mul (C (c ij.1 ij.2 k)) (p ij.1)
    rw [totalDegree_C, zero_add] at h
    exact Nat.add_le_add_right (h.trans (hp ij.1)) 1)

theorem coordinateBracketList_totalDegree (c : ι → ι → ι → ℚ) (xs : List X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ n) (k : ι) :
    (coordinateBracketList c xs p k).totalDegree ≤ n + xs.length := by
  induction xs generalizing p n with
  | nil => exact hp k
  | cons x xs ih =>
    simpa only [coordinateBracketList, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 xs.length] using
      ih (coordinateRightBracket c x p) (coordinateRightBracket_totalDegree c x p hp)

theorem dynkinCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ)
    (w : FreeSemigroup X) (k : ι) :
    (dynkinCoordinatePolynomial c w k).totalDegree ≤ w.length := by
  have h := coordinateBracketList_totalDegree c w.tail
    (fun i => MvPolynomial.X (w.head, i)) (n := 1)
    (fun _ => (totalDegree_X _).le) k
  simpa only [dynkinCoordinatePolynomial, FreeSemigroup.length, Nat.add_comm] using h

noncomputable def bchCoordinatePolynomial (c : ι → ι → ι → ℚ) (s : ℕ)
    (k : ι) : MvPolynomial (Fin 2 × ι) ℚ :=
  ∑ w ∈ bchBracketSupport s,
    C (bchBracketCoefficient s w) * dynkinCoordinatePolynomial c w k

theorem bchCoordinatePolynomial_eval (e : Basis ι ℚ L) (s : ℕ) (a b : L) (k : ι) :
    aeval (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2)
        (bchCoordinatePolynomial (lieStructureConstants e) s k) = e.repr (lieBCH s a b) k := by
  rw [lieBCH_bracket_formula]
  simp only [bchCoordinatePolynomial, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply,
    dynkinCoordinatePolynomial_eval, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply,
    smul_eq_mul]

theorem bchCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ) (s : ℕ) (k : ι) :
    (bchCoordinatePolynomial c s k).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro w hw
  have h := totalDegree_mul (C (bchBracketCoefficient s w)) (dynkinCoordinatePolynomial c w k)
  rw [totalDegree_C, zero_add] at h
  exact h.trans ((dynkinCoordinatePolynomial_totalDegree c w k).trans (bchBracketSupport_length s hw))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NormalizedIntegerDual
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

variable {α K R V : Type*} [Fintype α] [DecidableEq α] [CommRing R]
  [AddCommGroup V] [Module R V]

omit [DecidableEq α] in
theorem frameProjection_form_homogeneous (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R) (hq : ∀ i, (q i).IsHomogeneous 1) (f : Form α K) :
    (frameProjection root difference q (formPolynomial f)).IsHomogeneous 1 := by
  cases f with
  | coordinate v =>
    simpa only [frameProjection, formPolynomial, aeval_X] using
      frameCoordinate_homogeneous root difference q hq v
  | difference i =>
    simpa only [frameProjection, formPolynomial, map_sub, aeval_X, frameCoordinate] using
      (hq i).sub (isHomogeneous_X R none)

theorem frameLift_siteEvaluation (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R)
    (hq : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    (P : MvPolynomial (Option K) R) :
    siteEvaluation (frameLift root difference P) = fun s => eval (affineSite root difference s) P := by
  funext s
  change eval (site s) (frameLift root difference P) = _
  rw [← frameProjection_eval root difference q hq, frameProjection_lift]

theorem exists_affine_vanishing_product
    (root : K → R) (difference : α → K → R) (q : α → MvPolynomial (Option K) R)
    (hlinear : ∀ i, (q i).IsHomogeneous 1)
    (hdual : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    (Λ : MvPolynomial (Option K) R →ₗ[R] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → R) →ₗ[R] V,
      ∀ P, P.IsHomogeneous h → Λ P = L (fun s => eval (affineSite root difference s) P)) :
    ∃ forms : List (MvPolynomial (Option K) R), forms.length = h ∧
      (∀ Q ∈ forms, Q.IsHomogeneous 1 ∧ ∃ f : Form α K,
        Q = frameProjection root difference q (formPolynomial f)) ∧
      (∀ s : Finset α, eval (affineSite root difference s) forms.prod = 0) ∧ Λ forms.prod ≠ 0 := by
  let E := frameProjection root difference q
  let Λ' := Λ.comp E.toLinearMap
  have hnonfactor' : ¬ ∃ L : (Finset α → R) →ₗ[R] V,
      ∀ P, P.IsHomogeneous h → Λ' P = L (siteEvaluation P) := by
    rintro ⟨L, hL⟩
    apply hnonfactor
    refine ⟨L, ?_⟩
    intro P hP
    have he := hL (frameLift root difference P) (frameLift_homogeneous root difference hP)
    change Λ (frameProjection root difference q (frameLift root difference P)) = _ at he
    rw [frameProjection_lift, frameLift_siteEvaluation root difference q hdual] at he
    exact he
  obtain ⟨l, hl, hz, hΛ⟩ := exists_vanishing_product_of_nonfactor Λ' h hnonfactor'
  have hprod : (l.map (fun f => E (formPolynomial f))).prod = E (formProduct l) := by
    simp only [formProduct, map_list_prod, List.map_map, Function.comp_def]
  refine ⟨l.map (fun f => E (formPolynomial f)), ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hl
  · intro Q hQ
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hQ
    exact ⟨frameProjection_form_homogeneous root difference q hlinear f, f, rfl⟩
  · intro s
    rw [hprod]
    exact (frameProjection_eval root difference q hdual s (formProduct l)).trans (hz s)
  · rw [hprod]
    exact hΛ

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators

noncomputable def homogeneousDual {I K R : Type*} [Fintype I] [CommRing R]
    (root : K → R) (selection : I → K) (n : I → R) : MvPolynomial (Option K) R :=
  ∑ j, C (n j) * (X (some (selection j)) - C (root (selection j)) * X none)

theorem homogeneousDual_homogeneous {I K R : Type*} [Fintype I] [CommRing R]
    (root : K → R) (selection : I → K) (n : I → R) :
    (homogeneousDual root selection n).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun j _ =>
    ((isHomogeneous_X R _).sub ((isHomogeneous_X R _).C_mul (root (selection j)))).C_mul (n j))

theorem homogeneousDual_eval {α I K R : Type*} [Fintype I] [CommRing R]
    (root : K → R) (difference : α → K → R) (selection : I → K) (n : I → R)
    (s : Finset α) :
    eval (affineSite root difference s) (homogeneousDual root selection n) =
      ∑ i ∈ s, ∑ j, n j * difference i (selection j) := by
  simp only [homogeneousDual, map_sum, map_mul, map_sub, eval_C, eval_X,
    affineSite, mul_one, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_comm

theorem homogeneousDual_boolean {α I K R : Type*} [DecidableEq α] [Fintype I] [CommRing R]
    (root : K → R) (difference : α → K → R) (selection : I → K) (n : α → I → R)
    (hdual : ∀ i r, (∑ j, n i j * difference r (selection j)) = if i = r then 1 else 0)
    (i : α) (s : Finset α) :
    eval (affineSite root difference s) (homogeneousDual root selection (n i)) =
      if i ∈ s then 1 else 0 := by
  rw [homogeneousDual_eval]
  simp only [hdual, Finset.sum_ite_eq]

noncomputable def pivotDual {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K) (i : α) :
    MvPolynomial (Option K) ℝ :=
  homogeneousDual root selection (fun j => (realDifferencePivot difference selection)⁻¹ j i)

theorem pivotDual_boolean {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hd : (realDifferencePivot difference selection).det ≠ 0) (i : α) (s : Finset α) :
    eval (affineSite root difference s) (pivotDual root difference selection i) = if i ∈ s then 1 else 0 :=
  homogeneousDual_boolean root difference selection _
    (realDifferencePivot_inverse_dual difference selection hd) i s

theorem pivotDual_homogeneous {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K) (i : α) :
    (pivotDual root difference selection i).IsHomogeneous 1 :=
  homogeneousDual_homogeneous root selection _

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

theorem homogeneousDual_mass {I K : Type*} [Fintype I]
    (root : K → ℝ) (selection : I → K) (n : I → ℝ) {H N : ℝ}
    (hN : 0 ≤ N) (hroot : ∀ j, |root (selection j)| ≤ H) (hn : ∀ j, |n j| ≤ N) :
    realPolynomialMass (homogeneousDual root selection n) ≤ (Fintype.card I : ℝ) * (N * (1 + H)) := by
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : I, N * (1 + H) := by
      apply Finset.sum_le_sum
      intro j _
      have hr : realPolynomialMass (C (root (selection j)) * X (none : Option K)) ≤ H := by
        exact (realPolynomialMass_C_mul_le (root (selection j)) (X (none : Option K))).trans
            (by simpa only [realPolynomialMass_X, mul_one] using hroot j)
      have hs : realPolynomialMass (X (some (selection j)) - C (root (selection j)) * X none) ≤ 1 + H := by
        exact (realPolynomialMass_sub_le _ _).trans (by rw [realPolynomialMass_X]; linarith)
      exact (realPolynomialMass_C_mul_le _ _).trans
        (mul_le_mul (hn j) hs (realPolynomialMass_nonneg _) hN)
    _ = _ := by simp

def formMassBound (q : ℕ) (H D Q : ℝ) : ℝ := 2 + H + ((q : ℝ) * D + 1) * Q

theorem frameCoordinate_mass {α K : Type*} [Fintype α]
    (root : K → ℝ) (difference : α → K → ℝ) (q : α → MvPolynomial (Option K) ℝ)
    {H D Q : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hroot : ∀ k, |root k| ≤ H) (hdiff : ∀ i k, |difference i k| ≤ D)
    (hq : ∀ i, realPolynomialMass (q i) ≤ Q) (v : Variable α K) :
    realPolynomialMass (frameCoordinate root difference q v) ≤ formMassBound (Fintype.card α) H D Q := by
  have hnonneg : 0 ≤ (Fintype.card α : ℝ) * D * Q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) hQ
  cases v with
  | none =>
    simp only [frameCoordinate, realPolynomialMass_X, formMassBound]
    nlinarith
  | some v =>
    cases v with
    | inl i =>
      apply (hq i).trans
      unfold formMassBound
      nlinarith
    | inr k =>
      have hr : realPolynomialMass (C (root k) * X (none : Option K)) ≤ H := by
        exact (realPolynomialMass_C_mul_le _ _).trans (by simpa only [realPolynomialMass_X, mul_one] using hroot k)
      have hs : realPolynomialMass (∑ i, C (difference i k) * q i) ≤ (Fintype.card α : ℝ) * (D * Q) := by
        apply (realPolynomialMass_sum_le _ _).trans
        calc
          _ ≤ ∑ _i : α, D * Q := by
            apply Finset.sum_le_sum
            intro i _
            exact (realPolynomialMass_C_mul_le _ _).trans
              (mul_le_mul (hdiff i k) (hq i) (realPolynomialMass_nonneg _) hD)
          _ = _ := by simp
      have ht := realPolynomialMass_sub_le
        (X (some k) - C (root k) * X none) (∑ i, C (difference i k) * q i)
      have hu := realPolynomialMass_sub_le (X (some k)) (C (root k) * X none)
      rw [realPolynomialMass_X] at hu
      change realPolynomialMass (X (some k) - C (root k) * X none - ∑ i, C (difference i k) * q i) ≤ _
      unfold formMassBound
      nlinarith

theorem frameProjection_form_mass {α K : Type*} [Fintype α]
    (root : K → ℝ) (difference : α → K → ℝ) (q : α → MvPolynomial (Option K) ℝ)
    {H D Q : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hroot : ∀ k, |root k| ≤ H) (hdiff : ∀ i k, |difference i k| ≤ D)
    (hq : ∀ i, realPolynomialMass (q i) ≤ Q) (f : Form α K) :
    realPolynomialMass (frameProjection root difference q (formPolynomial f)) ≤
      formMassBound (Fintype.card α) H D Q := by
  cases f with
  | coordinate v =>
    simpa only [frameProjection, formPolynomial, aeval_X] using
      frameCoordinate_mass root difference q hH hD hQ hroot hdiff hq v
  | difference i =>
    simp only [frameProjection, formPolynomial, map_sub, aeval_X, frameCoordinate]
    have hs := realPolynomialMass_sub_le (q i) (X (none : Option K))
    rw [realPolynomialMass_X] at hs
    have hnonneg : 0 ≤ (Fintype.card α : ℝ) * D * Q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) hQ
    have hi := hq i
    unfold formMassBound
    nlinarith

theorem pivotDual_mass {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    {H D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ)
    (hroot : ∀ j, |root (selection j)| ≤ H) (hdiff : ∀ i j, |difference i (selection j)| ≤ D)
    (hdet : κ ≤ |(realDifferencePivot difference selection).det|) (i : α) :
    realPolynomialMass (pivotDual root difference selection i) ≤
      (Fintype.card α : ℝ) *
        ((((Fintype.card α).factorial : ℝ) * D ^ (Fintype.card α - 1) / κ) * (1 + H)) := by
  apply homogeneousDual_mass root selection _ (by positivity) hroot
  intro j
  exact matrix_inverse_entry_abs_le (realDifferencePivot difference selection) hdiff hκ hdet j i

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

noncomputable def scaledFrameForm {α K R : Type*} [Fintype α] [CommRing R]
    (root : K → R) (difference : α → K → R) (a : R)
    (numerator : α → MvPolynomial (Option K) R) : Form α K → MvPolynomial (Option K) R
  | .coordinate none => C a * X none
  | .coordinate (some (.inl i)) => numerator i
  | .coordinate (some (.inr k)) =>
      C a * (X (some k) - C (root k) * X none) - ∑ i, C (difference i k) * numerator i
  | .difference i => numerator i - C a * X none

theorem scaledFrameForm_homogeneous {α K R : Type*} [Fintype α] [CommRing R]
    (root : K → R) (difference : α → K → R) (a : R)
    (numerator : α → MvPolynomial (Option K) R)
    (hn : ∀ i, (numerator i).IsHomogeneous 1) (f : Form α K) :
    (scaledFrameForm root difference a numerator f).IsHomogeneous 1 := by
  cases f with
  | coordinate v =>
    cases v with
    | none => exact (isHomogeneous_X R _).C_mul a
    | some v =>
      cases v with
      | inl i => exact hn i
      | inr k =>
        apply (((isHomogeneous_X R _).sub ((isHomogeneous_X R _).C_mul (root k))).C_mul a).sub
        exact IsHomogeneous.sum _ _ _ (fun i _ => (hn i).C_mul (difference i k))
  | difference i => exact (hn i).sub ((isHomogeneous_X R _).C_mul a)

theorem scaledFrameForm_map {α K R S : Type*} [Fintype α] [CommRing R] [CommRing S]
    (ρ : R →+* S) (root : K → R) (difference : α → K → R) (a : R)
    (numerator : α → MvPolynomial (Option K) R) (q : α → MvPolynomial (Option K) S)
    (hn : ∀ i, map ρ (numerator i) = C (ρ a) * q i) (f : Form α K) :
    map ρ (scaledFrameForm root difference a numerator f) =
      C (ρ a) * frameProjection (fun k => ρ (root k)) (fun i k => ρ (difference i k)) q (formPolynomial f) := by
  cases f with
  | coordinate v =>
    cases v with
    | none => simp [scaledFrameForm, frameProjection, formPolynomial, frameCoordinate]
    | some v =>
      cases v with
      | inl i => simpa only [scaledFrameForm, frameProjection, formPolynomial, aeval_X, frameCoordinate] using hn i
      | inr k =>
        have hs : (∑ i, C (ρ (difference i k)) * (C (ρ a) * q i)) =
            C (ρ a) * ∑ i, C (ρ (difference i k)) * q i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        simp only [scaledFrameForm, map_sub, map_mul, map_sum, map_C, map_X, hn,
          frameProjection, formPolynomial, aeval_X, frameCoordinate]
        rw [hs]
        ring
  | difference i =>
    simp only [scaledFrameForm, map_sub, map_mul, map_C, map_X, hn,
      frameProjection, formPolynomial, aeval_X, frameCoordinate]
    ring

theorem affineSite_map {α K R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (root : K → R) (difference : α → K → R) (s : Finset α) :
    affineSite (fun k => ρ (root k)) (fun i k => ρ (difference i k)) s = ρ ∘ affineSite root difference s := by
  funext v
  cases v <;> simp [affineSite]

theorem affineSite_eval_map {α K R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (root : K → R) (difference : α → K → R) (s : Finset α)
    (P : MvPolynomial (Option K) R) :
    eval (affineSite (fun k => ρ (root k)) (fun i k => ρ (difference i k)) s) (map ρ P) =
      ρ (eval (affineSite root difference s) P) := by
  rw [affineSite_map]
  exact (map_eval ρ _ P).symm

theorem scaledFrameProduct_map {α K R S : Type*} [Fintype α] [CommRing R] [CommRing S]
    (ρ : R →+* S) (root : K → R) (difference : α → K → R) (a : R)
    (numerator : α → MvPolynomial (Option K) R) (q : α → MvPolynomial (Option K) S)
    (hn : ∀ i, map ρ (numerator i) = C (ρ a) * q i) (l : List (Form α K)) :
    map ρ ((l.map (scaledFrameForm root difference a numerator)).prod) =
      C ((ρ a) ^ l.length) *
        frameProjection (fun k => ρ (root k)) (fun i k => ρ (difference i k)) q (formProduct l) := by
  induction l with
  | nil => simp [formProduct_nil]
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, scaledFrameForm_map ρ root difference a numerator q hn,
      ih, List.length_cons, pow_succ, map_mul, formProduct_cons]
    ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

variable {α K V : Type*} [Fintype α] [DecidableEq α]
  [AddCommGroup V] [Module ℝ V]

theorem exists_bounded_vanishing_product
    (root : K → ℝ) (difference : α → K → ℝ) (q : α → MvPolynomial (Option K) ℝ)
    (hlinear : ∀ i, (q i).IsHomogeneous 1)
    (hdual : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    {H D Q : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hroot : ∀ k, |root k| ≤ H) (hdiff : ∀ i k, |difference i k| ≤ D)
    (hq : ∀ i, realPolynomialMass (q i) ≤ Q)
    (Λ : MvPolynomial (Option K) ℝ →ₗ[ℝ] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → ℝ) →ₗ[ℝ] V,
      ∀ P, P.IsHomogeneous h → Λ P = L (fun s => eval (affineSite root difference s) P)) :
    ∃ forms : List (MvPolynomial (Option K) ℝ), forms.length = h ∧
      (∀ P ∈ forms, P.IsHomogeneous 1 ∧ realPolynomialMass P ≤ formMassBound (Fintype.card α) H D Q) ∧
      (∀ s : Finset α, ∃ P ∈ forms, eval (affineSite root difference s) P = 0) ∧ Λ forms.prod ≠ 0 := by
  obtain ⟨forms, hlen, hforms, hz, hΛ⟩ :=
    exists_affine_vanishing_product root difference q hlinear hdual Λ h hnonfactor
  refine ⟨forms, hlen, ?_, ?_, hΛ⟩
  · intro P hP
    obtain ⟨hhom, f, rfl⟩ := hforms P hP
    exact ⟨hhom, frameProjection_form_mass root difference q hH hD hQ hroot hdiff hq f⟩
  · intro s
    have hp : (forms.map (fun P => eval (affineSite root difference s) P)).prod = 0 := by
      simpa only [map_list_prod] using hz s
    exact List.mem_map.mp (List.prod_eq_zero_iff.mp hp)

theorem exists_pivot_vanishing_product
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    {H D κ : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hroot : ∀ k, |root k| ≤ H) (hdiff : ∀ i k, |difference i k| ≤ D)
    (hdet : κ ≤ |(realDifferencePivot difference selection).det|)
    (Λ : MvPolynomial (Option K) ℝ →ₗ[ℝ] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → ℝ) →ₗ[ℝ] V,
      ∀ P, P.IsHomogeneous h → Λ P = L (fun s => eval (affineSite root difference s) P)) :
    let Q := (Fintype.card α : ℝ) *
      ((((Fintype.card α).factorial : ℝ) * D ^ (Fintype.card α - 1) / κ) * (1 + H))
    ∃ forms : List (MvPolynomial (Option K) ℝ), forms.length = h ∧
      (∀ P ∈ forms, P.IsHomogeneous 1 ∧ realPolynomialMass P ≤ formMassBound (Fintype.card α) H D Q) ∧
      (∀ s : Finset α, ∃ P ∈ forms, eval (affineSite root difference s) P = 0) ∧ Λ forms.prod ≠ 0 := by
  intro Q
  have hd : (realDifferencePivot difference selection).det ≠ 0 := by
    intro he
    rw [he, abs_zero] at hdet
    linarith
  apply exists_bounded_vanishing_product root difference (pivotDual root difference selection)
    (pivotDual_homogeneous root difference selection) (pivotDual_boolean root difference selection hd)
    hH hD (show 0 ≤ Q by dsimp [Q]; positivity) hroot hdiff _ Λ h hnonfactor
  intro i
  exact pivotDual_mass root difference selection hD hκ
    (fun j => hroot (selection j)) (fun i j => hdiff i (selection j)) hdet i

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators

def integerDifferencePivot {α K : Type*} (difference : α → K → ℤ) (selection : α → K) :
    Matrix α α ℤ := fun i j => difference i (selection j)

theorem integerDifferencePivot_adjugate_dual {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℤ) (selection : α → K) (i s : α) :
    (∑ j, (integerDifferencePivot difference selection).adjugate j i * difference s (selection j)) =
      if i = s then (integerDifferencePivot difference selection).det else 0 := by
  have he := congrFun (congrFun (Matrix.mul_adjugate (integerDifferencePivot difference selection)) s) i
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, integerDifferencePivot, mul_comm, eq_comm] using he

noncomputable def integerPivotNumerator {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K) (i : α) :
    MvPolynomial (Option K) ℤ :=
  homogeneousDual root selection (fun j => (integerDifferencePivot difference selection).adjugate j i)

theorem integerPivotNumerator_homogeneous {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K) (i : α) :
    (integerPivotNumerator root difference selection i).IsHomogeneous 1 :=
  homogeneousDual_homogeneous root selection _

theorem integerPivotNumerator_eval {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K) (i : α) (s : Finset α) :
    eval (affineSite root difference s) (integerPivotNumerator root difference selection i) =
      if i ∈ s then (integerDifferencePivot difference selection).det else 0 := by
  rw [integerPivotNumerator, homogeneousDual_eval]
  simp only [integerDifferencePivot_adjugate_dual, Finset.sum_ite_eq]

theorem integerDifferencePivot_det_cast {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℤ) (selection : α → K) :
    ((integerDifferencePivot difference selection).det : ℝ) =
      (realDifferencePivot (fun i k => (difference i k : ℝ)) selection).det :=
  (Int.castRingHom ℝ).map_det _

theorem integerDifferencePivot_adjugate_cast {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℤ) (selection : α → K) (i j : α) :
    ((integerDifferencePivot difference selection).adjugate i j : ℝ) =
      (realDifferencePivot (fun i k => (difference i k : ℝ)) selection).adjugate i j := by
  exact congrFun (congrFun ((Int.castRingHom ℝ).map_adjugate (integerDifferencePivot difference selection)) i) j

theorem integerDifferencePivot_det_bound {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℤ) (selection : α → K) {D : ℝ}
    (hdiff : ∀ i j, |(difference i (selection j) : ℝ)| ≤ D) :
    |((integerDifferencePivot difference selection).det : ℝ)| ≤
      (Fintype.card α).factorial * D ^ Fintype.card α := by
  rw [integerDifferencePivot_det_cast]
  exact matrix_det_abs_le_uniform_bound _ hdiff

theorem integerDifferencePivot_adjugate_bound {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℤ) (selection : α → K) {D : ℝ}
    (hdiff : ∀ i j, |(difference i (selection j) : ℝ)| ≤ D) (i j : α) :
    |((integerDifferencePivot difference selection).adjugate i j : ℝ)| ≤
      (Fintype.card α).factorial * D ^ (Fintype.card α - 1) := by
  rw [integerDifferencePivot_adjugate_cast]
  exact matrix_adjugate_entry_abs_le _ hdiff i j

theorem homogeneousDual_map {I K R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (ρ : R →+* S) (root : K → R) (selection : I → K) (n : I → R) :
    map ρ (homogeneousDual root selection n) =
      homogeneousDual (fun k => ρ (root k)) selection (fun i => ρ (n i)) := by
  simp only [homogeneousDual, map_sum, map_mul, map_sub, map_C, map_X]

theorem integerPivotNumerator_mass {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K) {H D : ℝ} (hD : 0 ≤ D)
    (hroot : ∀ j, |(root (selection j) : ℝ)| ≤ H)
    (hdiff : ∀ i j, |(difference i (selection j) : ℝ)| ≤ D) (i : α) :
    realPolynomialMass (map (Int.castRingHom ℝ) (integerPivotNumerator root difference selection i)) ≤
      (Fintype.card α : ℝ) *
        (((Fintype.card α).factorial * D ^ (Fintype.card α - 1)) * (1 + H)) := by
  rw [integerPivotNumerator, homogeneousDual_map]
  apply homogeneousDual_mass _ selection _ (by positivity) hroot
  intro j
  exact integerDifferencePivot_adjugate_bound difference selection hdiff j i

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

noncomputable def normalizedIntegerDual {α K : Type*} (a : ℤ)
    (numerator : α → MvPolynomial (Option K) ℤ) (i : α) : MvPolynomial (Option K) ℝ :=
  (a : ℝ)⁻¹ • map (Int.castRingHom ℝ) (numerator i)

theorem normalizedIntegerDual_clear {α K : Type*} (a : ℤ) (ha : a ≠ 0)
    (numerator : α → MvPolynomial (Option K) ℤ) (i : α) :
    map (Int.castRingHom ℝ) (numerator i) = C (a : ℝ) * normalizedIntegerDual a numerator i := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [← smul_eq_C_mul, normalizedIntegerDual, smul_smul, mul_inv_cancel₀ ha', one_smul]

theorem normalizedIntegerDual_homogeneous {α K : Type*} (a : ℤ)
    (numerator : α → MvPolynomial (Option K) ℤ)
    (hn : ∀ i, (numerator i).IsHomogeneous 1) (i : α) :
    (normalizedIntegerDual a numerator i).IsHomogeneous 1 := by
  simpa only [normalizedIntegerDual, smul_eq_C_mul] using
    ((hn i).map (Int.castRingHom ℝ)).C_mul (a : ℝ)⁻¹

theorem normalizedIntegerDual_boolean {α K : Type*} [DecidableEq α]
    (root : K → ℤ) (difference : α → K → ℤ) (a : ℤ) (ha : a ≠ 0)
    (numerator : α → MvPolynomial (Option K) ℤ)
    (hn : ∀ i s, eval (affineSite root difference s) (numerator i) = if i ∈ s then a else 0)
    (i : α) (s : Finset α) :
    eval (affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s)
      (normalizedIntegerDual a numerator i) = if i ∈ s then 1 else 0 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have he := affineSite_eval_map (Int.castRingHom ℝ) root difference s (numerator i)
  simp only [Int.coe_castRingHom] at he
  rw [normalizedIntegerDual, smul_eval, he, hn]
  by_cases hi : i ∈ s <;> simp [hi, ha']

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RationalPolynomialGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem polynomial_rational_value_denominator {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (q s : ℕ) (hdegree : P.totalDegree ≤ s)
    (x : σ → ℚ) (hx : x ∈ denominatorGrid q) :
    ∃ a : ℤ, ((polynomialDenominator P * q ^ s : ℕ) : ℚ) * eval x P = (a : ℚ) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨eval z (integralNumeratorPolynomial P q s), ?_⟩
  have h := integralNumeratorPolynomial_eval P q s hdegree x z hz
  simpa only [Nat.cast_mul, Nat.cast_pow] using h.symm

theorem polynomial_family_rational_values_grid {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℚ) (q s : ℕ) (hdegree : ∀ i, (P i).totalDegree ≤ s)
    (x : σ → ℚ) (hx : x ∈ denominatorGrid q) :
    (fun i => eval x (P i)) ∈ denominatorGrid (polynomialFamilyDenominator P * q ^ s) := by
  classical
  have h (i : ι) : ∃ a : ℤ,
      ((polynomialFamilyDenominator P * q ^ s : ℕ) : ℚ) * eval x (P i) = (a : ℚ) := by
    obtain ⟨k, hk⟩ := polynomialDenominator_dvd_family P i
    obtain ⟨a, ha⟩ := polynomial_rational_value_denominator (P i) q s (hdegree i) x hx
    refine ⟨(k : ℤ) * a, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_pow] at ha
    rw [hk]
    simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (k : ℚ) * ((polynomialDenominator (P i) : ℚ) * (q : ℚ) ^ s * eval x (P i)) := by ring
      _ = _ := by rw [ha]
  choose a ha using h
  exact ⟨a, ha⟩

theorem pairInput_mem_denominatorGrid {ι : Type*} (a b : ι → ℚ) (q : ℕ)
    (ha : a ∈ denominatorGrid q) (hb : b ∈ denominatorGrid q) :
    (fun xi : Fin 2 × ι => (![a, b] xi.1) xi.2) ∈ denominatorGrid q := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨fun xi => (![u, v] xi.1) xi.2, ?_⟩
  rintro ⟨i, j⟩
  fin_cases i
  · exact hu j
  · exact hv j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LieCoordinateHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def lieCoordinateHeight (d H n : ℕ) : ℕ :=
  (d ^ 2 + H + 2) ^ ((2 * d ^ 2 + 2) ^ n)

theorem lieCoordinateHeight_pos (d H n : ℕ) : 0 < lieCoordinateHeight d H n := by
  unfold lieCoordinateHeight
  positivity

theorem lieCoordinateHeight_mono_length (d H : ℕ) : Monotone (lieCoordinateHeight d H) := by
  intro m n hmn
  unfold lieCoordinateHeight
  exact Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by omega) hmn)

theorem lieCoordinateHeight_step (d H n : ℕ) :
    (d ^ 2 + 1) * (H * lieCoordinateHeight d H n) ^ (d ^ 2) ≤
      lieCoordinateHeight d H (n + 1) := by
  let A := d ^ 2 + H + 2
  let N := d ^ 2
  let E := (2 * N + 2) ^ n
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by dsimp [N]; omega)
  have hH : H ≤ A := by dsimp [A]; omega
  have hN : N + 1 ≤ A := by dsimp [A, N]; omega
  change (N + 1) * (H * A ^ E) ^ N ≤ A ^ ((2 * N + 2) ^ (n + 1))
  calc
    (N + 1) * (H * A ^ E) ^ N ≤ A * (A * A ^ E) ^ N :=
      Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hH) _)
    _ = A ^ (1 + (1 + E) * N) := by
      rw [← pow_succ', ← pow_mul, ← pow_succ']
      congr 1
      ring
    _ ≤ A ^ ((2 * N + 2) ^ (n + 1)) := by
      apply Nat.pow_le_pow_right hA
      rw [pow_succ]
      change 1 + (1 + E) * N ≤ E * (2 * N + 2)
      nlinarith

variable {ι X : Type*} [Fintype ι]

theorem coordinateRightBracket_height (c : ι → ι → ι → ℚ) {H K : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ)
    (hp : ∀ i, RationalPolynomialHeightLE (p i) K) (k : ι) :
    RationalPolynomialHeightLE (coordinateRightBracket c x p k)
      ((Fintype.card ι ^ 2 + 1) * (H * K) ^ (Fintype.card ι ^ 2)) := by
  have h := RationalPolynomialHeightLE.sum
    (fun ij : ι × ι => C (c ij.1 ij.2 k) * p ij.1 * MvPolynomial.X (x, ij.2))
    (fun ij => (RationalPolynomialHeightLE.C_mul (hc ij.1 ij.2 k) (hp ij.1)).mul_X (x, ij.2))
  simpa only [coordinateRightBracket, Fintype.card_prod, pow_two] using h

theorem coordinateBracketList_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (xs : List X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, RationalPolynomialHeightLE (p i) (lieCoordinateHeight (Fintype.card ι) H n))
    (k : ι) :
    RationalPolynomialHeightLE (coordinateBracketList c xs p k)
      (lieCoordinateHeight (Fintype.card ι) H (n + xs.length)) := by
  induction xs generalizing p n with
  | nil => exact hp k
  | cons x xs ih =>
    have hstep : ∀ i, RationalPolynomialHeightLE (coordinateRightBracket c x p i)
        (lieCoordinateHeight (Fintype.card ι) H (n + 1)) := fun i =>
      (coordinateRightBracket_height c hc x p hp i).mono (lieCoordinateHeight_step _ _ _)
    simpa only [coordinateBracketList, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 xs.length] using ih (coordinateRightBracket c x p) hstep

theorem dynkinCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (w : FreeSemigroup X) (k : ι) :
    RationalPolynomialHeightLE (dynkinCoordinatePolynomial c w k)
      (lieCoordinateHeight (Fintype.card ι) H w.length) := by
  have h := coordinateBracketList_height c hc w.tail
    (fun i => MvPolynomial.X (w.head, i)) (n := 0)
    (fun i => (RationalPolynomialHeightLE.X (w.head, i)).mono
      (lieCoordinateHeight_pos (Fintype.card ι) H 0)) k
  apply h.mono
  apply lieCoordinateHeight_mono_length
  change 0 + w.tail.length ≤ w.tail.length + 1
  omega

noncomputable def bchCoordinateHeight (s d H : ℕ) : ℕ :=
  ((bchBracketSupport s).card + 1) *
    (bchCoefficientHeight s * lieCoordinateHeight d H s) ^ (bchBracketSupport s).card

theorem bchCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (s : ℕ) (k : ι) :
    RationalPolynomialHeightLE (bchCoordinatePolynomial c s k)
      (bchCoordinateHeight s (Fintype.card ι) H) := by
  apply RationalPolynomialHeightLE.sum_finset
  intro w hw
  exact RationalPolynomialHeightLE.C_mul (bchBracketCoefficient_height s hw)
    ((dynkinCoordinatePolynomial_height c hc w k).mono
      (lieCoordinateHeight_mono_length _ _ (bchBracketSupport_length s hw)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegralAffineModeRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

def integerFormMassBound (n : ℕ) (H D A B : ℝ) : ℝ := A * (2 + H) + ((n : ℝ) * D + 1) * B

theorem scaledFrameForm_mass {α K : Type*} [Fintype α]
    (root : K → ℤ) (difference : α → K → ℤ) (a : ℤ)
    (numerator : α → MvPolynomial (Option K) ℤ) {H D A B : ℝ}
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (ha : |(a : ℝ)| ≤ A) (hn : ∀ i, realPolynomialMass (map (Int.castRingHom ℝ) (numerator i)) ≤ B)
    (f : Form α K) :
    realPolynomialMass (map (Int.castRingHom ℝ) (scaledFrameForm root difference a numerator f)) ≤
      integerFormMassBound (Fintype.card α) H D A B := by
  have hcross : 0 ≤ (Fintype.card α : ℝ) * D * B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) hB
  have hax : realPolynomialMass (C (a : ℝ) * X (none : Option K)) ≤ A := by
    exact (realPolynomialMass_C_mul_le _ _).trans (by simpa only [realPolynomialMass_X, mul_one] using ha)
  have hbase (k : K) : realPolynomialMass (X (some k) - C (root k : ℝ) * X (none : Option K)) ≤ 1 + H := by
    have hr : realPolynomialMass (C (root k : ℝ) * X (none : Option K)) ≤ H := by
      exact (realPolynomialMass_C_mul_le _ _).trans (by simpa only [realPolynomialMass_X, mul_one] using hroot k)
    exact (realPolynomialMass_sub_le _ _).trans (by rw [realPolynomialMass_X]; linarith)
  cases f with
  | coordinate v =>
    cases v with
    | none =>
      simp only [scaledFrameForm, map_mul, map_C, map_X, Int.coe_castRingHom]
      exact hax.trans (by unfold integerFormMassBound; nlinarith)
    | some v =>
      cases v with
      | inl i =>
        exact (hn i).trans (by unfold integerFormMassBound; nlinarith)
      | inr k =>
        have hp : realPolynomialMass (C (a : ℝ) * (X (some k) - C (root k : ℝ) * X none)) ≤ A * (1 + H) :=
          (realPolynomialMass_C_mul_le _ _).trans
            (mul_le_mul ha (hbase k) (realPolynomialMass_nonneg _) hA)
        have hs : realPolynomialMass (∑ i, C (difference i k : ℝ) * map (Int.castRingHom ℝ) (numerator i)) ≤
            (Fintype.card α : ℝ) * (D * B) := by
          apply (realPolynomialMass_sum_le _ _).trans
          calc
            _ ≤ ∑ _i : α, D * B := by
              apply Finset.sum_le_sum
              intro i _
              exact (realPolynomialMass_C_mul_le _ _).trans
                (mul_le_mul (hdiff i k) (hn i) (realPolynomialMass_nonneg _) hD)
            _ = _ := by simp
        simp only [scaledFrameForm, map_sub, map_mul, map_sum, map_C, map_X, Int.coe_castRingHom]
        apply (realPolynomialMass_sub_le _ _).trans
        unfold integerFormMassBound
        nlinarith
  | difference i =>
    simp only [scaledFrameForm, map_sub, map_mul, map_C, map_X, Int.coe_castRingHom]
    apply (realPolynomialMass_sub_le _ _).trans
    have hi := hn i
    unfold integerFormMassBound
    nlinarith

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

theorem exists_affine_vanishing_labels {α K R V : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [AddCommGroup V] [Module R V]
    (root : K → R) (difference : α → K → R) (q : α → MvPolynomial (Option K) R)
    (hdual : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    (Λ : MvPolynomial (Option K) R →ₗ[R] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → R) →ₗ[R] V,
      ∀ P, P.IsHomogeneous h → Λ P = L (fun s => eval (affineSite root difference s) P)) :
    ∃ l : List (Form α K), l.length = h ∧
      (∀ s, eval (affineSite root difference s) (frameProjection root difference q (formProduct l)) = 0) ∧
      Λ (frameProjection root difference q (formProduct l)) ≠ 0 := by
  let E := frameProjection root difference q
  let Λ' := Λ.comp E.toLinearMap
  have hn : ¬ ∃ L : (Finset α → R) →ₗ[R] V,
      ∀ P, P.IsHomogeneous h → Λ' P = L (siteEvaluation P) := by
    rintro ⟨L, hL⟩
    apply hnonfactor
    refine ⟨L, ?_⟩
    intro P hP
    have he := hL (frameLift root difference P) (frameLift_homogeneous root difference hP)
    change Λ (frameProjection root difference q (frameLift root difference P)) = _ at he
    rw [frameProjection_lift, frameLift_siteEvaluation root difference q hdual] at he
    exact he
  obtain ⟨l, hl, hz, hΛ⟩ := exists_vanishing_product_of_nonfactor Λ' h hn
  refine ⟨l, hl, ?_, hΛ⟩
  intro s
  exact (frameProjection_eval root difference q hdual s (formProduct l)).trans (hz s)

theorem exists_integer_vanishing_product {α K V : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module ℝ V]
    (root : K → ℤ) (difference : α → K → ℤ) (a : ℤ) (ha : a ≠ 0)
    (numerator : α → MvPolynomial (Option K) ℤ)
    (hlinear : ∀ i, (numerator i).IsHomogeneous 1)
    (hdual : ∀ i s, eval (affineSite root difference s) (numerator i) = if i ∈ s then a else 0)
    (Λ : MvPolynomial (Option K) ℝ →ₗ[ℝ] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → ℝ) →ₗ[ℝ] V,
      ∀ P, P.IsHomogeneous h → Λ P =
        L (fun s => eval (affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) P)) :
    ∃ forms : List (MvPolynomial (Option K) ℤ), forms.length = h ∧
      (∀ P ∈ forms, P.IsHomogeneous 1 ∧ ∃ f : Form α K, P = scaledFrameForm root difference a numerator f) ∧
      (∀ s : Finset α, ∃ P ∈ forms, eval (affineSite root difference s) P = 0) ∧
      Λ (map (Int.castRingHom ℝ) forms.prod) ≠ 0 := by
  let q := normalizedIntegerDual a numerator
  obtain ⟨l, hl, hz, hΛ⟩ := exists_affine_vanishing_labels
    (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) q
    (normalizedIntegerDual_boolean root difference a ha numerator hdual) Λ h hnonfactor
  have hm := scaledFrameProduct_map (Int.castRingHom ℝ) root difference a numerator q
    (normalizedIntegerDual_clear a ha numerator) l
  simp only [Int.coe_castRingHom] at hm
  let forms := l.map (scaledFrameForm root difference a numerator)
  have hzero (s : Finset α) : eval (affineSite root difference s) forms.prod = 0 := by
    have he := affineSite_eval_map (Int.castRingHom ℝ) root difference s forms.prod
    simp only [Int.coe_castRingHom] at he
    have hc : ((eval (affineSite root difference s) forms.prod : ℤ) : ℝ) = 0 := by
      rw [← he]
      change eval _ (map (Int.castRingHom ℝ) ((l.map (scaledFrameForm root difference a numerator)).prod)) = 0
      rw [hm, map_mul, eval_C, hz, mul_zero]
    exact_mod_cast hc
  refine ⟨forms, ?_, ?_, ?_, ?_⟩
  · simpa only [forms, List.length_map] using hl
  · intro P hP
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hP
    exact ⟨scaledFrameForm_homogeneous root difference a numerator hlinear f, f, rfl⟩
  · intro s
    have hp : (forms.map (fun P => eval (affineSite root difference s) P)).prod = 0 := by
      simpa only [map_list_prod] using hzero s
    exact List.mem_map.mp (List.prod_eq_zero_iff.mp hp)
  · change Λ (map (Int.castRingHom ℝ) ((l.map (scaledFrameForm root difference a numerator)).prod)) ≠ 0
    rw [hm, ← smul_eq_C_mul, map_smul]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact smul_ne_zero (pow_ne_zero _ ha') hΛ

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

theorem exists_bounded_integer_vanishing_product {α K V : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module ℝ V]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K)
    (hdet : (integerDifferencePivot difference selection).det ≠ 0)
    {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (Λ : MvPolynomial (Option K) ℝ →ₗ[ℝ] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → ℝ) →ₗ[ℝ] V,
      ∀ P, P.IsHomogeneous h → Λ P =
        L (fun s => eval (affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) P)) :
    let A := ((Fintype.card α).factorial : ℝ) * D ^ Fintype.card α
    let B := (Fintype.card α : ℝ) *
      ((((Fintype.card α).factorial : ℝ) * D ^ (Fintype.card α - 1)) * (1 + H))
    ∃ forms : List (MvPolynomial (Option K) ℤ), forms.length = h ∧
      (∀ P ∈ forms, P.IsHomogeneous 1 ∧
        realPolynomialMass (map (Int.castRingHom ℝ) P) ≤ integerFormMassBound (Fintype.card α) H D A B) ∧
      (∀ s : Finset α, ∃ P ∈ forms, eval (affineSite root difference s) P = 0) ∧
      Λ (map (Int.castRingHom ℝ) forms.prod) ≠ 0 := by
  intro A B
  let a := (integerDifferencePivot difference selection).det
  let numerator := integerPivotNumerator root difference selection
  obtain ⟨forms, hlen, hforms, hz, hΛ⟩ := exists_integer_vanishing_product root difference a hdet numerator
    (integerPivotNumerator_homogeneous root difference selection)
    (integerPivotNumerator_eval root difference selection) Λ h hnonfactor
  refine ⟨forms, hlen, ?_, hz, hΛ⟩
  intro P hP
  obtain ⟨hhom, f, rfl⟩ := hforms P hP
  refine ⟨hhom, scaledFrameForm_mass root difference a numerator hH hD
    (show 0 ≤ A by dsimp [A]; positivity) (show 0 ≤ B by dsimp [B]; positivity) hroot hdiff ?_ ?_ f⟩
  · exact integerDifferencePivot_det_bound difference selection (fun i j => hdiff i (selection j))
  · intro i
    exact integerPivotNumerator_mass root difference selection hD
      (fun j => hroot (selection j)) (fun i j => hdiff i (selection j)) i

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHDenominatorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def bchCoordinateDenominator (e : Basis ι ℚ L) (s : ℕ) : ℕ :=
  polynomialFamilyDenominator (bchCoordinatePolynomial (lieStructureConstants e) s)

theorem bchCoordinateDenominator_pos (e : Basis ι ℚ L) (s : ℕ) :
    0 < bchCoordinateDenominator e s := polynomialFamilyDenominator_pos _

theorem lieBCH_mem_denominatorGrid (e : Basis ι ℚ L) (s q : ℕ) (a b : L)
    (ha : e.equivFun a ∈ denominatorGrid q) (hb : e.equivFun b ∈ denominatorGrid q) :
    e.equivFun (lieBCH s a b) ∈ denominatorGrid (bchCoordinateDenominator e s * q ^ s) := by
  have h := polynomial_family_rational_values_grid
    (bchCoordinatePolynomial (lieStructureConstants e) s) q s
    (bchCoordinatePolynomial_totalDegree _ s)
    (fun xi : Fin 2 × ι => (![e.equivFun a, e.equivFun b] xi.1) xi.2)
    (pairInput_mem_denominatorGrid (e.equivFun a) (e.equivFun b) q ha hb)
  have he : (fun k => MvPolynomial.eval
      (fun xi : Fin 2 × ι => (![e.equivFun a, e.equivFun b] xi.1) xi.2)
      (bchCoordinatePolynomial (lieStructureConstants e) s k)) = e.equivFun (lieBCH s a b) := by
    funext k
    have hi : (fun xi : Fin 2 × ι => (![e.equivFun a, e.equivFun b] xi.1) xi.2) =
        (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2) := by
      funext xi
      rcases xi with ⟨i, j⟩
      fin_cases i <;> rfl
    rw [hi]
    exact bchCoordinatePolynomial_eval e s a b k
  rw [he] at h
  exact h

end Erdos3

end

section

namespace Erdos3

theorem lieCoordinateHeight_le_exp (d H n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (lieCoordinateHeight d H n : ℝ) ≤ Real.exp ((p + 2) ^ (3 * n + 2)) := by
  have hd2 : (d : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  have hpexp : Real.exp p ≤ Real.exp (p ^ 2 + 1) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (p - 1)])
  have hsmall : (d : ℝ) ^ 2 + 2 ≤ Real.exp (p ^ 2 + 1) := by
    have h := Real.add_one_le_exp (p ^ 2 + 1)
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hbase : (d : ℝ) ^ 2 + H + 2 ≤ Real.exp ((p + 2) ^ 2) := by
    calc
      _ ≤ 2 * Real.exp (p ^ 2 + 1) := by linarith [hH.trans hpexp]
      _ ≤ Real.exp 1 * Real.exp (p ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (p ^ 2 + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hexponent : ((2 * d ^ 2 + 2) ^ n : ℕ) ≤ (p + 2) ^ (3 * n) := by
    push_cast
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [pow_nonneg hp 3]
  unfold lieCoordinateHeight
  push_cast
  calc
    _ ≤ (Real.exp ((p + 2) ^ 2)) ^ ((2 * d ^ 2 + 2) ^ n) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((2 * d ^ 2 + 2) ^ n : ℕ) : ℝ) * (p + 2) ^ 2) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((p + 2) ^ (3 * n) * (p + 2) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexponent (by positivity))
    _ = _ := by rw [pow_add]

theorem bchCoordinateHeight_le_exp (s d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hc : (bchCoefficientHeight s : ℝ) ≤ Real.exp p)
    (hm : ((bchBracketSupport s).card : ℝ) ≤ p) :
    (bchCoordinateHeight s d H : ℝ) ≤ Real.exp ((p + 2) ^ (3 * s + 5)) := by
  have hlie := lieCoordinateHeight_le_exp d H s hp hd hH
  have hpbudget : p ≤ (p + 2) ^ (3 * s + 2) := le_power_budget hp (by omega)
  have hprod : ((bchCoefficientHeight s * lieCoordinateHeight d H s : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ (3 * s + 3)) := by
    push_cast
    calc
      _ ≤ Real.exp ((p + 2) ^ (3 * s + 2)) * Real.exp ((p + 2) ^ (3 * s + 2)) :=
        mul_le_mul (hc.trans (Real.exp_le_exp.mpr hpbudget)) hlie
          (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * (p + 2) ^ (3 * s + 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show 3 * s + 3 = (3 * s + 2) + 1 by omega,
          pow_succ (p + 2) (3 * s + 2)]
        nlinarith [pow_nonneg (by linarith : 0 ≤ p + 2) (3 * s + 2)]
  have hcard : ((bchBracketSupport s).card : ℝ) ≤ (p + 2) ^ 1 := by
    rw [pow_one]
    linarith
  exact rational_sum_cost_le_exp (bchBracketSupport s).card
    (bchCoefficientHeight s * lieCoordinateHeight d H s) hp (3 * s + 3) 1 hprod hcard

theorem exists_bchCoordinateHeight_exp_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (p : ℝ), 0 ≤ p → (d : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (bchCoordinateHeight s d H : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  let C := bchCoefficientHeight s + (bchBracketSupport s).card + 3 * s + 7
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro d H p hp hd hH
  let q : ℝ := p + bchCoefficientHeight s + (bchBracketSupport s).card
  have hpq : p ≤ q := by
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) (bchCoefficientHeight s),
      Nat.cast_nonneg (α := ℝ) (bchBracketSupport s).card]
  have hq : 0 ≤ q := hp.trans hpq
  have hc : (bchCoefficientHeight s : ℝ) ≤ Real.exp q := by
    have h := Real.add_one_le_exp q
    dsimp [q]
    dsimp [q] at h
    linarith [Nat.cast_nonneg (α := ℝ) (bchBracketSupport s).card]
  have hm : ((bchBracketSupport s).card : ℝ) ≤ q := by
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) (bchCoefficientHeight s)]
  have hbound := bchCoordinateHeight_le_exp s d H hq (hd.trans hpq)
    (hH.trans (Real.exp_le_exp.mpr hpq)) hc hm
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  have hbase : q + 2 ≤ p + C := by
    dsimp [q, C]
    push_cast
    nlinarith
  calc
    (q + 2) ^ (3 * s + 5) ≤ (p + C) ^ (3 * s + 5) :=
      pow_le_pow_left₀ (by linarith) hbase _
    _ ≤ (p + C) ^ C := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)

theorem exists_bch_coordinate_polynomials_exp_height (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Module.Basis ι ℚ L) (H : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      ∃ P : ι → MvPolynomial (Fin 2 × ι) ℚ,
        (∀ (a b : L) k,
          MvPolynomial.aeval (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2) (P k) =
            e.repr (lieBCH s a b) k) ∧
        (∀ k, (P k).totalDegree ≤ s) ∧
        ∀ k m, (((P k).coeff m).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (((P k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_bchCoordinateHeight_exp_budget s
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hp hd hH hc
  refine ⟨bchCoordinatePolynomial (lieStructureConstants e) s,
    bchCoordinatePolynomial_eval e s, bchCoordinatePolynomial_totalDegree _ s, ?_⟩
  intro k m
  have hheight := bchCoordinatePolynomial_height (lieStructureConstants e) hc s k m
  have hbound := hbudget (Fintype.card ι) H p hp hd hH
  constructor
  · exact (Nat.cast_le.mpr hheight.1).trans hbound
  · exact (Nat.cast_le.mpr hheight.2).trans hbound

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_bchCoordinateDenominator_exp_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (bchCoordinateDenominator e s : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨c, _, hc⟩ := exists_bchCoordinateHeight_exp_budget s
  let R : Polynomial ℕ :=
    (2 * Polynomial.X + (Polynomial.X + Polynomial.C c) ^ c + Polynomial.C (s + 3)) ^ (s + 3)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hp hd hH hstructure
  let q : ℝ := 2 * p + (p + c) ^ c
  have hpower : 0 ≤ (p + c) ^ c := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hheight := hc (Fintype.card ι) H p hp hd hH
  have hcoeff : ∀ i α, (((bchCoordinatePolynomial (lieStructureConstants e) s i).coeff α).den : ℝ) ≤
      Real.exp q := by
    intro i α
    exact (Nat.cast_le.mpr (bchCoordinatePolynomial_height (lieStructureConstants e) hstructure s i α).2).trans
      (hheight.trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith)))
  have hinputs : (Fintype.card (Fin 2 × ι) : ℝ) ≤ q := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [q]
    linarith
  have hD := polynomialFamilyDenominator_degree_budget (bchCoordinatePolynomial (lieStructureConstants e) s)
    s (bchCoordinatePolynomial_totalDegree _ s) hq (hd.trans hpq) hinputs hcoeff
  have hpoly : (q + (s + 3)) ^ (s + 3) ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  exact hD.trans (Real.exp_le_exp.mpr hpoly)

theorem exists_bch_rational_closure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ q ∣ m ∧
        ∀ a b : L, e.equivFun a ∈ denominatorGrid q → e.equivFun b ∈ denominatorGrid q →
          e.equivFun (lieBCH s a b) ∈ denominatorGrid m := by
  obtain ⟨K, _, hK⟩ := exists_bchCoordinateDenominator_exp_budget s
  refine ⟨K + s + 5, by omega, ?_⟩
  intro ι L _ _ _ e H p hp hd hH hstructure q hq hqp
  let D := bchCoordinateDenominator e s
  let m := q * D * q ^ s
  have hD : 0 < D := bchCoordinateDenominator_pos e s
  have hqm : q ∣ m := ⟨D * q ^ s, Nat.mul_assoc q D (q ^ s)⟩
  have hDm : D * q ^ s ∣ m := ⟨q,
    (Nat.mul_assoc q D (q ^ s)).trans (Nat.mul_comm q (D * q ^ s))⟩
  refine ⟨m, Nat.mul_pos (Nat.mul_pos hq hD) (pow_pos hq _), ?_, hqm, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using conjugation_grid_allowance_le_exp K s q D q hp hqp
      (hK e H p hp hd hH hstructure) hqp
  · intro a b ha hb
    exact denominatorGrid_subset_of_dvd hDm (lieBCH_mem_denominatorGrid e s q a b ha hb)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LieCoordinateScalarExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module

variable {ι X R L : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L]

theorem lie_coordinate_formula_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ ij : ι × ι, algebraMap ℚ R (c ij.1 ij.2 k) * e.repr a ij.1 * e.repr b ij.2 := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coordinateRightBracket_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (x : X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
      (coordinateRightBracket c x p k) = e.repr ⁅a, f x⁆ k := by
  simp only [coordinateRightBracket, map_sum, map_mul, aeval_C, aeval_X, hp]
  exact (lie_coordinate_formula_over e c hc a (f x) k).symm

variable [LieAlgebra ℚ L]

theorem coordinateBracketList_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (xs : List X) (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
        (coordinateBracketList c xs p k) = e.repr (rightBracketList f xs a) k := by
  induction xs generalizing p a with
  | nil => exact hp k
  | cons x xs ih =>
    exact ih (coordinateRightBracket c x p) ⁅a, f x⁆
      (coordinateRightBracket_eval_over e c hc f p a hp x)

theorem dynkinCoordinatePolynomial_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (w : FreeSemigroup X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (dynkinCoordinatePolynomial c w k) =
      e.repr (dynkinWord f w) k := by
  apply coordinateBracketList_eval_over e c hc
  intro i
  simp only [aeval_X]

variable [IsScalarTower ℚ R L]

theorem bchCoordinatePolynomial_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (s : ℕ) (a b : L) (k : ι) :
    aeval (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2)
      (bchCoordinatePolynomial c s k) = e.repr (lieBCH s a b) k := by
  change _ = e.coord k (lieBCH s a b)
  rw [lieBCH_bracket_formula]
  simp only [bchCoordinatePolynomial, map_sum, map_mul, aeval_C,
    dynkinCoordinatePolynomial_eval_over e c hc,
    LinearMap.map_smul_of_tower, Algebra.smul_def, Basis.coord_apply]

theorem exists_bch_coordinate_polynomials_over_exp_height (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (e : Basis ι R L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ),
      (∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∃ P : ι → MvPolynomial (Fin 2 × ι) ℚ,
        (∀ (a b : L) k,
          aeval (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2) (P k) =
            e.repr (lieBCH s a b) k) ∧
        (∀ k, (P k).totalDegree ≤ s) ∧
        ∀ k m, (((P k).coeff m).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (((P k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_bchCoordinateHeight_exp_budget s
  refine ⟨C, hC, ?_⟩
  intro e c H p hstructure hp hd hH hc
  refine ⟨bchCoordinatePolynomial c s,
    bchCoordinatePolynomial_eval_over e c hstructure s, bchCoordinatePolynomial_totalDegree c s, ?_⟩
  intro k m
  have hheight := bchCoordinatePolynomial_height c hc s k m
  have hbound := hbudget (Fintype.card ι) H p hp hd hH
  constructor
  · exact (Nat.cast_le.mpr hheight.1).trans hbound
  · exact (Nat.cast_le.mpr hheight.2).trans hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LieStructureTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def transportedLieConstants (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (i j k : κ) : ℚ :=
  ∑ abc : ι × (ι × ι), P k abc.1 * c abc.2.1 abc.2.2 abc.1 * S abc.2.1 i * S abc.2.2 j

omit [Fintype κ] in
theorem transportedLieConstants_height (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) {Hc HP HS : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) Hc)
    (hP : ∀ i j, RationalHeightLE (P i j) HP)
    (hS : ∀ i j, RationalHeightLE (S i j) HS) (i j k : κ) :
    RationalHeightLE (transportedLieConstants c P S i j k)
      ((Fintype.card ι ^ 3 + 1) * (HP * Hc * HS * HS) ^ (Fintype.card ι ^ 3)) := by
  classical
  have h := rationalHeightLE_sum
    (fun abc : ι × (ι × ι) => P k abc.1 * c abc.2.1 abc.2.2 abc.1 * S abc.2.1 i * S abc.2.2 j)
    (fun abc => (((hP k abc.1).mul (hc abc.2.1 abc.2.2 abc.1)).mul (hS abc.2.1 i)).mul (hS abc.2.2 j))
  simpa only [transportedLieConstants, Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc] using h

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

omit [Fintype κ] in
theorem transportedLieConstants_formula (e : Basis ι ℚ L) (P : Matrix κ ι ℚ)
    (S : Matrix ι κ ℚ) (a b : L) (i j k : κ)
    (ha : ∀ u, e.repr a u = S u i) (hb : ∀ u, e.repr b u = S u j) :
    (P *ᵥ e.repr ⁅a, b⁆) k = transportedLieConstants (lieStructureConstants e) P S i j k := by
  classical
  simp only [Matrix.mulVec, dotProduct, transportedLieConstants, lie_coordinate_formula,
    ha, hb, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem basisMatrix_mulVec (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L)
    (x : κ → ℚ) :
    LinearMap.toMatrix b e φ *ᵥ x = e.equivFun (φ (b.equivFun.symm x)) := by
  have h := LinearMap.toMatrix_mulVec_repr b e φ (b.equivFun.symm x)
  simpa only [← b.equivFun_apply, LinearEquiv.apply_symm_apply, ← e.equivFun_apply] using h

omit [DecidableEq ι] in
theorem basisMatrix_injective (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L)
    (hφ : Function.Injective φ) : Function.Injective (LinearMap.toMatrix b e φ).mulVec := by
  intro x y hxy
  rw [basisMatrix_mulVec, basisMatrix_mulVec] at hxy
  exact b.equivFun.symm.injective (hφ (e.equivFun.injective hxy))

omit [DecidableEq ι] in
theorem basisMatrix_surjective (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L)
    (hφ : Function.Surjective φ) : Function.Surjective (LinearMap.toMatrix b e φ).mulVec := by
  intro y
  obtain ⟨x, hx⟩ := hφ (e.equivFun.symm y)
  refine ⟨b.equivFun x, ?_⟩
  rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]

omit [DecidableEq ι] in

theorem lieStructureConstants_embedding (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (P : Matrix κ ι ℚ)
    (hP : P * LinearMap.toMatrix b e φ.toLinearMap = 1) (i j k : κ) :
    lieStructureConstants b i j k = transportedLieConstants (lieStructureConstants e)
      P (LinearMap.toMatrix b e φ.toLinearMap) i j k := by
  have hretract (x : M) : P *ᵥ e.repr (φ x) = b.repr x := by
    change P *ᵥ e.repr (φ.toLinearMap x) = b.repr x
    rw [← LinearMap.toMatrix_mulVec_repr b e φ.toLinearMap x, Matrix.mulVec_mulVec,
      hP, Matrix.one_mulVec]
  rw [lieStructureConstants, ← congrFun (hretract ⁅b i, b j⁆) k, LieHom.map_lie]
  apply transportedLieConstants_formula
  · intro u
    exact (LinearMap.toMatrix_apply b e φ.toLinearMap u i).symm
  · intro u
    exact (LinearMap.toMatrix_apply b e φ.toLinearMap u j).symm

theorem lieStructureConstants_section (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (σ : M →ₗ[ℚ] L) (hσ : ∀ x, φ (σ x) = x) (i j k : κ) :
    lieStructureConstants b i j k = transportedLieConstants (lieStructureConstants e)
      (LinearMap.toMatrix e b φ.toLinearMap) (LinearMap.toMatrix b e σ) i j k := by
  have hbracket : ⁅b i, b j⁆ = φ ⁅σ (b i), σ (b j)⁆ := by rw [LieHom.map_lie, hσ, hσ]
  rw [lieStructureConstants, hbracket]
  change (b.repr (φ.toLinearMap ⁅σ (b i), σ (b j)⁆)) k = _
  rw [← congrFun (LinearMap.toMatrix_mulVec_repr e b φ.toLinearMap ⁅σ (b i), σ (b j)⁆) k]
  apply transportedLieConstants_formula
  · intro u
    exact (LinearMap.toMatrix_apply b e σ u i).symm
  · intro u
    exact (LinearMap.toMatrix_apply b e σ u j).symm

theorem basisMatrix_section (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) (S : Matrix ι κ ℚ)
    (hS : LinearMap.toMatrix e b φ * S = 1) (x : M) :
    φ (Matrix.toLin b e S x) = x := by
  apply b.equivFun.injective
  change (b.repr (φ (Matrix.toLin b e S x)) : κ → ℚ) = b.repr x
  rw [← LinearMap.toMatrix_mulVec_repr e b φ, Matrix.repr_toLin,
    Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]

theorem lieStructureConstants_quotient_matrix (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (S : Matrix ι κ ℚ)
    (hS : LinearMap.toMatrix e b φ.toLinearMap * S = 1) (i j k : κ) :
    lieStructureConstants b i j k = transportedLieConstants (lieStructureConstants e)
      (LinearMap.toMatrix e b φ.toLinearMap) S i j k := by
  simpa only [LinearMap.toMatrix_toLin] using
    lieStructureConstants_section e b φ (Matrix.toLin b e S)
      (basisMatrix_section e b φ.toLinearMap S hS) i j k

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHNonlinearRemainder
noncomputable section
namespace OAI

section

namespace Erdos3
variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem map_freeLie_lift (φ : L →ₗ⁅ℚ⁆ M) (f : X → L) (p : FreeLieAlgebra ℚ X) :
    φ (FreeLieAlgebra.lift ℚ f p) = FreeLieAlgebra.lift ℚ (fun x => φ (f x)) p := by
  have h : φ.comp (FreeLieAlgebra.lift ℚ f) = FreeLieAlgebra.lift ℚ (fun x => φ (f x)) := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp
  exact DFunLike.congr_fun h p

theorem map_lieBCH (φ : L →ₗ⁅ℚ⁆ M) (s : ℕ) (a b : L) :
    φ (lieBCH s a b) = lieBCH s (φ a) (φ b) := by
  have hf : (fun x : Fin 2 => φ (![a, b] x)) = ![φ a, φ b] := by
    funext x
    fin_cases x <;> rfl
  simpa only [lieBCH, hf] using map_freeLie_lift φ ![a, b] (bchLiePolynomial s)

attribute [local instance] LieRing.ofAssociativeRing

noncomputable def scaledFreeLieEval (s : ℕ) :
    FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ TruncatedSeries (FreeAlgebra ℚ X) s :=
  FreeLieAlgebra.lift ℚ (scaledFreeGenerator s)

@[simp] theorem scaledFreeLieEval_of (s : ℕ) (x : X) :
    scaledFreeLieEval s (FreeLieAlgebra.of ℚ x) = scaledFreeGenerator s x :=
  FreeLieAlgebra.lift_of_apply _ _

theorem scaledFreeLieEval_eq (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    scaledFreeLieEval s p = truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion p)) := by
  have h : FreeAlgebra.lift ℚ (scaledFreeGenerator (X := X) s) =
      (truncatedSeriesMk s).comp freeScaleSeries := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [scaledFreeGenerator]
  change FreeLieAlgebra.lift ℚ (scaledFreeGenerator s) p = _
  rw [← freeLieAssociativeExpansion_eval, h]
  rfl

theorem lie_lift_eq_of_scaledFreeLieEval_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (h : scaledFreeLieEval s p = scaledFreeLieEval s q) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  apply lie_lift_eq_of_scaled_series_eq f hnil
  simpa only [scaledFreeLieEval_eq] using h

end Erdos3

end

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
attribute [local instance] LieRing.ofAssociativeRing

theorem scaledFreeGenerator_mem_layer (s : ℕ) {X : Type*} (x : X) :
    scaledFreeGenerator s x ∈ (truncatedSeriesFiltration (A := FreeAlgebra ℚ X) s).layer 1 :=
  truncatedSeriesLayer_one.mpr (scaledFreeGenerator_positive s x)

theorem lieBCH_assoc (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a b c : L) :
    lieBCH s (lieBCH s a b) c = lieBCH s a (lieBCH s b c) := by
  let x : Fin 3 → FreeLieAlgebra ℚ (Fin 3) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 3)) s
  have hx (i : Fin 3) : scaledFreeGenerator s i ∈ F.layer 1 := scaledFreeGenerator_mem_layer s i
  have h : scaledFreeLieEval s (lieBCH s (lieBCH s (x 0) (x 1)) (x 2)) =
      scaledFreeLieEval s (lieBCH s (x 0) (lieBCH s (x 1) (x 2))) := by
    simp only [map_lieBCH, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq (hx 0) (hx 1), F.lieBCH_eq (hx 1) (hx 2),
      F.lieBCH_eq (F.bch_mem le_rfl (hx 0) (hx 1)) (hx 2),
      F.lieBCH_eq (hx 0) (F.bch_mem le_rfl (hx 1) (hx 2))]
    exact nilpotentBCH_assoc (F.layerAlgebra 1) F.positive_nilpotent (hx 0) (hx 1) (hx 2)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b, c] hnil h
  simpa only [map_lieBCH, x, FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] using he

theorem lieBCH_zero_left (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a : L) :
    lieBCH s 0 a = a := by
  let x : FreeLieAlgebra ℚ (Fin 1) := FreeLieAlgebra.of ℚ 0
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 1)) s
  have hx : scaledFreeGenerator s (0 : Fin 1) ∈ F.layer 1 := scaledFreeGenerator_mem_layer s 0
  have h : scaledFreeLieEval s (lieBCH s 0 x) = scaledFreeLieEval s x := by
    simp only [map_lieBCH, map_zero, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq (F.layer 1).zero_mem hx]
    exact nilpotentBCH_zero_left (F.isNilpotent_of_mem le_rfl hx)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq (fun _ : Fin 1 => a) hnil h
  simpa only [map_lieBCH, map_zero, x, FreeLieAlgebra.lift_of_apply] using he

theorem lieBCH_neg_left (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a : L) :
    lieBCH s (-a) a = 0 := by
  let x : FreeLieAlgebra ℚ (Fin 1) := FreeLieAlgebra.of ℚ 0
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 1)) s
  have hx : scaledFreeGenerator s (0 : Fin 1) ∈ F.layer 1 := scaledFreeGenerator_mem_layer s 0
  have h : scaledFreeLieEval s (lieBCH s (-x) x) = scaledFreeLieEval s 0 := by
    simp only [map_lieBCH, map_neg, map_zero, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq ((F.layer 1).neg_mem hx) hx]
    exact nilpotentBCH_neg_left (F.isNilpotent_of_mem le_rfl hx)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq (fun _ : Fin 1 => a) hnil h
  simpa only [map_lieBCH, map_neg, map_zero, x, FreeLieAlgebra.lift_of_apply] using he

structure NilpotentLieBCHGroup (L : Type*) [LieRing L] [LieAlgebra ℚ L] (s : ℕ)
    (_hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) where
  coord : L

namespace NilpotentLieBCHGroup
variable {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

@[ext] theorem ext {a b : NilpotentLieBCHGroup L s hnil} (h : a.coord = b.coord) : a = b := by
  cases a
  cases b
  cases h
  rfl

noncomputable instance : Mul (NilpotentLieBCHGroup L s hnil) where
  mul a b := ⟨lieBCH s a.coord b.coord⟩

instance : One (NilpotentLieBCHGroup L s hnil) where
  one := ⟨0⟩

instance : Inv (NilpotentLieBCHGroup L s hnil) where
  inv a := ⟨-a.coord⟩

@[simp] theorem coord_mul (a b : NilpotentLieBCHGroup L s hnil) :
    (a * b).coord = lieBCH s a.coord b.coord := rfl
@[simp] theorem coord_one : (1 : NilpotentLieBCHGroup L s hnil).coord = 0 := rfl
@[simp] theorem coord_inv (a : NilpotentLieBCHGroup L s hnil) : (a⁻¹).coord = -a.coord := rfl

noncomputable instance : Group (NilpotentLieBCHGroup L s hnil) :=
  Group.ofLeftAxioms
    (fun a b c => ext (lieBCH_assoc hnil a.coord b.coord c.coord))
    (fun a => ext (lieBCH_zero_left hnil a.coord))
    (fun a => ext (lieBCH_neg_left hnil a.coord))

noncomputable def map {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥} (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM where
  toFun a := ⟨φ a.coord⟩
  map_one' := ext (map_zero φ)
  map_mul' a b := ext (map_lieBCH φ s a.coord b.coord)

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

noncomputable def lieBCHList (s : ℕ) (f : X → L) : List X → L
  | [] => 0
  | x :: xs => lieBCH s (f x) (lieBCHList s f xs)

theorem map_lieBCHList (φ : L →ₗ⁅ℚ⁆ M) (s : ℕ) (f : X → L) (xs : List X) :
    φ (lieBCHList s f xs) = lieBCHList s (fun x => φ (f x)) xs := by
  induction xs with
  | nil => exact map_zero φ
  | cons x xs ih => simp only [lieBCHList, map_lieBCH, ih]

theorem lieBCHList_group_prod (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (f : X → L) (xs : List X) :
    ((xs.map (fun x => (⟨f x⟩ : NilpotentLieBCHGroup L s hnil))).prod).coord =
      lieBCHList s f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, NilpotentLieBCHGroup.coord_mul, lieBCHList, ih]

noncomputable def bchProductLiePolynomial (s : ℕ) (xs : List X) : FreeLieAlgebra ℚ X :=
  freeLieTruncation s (lieBCHList s (FreeLieAlgebra.of ℚ) xs)

theorem bchProductLiePolynomial_eval (s : ℕ)
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (f : X → L) (xs : List X) :
    FreeLieAlgebra.lift ℚ f (bchProductLiePolynomial s xs) = lieBCHList s f xs := by
  rw [bchProductLiePolynomial, lift_freeLieTruncation f hnil, map_lieBCHList]
  congr 1
  funext x
  exact FreeLieAlgebra.lift_of_apply _ _

theorem bchProductLiePolynomial_support_length (s : ℕ) (xs : List X)
    {w : FreeSemigroup X} (hw : w ∈ (freeLieWordExpansion (bchProductLiePolynomial s xs)).coeff.support) :
    w.length ≤ s := freeLieTruncation_support_length s _ hw

end Erdos3

end

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem lieBCH_mem (K : LieSubalgebra ℚ L) (s : ℕ) {a b : L}
    (ha : a ∈ K) (hb : b ∈ K) : lieBCH s a b ∈ K := by
  have h := map_lieBCH K.incl s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K)
  change ((lieBCH s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K) : K) : L) = lieBCH s a b at h
  rw [← h]
  exact (lieBCH s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K)).property

namespace NilpotentLieBCHGroup
variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def subgroup (K : LieSubalgebra ℚ L) : Subgroup (NilpotentLieBCHGroup L s hnil) where
  carrier := {a | a.coord ∈ K}
  one_mem' := K.zero_mem
  mul_mem' ha hb := lieBCH_mem K s ha hb
  inv_mem' ha := K.neg_mem ha

@[simp] theorem mem_subgroup (K : LieSubalgebra ℚ L) (a : NilpotentLieBCHGroup L s hnil) :
    a ∈ subgroup K ↔ a.coord ∈ K := Iff.rfl

end NilpotentLieBCHGroup

def lieQuotientMap (I : LieIdeal ℚ L) : L →ₗ⁅ℚ⁆ L ⧸ I :=
  { I.toSubmodule.mkQ with map_lie' := by intro a b; rfl }

theorem lieQuotientMap_surjective (I : LieIdeal ℚ L) : Function.Surjective (lieQuotientMap I) :=
  Submodule.mkQ_surjective _

@[simp] theorem lieQuotientMap_eq_zero (I : LieIdeal ℚ L) (a : L) :
    lieQuotientMap I a = 0 ↔ a ∈ I := Submodule.Quotient.mk_eq_zero _

theorem lie_quotient_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (I : LieIdeal ℚ L) :
    LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) s = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq s (lieQuotientMap_surjective I), hnil]
  simp

end Erdos3

end

section

namespace Erdos3

variable {X A : Type*} [Ring A] [Algebra ℚ A]
attribute [local instance] LieRing.ofAssociativeRing

noncomputable def bchProductPolynomial (s : ℕ) (xs : List X) : FreeAlgebra ℚ X :=
  finiteLog (s + 1)
    ((xs.map (fun x => finiteExp (s + 1) (FreeAlgebra.ι ℚ x))).prod - 1)

theorem bchProductPolynomial_eval (s : ℕ) (f : X → A) (xs : List X) :
    FreeAlgebra.lift ℚ f (bchProductPolynomial s xs) =
      finiteLog (s + 1) ((xs.map (fun x => finiteExp (s + 1) (f x))).prod - 1) := by
  simp only [bchProductPolynomial, map_finiteLog, map_sub, map_one,
    map_list_prod, List.map_map, Function.comp_def, map_finiteExp, FreeAlgebra.lift_ι_apply]

namespace NilpotentAlgebraFiltration

variable {s : ℕ} (F : NilpotentAlgebraFiltration A s) (f : X → A)

theorem lieBCHList_mem (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    lieBCHList s f xs ∈ F.layer 1 := by
  induction xs with
  | nil => exact (F.layer 1).zero_mem
  | cons x xs ih =>
    rw [lieBCHList, F.lieBCH_eq (hf x) ih]
    exact F.bch_mem le_rfl (hf x) ih

theorem exp_lieBCHList (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    IsNilpotent.exp (lieBCHList s f xs) = (xs.map (fun x => IsNilpotent.exp (f x))).prod := by
  induction xs with
  | nil => exact IsNilpotent.exp_zero
  | cons x xs ih =>
    rw [lieBCHList, F.lieBCH_eq (hf x) (F.lieBCHList_mem f hf xs),
      exp_nilpotentBCH (F.layerAlgebra 1) F.positive_nilpotent (hf x) (F.lieBCHList_mem f hf xs),
      ih, List.map_cons, List.prod_cons]

theorem bchProductPolynomial_formula (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    FreeAlgebra.lift ℚ f (bchProductPolynomial s xs) = lieBCHList s f xs := by
  have hx := F.lieBCHList_mem f hf xs
  have hn := F.isNilpotent_of_mem le_rfl hx
  have hprod : (xs.map (fun x => finiteExp (s + 1) (f x))).prod =
      IsNilpotent.exp (lieBCHList s f xs) := by
    rw [F.exp_lieBCHList f hf xs]
    congr 1
    apply List.map_congr_left
    intro x _
    exact finiteExp_eq_exp (F.pow_eq_zero le_rfl (hf x))
  rw [bchProductPolynomial_eval, hprod,
    finiteLog_eq_log (F.pow_eq_zero le_rfl (F.exp_sub_one_mem_layer hx hn)),
    nilpotentLog_exp_sub_one hn]

end NilpotentAlgebraFiltration

theorem bchProductLiePolynomial_associativeExpansion (s : ℕ) (xs : List X) :
    freeLieAssociativeExpansion (bchProductLiePolynomial s xs) =
      freeTruncation s (bchProductPolynomial s xs) := by
  rw [bchProductLiePolynomial, freeLieTruncation_associativeExpansion]
  apply freeTruncation_eq_of_scaled_series_eq
  rw [← scaledFreeLieEval_eq, map_lieBCHList]
  have hf : (fun x : X => scaledFreeLieEval s (FreeLieAlgebra.of ℚ x)) = scaledFreeGenerator s := by
    funext x
    exact scaledFreeLieEval_of s x
  rw [hf]
  have h := (truncatedSeriesFiltration (A := FreeAlgebra ℚ X) s).bchProductPolynomial_formula
    (scaledFreeGenerator s) (scaledFreeGenerator_mem_layer s) xs
  rw [← h]
  have he : FreeAlgebra.lift ℚ (scaledFreeGenerator (X := X) s) =
      (truncatedSeriesMk s).comp freeScaleSeries := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [scaledFreeGenerator]
  rw [he]
  rfl

end Erdos3

end

section

namespace Erdos3

namespace NilpotentAlgebraFiltration
variable {A : Type*} [Ring A] [Algebra ℚ A] {s t : ℕ}

def extend (F : NilpotentAlgebraFiltration A s) (hst : s ≤ t) : NilpotentAlgebraFiltration A t where
  layer := F.layer
  antitone := F.antitone
  zero_eq_top := F.zero_eq_top
  mul_mem := F.mul_mem
  terminal := le_antisymm (by
    rw [← F.terminal]
    exact F.antitone (Nat.add_le_add_right hst 1)) bot_le

end NilpotentAlgebraFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
attribute [local instance] LieRing.ofAssociativeRing

theorem lieBCH_eq_add_of_isLieAbelian [IsLieAbelian L] {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    lieBCH s a b = a + b := by
  let x : Fin 2 → FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 2)) 1
  have hx (i : Fin 2) : scaledFreeGenerator 1 i ∈ F.layer 1 := scaledFreeGenerator_mem_layer 1 i
  have hmul (i j : Fin 2) : scaledFreeGenerator 1 i * scaledFreeGenerator 1 j = 0 := by
    have h := F.mul_mem (hx i) (hx j)
    simpa only [F.terminal, Submodule.mem_bot] using h
  have hc : Commute (scaledFreeGenerator 1 (0 : Fin 2)) (scaledFreeGenerator 1 (1 : Fin 2)) := by
    change _ * _ = _ * _
    rw [hmul 0 1, hmul 1 0]
  have h : scaledFreeLieEval 1 (lieBCH s (x 0) (x 1)) = scaledFreeLieEval 1 (x 0 + x 1) := by
    simp only [map_lieBCH, map_add, x, scaledFreeLieEval_of]
    rw [(F.extend hs).lieBCH_eq (hx 0) (hx 1)]
    exact nilpotentBCH_eq_add_of_commute (F.isNilpotent_of_mem le_rfl (hx 0))
      (F.isNilpotent_of_mem le_rfl (hx 1)) hc
  have hn : LieModule.lowerCentralSeries ℚ L L 1 = ⊥ := by
    simp [LieModule.lowerCentralSeries_succ]
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b] hn h
  simpa only [map_lieBCH, map_add, x, FreeLieAlgebra.lift_of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem lieBCH_eq_add_of_lie_eq_zero_pos {s : ℕ} (hs : 1 ≤ s) {a b : L}
    (hab : ⁅a, b⁆ = 0) : lieBCH s a b = a + b := by
  let K := LieSubalgebra.lieSpan ℚ L ({a, b} : Set L)
  have ha : a ∈ K := LieSubalgebra.subset_lieSpan (by simp)
  have hb : b ∈ K := LieSubalgebra.subset_lieSpan (by simp)
  have : IsLieAbelian K := by
    apply LieSubalgebra.isLieAbelian_lieSpan_iff.mpr
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact lie_self _
    · exact hab
    · rw [← lie_skew, hab, neg_zero]
    · exact lie_self _
  have h := congrArg K.incl (lieBCH_eq_add_of_isLieAbelian hs (⟨a, ha⟩ : K) (⟨b, hb⟩ : K))
  simp only [map_lieBCH, map_add] at h
  change lieBCH s a b = a + b at h
  exact h

theorem lieBCH_eq_add_of_lie_eq_zero {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {a b : L}
    (hab : ⁅a, b⁆ = 0) : lieBCH s a b = a + b := by
  by_cases hs : 1 ≤ s
  · exact lieBCH_eq_add_of_lie_eq_zero_pos hs hab
  · have hs0 : s = 0 := by omega
    subst s
    have he (z : L) : z = 0 := by
      have hz : z ∈ LieModule.lowerCentralSeries ℚ L L 0 := by simp
      simpa only [hnil, LieSubmodule.mem_bot] using hz
    rw [he a, he b, zero_add, lieBCH_zero_left hnil]

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

noncomputable def bchBoxCoordinateBound (s d H : ℕ) (B : ℝ) : ℝ :=
  (((s + 1) * (2 * d + 1) ^ s : ℕ) : ℝ) * bchCoordinateHeight s d H * (2 * d) * s *
    B ^ (s * (2 * d + 1))

theorem bchBoxCoordinateBound_nonneg (s d H : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ bchBoxCoordinateBound s d H B := by
  unfold bchBoxCoordinateBound
  positivity

theorem lieBCH_sub_coordinates_bound {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H s : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ i, |e.repr x i| ≤ B) (hy : ∀ i, |e.repr y i| ≤ B)
    (hxy : ∀ i, |e.repr x i - e.repr y i| ≤ δ) (k : ι) :
    |e.repr (lieBCH s x (-y)) k| ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  classical
  let P := bchCoordinatePolynomial c s k
  let v : Fin 2 × ι → ℝ := fun z => e.repr (![x, -y] z.1) z.2
  let w : Fin 2 × ι → ℝ := fun z => e.repr (![y, -y] z.1) z.2
  have hdegree : P.totalDegree ≤ s := bchCoordinatePolynomial_totalDegree c s k
  have hv (z : Fin 2 × ι) : |v z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hx i
    · simpa [v] using hy i
  have hw (z : Fin 2 × ι) : |w z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hy i
    · simpa [w] using hy i
  have hvw (z : Fin 2 × ι) : |v z - w z| ≤ δ := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hxy i
    · simpa [v, w] using hδ
  have hcoeff (m) : |((P.coeff m : ℚ) : ℝ)| ≤ bchCoordinateHeight s (Fintype.card ι) H :=
    (bchCoordinatePolynomial_height c hc s k m).abs_real_le
  have h := abs_aeval_sub_aeval_box_bound P v w (Nat.cast_nonneg _) hB hδ hcoeff hv hw hvw hdegree
  have hyneg : lieBCH s y (-y) = 0 := by
    have hg := congrArg NilpotentLieBCHGroup.coord
      (mul_inv_cancel (⟨y⟩ : NilpotentLieBCHGroup L s hnil))
    exact hg
  have hevalv : aeval v P = e.repr (lieBCH s x (-y)) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x (-y) k
  have hevalw : aeval w P = e.repr (lieBCH s y (-y)) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s y (-y) k
  rw [hevalv, hevalw, hyneg, map_zero, Finsupp.zero_apply, sub_zero] at h
  have hcard := polynomial_support_card_le P hdegree
  apply h.trans
  dsimp only [bchBoxCoordinateBound]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact_mod_cast hcard

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {X : Type*}

noncomputable def bchProductWordCoefficients (s : ℕ) (xs : List X) : FreeSemigroup X →₀ ℚ :=
  (freeLieWordExpansion (bchProductLiePolynomial s xs)).coeff

noncomputable def bchProductBracketSupport (s : ℕ) (xs : List X) : Finset (FreeSemigroup X) :=
  (bchProductWordCoefficients s xs).support

noncomputable def bchProductBracketCoefficient (s : ℕ) (xs : List X) (w : FreeSemigroup X) : ℚ :=
  bchProductWordCoefficients s xs w / w.length

theorem bchProductBracketSupport_length (s : ℕ) (xs : List X) {w : FreeSemigroup X}
    (hw : w ∈ bchProductBracketSupport s xs) : w.length ≤ s :=
  bchProductLiePolynomial_support_length s xs hw

theorem bchProductWordCoefficients_eq (s : ℕ) (xs : List X) (w : FreeSemigroup X) :
    bchProductWordCoefficients s xs w =
      if w.length ≤ s then freeWordCoefficients (bchProductPolynomial s xs) w.toFreeMonoid else 0 := by
  rw [bchProductWordCoefficients, ← freeWordCoefficients_embedding,
    wordPolynomialEmbedding_freeLieExpansion, bchProductLiePolynomial_associativeExpansion,
    freeWordCoefficients_truncation, freeSemigroup_toFreeMonoid_length]

theorem lieBCHList_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (f : X → L) (xs : List X) :
    lieBCHList s f xs = ∑ w ∈ bchProductBracketSupport s xs,
      bchProductBracketCoefficient s xs w • dynkinWord f w := by
  rw [← bchProductLiePolynomial_eval s hnil f xs, ← dynkinProjection_lift]
  change (bchProductWordCoefficients s xs).sum
    (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) = _
  simp only [Finsupp.sum, bchProductBracketSupport, bchProductBracketCoefficient,
    smul_smul, div_eq_mul_inv]

variable {ι : Type*} [Fintype ι]

noncomputable def bchProductCoordinatePolynomial (c : ι → ι → ι → ℚ) (s : ℕ)
    (xs : List X) (k : ι) : MvPolynomial (X × ι) ℚ :=
  ∑ w ∈ bchProductBracketSupport s xs,
    C (bchProductBracketCoefficient s xs w) * dynkinCoordinatePolynomial c w k

theorem bchProductCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ) (s : ℕ)
    (xs : List X) (k : ι) :
    (bchProductCoordinatePolynomial c s xs k).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro w hw
  have h := totalDegree_mul (C (bchProductBracketCoefficient s xs w)) (dynkinCoordinatePolynomial c w k)
  rw [totalDegree_C, zero_add] at h
  exact h.trans ((dynkinCoordinatePolynomial_totalDegree c w k).trans
    (bchProductBracketSupport_length s xs hw))

theorem bchProductCoordinatePolynomial_support_card [Fintype X]
    (c : ι → ι → ι → ℚ) (s : ℕ) (xs : List X) (k : ι) :
    (bchProductCoordinatePolynomial c s xs k).support.card ≤
      (s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s := by
  simpa only [Fintype.card_prod] using polynomial_support_card_le
    (bchProductCoordinatePolynomial c s xs k) (bchProductCoordinatePolynomial_totalDegree c s xs k)

theorem bchProductCoordinatePolynomial_eval {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (f : X → L) (xs : List X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
      (bchProductCoordinatePolynomial (lieStructureConstants e) s xs k) =
        e.repr (lieBCHList s f xs) k := by
  rw [lieBCHList_bracket_formula s hnil]
  simp only [bchProductCoordinatePolynomial, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, dynkinCoordinatePolynomial_eval,
    map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem bchProductCoordinatePolynomial_eval_over {R L : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
    (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (f : X → L) (xs : List X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
      (bchProductCoordinatePolynomial c s xs k) = e.repr (lieBCHList s f xs) k := by
  change _ = e.coord k (lieBCHList s f xs)
  rw [lieBCHList_bracket_formula s hnil]
  simp only [bchProductCoordinatePolynomial, map_sum, map_mul, aeval_C,
    dynkinCoordinatePolynomial_eval_over e c hc,
    LinearMap.map_smul_of_tower, Algebra.smul_def, Basis.coord_apply]

end Erdos3

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lieBCH_sub_right_mem_of_mem_ideal
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (I : LieIdeal ℚ L)
    {a : L} (ha : a ∈ I) (b : L) : lieBCH s a b - b ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, (lieQuotientMap_eq_zero I a).mpr ha,
    lieBCH_zero_left (lie_quotient_lowerCentralSeries_eq_bot hnil I), sub_self]

theorem lieBCH_sub_left_mem_of_mem_ideal
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (I : LieIdeal ℚ L)
    (a : L) {b : L} (hb : b ∈ I) : lieBCH s a b - a ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, (lieQuotientMap_eq_zero I b).mpr hb,
    lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) (lie_zero _),
    add_zero, sub_self]

end Erdos3

end

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem dynkinWord_eq_zero_of_abelian [IsLieAbelian L] (f : X → L)
    (w : FreeSemigroup X) (hw : w.tail ≠ []) : dynkinWord f w = 0 := by
  unfold dynkinWord
  cases h : w.tail with
  | nil => exact False.elim (hw h)
  | cons x xs =>
      simp only [rightBracketList_cons, Module.End.mul_apply, rightBracket_apply,
        trivial_lie_zero, map_zero]

theorem bch_linear_words_sum {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    ∑ w ∈ (bchBracketSupport s).filter (fun w => w.tail = []),
      bchBracketCoefficient s w • dynkinWord ![a, b] w = a + b := by
  classical
  let : LieRing (ℚ × ℚ) := LieRing.ofAssociativeRing
  let : IsLieAbelian (ℚ × ℚ) :=
    ⟨fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]⟩
  let φ : (ℚ × ℚ) →ₗ[ℚ] L :=
    (LinearMap.fst ℚ ℚ ℚ).smulRight a + (LinearMap.snd ℚ ℚ ℚ).smulRight b
  let x : ℚ × ℚ := (1, 0)
  let y : ℚ × ℚ := (0, 1)
  have hxy (i : Fin 2) : φ (![x, y] i) = ![a, b] i := by
    fin_cases i <;> simp [φ, x, y]
  have hterm (w : FreeSemigroup (Fin 2)) :
      φ (dynkinWord ![x, y] w) = if w.tail = [] then dynkinWord ![a, b] w else 0 := by
    by_cases hw : w.tail = []
    · simp only [hw, ite_eq_left, dynkinWord, rightBracketList_nil, Module.End.one_apply]
      exact hxy w.head
    · rw [dynkinWord_eq_zero_of_abelian _ _ hw, map_zero, ite_eq_right hw]
  have h := congrArg φ (lieBCH_eq_add_of_isLieAbelian hs x y)
  rw [lieBCH_bracket_formula] at h
  simp only [map_sum, map_smul, hterm, smul_ite, smul_zero] at h
  simpa only [Finset.sum_filter, map_add, hxy 0, hxy 1, φ, x, y,
    LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    one_smul, zero_smul, add_zero, zero_add] using h

theorem lieBCH_eq_add_nonlinear_sum {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    lieBCH s a b = a + b +
      ∑ w ∈ (bchBracketSupport s).filter (fun w => w.tail ≠ []),
        bchBracketCoefficient s w • dynkinWord ![a, b] w := by
  classical
  rw [lieBCH_bracket_formula, ← bch_linear_words_sum hs a b]
  exact (Finset.sum_filter_add_sum_filter_not (bchBracketSupport s)
    (fun w => w.tail = []) (fun w => bchBracketCoefficient s w • dynkinWord ![a, b] w)).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalLieSubalgebra
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

def rationalLieStructureHeight (d H : ℕ) : ℕ :=
  (d ^ 3 + 1) * (H ^ 4) ^ (d ^ 3)

theorem rationalLieStructureHeight_le_exp (d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (a : ℕ) (hH : (H : ℝ) ≤ Real.exp ((p + 2) ^ a)) :
    (rationalLieStructureHeight d H : ℝ) ≤ Real.exp ((p + 2) ^ (a + 6)) := by
  have hterm : ((H ^ 4 : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (a + 2)) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((p + 2) ^ a)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH 4
      _ = Real.exp (4 * (p + 2) ^ a) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [pow_add]
        have hsq : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (p + 2) ^ a)
  have hcard : ((d ^ 3 : ℕ) : ℝ) ≤ (p + 2) ^ 3 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg d) (hd.trans (by linarith)) _
  exact rational_sum_cost_le_exp (d ^ 3) (H ^ 4) hp (a + 2) 3 hterm hcard

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem transportedLieConstants_height_uniform (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (hP : ∀ i j, RationalHeightLE (P i j) H)
    (hS : ∀ i j, RationalHeightLE (S i j) H) (i j k : κ) :
    RationalHeightLE (transportedLieConstants c P S i j k) (rationalLieStructureHeight (Fintype.card ι) H) := by
  have h := transportedLieConstants_height c P S hc hP hS i j k
  simpa only [rationalLieStructureHeight, pow_succ, pow_zero, one_mul] using h

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [DecidableEq ι] [DecidableEq κ]

theorem exists_bounded_lie_embedding_retraction (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hB : ∀ i j, RationalHeightLE (LinearMap.toMatrix b e φ.toLinearMap i j) H) :
    ∃ P : Matrix κ ι ℚ, P * LinearMap.toMatrix b e φ.toLinearMap = 1 ∧
      (∀ i j, RationalHeightLE (P i j) (rationalSolveHeight (Fintype.card κ) H)) ∧
      ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
        (rationalLieStructureHeight (Fintype.card ι) (max H (rationalSolveHeight (Fintype.card κ) H))) := by
  have hli := Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ.toLinearMap hφ)
  obtain ⟨P, hP, hPH⟩ := exists_bounded_rational_left_inverse (LinearMap.toMatrix b e φ.toLinearMap) hli hH hB
  refine ⟨P, hP, hPH, ?_⟩
  intro i j k
  rw [lieStructureConstants_embedding b e φ P hP]
  exact transportedLieConstants_height_uniform _ _ _
    (fun u v w => (hc u v w).mono (le_max_left _ _))
    (fun u v => (hPH u v).mono (le_max_right _ _))
    (fun u v => (hB u v).mono (le_max_left _ _)) i j k

theorem exists_bounded_lie_quotient_section (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Function.Surjective φ) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hD : ∀ i j, RationalHeightLE (LinearMap.toMatrix e b φ.toLinearMap i j) H) :
    ∃ S : Matrix ι κ ℚ, LinearMap.toMatrix e b φ.toLinearMap * S = 1 ∧
      (∀ i j, RationalHeightLE (S i j) (rationalSolveHeight (Fintype.card κ) H)) ∧
      ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
        (rationalLieStructureHeight (Fintype.card ι) (max H (rationalSolveHeight (Fintype.card κ) H))) := by
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section (LinearMap.toMatrix e b φ.toLinearMap)
    (basisMatrix_surjective e b φ.toLinearMap hφ) hH hD
  refine ⟨S, hS, hSH, ?_⟩
  intro i j k
  rw [lieStructureConstants_quotient_matrix e b φ S hS]
  exact transportedLieConstants_height_uniform _ _ _
    (fun u v w => (hc u v w).mono (le_max_left _ _))
    (fun u v => (hD u v).mono (le_max_left _ _))
    (fun u v => (hSH u v).mono (le_max_right _ _)) i j k

theorem rationalLieStructureHeight_inverse_budget (d r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalLieStructureHeight d (max H (rationalSolveHeight r H)) : ℝ) ≤
      Real.exp ((p + 2) ^ 11) := by
  apply rationalLieStructureHeight_le_exp d _ hp hd 5
  rw [Nat.cast_max]
  apply max_le
  · exact hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 5)))
  · exact rationalSolveHeight_le_budget r H hp hr hH

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [LieRing L] [LieAlgebra ℚ L]

noncomputable def lieQuotientCoordinateEquiv (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (D : Matrix κ ι ℚ)
    (hker : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap)
    (hsurj : Function.Surjective D.mulVec) : (L ⧸ I) ≃ₗ[ℚ] (κ → ℚ) :=
  (Submodule.Quotient.equiv I.toSubmodule (I.toSubmodule.map e.equivFun.toLinearMap)
    e.equivFun rfl).trans (rationalQuotientEquiv D _ hker hsurj)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem lieQuotientCoordinateEquiv_apply_mk (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (D : Matrix κ ι ℚ)
    (hker : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap)
    (hsurj : Function.Surjective D.mulVec) (x : L) :
    lieQuotientCoordinateEquiv e I D hker hsurj (lieQuotientMap I x) = D *ᵥ e.equivFun x := by
  change rationalQuotientEquiv D _ hker hsurj (Submodule.Quotient.mk (e.equivFun x)) = _
  exact rationalQuotientEquiv_apply_mk D _ hker hsurj _

noncomputable def lieQuotientCoordinateBasis (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (D : Matrix κ ι ℚ)
    (hker : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap)
    (hsurj : Function.Surjective D.mulVec) : Basis κ ℚ (L ⧸ I) :=
  Basis.ofEquivFun (lieQuotientCoordinateEquiv e I D hker hsurj)

omit [DecidableEq κ] in
theorem lieQuotientCoordinateBasis_matrix (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (D : Matrix κ ι ℚ)
    (hker : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap)
    (hsurj : Function.Surjective D.mulVec) :
    LinearMap.toMatrix e (lieQuotientCoordinateBasis e I D hker hsurj) (lieQuotientMap I).toLinearMap = D := by
  ext i j
  rw [LinearMap.toMatrix_apply, lieQuotientCoordinateBasis, Basis.ofEquivFun_repr_apply]
  change (lieQuotientCoordinateEquiv e I D hker hsurj (lieQuotientMap I (e j))) i = _
  rw [lieQuotientCoordinateEquiv_apply_mk]
  simp [Basis.equivFun_self, Matrix.mulVec, dotProduct]

omit [DecidableEq ι] in

theorem lieQuotientCoordinateEquiv_symm_apply (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (D : Matrix κ ι ℚ)
    (hker : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap)
    (hsurj : Function.Surjective D.mulVec) (S : Matrix ι κ ℚ) (hS : D * S = 1) (y : κ → ℚ) :
    (lieQuotientCoordinateEquiv e I D hker hsurj).symm y =
      lieQuotientMap I (e.equivFun.symm (S *ᵥ y)) := by
  apply (lieQuotientCoordinateEquiv e I D hker hsurj).injective
  rw [LinearEquiv.apply_symm_apply, lieQuotientCoordinateEquiv_apply_mk,
    LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]

omit [DecidableEq ι] in
theorem coordinate_span_matrix_range {η : Type*} [Fintype η]
    (e : Basis ι ℚ L) (v : η → L) (I : Submodule ℚ L)
    (hspan : Submodule.span ℚ (Set.range v) = I) :
    LinearMap.range (Matrix.mulVecLin (show Matrix ι η ℚ from fun i j => e.repr (v j) i)) =
      I.map e.equivFun.toLinearMap := by
  rw [Matrix.range_mulVecLin, ← hspan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem exists_bounded_lie_quotient_coordinates {η : Type*} [Fintype η]
    (e : Basis ι ℚ L) (I : LieIdeal ℚ L) (v : η → L)
    (hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H) :
    ∃ t : ℕ, t ≤ Fintype.card η ∧ ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ b : Basis (Fin d) ℚ (L ⧸ I), ∃ D : Matrix (Fin d) ι ℚ, ∃ S : Matrix ι (Fin d) ℚ,
        LinearMap.toMatrix e b (lieQuotientMap I).toLinearMap = D ∧ D * S = 1 ∧
        (∀ i j, RationalHeightLE (D i j) (rationalKernelHeight t H)) ∧
        ∀ i j, RationalHeightLE (S i j) (rationalSolveHeight d (rationalKernelHeight t H)) := by
  classical
  let A : Matrix ι η ℚ := fun i j => e.repr (v j) i
  obtain ⟨t, ht, d, hd, D, S, hker, hDS, hD, hS⟩ := exists_bounded_quotient_presentation A hHpos hv
  have hker' : LinearMap.ker D.mulVecLin = I.toSubmodule.map e.equivFun.toLinearMap :=
    hker.trans (coordinate_span_matrix_range e v I.toSubmodule hspan)
  have hsurj : Function.Surjective D.mulVec := by
    intro y
    refine ⟨S *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hDS, Matrix.one_mulVec]
  exact ⟨t, ht, d, hd, lieQuotientCoordinateBasis e I D hker' hsurj, D, S,
    lieQuotientCoordinateBasis_matrix e I D hker' hsurj, hDS, hD, hS⟩

theorem exists_bounded_lie_quotient_with_structure {η : Type*} [Fintype η]
    (e : Basis ι ℚ L) (I : LieIdeal ℚ L) (v : η → L)
    (hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ t : ℕ, t ≤ Fintype.card η ∧ ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ b : Basis (Fin d) ℚ (L ⧸ I), ∃ D : Matrix (Fin d) ι ℚ, ∃ S : Matrix ι (Fin d) ℚ,
        LinearMap.toMatrix e b (lieQuotientMap I).toLinearMap = D ∧ D * S = 1 ∧
        (∀ i j, RationalHeightLE (D i j) (rationalKernelHeight t H)) ∧
        (∀ i j, RationalHeightLE (S i j) (rationalSolveHeight d (rationalKernelHeight t H))) ∧
        ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
          (rationalLieStructureHeight (Fintype.card ι)
            (max H (max (rationalKernelHeight t H) (rationalSolveHeight d (rationalKernelHeight t H))))) := by
  obtain ⟨t, ht, d, hd, b, D, S, hmatrix, hDS, hD, hS⟩ :=
    exists_bounded_lie_quotient_coordinates e I v hspan hHpos hv
  refine ⟨t, ht, d, hd, b, D, S, hmatrix, hDS, hD, hS, ?_⟩
  intro i j k
  rw [lieStructureConstants_quotient_matrix e b (lieQuotientMap I) S
    (by rw [hmatrix]; exact hDS), hmatrix]
  exact transportedLieConstants_height_uniform _ _ _
    (fun u v w => (hc u v w).mono (le_max_left _ _))
    (fun u v => (hD u v).mono ((le_max_left _ _).trans (le_max_right _ _)))
    (fun u v => (hS u v).mono ((le_max_right _ _).trans (le_max_right _ _))) i j k

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι η L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem exists_bounded_lie_subalgebra_basis (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)
    (v : η → K) (hspan : Submodule.span ℚ (Set.range v) = ⊤) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (e.repr (v i : L) j) H) :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K,
      ∀ i j, RationalHeightLE (e.repr (b i : L) j) H := by
  classical
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan, finrank_top] at hex
  obtain ⟨w, hw, hwspan, hwli⟩ := hex
  refine ⟨Basis.mk hwli (by rw [hwspan]), ?_⟩
  intro i j
  rw [Basis.mk_apply]
  obtain ⟨a, ha⟩ := hw i
  rw [← ha]
  exact hv a j

theorem lie_subalgebra_finrank_le (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L) :
    Module.finrank ℚ K ≤ Fintype.card ι := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have h := LinearMap.finrank_le_finrank_of_injective (f := K.incl.toLinearMap)
    (fun _ _ h => Subtype.ext h)
  simpa only [Module.finrank_eq_card_basis e] using h

theorem lie_lowerCentralSeries_eq_bot_of_injective {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ M M s = ⊥ := by
  apply LieIdeal.bot_of_map_eq_bot hφ
  apply le_antisymm _ bot_le
  rw [← hnil]
  exact LieIdeal.map_lowerCentralSeries_le s

theorem lie_subalgebra_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (K : LieSubalgebra ℚ L) :
    LieModule.lowerCentralSeries ℚ K K s = ⊥ :=
  lie_lowerCentralSeries_eq_bot_of_injective K.incl (fun _ _ h => Subtype.ext h) hnil

theorem exists_lie_subalgebra_basis_exp_height (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)
    (v : η → K) (hspan : Submodule.span ℚ (Set.range v) = ⊤) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (e.repr (v i : L) j) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K,
      (∀ i j, RationalHeightLE (e.repr (b i : L) j) H) ∧
      ∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧
        ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 11) := by
  classical
  obtain ⟨b, hb⟩ := exists_bounded_lie_subalgebra_basis e K v hspan hv
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_embedding_retraction b e K.incl
    (fun _ _ h => Subtype.ext h) hHpos hc (by
      intro i j
      rw [LinearMap.toMatrix_apply]
      change RationalHeightLE (e.repr (b j : L) i) H
      exact hb j i)
  refine ⟨b, hb, ?_⟩
  have hr : (Fintype.card (Fin (Module.finrank ℚ K)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le e K)).trans hd
  have hbound := rationalLieStructureHeight_inverse_budget (Fintype.card ι)
    (Fintype.card (Fin (Module.finrank ℚ K))) H hp hd hr hH
  intro i j k
  exact ⟨(Nat.cast_le.mpr (hstructure i j k).1).trans hbound,
    (Nat.cast_le.mpr (hstructure i j k).2).trans hbound⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHSubgroupGridExistence
noncomputable section
namespace OAI

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
namespace NilpotentLieBCHGroup
variable {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def quotientHom (I : LieIdeal ℚ L) :
    NilpotentLieBCHGroup L s hnil →*
      NilpotentLieBCHGroup (L ⧸ I) s (lie_quotient_lowerCentralSeries_eq_bot hnil I) :=
  map (lieQuotientMap I)

@[simp] theorem quotientHom_coord (I : LieIdeal ℚ L) (a : NilpotentLieBCHGroup L s hnil) :
    (quotientHom I a).coord = lieQuotientMap I a.coord := rfl

theorem quotientHom_surjective (I : LieIdeal ℚ L) :
    Function.Surjective (quotientHom (hnil := hnil) I) := by
  intro b
  obtain ⟨a, ha⟩ := lieQuotientMap_surjective I b.coord
  exact ⟨⟨a⟩, ext ha⟩

theorem quotientHom_ker (I : LieIdeal ℚ L) :
    (quotientHom (hnil := hnil) I).ker = subgroup I.toLieSubalgebra := by
  ext a
  change quotientHom I a = 1 ↔ a.coord ∈ I
  constructor
  · intro h
    apply (lieQuotientMap_eq_zero I a.coord).mp
    exact congrArg coord h
  · intro h
    apply ext
    exact (lieQuotientMap_eq_zero I a.coord).mpr h

noncomputable def quotientEquiv (I : LieIdeal ℚ L) :
    NilpotentLieBCHGroup L s hnil ⧸ (quotientHom (hnil := hnil) I).ker ≃*
      NilpotentLieBCHGroup (L ⧸ I) s (lie_quotient_lowerCentralSeries_eq_bot hnil I) :=
  QuotientGroup.quotientKerEquivOfSurjective (quotientHom I) (quotientHom_surjective I)

@[simp] theorem quotientEquiv_mk (I : LieIdeal ℚ L) (a : NilpotentLieBCHGroup L s hnil) :
    quotientEquiv I (QuotientGroup.mk a) = quotientHom I a := rfl

theorem subgroup_ideal_normal (I : LieIdeal ℚ L) :
    (subgroup (hnil := hnil) I.toLieSubalgebra).Normal := by
  rw [← quotientHom_ker]
  infer_instance

theorem commute_of_lie_eq_zero (a b : NilpotentLieBCHGroup L s hnil)
    (hab : ⁅a.coord, b.coord⁆ = 0) : Commute a b := by
  apply ext
  change lieBCH s a.coord b.coord = lieBCH s b.coord a.coord
  have hba : ⁅b.coord, a.coord⁆ = 0 := by rw [← lie_skew, hab, neg_zero]
  rw [lieBCH_eq_add_of_lie_eq_zero hnil hab, lieBCH_eq_add_of_lie_eq_zero hnil hba, add_comm]

theorem commutator_mem_ideal (I : LieIdeal ℚ L) (a b : NilpotentLieBCHGroup L s hnil)
    (hab : ⁅a.coord, b.coord⁆ ∈ I) : (a * b * a⁻¹ * b⁻¹).coord ∈ I := by
  have hlie : ⁅(quotientHom I a).coord, (quotientHom I b).coord⁆ = 0 := by
    rw [quotientHom_coord, quotientHom_coord, ← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hab
  have hc := commute_of_lie_eq_zero (quotientHom I a) (quotientHom I b) hlie
  have h : quotientHom I (a * b * a⁻¹ * b⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [hc.eq]
    simp [mul_assoc]
  apply (lieQuotientMap_eq_zero I _).mp
  exact congrArg coord h

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include hnil

theorem lieBCH_sub_add_mem (I : LieIdeal ℚ L) (a b : L) (hab : ⁅a, b⁆ ∈ I) :
    lieBCH s a b - (a + b) ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  have hbracket : ⁅lieQuotientMap I a, lieQuotientMap I b⁆ = 0 := by
    rw [← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hab
  rw [map_sub, map_add, map_lieBCH,
    lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) hbracket, sub_self]

namespace NilpotentLieBCHGroup

theorem additive_remainder_mem (I : LieIdeal ℚ L) (r w : L) (hrw : ⁅r, w⁆ ∈ I) :
    (((⟨r⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * ⟨r + w⟩ * (⟨w⟩ : NilpotentLieBCHGroup L s hnil)⁻¹).coord) ∈ I := by
  have hsum : quotientHom I (⟨r + w⟩ : NilpotentLieBCHGroup L s hnil) =
      quotientHom I (⟨r⟩ : NilpotentLieBCHGroup L s hnil) * quotientHom I (⟨w⟩ : NilpotentLieBCHGroup L s hnil) := by
    apply ext
    change lieQuotientMap I (r + w) = lieBCH s (lieQuotientMap I r) (lieQuotientMap I w)
    rw [map_add]
    apply (lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) ?_).symm
    rw [← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hrw
  apply (lieQuotientMap_eq_zero I _).mp
  have h : quotientHom I
      ((⟨r⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * ⟨r + w⟩ * (⟨w⟩ : NilpotentLieBCHGroup L s hnil)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hsum]
    simp only [inv_mul_cancel_left, mul_inv_cancel]
  exact congrArg coord h

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem coord_pow (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) :
    (g ^ n).coord = n • g.coord := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coord_mul, ih,
      lieBCH_eq_add_of_lie_eq_zero hnil (by simp [nsmul_lie]), succ_nsmul]

theorem coord_zpow (g : NilpotentLieBCHGroup L s hnil) (n : ℤ) :
    (g ^ n).coord = n • g.coord := by
  cases n with
  | ofNat n =>
    change (g ^ (n : ℤ)).coord = (n : ℤ) • g.coord
    simpa only [zpow_natCast, natCast_zsmul] using coord_pow g n
  | negSucc n =>
    simp only [zpow_negSucc, coord_inv, coord_pow, negSucc_zsmul]

theorem coord_pow_rat (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) :
    (g ^ n).coord = (n : ℚ) • g.coord := by
  rw [coord_pow, Nat.cast_smul_eq_nsmul ℚ]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3
variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

structure NilpotentLieFiltration (s : ℕ) where
  layer : ℕ → Submodule ℚ L
  antitone : Antitone layer
  one_eq_top : layer 1 = ⊤
  lie_mem : ∀ {i j : ℕ} {a b : L}, a ∈ layer i → b ∈ layer j → ⁅a, b⁆ ∈ layer (i + j)
  terminal : layer (s + 1) = ⊥

namespace NilpotentLieFiltration
variable {L} {s : ℕ} (F : NilpotentLieFiltration L s)
include F

def layerIdeal (i : ℕ) : LieIdeal ℚ L :=
  { F.layer i with
    lie_mem := by
      intro x y hy
      have hx : x ∈ F.layer 1 := by simp [F.one_eq_top]
      exact F.antitone (Nat.le_add_left i 1) (F.lie_mem hx hy) }

@[simp] theorem mem_layerIdeal (i : ℕ) (a : L) : a ∈ F.layerIdeal i ↔ a ∈ F.layer i := Iff.rfl

theorem lowerCentralSeries_le (n : ℕ) :
    LieModule.lowerCentralSeries ℚ L L n ≤ F.layerIdeal (n + 1) := by
  induction n with
  | zero =>
    intro a _
    change a ∈ F.layer 1
    simp [F.one_eq_top]
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro a _ b hb
    have ha : a ∈ F.layer 1 := by simp [F.one_eq_top]
    have h := F.lie_mem ha (ih hb)
    change ⁅a, b⁆ ∈ F.layer (n + 1 + 1)
    simpa only [Nat.add_comm 1 (n + 1)] using h

theorem lowerCentralSeries_eq_bot : LieModule.lowerCentralSeries ℚ L L s = ⊥ := by
  apply bot_unique
  intro a ha
  have h := F.lowerCentralSeries_le s ha
  change a ∈ F.layer (s + 1) at h
  change a = 0
  simpa only [F.terminal, Submodule.mem_bot] using h

abbrev Group := NilpotentLieBCHGroup L s F.lowerCentralSeries_eq_bot

theorem bch_mem {i : ℕ} {a b : L} (ha : a ∈ F.layer i) (hb : b ∈ F.layer i) :
    lieBCH s a b ∈ F.layer i :=
  lieBCH_mem (F.layerIdeal i).toLieSubalgebra s ha hb

def subgroup (i : ℕ) : Subgroup F.Group :=
  NilpotentLieBCHGroup.subgroup (F.layerIdeal i).toLieSubalgebra

@[simp] theorem mem_subgroup (i : ℕ) (a : F.Group) : a ∈ F.subgroup i ↔ a.coord ∈ F.layer i := Iff.rfl

theorem subgroup_normal (i : ℕ) : (F.subgroup i).Normal :=
  NilpotentLieBCHGroup.subgroup_ideal_normal (F.layerIdeal i)

theorem commutator_mem {i j : ℕ} {a b : F.Group}
    (ha : a.coord ∈ F.layer i) (hb : b.coord ∈ F.layer j) :
    (a * b * a⁻¹ * b⁻¹).coord ∈ F.layer (i + j) :=
  NilpotentLieBCHGroup.commutator_mem_ideal (F.layerIdeal (i + j)) a b (F.lie_mem ha hb)

theorem subgroup_one : F.subgroup 1 = ⊤ := by
  apply top_unique
  intro a _
  change a.coord ∈ F.layer 1
  simp [F.one_eq_top]

theorem subgroup_terminal : F.subgroup (s + 1) = ⊥ := by
  apply bot_unique
  intro a ha
  rw [Subgroup.mem_bot]
  apply NilpotentLieBCHGroup.ext
  change a.coord = 0
  change a.coord ∈ F.layer (s + 1) at ha
  simpa only [F.terminal, Submodule.mem_bot] using ha

theorem descendingCentralSeries :
    Subgroup.IsDescendingCentralSeries (fun n => F.subgroup (n + 1)) := by
  refine ⟨F.subgroup_one, ?_⟩
  intro a n ha b
  change (a * b * a⁻¹ * b⁻¹).coord ∈ F.layer (n + 1 + 1)
  have hb : b.coord ∈ F.layer 1 := by simp [F.one_eq_top]
  exact F.commutator_mem ha hb

theorem group_lowerCentralSeries_eq_bot : (⊤ : Subgroup F.Group).lowerCentralSeries s = ⊥ := by
  apply bot_unique
  exact (Subgroup.descending_central_series_ge_lower _ F.descendingCentralSeries s).trans
    F.subgroup_terminal.le

theorem isNilpotentGroup : _root_.Group.IsNilpotent F.Group :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, F.group_lowerCentralSeries_eq_bot⟩

theorem nilpotencyClass_le : _root_.Group.nilpotencyClass F.Group ≤ s := by
  have := F.isNilpotentGroup
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp F.group_lowerCentralSeries_eq_bot

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

def bchSubgroupCoordinates (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    Set (ι → ℚ) := {x | (⟨e.equivFun.symm x⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ}

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in

theorem bchSubgroupCoordinates_comap (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) =
      (LinearMap.toMatrix b e φ.toLinearMap).mulVec ⁻¹' bchSubgroupCoordinates e Γ := by
  ext x
  change ((⟨φ (b.equivFun.symm x)⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ) ↔
    ((⟨e.equivFun.symm (LinearMap.toMatrix b e φ.toLinearMap *ᵥ x)⟩ :
      NilpotentLieBCHGroup L s hL) ∈ Γ)
  rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
  rfl

omit [DecidableEq κ] in

theorem bchSubgroupCoordinates_map (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    bchSubgroupCoordinates b (Γ.map (NilpotentLieBCHGroup.map (hM := hM) φ)) =
      (LinearMap.toMatrix e b φ.toLinearMap).mulVec '' bchSubgroupCoordinates e Γ := by
  ext y
  constructor
  · intro hy
    obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp hy
    refine ⟨e.equivFun g.coord, ?_, ?_⟩
    · change (⟨e.equivFun.symm (e.equivFun g.coord)⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ
      simpa only [LinearEquiv.symm_apply_apply] using hg
    · rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
      have h := congrArg NilpotentLieBCHGroup.coord heq
      change φ g.coord = b.equivFun.symm y at h
      change b.equivFun (φ g.coord) = y
      rw [h, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx, hxy⟩
    apply Subgroup.mem_map.mpr
    refine ⟨⟨e.equivFun.symm x⟩, hx, ?_⟩
    apply NilpotentLieBCHGroup.ext
    change φ (e.equivFun.symm x) = b.equivFun.symm y
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    change b.equivFun (φ.toLinearMap (e.equivFun.symm x)) = y
    simpa only [basisMatrix_mulVec] using hxy

theorem exists_bchSubgroup_comap_grid_exp_bound (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hB : ∀ i j, RationalHeightLE (LinearMap.toMatrix b e φ.toLinearMap i j) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ∧
      bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ⊆ denominatorGrid N := by
  rw [bchSubgroupCoordinates_comap b e φ Γ]
  exact exists_preimage_grid_exp_bound (LinearMap.toMatrix b e φ.toLinearMap)
    (Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ.toLinearMap hφ))
    hHpos hlpos hB _ hinner houter hp hd hr hH hl

theorem exists_bchSubgroup_map_grid_exp_bound (e : Basis ι ℚ L) (b : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Function.Surjective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hD : ∀ i j, RationalHeightLE (LinearMap.toMatrix e b φ.toLinearMap i j) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
        (Γ.map (NilpotentLieBCHGroup.map (hM := hM) φ)) ∧
      bchSubgroupCoordinates b (Γ.map (NilpotentLieBCHGroup.map (hM := hM) φ)) ⊆ denominatorGrid N := by
  rw [bchSubgroupCoordinates_map e b φ Γ]
  exact exists_image_grid_exp_bound (LinearMap.toMatrix e b φ.toLinearMap)
    (basisMatrix_surjective e b φ.toLinearMap hφ) hHpos hlpos hD _ hinner houter hp hd hr hH hl

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
variable {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem descendingCentralSeries : Subgroup.IsDescendingCentralSeries
    (fun n => subgroup (hnil := hnil)
      ((LieModule.lowerCentralSeries ℚ L L n : LieIdeal ℚ L) : LieSubalgebra ℚ L)) := by
  constructor
  · apply top_unique
    intro a _
    change a.coord ∈ LieModule.lowerCentralSeries ℚ L L 0
    simp
  · intro a n ha b
    change (a * b * a⁻¹ * b⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ L L (n + 1)
    apply commutator_mem_ideal
    rw [← lie_skew a.coord b.coord]
    apply (LieModule.lowerCentralSeries ℚ L L (n + 1)).neg_mem
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b.coord) ha

theorem lowerCentralSeries_eq_bot :
    (⊤ : Subgroup (NilpotentLieBCHGroup L s hnil)).lowerCentralSeries s = ⊥ := by
  apply bot_unique
  apply (Subgroup.descending_central_series_ge_lower _ (descendingCentralSeries (hnil := hnil)) s).trans
  intro a ha
  rw [Subgroup.mem_bot]
  apply ext
  change a.coord = 0
  change a.coord ∈ LieModule.lowerCentralSeries ℚ L L s at ha
  simpa only [hnil, LieSubmodule.mem_bot] using ha

theorem isNilpotentGroup : _root_.Group.IsNilpotent (NilpotentLieBCHGroup L s hnil) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, lowerCentralSeries_eq_bot⟩

theorem nilpotencyClass_le : _root_.Group.nilpotencyClass (NilpotentLieBCHGroup L s hnil) ≤ s := by
  have := isNilpotentGroup (hnil := hnil)
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp lowerCentralSeries_eq_bot

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def conjugationCoord (g : NilpotentLieBCHGroup L s hnil) (x : L) : L :=
  (g * (⟨x⟩ : NilpotentLieBCHGroup L s hnil) * g⁻¹).coord

theorem conjugationCoord_nsmul (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) (x : L) :
    conjugationCoord g (n • x) = n • conjugationCoord g x := by
  have he : (⟨n • x⟩ : NilpotentLieBCHGroup L s hnil) =
      (⟨x⟩ : NilpotentLieBCHGroup L s hnil) ^ n := by
    apply ext
    exact (coord_pow _ _).symm
  change ((MulAut.conj g) (⟨n • x⟩ : NilpotentLieBCHGroup L s hnil)).coord = _
  rw [he, map_pow, coord_pow]
  rfl

theorem conjugationCoord_zsmul (g : NilpotentLieBCHGroup L s hnil) (n : ℤ) (x : L) :
    conjugationCoord g (n • x) = n • conjugationCoord g x := by
  have he : (⟨n • x⟩ : NilpotentLieBCHGroup L s hnil) =
      (⟨x⟩ : NilpotentLieBCHGroup L s hnil) ^ n := by
    apply ext
    exact (coord_zpow _ _).symm
  change ((MulAut.conj g) (⟨n • x⟩ : NilpotentLieBCHGroup L s hnil)).coord = _
  rw [he, map_zpow, coord_zpow]
  rfl

theorem conjugationCoord_rat_smul (g : NilpotentLieBCHGroup L s hnil) (q : ℚ) (x : L) :
    conjugationCoord g (q • x) = q • conjugationCoord g x := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc
      _ = (q.den : ℚ) * ((q.num : ℚ) / q.den) :=
        congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
      _ = _ := by field_simp
  apply smul_right_injective L hd
  dsimp only
  calc
    _ = conjugationCoord g ((q.den : ℚ) • (q • x)) := by
      simpa only [Nat.cast_smul_eq_nsmul] using (conjugationCoord_nsmul g q.den (q • x)).symm
    _ = conjugationCoord g ((q.num : ℚ) • x) := by rw [smul_smul, hq]
    _ = (q.num : ℚ) • conjugationCoord g x := by
      simpa only [Int.cast_smul_eq_zsmul] using conjugationCoord_zsmul g q.num x
    _ = _ := by rw [smul_smul, hq]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem quotient_bch_eq_add {i : ℕ} (hi : 1 ≤ i) {a b : L}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer i) :
    lieQuotientMap (F.layerIdeal (i + 1)) (lieBCH s a b) =
      lieQuotientMap (F.layerIdeal (i + 1)) (a + b) := by
  rw [map_lieBCH, map_add]
  apply lieBCH_eq_add_of_lie_eq_zero
    (lie_quotient_lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot (F.layerIdeal (i + 1)))
  rw [← LieHom.map_lie]
  exact (lieQuotientMap_eq_zero _ _).mpr (F.antitone (by omega) (F.lie_mem ha hb))

theorem quotient_prod_eq_sum {i : ℕ} (hi : 1 ≤ i) (xs : List L)
    (hx : ∀ a ∈ xs, a ∈ F.layer i) :
    NilpotentLieBCHGroup.quotientHom (F.layerIdeal (i + 1))
        (xs.map (fun a => (⟨a⟩ : F.Group))).prod =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal (i + 1)) (⟨xs.sum⟩ : F.Group) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hx a (List.mem_cons_self ..)
    have hxs : ∀ b ∈ xs, b ∈ F.layer i := fun b hb => hx b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons]
    rw [ih hxs]
    apply NilpotentLieBCHGroup.ext
    change lieBCH s (lieQuotientMap (F.layerIdeal (i + 1)) a)
      (lieQuotientMap (F.layerIdeal (i + 1)) xs.sum) =
      lieQuotientMap (F.layerIdeal (i + 1)) (a + xs.sum)
    rw [← map_lieBCH]
    exact F.quotient_bch_eq_add hi ha (list_sum_mem hxs)

theorem exists_product_of_layerwise_sum (S : Set L)
    (hS : ∀ i, 1 ≤ i → ∀ a ∈ F.layer i,
      ∃ xs : List L, (∀ b ∈ xs, b ∈ S ∧ b ∈ F.layer i) ∧ xs.sum = a)
    (a : L) :
    ∃ xs : List L, (∀ b ∈ xs, b ∈ S) ∧ (xs.map (fun b => (⟨b⟩ : F.Group))).prod = ⟨a⟩ := by
  have aux : ∀ k i : ℕ, i + k = s + 1 → 1 ≤ i → ∀ a ∈ F.layer i,
      ∃ xs : List L, (∀ b ∈ xs, b ∈ S) ∧ (xs.map (fun b => (⟨b⟩ : F.Group))).prod = ⟨a⟩ := by
    intro k
    induction k with
    | zero =>
      intro i hi _ a ha
      have hieq : i = s + 1 := by omega
      have haz : a = 0 := by simpa only [hieq, F.terminal, Submodule.mem_bot] using ha
      refine ⟨[], by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, haz]
      rfl
    | succ k ih =>
      intro i hi hipos a ha
      obtain ⟨ys, hys, hsum⟩ := hS i hipos a ha
      let g : F.Group := (ys.map (fun b => (⟨b⟩ : F.Group))).prod
      let r : F.Group := g⁻¹ * ⟨a⟩
      have hquot : NilpotentLieBCHGroup.quotientHom (F.layerIdeal (i + 1)) g =
          NilpotentLieBCHGroup.quotientHom (F.layerIdeal (i + 1)) (⟨a⟩ : F.Group) := by
        simpa only [g, hsum] using F.quotient_prod_eq_sum hipos ys (fun b hb => (hys b hb).2)
      have hr : r.coord ∈ F.layer (i + 1) := by
        have hzero : NilpotentLieBCHGroup.quotientHom (F.layerIdeal (i + 1)) r = 1 := by
          simp only [r, map_mul, map_inv, hquot, inv_mul_cancel]
        have hc := congrArg NilpotentLieBCHGroup.coord hzero
        exact (lieQuotientMap_eq_zero _ _).mp hc
      obtain ⟨zs, hzs, hprod⟩ := ih (i + 1) (by omega) (by omega) r.coord hr
      refine ⟨ys ++ zs, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (hys b hb).1
        · exact hzs b hb
      · rw [List.map_append, List.prod_append, hprod]
        change g * r = ⟨a⟩
        simp only [r, mul_inv_cancel_left]
  exact aux s 1 (by omega) (by omega) a (by simp [F.one_eq_top])

theorem exists_product_of_layerwise_range {J : Type*} (f : J → L)
    (hf : ∀ i, 1 ≤ i → ∀ a ∈ F.layer i,
      ∃ xs : List L, (∀ b ∈ xs, b ∈ Set.range f ∧ b ∈ F.layer i) ∧ xs.sum = a)
    (a : L) :
    ∃ xs : List J, (xs.map (fun j => (⟨f j⟩ : F.Group))).prod = ⟨a⟩ := by
  classical
  obtain ⟨ys, hys, hprod⟩ := F.exists_product_of_layerwise_sum (Set.range f) hf a
  choose c hc using fun y : {y : L // y ∈ ys} => hys y.val y.property
  let xs := ys.attach.map c
  have hmap : xs.map f = ys := by
    dsimp only [xs]
    rw [List.map_map]
    have hfc : f ∘ c = Subtype.val := funext hc
    rw [hfc]
    exact List.attach_map_subtype_val ys
  refine ⟨xs, ?_⟩
  have h := congrArg (fun zs : List L => (zs.map (fun b => (⟨b⟩ : F.Group))).prod) hmap
  simpa only [List.map_map, Function.comp_def] using h.trans hprod

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

theorem exists_bchSubgroup_comap_grid
    {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}
    (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ N : ℕ, 0 < N ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ∧
      bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ⊆ denominatorGrid N := by
  classical
  obtain ⟨σ, hσ⟩ := φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  let B := LinearMap.toMatrix b e φ.toLinearMap
  let C := LinearMap.toMatrix e b σ
  have hCB : C * B = 1 := by
    change LinearMap.toMatrix e b σ * LinearMap.toMatrix b e φ.toLinearMap = 1
    rw [← LinearMap.toMatrix_comp]
    rw [hσ]
    exact LinearMap.toMatrix_id b
  rw [bchSubgroupCoordinates_comap b e φ Γ]
  exact ⟨l * (matrixDenominator B * matrixDenominator C),
    Nat.mul_pos hl (Nat.mul_pos (matrixDenominator_pos B) (matrixDenominator_pos C)),
    rational_preimage_grid_transport B C hCB l _ hinner houter⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DilationPairFiltration
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def dilationPairLayer (q : ℚ) (n : ℕ) : Submodule ℚ (L × L) :=
  scaledPairLayer (F.layer n) (F.layer (n + 1)) (q ^ n)

@[simp] theorem mem_dilationPairLayer (q : ℚ) (n : ℕ) (x : L × L) :
    x ∈ F.dilationPairLayer q n ↔
      x.1 ∈ F.layer n ∧ x.2 ∈ F.layer n ∧ x.1 - q ^ n • x.2 ∈ F.layer (n + 1) := Iff.rfl

theorem dilationPairLayer_antitone (q : ℚ) : Antitone (F.dilationPairLayer q) := by
  intro i j hij x hx
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hx
  refine ⟨F.antitone hij hx.1, F.antitone hij hx.2.1, ?_⟩
  change x.1 - q ^ i • x.2 ∈ F.layer (i + 1)
  have hdiff : x.1 - q ^ i • x.2 = (x.1 - q ^ j • x.2) + (q ^ j - q ^ i) • x.2 := by
    rw [sub_smul]
    abel
  rw [hdiff]
  exact (F.layer (i + 1)).add_mem
    (F.antitone (Nat.add_le_add_right hij 1) hx.2.2)
    ((F.layer (i + 1)).smul_mem _ (F.antitone (Nat.succ_le_of_lt hlt) hx.2.1))

theorem dilationPairLayer_lie_mem (q : ℚ) {i j : ℕ} {x y : L × L}
    (hx : x ∈ F.dilationPairLayer q i) (hy : y ∈ F.dilationPairLayer q j) :
    ⁅x, y⁆ ∈ F.dilationPairLayer q (i + j) := by
  refine ⟨F.lie_mem hx.1 hy.1, F.lie_mem hx.2.1 hy.2.1, ?_⟩
  change ⁅x.1, y.1⁆ - q ^ (i + j) • ⁅x.2, y.2⁆ ∈ F.layer (i + j + 1)
  have hdiff : ⁅x.1, y.1⁆ - q ^ (i + j) • ⁅x.2, y.2⁆ =
      ⁅x.1 - q ^ i • x.2, y.1⁆ + q ^ i • ⁅x.2, y.1 - q ^ j • y.2⁆ := by
    simp only [sub_lie, lie_sub, smul_lie, lie_smul, smul_sub, smul_smul, pow_add]
    abel
  rw [hdiff]
  exact (F.layer (i + j + 1)).add_mem
    (by simpa only [scaledPairDifference_apply, Nat.add_right_comm i 1 j] using F.lie_mem hx.2.2 hy.1)
    ((F.layer (i + j + 1)).smul_mem _
      (by simpa only [scaledPairDifference_apply, Nat.add_assoc] using F.lie_mem hx.2.1 hy.2.2))

theorem dilationPairLayer_terminal (q : ℚ) : F.dilationPairLayer q (s + 1) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply Prod.ext
  · exact (Submodule.mem_bot ℚ).mp (F.terminal ▸ hx.1)
  · exact (Submodule.mem_bot ℚ).mp (F.terminal ▸ hx.2.1)

theorem dilationPairLayer_top_relation (q : ℚ) {x : L × L}
    (hx : x ∈ F.dilationPairLayer q s) : x.1 = q ^ s • x.2 := by
  have h : x.1 - q ^ s • x.2 ∈ F.layer (s + 1) := hx.2.2
  rw [F.terminal, Submodule.mem_bot, sub_eq_zero] at h
  exact h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def dilationPairSubalgebra (q : ℚ) : LieSubalgebra ℚ (L × L) :=
  { F.dilationPairLayer q 1 with
    lie_mem' := fun hx hy => F.dilationPairLayer_antitone q (by decide : 1 ≤ 1 + 1)
      (F.dilationPairLayer_lie_mem q hx hy) }

@[simp] theorem mem_dilationPairSubalgebra (q : ℚ) (x : L × L) :
    x ∈ F.dilationPairSubalgebra q ↔ x.1 - q • x.2 ∈ F.layer 2 := by
  change x ∈ F.dilationPairLayer q 1 ↔ _
  simp only [mem_dilationPairLayer, F.one_eq_top, Submodule.mem_top, pow_one, true_and]

def dilationPairFiltration (q : ℚ) : NilpotentLieFiltration (F.dilationPairSubalgebra q) s where
  layer n := (F.dilationPairLayer q n).comap (F.dilationPairSubalgebra q).incl.toLinearMap
  antitone := fun _ _ h _ hx => F.dilationPairLayer_antitone q h hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := fun hx hy => F.dilationPairLayer_lie_mem q hx hy
  terminal := by
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    change x.val = (0 : L × L)
    have h : x.val ∈ F.dilationPairLayer q (s + 1) := hx
    simpa only [F.dilationPairLayer_terminal, Submodule.mem_bot] using h

@[simp] theorem mem_dilationPairFiltration_layer (q : ℚ) (n : ℕ)
    (x : F.dilationPairSubalgebra q) :
    x ∈ (F.dilationPairFiltration q).layer n ↔ x.val ∈ F.dilationPairLayer q n := Iff.rfl

def dilationPairFirst (q : ℚ) : F.dilationPairSubalgebra q →ₗ⁅ℚ⁆ L :=
  (LieHom.fst ℚ L L).comp (F.dilationPairSubalgebra q).incl

def dilationPairSecond (q : ℚ) : F.dilationPairSubalgebra q →ₗ⁅ℚ⁆ L :=
  (LieHom.snd ℚ L L).comp (F.dilationPairSubalgebra q).incl

theorem dilationPairTop_relation (q : ℚ) {x : F.dilationPairSubalgebra q}
    (hx : x ∈ (F.dilationPairFiltration q).layer s) :
    F.dilationPairFirst q x = q ^ s • F.dilationPairSecond q x :=
  F.dilationPairLayer_top_relation q hx

def dilationPairLayerEquiv (q : ℚ) (n : ℕ) :
    (F.layer (n + 1) × F.layer n) ≃ₗ[ℚ] F.dilationPairLayer q n :=
  scaledPairLayerEquiv (F.layer n) (F.layer (n + 1)) (F.antitone (Nat.le_succ n)) (q ^ n)

def dilationPairFiltrationLayerEquiv (q : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    (F.dilationPairFiltration q).layer n ≃ₗ[ℚ] F.dilationPairLayer q n where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, F.dilationPairLayer_antitone q hn x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LieFiniteProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {α : Type*} {M : α → Type*} [∀ a, LieRing (M a)]

instance lieRingPi : LieRing (∀ a, M a) where
  bracket x y a := ⁅x a, y a⁆
  add_lie x y z := by funext a; exact add_lie _ _ _
  lie_add x y z := by funext a; exact lie_add _ _ _
  lie_self x := by funext a; exact lie_self _
  leibniz_lie x y z := by funext a; exact leibniz_lie _ _ _

@[simp] theorem lie_pi_apply (x y : ∀ a, M a) (a : α) : ⁅x, y⁆ a = ⁅x a, y a⁆ := rfl

variable {R : Type*} [CommRing R] [∀ a, LieAlgebra R (M a)]

instance lieAlgebraPi : LieAlgebra R (∀ a, M a) where
  lie_smul r x y := by funext a; exact lie_smul _ _ _

def liePiEval (a : α) : (∀ a, M a) →ₗ⁅R⁆ M a where
  toLinearMap := LinearMap.proj a
  map_lie' := rfl

@[simp] theorem liePiEval_apply (a : α) (x : ∀ a, M a) : liePiEval (R := R) a x = x a := rfl

variable {L : Type*} [LieRing L] [LieAlgebra R L]

def liePiMap (φ : ∀ a, L →ₗ⁅R⁆ M a) : L →ₗ⁅R⁆ (∀ a, M a) where
  toLinearMap := LinearMap.pi (fun a => (φ a).toLinearMap)
  map_lie' {x y} := by funext a; exact (φ a).map_lie x y

@[simp] theorem liePiMap_apply (φ : ∀ a, L →ₗ⁅R⁆ M a) (x : L) (a : α) :
    liePiMap φ x a = φ a x := rfl

theorem liePiEval_comp_liePiMap (φ : ∀ a, L →ₗ⁅R⁆ M a) (a : α) :
    (liePiEval a).comp (liePiMap φ) = φ a := rfl

namespace NilpotentLieFiltration

variable [∀ a, LieAlgebra ℚ (M a)] {s : ℕ}

def pi (F : ∀ a, NilpotentLieFiltration (M a) s) : NilpotentLieFiltration (∀ a, M a) s where
  layer n := Submodule.pi Set.univ (fun a => (F a).layer n)
  antitone _ _ h := Submodule.pi_mono (fun a _ => (F a).antitone h)
  one_eq_top := by simp only [one_eq_top, Submodule.pi_top]
  lie_mem {i j x y} hx hy a ha := (F a).lie_mem (hx a ha) (hy a ha)
  terminal := by simp only [terminal, Submodule.pi_univ_bot]

@[simp] theorem mem_pi_layer (F : ∀ a, NilpotentLieFiltration (M a) s) (n : ℕ) (x : ∀ a, M a) :
    x ∈ (pi F).layer n ↔ ∀ a, x a ∈ (F a).layer n := by simp [pi, Submodule.mem_pi]

end NilpotentLieFiltration

section Coordinates

variable [Fintype α] {κ : α → Type*} [∀ a, Fintype (κ a)]
  [∀ a, LieAlgebra ℚ (M a)]

omit [∀ a, Fintype (κ a)] in

theorem lie_pi_structure_height (f : ∀ a, Basis (κ a) ℚ (M a)) {H : ℕ} (hH : 1 ≤ H)
    (hf : ∀ a i j k, RationalHeightLE (lieStructureConstants (f a) i j k) H) :
    ∀ i j k, RationalHeightLE (lieStructureConstants (Pi.basis f) i j k) H := by
  classical
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
  unfold lieStructureConstants
  rw [Pi.basis_repr, lie_pi_apply, Pi.basis_apply, Pi.basis_apply]
  by_cases hac : a = c
  · subst c
    rw [Pi.single_eq_same]
    by_cases hba : b = a
    · subst b
      rw [Pi.single_eq_same]
      exact hf a i j k
    · rw [Pi.single_eq_of_ne (Ne.symm hba), lie_zero, map_zero, Finsupp.zero_apply]
      exact rationalHeightLE_zero hH
  · rw [Pi.single_eq_of_ne (Ne.symm hac), zero_lie, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero hH

variable [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]

omit [∀ a, Fintype (κ a)] [Fintype ι] in
theorem liePiMap_height (e : Basis ι ℚ L) (f : ∀ a, Basis (κ a) ℚ (M a))
    (φ : ∀ a, L →ₗ⁅ℚ⁆ M a) {H : ℕ}
    (hφ : ∀ a i j, RationalHeightLE ((f a).repr (φ a (e j)) i) H) :
    ∀ i j, RationalHeightLE ((Pi.basis f).repr (liePiMap φ (e j)) i) H := by
  rintro ⟨a, i⟩ j
  exact hφ a i j

end Coordinates
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FilteredLieTree
noncomputable section
namespace OAI

section

namespace Erdos3

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

inductive FilteredLieTree (F : NilpotentLieFiltration L s) : ℕ → ℕ → Type u where
  | leaf {d : ℕ} (hd : 0 < d) (x : L) (hx : x ∈ F.layer d) : FilteredLieTree F d 1
  | bracket {d e r t : ℕ} (a : FilteredLieTree F d r) (b : FilteredLieTree F e t) :
      FilteredLieTree F (d + e) (r + t)

namespace FilteredLieTree

variable {F : NilpotentLieFiltration L s}

def eval : {d r : ℕ} → FilteredLieTree F d r → L
  | _, _, .leaf _ x _ => x
  | _, _, .bracket a b => ⁅eval a, eval b⁆

@[simp] theorem eval_leaf {d : ℕ} (hd : 0 < d) (x : L) (hx : x ∈ F.layer d) :
    eval (leaf hd x hx) = x := rfl

@[simp] theorem eval_bracket {d e r t : ℕ} (a : FilteredLieTree F d r)
    (b : FilteredLieTree F e t) : eval (bracket a b) = ⁅eval a, eval b⁆ := rfl

theorem rank_pos {d r : ℕ} (a : FilteredLieTree F d r) : 0 < r := by
  induction a with
  | leaf hd x hx => omega
  | bracket a b ha hb => omega

theorem rank_le_degree {d r : ℕ} (a : FilteredLieTree F d r) : r ≤ d := by
  induction a with
  | leaf hd x hx => omega
  | bracket a b ha hb => omega

theorem degree_pos {d r : ℕ} (a : FilteredLieTree F d r) : 0 < d :=
  a.rank_pos.trans_le a.rank_le_degree

theorem eval_mem {d r : ℕ} (a : FilteredLieTree F d r) : a.eval ∈ F.layer d := by
  induction a with
  | leaf hd x hx => exact hx
  | bracket a b ha hb => exact F.lie_mem ha hb

theorem eval_eq_zero_of_degree_gt {d r : ℕ} (a : FilteredLieTree F d r) (hd : s < d) :
    a.eval = 0 := by
  have h := F.antitone (show s + 1 ≤ d by omega) a.eval_mem
  simpa only [F.terminal, Submodule.mem_bot] using h

end FilteredLieTree

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreeRankLayers
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def rankGenerators (d r : ℕ) : Set L :=
  {x | ∃ k, r ≤ k ∧ ∃ a : FilteredLieTree F d k, a.eval = x}

def rankLayer (d r : ℕ) : Submodule ℚ L :=
  F.layer (d + 1) ⊔ Submodule.span ℚ (F.rankGenerators d r)

theorem layer_succ_le_rankLayer (d r : ℕ) : F.layer (d + 1) ≤ F.rankLayer d r := le_sup_left

theorem span_rankGenerators_le_rankLayer (d r : ℕ) :
    Submodule.span ℚ (F.rankGenerators d r) ≤ F.rankLayer d r := le_sup_right

theorem tree_eval_mem_rankLayer {d r k : ℕ} (a : FilteredLieTree F d k) (hr : r ≤ k) :
    a.eval ∈ F.rankLayer d r :=
  F.span_rankGenerators_le_rankLayer d r (Submodule.subset_span ⟨k, hr, a, rfl⟩)

theorem rankLayer_le_layer (d r : ℕ) : F.rankLayer d r ≤ F.layer d := by
  apply sup_le (F.antitone (by omega))
  apply Submodule.span_le.mpr
  rintro x ⟨k, _, a, rfl⟩
  exact a.eval_mem

theorem rankLayer_rank_antitone (d : ℕ) : Antitone (F.rankLayer d) := by
  intro r t hrt
  apply sup_le_sup_left
  apply Submodule.span_mono
  rintro x ⟨k, htk, a, hx⟩
  exact ⟨k, hrt.trans htk, a, hx⟩

theorem rankLayer_degree_le {d e : ℕ} (hde : d < e) (r t : ℕ) :
    F.rankLayer e t ≤ F.rankLayer d r :=
  (F.rankLayer_le_layer e t).trans
    ((F.antitone (show d + 1 ≤ e by omega)).trans (F.layer_succ_le_rankLayer d r))

theorem rankLayer_lex_antitone {d e r t : ℕ} (h : d < e ∨ d = e ∧ r ≤ t) :
    F.rankLayer e t ≤ F.rankLayer d r := by
  rcases h with h | ⟨rfl, h⟩
  · exact F.rankLayer_degree_le h r t
  · exact F.rankLayer_rank_antitone d h

theorem rankLayer_eq_layer_of_rank_le_one (d : ℕ) {r : ℕ} (hr : r ≤ 1) :
    F.rankLayer d r = F.layer d := by
  apply le_antisymm (F.rankLayer_le_layer d r)
  intro x hx
  by_cases hd : d = 0
  · subst d
    exact F.layer_succ_le_rankLayer 0 r (by simp only [zero_add, F.one_eq_top, Submodule.mem_top])
  · exact F.tree_eval_mem_rankLayer (.leaf (by omega) x hx) hr

theorem rankLayer_zero (d : ℕ) : F.rankLayer d 0 = F.layer d :=
  F.rankLayer_eq_layer_of_rank_le_one d (by omega)

theorem rankLayer_one (d : ℕ) : F.rankLayer d 1 = F.layer d :=
  F.rankLayer_eq_layer_of_rank_le_one d le_rfl

theorem rankLayer_eq_next_of_degree_lt_rank {d r : ℕ} (hdr : d < r) :
    F.rankLayer d r = F.layer (d + 1) := by
  have hgen : F.rankGenerators d r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨k, hrk, a, _⟩
    have := a.rank_le_degree
    omega
  simp only [rankLayer, hgen, Submodule.span_empty, sup_bot_eq]

theorem rankLayer_eq_bot_of_degree_gt {d : ℕ} (hd : s < d) (r : ℕ) :
    F.rankLayer d r = ⊥ := by
  apply bot_unique
  exact (F.rankLayer_le_layer d r).trans
    ((F.antitone (show s + 1 ≤ d by omega)).trans F.terminal.le)

theorem rankLayer_top_terminal (r : ℕ) (hr : s < r) : F.rankLayer s r = ⊥ := by
  rw [F.rankLayer_eq_next_of_degree_lt_rank hr, F.terminal]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LieTreeSupport
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I J L : Type*} [LieRing L]

def lieTreeSupport : FreeMagma I → Set I
  | .of i => {i}
  | .mul a b => lieTreeSupport a ∪ lieTreeSupport b

theorem lieTreeEval_congr_on (v w : I → L) (a : FreeMagma I)
    (h : ∀ i ∈ lieTreeSupport a, v i = w i) : lieTreeEval v a = lieTreeEval w a := by
  induction a using FreeMagma.rec with
  | of i => exact h i (Set.mem_singleton i)
  | mul a b ha hb =>
    exact congrArg₂ (fun x y : L => ⁅x, y⁆)
      (ha (fun i hi => h i (Or.inl hi))) (hb (fun i hi => h i (Or.inr hi)))

theorem lieTreeEval_eq_zero_of_leaf (v : I → L) (a : FreeMagma I) {i : I}
    (hi : i ∈ lieTreeSupport a) (hv : v i = 0) : lieTreeEval v a = 0 := by
  induction a using FreeMagma.rec with
  | of j =>
    have hij : i = j := hi
    simpa only [lieTreeEval, ← hij] using hv
  | mul a b ha hb =>
    rcases hi with hi | hi
    · change ⁅lieTreeEval v a, lieTreeEval v b⁆ = 0
      rw [ha hi, zero_lie]
    · change ⁅lieTreeEval v a, lieTreeEval v b⁆ = 0
      rw [hb hi, lie_zero]

theorem lieTreeEval_pi (v : I → J → L) (a : FreeMagma I) (j : J) :
    lieTreeEval v a j = lieTreeEval (fun i => v i j) a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change ⁅lieTreeEval v a j, lieTreeEval v b j⁆ =
      ⁅lieTreeEval (fun i => v i j) a, lieTreeEval (fun i => v i j) b⁆
    rw [ha, hb]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.DegreeRankLieBrackets
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem rank_span_lie_mem {d e r t : ℕ} {x y : L}
    (hx : x ∈ Submodule.span ℚ (F.rankGenerators d r))
    (hy : y ∈ Submodule.span ℚ (F.rankGenerators e t)) :
    ⁅x, y⁆ ∈ F.rankLayer (d + e) (r + t) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, hi, a, rfl⟩ := hx
    obtain ⟨j, hj, b, rfl⟩ := hy
    exact F.tree_eval_mem_rankLayer (a.bracket b) (Nat.add_le_add hi hj)
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem rankLayer_lie_mem {d e r t : ℕ} {x y : L}
    (hx : x ∈ F.rankLayer d r) (hy : y ∈ F.rankLayer e t) :
    ⁅x, y⁆ ∈ F.rankLayer (d + e) (r + t) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  have hb' : b ∈ F.layer d := F.rankLayer_le_layer d r (F.span_rankGenerators_le_rankLayer d r hb)
  have hz' : z ∈ F.layer e := F.rankLayer_le_layer e t (F.span_rankGenerators_le_rankLayer e t hz)
  have hc' : c ∈ F.layer e := F.antitone (by omega) hc
  have hleft {u v : L} (hu : u ∈ F.layer (d + 1)) (hv : v ∈ F.layer e) :
      ⁅u, v⁆ ∈ F.rankLayer (d + e) (r + t) := by
    apply F.layer_succ_le_rankLayer
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using F.lie_mem hu hv
  have hright : ⁅b, c⁆ ∈ F.rankLayer (d + e) (r + t) := by
    apply F.layer_succ_le_rankLayer
    simpa only [Nat.add_assoc] using F.lie_mem hb' hc
  simp only [add_lie, lie_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hleft ha hc') hright)
    (Submodule.add_mem _ (hleft ha hz') (F.rank_span_lie_mem hb hz))

def rankIdeal (d r : ℕ) : LieIdeal ℚ L :=
  { F.rankLayer d r with
    lie_mem := by
      intro x y hy
      apply F.layer_succ_le_rankLayer
      have hx : x ∈ F.layer 1 := by simp only [F.one_eq_top, Submodule.mem_top]
      simpa only [Nat.add_comm 1 d] using F.lie_mem hx (F.rankLayer_le_layer d r hy) }

@[simp] theorem mem_rankIdeal (d r : ℕ) (x : L) :
    x ∈ F.rankIdeal d r ↔ x ∈ F.rankLayer d r := Iff.rfl

theorem rankIdeal_le_layerIdeal (d r : ℕ) : F.rankIdeal d r ≤ F.layerIdeal d :=
  F.rankLayer_le_layer d r

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LieTreeMultidegree
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L]

def lieTreeWeight (w : I → ℕ) : FreeMagma I → ℕ
  | .of i => w i
  | .mul a b => lieTreeWeight w a + lieTreeWeight w b

theorem lieTree_length_le_weight (w : I → ℕ) (hw : ∀ i, 0 < w i) (a : FreeMagma I) :
    a.length ≤ lieTreeWeight w a := by
  induction a using FreeMagma.rec with
  | of i => exact hw i
  | mul a b ha hb => exact Nat.add_le_add ha hb

def weightedLieTreeGenerators (v : I → L) (w : I → ℕ) (d r : ℕ) : Set L :=
  {x | ∃ a : FreeMagma I, lieTreeWeight w a = d ∧ r ≤ a.length ∧ lieTreeEval v a = x}

def weightedLieTreeSpan (v : I → L) (w : I → ℕ) (d r : ℕ) : Submodule ℚ L :=
  Submodule.span ℚ (weightedLieTreeGenerators v w d r)

theorem weightedLieTreeSpan_antitone (v : I → L) (w : I → ℕ) (d : ℕ) :
    Antitone (weightedLieTreeSpan v w d) := by
  intro r t hrt
  apply Submodule.span_mono
  rintro x ⟨a, ha, ht, hx⟩
  exact ⟨a, ha, hrt.trans ht, hx⟩

theorem weightedLieTreeSpan_lie_mem (v : I → L) (w : I → ℕ) {d e r t : ℕ} {x y : L}
    (hx : x ∈ weightedLieTreeSpan v w d r) (hy : y ∈ weightedLieTreeSpan v w e t) :
    ⁅x, y⁆ ∈ weightedLieTreeSpan v w (d + e) (r + t) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, ha, hi, rfl⟩ := hx
    obtain ⟨b, hb, hj, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * b, congrArg₂ (· + ·) ha hb, Nat.add_le_add hi hj, rfl⟩
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem span_weighted_leaves_le (v : I → L) (w : I → ℕ) (d : ℕ) :
    Submodule.span ℚ (v '' {i | w i = d}) ≤ weightedLieTreeSpan v w d 1 := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  exact Submodule.subset_span ⟨.of i, hi, le_rfl, rfl⟩

theorem FilteredLieTree.eval_mem_weighted_span {s : ℕ} {F : NilpotentLieFiltration L s}
    (v : I → L) (w : I → ℕ)
    (hspan : ∀ d, 0 < d → F.layer d ≤ Submodule.span ℚ (v '' {i | w i = d}))
    {d r : ℕ} (a : FilteredLieTree F d r) : a.eval ∈ weightedLieTreeSpan v w d r := by
  induction a with
  | leaf hd x hx => exact span_weighted_leaves_le v w _ (hspan _ hd hx)
  | bracket a b ha hb => exact weightedLieTreeSpan_lie_mem v w ha hb

namespace NilpotentLieFiltration

variable {s : ℕ} (F : NilpotentLieFiltration L s)

theorem lieTreeEval_mem_rankLayer (v : I → L) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i)) (a : FreeMagma I) :
    lieTreeEval v a ∈ F.rankLayer (lieTreeWeight w a) a.length := by
  induction a using FreeMagma.rec with
  | of i => exact F.tree_eval_mem_rankLayer (.leaf (hw i) (v i) (hv i)) le_rfl
  | mul a b ha hb => exact F.rankLayer_lie_mem ha hb

theorem rankLayer_eq_weighted_tree_span (v : I → L) (w : I → ℕ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i))
    (hspan : ∀ d, 0 < d → F.layer d ≤ Submodule.span ℚ (v '' {i | w i = d})) (d r : ℕ) :
    F.rankLayer d r = F.layer (d + 1) ⊔ weightedLieTreeSpan v w d r := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro x ⟨k, hrk, a, rfl⟩
    have h := weightedLieTreeSpan_antitone v w d hrk (a.eval_mem_weighted_span v w hspan)
    exact (show weightedLieTreeSpan v w d r ≤ F.layer (d + 1) ⊔ weightedLieTreeSpan v w d r from
      le_sup_right) h
  · apply sup_le (F.layer_succ_le_rankLayer d r)
    apply Submodule.span_le.mpr
    rintro x ⟨a, ha, hr, rfl⟩
    have h := F.lieTreeEval_mem_rankLayer v w hw hv a
    rw [ha] at h
    exact F.rankLayer_rank_antitone d hr h

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3

variable (I : Type*) [Fintype I]

noncomputable def finiteLieTrees : ℕ → Finset (FreeMagma I)
  | 0 => ∅
  | n + 1 => by
    classical
    exact (Finset.univ.image FreeMagma.of) ∪
      (((finiteLieTrees n).product (finiteLieTrees n)).image (fun z => z.1 * z.2))

theorem mem_finiteLieTrees_of_length_le (a : FreeMagma I) {n : ℕ} (hn : a.length ≤ n) :
    a ∈ finiteLieTrees I n := by
  classical
  induction a using FreeMagma.rec generalizing n with
  | of i =>
    cases n with
    | zero => simp only [FreeMagma.length] at hn; omega
    | succ n =>
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  | mul a b ha hb =>
    have hapos := a.length_pos
    have hbpos := b.length_pos
    change a.length + b.length ≤ n at hn
    cases n with
    | zero => omega
    | succ n =>
      apply Finset.mem_union.mpr
      apply Or.inr
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨ha (n := n) (by omega), hb (n := n) (by omega)⟩, rfl⟩

theorem finiteLieTrees_card_le (n : ℕ) :
    (finiteLieTrees I n).card ≤ (Fintype.card I + 2) ^ (3 ^ n) := by
  classical
  induction n with
  | zero => simp only [finiteLieTrees, Finset.card_empty, Nat.zero_le]
  | succ n ih =>
    let B := (Fintype.card I + 2) ^ (3 ^ n)
    have hB : Fintype.card I + 2 ≤ B := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        (show 0 < Fintype.card I + 2 by omega)
        (show 1 ≤ 3 ^ n from pow_pos (show 0 < (3 : ℕ) by norm_num) n)
    have hm : Fintype.card I ≤ B ^ 2 := by
      have h := Nat.le_mul_of_pos_right B (show 0 < B by omega)
      nlinarith
    have hrec : (finiteLieTrees I (n + 1)).card ≤
        Fintype.card I + (finiteLieTrees I n).card ^ 2 := by
      apply (Finset.card_union_le _ _).trans
      have h1 := Finset.card_image_le (s := (Finset.univ : Finset I)) (f := FreeMagma.of)
      have h2 : (((finiteLieTrees I n).product (finiteLieTrees I n)).image
          (fun z => z.1 * z.2)).card ≤ (finiteLieTrees I n).card * (finiteLieTrees I n).card := by
        exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
      simp only [Finset.card_univ] at h1
      simpa only [pow_two] using Nat.add_le_add h1 h2
    calc
      _ ≤ Fintype.card I + B ^ 2 := hrec.trans (Nat.add_le_add_left (Nat.pow_le_pow_left ih 2) _)
      _ ≤ B ^ 2 + B ^ 2 := Nat.add_le_add_right hm _
      _ = 2 * B ^ 2 := by omega
      _ ≤ B * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) (show 2 ≤ B by omega)
      _ = B ^ 3 := by ring
      _ = _ := by dsimp [B]; rw [show 3 ^ (n + 1) = 3 ^ n * 3 from pow_succ 3 n, pow_mul]

variable {I} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def finiteWeightedLieValues (v : I → L) (w : I → ℕ) (d r : ℕ) : Finset L := by
  classical
  exact ((finiteLieTrees I d).filter (fun a => lieTreeWeight w a = d ∧ r ≤ a.length)).image
    (lieTreeEval v)

theorem weightedLieTreeSpan_eq_finite_span (v : I → L) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (d r : ℕ) : weightedLieTreeSpan v w d r =
      Submodule.span ℚ (finiteWeightedLieValues v w d r : Set L) := by
  classical
  unfold weightedLieTreeSpan
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, hr, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨?_, ha, hr⟩, rfl⟩
    apply mem_finiteLieTrees_of_length_le
    exact (lieTree_length_le_weight w hw a).trans_eq ha
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hd, hr⟩ := Finset.mem_filter.mp ha
    exact ⟨a, hd, hr, rfl⟩

omit [LieAlgebra ℚ L] in
theorem finiteWeightedLieValues_card_le (v : I → L) (w : I → ℕ) (d r : ℕ) :
    (finiteWeightedLieValues v w d r).card ≤ (Fintype.card I + 2) ^ (3 ^ d) := by
  classical
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (finiteLieTrees_card_le I d)

end Erdos3

end

section

namespace Erdos3

variable {I J L : Type*} [LieRing L]

theorem lieTreeEval_relabel (v : J → L) (f : I → J) (a : FreeMagma I) :
    lieTreeEval v (FreeMagma.map f a) = lieTreeEval (v ∘ f) a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change ⁅lieTreeEval v (FreeMagma.map f a), lieTreeEval v (FreeMagma.map f b)⁆ = _
    exact congrArg₂ (fun x y : L => ⁅x, y⁆) ha hb

theorem lieTreeWeight_relabel (w : J → ℕ) (f : I → J) (a : FreeMagma I) :
    lieTreeWeight w (FreeMagma.map f a) = lieTreeWeight (w ∘ f) a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change lieTreeWeight w (FreeMagma.map f a) + lieTreeWeight w (FreeMagma.map f b) = _
    exact congrArg₂ (· + ·) ha hb

theorem lieTreeLength_relabel (f : I → J) (a : FreeMagma I) :
    (FreeMagma.map f a).length = a.length := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change (FreeMagma.map f a).length + (FreeMagma.map f b).length = _
    exact congrArg₂ (· + ·) ha hb

theorem lieTreeSupport_relabel (f : I → J) (a : FreeMagma I) :
    lieTreeSupport (FreeMagma.map f a) = f '' lieTreeSupport a := by
  induction a using FreeMagma.rec with
  | of i => simp only [FreeMagma.map_of, lieTreeSupport, Set.image_singleton]
  | mul a b ha hb =>
    change lieTreeSupport (FreeMagma.map f a) ∪ lieTreeSupport (FreeMagma.map f b) = _
    rw [ha, hb, ← Set.image_union]
    rfl

abbrev LieTreeOccurrences : FreeMagma I → Type
  | .of _ => Unit
  | .mul a b => LieTreeOccurrences a ⊕ LieTreeOccurrences b

instance lieTreeOccurrencesFintype (a : FreeMagma I) : Fintype (LieTreeOccurrences a) := by
  induction a using FreeMagma.rec with
  | of i => exact inferInstanceAs (Fintype Unit)
  | mul a b ha hb =>
    let := ha
    let := hb
    exact inferInstanceAs (Fintype (LieTreeOccurrences a ⊕ LieTreeOccurrences b))

def lieTreeOccurrenceLabel : (a : FreeMagma I) → LieTreeOccurrences a → I
  | .of i => fun _ => i
  | .mul a b => Sum.elim (lieTreeOccurrenceLabel a) (lieTreeOccurrenceLabel b)

def lieTreeOccurrenceTree : (a : FreeMagma I) → FreeMagma (LieTreeOccurrences a)
  | .of _ => .of ()
  | .mul a b => .mul (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a))
    (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b))

theorem lieTreeOccurrenceTree_eval (v : I → L) (a : FreeMagma I) :
    lieTreeEval (v ∘ lieTreeOccurrenceLabel a) (lieTreeOccurrenceTree a) = lieTreeEval v a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change ⁅lieTreeEval _ (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a)),
      lieTreeEval _ (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b))⁆ = _
    rw [lieTreeEval_relabel, lieTreeEval_relabel]
    exact congrArg₂ (fun x y : L => ⁅x, y⁆) ha hb

theorem lieTreeOccurrenceTree_weight (w : I → ℕ) (a : FreeMagma I) :
    lieTreeWeight (w ∘ lieTreeOccurrenceLabel a) (lieTreeOccurrenceTree a) = lieTreeWeight w a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change lieTreeWeight _ (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a)) +
      lieTreeWeight _ (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b)) = _
    rw [lieTreeWeight_relabel, lieTreeWeight_relabel]
    exact congrArg₂ (· + ·) ha hb

theorem lieTreeOccurrenceTree_length (a : FreeMagma I) :
    (lieTreeOccurrenceTree a).length = a.length := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    change (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a)).length +
      (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b)).length = _
    rw [lieTreeLength_relabel, lieTreeLength_relabel]
    exact congrArg₂ (· + ·) ha hb

theorem lieTreeOccurrenceTree_support (a : FreeMagma I) :
    lieTreeSupport (lieTreeOccurrenceTree a) = Set.univ := by
  induction a using FreeMagma.rec with
  | of i =>
    ext j
    cases j
    exact iff_of_true rfl trivial
  | mul a b ha hb =>
    change lieTreeSupport (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a)) ∪
      lieTreeSupport (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b)) = _
    rw [lieTreeSupport_relabel, lieTreeSupport_relabel, ha, hb]
    ext j
    constructor
    · intro _; trivial
    · intro _
      cases j with
      | inl j => exact Or.inl ⟨j, Set.mem_univ _, rfl⟩
      | inr j => exact Or.inr ⟨j, Set.mem_univ _, rfl⟩

end Erdos3

end

section

namespace Erdos3

variable {R I J L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

noncomputable def bracketMultilinear
    (f : MultilinearMap (RingHom.id R) (fun _ : I => L) L)
    (g : MultilinearMap (RingHom.id R) (fun _ : J => L) L) :
    MultilinearMap (RingHom.id R) (fun _ : I ⊕ J => L) L :=
  MultilinearMap.uncurrySum
    { toFun := fun m =>
        ({ toFun := fun y => ⁅f m, y⁆
           map_add' := fun y z => lie_add (f m) y z
           map_smul' := fun c y => lie_smul c (f m) y } : L →ₗ[R] L).compMultilinearMap g
      map_update_add' m i x y := by
        ext v
        change ⁅f (Function.update m i (x + y)), g v⁆ =
          ⁅f (Function.update m i x), g v⁆ + ⁅f (Function.update m i y), g v⁆
        rw [f.map_update_add, add_lie]
      map_update_smul' m i c x := by
        ext v
        change ⁅f (Function.update m i (c • x)), g v⁆ = c • ⁅f (Function.update m i x), g v⁆
        rw [f.map_update_smul, smul_lie, RingHom.id_apply] }

theorem bracketMultilinear_apply
    (f : MultilinearMap (RingHom.id R) (fun _ : I => L) L)
    (g : MultilinearMap (RingHom.id R) (fun _ : J => L) L) (v : I ⊕ J → L) :
    bracketMultilinear f g v = ⁅f (v ∘ Sum.inl), g (v ∘ Sum.inr)⁆ := rfl

noncomputable def lieTreeOccurrenceMultilinear :
    (a : FreeMagma I) → MultilinearMap (RingHom.id R) (fun _ : LieTreeOccurrences a => L) L
  | .of _ => MultilinearMap.ofSubsingleton (RingHom.id R) L L () LinearMap.id
  | .mul a b => bracketMultilinear (lieTreeOccurrenceMultilinear a) (lieTreeOccurrenceMultilinear b)

theorem lieTreeOccurrenceMultilinear_apply (a : FreeMagma I) :
    ∀ v : LieTreeOccurrences a → L,
      lieTreeOccurrenceMultilinear (R := R) a v = lieTreeEval v (lieTreeOccurrenceTree a) := by
  induction a using FreeMagma.rec with
  | of i => intro v; rfl
  | mul a b ha hb =>
    intro v
    change ⁅lieTreeOccurrenceMultilinear a (v ∘ Sum.inl),
      lieTreeOccurrenceMultilinear b (v ∘ Sum.inr)⁆ = _
    rw [ha, hb]
    change _ = ⁅lieTreeEval v (FreeMagma.map Sum.inl (lieTreeOccurrenceTree a)),
      lieTreeEval v (FreeMagma.map Sum.inr (lieTreeOccurrenceTree b))⁆
    rw [lieTreeEval_relabel, lieTreeEval_relabel]

theorem lieTreeOccurrenceMultilinear_original (v : I → L) (a : FreeMagma I) :
    lieTreeOccurrenceMultilinear (R := R) a (v ∘ lieTreeOccurrenceLabel a) = lieTreeEval v a :=
  (lieTreeOccurrenceMultilinear_apply a _).trans (lieTreeOccurrenceTree_eval v a)

theorem exists_linear_lieTree_expansion {E : Type*} [AddCommGroup E] [Module R E]
    (η : L →ₗ[R] E) (C D : I → Submodule R L) (hDC : ∀ i, D i ≤ C i)
    (a : FreeMagma I) (x : I → L) (hx : ∀ i, x i ∈ C i)
    (hvanish : ∀ v : LieTreeOccurrences a → L,
      (∀ i, v i ∈ C (lieTreeOccurrenceLabel a i)) → ∀ i j, i ≠ j →
        v i ∈ D (lieTreeOccurrenceLabel a i) → v j ∈ D (lieTreeOccurrenceLabel a j) →
        η (lieTreeEval v (lieTreeOccurrenceTree a)) = 0) :
    ∃ A : (∀ i, D i) →ₗ[R] E, ∀ y : ∀ i, D i,
      η (lieTreeEval (fun i => x i + (y i : L)) a) = η (lieTreeEval x a) + A y := by
  classical
  let f := η.compMultilinearMap (lieTreeOccurrenceMultilinear (R := R) a)
  obtain ⟨A, hA⟩ := exists_linear_expansion_of_two_vanish f
    (C ∘ lieTreeOccurrenceLabel a) (D ∘ lieTreeOccurrenceLabel a)
    (fun i => hDC (lieTreeOccurrenceLabel a i))
    (fun v hv i j hij hi hj => by
      change η (lieTreeOccurrenceMultilinear a v) = 0
      rw [lieTreeOccurrenceMultilinear_apply]
      exact hvanish v hv i j hij hi hj)
    (x ∘ lieTreeOccurrenceLabel a) (fun i => hx (lieTreeOccurrenceLabel a i))
  let diagonal : (∀ i, D i) →ₗ[R] (∀ j : LieTreeOccurrences a, D (lieTreeOccurrenceLabel a j)) :=
    LinearMap.pi (fun j => LinearMap.proj (lieTreeOccurrenceLabel a j))
  refine ⟨A.comp diagonal, ?_⟩
  intro y
  have h := hA (diagonal y)
  change η (lieTreeOccurrenceMultilinear a ((fun i => x i + (y i : L)) ∘
      lieTreeOccurrenceLabel a)) =
    η (lieTreeOccurrenceMultilinear a (x ∘ lieTreeOccurrenceLabel a)) + A (diagonal y) at h
  simpa only [lieTreeOccurrenceMultilinear_original, LinearMap.comp_apply] using h

end Erdos3

end

section

namespace Erdos3

variable {I : Type*}

def lieTreeMarkedCount (marked : I → Bool) (a : FreeMagma I) : ℕ :=
  lieTreeWeight (fun i => if marked i then 1 else 0) a

@[simp] theorem lieTreeMarkedCount_leaf (marked : I → Bool) (i : I) :
    lieTreeMarkedCount marked (.of i) = if marked i then 1 else 0 := rfl

@[simp] theorem lieTreeMarkedCount_mul (marked : I → Bool) (a b : FreeMagma I) :
    lieTreeMarkedCount marked (a * b) =
      lieTreeMarkedCount marked a + lieTreeMarkedCount marked b := rfl

theorem lieTreeMarkedCount_le_length (marked : I → Bool) (a : FreeMagma I) :
    lieTreeMarkedCount marked a ≤ a.length := by
  induction a using FreeMagma.rec with
  | of i => simp only [lieTreeMarkedCount_leaf, FreeMagma.length]; split <;> omega
  | mul a b ha hb => exact Nat.add_le_add ha hb

theorem lieTreeWeight_eq_sum_occurrences (w : I → ℕ) (a : FreeMagma I) :
    lieTreeWeight w a = ∑ i : LieTreeOccurrences a, w (lieTreeOccurrenceLabel a i) := by
  induction a using FreeMagma.rec with
  | of i => simp [lieTreeWeight, LieTreeOccurrences, lieTreeOccurrenceLabel]
  | mul a b ha hb =>
    change lieTreeWeight w a + lieTreeWeight w b =
      ∑ i : LieTreeOccurrences a ⊕ LieTreeOccurrences b,
        w (Sum.elim (lieTreeOccurrenceLabel a) (lieTreeOccurrenceLabel b) i)
    rw [Fintype.sum_sum_type, ha, hb]
    rfl

theorem lieTreeMarkedCount_eq_card (marked : I → Bool) (a : FreeMagma I) :
    lieTreeMarkedCount marked a =
      (Finset.univ.filter (fun i : LieTreeOccurrences a => marked (lieTreeOccurrenceLabel a i))).card := by
  classical
  rw [lieTreeMarkedCount, lieTreeWeight_eq_sum_occurrences]
  simp only [Finset.card_filter]

theorem exists_two_marked_occurrences (marked : I → Bool) (a : FreeMagma I)
    (ha : 2 ≤ lieTreeMarkedCount marked a) :
    ∃ i j : LieTreeOccurrences a, i ≠ j ∧
      marked (lieTreeOccurrenceLabel a i) = true ∧
      marked (lieTreeOccurrenceLabel a j) = true := by
  classical
  rw [lieTreeMarkedCount_eq_card] at ha
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < _ from ha)
  exact ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem multilinear_eq_of_one_vanish
    {R I L E : Type*} [CommRing R] [Fintype I]
    [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]
    (f : MultilinearMap (RingHom.id R) (fun _ : I => L) E) (C P : I → Submodule R L)
    (hPC : ∀ i, P i ≤ C i)
    (hvanish : ∀ v : I → L, (∀ i, v i ∈ C i) → ∀ i, v i ∈ P i → f v = 0)
    (x y : I → L) (hx : ∀ i, x i ∈ C i) (hy : ∀ i, y i ∈ P i) :
    f (x + y) = f x := by
  classical
  rw [multilinear_eq_first_order_of_two_vanish f C P hPC
    (fun v hv i _j _hij hi _hj => hvanish v hv i hi) x y hx hy]
  suffices h : f.linearDeriv x y = 0 by rw [h, add_zero]
  rw [MultilinearMap.linearDeriv_apply]
  apply Finset.sum_eq_zero
  intro i _hi
  refine hvanish (Function.update x i (y i)) ?_ i ?_
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hPC i (hy i)
    · simpa only [Function.update_of_ne hji] using hx j
  · simpa only [Function.update_self] using hy i

theorem lieTree_eq_of_one_petal_vanish
    {R I L E : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup E] [Module R E]
    (η : L →ₗ[R] E) (C P : I → Submodule R L) (hPC : ∀ i, P i ≤ C i)
    (a : FreeMagma I)
    (hvanish : ∀ v : LieTreeOccurrences a → L,
      (∀ i, v i ∈ C (lieTreeOccurrenceLabel a i)) →
      ∀ i, v i ∈ P (lieTreeOccurrenceLabel a i) →
        η (lieTreeEval v (lieTreeOccurrenceTree a)) = 0)
    (x y : I → L) (hx : ∀ i, x i ∈ C i) (hy : ∀ i, y i ∈ P i) :
    η (lieTreeEval (x + y) a) = η (lieTreeEval x a) := by
  let f := η.compMultilinearMap (lieTreeOccurrenceMultilinear (R := R) a)
  have h := multilinear_eq_of_one_vanish f (C ∘ lieTreeOccurrenceLabel a)
    (P ∘ lieTreeOccurrenceLabel a) (fun i => hPC (lieTreeOccurrenceLabel a i))
    (fun v hv i hi => by
      change η (lieTreeOccurrenceMultilinear a v) = 0
      rw [lieTreeOccurrenceMultilinear_apply]
      exact hvanish v hv i hi)
    (x ∘ lieTreeOccurrenceLabel a) (y ∘ lieTreeOccurrenceLabel a)
    (fun i => hx (lieTreeOccurrenceLabel a i)) (fun i => hy (lieTreeOccurrenceLabel a i))
  change η (lieTreeOccurrenceMultilinear a ((x + y) ∘ lieTreeOccurrenceLabel a)) =
    η (lieTreeOccurrenceMultilinear a (x ∘ lieTreeOccurrenceLabel a)) at h
  simpa only [lieTreeOccurrenceMultilinear_original] using h

end Erdos3

end

section

namespace Erdos3

variable {I σ : Type*}

noncomputable def lieTreeMultidegree (g : I → σ →₀ ℕ) : FreeMagma I → σ →₀ ℕ
  | .of i => g i
  | .mul a b => lieTreeMultidegree g a + lieTreeMultidegree g b

@[simp] theorem lieTreeMultidegree_leaf (g : I → σ →₀ ℕ) (i : I) :
    lieTreeMultidegree g (.of i) = g i := rfl

@[simp] theorem lieTreeMultidegree_mul (g : I → σ →₀ ℕ) (a b : FreeMagma I) :
    lieTreeMultidegree g (a * b) = lieTreeMultidegree g a + lieTreeMultidegree g b := rfl

theorem lieTreeMultidegree_apply (g : I → σ →₀ ℕ) (a : FreeMagma I) (j : σ) :
    lieTreeMultidegree g a j = lieTreeWeight (fun i => g i j) a := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb => exact congrArg₂ (· + ·) ha hb

noncomputable def markedGeneratorGrade (w : I → ℕ) (marked : I → Bool) (i : I) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (w i) + Finsupp.single 1 (if marked i then 1 else 0) + Finsupp.single 2 1

theorem markedTreeGrade_weight (w : I → ℕ) (marked : I → Bool) (a : FreeMagma I) :
    lieTreeMultidegree (markedGeneratorGrade w marked) a 0 = lieTreeWeight w a := by
  rw [lieTreeMultidegree_apply]
  simp [markedGeneratorGrade]

theorem markedTreeGrade_count (w : I → ℕ) (marked : I → Bool) (a : FreeMagma I) :
    lieTreeMultidegree (markedGeneratorGrade w marked) a 1 = lieTreeMarkedCount marked a := by
  rw [lieTreeMultidegree_apply]
  simp [markedGeneratorGrade, lieTreeMarkedCount]

theorem markedTreeGrade_length (w : I → ℕ) (marked : I → Bool) (a : FreeMagma I) :
    lieTreeMultidegree (markedGeneratorGrade w marked) a 2 = a.length := by
  induction a using FreeMagma.rec with
  | of i => simp [markedGeneratorGrade, FreeMagma.length]
  | mul a b ha hb => exact congrArg₂ (· + ·) ha hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.IntegralGridFunctional
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

def coordinateGridModule (e : Basis ι ℚ L) (B : ℕ) : Submodule ℤ L where
  carrier := {x | e.equivFun x ∈ scaledIntegerGrid B}
  zero_mem' := ⟨fun _ => 0, by ext i; simp⟩
  add_mem' := by
    rintro x y ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨fun i => z i + w i, ?_⟩
    rw [map_add, hz, hw]
    ext i
    simp [mul_add]
  smul_mem' := by
    rintro n x ⟨z, hz⟩
    refine ⟨fun i => n * z i, ?_⟩
    rw [map_zsmul, hz]
    ext i
    simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
    ring

theorem mem_coordinateGridModule (e : Basis ι ℚ L) (B : ℕ) (x : L) :
    x ∈ coordinateGridModule e B ↔ e.equivFun x ∈ scaledIntegerGrid B := Iff.rfl

theorem scaled_basis_mem_coordinateGridModule (e : Basis ι ℚ L) (B : ℕ) (i : ι) :
    (B : ℚ) • e i ∈ coordinateGridModule e B := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  ext j
  simp only [map_smul, Pi.smul_apply, Basis.equivFun_self, Int.cast_ite, Int.cast_one,
    Int.cast_zero]

theorem coordinateGrid_bracket_divisible (e : Basis ι ℚ L) (B D : ℕ)
    (hc : ∀ i j k, ∃ n : ℤ, (B : ℚ) * lieStructureConstants e i j k = (D : ℚ) * n)
    {a b : L} (ha : a ∈ coordinateGridModule e B) (hb : b ∈ coordinateGridModule e B) :
    ∃ z ∈ coordinateGridModule e B, ⁅a, b⁆ = (D : ℚ) • z := by
  classical
  choose c hc using hc
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let w : ι → ℤ := fun k => ∑ ij : ι × ι, c ij.1 ij.2 k * u ij.1 * v ij.2
  let z : L := e.equivFun.symm ((B : ℚ) • fun k => (w k : ℚ))
  have hz : e.equivFun z = (B : ℚ) • fun k => (w k : ℚ) := e.equivFun.apply_symm_apply _
  refine ⟨z, ⟨w, hz⟩, ?_⟩
  apply e.equivFun.injective
  ext k
  rw [map_smul, hz]
  change e.repr ⁅a, b⁆ k = (D : ℚ) * ((B : ℚ) * (w k : ℚ))
  rw [lie_coordinate_formula]
  have hu' (i : ι) : e.repr a i = (B : ℚ) * (u i : ℚ) := congrFun hu i
  have hv' (i : ι) : e.repr b i = (B : ℚ) * (v i : ℚ) := congrFun hv i
  simp only [w, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [hu', hv']
  calc
    _ = (B : ℚ) * (((B : ℚ) * lieStructureConstants e ij.1 ij.2 k) * u ij.1 * v ij.2) := by ring
    _ = (D : ℚ) * ((B : ℚ) * ((c ij.1 ij.2 k : ℚ) * u ij.1 * v ij.2)) := by
      rw [hc]
      ring

end Erdos3

end

section

namespace Erdos3

open Module

theorem coordinateGridModule_map_of_basis {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ[ℚ] M)
    (hφ : ∀ i, ∃ j, φ (b i) = c j) (B : ℕ) {x : L}
    (hx : x ∈ coordinateGridModule b B) : φ x ∈ coordinateGridModule c B := by
  classical
  obtain ⟨z, hz⟩ := hx
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨j, hj⟩ := hφ i
  have hi : b.repr x i = (B : ℚ) * (z i : ℚ) := congrFun hz i
  rw [map_smul, hi, hj]
  have hm := (coordinateGridModule c B).smul_mem (z i) (scaled_basis_mem_coordinateGridModule c B j)
  simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm] using hm

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem linearFunctional_coordinate_height {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℚ L] (b : Basis ι ℚ L) (η : L →ₗ[ℚ] ℚ)
    {H K : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) H)
    (x : L) (hx : ∀ i, RationalHeightLE (b.repr x i) K) :
    RationalHeightLE (η x) ((Fintype.card ι + 1) * (K * H) ^ Fintype.card ι) := by
  classical
  have heq : η x = ∑ i, b.repr x i * η (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [heq]
  exact rationalHeightLE_sum _ (fun i => (hx i).mul (hη i))

theorem coordinateGrid_functional_integral {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] (b : Basis ι ℚ L) (η : L →ₗ[ℚ] ℚ)
    (l B : ℕ) (hdiv : l ∣ B)
    (hη : ∀ i, ∃ n : ℤ, (l : ℚ) * η (b i) = n)
    {x : L} (hx : x ∈ coordinateGridModule b B) : ∃ n : ℤ, η x = n := by
  classical
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨z, hz⟩ := hx
  choose n hn using hη
  refine ⟨∑ i, (k : ℤ) * z i * n i, ?_⟩
  rw [← b.sum_repr x, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : b.repr x i = (B : ℚ) * (z i : ℚ) := congrFun hz i
  rw [map_smul, smul_eq_mul, hi, hk, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (k : ℚ) * (z i : ℚ) * ((l : ℚ) * η (b i)) := by ring
    _ = _ := by rw [hn i]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHOuterGridChangeBasis
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem rational_nat_smul_mem (M : Submodule ℤ L) {z : L} (hz : z ∈ M) (D : ℕ) :
    (D : ℚ) • z ∈ M := by
  rw [Nat.cast_smul_eq_nsmul ℚ]
  exact M.nsmul_mem hz D

theorem rightBracketList_mem_intModule (M : Submodule ℤ L)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ⁅a, b⁆ ∈ M)
    (f : X → L) (hf : ∀ x, f x ∈ M) (xs : List X) {z : L} (hz : z ∈ M) :
    rightBracketList f xs z ∈ M := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih => exact ih (hbr z hz (f x) (hf x))

theorem dynkinWord_mem_multiple (M : Submodule ℤ L) (D : ℕ)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (f : X → L) (hf : ∀ x, f x ∈ M) (w : FreeSemigroup X) (hw : w.tail ≠ []) :
    ∃ z ∈ M, dynkinWord f w = (D : ℚ) • z := by
  have hclosed : ∀ a ∈ M, ∀ b ∈ M, ⁅a, b⁆ ∈ M := by
    intro a ha b hb
    obtain ⟨z, hz, heq⟩ := hbr a ha b hb
    rw [heq]
    exact rational_nat_smul_mem M hz D
  cases htail : w.tail with
  | nil => exact False.elim (hw htail)
  | cons x xs =>
      obtain ⟨z, hz, heq⟩ := hbr (f w.head) (hf _) (f x) (hf _)
      refine ⟨rightBracketList f xs z, rightBracketList_mem_intModule M hclosed f hf xs hz, ?_⟩
      simp only [dynkinWord, htail, rightBracketList_cons, Module.End.mul_apply,
        rightBracket_apply, heq, map_smul]

theorem lieBCH_mem_of_divisible_brackets (M : Submodule ℤ L) (D : ℕ) {s : ℕ}
    (hs : 1 ≤ s)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (hc : ∀ w ∈ bchBracketSupport s, ∃ n : ℤ, (D : ℚ) * bchBracketCoefficient s w = (n : ℚ))
    {a b : L} (ha : a ∈ M) (hb : b ∈ M) : lieBCH s a b ∈ M := by
  classical
  rw [lieBCH_eq_add_nonlinear_sum hs]
  apply M.add_mem (M.add_mem ha hb)
  apply M.sum_mem
  intro w hw
  obtain ⟨hw, htail⟩ := Finset.mem_filter.mp hw
  have hf : ∀ i : Fin 2, ![a, b] i ∈ M := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨z, hz, heq⟩ := dynkinWord_mem_multiple M D hbr ![a, b] hf w htail
  obtain ⟨n, hn⟩ := hc w hw
  rw [heq, smul_smul, mul_comm _ (D : ℚ), hn, Int.cast_smul_eq_zsmul ℚ]
  exact M.smul_mem n hz

theorem lieBCH_mem_of_divisible_brackets_nilpotent (M : Submodule ℤ L) (D : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (hc : ∀ w ∈ bchBracketSupport s, ∃ n : ℤ, (D : ℚ) * bchBracketCoefficient s w = (n : ℚ))
    {a b : L} (ha : a ∈ M) (hb : b ∈ M) : lieBCH s a b ∈ M := by
  by_cases hs : 1 ≤ s
  · exact lieBCH_mem_of_divisible_brackets M D hs hbr hc ha hb
  · have hs0 : s = 0 := by omega
    subst s
    have hz : a = 0 := by
      have h : a ∈ LieModule.lowerCentralSeries ℚ L L 0 := by simp
      simpa only [hnil, LieSubmodule.mem_bot] using h
    rw [hz, lieBCH_zero_left hnil]
    exact hb

def intModuleBCHSubgroup (M : Submodule ℤ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ M, ∀ b ∈ M, lieBCH s a b ∈ M) :
    Subgroup (NilpotentLieBCHGroup L s hnil) where
  carrier := {g | g.coord ∈ M}
  one_mem' := M.zero_mem
  mul_mem' := by intro a b ha hb; exact hstable a.coord ha b.coord hb
  inv_mem' := by intro a ha; exact M.neg_mem ha

end Erdos3

end

section

namespace Erdos3

open Module

theorem denominator_grid_smul_mem_scaled {ι : Type*} (l m₀ m : ℕ)
    (hm : l * m₀ ∣ m) {x : ι → ℚ} (hx : x ∈ denominatorGrid l) :
    (m : ℚ) • x ∈ scaledIntegerGrid m₀ := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => (k : ℤ) * z i, ?_⟩
  ext i
  have hi := hz i
  change (l : ℚ) * x i = (z i : ℚ) at hi
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (m₀ : ℚ) * k * ((l : ℚ) * x i) := by ring
    _ = _ := by rw [hi]; ring

theorem denominator_grid_subset_mul {ι : Type*} (l m : ℕ) :
    (denominatorGrid l : Set (ι → ℚ)) ⊆ denominatorGrid (m * l) := by
  intro x hx
  have h := hx.nat_smul m
  simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul] using h

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem bchSubgroupCoordinates_repr (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (g : NilpotentLieBCHGroup L s hnil) :
    e.equivFun g.coord ∈ bchSubgroupCoordinates e Γ ↔ g ∈ Γ := by
  change (⟨e.equivFun.symm (e.equivFun g.coord)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem subgroupPowerCover_inner_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m : ℕ)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    scaledIntegerGrid (m * l) ⊆ bchSubgroupCoordinates e (subgroupPowerCover Γ m) := by
  rintro x ⟨z, rfl⟩
  let g : NilpotentLieBCHGroup L s hnil := ⟨e.equivFun.symm ((l : ℚ) • fun i => (z i : ℚ))⟩
  have hg : g ∈ Γ := hinner ⟨z, rfl⟩
  have heq : e.equivFun (g ^ m).coord = ((m * l : ℕ) : ℚ) • fun i => (z i : ℚ) := by
    rw [NilpotentLieBCHGroup.coord_pow_rat, map_smul]
    change (m : ℚ) • e.equivFun (e.equivFun.symm ((l : ℚ) • fun i => (z i : ℚ))) = _
    rw [LinearEquiv.apply_symm_apply, smul_smul, Nat.cast_mul]
  rw [← heq]
  exact (bchSubgroupCoordinates_repr e _ _).mpr (pow_mem_subgroupPowerCover Γ hg m)

theorem subgroupPowerCover_le_of_grid (e : Basis ι ℚ L)
    (Γ Λ₀ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m₀ m : ℕ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hinner : scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates e Λ₀)
    (hm : l * m₀ ∣ m) : subgroupPowerCover Γ m ≤ Λ₀ := by
  apply (subgroupPowerCover_le_iff Γ Λ₀ m).mpr
  intro g hg
  apply (bchSubgroupCoordinates_repr e Λ₀ (g ^ m)).mp
  rw [NilpotentLieBCHGroup.coord_pow_rat, map_smul]
  exact hinner (denominator_grid_smul_mem_scaled l m₀ m hm
    (houter ((bchSubgroupCoordinates_repr e Γ g).mpr hg)))

theorem subgroupPowerCover_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m : ℕ)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    scaledIntegerGrid (m * l) ⊆ bchSubgroupCoordinates e (subgroupPowerCover Γ m) ∧
      bchSubgroupCoordinates e (subgroupPowerCover Γ m) ⊆ denominatorGrid (m * l) := by
  refine ⟨subgroupPowerCover_inner_grid e Γ l m hinner, ?_⟩
  intro x hx
  exact denominator_grid_subset_mul l m (houter (subgroupPowerCover_le Γ m hx))

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def bchIntegralDenominatorBound (s : ℕ) : ℕ :=
  bchCoefficientHeight s ^ (bchBracketSupport s).card

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem exists_bch_stable_integral_grid (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (l : ℕ) (hl : 0 < l) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
      B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card ι ^ 3) * l ∧
      ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
        lieBCH s a b ∈ coordinateGridModule e B := by
  classical
  obtain ⟨D, hD, hDb, u, hu, _⟩ := exists_bch_integer_coefficients s
  obtain ⟨E, hE, hEb, c, hEcoeff, _⟩ := exists_bounded_integer_array
    (fun ijk : ι × (ι × ι) => lieStructureConstants e ijk.1 ijk.2.1 ijk.2.2)
    (fun ijk => hc ijk.1 ijk.2.1 ijk.2.2)
  have hEb' : E ≤ H ^ (Fintype.card ι ^ 3) := by
    simpa only [Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc] using hEb
  let B := (D * E) * l
  have hscaled (i j k : ι) :
      ∃ n : ℤ, (B : ℚ) * lieStructureConstants e i j k = (D : ℚ) * n := by
    refine ⟨(l : ℤ) * c (i, j, k), ?_⟩
    simp only [B, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hEcoeff]
    ring
  refine ⟨B, Nat.mul_pos (Nat.mul_pos hD hE) hl, dvd_mul_left l (D * E),
    Nat.mul_le_mul_right l (Nat.mul_le_mul hDb hEb'), ?_⟩
  intro a ha b hb
  exact lieBCH_mem_of_divisible_brackets_nilpotent (coordinateGridModule e B) D hnil
    (fun x hx y hy => coordinateGrid_bracket_divisible e B D hscaled hx hy)
    (fun w hw => ⟨u w hw, (hu w hw).symm⟩) ha hb

def coordinateGridBCHSubgroup (e : Basis ι ℚ L) (B : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
      lieBCH s a b ∈ coordinateGridModule e B) :
    Subgroup (NilpotentLieBCHGroup L s hnil) :=
  intModuleBCHSubgroup (coordinateGridModule e B) hnil hstable

theorem coordinateGridBCHSubgroup_coordinates (e : Basis ι ℚ L) (B : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
      lieBCH s a b ∈ coordinateGridModule e B) :
    bchSubgroupCoordinates e (coordinateGridBCHSubgroup e B hnil hstable) = scaledIntegerGrid B := by
  ext x
  change e.equivFun (e.equivFun.symm x) ∈ scaledIntegerGrid B ↔ x ∈ scaledIntegerGrid B
  rw [LinearEquiv.apply_symm_apply]

theorem exists_integral_grid_subgroup (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
      0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card ι ^ 3) * l ∧
      Λ ≤ Γ ∧ bchSubgroupCoordinates e Λ = scaledIntegerGrid B := by
  obtain ⟨B, hB, hdiv, hbound, hstable⟩ := exists_bch_stable_integral_grid e hnil l hl hc
  let Λ := coordinateGridBCHSubgroup e B hnil hstable
  have hcoords := coordinateGridBCHSubgroup_coordinates e B hnil hstable
  refine ⟨B, Λ, hB, hdiv, hbound, ?_, hcoords⟩
  intro g hg
  apply (bchSubgroupCoordinates_repr e Γ g).mp
  apply hinner
  apply scaledIntegerGrid_subset_of_dvd hdiv
  rw [← hcoords]
  exact (bchSubgroupCoordinates_repr e Λ g).mpr hg

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bchSubgroup_outer_grid_change_basis
    {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ N : ℕ, 0 < N ∧ bchSubgroupCoordinates b Γ ⊆ denominatorGrid N := by
  classical
  let A := LinearMap.toMatrix e b (LinearMap.id : L →ₗ[ℚ] L)
  refine ⟨matrixDenominator A * l, Nat.mul_pos (matrixDenominator_pos A) hl, ?_⟩
  intro x hx
  let g : NilpotentLieBCHGroup L s hnil := ⟨b.equivFun.symm x⟩
  have hg : g ∈ Γ := hx
  have hgrid := houter ((bchSubgroupCoordinates_repr e Γ g).mpr hg)
  have hint := integralVector_denominator_mulVec A ((l : ℚ) • e.equivFun g.coord) hgrid
  have hA : A *ᵥ e.equivFun g.coord = x := by
    dsimp only [A]
    rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
    exact b.equivFun.apply_symm_apply x
  simpa only [denominatorGrid, Set.mem_ofPred_eq, Matrix.mulVec_smul, hA,
    smul_smul, Nat.cast_mul] using hint

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedFreeWords
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*} [Fintype X]

theorem freeWordSet_card_le (t : Finset (FreeMonoid X)) (s : ℕ)
    (ht : ∀ w ∈ t, w.length ≤ s) :
    t.card ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  classical
  let code : t → (Σ n : Fin (s + 1), Fin n.val → X) := fun w =>
    ⟨⟨w.val.toList.length, Nat.lt_succ_of_le (ht w w.property)⟩, w.val.toList.get⟩
  have hinj : Function.Injective code := by
    intro u v huv
    have hl := congrArg (fun z : Σ n : Fin (s + 1), Fin n.val → X => List.ofFn z.2) huv
    change List.ofFn u.val.toList.get = List.ofFn v.val.toList.get at hl
    rw [List.ofFn_get, List.ofFn_get] at hl
    exact Subtype.ext (congrArg FreeMonoid.ofList hl)
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hcard
  calc
    t.card ≤ ∑ n : Fin (s + 1), Fintype.card X ^ n.val := hcard
    _ ≤ ∑ _n : Fin (s + 1), (Fintype.card X + 1) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp

theorem bchProductBracketSupport_card_le (s : ℕ) (xs : List X) :
    (bchProductBracketSupport s xs).card ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  classical
  let t := (bchProductBracketSupport s xs).image FreeSemigroup.toFreeMonoid
  have h := freeWordSet_card_le t s (by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simpa only [freeSemigroup_toFreeMonoid_length] using bchProductBracketSupport_length s xs hv)
  simpa only [t, Finset.card_image_of_injective _ FreeSemigroup.toFreeMonoid_injective] using h

end Erdos3

end

section

namespace Erdos3

def BoundedFreeWord (X : Type*) (s : ℕ) := {w : FreeSemigroup X // w.length ≤ s}

variable {X : Type*} {s : ℕ}

def boundedFreeWordCode (w : BoundedFreeWord X s) : Σ n : Fin (s + 1), Fin n.val → X :=
  ⟨⟨w.val.toFreeMonoid.toList.length, by
      exact Nat.lt_succ_of_le ((freeSemigroup_toFreeMonoid_length w.val).le.trans w.property)⟩,
    w.val.toFreeMonoid.toList.get⟩

theorem boundedFreeWordCode_injective : Function.Injective (boundedFreeWordCode (X := X) (s := s)) := by
  intro u v huv
  have he := congrArg (fun z : Σ n : Fin (s + 1), Fin n.val → X => List.ofFn z.2) huv
  change List.ofFn u.val.toFreeMonoid.toList.get = List.ofFn v.val.toFreeMonoid.toList.get at he
  rw [List.ofFn_get, List.ofFn_get] at he
  apply Subtype.ext
  apply FreeSemigroup.toFreeMonoid_injective
  exact congrArg FreeMonoid.ofList he

noncomputable instance boundedFreeWordFintype [Fintype X] : Fintype (BoundedFreeWord X s) :=
  Fintype.ofInjective boundedFreeWordCode boundedFreeWordCode_injective

theorem boundedFreeWord_card_le [Fintype X] :
    Fintype.card (BoundedFreeWord X s) ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  have hc := Fintype.card_le_of_injective (boundedFreeWordCode (X := X) (s := s))
    boundedFreeWordCode_injective
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hc
  calc
    _ ≤ ∑ n : Fin (s + 1), Fintype.card X ^ n.val := hc
    _ ≤ ∑ _n : Fin (s + 1), (Fintype.card X + 1) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteSeriesCoefficientBounds
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

def finiteSeriesWeight (s : ℕ) (i : Fin 2 × Fin (s + 1)) : ℚ :=
  if i.1 = 0 then (i.2.val.factorial : ℚ)⁻¹ else (-1 : ℚ) ^ (i.2.val + 1) / i.2.val

def finiteSeriesDenominator (s : ℕ) : ℕ := arrayDenominator (finiteSeriesWeight s)

def finiteSeriesNumerator (s : ℕ) (i : Fin 2 × Fin (s + 1)) : ℤ :=
  clearedArray (finiteSeriesWeight s) i

def finiteSeriesNumeratorBound (s : ℕ) : ℕ :=
  1 + ∑ i, (finiteSeriesNumerator s i).natAbs

theorem finiteSeriesDenominator_pos (s : ℕ) : 0 < finiteSeriesDenominator s :=
  arrayDenominator_pos _

theorem finiteSeriesNumeratorBound_pos (s : ℕ) : 0 < finiteSeriesNumeratorBound s := by
  unfold finiteSeriesNumeratorBound
  omega

theorem finiteSeriesNumerator_cast (s : ℕ) (i : Fin 2 × Fin (s + 1)) :
    (finiteSeriesNumerator s i : ℚ) = (finiteSeriesDenominator s : ℚ) * finiteSeriesWeight s i :=
  clearedArray_cast _ _

theorem finiteSeriesNumerator_le (s : ℕ) (i : Fin 2 × Fin (s + 1)) :
    (finiteSeriesNumerator s i).natAbs ≤ finiteSeriesNumeratorBound s := by
  have h := Finset.single_le_sum (f := fun j => (finiteSeriesNumerator s j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact h.trans (Nat.le_add_left _ 1)

theorem finiteExp_freeCoefficientBound (s : ℕ) (x : X) :
    FreeCoefficientBound s (finiteSeriesDenominator s)
      ((s + 1) * finiteSeriesNumeratorBound s) (finiteExp (s + 1) (FreeAlgebra.ι ℚ x)) := by
  have hterm : ∀ i ∈ Finset.range (s + 1),
      FreeCoefficientBound s (finiteSeriesDenominator s) (finiteSeriesNumeratorBound s)
        ((i.factorial : ℚ)⁻¹ • (FreeAlgebra.ι ℚ x) ^ i) := by
    intro i hi
    let j : Fin 2 × Fin (s + 1) := (0, ⟨i, Finset.mem_range.mp hi⟩)
    have h := (FreeCoefficientBound.word s ((FreeMonoid.of x) ^ i)).smul
      (finiteSeriesNumerator_cast s j) (finiteSeriesNumerator_le s j)
    simpa only [j, finiteSeriesWeight, ite_true, mul_one, map_pow, freeWord_of] using h
  simpa only [finiteExp, Finset.card_range] using
    FreeCoefficientBound.sum_finset (Finset.range (s + 1)) _ hterm

theorem finiteLog_freeCoefficientBound {s D M : ℕ} {p : FreeAlgebra ℚ X}
    (hp : FreeCoefficientBound s D M p) :
    FreeCoefficientBound s (finiteSeriesDenominator s * D ^ s)
      ((s + 1) * finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s) (finiteLog (s + 1) p) := by
  have hterm : ∀ i ∈ Finset.range (s + 1),
      FreeCoefficientBound s (finiteSeriesDenominator s * D ^ s)
        (finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s)
        (((-1 : ℚ) ^ (i + 1) / i) • p ^ i) := by
    intro i hi
    have his : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let j : Fin 2 × Fin (s + 1) := (1, ⟨i, Finset.mem_range.mp hi⟩)
    have h := ((hp.pow i).smul (finiteSeriesNumerator_cast s j)
      (finiteSeriesNumerator_le s j)).enlarge_denominator (D ^ (s - i))
    have hden : D ^ (s - i) * (finiteSeriesDenominator s * D ^ i) = finiteSeriesDenominator s * D ^ s := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel his]
    rw [hden] at h
    have hmass : D ^ (s - i) * (finiteSeriesNumeratorBound s * (((s + 1) * M) ^ i)) ≤
        finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s := by
      calc
        _ = finiteSeriesNumeratorBound s * (D ^ (s - i) * (((s + 1) * M) ^ i)) := by ring
        _ ≤ finiteSeriesNumeratorBound s *
            ((D + (s + 1) * M) ^ (s - i) * (D + (s + 1) * M) ^ i) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
            (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel his]
    simpa only [j, finiteSeriesWeight, show (1 : Fin 2) ≠ 0 from by decide, ite_false] using h.mono hmass
  simpa only [finiteLog, Finset.card_range, mul_assoc] using
    FreeCoefficientBound.sum_finset (Finset.range (s + 1)) _ hterm

def bchProductDenominator (s n : ℕ) : ℕ :=
  finiteSeriesDenominator s * (finiteSeriesDenominator s ^ n) ^ s

def bchProductNumeratorBound (s n : ℕ) : ℕ :=
  (s + 1) * finiteSeriesNumeratorBound s *
    (finiteSeriesDenominator s ^ n + (s + 1) *
      ((((s + 1) * ((s + 1) * finiteSeriesNumeratorBound s)) ^ n) + finiteSeriesDenominator s ^ n)) ^ s

theorem bchProductDenominator_pos (s n : ℕ) : 0 < bchProductDenominator s n := by
  unfold bchProductDenominator
  exact Nat.mul_pos (finiteSeriesDenominator_pos s) (pow_pos (pow_pos (finiteSeriesDenominator_pos s) _) _)

theorem bchProductPolynomial_coefficient_bound (s : ℕ) (xs : List X) :
    FreeCoefficientBound s (bchProductDenominator s xs.length) (bchProductNumeratorBound s xs.length)
      (bchProductPolynomial s xs) := by
  have hprod := FreeCoefficientBound.list_prod
    (xs.map (fun x => finiteExp (s + 1) (FreeAlgebra.ι ℚ x))) (by
      intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact finiteExp_freeCoefficientBound s x)
  simp only [List.length_map] at hprod
  have hone := (FreeCoefficientBound.one (X := X) s).enlarge_denominator
    (finiteSeriesDenominator s ^ xs.length)
  simp only [mul_one] at hone
  have hsub := hprod.add_same hone.neg
  rw [← sub_eq_add_neg] at hsub
  exact finiteLog_freeCoefficientBound hsub

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.LinearBCHAbelian
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem linearMap_lieBCH_eq_add {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    f (lieBCH s a b) = f a + f b := by
  let : LieRing V := {
    toAddCommGroup := inferInstance
    bracket := fun _ _ => 0
    add_lie := fun _ _ _ => (add_zero 0).symm
    lie_add := fun _ _ _ => (add_zero 0).symm
    lie_self := fun _ => rfl
    leibniz_lie := fun _ _ _ => (add_zero 0).symm }
  let : LieAlgebra ℚ V := {
    toModule := inferInstance
    lie_smul := fun t _ _ => (smul_zero t).symm }
  let : IsLieAbelian V := ⟨fun _ _ => rfl⟩
  let φ : L →ₗ⁅ℚ⁆ V := { f with map_lie' := fun {x y} => hf x y }
  exact (map_lieBCH φ s a b).trans (lieBCH_eq_add_of_isLieAbelian hs (f a) (f b))

theorem linearMap_baseChange_lie_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) (a b : ℝ ⊗[ℚ] L) :
    f.baseChange ℝ ⁅a, b⁆ = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul, hf,
        TensorProduct.tmul_zero]
    | add b c hb hc => rw [lie_add, map_add, hb, hc, add_zero]
  | add a b ha hb => rw [add_lie, map_add, ha, hb, add_zero]

theorem linearMap_baseChange_lieBCH_eq_add {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) {s : ℕ} (hs : 1 ≤ s) (a b : ℝ ⊗[ℚ] L) :
    f.baseChange ℝ (lieBCH s a b) = f.baseChange ℝ a + f.baseChange ℝ b :=
  linearMap_lieBCH_eq_add ((f.baseChange ℝ).restrictScalars ℚ)
    (linearMap_baseChange_lie_eq_zero f hf) hs a b

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RationalLieQuotientBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem exists_quotient_presentation_exp_height {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hHpos : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ D : Matrix (Fin d) ι ℚ, ∃ S : Matrix ι (Fin d) ℚ,
        LinearMap.ker D.mulVecLin = LinearMap.range A.mulVecLin ∧ D * S = 1 ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 7)) ∧
        ∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 45) ∧
          ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 45) := by
  obtain ⟨t, ht, d, hd, D, S, hker, hDS, hD, hS⟩ :=
    exists_bounded_quotient_presentation A hHpos hA
  have htp : (t : ℝ) ≤ p :=
    (show (t : ℝ) ≤ Fintype.card κ from by exact_mod_cast ht).trans hcols
  have hdp : (d : ℝ) ≤ p :=
    (show (d : ℝ) ≤ Fintype.card ι from by exact_mod_cast hd).trans hrows
  have hK := rationalKernelHeight_le_budget t H hp htp hH
  have hSbudget : (rationalSolveHeight d (rationalKernelHeight t H) : ℝ) ≤
      Real.exp ((p + 2) ^ 45) := by
    have hb := rationalSolveHeight_le_budget d (rationalKernelHeight t H)
      (by positivity : 0 ≤ (p + 2) ^ 7)
      (hdp.trans (le_power_budget hp (by decide : 1 ≤ 7))) hK
    exact exponential_budget_comp hp (by positivity) 7 5 le_rfl hb
  refine ⟨d, hd, D, S, hker, hDS, ?_, ?_⟩
  · intro i j
    constructor
    · exact (show ((D i j).num.natAbs : ℝ) ≤ rationalKernelHeight t H from
        by exact_mod_cast (hD i j).1).trans hK
    · exact (show ((D i j).den : ℝ) ≤ rationalKernelHeight t H from
        by exact_mod_cast (hD i j).2).trans hK
  · intro i j
    constructor
    · exact (show ((S i j).num.natAbs : ℝ) ≤ rationalSolveHeight d (rationalKernelHeight t H) from
        by exact_mod_cast (hS i j).1).trans hSbudget
    · exact (show ((S i j).den : ℝ) ≤ rationalSolveHeight d (rationalKernelHeight t H) from
        by exact_mod_cast (hS i j).2).trans hSbudget

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem rationalQuotientSectionHeight_le_exp (t d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (ht : (t : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalSolveHeight d (rationalKernelHeight t H) : ℝ) ≤ Real.exp ((p + 2) ^ 45) := by
  have hK := rationalKernelHeight_le_budget t H hp ht hH
  have hS := rationalSolveHeight_le_budget d (rationalKernelHeight t H)
    (by positivity : 0 ≤ (p + 2) ^ 7)
    (hd.trans (le_power_budget hp (by decide : 1 ≤ 7))) hK
  exact exponential_budget_comp hp (by positivity) 7 5 le_rfl hS

theorem rationalLieQuotientStructureHeight_le_exp (n t d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalLieStructureHeight n
      (max H (max (rationalKernelHeight t H)
        (rationalSolveHeight d (rationalKernelHeight t H)))) : ℝ) ≤
      Real.exp ((p + 2) ^ 51) := by
  apply rationalLieStructureHeight_le_exp n _ hp hn 45
  simp only [Nat.cast_max, max_le_iff]
  refine ⟨hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide))), ?_,
    rationalQuotientSectionHeight_le_exp t d H hp ht hd hH⟩
  exact (rationalKernelHeight_le_budget t H hp ht hH).trans
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 7 ≤ 45)))

variable {ι η L : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [LieRing L] [LieAlgebra ℚ L]

theorem exists_lie_quotient_basis_exp_height (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (v : η → L) (hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule)
    {H : ℕ} (hHpos : 1 ≤ H) (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hm : (Fintype.card η : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧ ∃ b : Basis (Fin d) ℚ (L ⧸ I),
      ∃ D : Matrix (Fin d) ι ℚ, ∃ S : Matrix ι (Fin d) ℚ,
        LinearMap.toMatrix e b (lieQuotientMap I).toLinearMap = D ∧ D * S = 1 ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 7)) ∧
        (∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 45) ∧
          ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 45)) ∧
        ∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 51) ∧
          ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 51) := by
  classical
  obtain ⟨t, ht, d, hd, b, D, S, hmatrix, hDS, hD, hS, hbracket⟩ :=
    exists_bounded_lie_quotient_with_structure e I v hspan hHpos hv hc
  have htp : (t : ℝ) ≤ p := (Nat.cast_le.mpr ht).trans hm
  have hdp : (d : ℝ) ≤ p := (Nat.cast_le.mpr hd).trans hn
  have hK := rationalKernelHeight_le_budget t H hp htp hH
  have hJ := rationalQuotientSectionHeight_le_exp t d H hp htp hdp hH
  have hC := rationalLieQuotientStructureHeight_le_exp (Fintype.card ι) t d H hp hn htp hdp hH
  refine ⟨d, hd, b, D, S, hmatrix, hDS, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨(Nat.cast_le.mpr (hD i j).1).trans hK, (Nat.cast_le.mpr (hD i j).2).trans hK⟩
  · intro i j
    exact ⟨(Nat.cast_le.mpr (hS i j).1).trans hJ, (Nat.cast_le.mpr (hS i j).2).trans hJ⟩
  · intro i j k
    exact ⟨(Nat.cast_le.mpr (hbracket i j k).1).trans hC,
      (Nat.cast_le.mpr (hbracket i j k).2).trans hC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.ChosenBCHGrids
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι η L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_subalgebra_basis_and_grid (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)
    (v : η → K) (hspan : Submodule.span ℚ (Set.range v) = ⊤)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hv : ∀ i j, RationalHeightLE (e.repr (v i : L) j) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∃ N : ℕ,
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      (∀ i j, RationalHeightLE (e.repr (b i : L) j) H) ∧
      (∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧
        ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 11)) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.map
          (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)) ∧
      bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.map
          (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)) ⊆ denominatorGrid N := by
  classical
  obtain ⟨b, hb, hc'⟩ := exists_lie_subalgebra_basis_exp_height e K v hspan hHpos hv hc hp hd hH
  have hr : (Fintype.card (Fin (finrank ℚ K)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le e K)).trans hd
  obtain ⟨N, hN, hNbound, hin, hout⟩ :=
    exists_bchSubgroup_comap_grid_exp_bound (hM := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
      b e K.incl (fun _ _ h => Subtype.ext h) Γ hHpos hlpos (by
        intro i j
        rw [LinearMap.toMatrix_apply]
        change RationalHeightLE (e.repr (b j : L) i) H
        exact hb j i) hinner houter hp hd hr hH hl
  exact ⟨b, N, hN, hNbound, hb, hc', hin, hout⟩

theorem exists_quotient_basis_and_grid [Fintype η] (e : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (v : η → L) (hspan : Submodule.span ℚ (Set.range v) = I.toSubmodule)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p) (hm : (Fintype.card η : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧ ∃ b : Basis (Fin d) ℚ (L ⧸ I), ∃ N : ℕ,
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 81) ∧
      (∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 51) ∧
        ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 51)) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b (Γ.map (NilpotentLieBCHGroup.quotientHom I)) ∧
      bchSubgroupCoordinates b (Γ.map (NilpotentLieBCHGroup.quotientHom I)) ⊆ denominatorGrid N := by
  classical
  obtain ⟨t, ht, d, hd, b, D, S, hmatrix, _, hD, _, hbracket⟩ :=
    exists_bounded_lie_quotient_with_structure e I v hspan hHpos hv hc
  have htp : (t : ℝ) ≤ p := (Nat.cast_le.mpr ht).trans hm
  have hdp : (d : ℝ) ≤ p := (Nat.cast_le.mpr hd).trans hn
  have hpq : p ≤ (p + 2) ^ 7 := le_power_budget hp (by decide)
  obtain ⟨N, hN, hNbound, hin, hout⟩ :=
    exists_bchSubgroup_map_grid_exp_bound (hM := lie_quotient_lowerCentralSeries_eq_bot hnil I)
      e b (lieQuotientMap I) (lieQuotientMap_surjective I) Γ
      (rationalKernelHeight_pos t hHpos) hlpos (by
        intro i j
        rw [hmatrix]
        exact hD i j) hinner houter (by positivity : 0 ≤ (p + 2) ^ 7) (hn.trans hpq)
      (by simpa only [Fintype.card_fin] using hdp.trans hpq)
      (rationalKernelHeight_le_budget t H hp htp hH) (hl.trans (Real.exp_le_exp.mpr hpq))
  have hC := rationalLieQuotientStructureHeight_le_exp (Fintype.card ι) t d H hp hn htp hdp hH
  refine ⟨d, hd, b, N, hN, exponential_budget_comp hp (by positivity) 7 9 le_rfl hNbound, ?_, hin, hout⟩
  intro i j k
  exact ⟨(Nat.cast_le.mpr (hbracket i j k).1).trans hC,
    (Nat.cast_le.mpr (hbracket i j k).2).trans hC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AffineTorusDensityIncrement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {ι : Type*} [Fintype ι]

theorem periodic_lipschitz_dist_le_of_integer_approx
    {F : (ι → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x)
    (x y : ι → ℝ) (m : ι → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ i, |x i - (y i + m i)| ≤ ε) :
    dist (F x) (F y) ≤ L * ε := by
  have hdist : dist x (fun i => y i + m i) ≤ ε := by
    apply (dist_pi_le_iff hε).mpr
    intro i
    simpa only [Real.dist_eq] using hclose i
  have h := hF.dist_le_mul x (fun i => y i + m i)
  rw [hperiod] at h
  exact h.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)

omit [Fintype ι] in
theorem affine_phase_block_error {N q H Q : ℕ} (hq : 0 < q)
    (hH : 0 < H) (hQ : 0 < Q) (alpha beta : ι → ℝ) (m : ι → ℤ)
    (happrox : ∀ i, |(q : ℝ) * alpha i - m i| ≤ 1 / (Q : ℝ))
    (n : Fin N) (i : ι) :
    |((n.val : ℝ) * alpha i + beta i) -
      (((progressionBlockStart (progressionBlockLabel q H hq n) : ℕ) : ℝ) * alpha i +
        beta i + ((n.val / q % H : ℕ) : ℝ) * m i)| ≤ (H : ℝ) / Q := by
  have hn : (n.val : ℝ) =
      (progressionBlockStart (progressionBlockLabel q H hq n) : ℝ) +
        (q : ℝ) * (n.val / q % H : ℕ) := by
    exact_mod_cast (progressionBlock_reconstruct (H := H) hq n).symm
  have hoff : ((n.val / q % H : ℕ) : ℝ) ≤ H := by
    exact_mod_cast (Nat.mod_lt (n.val / q) hH).le
  calc
    _ = |((n.val / q % H : ℕ) : ℝ) * ((q : ℝ) * alpha i - m i)| := by
      congr 1
      rw [hn]
      ring
    _ = ((n.val / q % H : ℕ) : ℝ) * |(q : ℝ) * alpha i - m i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ((n.val / q % H : ℕ) : ℝ) * (1 / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (happrox i) (Nat.cast_nonneg _)
    _ ≤ (H : ℝ) * (1 / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hoff (by positivity)
    _ = _ := by ring

theorem affine_torus_block_error {N q H Q : ℕ} (hq : 0 < q)
    (hH : 0 < H) (hQ : 0 < Q) (alpha beta : ι → ℝ) (m : ι → ℤ)
    (happrox : ∀ i, |(q : ℝ) * alpha i - m i| ≤ 1 / (Q : ℝ))
    {F : (ι → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x)
    (n : Fin N) :
    dist (F (fun i => (n.val : ℝ) * alpha i + beta i))
      (F (fun i => (progressionBlockStart (progressionBlockLabel q H hq n) : ℝ) *
        alpha i + beta i)) ≤ L * ((H : ℝ) / Q) := by
  apply periodic_lipschitz_dist_le_of_integer_approx hF hperiod
    _ _ (fun i => (n.val / q % H : ℕ) * m i) (by positivity)
  intro i
  simpa only [Int.cast_mul, Int.cast_natCast] using
    affine_phase_block_error hq hH hQ alpha beta m happrox n i

theorem exists_affine_torus_progression_partition {N H : ℕ} (hH : 0 < H)
    (hsize : H ^ (2 * Fintype.card ι + 1) ≤ N) (alpha beta : ι → ℝ)
    {F : (ι → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x) :
    ∃ q : ℕ, ∃ hq : 0 < q, q ≤ H ^ (2 * Fintype.card ι) ∧
      Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ 2 * N ∧
      ∀ n : Fin N,
        dist (F (fun i => (n.val : ℝ) * alpha i + beta i))
          (F (fun i => (progressionBlockStart (progressionBlockLabel q H hq n) : ℝ) *
            alpha i + beta i)) ≤ (L : ℝ) / H := by
  obtain ⟨q, hq, hqbound, m, hm⟩ := simultaneous_dirichlet alpha (H ^ 2) (pow_pos hH _)
  rw [← pow_mul] at hqbound
  have hfit : q * H ≤ N := by
    calc
      _ ≤ H ^ (2 * Fintype.card ι) * H := Nat.mul_le_mul_right H hqbound
      _ = H ^ (2 * Fintype.card ι + 1) := (pow_succ _ _).symm
      _ ≤ N := hsize
  refine ⟨q, hq, hqbound, progressionBlock_label_count_mul_le_twice hfit, ?_⟩
  intro n
  have h := affine_torus_block_error hq hH (pow_pos hH 2) alpha beta m hm hF hperiod n
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  convert h using 1
  push_cast
  field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem affine_torus_density_increment {ι : Type*} [Fintype ι]
    {N H : ℕ} (hH : 0 < H) (hsize : H ^ (2 * Fintype.card ι + 1) ≤ N)
    (alpha beta : ι → ℝ) (f : ℕ → ℝ) {F : (ι → ℝ) → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x)
    (hF01 : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b σ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hsmall : 4 * (L : ℝ) ≤ σ * H)
    (hscore : σ ≤ 𝔼 n : Fin N,
      (f n.val - b) * F (fun i => (n.val : ℝ) * alpha i + beta i)) :
    ∃ q a len : ℕ, 0 < q ∧ q ≤ H ^ (2 * Fintype.card ι) ∧
      σ * H / 4 ≤ len ∧ len ≤ H ∧
      (∀ j < len, a + q * j < N) ∧
      b < 𝔼 j : Fin len, f (a + q * j.val) := by
  have hN : 0 < N := (pow_pos hH _).trans_le hsize
  let : NeZero N := ⟨hN.ne'⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨q, hq, hqbound, hcount, hosc⟩ :=
    exists_affine_torus_progression_partition hH hsize alpha beta hF hperiod
  let cell := progressionBlockLabel (N := N) q H hq
  let B (n : Fin N) := F (fun i => (n.val : ℝ) * alpha i + beta i)
  let c (i : Fin q × Fin (N / q / H + 1)) :=
    F (fun j => (progressionBlockStart i : ℝ) * alpha j + beta j)
  have hcountR : (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) * H ≤ 2 * N := by
    exact_mod_cast hcount
  have hcost : (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) *
      (σ * H / 4) / N ≤ σ / 2 := by
    apply (div_le_iff₀ hNR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hcountR hσ.le]
  have hoscSmall : (L : ℝ) / H ≤ σ / 4 := by
    apply (div_le_iff₀ hHR).mpr
    nlinarith
  obtain ⟨i, hlarge, hdense⟩ := exists_large_cell_of_normalized_score cell
    (fun n => f n.val) B c (b := b) (ω := (L : ℝ) / H) (σ := σ)
    (σ * H / 4) (by positivity) (fun n => hf n.val n.isLt) hb
    (fun n => hF01 _) (fun i => (hF01 _).1) (by positivity)
    (fun n => by simpa only [B, c, cell, Real.dist_eq] using hosc n)
    hscore (by simp only [Fintype.card_fin]; linarith)
  let len := truncatedProgressionLength N (progressionBlockStart i) q H
  refine ⟨q, progressionBlockStart i, len, hq, hqbound, ?_, ?_, ?_, ?_⟩
  · simpa only [cell, progressionBlock_card hq hH] using hlarge
  · by_cases ha : progressionBlockStart i < N
    · simpa only [len, truncatedProgressionLength, ite_eq_left ha] using
        (min_le_left H ((N - 1 - progressionBlockStart i) / q + 1))
    · simp only [len, truncatedProgressionLength, ite_eq_right ha, Nat.zero_le]
  · intro j hj
    exact ((lt_truncatedProgressionLength_iff hq).mp hj).2
  · simpa only [cell, progressionBlock_expect hq hH] using hdense

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedPatchReparam
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem aeval_eq_of_weightedSupport {σ R : Type*} [CommRing R]
    {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (x y : σ → R)
    (hxy : ∀ i, w i ≤ d → x i = y i) : aeval x p = aeval y p := by
  classical
  rw [← p.support_sum_monomial_coeff]
  simp only [map_sum, aeval_monomial]
  apply Finset.sum_congr rfl
  intro α hα
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun z => z ^ α i)
    (hxy i ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)).trans (hp hα)))

def weightedPatchVariableWeight {σ : Type*} {d : ℕ}
    (p : σ → ℕ) (w : Fin d → ℕ) (i : Fin d) : σ ⊕ Fin i.val → ℕ :=
  Sum.elim p (fun j => w (earlierSlot i j))

structure WeightedParameterSlots (σ : Type*) (p : σ → ℕ) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (weightedPatchVariableWeight p w i) (w i)

namespace WeightedParameterSlots

variable {σ : Type*} {p : σ → ℕ} {d : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : WeightedParameterSlots σ p d w) (t : σ → ℝ) :
    TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) j.isLt

end WeightedParameterSlots

structure WeightedParameterPatch (σ : Type*) (p : σ → ℕ) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : WeightedParameterSlots σ p d weight
  kernel : PatchKernel d

namespace WeightedParameterPatch

variable {σ : Type*} {p : σ → ℕ} {s d : ℕ}

noncomputable def value (A : WeightedParameterPatch σ p s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

theorem value_mem_Icc (A : WeightedParameterPatch σ p s d) (t : σ → ℝ) :
    A.value t ∈ Set.Icc (0 : ℝ) 1 := (A.form.slots t).patchValue_mem_Icc A.kernel

end WeightedParameterPatch

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

def weightedParameters (A : PolynomialPatch σ s d) :
    WeightedParameterPatch σ (fun _ => 1) s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := { center := A.form.center, degree := A.form.degree }
  kernel := A.kernel

@[simp] theorem weightedParameters_value (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.weightedParameters.value t = A.value t := rfl

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace SlotInterleaving

theorem sorted_left_lt_right {D E : ℕ} (w : Fin D → ℕ) (v : Fin E → ℕ)
    (hw : Monotone w) (hv : Monotone v) (i : Fin D) (j : Fin E) (h : w i ≤ v j) :
    (sorted w v hw hv).left i < (sorted w v hw hv).right j := by
  apply stable_sort_symm_lt (Fin.append w v)
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simpa only [Fin.append_left, Fin.append_right] using h

end SlotInterleaving

namespace WeightedParameterSlots

variable {σ : Type*} {D E : ℕ} {w : Fin D → ℕ} {v : Fin E → ℕ}

noncomputable def insertSubstitution (I : SlotInterleaving D E) (k : Fin (D + E))
    (i : Fin E) : (σ ⊕ Fin D) ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin k.val) ℝ :=
  Sum.elim
    (Sum.elim (fun a => X (Sum.inl a))
      (fun j => if h : (I.left j).val < k.val then X (Sum.inr ⟨_, h⟩) else 0))
    (fun j => PolynomialSlots.placementSubstitution I.right k i (Sum.inr j))

theorem insertSubstitution_degree (I : SlotInterleaving D E) (k : Fin (D + E))
    (i : Fin E) (a : (σ ⊕ Fin D) ⊕ Fin i.val) :
    insertSubstitution I k i a ∈ weightedSupportLE (patchVariableWeight (I.fill w v) k)
      (weightedPatchVariableWeight (Sum.elim (fun _ : σ => 1) w) v i a) := by
  rcases a with (a | j) | j
  · exact weightedSupportLE_X _ (Sum.inl a)
  · simp only [insertSubstitution, Sum.elim_inl, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (patchVariableWeight (σ := σ) (I.fill w v) k)
        (Sum.inr (⟨(I.left j).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (I.fill w v (I.left j)) at hX
      rw [I.fill_left] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem
  · exact PolynomialSlots.placementSubstitution_degree I.right
      (fun j => I.fill_right w v j) k i (Sum.inr j)

noncomputable def insertCenter
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (k : Fin (D + E)) (i : Fin E) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (insertSubstitution I k i) (B.center i)

theorem insertCenter_degree
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (k : Fin (D + E)) (i : Fin E) :
    B.insertCenter I k i ∈ weightedSupportLE (patchVariableWeight (I.fill w v) k) (v i) :=
  weightedSupportLE_aeval _ _ _ (insertSubstitution_degree I k i) (B.degree i)

theorem insertCenter_eval
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (i : Fin E) (t : σ → ℝ) (x : Fin (D + E) → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (I.right i) j)))
        (B.insertCenter I (I.right i) i) =
      (B.slots (Sum.elim t (fun j => x (I.left j)))).center (fun j => x (I.right j)) i := by
  simp only [insertCenter, MvPolynomial.comp_aeval_apply, slots]
  apply aeval_eq_of_weightedSupport (B.degree i)
  intro a ha
  rcases a with (a | j) | j
  · simp [insertSubstitution]
  · have h : (I.left j).val < (I.right i).val := hbefore j i ha
    simp only [insertSubstitution, Sum.elim_inl, Sum.elim_inr, dite_eq_left h, aeval_X]
    rfl
  · have h : (I.right (earlierSlot i j)).val < (I.right i).val :=
      I.right_strictMono j.isLt
    simp only [insertSubstitution, Sum.elim_inr, PolynomialSlots.placementSubstitution,
      dite_eq_left h, aeval_X]
    rfl

end WeightedParameterSlots

namespace PolynomialSlots

variable {σ : Type*} {D E : ℕ} {w : Fin D → ℕ} {v : Fin E → ℕ}

noncomputable def insertLifts (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) : PolynomialSlots σ (D + E) (I.fill w v) where
  center k := Fin.addCases (A.placeCenter I.left k) (B.insertCenter I k) (I.perm k)
  degree k := by
    change Fin.addCases (A.placeCenter I.left k) (B.insertCenter I k) (I.perm k) ∈
      weightedSupportLE (patchVariableWeight (I.fill w v) k) (Fin.append w v (I.perm k))
    generalize I.perm k = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simpa only [Fin.addCases_left, Fin.append_left] using
        A.placeCenter_degree I.left (fun j => I.fill_left w v j) k i
    · simpa only [Fin.addCases_right, Fin.append_right] using B.insertCenter_degree I k i

theorem insertLifts_center_left (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (t : σ → ℝ) (x : Fin (D + E) → ℝ) (i : Fin D) :
    ((A.insertLifts B I).slots t).center x (I.left i) =
      (A.slots t).center (fun j => x (I.left j)) i := by
  change aeval _ (Fin.addCases _ _ (I.perm (I.left i))) = _
  rw [show I.perm (I.left i) = i.castAdd E from I.perm.apply_symm_apply _, Fin.addCases_left]
  exact A.placeCenter_eval I.left I.left_strictMono i t x

theorem insertLifts_center_right (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (t : σ → ℝ) (x : Fin (D + E) → ℝ) (i : Fin E) :
    ((A.insertLifts B I).slots t).center x (I.right i) =
      (B.slots (Sum.elim t (fun j => x (I.left j)))).center (fun j => x (I.right j)) i := by
  change aeval _ (Fin.addCases _ _ (I.perm (I.right i))) = _
  rw [show I.perm (I.right i) = i.natAdd D from I.perm.apply_symm_apply _, Fin.addCases_right]
  exact B.insertCenter_eval I hbefore i t x

theorem insertLifts_residual_left (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (t : σ → ℝ) (z : Fin (D + E) → ℤ) (i : Fin D) :
    ((A.insertLifts B I).slots t).residual z (I.left i) =
      (A.slots t).residual (fun j => z (I.left j)) i := by
  simp only [TriangularSlots.residual, insertLifts_center_left]

theorem insertLifts_residual_right (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (t : σ → ℝ) (z : Fin (D + E) → ℤ) (i : Fin E) :
    ((A.insertLifts B I).slots t).residual z (I.right i) =
      (B.slots (Sum.elim t (fun j => (z (I.left j) : ℝ)))).residual
        (fun j => z (I.right j)) i := by
  simp only [TriangularSlots.residual, insertLifts_center_right A B I hbefore]

end PolynomialSlots
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace WeightedParameterSlots

variable {σ τ : Type*} {p : σ → ℕ} {q : τ → ℕ} {d : ℕ} {w : Fin d → ℕ}

noncomputable def parameterSubstitution (f : σ → MvPolynomial τ ℝ) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => aeval (fun b => X (Sum.inl b)) (f a)) (fun j => X (Sum.inr j))

theorem parameterSubstitution_degree (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (i : Fin d) (a : σ ⊕ Fin i.val) :
    parameterSubstitution f i a ∈ weightedSupportLE (weightedPatchVariableWeight q w i)
      (weightedPatchVariableWeight p w i a) := by
  cases a with
  | inl a =>
    apply weightedSupportLE_aeval q (weightedPatchVariableWeight q w i)
    · intro b
      exact weightedSupportLE_X _ (Sum.inl b)
    · exact hf a
  | inr j => exact weightedSupportLE_X _ (Sum.inr j)

noncomputable def reparam (A : WeightedParameterSlots σ p d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) : WeightedParameterSlots τ q d w where
  center i := aeval (parameterSubstitution f i) (A.center i)
  degree i := weightedSupportLE_aeval _ _ _ (parameterSubstitution_degree f hf i) (A.degree i)

theorem reparam_slots (A : WeightedParameterSlots σ p d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (t : τ → ℝ) :
    (A.reparam f hf).slots t = A.slots (fun a => aeval t (f a)) := by
  apply TriangularSlots.ext
  intro x i
  simp only [slots, reparam, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a =>
    simp only [parameterSubstitution, Sum.elim_inl, MvPolynomial.comp_aeval_apply, aeval_X]
  | inr j => simp [parameterSubstitution]

end WeightedParameterSlots

namespace WeightedParameterPatch

variable {σ τ : Type*} {p : σ → ℕ} {q : τ → ℕ} {s d : ℕ}

noncomputable def reparam (A : WeightedParameterPatch σ p s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) : WeightedParameterPatch τ q s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.form.reparam f hf
  kernel := A.kernel

@[simp] theorem reparam_lip (A : WeightedParameterPatch σ p s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) :
    (A.reparam f hf).kernel.lip = A.kernel.lip := rfl

theorem reparam_value (A : WeightedParameterPatch σ p s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (t : τ → ℝ) :
    (A.reparam f hf).value t = A.value (fun a => aeval t (f a)) := by
  change ((A.form.reparam f hf).slots t).patchValue A.kernel = _
  rw [WeightedParameterSlots.reparam_slots]
  rfl

end WeightedParameterPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FlatPatchReset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

def constantSlots {d : ℕ} (x : Fin d → ℝ) : TriangularSlots d where
  center _ := x
  lower _ _ _ _ := rfl

namespace PatchKernel

variable {d : ℕ} (Φ : PatchKernel d)

noncomputable def periodicValue (x : Fin d → ℝ) : ℝ := (constantSlots x).patchValue Φ

theorem periodicValue_mem_Icc (x : Fin d → ℝ) : Φ.periodicValue x ∈ Set.Icc (0 : ℝ) 1 :=
  (constantSlots x).patchValue_mem_Icc Φ

theorem kernel_le_periodicValue (x : Fin d → ℝ) (b : Fin d → ℤ) :
    Φ.value (fun i => (b i : ℝ) - x i) ≤ Φ.periodicValue x := by
  by_cases hb : Φ.value (fun i => (b i : ℝ) - x i) = 0
  · rw [hb]
    exact (Φ.periodicValue_mem_Icc x).1
  · exact le_of_eq ((constantSlots x).patchValue_eq_of_nonzero Φ hb).symm

theorem periodicValue_sub_le (x y : Fin d → ℝ) :
    Φ.periodicValue x - Φ.periodicValue y ≤ Φ.lip * dist x y := by
  by_cases hx : ∃ b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - x i) ≠ 0
  · obtain ⟨b, hb⟩ := hx
    have heq := (constantSlots x).patchValue_eq_of_nonzero Φ hb
    have hle := Φ.kernel_le_periodicValue y b
    have hdist := Φ.lipschitz.dist_le_mul
      ((fun i => (b i : ℝ)) - x) ((fun i => (b i : ℝ)) - y)
    rw [dist_sub_left, Real.dist_eq] at hdist
    have habs := (le_abs_self
      (Φ.value (fun i => (b i : ℝ) - x i) - Φ.value (fun i => (b i : ℝ) - y i))).trans hdist
    change Φ.periodicValue x = Φ.value (fun i => (b i : ℝ) - x i) at heq
    linarith
  · have hz : Φ.periodicValue x = 0 := by
      apply (constantSlots x).patchValue_eq_zero Φ
      intro b
      exact not_ne_iff.mp (fun hb => hx ⟨b, hb⟩)
    have hy := (Φ.periodicValue_mem_Icc y).1
    have hnonneg : 0 ≤ (Φ.lip : ℝ) * dist x y := mul_nonneg Φ.lip.coe_nonneg dist_nonneg
    linarith

theorem periodicValue_lipschitz : LipschitzWith Φ.lip Φ.periodicValue := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have hxy := Φ.periodicValue_sub_le x y
  have hyx := Φ.periodicValue_sub_le y x
  rw [dist_comm y x] at hyx
  constructor <;> linarith

theorem periodicValue_integer_periodic (x : Fin d → ℝ) (m : Fin d → ℤ) :
    Φ.periodicValue (fun i => x i + m i) = Φ.periodicValue x := by
  change (∑' b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - (x i + m i))) =
    ∑' b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - x i)
  have heq := (Equiv.addRight m).tsum_eq
    (fun b : Fin d → ℤ => Φ.value (fun i => (b i : ℝ) - (x i + m i)))
  refine heq.symm.trans (tsum_congr fun b => ?_)
  congr 1
  funext i
  change ((b i + m i : ℤ) : ℝ) - (x i + m i) = (b i : ℝ) - x i
  push_cast
  ring

theorem affine_density_increment {N H : ℕ} (hH : 0 < H)
    (hsize : H ^ (2 * d + 1) ≤ N) (alpha beta : Fin d → ℝ) (f : ℕ → ℝ)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b σ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hsmall : 4 * (Φ.lip : ℝ) ≤ σ * H)
    (hscore : σ ≤ 𝔼 n : Fin N,
      (f n.val - b) * Φ.periodicValue (fun i => (n.val : ℝ) * alpha i + beta i)) :
    ∃ q a len : ℕ, 0 < q ∧ q ≤ H ^ (2 * d) ∧
      σ * H / 4 ≤ len ∧ len ≤ H ∧ (∀ j < len, a + q * j < N) ∧
      b < 𝔼 j : Fin len, f (a + q * j.val) := by
  simpa only [Fintype.card_fin] using affine_torus_density_increment hH
    (by simpa only [Fintype.card_fin] using hsize) alpha beta f
    Φ.periodicValue_lipschitz Φ.periodicValue_integer_periodic Φ.periodicValue_mem_Icc
    hf hb hσ hsmall hscore

end PatchKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedParameterPatchRankPadding
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def localTentKernel (d q : ℕ) (hq : 8 ≤ q) : PatchKernel d where
  value x := max 0 (1 - (q : ℝ) / 2 * dist x 0)
  nonneg x := le_max_left _ _
  le_one x := max_le zero_le_one (by
    have h : 0 ≤ (q : ℝ) / 2 * dist x 0 := by positivity
    linarith)
  support x hx i := by
    have hqR : (8 : ℝ) ≤ q := by exact_mod_cast hq
    have hsmall : (q : ℝ) / 2 * dist x 0 < 1 := by
      by_contra h
      exact hx (max_eq_left (by linarith))
    have hcoord : |x i| ≤ dist x 0 := by
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using dist_le_pi_dist x 0 i
    have hdist : 0 ≤ dist x 0 := dist_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hqR hdist]
  lip := (q : ℝ≥0) / 2
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |max 0 (1 - (q : ℝ) / 2 * dist x 0) - max 0 (1 - (q : ℝ) / 2 * dist y 0)| ≤
      (q : ℝ) / 2 * dist x y
    calc
      _ ≤ |(1 - (q : ℝ) / 2 * dist x 0) - (1 - (q : ℝ) / 2 * dist y 0)| := by
        rw [max_comm 0 _, max_comm 0 _]
        exact abs_max_sub_max_le_abs _ _ _
      _ = (q : ℝ) / 2 * |dist x 0 - dist y 0| := by
        rw [show (1 - (q : ℝ) / 2 * dist x 0) - (1 - (q : ℝ) / 2 * dist y 0) =
          -((q : ℝ) / 2) * (dist x 0 - dist y 0) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y 0) (by positivity)

theorem localTentKernel_ge_half {d q : ℕ} (hq : 8 ≤ q) (x : Fin d → ℝ)
    (hx : dist x 0 ≤ 1 / (q : ℝ)) : 1 / 2 ≤ (localTentKernel d q hq).value x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmul : (q : ℝ) * dist x 0 ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ hqR).mp hx
  exact (by linarith : (1 : ℝ) / 2 ≤ 1 - (q : ℝ) / 2 * dist x 0).trans (le_max_right _ _)

theorem localTentKernel_support {d q : ℕ} (hq : 8 ≤ q) (x : Fin d → ℝ)
    (hx : (localTentKernel d q hq).value x ≠ 0) : dist x 0 ≤ 2 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply (le_div_iff₀ hqR).mpr
  have hsmall : (q : ℝ) / 2 * dist x 0 < 1 := by
    by_contra h
    exact hx (max_eq_left (by linarith))
  nlinarith

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators NNReal

namespace WeightedParameterSlots

variable {σ : Type*} {p : σ → ℕ} {d n D E : ℕ}

theorem placementSubstitution_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (f : Fin d → Fin n) (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d)
    (a : σ ⊕ Fin i.val) :
    PolynomialSlots.placementSubstitution f k i a ∈
      weightedSupportLE (weightedPatchVariableWeight p v k) (weightedPatchVariableWeight p w i a) := by
  cases a with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    simp only [PolynomialSlots.placementSubstitution, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (weightedPatchVariableWeight (σ := σ) p v k)
        (Sum.inr (⟨(f (earlierSlot i j)).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (v (f (earlierSlot i j))) at hX
      rw [hweight] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem

noncomputable def placeCenter {w : Fin d → ℕ} (A : WeightedParameterSlots σ p d w)
    (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (PolynomialSlots.placementSubstitution f k i) (A.center i)

theorem placeCenter_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (A : WeightedParameterSlots σ p d w) (f : Fin d → Fin n)
    (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d) :
    A.placeCenter f k i ∈ weightedSupportLE (weightedPatchVariableWeight p v k) (w i) :=
  weightedSupportLE_aeval _ _ _ (placementSubstitution_degree f hweight k i) (A.degree i)

theorem placeCenter_eval {w : Fin d → ℕ} (A : WeightedParameterSlots σ p d w)
    (f : Fin d → Fin n) (hf : StrictMono f) (i : Fin d) (t : σ → ℝ) (x : Fin n → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (f i) j))) (A.placeCenter f (f i) i) =
      (A.slots t).center (fun j => x (f j)) i := by
  simp only [placeCenter, MvPolynomial.comp_aeval_apply, slots]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a => simp [PolynomialSlots.placementSubstitution]
  | inr j =>
    have h : (f (earlierSlot i j)).val < (f i).val :=
      hf (show earlierSlot i j < i from j.isLt)
    simp only [PolynomialSlots.placementSubstitution, Sum.elim_inr, dite_eq_left h, aeval_X]
    rfl

noncomputable def interleave {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : WeightedParameterSlots σ p D w) (B : WeightedParameterSlots σ p E v) (I : SlotInterleaving D E) :
    WeightedParameterSlots σ p (D + E) (I.fill w v) where
  center k := Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k)
  degree k := by
    change Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k) ∈
      weightedSupportLE (weightedPatchVariableWeight p (I.fill w v) k) (Fin.append w v (I.perm k))
    generalize I.perm k = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simpa only [Fin.addCases_left, Fin.append_left] using
        A.placeCenter_degree I.left (fun j => I.fill_left w v j) k i
    · simpa only [Fin.addCases_right, Fin.append_right] using
        B.placeCenter_degree I.right (fun j => I.fill_right w v j) k i

@[simp] theorem interleave_center_left {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : WeightedParameterSlots σ p D w) (B : WeightedParameterSlots σ p E v) (I : SlotInterleaving D E)
    (i : Fin D) : (A.interleave B I).center (I.left i) = A.placeCenter I.left (I.left i) i := by
  simp [interleave, SlotInterleaving.left]

@[simp] theorem interleave_center_right {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : WeightedParameterSlots σ p D w) (B : WeightedParameterSlots σ p E v) (I : SlotInterleaving D E)
    (i : Fin E) : (A.interleave B I).center (I.right i) = B.placeCenter I.right (I.right i) i := by
  simp [interleave, SlotInterleaving.right]

theorem interleave_slots {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : WeightedParameterSlots σ p D w) (B : WeightedParameterSlots σ p E v) (I : SlotInterleaving D E)
    (t : σ → ℝ) : (A.interleave B I).slots t = (A.slots t).interleave (B.slots t) I := by
  apply TriangularSlots.ext
  intro x k
  apply I.cases (p := fun k => ((A.interleave B I).slots t).center x k =
    ((A.slots t).interleave (B.slots t) I).center x k) _ _ k
  · intro i
    change aeval _ ((A.interleave B I).center (I.left i)) = _
    rw [interleave_center_left]
    simpa only [TriangularSlots.interleave, SlotInterleaving.fill_left] using
      A.placeCenter_eval I.left I.left_strictMono i t x
  · intro i
    change aeval _ ((A.interleave B I).center (I.right i)) = _
    rw [interleave_center_right]
    simpa only [TriangularSlots.interleave, SlotInterleaving.fill_right] using
      B.placeCenter_eval I.right I.right_strictMono i t x

end WeightedParameterSlots

namespace WeightedParameterPatch

variable {σ : Type*} {p : σ → ℕ} {s D E : ℕ}

noncomputable def product (A : WeightedParameterPatch σ p s D) (B : WeightedParameterPatch σ p s E) :
    WeightedParameterPatch σ p s (D + E) :=
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  { weight := I.fill A.weight B.weight
    weight_pos := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_pos i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_pos i)
    weight_le := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_le i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_le i)
    weight_mono := SlotInterleaving.sorted_weight_mono _ _ _ _
    form := A.form.interleave B.form I
    kernel := A.kernel.product B.kernel I }

@[simp] theorem product_lip (A : WeightedParameterPatch σ p s D) (B : WeightedParameterPatch σ p s E) :
    (A.product B).kernel.lip = A.kernel.lip + B.kernel.lip := rfl

@[simp] theorem product_value (A : WeightedParameterPatch σ p s D) (B : WeightedParameterPatch σ p s E)
    (t : σ → ℝ) : (A.product B).value t = A.value t * B.value t := by
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  change ((A.form.interleave B.form I).slots t).patchValue (A.kernel.product B.kernel I) = _
  rw [WeightedParameterSlots.interleave_slots, TriangularSlots.interleave_patchValue]
  rfl

def castRank {d e : ℕ} (P : WeightedParameterPatch σ p s d) (h : d = e) :
    WeightedParameterPatch σ p s e := h ▸ P

@[simp] theorem castRank_value {d e : ℕ} (P : WeightedParameterPatch σ p s d)
    (h : d = e) (t : σ → ℝ) : (P.castRank h).value t = P.value t := by
  subst e
  rfl

@[simp] theorem castRank_kernel_lip {d e : ℕ} (P : WeightedParameterPatch σ p s d)
    (h : d = e) : (P.castRank h).kernel.lip = P.kernel.lip := by
  subst e
  rfl

noncomputable def unitRank (σ : Type*) (p : σ → ℕ) (s d : ℕ) (hs : 1 ≤ s) :
    WeightedParameterPatch σ p s d where
  weight := fun _ => 1
  weight_pos := fun _ => le_rfl
  weight_le := fun _ => hs
  weight_mono := fun _ _ _ => le_rfl
  form := { center := fun _ => 0, degree := fun _ => Submodule.zero_mem _ }
  kernel := localTentKernel d 8 le_rfl

@[simp] theorem unitRank_value {σ : Type*} {p : σ → ℕ} {s d : ℕ} (hs : 1 ≤ s) (t : σ → ℝ) :
    (unitRank σ p s d hs).value t = 1 := by
  change ((unitRank σ p s d hs).form.slots t).patchValue (localTentKernel d 8 le_rfl) = 1
  have hres : ((unitRank σ p s d hs).form.slots t).residual 0 = 0 := by
    ext i
    simp [unitRank, WeightedParameterSlots.slots, TriangularSlots.residual]
  rw [TriangularSlots.patchValue_eq_at_residual (b := 0)]
  · rw [hres]
    norm_num [localTentKernel]
  · intro i
    rw [hres]
    norm_num

@[simp] theorem unitRank_lip {σ : Type*} {p : σ → ℕ} {s d : ℕ} (hs : 1 ≤ s) :
    (unitRank σ p s d hs).kernel.lip = 4 := by
  norm_num [unitRank, localTentKernel]

noncomputable def padRank {σ : Type*} {p : σ → ℕ} {s d D : ℕ}
    (P : WeightedParameterPatch σ p s d) (hs : 1 ≤ s) (hd : d ≤ D) :
    WeightedParameterPatch σ p s D :=
  (P.product (unitRank σ p s (D-d) hs)).castRank (Nat.add_sub_of_le hd)

@[simp] theorem padRank_value {σ : Type*} {p : σ → ℕ} {s d D : ℕ}
    (P : WeightedParameterPatch σ p s d) (hs : 1 ≤ s) (hd : d ≤ D) (t : σ → ℝ) :
    (P.padRank hs hd).value t = P.value t := by
  simp only [padRank, castRank_value, product_value, unitRank_value, mul_one]

@[simp] theorem padRank_lip {σ : Type*} {p : σ → ℕ} {s d D : ℕ}
    (P : WeightedParameterPatch σ p s d) (hs : 1 ≤ s) (hd : d ≤ D) :
    (P.padRank hs hd).kernel.lip = P.kernel.lip + 4 := by
  simp only [padRank, castRank_kernel_lip, product_lip, unitRank_lip]

theorem padRank_score {σ Ω : Type*} {p : σ → ℕ} [Fintype Ω] {s d D : ℕ}
    (P : WeightedParameterPatch σ p s d) (hs : 1 ≤ s) (hd : d ≤ D)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (a : ℝ) :
    (𝔼 x, (f x - a) * (P.padRank hs hd).value (t x)) =
      𝔼 x, (f x - a) * P.value (t x) := by
  simp only [padRank_value]

noncomputable def padRankFamily {σ H : Type*} {p : σ → ℕ} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, WeightedParameterPatch σ p s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) : H → WeightedParameterPatch σ p s D :=
  fun h => (P h).padRank hs (hd h)

@[simp] theorem padRankFamily_value {σ H : Type*} {p : σ → ℕ} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, WeightedParameterPatch σ p s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) (h : H) (t : σ → ℝ) :
    (padRankFamily d P hs hd h).value t = (P h).value t :=
  padRank_value _ _ _ _

theorem padRankFamily_lip_bound {σ H : Type*} {p : σ → ℕ} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, WeightedParameterPatch σ p s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) {L : ℝ≥0}
    (hL : ∀ h, (P h).kernel.lip ≤ L) (h : H) :
    (padRankFamily d P hs hd h).kernel.lip ≤ L + 4 := by
  exact (padRank_lip (P h) hs (hd h)).le.trans (add_le_add (hL h) le_rfl)

end WeightedParameterPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PeriodicKernelPartition
noncomputable section
namespace OAI

section

namespace Erdos3.PatchKernel

open scoped NNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ := ∑ i, Φ.periodicValue (x - c i)

theorem translateSum_nonneg (Φ : PatchKernel d) (c : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ Φ.translateSum c x := Finset.sum_nonneg (fun i _ => (Φ.periodicValue_mem_Icc (x - c i)).1)

theorem periodicValue_le_translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (i : ι) (x : Fin d → ℝ) : Φ.periodicValue (x - c i) ≤ Φ.translateSum c x := by
  exact Finset.single_le_sum (f := fun j => Φ.periodicValue (x - c j))
    (fun j _ => (Φ.periodicValue_mem_Icc (x - c j)).1) (Finset.mem_univ i)

theorem abs_translateSum_sub_le (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |Φ.translateSum c x - Φ.translateSum c y| ≤ Fintype.card ι * Φ.lip * dist x y := by
  unfold translateSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Φ.periodicValue (x - c i) - Φ.periodicValue (y - c i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (Φ.lip : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.dist_eq, dist_sub_right] using Φ.periodicValue_lipschitz.dist_le_mul
        (x - c i) (y - c i)
    _ = _ := by simp [mul_assoc]

theorem translateSum_integer_periodic (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x : Fin d → ℝ) (m : Fin d → ℤ) :
    Φ.translateSum c (fun j => x j + m j) = Φ.translateSum c x := by
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun j => x j + (m j : ℝ)) - c i = fun j => (x - c i) j + m j := by
    funext j
    simp only [Pi.sub_apply]
    ring
  rw [heq, Φ.periodicValue_integer_periodic]

theorem kernel_le_translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (i : ι) (x : Fin d → ℝ) : Φ.value x ≤ Φ.translateSum c (c i - x) := by
  have hk := Φ.kernel_le_periodicValue (-x) 0
  have hs := Φ.periodicValue_le_translateSum c i (c i - x)
  have heq : c i - x - c i = -x := by abel
  rw [heq] at hs
  simpa only [Pi.zero_apply, Int.cast_zero, Pi.neg_apply, zero_sub, neg_neg] using hk.trans hs

noncomputable def normalizedTranslate (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x) (i : ι) :
    PatchKernel d where
  value x := Φ.value x / Φ.translateSum c (c i - x)
  nonneg x := div_nonneg (Φ.nonneg x) (Φ.translateSum_nonneg c _)
  le_one x := by
    apply (div_le_one ((show (0 : ℝ) < δ from hδ).trans_le (hcover (c i - x)))).mpr
    exact Φ.kernel_le_translateSum c i x
  support x hx := Φ.support x (fun h => hx (by simp only [h, zero_div]))
  lip := Φ.lip / δ + Fintype.card ι * Φ.lip / (δ * δ)
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hnum := Φ.lipschitz.dist_le_mul x y
    have hden := Φ.abs_translateSum_sub_le c (c i - x) (c i - y)
    rw [dist_sub_left] at hden
    have h := abs_div_sub_div_bound (show (0 : ℝ) < δ from hδ) (hcover _) (hcover _)
      (mul_nonneg Φ.lip.coe_nonneg dist_nonneg) zero_le_one
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) * Φ.lip * dist x y)
      hnum (by rw [abs_of_nonneg (Φ.nonneg _)]; exact Φ.le_one _) hden
    apply h.trans_eq
    push_cast
    ring

theorem normalizedTranslate_periodicValue (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x)
    (i : ι) (x : Fin d → ℝ) :
    (Φ.normalizedTranslate c δ hδ hcover i).periodicValue (x - c i) =
      Φ.periodicValue (x - c i) / Φ.translateSum c x := by
  have hden (b : Fin d → ℤ) :
      Φ.translateSum c (c i - fun j => (b j : ℝ) - (x - c i) j) = Φ.translateSum c x := by
    have heq : c i - (fun j => (b j : ℝ) - (x - c i) j) = fun j => x j + ((-b j : ℤ) : ℝ) := by
      funext j
      simp only [Pi.sub_apply, Int.cast_neg]
      ring
    rw [heq, Φ.translateSum_integer_periodic]
  change (∑' b : Fin d → ℤ, Φ.value (fun j => (b j : ℝ) - (x - c i) j) /
    Φ.translateSum c (c i - fun j => (b j : ℝ) - (x - c i) j)) = _
  simp only [hden]
  exact tsum_div_const

theorem sum_normalizedTranslate_periodicValue (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x)
    (x : Fin d → ℝ) :
    (∑ i, (Φ.normalizedTranslate c δ hδ hcover i).periodicValue (x - c i)) = 1 := by
  simp only [normalizedTranslate_periodicValue, ← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le hδ (hcover x)))

end Erdos3.PatchKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.TorusCellBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def torusGridCenter {d : ℕ} (q : ℕ) (a : Fin d → Fin q) : Fin d → ℝ :=
  fun i => (a i).val / (q : ℝ)

theorem fractionalPartBin_center_error {q : ℕ} (hq : 0 < q) (x : ℝ) :
    |((fractionalPartBin q hq x).val : ℝ) / q - Int.fract x| ≤ 1 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((fractionalPartBin q hq x).val : ℝ) ≤ (q : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg x))
  have hhi : (q : ℝ) * Int.fract x < ((fractionalPartBin q hq x).val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : ((fractionalPartBin q hq x).val : ℝ) / q ≤ Int.fract x :=
    (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hlo)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  apply (le_div_iff₀ hqR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
  nlinarith

theorem torusGrid_coordinate_cover {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    ∃ (a : Fin d → Fin q) (b : Fin d → ℤ),
      ∀ i, |(b i : ℝ) - (x - torusGridCenter q a) i| ≤ 1 / (q : ℝ) := by
  let a := fun i => fractionalPartBin q hq (x i)
  let b := fun i => Int.floor (x i)
  refine ⟨a, b, ?_⟩
  intro i
  have heq : (b i : ℝ) - (x - torusGridCenter q a) i =
      ((fractionalPartBin q hq (x i)).val : ℝ) / q - Int.fract (x i) := by
    simp only [b, a, Pi.sub_apply, torusGridCenter, Int.fract]
    ring
  rw [heq]
  exact fractionalPartBin_center_error hq (x i)

theorem torusGrid_cover {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    ∃ (a : Fin d → Fin q) (b : Fin d → ℤ),
      dist (fun i => (b i : ℝ) - (x - torusGridCenter q a) i) 0 ≤ 1 / (q : ℝ) := by
  obtain ⟨a, b, hab⟩ := torusGrid_coordinate_cover hq x
  refine ⟨a, b, (dist_pi_le_iff (by positivity)).mpr ?_⟩
  intro i
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using hab i

end Erdos3

end

section

namespace Erdos3

open CircleFourier

theorem circle_grid_cover {q : ℕ} (hq : 0 < q) (x : UnitAddCircle) :
    ∃ a : Fin q, dist x (((a.val : ℝ) / q : ℝ) : UnitAddCircle) ≤ 1 / (q : ℝ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  refine ⟨fractionalPartBin q hq r, ?_⟩
  calc
    _ = ‖((Int.fract r - (fractionalPartBin q hq r).val / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
      rw [dist_eq_norm, AddCircle.coe_sub, AddCircle.coe_fract]
      rfl
    _ ≤ |Int.fract r - (fractionalPartBin q hq r).val / (q : ℝ)| := by
      exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ 1 / (q : ℝ) := by
      simpa only [abs_sub_comm] using fractionalPartBin_center_error hq r

noncomputable def ambientTorusGrid {J : Type*} (q : ℕ) (a : J → Fin q) : J → UnitAddCircle :=
  fun j => (((a j).val : ℝ) / q : ℝ)

theorem ambientTorusGrid_cover {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) : ∃ a : J → Fin q, dist x (ambientTorusGrid q a) ≤ 1 / (q : ℝ) := by
  choose a ha using fun j => circle_grid_cover hq (x j)
  exact ⟨a, (dist_pi_le_iff (by positivity)).mpr ha⟩

theorem ambientTorus_image_cover {G J : Type*} [Nonempty G] [Fintype J]
    (f : G → J → UnitAddCircle) {q : ℕ} (hq : 0 < q) :
    ∃ a : (J → Fin q) → G, ∀ x, ∃ i, dist (f x) (f (a i)) ≤ 2 / (q : ℝ) := by
  obtain ⟨a, ha⟩ := finite_cover_inside_image f (ambientTorusGrid q)
    (fun x => ambientTorusGrid_cover hq (f x))
  refine ⟨a, fun x => ?_⟩
  simpa only [mul_one_div] using ha x

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped NNReal

noncomputable def ambientTorusTent {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) : ℝ :=
  max 0 (1 - (q : ℝ) / 4 * ‖x‖)

theorem ambientTorusTent_range {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) :
    0 ≤ ambientTorusTent q x ∧ ambientTorusTent q x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h : 0 ≤ (q : ℝ) / 4 * ‖x‖ := by positivity
  linarith

theorem ambientTorusTent_ge_half {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : ‖x‖ ≤ 2 / (q : ℝ)) : 1 / 2 ≤ ambientTorusTent q x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (le_div_iff₀ hq').mp hx
  apply le_trans _ (le_max_right _ _)
  nlinarith

theorem ambientTorusTent_support {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : ambientTorusTent q x ≠ 0) : ‖x‖ < 4 / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < 1 - (q : ℝ) / 4 * ‖x‖ := by
    by_contra h
    exact hx (max_eq_left (by linarith))
  apply (lt_div_iff₀ hq').mpr
  nlinarith

theorem ambientTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ) :
    LipschitzWith ((q : ℝ≥0) / 4) (ambientTorusTent (J := J) q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max 0 (1 - (q : ℝ) / 4 * ‖x‖) - max 0 (1 - (q : ℝ) / 4 * ‖y‖)| ≤ _
  calc
    _ ≤ |(1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖)| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ _
    _ = (q : ℝ) / 4 * |‖x‖ - ‖y‖| := by
      rw [show (1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖) =
        -((q : ℝ) / 4) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 4)]
    _ ≤ _ := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, dist_eq_norm] using
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity : 0 ≤ (q : ℝ) / 4)

end Erdos3

end

section

namespace Erdos3

theorem residue_quotient_double_bound {N q : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    N ≤ 2 * q * (N / q) := by
  have hpos : 1 ≤ N / q := Nat.le_div_iff_mul_le hq |>.mpr (by simpa using hN)
  have hlt := Nat.lt_mul_div_succ N hq
  nlinarith

theorem exists_residue_circle_neighborhood_embedding {N q : ℕ} [NeZero N]
    (hq : 0 < q) (hN : q ≤ N) (c : UnitAddCircle) :
    ∃ e : Fin (N / q) ↪ ZMod N,
      ∀ a, dist (ZMod.toAddCircle (e a)) c ≤ 2 / (q : ℝ) := by
  obtain ⟨b, hb⟩ := circle_grid_cover (NeZero.pos N) c
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : N / q ≤ N := Nat.div_le_self N q
  let e : Fin (N / q) ↪ ZMod N :=
    ⟨fun a => (b.val : ZMod N) + a.val, by
      intro a a' h
      have hh : (a.val : ZMod N) = a'.val := add_left_cancel h
      have ha : a.val < N := a.isLt.trans_le hdiv
      have ha' : a'.val < N := a'.isLt.trans_le hdiv
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt ha'] at hv
      exact Fin.ext hv⟩
  refine ⟨e, fun a => ?_⟩
  have haq : (a.val : ℝ) * q ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right q a.isLt.le).trans (Nat.div_mul_le_self N q)
  have ha : (a.val : ℝ) / N ≤ 1 / q := by
    apply (div_le_div_iff₀ hNR hqR).mpr
    simpa only [one_mul] using haq
  have hd : dist (ZMod.toAddCircle (e a)) (ZMod.toAddCircle (b.val : ZMod N)) ≤
      (a.val : ℝ) / N := by
    change dist (ZMod.toAddCircle ((b.val : ZMod N) + (a.val : ZMod N))) _ ≤ _
    rw [map_add, dist_eq_norm, add_sub_cancel_left, ZMod.toAddCircle_natCast]
    calc
      _ ≤ ‖(a.val : ℝ) / N‖ := QuotientAddGroup.norm_mk_le_norm
      _ = _ := Real.norm_of_nonneg (by positivity)
  have hb' : dist (ZMod.toAddCircle (b.val : ZMod N)) c ≤ 1 / (N : ℝ) := by
    simpa only [ZMod.toAddCircle_natCast, dist_comm] using hb
  have hi : 1 / (N : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqR hqN
  exact (dist_triangle _ _ _).trans ((add_le_add (hd.trans ha) (hb'.trans hi)).trans
    (by ring_nf; exact le_rfl))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def centeredTorusTent {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : ℝ := ambientTorusTent q (x - c)

theorem centeredTorusTent_range {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : 0 ≤ centeredTorusTent q c x ∧ centeredTorusTent q c x ≤ 1 :=
  ambientTorusTent_range q (x - c)

theorem centeredTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ)
    (c : J → UnitAddCircle) : LipschitzWith ((q : ℝ≥0) / 4) (centeredTorusTent q c) := by
  unfold centeredTorusTent
  simpa only [mul_one, Function.comp_def, sub_eq_add_neg] using
    (ambientTorusTent_lipschitz (J := J) q).comp (isometry_add_right (-c)).lipschitzWith

theorem centeredTorusTent_coordinate_support {J : Type*} [Fintype J] {q : ℕ}
    (hq : 0 < q) (c x : J → UnitAddCircle) (h : centeredTorusTent q c x ≠ 0) (j : J) :
    dist (x j) (c j) < 4 / (q : ℝ) := by
  have hnorm := ambientTorusTent_support hq (x - c) h
  calc
    dist (x j) (c j) = ‖(x - c) j‖ := dist_eq_norm _ _
    _ ≤ ‖x - c‖ := norm_le_pi_norm (x - c) j
    _ < _ := hnorm

theorem centeredTorusTent_residue_mean {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {q : ℕ} (hq : 0 < q) (hN : ∀ j, q ≤ N j)
    (c : J → UnitAddCircle) :
    1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤
      𝔼 u : (j : J) → ZMod (N j), centeredTorusTent q c (fun j => ZMod.toAddCircle (u j)) := by
  classical
  choose e he using fun j => exists_residue_circle_neighborhood_embedding hq (hN j) (c j)
  let E : ((j : J) → Fin (N j / q)) → ((j : J) → ZMod (N j)) := fun a j => e j (a j)
  have hinj : Function.Injective E := by
    intro a b h
    funext j
    exact (e j).injective (congrFun h j)
  let W : ((j : J) → ZMod (N j)) → ℝ :=
    fun u => centeredTorusTent q c (fun j => ZMod.toAddCircle (u j))
  have hhalf (a : (j : J) → Fin (N j / q)) : 1 / 2 ≤ W (E a) := by
    apply ambientTorusTent_ge_half hq
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa only [Pi.sub_apply, ← dist_eq_norm] using he j (a j)
  have hsum : (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) / 2 ≤ ∑ u, W u := by
    have h := Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ)
      (f := fun _ : (j : J) → Fin (N j / q) => (1 / 2 : ℝ)) (g := W)
      E hinj.injOn (Finset.subset_univ _) (fun a _ => hhalf a)
      (fun u _ _ => (centeredTorusTent_range q c _).1)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using h
  have hcard : (Fintype.card ((j : J) → ZMod (N j)) : ℝ) ≤
      (2 * (q : ℝ)) ^ Fintype.card J * (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, Nat.cast_prod]
    calc
      (∏ j, (N j : ℝ)) ≤ ∏ j, 2 * (q : ℝ) * (N j / q : ℕ) := by
        apply Finset.prod_le_prod₀
        · intro j _; positivity
        · intro j _; exact_mod_cast residue_quotient_double_bound hq (hN j)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hd : (0 : ℝ) < Fintype.card ((j : J) → ZMod (N j)) := by
    exact_mod_cast Fintype.card_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fintype.expect_eq_sum_div_card]
  change 1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤ (∑ u, W u) / _
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (Fintype.card ((j : J) → ZMod (N j)) : ℝ) /
        (2 * (2 * (q : ℝ)) ^ Fintype.card J) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (2 * (q : ℝ)) ^ Fintype.card J)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 2 * (2 * (q : ℝ)) ^ Fintype.card J)]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem localTent_translateSum_ge_half (d q : ℕ) (hq : 8 ≤ q) (x : Fin d → ℝ) :
    1 / 2 ≤ (localTentKernel d q hq).translateSum (torusGridCenter q) x := by
  obtain ⟨a, b, hab⟩ := torusGrid_cover (show 0 < q by omega) x
  exact (localTentKernel_ge_half hq _ hab).trans
    (((localTentKernel d q hq).kernel_le_periodicValue (x - torusGridCenter q a) b).trans
      ((localTentKernel d q hq).periodicValue_le_translateSum (torusGridCenter q) a x))

noncomputable def torusGridKernel (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) : PatchKernel d :=
  (localTentKernel d q hq).normalizedTranslate (torusGridCenter q) (1 / 2) (by norm_num)
    (fun x => by simpa using localTent_translateSum_ge_half d q hq x) a

theorem torusGridKernel_lip (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) :
    (torusGridKernel d q hq a).lip = (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) := by
  norm_num [torusGridKernel, PatchKernel.normalizedTranslate, localTentKernel]
  ring

theorem torusGridKernel_support (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q)
    (x : Fin d → ℝ) (hx : (torusGridKernel d q hq a).value x ≠ 0) :
    dist x 0 ≤ 2 / (q : ℝ) := by
  apply localTentKernel_support hq
  intro h
  apply hx
  change (localTentKernel d q hq).value x / _ = 0
  rw [h, zero_div]

theorem sum_torusGridKernel_periodicValue (d q : ℕ) (hq : 8 ≤ q) (x : Fin d → ℝ) :
    (∑ a : Fin d → Fin q, (torusGridKernel d q hq a).periodicValue (x - torusGridCenter q a)) = 1 :=
  (localTentKernel d q hq).sum_normalizedTranslate_periodicValue (torusGridCenter q)
    (1 / 2) (by norm_num) (fun x => by simpa using localTent_translateSum_ge_half d q hq x) x

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators NNReal

namespace PolynomialPatch

theorem ofCoordinates_value {σ : Type*} {s d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) (Φ : PatchKernel d)
    (t : σ → ℝ) :
    (ofCoordinates w hw hws hmono P hP Φ).value t = Φ.periodicValue (fun i => aeval t (P i)) := by
  change ((ofCoordinates w hw hws hmono P hP Φ).form.slots t).patchValue Φ =
    (constantSlots (fun i => aeval t (P i))).patchValue Φ
  apply congrArg (fun A : TriangularSlots d => A.patchValue Φ)
  apply TriangularSlots.ext
  intro x i
  exact PolynomialSlots.ofCoordinates_center P hP t x i

end PolynomialPatch

variable {σ : Type*} {s d : ℕ}

noncomputable def polynomialTorusCell (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) : PolynomialPatch σ s d :=
  PolynomialPatch.ofCoordinates w hw hws hmono (fun i => P i - C (torusGridCenter q a i))
    (fun i => (weightedSupportLE _ _).sub_mem (hP i) (weightedSupportLE_C _ _ _))
    (torusGridKernel d q hq a)

theorem polynomialTorusCell_value (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) (t : σ → ℝ) :
    (polynomialTorusCell w hw hws hmono P hP q hq a).value t =
      (torusGridKernel d q hq a).periodicValue ((fun i => aeval t (P i)) - torusGridCenter q a) := by
  rw [polynomialTorusCell, PolynomialPatch.ofCoordinates_value]
  congr 1
  funext i
  simp

theorem polynomialTorusCell_lip (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) :
    (polynomialTorusCell w hw hws hmono P hP q hq a).kernel.lip =
      (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) := torusGridKernel_lip d q hq a

theorem sum_polynomialTorusCell_value (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (t : σ → ℝ) :
    (∑ a : Fin d → Fin q, (polynomialTorusCell w hw hws hmono P hP q hq a).value t) = 1 := by
  simp only [polynomialTorusCell_value]
  exact sum_torusGridKernel_periodicValue d q hq _

theorem exists_polynomialTorusCell_score {Ω : Type*} [Fintype Ω]
    (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i) (hws : ∀ i, w i ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hS : S ≤ 𝔼 x, score x) :
    ∃ a : Fin d → Fin q,
      S / (q : ℝ) ^ d ≤ 𝔼 x, score x * (polynomialTorusCell w hw hws hmono P hP q hq a).value (t x) := by
  let : NeZero q := ⟨by omega⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    exists_weighted_partition_score score
      (fun a x => (polynomialTorusCell w hw hws hmono P hP q hq a).value (t x))
      (fun x => sum_polynomialTorusCell_value w hw hws hmono P hP q hq (t x)) hS

end Erdos3

end

section

namespace Erdos3

theorem exists_torusCell_lift_offset {Ω : Type*} {d m q : ℕ}
    (hq : 8 ≤ q) (S : Set Ω) (M : Fin m → Fin d → ℤ) (a : Fin d → Fin q)
    (x : Ω → Fin d → ℝ) (k : Ω → Fin d → ℤ) (β : Ω → Fin m → ℤ) {K : ℝ}
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hmesh : 16 * K ≤ (q : ℝ))
    (hcell : ∀ u ∈ S, (torusGridKernel d q hq a).value
      (fun j => (k u j : ℝ) - (x u - torusGridCenter q a) j) ≠ 0)
    (hβ : ∀ u ∈ S, ∀ i, |(∑ j, (M i j : ℝ) * x u j) - β u i| ≤ 1 / 4) :
    ∃ c : Fin m → ℤ, ∀ u ∈ S, β u = fun i => c i + ∑ j, M i j * k u j := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply exists_integer_lift_offset S M (torusGridCenter q a) x k β hM
    (r := 2 / (q : ℝ)) (by positivity) _ _ hβ
  · have hsmall : 4 * K / (q : ℝ) ≤ 1 / 4 :=
      (div_le_iff₀ hqR).mpr (by linarith)
    calc
      2 * K * (2 / (q : ℝ)) + 1 / 2 = 4 * K / (q : ℝ) + 1 / 2 := by ring
      _ < 1 := by linarith
  · intro u hu j
    have h := torusGridKernel_support d q hq a _ (hcell u hu)
    have hc := (dist_le_pi_dist (fun j => (k u j : ℝ) - (x u - torusGridCenter q a) j) 0 j).trans h
    simp only [Real.dist_eq, Pi.zero_apply, sub_zero, Pi.sub_apply] at hc
    have heq : x u j - (k u j : ℝ) - torusGridCenter q a j =
        -((k u j : ℝ) - (x u j - torusGridCenter q a j)) := by ring
    simpa only [heq, abs_neg] using hc

end Erdos3

end

section

namespace Erdos3

namespace PatchKernel

variable {d : ℕ}

noncomputable def integerLift (Φ : PatchKernel d) (x : Fin d → ℝ) : Fin d → ℤ := by
  classical
  exact if h : ∃ b : Fin d → ℤ, Φ.value (fun j => (b j : ℝ) - x j) ≠ 0 then h.choose else 0

theorem periodicValue_eq_integerLift (Φ : PatchKernel d) (x : Fin d → ℝ) :
    Φ.periodicValue x = Φ.value (fun j => (Φ.integerLift x j : ℝ) - x j) := by
  classical
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (fun j => (b j : ℝ) - x j) ≠ 0
  · simp only [integerLift, dite_eq_left h]
    exact (constantSlots x).patchValue_eq_of_nonzero Φ h.choose_spec
  · have hz : ∀ b : Fin d → ℤ, Φ.value (fun j => (b j : ℝ) - x j) = 0 := by simpa using h
    have hp : Φ.periodicValue x = 0 := (constantSlots x).patchValue_eq_zero Φ hz
    simpa only [integerLift, dite_eq_right h, hz] using hp

theorem integerLift_contributes (Φ : PatchKernel d) (x : Fin d → ℝ)
    (hx : Φ.periodicValue x ≠ 0) : Φ.value (fun j => (Φ.integerLift x j : ℝ) - x j) ≠ 0 := by
  rwa [← Φ.periodicValue_eq_integerLift x]

end PatchKernel

theorem exists_torusCell_affine_recovery {Ω : Type*} {d m q : ℕ}
    (hq : 8 ≤ q) (S : Set Ω) (M : Fin m → Fin d → ℤ) (a : Fin d → Fin q)
    (x : Ω → Fin d → ℝ) (β : Ω → Fin m → ℤ) {K : ℝ}
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hmesh : 16 * K ≤ (q : ℝ))
    (hactive : ∀ u ∈ S, (torusGridKernel d q hq a).periodicValue (x u - torusGridCenter q a) ≠ 0)
    (hβ : ∀ u ∈ S, ∀ i, |(∑ j, (M i j : ℝ) * x u j) - β u i| ≤ 1 / 4) :
    ∃ c : Fin m → ℤ, ∀ u ∈ S, β u = fun i => c i + ∑ j, M i j *
      (torusGridKernel d q hq a).integerLift (x u - torusGridCenter q a) j := by
  apply exists_torusCell_lift_offset hq S M a x
    (fun u => (torusGridKernel d q hq a).integerLift (x u - torusGridCenter q a)) β hM hmesh
  · intro u hu
    exact (torusGridKernel d q hq a).integerLift_contributes _ (hactive u hu)
  · exact hβ

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem torusGrid_log_card (d q : ℕ) :
    Real.log (Fintype.card (Fin d → Fin q) : ℝ) = (d : ℝ) * Real.log q := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem torusGridKernel_lip_add_one_le (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) :
    ((torusGridKernel d q hq a).lip : ℝ) + 1 ≤ 4 * (q : ℝ) ^ (d + 1) := by
  rw [torusGridKernel_lip]
  push_cast
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ d := one_le_pow₀ hq1
  have hmul : (q : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ d := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr hpow)]
  rw [pow_succ]
  nlinarith

theorem torusGridKernel_log_lip (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) :
    Real.log (((torusGridKernel d q hq a).lip : ℝ) + 1) ≤
      Real.log 4 + ((d : ℝ) + 1) * Real.log q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h := Real.log_le_log (by positivity)
    (torusGridKernel_lip_add_one_le d q hq a)
  simpa only [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hq0),
    Real.log_pow, Nat.cast_add, Nat.cast_one] using h

theorem exists_torus_lift_mesh {K : ℝ} (hK : 0 ≤ K) :
    ∃ q : ℕ, 8 ≤ q ∧ 16 * K ≤ (q : ℝ) ∧ (q : ℝ) ≤ 17 * (K + 1) := by
  let q := ⌈16 * (K + 1)⌉₊
  have hlo : 16 * (K + 1) ≤ (q : ℝ) := Nat.le_ceil _
  have hhi : (q : ℝ) < 16 * (K + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨q, ?_, by linarith, by linarith⟩
  have hq : (8 : ℝ) ≤ q := by linarith
  exact_mod_cast hq

theorem exists_polynomialTorusCell_exp_score {σ Ω : Type*} [Fintype Ω] {s d : ℕ}
    (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i) (hws : ∀ i, w i ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (q : ℕ) (hq : 8 ≤ q) (t : Ω → σ → ℝ) (score : Ω → ℝ) (p : ℝ)
    (hscore : Real.exp (-p) ≤ 𝔼 x, score x) :
    ∃ a : Fin d → Fin q,
      Real.exp (-(p + (d : ℝ) * Real.log q)) ≤
        𝔼 x, score x * (polynomialTorusCell w hw hws hmono P hP q hq a).value (t x) := by
  obtain ⟨a, ha⟩ := exists_polynomialTorusCell_score w hw hws hmono P hP q hq t score hscore
  refine ⟨a, ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [show -(p + (d : ℝ) * Real.log q) = -p - (d : ℝ) * Real.log q by ring,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_log hq0]
  exact ha

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuotientSubgroupCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_mem_map_subgroup_iff (I : LieIdeal ℚ L) (U : LieSubalgebra ℚ L)
    (g : NilpotentLieBCHGroup L s hnil) :
    quotientHom I g ∈ (subgroup (hnil := hnil) U).map (quotientHom (hnil := hnil) I) ↔
      g.coord ∈ U.toSubmodule ⊔ I.toSubmodule := by
  constructor
  · intro hg
    obtain ⟨u, hu, heq⟩ := Subgroup.mem_map.mp hg
    have hdiff : g.coord - u.coord ∈ I := by
      apply (lieQuotientMap_eq_zero I _).mp
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg coord heq).symm
    apply Submodule.mem_sup.mpr
    exact ⟨u.coord, hu, g.coord - u.coord, hdiff, by abel⟩
  · intro hg
    obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hg
    apply Subgroup.mem_map.mpr
    refine ⟨⟨u⟩, hu, ?_⟩
    apply ext
    change lieQuotientMap I u = lieQuotientMap I g.coord
    rw [← heq, map_add, (lieQuotientMap_eq_zero I v).mpr hv, add_zero]

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MonotoneWeightLayer
noncomputable section
namespace OAI

section

namespace Erdos3

theorem monotone_weight_layer {d h : ℕ} (w : Fin d → ℕ)
    (hmono : Monotone w) (hmin : ∀ i, h ≤ w i) :
    ∃ D ≤ d, (∀ i : Fin d, i.val < D → w i = h) ∧
      ∀ i : Fin d, D ≤ i.val → h + 1 ≤ w i := by
  classical
  let test := fun n : ℕ => d ≤ n ∨ ∃ hn : n < d, h < w ⟨n, hn⟩
  have hex : ∃ n, test n := ⟨d, Or.inl le_rfl⟩
  let D := Nat.find hex
  have hD : D ≤ d := Nat.find_le (Or.inl le_rfl : test d)
  refine ⟨D, hD, ?_, ?_⟩
  · intro i hi
    have hn := Nat.find_min hex hi
    have hle : w i ≤ h := by
      by_contra hnle
      exact hn (Or.inr ⟨i.isLt, lt_of_not_ge hnle⟩)
    exact le_antisymm hle (hmin i)
  · intro i hi
    have hs : test D := Nat.find_spec hex
    rcases hs with hs | ⟨hDd, hs⟩
    · omega
    · have hwi := hmono (show (⟨D, hDd⟩ : Fin d) ≤ i from hi)
      omega

end Erdos3

end

end OAI
end

