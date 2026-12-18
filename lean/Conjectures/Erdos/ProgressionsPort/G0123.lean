import Conjectures.Erdos.ProgressionsPort.G0121

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.MixedPrimitiveGowers
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_mixed_sum_pair_factors (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      {N : ℕ} [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (i : Fin W.outputDim) (A : Fin (n + 2) → (Fin (n + 2) → ZMod N) → ℂ),
      (∀ j x, ‖A j x‖ ≤ 1) → (∀ j, MissesBoxCoordinate (A j) j) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      Real.exp (-p) ≤ ‖𝔼 u : Fin n → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
        f (m + h + ∑ j, u j) * star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
          ∏ j, A j (Fin.cons h (Fin.cons m u))‖ →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ (j k : Fin W.outputDim)
        (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
          Finset.univ (fun x : Fin (n + 2) → ZMod N => fun l => ((x l).val : ℤ))
          (fun x => W.mixedAntisymmetric j k (fun l => ((x l).val : ℤ)))),
        Nonempty (NativePolynomialOrbitFactors (pi V.mixedPairModels)
          V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
          (fun _ : Fin (n + 2) => (N : ℝ)) ((p + C) ^ C)) := by
  obtain ⟨a, _, hkernel⟩ := NativeMultidegreeNilcharacter.exists_mixed_sum_kernel_correlation n
  obtain ⟨b, _, hstep⟩ := exists_mixed_pair_step_drop n
  obtain ⟨c, _, horbit⟩ := exists_mixed_pair_orbit_factors n
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  let U := (X + Q + Polynomial.C b) ^ b
  let T := (X + Q + U + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + U + T)
  refine ⟨C, hC, ?_⟩
  intro p W N _ f hf i A hA hmiss hN hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  let u := (p + q + b) ^ b
  let t := (p + q + u + c) ^ c
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hsum : q + u + t ≤ (p + C) ^ C := by
    simpa [X, Q, U, T, q, u, t, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hsum, hu, ht]
  have huC : u ≤ (p + C) ^ C := by linarith only [hsum, hq, ht]
  have htC : t ≤ (p + C) ^ C := by linarith only [hsum, hq, hu]
  obtain ⟨j, k, ⟨V⟩⟩ := hkernel W f hf i A hA hmiss hcorr
  obtain ⟨F⟩ := hstep (W := W) V ((Real.exp_le_exp.mpr huC).trans hN)
  obtain ⟨O⟩ := horbit (W := W) F hu ((Real.exp_le_exp.mpr htC).trans hN)
  exact ⟨q, hq, hqC, j, k, V, ⟨O.mono htC (fun _ => by exact_mod_cast NeZero.pos N)⟩⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def HasPositiveMixedTargetInterval {J : Type*} {d N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (η : J → (Fin (d + 3) → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (j : J) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
        (𝔼 t : (Fin (d + 1) → ZMod N) × ZMod N,
          𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
              star (η j (mixedDifferencePoint t n)) * ∏ i, A i (mixedDifferencePoint t n)).re

theorem HasCommonMixedTargetInterval.positive {J : Type*} {d N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin (d + 3) → ℤ) → ℂ} (H : HasCommonMixedTargetInterval f M η q)
    (hq : 0 ≤ q) : HasPositiveMixedTargetInterval f η (2 * q) := by
  classical
  obtain ⟨j, A, hA, hAi, a, len, hlen, hend, hshort, hvol, Q, _, hdense, hcorr⟩ := H
  let row (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :=
    star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
      star (η j (mixedDifferencePoint t n)) * ∏ i, A i (mixedDifferencePoint t n)
  have hdensity : Real.exp (-q) * Fintype.card ((Fin (d + 1) → ZMod N) × ZMod N) ≤
      (Q.card : ℝ) := by
    simpa only [mixedProfile_card, Nat.cast_pow] using hdense
  obtain ⟨w, hw, _, hpositive⟩ := exists_dense_row_phase_alignment Q
    (Finset.Ico (a : ℤ) (a + len)) row (Real.exp_nonneg (-q)) hdensity
      (fun t ht => (hcorr t ht).2)
  let phase (x : Fin (d + 3) → ℤ) :=
    w (mixedProfileFromCoordinates (fun k => (x k : ZMod N)))
  let B (i : Fin (d + 3)) (x : Fin (d + 3) → ℤ) :=
    (if i = 1 then phase x else 1) * A i x
  have hB : ∀ i x, ‖B i x‖ ≤ 1 := by
    intro i x
    by_cases hi : i = 1
    · simp only [B, hi, ite_true, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)).trans (by
        simpa only [one_mul] using hA 1 x)
    · simpa only [B, hi, ite_false, one_mul] using hA i x
  have hBi : ∀ i x y, (∀ k, k ≠ i → x k = y k) → B i x = B i y := by
    intro i x y hxy
    by_cases hi : i = 1
    · subst i
      simp only [B, ite_true]
      rw [hAi 1 x y hxy]
      congr 1
      apply congrArg w
      exact mixedProfileFromCoordinates_independent _ _ (fun k hk => congrArg (fun z : ℤ => (z : ZMod N)) (hxy k hk))
    · simpa only [B, hi, ite_false, one_mul] using hAi i x y hxy
  have hphase (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :
      phase (mixedDifferencePoint t n) = w t := by
    exact congrArg w (mixedProfileFromCoordinates_point t n)
  have hprod (x : Fin (d + 3) → ℤ) : (∏ i, B i x) = phase x * ∏ i, A i x := by
    simp only [B, Finset.prod_mul_distrib]
    simp
  have hpoint (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ℤ) :
      star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
        star (η j (mixedDifferencePoint t n)) * ∏ i, B i (mixedDifferencePoint t n) = w t * row t n := by
    rw [hprod, hphase]
    dsimp only [row]
    ring
  refine ⟨j, B, hB, hBi, a, len, hlen, hend, hshort,
    (Real.exp_le_exp.mpr (by linarith : -(2 * q) ≤ -q)).trans hvol, ?_⟩
  have hscore : Real.exp (-(2 * q)) ≤
      (𝔼 t, 𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), w t * row t n).re := by
    have heq : Real.exp (-(2 * q)) = Real.exp (-q) * Real.exp (-q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact hpositive
  simpa only [hpoint] using hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def HasCyclicMixedTargetCorrelation {J : Type*} {d N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (η : J → (Fin (d + 3) → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (j : J) (A : Fin (d + 3) → (Fin (d + 3) → ZMod N) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    Real.exp (-q) ≤ ‖𝔼 x : Fin (d + 3) → ZMod N,
      star (f (∑ k, x k)) * star (η j (fun k => ((x k).val : ℤ))) * ∏ i, A i x‖

theorem HasCyclicMixedTargetCorrelation.mono {J : Type*} {d N : ℕ} [NeZero N] {q q' : ℝ}
    {f : ZMod N → ℂ} {η : J → (Fin (d + 3) → ℤ) → ℂ}
    (H : HasCyclicMixedTargetCorrelation f η q) (hqq' : q ≤ q') :
    HasCyclicMixedTargetCorrelation f η q' := by
  obtain ⟨j, A, hA, hAi, hc⟩ := H
  exact ⟨j, A, hA, hAi, (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hc⟩

theorem exists_mixed_interval_cutoff_weights {d N : ℕ} [NeZero N]
    (I : Finset (ZMod N)) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ)
    (hA : ∀ i x, ‖A i x‖ ≤ 1)
    (hAi : ∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) :
    ∃ B : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ,
      (∀ i x, ‖B i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → B i x = B i y) ∧
      (∀ x, (∏ i, B i x) = finiteIndicator I (x 1 : ZMod N) * ∏ i, A i x) := by
  classical
  let B (i : Fin (d + 3)) (x : Fin (d + 3) → ℤ) :=
    (if i = 0 then finiteIndicator I (x 1 : ZMod N) else 1) * A i x
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i x
    by_cases hi : i = 0
    · simp only [B, hi, ite_true, norm_mul]
      exact (mul_le_mul_of_nonneg_right (finiteIndicator_norm_le_one I _)
        (norm_nonneg _)).trans (by simpa only [one_mul] using hA 0 x)
    · simpa only [B, hi, ite_false, one_mul] using hA i x
  · intro i x y hxy
    by_cases hi : i = 0
    · subst i
      simp only [B, ite_true]
      rw [hAi 0 x y hxy, hxy 1 (by
        intro e
        have he := congrArg Fin.val e
        norm_num only [Fin.val_one, Fin.val_zero] at he)]
    · simpa only [B, hi, ite_false, one_mul] using hAi i x y hxy
  · intro x
    simp only [B, Finset.prod_mul_distrib]
    simp

theorem mixedInterval_zeroExtension_average {d N : ℕ} [NeZero N]
    (a len : ℕ) (hend : a + len ≤ N) (hshort : 2 * ((len : ℤ) - 1) < N)
    (F : (Fin (d + 3) → ℤ) → ℂ) :
    (𝔼 x : Fin (d + 3) → ZMod N,
      finiteIndicator (cyclicInterval (a : ZMod N) len) (x 1) * F (fun k => ((x k).val : ℤ))) =
      (((len : ℝ) / N : ℝ) : ℂ) *
        (𝔼 t : (Fin (d + 1) → ZMod N) × ZMod N,
          𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F (mixedDifferencePoint t n)) := by
  let I := cyclicInterval (a : ZMod N) len
  have hbase (t : (Fin (d + 1) → ZMod N) × ZMod N) (n : ZMod N) :
      mixedProfileEquiv d (ZMod N) (t, n) 1 = n := rfl
  have hrow (t : (Fin (d + 1) → ZMod N) × ZMod N) :
      (𝔼 n : ZMod N, finiteIndicator I (mixedProfileEquiv d (ZMod N) (t, n) 1) *
        F (fun k => ((mixedProfileEquiv d (ZMod N) (t, n) k).val : ℤ))) =
      (((len : ℝ) / N : ℝ) : ℂ) * (𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F (mixedDifferencePoint t n)) := by
    simpa only [hbase, mixedProfileEquiv_point] using
      cyclicInterval_zeroExtension_average a len hend hshort (fun n => F (mixedDifferencePoint t n))
  rw [mixedProfile_average]
  change (𝔼 t, 𝔼 n : ZMod N, finiteIndicator I (mixedProfileEquiv d (ZMod N) (t, n) 1) *
    F (fun k => ((mixedProfileEquiv d (ZMod N) (t, n) k).val : ℤ))) = _
  simp_rw [hrow]
  rw [← Finset.mul_expect]

theorem HasPositiveMixedTargetInterval.cyclic {J : Type*} {d N : ℕ} [NeZero N] {q : ℝ}
    {f : ZMod N → ℂ} {η : J → (Fin (d + 3) → ℤ) → ℂ}
    (H : HasPositiveMixedTargetInterval f η q) : HasCyclicMixedTargetCorrelation f η (2 * q) := by
  classical
  obtain ⟨j, A, hA, hAi, a, len, _, hend, hshort, hvol, hpositive⟩ := H
  let I := cyclicInterval (a : ZMod N) len
  obtain ⟨B, hB, hBi, hprod⟩ := exists_mixed_interval_cutoff_weights I A hA hAi
  let F (x : Fin (d + 3) → ℤ) := star (f ((∑ k, x k : ℤ) : ZMod N)) * star (η j x) * ∏ i, A i x
  let R (x : Fin (d + 3) → ZMod N) :=
    star (f (∑ k, x k)) * star (η j (fun k => ((x k).val : ℤ))) * ∏ i, B i (fun k => ((x k).val : ℤ))
  have hpoint (x : Fin (d + 3) → ZMod N) :
      R x = finiteIndicator I (x 1) * F (fun k => ((x k).val : ℤ)) := by
    dsimp only [R]
    rw [hprod]
    simp only [F, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  have hmean : (𝔼 x, R x).re = (len : ℝ) / N *
      (𝔼 t : (Fin (d + 1) → ZMod N) × ZMod N,
        𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), F (mixedDifferencePoint t n)).re := by
    simp_rw [hpoint]
    rw [mixedInterval_zeroExtension_average a len hend hshort F]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨j, (fun i x => B i (fun k => ((x k).val : ℤ))), (fun i x => hB i _), ?_, ?_⟩
  · intro i x y hxy
    exact hBi i _ _ (fun k hk => congrArg (fun z : ZMod N => (z.val : ℤ)) (hxy k hk))
  · change Real.exp (-(2 * q)) ≤ ‖𝔼 x, R x‖
    apply le_trans ?_ (Complex.re_le_norm _)
    rw [hmean]
    calc
      _ = Real.exp (-q) * Real.exp (-q) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hvol hpositive (Real.exp_nonneg _) (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem HasCyclicMixedTargetCorrelation.mixed_sum {d N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)
    (H : HasCyclicMixedTargetCorrelation f
      (fun k x => W.eval k (mixedReplicatedInput (x 0) (fun j => x j.succ))) q) :
    ∃ (i : Fin W.outputDim) (A : Fin (d + 3) → (Fin (d + 3) → ZMod N) → ℂ),
      (∀ j x, ‖A j x‖ ≤ 1) ∧ (∀ j, MissesBoxCoordinate (A j) j) ∧
      Real.exp (-q) ≤ ‖𝔼 u : Fin (d + 1) → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
        star (f (m + h + ∑ j, u j)) *
          star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
            ∏ j, A j (Fin.cons h (Fin.cons m u))‖ := by
  obtain ⟨i, A, hA, hAi, hc⟩ := H
  refine ⟨i, A, hA, ?_, ?_⟩
  · intro j x v
    apply hAi j
    intro k hkj
    exact Function.update_of_ne hkj v x
  · have hvals (m : ZMod N) (u : Fin (d + 1) → ZMod N) :
        (fun j : Fin (d + 2) => (((Fin.cons m u : Fin (d + 2) → ZMod N) j).val : ℤ)) =
          Fin.cons (m.val : ℤ) (fun j => ((u j).val : ℤ)) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hmean :
        (𝔼 x : Fin (d + 3) → ZMod N,
          star (f (∑ k, x k)) * star (W.eval i
            (mixedReplicatedInput ((x 0).val : ℤ) (fun j => ((x j.succ).val : ℤ)))) * ∏ j, A j x) =
        𝔼 u : Fin (d + 1) → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
          star (f (m + h + ∑ j, u j)) *
            star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
              ∏ j, A j (Fin.cons h (Fin.cons m u)) := by
      rw [expect_mixed_tuple]
      apply Finset.expect_congr rfl
      intro u _
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro m _
      apply Finset.expect_congr rfl
      intro h _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hvals, mixedSlotInput,
        add_left_comm, add_assoc]
    exact hc.trans_eq (congrArg norm hmean)

end Erdos3

end

section

namespace Erdos3

theorem exists_retained_cyclic_sum (d : ℕ) {A : ℕ} (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) e).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        tensorPowerBudget (d + 2).factorial q ≤ (p + C) ^ C ∧
        HasCyclicMixedTargetCorrelation f
          (fun k x => (W.tensorPower (d + 2).factorial).eval k
            (mixedReplicatedInput (x 0) (fun j => x j.succ))) ((p + C) ^ C) := by
  obtain ⟨a, _, hretained⟩ := exists_retained_sum_target_intervals d hI
  obtain ⟨b, _, hseparate⟩ := exists_separated_sum_intervals d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  let T := Polynomial.C ((d + 2).factorial + 1) * (P + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (P + (2 * R + 8) + 4 * (5 * R + 10) + T)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  let t := ((d + 2).factorial + 1 : ℝ) * (q + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htotal : q + (2 * r + 8) + 4 * (5 * r + 10) + t ≤ (p + C) ^ C := by
    simpa [X, P, R, T, q, r, t, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hgridC : 2 * r + 8 ≤ (p + C) ^ C := by linarith
  have hcorrC : 2 * (2 * (5 * r + 10)) ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by linarith
  obtain ⟨q₀, hq₀, hq₀q, M, W, hdim, hsym, E, H⟩ :=
    hretained hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hG
  have Hsep := hseparate hq hq₀q f hf M W hsym H
  have Hcommon := Hsep.common hr ((Real.exp_le_exp.mpr hgridC).trans hN) hf
    (fun k x => (W.tensorPower (d + 2).factorial).norm_eval k _)
  refine ⟨q₀, hq₀, hq₀q.trans hqC, M, W, hdim, hsym, E, ?_,
    ((Hcommon.positive (by positivity)).cyclic).mono hcorrC⟩
  apply le_trans ?_ htC
  have hqq : q₀ ≤ q := hq₀q
  exact mul_le_mul_of_nonneg_left (by linarith only [hqq] : q₀ + 1 ≤ q + 1) (by positivity)

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_cyclic_target_pair_factors (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      p ≤ q → ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((q + C) ^ C) ≤ (N : ℝ) →
      HasCyclicMixedTargetCorrelation f
        (fun k x => W.eval k (mixedReplicatedInput (x 0) (fun j => x j.succ))) q →
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ (q + C) ^ C ∧
      ∃ (i j : Fin W.outputDim)
        (V : NativeSampleCorrelation (fun _ : Fin (d + 3) => 1) (d + 2) u
          Finset.univ (fun x : Fin (d + 3) → ZMod N => fun k => ((x k).val : ℤ))
          (fun x => W.mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))),
        Nonempty (NativePolynomialOrbitFactors (pi V.mixedPairModels)
          V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
          (fun _ : Fin (d + 3) => (N : ℝ)) ((q + C) ^ C)) := by
  obtain ⟨C, hC, hpair⟩ := exists_mixed_sum_pair_factors (d + 1)
  refine ⟨C, hC, ?_⟩
  intro N _ p q W hpq f hf hN H
  have H' : HasCyclicMixedTargetCorrelation f
      (fun k x => (W.mono hpq).eval k (mixedReplicatedInput (x 0) (fun j => x j.succ))) q := H
  obtain ⟨i, A, hA, hmiss, hc⟩ := HasCyclicMixedTargetCorrelation.mixed_sum (W.mono hpq) H'
  obtain ⟨u, hu, huC, i', j', V, R⟩ := hpair (W.mono hpq) (fun x => star (f x))
    (fun x => by simpa only [norm_star] using hf x) i A hA hmiss hN hc
  exact ⟨u, hu, huC, i', j', V, R⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_retained_mixed_pair_factors (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) e).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        tensorPowerBudget (d + 2).factorial q ≤ (p + C) ^ C ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ (p + C) ^ C ∧
        ∃ (i j : Fin (W.tensorPower (d + 2).factorial).outputDim)
          (V : NativeSampleCorrelation (fun _ : Fin (d + 3) => 1) (d + 2) u
            Finset.univ (fun x : Fin (d + 3) → ZMod N => fun k => ((x k).val : ℤ))
            (fun x => (W.tensorPower (d + 2).factorial).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))),
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
            Nonempty (NativePolynomialOrbitFactors (pi V.mixedPairModels)
              V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
              (fun _ : Fin (d + 3) => (N : ℝ)) r) := by
  obtain ⟨a, _, hcyclic⟩ := exists_retained_cyclic_sum d hI
  obtain ⟨b, _, hpair⟩ := exists_cyclic_target_pair_factors d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : q + r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨q₀, hq₀, hq₀q, M, W, hdim, hsym, E, htensor, H⟩ :=
    hcyclic hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hG
  obtain ⟨u, hu, hur, i, j, V, R⟩ := hpair (W.tensorPower (d + 2).factorial) htensor f hf
    ((Real.exp_le_exp.mpr hrC).trans hN) H
  exact ⟨q₀, hq₀, hq₀q.trans hqC, M, W, hdim, hsym, E, htensor.trans hqC,
    u, hu, hur.trans hrC, i, j, V, r, hr, hrC, R⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_retained_mixed_sampled_exchange (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        tensorPowerBudget (d + 2).factorial q ≤ (p + C) ^ C ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ (p + C) ^ C ∧
        ∃ (i j : Fin (W.tensorPower (d + 2).factorial).outputDim)
          (V : NativeSampleCorrelation (fun _ : Fin (d + 3) => 1) (d + 2) u
            Finset.univ (fun x : Fin (d + 3) → ZMod N => fun k => ((x k).val : ℤ))
            (fun x => (W.tensorPower (d + 2).factorial).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))),
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
          ∃ _R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
            V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
            (fun _ : Fin (d + 3) => (N : ℝ)) r,
          ∃ G : (Fin (d + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
            (∀ π a c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (d + 2)
              ((p + e + C) ^ C) (G π a c))) ∧
            (∀ π a c (x : Fin 2 → ZMod N), ‖G π a c (fun k => ((x k).val : ℤ))‖ ≤ 1) ∧
            (∀ π a c, (𝔼 x : Fin 2 → ZMod N,
              ‖W.eval a (mixedSlotInput ((x (π 0)).val : ℤ) ((x (π 1)).val : ℤ)
                  (fun l => ((x (π l.succ.succ)).val : ℤ))) *
                  star (W.eval c (mixedSlotInput ((x (π 1)).val : ℤ) ((x (π 0)).val : ℤ)
                    (fun l => ((x (π l.succ.succ)).val : ℤ)))) -
                G π a c (fun k => ((x k).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨a, _, hpair⟩ := exists_retained_mixed_pair_factors d hI
  obtain ⟨b, _, hexchange⟩ := exists_mixed_precise_sampled_exchange (d + 1)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let S := (3 * P + X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + S)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hG
  classical
  let v := p + e
  let t := (p + a) ^ a
  let tmax := (v + a) ^ a
  have hv : 0 ≤ v := add_nonneg hp he
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htm : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hstep : t ≤ tmax := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) a
  have hsum : tmax + (3 * tmax + v + b) ^ b ≤ (p + e + C) ^ C := by
    simpa [X, P, S, tmax, v, Polynomial.eval₂_pow] using hbudget v hv
  have htC : t ≤ (p + C) ^ C := by
    have h := hbudget p hp
    have hn : 0 ≤ (3 * t + p + b) ^ b := by positivity
    have hh : t + (3 * t + p + b) ^ b ≤ (p + C) ^ C := by
      simpa [X, P, S, t, Polynomial.eval₂_pow] using h
    linarith
  have htmaxC : tmax ≤ (p + e + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hsC : (3 * tmax + v + b) ^ b ≤ (p + e + C) ^ C :=
    (le_add_of_nonneg_left htm).trans hsum
  obtain ⟨q, hq, hqt, M, W, hdim, hsym, E, htensor, u, hu, hut, i, j, V, r, hr, hrt, ⟨R⟩⟩ :=
    hpair hp ((Real.exp_le_exp.mpr (hstep.trans htmaxC)).trans hN) f hf hG
  let : NeZero (d + 2).factorial := ⟨Nat.ne_of_gt (Nat.factorial_pos _)⟩
  have htnonneg : 0 ≤ tensorPowerBudget (d + 2).factorial q :=
    hq.trans (tensorPowerBudget_bounds (d + 2).factorial hq).1
  have hcost : (tensorPowerBudget (d + 2).factorial q + u + r + e + b) ^ b ≤
      (p + e + C) ^ C := by
    apply le_trans _ hsC
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [v]
    linarith
  obtain ⟨G, hGa, hGb, hGc⟩ := hexchange (W := W) R hr he ((Real.exp_le_exp.mpr hcost).trans hN)
  refine ⟨q, hq, hqt.trans htC, M, W, hdim, hsym, E, htensor.trans htC,
    u, hu, hut.trans htC, i, j, V, r, hr, hrt.trans htC, R, G, ?_, hGb, hGc⟩
  intro π a c
  exact ⟨(Classical.choice (hGa π a c)).mono hcost⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators NNReal

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_retained_mixed_cyclic_comparison (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        tensorPowerBudget (d + 2).factorial q ≤ (p + C) ^ C ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ (p + C) ^ C ∧
        ∃ (i j : Fin (W.tensorPower (d + 2).factorial).outputDim)
          (V : NativeSampleCorrelation (fun _ : Fin (d + 3) => 1) (d + 2) u
            Finset.univ (fun x : Fin (d + 3) → ZMod N => fun k => ((x k).val : ℤ))
            (fun x => (W.tensorPower (d + 2).factorial).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))),
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
          ∃ _R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
            V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
            (fun _ : Fin (d + 3) => (N : ℝ)) r,
          ∃ K : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
              (MixedNonconstantCorner d → Fin W.mixedIntegrationRoot.outputDim) → (Fin 2 → ℤ) → ℂ,
            (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (d + 2)
              ((p + e + C) ^ C) (K a b))) ∧
            (∀ a b, (𝔼 x : Fin 2 → ZMod N,
              ‖W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative a x *
                  star (W.mixedIntegrationRoot.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
                K a b (fun k => ((x k).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨a, _, hmodel⟩ := exists_retained_mixed_sampled_exchange d hI
  obtain ⟨b, _, hroot⟩ := NativeMultidegreeNilcharacter.exists_mixedRootCyclicCorrection_expansion d
  let L := mixedCyclicErrorSlope d
  let J := mixedCyclicErrorBuffer d
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C a) ^ a
  let T := (X + Polynomial.C L * U + Polynomial.C J + Polynomial.C a) ^ a
  let S := (U + T + X + Polynomial.C J + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + T + X + Polynomial.C J + S)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let v := p + e
  let u := (p + a) ^ a
  let umax := (v + a) ^ a
  let accuracy := e + (L : ℝ) * u + J
  let t := (p + accuracy + a) ^ a
  let tmax := (v + (L : ℝ) * umax + J + a) ^ a
  let errorScale := e + J
  let smax := (umax + tmax + v + J + b) ^ b
  let δ : ℝ≥0 := ⟨Real.exp (-errorScale), (Real.exp_pos _).le⟩
  have hδval : (δ : ℝ) = Real.exp (-errorScale) := rfl
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have humax : 0 ≤ umax := by dsimp [umax]; positivity
  have ht : 0 ≤ t := by dsimp [t, accuracy]; positivity
  have htmax : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hsmax : 0 ≤ smax := by dsimp [smax]; positivity
  have hb : 0 ≤ errorScale := by dsimp [errorScale]; positivity
  have hδ : 0 < δ := Real.exp_pos _
  have hinv : (δ : ℝ)⁻¹ ≤ Real.exp errorScale := by rw [hδval, ← Real.exp_neg, neg_neg]
  have hsum : umax + tmax + v + J + smax ≤ (p + e + C) ^ C := by
    simpa [X, U, T, S, umax, tmax, smax, v, Polynomial.eval₂_pow] using hbudget v hv
  have hum : u ≤ umax := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) a
  have htm : t ≤ tmax := by
    apply pow_le_pow_left₀ (by dsimp [accuracy]; positivity)
    have hL := mul_le_mul_of_nonneg_left hum (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    dsimp [accuracy, v]
    linarith
  have htC : tmax ≤ (p + e + C) ^ C := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hsC : smax ≤ (p + e + C) ^ C := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hbC : errorScale ≤ (p + e + C) ^ C := by dsimp [errorScale, v] at *; linarith
  have huC : u ≤ (p + C) ^ C := by
    have hh : u + (p + (L : ℝ) * u + J + a) ^ a + p + J +
        (u + (p + (L : ℝ) * u + J + a) ^ a + p + J + b) ^ b ≤ (p + C) ^ C := by
      simpa [X, U, T, S, u, Polynomial.eval₂_pow] using hbudget p hp
    have h1 : 0 ≤ (p + (L : ℝ) * u + J + a) ^ a := by positivity
    have h2 : 0 ≤ (u + (p + (L : ℝ) * u + J + a) ^ a + p + J + b) ^ b := by positivity
    linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  obtain ⟨q, hq, hqu, M, W, hdim, hsymm, E, htensor, u₀, hu₀, hu₀u, i, j, V, r, hr, hru,
      R, G, hG, hcap, herr⟩ :=
    hmodel hp (by dsimp [accuracy]; positivity : 0 ≤ accuracy)
      ((Real.exp_le_exp.mpr (htm.trans htC)).trans hN) f hf hGowers
  have hqmax : q ≤ umax := hqu.trans hum
  have hcost : (q + t + errorScale + b) ^ b ≤ (p + e + C) ^ C := by
    apply le_trans _ hsC
    apply pow_le_pow_left₀ (by positivity)
    dsimp [errorScale, v]
    linarith
  have herror := mixed_cyclic_error_bound d (Nat.cast_nonneg W.outputDim) hu
    (W.output_bound.trans (Real.exp_le_exp.mpr hqu)) ((Real.exp_le_exp.mpr hbC).trans hN)
  have hexchange : ∀ π a c, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval a (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval c (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π a c (fun k => ((x k).val : ℤ))‖) ≤ Real.exp (-accuracy) := by
    intro π a c
    simp only [mixedSwapSample_input]
    simpa only [mixedSampledInput_slots] using herr π a c
  refine ⟨q, hq, hqu.trans huC, M, W, hdim, hsymm, E, htensor.trans huC,
    u₀, hu₀, hu₀u.trans huC, i, j, V, r, hr, hru.trans huC, R,
    W.mixedRootCyclicCorrection N δ G, ?_, ?_⟩
  · intro a c
    exact ⟨(Classical.choice (hroot W N δ hδ ht hb hinv hsymm G hG a c)).mono hcost⟩
  · intro a c
    apply (W.mixedRootCyclicCorrection_mean_error δ hδ G (Real.exp_nonneg _) hcap hexchange a c).trans
    simpa only [W.mixedIntegrationRoot_outputDim, Nat.cast_pow, hδval, errorScale, accuracy, L, J] using herror

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_retained_mixed_original_integration (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        tensorPowerBudget (d + 2).factorial q ≤ (p + C) ^ C ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ (p + C) ^ C ∧
        ∃ (i j : Fin (W.tensorPower (d + 2).factorial).outputDim)
          (V : NativeSampleCorrelation (fun _ : Fin (d + 3) => 1) (d + 2) u
            Finset.univ (fun x : Fin (d + 3) → ZMod N => fun k => ((x k).val : ℤ))
            (fun x => (W.tensorPower (d + 2).factorial).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))),
          ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
          ∃ _R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
            V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
            (fun _ : Fin (d + 3) => (N : ℝ)) r,
          ∃ K : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
              Fin M.mixed.outputDim → (MixedMiddleCorner d → Fin W.mixedIntegrationRoot.outputDim) →
              Fin W.mixedIntegrationRoot.outputDim → (Fin 2 → ℤ) → ℂ,
            (∀ a i b c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (d + 2)
              ((p + e + C) ^ C) (K a i b c))) ∧
            (∀ a i b c, (𝔼 x : Fin 2 → ZMod N,
              ‖W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative a x *
                  (M.mixed.eval i (fun k => ((x k).val : ℤ)) *
                    (W.mixedIntegrationRoot.mixedMiddleTensor b (fun k => ((x k).val : ℤ)) *
                      W.mixedIntegrationRoot.eval c (fun _ => ((x 0).val : ℤ)))) -
                K a i b c (fun k => ((x k).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨a, _, hmodel⟩ := exists_retained_mixed_cyclic_comparison d hI
  obtain ⟨b, _, hexpansion⟩ := NativeMultidegreeNilcharacter.exists_mixedOriginalWeightCorrection_expansion d
  let L := mixedRootTensorExponent d * (d + 3)
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C a) ^ a
  let T := (X + Polynomial.C L * U + Polynomial.C a) ^ a
  let S := (U + T + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + T + S)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let v := p + e
  let u := (p + a) ^ a
  let umax := (v + a) ^ a
  let accuracy := e + (L : ℝ) * u
  let t := (p + accuracy + a) ^ a
  let tmax := (v + (L : ℝ) * umax + a) ^ a
  let smax := (umax + tmax + b) ^ b
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have humax : 0 ≤ umax := by dsimp [umax]; positivity
  have ht : 0 ≤ t := by dsimp [t, accuracy]; positivity
  have htmax : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hsmax : 0 ≤ smax := by dsimp [smax]; positivity
  have hsum : umax + tmax + smax ≤ (p + e + C) ^ C := by
    simpa [X, U, T, S, umax, tmax, smax, v, Polynomial.eval₂_pow] using hbudget v hv
  have hum : u ≤ umax := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) a
  have htm : t ≤ tmax := by
    apply pow_le_pow_left₀ (by dsimp [accuracy]; positivity)
    have hL := mul_le_mul_of_nonneg_left hum (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    dsimp [accuracy, v]
    linarith
  have htC : tmax ≤ (p + e + C) ^ C := by linarith
  have hsC : smax ≤ (p + e + C) ^ C := by linarith
  have huC : u ≤ (p + C) ^ C := by
    have hh : u + (p + (L : ℝ) * u + a) ^ a +
        (u + (p + (L : ℝ) * u + a) ^ a + b) ^ b ≤ (p + C) ^ C := by
      simpa [X, U, T, S, u, Polynomial.eval₂_pow] using hbudget p hp
    have h1 : 0 ≤ (p + (L : ℝ) * u + a) ^ a := by positivity
    have h2 : 0 ≤ (u + (p + (L : ℝ) * u + a) ^ a + b) ^ b := by positivity
    linarith
  obtain ⟨q, hq, hqu, M, W, hdim, hsymm, E, htensor, u₀, hu₀, hu₀u, i, j, V, r, hr, hru,
      R, K, hK, herr⟩ :=
    hmodel hp (by dsimp [accuracy]; positivity : 0 ≤ accuracy)
      ((Real.exp_le_exp.mpr (htm.trans htC)).trans hN) f hf hGowers
  have hqmax : q ≤ umax := hqu.trans hum
  have hcost : (q + t + b) ^ b ≤ (p + e + C) ^ C := by
    apply le_trans _ hsC
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hd : (W.outputDim : ℝ) ≤ Real.exp u :=
    W.output_bound.trans (Real.exp_le_exp.mpr hqu)
  have hpow : (W.outputDim : ℝ) ^ L ≤ Real.exp ((L : ℝ) * u) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd L).trans_eq (Real.exp_nat_mul u L).symm
  have hrootDim : (W.mixedIntegrationRoot.outputDim : ℝ) ^ (d + 3) ≤ Real.exp ((L : ℝ) * u) := by
    simpa only [W.mixedIntegrationRoot_outputDim, Nat.cast_pow, ← pow_mul, L] using hpow
  have herror : (W.mixedIntegrationRoot.outputDim : ℝ) ^ (d + 3) * Real.exp (-accuracy) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp ((L : ℝ) * u) * Real.exp (-accuracy) :=
        mul_le_mul_of_nonneg_right hrootDim (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [accuracy]; ring
  refine ⟨q, hq, hqu.trans huC, M, W, hdim, hsymm, E, htensor.trans huC,
    u₀, hu₀, hu₀u.trans huC, i, j, V, r, hr, hru.trans huC, R,
    (fun a i b c => M.mixed.mixedOriginalWeightCorrection W K a i (mixedSplitHigherMerge b c)), ?_, ?_⟩
  · intro a i b c
    exact ⟨(Classical.choice (hexpansion M.mixed W ht E K hK a i (mixedSplitHigherMerge b c))).mono hcost⟩
  · intro a i b c
    have H := M.mixed.mixedOriginalWeightCorrection_mean_error W K
      (fun a (x : Fin 2 → ZMod N) => W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative a x)
      herr a i (mixedSplitHigherMerge b c)
    simpa only [NativeMultidegreeNilcharacter.mixedHigherTensor_split] using H.trans herror

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def mixedRowCoordinateCount (s : ℕ) : ℕ := Fintype.card (MixedMiddleCorner s) + 3

theorem mixedRowIndex_card (s D : ℕ) :
    (Fintype.card (((Fin D × Fin D) × (MixedMiddleCorner s → Fin D)) × Fin D) : ℝ) =
      (D : ℝ) ^ mixedRowCoordinateCount s := by
  simp only [mixedRowCoordinateCount, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, pow_add]
  ring

namespace NativeMultidegreeNilcharacter

open scoped BigOperators

theorem mixed_original_row_correlation_bound {s : ℕ} {p ε : ℝ} {N : ℕ} [NeZero N]
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (s + 2)) p)
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
    (i : Fin M.outputDim) (row : ZMod N → ZMod N → ℂ)
    (hrow : ∀ h n, ‖row h n‖ ≤ 1)
    (K : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
      (MixedMiddleCorner s → Fin W.mixedIntegrationRoot.outputDim) → Fin W.mixedIntegrationRoot.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b c, (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative a x *
          (M.eval i (fun k => ((x k).val : ℤ)) *
            (W.mixedIntegrationRoot.mixedMiddleTensor b (fun k => ((x k).val : ℤ)) *
              W.mixedIntegrationRoot.eval c (fun _ => ((x 0).val : ℤ)))) -
        K a b c (fun k => ((x k).val : ℤ))‖) ≤ ε) :
    (𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      row h n * star (M.evalCyclic N i (correlationInput h n))‖) ≤
      (∑ abc : ((Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) ×
          (MixedMiddleCorner s → Fin W.mixedIntegrationRoot.outputDim)) × Fin W.mixedIntegrationRoot.outputDim,
        𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
          row h n *
            (W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative abc.1.1 ![h, n] *
              W.mixedIntegrationRoot.mixedMiddleTensor abc.1.2 ![(h.val : ℤ), (n.val : ℤ)]) *
                star (K abc.1.1 abc.1.2 abc.2 ![(h.val : ℤ), (n.val : ℤ)])‖) +
          (W.mixedIntegrationRoot.outputDim : ℝ) ^ mixedRowCoordinateCount s * ε := by
  let R := W.mixedIntegrationRoot
  let I := (Fin R.outputDim × Fin R.outputDim) × (MixedMiddleCorner s → Fin R.outputDim)
  have hinput (h n : ZMod N) : (fun k => ((![h, n] k).val : ℤ)) = ![(h.val : ℤ), (n.val : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  have heval (h n : ZMod N) : M.evalCyclic N i (correlationInput h n) =
      M.eval i ![(h.val : ℤ), (n.val : ℤ)] := by
    unfold evalCyclic
    congr 1
    funext k
    fin_cases k <;> rfl
  have hunit (h n : ZMod N) : ∑ ab : I,
      ‖R.mixedCyclicDiagonalDerivative ab.1 ![h, n] *
        R.mixedMiddleTensor ab.2 ![(h.val : ℤ), (n.val : ℤ)]‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, R.mixedMiddleTensor_unit, mul_one]
    exact R.mixedCyclicDiagonalDerivative_unit _
  have hh := unit_row_correlation_bound row
    (fun h n => M.eval i ![(h.val : ℤ), (n.val : ℤ)])
    (fun ab : I => fun h n => R.mixedCyclicDiagonalDerivative ab.1 ![h, n] *
      R.mixedMiddleTensor ab.2 ![(h.val : ℤ), (n.val : ℤ)])
    (fun c h => R.eval c (fun _ => (h.val : ℤ)))
    (fun ab c h n => K ab.1 ab.2 c ![(h.val : ℤ), (n.val : ℤ)]) hrow hunit
    (fun h => R.unit_eval _) (fun ab h n => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (R.mixedCyclicDiagonalDerivative_norm _ _)
        (norm_nonneg _)).trans (by
          simpa only [one_mul] using R.mixedMiddleTensor_norm _ _))
      (fun c h => R.norm_eval _ _) (ε := ε) (by
      intro ab c
      have he := herr ab.1 ab.2 c
      rw [expect_fin_two] at he
      simpa only [hinput, Matrix.cons_val_zero, mul_assoc, mul_comm, mul_left_comm] using he)
  have hcard : (Fintype.card (I × Fin R.outputDim) : ℝ) =
      (R.outputDim : ℝ) ^ mixedRowCoordinateCount s := mixedRowIndex_card s R.outputDim
  simpa only [heval, hcard] using hh

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace NativeMultidegreeNilcharacter

variable {d : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)

noncomputable def mixedPrimitiveFactor {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (i : Fin W.outputDim) (n : ZMod N) : ℂ :=
  f n * W.eval i (fun _ => (n.val : ℤ))

theorem mixedPrimitiveFactor_norm {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (i : Fin W.outputDim) (n : ZMod N) :
    ‖W.mixedPrimitiveFactor f i n‖ ≤ 1 := by
  rw [mixedPrimitiveFactor, norm_mul]
  exact (mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)).trans (by
    simpa only [one_mul] using W.norm_eval _ _)

theorem mixedPrimitiveFactor_cross {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim) (h n : ZMod N) :
    multiplicativeDerivative f h n * W.mixedCyclicDiagonalDerivative a ![h, n] =
      W.mixedPrimitiveFactor f a.1 n * star (W.mixedPrimitiveFactor f a.2 (n + h)) := by
  simp only [multiplicativeDerivative, mixedCyclicDiagonalDerivative, mixedPrimitiveFactor,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_mul]
  rw [add_comm h n]
  ring

end NativeMultidegreeNilcharacter

namespace NativeMixedCorrelation

variable {d : ℕ} {m p : ℝ} {N : ℕ} [NeZero N] {f : ZMod N → ℂ}
  (M : NativeMixedCorrelation (d + 2) N m f)
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)

noncomputable def mixedPrimitiveRow (a : Fin W.outputDim × Fin W.outputDim)
    (b : (MixedMiddleCorner d → Fin W.outputDim)) (h n : ZMod N) : ℂ :=
  (W.mixedPrimitiveFactor f a.1 n * star (W.mixedPrimitiveFactor f a.2 (n + h))) *
    W.mixedMiddleTensor b ![(h.val : ℤ), (n.val : ℤ)] *
      star (M.residualMultiplier h (fun _ => (n.val : ℤ)))

theorem mixedPrimitiveRow_eq (a : Fin W.outputDim × Fin W.outputDim)
    (b : (MixedMiddleCorner d → Fin W.outputDim)) (h n : ZMod N) :
    M.mixedPrimitiveRow W a b h n = M.normalizedResidualRow h n *
      (W.mixedCyclicDiagonalDerivative a ![h, n] *
        W.mixedMiddleTensor b ![(h.val : ℤ), (n.val : ℤ)]) := by
  rw [mixedPrimitiveRow, M.normalizedResidualRow_factor, ← W.mixedPrimitiveFactor_cross f a h n]
  ring

theorem mixedPrimitiveRow_norm (hf : ∀ n, ‖f n‖ ≤ 1)
    (a : Fin W.outputDim × Fin W.outputDim) (b : (MixedMiddleCorner d → Fin W.outputDim))
    (h n : ZMod N) : ‖M.mixedPrimitiveRow W a b h n‖ ≤ 1 := by
  rw [M.mixedPrimitiveRow_eq, norm_mul]
  refine (mul_le_mul_of_nonneg_right (M.normalizedResidualRow_norm hf h n)
    (norm_nonneg _)).trans ?_
  rw [one_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right (W.mixedCyclicDiagonalDerivative_norm _ _)
    (norm_nonneg _)).trans (by
      simpa only [one_mul] using W.mixedMiddleTensor_norm _ _)

end NativeMixedCorrelation

theorem exists_mixed_primitive_rows (d : ℕ) {I : ℕ} (hI : CyclicNativeInverse (d + 2) I) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
      ∃ a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim,
      ∃ b : (MixedMiddleCorner d → Fin W.mixedIntegrationRoot.outputDim),
        Nonempty (NativeMeanRowCorrelation (fun _ : Fin 2 => 1) (d + 2) ((p + C) ^ C)
          (fun h n : ZMod N => ![(h.val : ℤ), (n.val : ℤ)])
          (M.mixedPrimitiveRow W.mixedIntegrationRoot a b)) := by
  obtain ⟨A, _, hintegrate⟩ := exists_retained_mixed_original_integration d hI
  let L := mixedRowCoordinateCount d
  let B0 := mixedRootTensorExponent d + 1
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let R := Polynomial.C B0 * (U + 1)
  let E := 4 * U + Polynomial.C L * R + 4
  let T := (X + E + Polynomial.C A) ^ A
  let V := 4 * U + 2 + Polynomial.C L * R + T
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + R + E + T + V)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let u := (p + A) ^ A
  let r := (B0 : ℝ) * (u + 1)
  let e := 4 * u + (L : ℝ) * r + 4
  let t := (p + e + A) ^ A
  let v := 4 * u + 2 + (L : ℝ) * r + t
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsum : u + r + e + t + v ≤ (p + C) ^ C := by
    simpa [X, U, R, E, T, V, u, r, e, t, v, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := by linarith
  have huC : u ≤ (p + C) ^ C := by linarith
  have hvC : v ≤ (p + C) ^ C := by linarith
  obtain ⟨q, hq, hqu, M, W, hdim, hsymm, E, htensor, u0, hu0, hu0u,
    i, j, Vpair, rpair, hrpair, hrbound, R, K, hK, herr⟩ :=
    hintegrate hp he ((Real.exp_le_exp.mpr htC).trans hN) f hf hGowers
  obtain ⟨out, H, hHM, hH, hdense, hcorr⟩ := M.exists_fixed_normalized_residual_coordinate
  let B := W.mixedIntegrationRoot
  have hroot : tensorPowerBudget (mixedRootTensorExponent d) q ≤ r := by
    dsimp [tensorPowerBudget, r, B0]
    push_cast
    exact mul_le_mul_of_nonneg_left (show q + 1 ≤ u + 1 by dsimp [u]; linarith) (by positivity)
  have hD : (B.outputDim : ℝ) ≤ Real.exp r :=
    B.output_bound.trans (Real.exp_le_exp.mpr hroot)
  have hDL : (B.outputDim : ℝ) ^ L ≤ Real.exp ((L : ℝ) * r) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hD L).trans_eq (Real.exp_nat_mul r L).symm
  let J := ((Fin B.outputDim × Fin B.outputDim) × (MixedMiddleCorner d → Fin B.outputDim)) × Fin B.outputDim
  let z (abc : J) := 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
    M.normalizedResidualRow h n *
      (B.mixedCyclicDiagonalDerivative abc.1.1 ![h, n] *
        B.mixedMiddleTensor abc.1.2 ![(h.val : ℤ), (n.val : ℤ)]) *
          star (K abc.1.1 out abc.1.2 abc.2 ![(h.val : ℤ), (n.val : ℤ)])‖
  have hcard : (Fintype.card J : ℝ) ≤ Real.exp ((L : ℝ) * r) := by
    have hc : (Fintype.card J : ℝ) = (B.outputDim : ℝ) ^ L := mixedRowIndex_card d B.outputDim
    rw [hc]
    exact hDL
  have hmass : Real.exp (-(4 * u)) ≤ 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      M.normalizedResidualRow h n * star (M.mixed.evalCyclic N out (correlationInput h n))‖ := by
    have hh := dense_set_mean_lower_bound H _ (fun _ => norm_nonneg _)
      (Real.exp_nonneg (-(2 * q))) (by simpa only [ZMod.card] using hdense) hcorr
    have heq : Real.exp (-(2 * q)) * Real.exp (-(2 * q)) = Real.exp (-(4 * q)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq] at hh
    exact (Real.exp_le_exp.mpr (by linarith)).trans hh
  have htransfer := M.mixed.mixed_original_row_correlation_bound W out
    M.normalizedResidualRow (M.normalizedResidualRow_norm hf)
    (fun a b c => K a out b c) (fun a b c => herr a out b c)
  change _ ≤ (∑ abc : J, z abc) + (B.outputDim : ℝ) ^ L * Real.exp (-e) at htransfer
  let δ := Real.exp (-(4 * u + 2))
  have hδ : 0 < δ := Real.exp_pos _
  have herror : (B.outputDim : ℝ) ^ L * Real.exp (-e) ≤ δ := by
    calc
      _ ≤ Real.exp ((L : ℝ) * r) * Real.exp (-e) :=
        mul_le_mul_of_nonneg_right hDL (Real.exp_nonneg _)
      _ = Real.exp (-(4 * u + 4)) := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
      _ ≤ δ := Real.exp_le_exp.mpr (by linarith)
  have htwo : 2 * δ ≤ Real.exp (-(4 * u)) := by
    calc
      _ ≤ Real.exp 2 * δ := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hδ.le
      _ = _ := by dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
  have hmass' : δ ≤ ∑ abc : J, z abc := by linarith
  obtain ⟨abc, habc⟩ := exists_large_nonnegative_weighted_term (fun _ : J => (1 : ℝ)) z
    (fun _ => by norm_num) (fun _ => Finset.expect_nonneg (fun _ _ => norm_nonneg _))
    hδ (Real.exp_pos _) (by simpa using hcard) (by simpa only [one_mul] using hmass')
  have habc' : Real.exp (-(4 * u + 2 + (L : ℝ) * r)) ≤ z abc := by
    have heq : δ / Real.exp ((L : ℝ) * r) = Real.exp (-(4 * u + 2 + (L : ℝ) * r)) := by
      dsimp [δ]; rw [← Real.exp_sub]; congr 1; ring
    rwa [heq] at habc
  let expansion := Classical.choice (hK abc.1.1 out abc.1.2 abc.2)
  obtain ⟨P⟩ := NativeMeanRowCorrelation.exists_of_expansion expansion
    (by positivity : 0 ≤ 4 * u + 2 + (L : ℝ) * r) habc'
  have heq : (fun h n : ZMod N => M.normalizedResidualRow h n *
      (B.mixedCyclicDiagonalDerivative abc.1.1 ![h, n] *
        B.mixedMiddleTensor abc.1.2 ![(h.val : ℤ), (n.val : ℤ)])) =
      M.mixedPrimitiveRow B abc.1.1 abc.1.2 := by
    funext h n
    exact (M.mixedPrimitiveRow_eq B abc.1.1 abc.1.2 h n).symm
  refine ⟨q, hq, hqu.trans huC, M, W, abc.1.1, abc.1.2, ?_⟩
  exact ⟨heq ▸ P.mono hvC⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace NativeMixedCorrelation

variable {d : ℕ} {m p : ℝ} {N : ℕ} [NeZero N] {f : ZMod N → ℂ}
  (M : NativeMixedCorrelation (d + 2) N m f)
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)

noncomputable def mixedResidualRowFactor (b : (MixedMiddleCorner d → Fin W.outputDim))
    (h : ZMod N) (x : Unit → ℤ) : ℂ :=
  M.residualMultiplier h x * star (W.mixedMiddleTensor b ![(h.val : ℤ), x ()])

theorem mixedResidualRowFactor_norm (b : (MixedMiddleCorner d → Fin W.outputDim))
    (h : ZMod N) (x : Unit → ℤ) : ‖M.mixedResidualRowFactor W b h x‖ ≤ 1 := by
  rw [mixedResidualRowFactor, norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_right (M.residualMultiplier_norm h x)
    (norm_nonneg _)).trans (by
      simpa only [one_mul] using W.mixedMiddleTensor_norm _ _)

theorem mixedPrimitiveRow_cross_residual (a : Fin W.outputDim × Fin W.outputDim)
    (b : (MixedMiddleCorner d → Fin W.outputDim)) (h n : ZMod N) :
    M.mixedPrimitiveRow W a b h n =
      (W.mixedPrimitiveFactor f a.1 n * star (W.mixedPrimitiveFactor f a.2 (n + h))) *
        star (M.mixedResidualRowFactor W b h (fun _ => (n.val : ℤ))) := by
  simp only [mixedPrimitiveRow, mixedResidualRowFactor, star_mul, star_star]
  ring

theorem exists_mixedResidualRowFactor_expansion (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {m p : ℝ} {N : ℕ} [NeZero N] {f : ZMod N → ℂ}
      (M : NativeMixedCorrelation (d + 2) N m f)
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)
      (b : (MixedMiddleCorner d → Fin W.outputDim)) (h : ZMod N),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (d + 1) ((m + p + C) ^ C)
        (M.mixedResidualRowFactor W b h)) := by
  obtain ⟨A, _, hmiddle⟩ := NativeMultidegreeNilcharacter.exists_mixedMiddleTensor_row_expansion d
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro m p N _ f M W b h
  have hm : 0 ≤ m := (Nat.cast_nonneg M.mixed.dim).trans M.mixed.complexity.1.1
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let t := m + p + (m + p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmt : m ≤ t := by
    have hpow : 0 ≤ (m + p + A) ^ A := by positivity
    dsimp [t]
    linarith
  have hAt : (p + A) ^ A ≤ t := by
    apply (pow_le_pow_left₀ (by positivity) (show p + A ≤ m + p + A by linarith) A).trans
    exact le_add_of_nonneg_left (add_nonneg hm hp)
  obtain ⟨F⟩ := hmul ht ((Classical.choice (M.residualMultiplier_expansion h)).mono hmt)
    ((Classical.choice (hmiddle W h.val b)).conjugate.mono hAt)
  have hcost : (t + B) ^ B ≤ (m + p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget (m + p) (add_nonneg hm hp)
  exact ⟨F.mono hcost⟩

end NativeMixedCorrelation

theorem exists_mixed_residual_cross_rows (d : ℕ) {I : ℕ} (hI : CyclicNativeInverse (d + 2) I) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
      ∃ a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim,
      ∃ b : (MixedMiddleCorner d → Fin W.mixedIntegrationRoot.outputDim),
        Nonempty (NativeMeanRowCorrelation (fun _ : Fin 2 => 1) (d + 2) ((p + C) ^ C)
          (fun h n : ZMod N => ![(h.val : ℤ), (n.val : ℤ)])
          (fun h n =>
            (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.1 n *
              star (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.2 (n + h))) *
                star (M.mixedResidualRowFactor W.mixedIntegrationRoot b h (fun _ => (n.val : ℤ))))) ∧
        (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (d + 1) ((p + C) ^ C)
          (M.mixedResidualRowFactor W.mixedIntegrationRoot b h))) ∧
        (∀ h x, ‖M.mixedResidualRowFactor W.mixedIntegrationRoot b h x‖ ≤ 1) := by
  obtain ⟨A, _, hrows⟩ := exists_mixed_primitive_rows d hI
  obtain ⟨B, _, hfactor⟩ := NativeMixedCorrelation.exists_mixedResidualRowFactor_expansion d
  let n := mixedRootTensorExponent d
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (Polynomial.C (n + 2) * (U + 1) + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let u := (p + A) ^ A
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + (((n : ℝ) + 2) * (u + 1) + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, U, u, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  obtain ⟨q, hq, hqu, M, W, a, b, ⟨V⟩⟩ :=
    hrows hp ((Real.exp_le_exp.mpr huC).trans hN) f hf hGowers
  have hcost : (q + tensorPowerBudget (mixedRootTensorExponent d) q + B) ^ B ≤ (p + C) ^ C := by
    apply le_trans _ ((le_add_of_nonneg_left hu).trans hsum)
    apply pow_le_pow_left₀ (by unfold tensorPowerBudget; positivity)
    simp only [tensorPowerBudget]
    have hm := mul_le_mul_of_nonneg_left (show q + 1 ≤ u + 1 by dsimp [u]; linarith)
      (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    change q + ((n : ℝ) + 1) * (q + 1) + B ≤ ((n : ℝ) + 2) * (u + 1) + B
    nlinarith
  have heq : M.mixedPrimitiveRow W.mixedIntegrationRoot a b =
      (fun h n =>
        (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.1 n *
          star (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.2 (n + h))) *
            star (M.mixedResidualRowFactor W.mixedIntegrationRoot b h (fun _ => (n.val : ℤ)))) := by
    funext h n
    exact M.mixedPrimitiveRow_cross_residual W.mixedIntegrationRoot a b h n
  refine ⟨q, hq, hqu.trans huC, M, W, a, b, ⟨heq ▸ V.mono huC⟩, ?_, ?_⟩
  · intro h
    exact ⟨(Classical.choice (hfactor M W.mixedIntegrationRoot b h)).mono hcost⟩
  · intro h x
    exact M.mixedResidualRowFactor_norm W.mixedIntegrationRoot b h x

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff

theorem exists_mixed_primitive_gowers (d : ℕ) {I : ℕ} (hI : CyclicNativeInverse (d + 2) I) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) q,
        ∃ i : Fin W.outputDim,
          Real.exp (-((p + C) ^ C)) ≤ gowersNorm (d + 3) (W.mixedPrimitiveFactor f i) := by
  obtain ⟨A, _, hrows⟩ := exists_mixed_residual_cross_rows d hI
  obtain ⟨B, _, hcross⟩ := RationalFilteredNilmanifold.exists_gowers_of_residual_cross_rows (d + 2) (by omega)
  let n := mixedRootTensorExponent d
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + Polynomial.C (n + 1) * (U + 1) + (U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let u := (p + A) ^ A
  let v := (u + B) ^ B
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have htotal : u + ((n : ℝ) + 1) * (u + 1) + v ≤ (p + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget p hp
  have hr : 0 ≤ ((n : ℝ) + 1) * (u + 1) := by positivity
  have huC : u ≤ (p + C) ^ C := by linarith
  have hvC : v ≤ (p + C) ^ C := by linarith
  obtain ⟨q, hq, hqu, M, W, a, b, ⟨V⟩, hR, hRnorm⟩ :=
    hrows hp ((Real.exp_le_exp.mpr huC).trans hN) f hf hGowers
  have hc := hcross V.model V.test hu V.complexity
    ((Real.exp_le_exp.mpr hvC).trans hN)
    (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.1) (W.mixedIntegrationRoot.mixedPrimitiveFactor f a.2)
    (M.mixedResidualRowFactor W.mixedIntegrationRoot b)
    (W.mixedIntegrationRoot.mixedPrimitiveFactor_norm f hf a.1)
    (W.mixedIntegrationRoot.mixedPrimitiveFactor_norm f hf a.2)
    (fun h n => hRnorm h (fun _ => (n.val : ℤ))) hR V.correlation
  have hroot : 0 ≤ tensorPowerBudget (mixedRootTensorExponent d) q := by unfold tensorPowerBudget; positivity
  have hrootC : tensorPowerBudget (mixedRootTensorExponent d) q ≤ (p + C) ^ C := by
    have hm := mul_le_mul_of_nonneg_left (show q + 1 ≤ u + 1 by dsimp [u]; linarith)
      (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    change ((n : ℝ) + 1) * (q + 1) ≤ (p + C) ^ C
    linarith
  exact ⟨tensorPowerBudget (mixedRootTensorExponent d) q, hroot, hrootC, W.mixedIntegrationRoot, a.2,
    (Real.exp_le_exp.mpr (neg_le_neg hvC)).trans hc⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.MixedPrimitiveNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_mixed_diagonal_niltest {d : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p) (i : Fin W.outputDim) :
    ∃ T : W.model.Niltest (fun _ : Unit => 1), T.normBound = 1 ∧ T.ComplexityLE (p + 4) ∧
      ∀ n : ℤ, T.eval (fun _ => n) = W.eval i (fun _ => n) := by
  obtain ⟨T, hT, hcomplexity, heval⟩ := W.exists_linear_niltest i
    (fun _ => { toFun := fun x : Unit → ℤ => x (), map_zero' := rfl, map_add' := fun _ _ => rfl })
  exact ⟨T, hT, hcomplexity, fun n => heval (fun _ => n)⟩

theorem exists_mixed_primitive_niltest_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p,
      ∀ i : Fin W.outputDim, ∀ g ∈ nativeCyclicFunctions (d + 2) N p,
      (fun n : ZMod N => star (W.eval i (fun _ => (n.val : ℤ))) * g n) ∈
        nativeCyclicFunctions (d + 3) N ((p + C) ^ C) := by
  obtain ⟨A, _, hproduct⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let R := 2 * X + (X + 2) ^ 2 + 7
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp W i g ⟨G⟩
  have hdegree : (∑ _ : MixedReplicatedIndex (d + 2), (1 : ℕ)) = d + 3 := mixedReplicated_totalDegree (d + 1)
  have hraise : d + 2 ≤ ∑ _ : MixedReplicatedIndex (d + 2), (1 : ℕ) := by omega
  obtain ⟨T, hTnorm, hT, hTeval⟩ := W.exists_mixed_diagonal_niltest i
  let r := 2 * p + (p + 2) ^ 2 + 7
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p + 4 ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 2)]
  have hGr : raisedNiltestBudget p ≤ r := by dsimp [raisedNiltestBudget, r]; linarith
  let K : Bool → Type := BoolLieFamily W.L G.L
  let dims : Bool → ℕ := fun b => Bool.rec G.dim W.dim b
  let models : ∀ b, RationalFilteredNilmanifold (K b) (∑ _ : MixedReplicatedIndex (d + 2), 1) (dims b) := fun b => by
    cases b
    · exact G.model.raiseStep hraise
    · exact W.model
  let tests : ∀ b, (models b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact G.test.raiseStep hraise
    · exact T.conjugate
  have htests : ∀ b, (tests b).ComplexityLE r := by
    intro b
    cases b
    · exact (G.test.raiseStep_complexity hraise hp G.complexity).mono hGr
    · exact hT.mono hpr
  have hcap : ∀ b, (tests b).normBound ≤ 1 := by
    intro b
    cases b
    · exact G.norm
    · exact hTnorm.le
  have hcard : (Fintype.card Bool : ℝ) ≤ r := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis models)
  let S := RationalFilteredNilmanifold.unitBoundedPiNiltest models tests hr hcard htests hcap
  have hcost : productNiltestBudget r ≤ (p + C) ^ C := by
    apply (hproduct r hr).trans
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have H : Nonempty (NativeCyclicModel (∑ _ : MixedReplicatedIndex (d + 2), 1) N ((p + C) ^ C)
      (fun n : ZMod N => star (W.eval i (fun _ => (n.val : ℤ))) * g n)) := by
    refine ⟨{
      L := ∀ b, K b
      dim := _
      model := RationalFilteredNilmanifold.pi models
      test := S
      norm := le_rfl
      complexity := (RationalFilteredNilmanifold.unitBoundedPiNiltest_complexity
        models tests hr hcard htests hcap).mono hcost
      eval := ?_ }⟩
    intro n
    change _ = S.eval (fun _ => (n.val : ℤ))
    rw [RationalFilteredNilmanifold.unitBoundedPiNiltest_eval, Fintype.prod_bool]
    change _ = star (T.eval (fun _ => (n.val : ℤ))) *
      (G.test.raiseStep hraise).eval (fun _ => (n.val : ℤ))
    rw [hTeval, RationalFilteredNilmanifold.Niltest.raiseStep_eval, G.eval n]
    rfl
  change Nonempty (NativeCyclicModel (d + 3) N ((p + C) ^ C) _)
  simpa only [hdegree] using H

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AxisCompression
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def normalizedAxisProduct {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (c : ℝ) (y : G) : ℝ := axisProduct f t y / c ^ n

theorem orderedProduct_normalized_telescope (n : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (∏ i, x i) / c ^ n - 1 =
      ∑ i, (c ^ i.val / c ^ n) * (x i - c) * orderedProductTail x i := by
  calc
    _ = ((∏ i, x i) - c ^ n) / c ^ n := by rw [sub_div, div_self (pow_ne_zero n hc)]
    _ = (∑ i, c ^ i.val * (x i - c) * orderedProductTail x i) / c ^ n := by
      rw [orderedProduct_telescope]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem normalizedAxisProduct_tested_le {G : Type*} [Add G] [Fintype G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (c : ℝ) (hc : 1 ≤ c)
    (T : G → ℝ) {error : ℝ} (herror : 0 ≤ error)
    (hinsert : ∀ i, (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * T y) ≤ error) :
    (𝔼 y, (normalizedAxisProduct f t c y - 1) * T y) ≤ (n : ℝ) * error := by
  have hc0 : 0 < c := by linarith
  have hpoint (y) : (normalizedAxisProduct f t c y - 1) * T y =
      ∑ i, (c ^ i.val / c ^ n) * ((f i (y + t i) - c) * axisSuffix f t i y * T y) := by
    rw [normalizedAxisProduct, axisProduct, orderedProduct_normalized_telescope n _ c hc0.ne', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (c ^ i.val / c ^ n) * (f i (y + t i) - c) *
      orderedProductTail (fun j => f j (y + t j)) i * T y = _
    unfold axisSuffix
    ring
  calc
    _ = ∑ i, (c ^ i.val / c ^ n) *
        (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * T y) := by
      simp only [hpoint, Finset.expect_sum_comm, ← Finset.mul_expect]
    _ ≤ ∑ _i : Fin n, error := by
      apply Finset.sum_le_sum
      intro i _
      have hcoeff0 : 0 ≤ c ^ i.val / c ^ n := div_nonneg (pow_nonneg hc0.le _) (pow_nonneg hc0.le _)
      have hcoeff1 : c ^ i.val / c ^ n ≤ 1 :=
        (div_le_one (pow_pos hc0 n)).mpr (pow_le_pow_right₀ hc (Nat.le_of_lt i.isLt))
      exact (mul_le_mul_of_nonneg_left (hinsert i) hcoeff0).trans
        (mul_le_of_le_one_left herror hcoeff1)
    _ = _ := by simp

theorem normalizedAxisProduct_bounds {G : Type*} [Add G] {n : ℕ} {p c : ℝ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (hc : 1 ≤ c) (y : G) :
    0 ≤ normalizedAxisProduct f t c y ∧ normalizedAxisProduct f t c y ≤ Real.exp ((n : ℝ) * p) := by
  have hnonneg := axisProduct_nonneg f (fun i y => (hf i y).1) t y
  refine ⟨div_nonneg hnonneg (pow_nonneg (by linarith) _), ?_⟩
  exact (div_le_self hnonneg (one_le_pow₀ hc)).trans (axisProduct_le_exp f hf t y)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_native_cyclic_small_modulus_correlation (s : ℕ) (hs : 1 ≤ s)
    {N : ℕ} [NeZero N] {p q : ℝ}
    (hN : (N : ℝ) ≤ Real.exp q) (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hGowers : Real.exp (-p) ≤ gowersNorm (s + 1) f) :
    ∃ g ∈ nativeCyclicFunctions s N 211,
      Real.exp (-(((2 ^ (s + 1) : ℕ) : ℝ) * p + q)) ≤ ‖𝔼 n, f n * star (g n)‖ := by
  have hmass : Real.exp (-(((2 ^ (s + 1) : ℕ) : ℝ) * p)) ≤
      ∑ χ : AddChar (ZMod N) ℂ, ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = Real.exp (-p) ^ (2 ^ (s + 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ gowersNorm (s + 1) f ^ (2 ^ (s + 1)) :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hGowers _
      _ ≤ 𝔼 n, ‖f n‖ := gowersNorm_pow_le_mean_norm s f hf
      _ ≤ _ := mean_norm_le_fourier_sum f
  obtain ⟨χ, hχ⟩ := exists_large_nonnegative_weighted_term
    (fun _ : AddChar (ZMod N) ℂ => (1 : ℝ)) (fun χ => ‖finiteFourierCoeff f χ‖)
    (fun _ => by norm_num) (fun _ => norm_nonneg _) (Real.exp_pos _) (Real.exp_pos q)
    (by simpa using hN) (by simpa only [one_mul] using hmass)
  have hcorr : Real.exp (-(((2 ^ (s + 1) : ℕ) : ℝ) * p + q)) ≤
      ‖finiteFourierCoeff f χ‖ := by
    have heq : Real.exp (-(((2 ^ (s + 1) : ℕ) : ℝ) * p)) / Real.exp q =
        Real.exp (-(((2 ^ (s + 1) : ℕ) : ℝ) * p + q)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rwa [heq] at hχ
  obtain ⟨T, hTnorm, hT, hTeval⟩ := exists_cyclic_character_niltest χ
  refine ⟨fun n => χ n, ⟨{
    L := RationalTorus.Algebra 1
    dim := 1
    model := (RationalTorus.nilmanifold 1).raiseStep hs
    test := T.raiseStep hs
    norm := hTnorm
    complexity := ?_
    eval := ?_ }⟩, hcorr⟩
  · have hh := T.raiseStep_complexity hs (by norm_num) hT
    convert hh using 1
    norm_num [raisedNiltestBudget]
  · intro n
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_evalCyclic]
    exact (hTeval n).symm

end Erdos3

end

section

universe u

namespace Erdos3

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_adapted_basis_of_shift_failure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p epsilon : ℝ}, 0 ≤ p →
      0 ≤ epsilon → epsilon ≤ 1 → ∀ f g J : ZMod N → ℝ,
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p) →
      (¬ ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicNiltestShiftBound.{u} s N p (Real.exp (-p))
          (fun n => f n - (1 + epsilon) * g n) J E) →
      ∃ B : PositiveShiftBasis.{u} s N ((p + C) ^ C) (fun n => f n - (1 + epsilon) * g n) J,
        ∃ weight : Fin B.dim → ℕ, ∀ i, B.model.filtration.layer i =
          Submodule.span ℚ (B.model.basis '' {j | i ≤ weight j}) := by
  obtain ⟨c, _, hbasis⟩ := exists_positive_basis_of_shift_failure s
  obtain ⟨k, _, hadapt⟩ := PositiveShiftBasis.exists_adapted
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C c) ^ c + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro N _ p epsilon hp hepsilon hepsilon1 f g J hf hg hJ hfailure
  obtain ⟨B⟩ := hbasis hp hepsilon hepsilon1 f g J hf hg hJ hfailure
  obtain ⟨B', _, ⟨weight, hweight⟩, _, _, _⟩ := hadapt B
  have hbound : ((p + c) ^ c + k) ^ k ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨B'.mono hbound, weight, hweight⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_mixed_primitive_correlation_large_modulus (d : ℕ) {I : ℕ}
    (hI : CyclicNativeInverse (d + 2) I) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ g ∈ nativeCyclicFunctions (d + 3) N ((p + C) ^ C),
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n, f n * star (g n)‖ := by
  obtain ⟨A, _, hprimitive⟩ := exists_mixed_primitive_gowers d hI
  let B := I
  have hinverse : CyclicNativeInverse (d + 2) B := hI
  obtain ⟨D, _, hmodel⟩ := NativeMultidegreeNilcharacter.exists_mixed_primitive_niltest_budget d
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let V := (U + 2 + Polynomial.C B) ^ B
  let R := U + V + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + V + (R + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let u := (p + A) ^ A
  let v := (u + 2 + B) ^ B
  let r := u + v + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : u + v + (r + D) ^ D ≤ (p + C) ^ C := by
    simpa [X, U, V, R, u, v, r, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (r + D) ^ D := by positivity
  have huC : u ≤ (p + C) ^ C := by linarith
  have hvC : v ≤ (p + C) ^ C := by linarith
  have hmC : (r + D) ^ D ≤ (p + C) ^ C := by linarith
  obtain ⟨q, hq, hqu, W, i, hW⟩ :=
    hprimitive hp ((Real.exp_le_exp.mpr huC).trans hN) f hf hGowers
  obtain ⟨g, ⟨G⟩, hg⟩ := hinverse (by linarith : 2 ≤ u + 2)
    (W.mixedPrimitiveFactor f i) (W.mixedPrimitiveFactor_norm f hf i)
    ((Real.exp_le_exp.mpr (by linarith : -(u + 2) ≤ -u)).trans hW)
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hvr : v ≤ r := by dsimp [r]; linarith
  have hgmodel : g ∈ nativeCyclicFunctions (d + 2) N r :=
    ⟨{ G with complexity := G.complexity.mono hvr }⟩
  have hm := hmodel hr (W.mono hqr) i g hgmodel
  have hm' : (fun n : ZMod N => star (W.eval i (fun _ => (n.val : ℤ))) * g n) ∈
      nativeCyclicFunctions (d + 3) N ((r + D) ^ D) := by
    simpa only [NativeMultidegreeNilcharacter.mono_eval] using hm
  obtain ⟨M⟩ := hm'
  refine ⟨fun n => star (W.eval i (fun _ => (n.val : ℤ))) * g n,
    ⟨{ M with complexity := M.complexity.mono hmC }⟩, ?_⟩
  have heq : (𝔼 n : ZMod N, f n * star (star (W.eval i (fun _ => (n.val : ℤ))) * g n)) =
      𝔼 n : ZMod N, W.mixedPrimitiveFactor f i n * star (g n) := by
    apply Finset.expect_congr rfl
    intro n _
    simp only [NativeMultidegreeNilcharacter.mixedPrimitiveFactor, star_mul, star_star]
    ring
  rw [heq]
  exact (Real.exp_le_exp.mpr (neg_le_neg hvC)).trans hg

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_cyclicNativeInverse_step (d : ℕ) {I : ℕ}
    (hI : CyclicNativeInverse (d + 2) I) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse (d + 3) C := by
  obtain ⟨A, _, hlarge⟩ := exists_mixed_primitive_correlation_large_modulus d hI
  let L := 2 ^ (d + 4)
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C L * X + 211)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  let u := (p + A) ^ A
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hLp : 0 ≤ (L : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
  have hsum : u + (L : ℝ) * p + 211 ≤ (p + C) ^ C := by
    simpa [X, u, Polynomial.eval₂_pow] using hbudget p hp0
  have huC : u ≤ (p + C) ^ C := by linarith
  by_cases hN : Real.exp u ≤ (N : ℝ)
  · obtain ⟨g, ⟨M⟩, hcorr⟩ := hlarge hp0 hN f hf hGowers
    exact ⟨g, ⟨{ M with complexity := M.complexity.mono huC }⟩,
      (Real.exp_le_exp.mpr (neg_le_neg huC)).trans hcorr⟩
  · obtain ⟨g, ⟨M⟩, hcorr⟩ :=
      exists_native_cyclic_small_modulus_correlation (d + 3) (by omega) (not_le.mp hN).le f hf hGowers
    have h211 : (211 : ℝ) ≤ (p + C) ^ C := by linarith
    have hc : (L : ℝ) * p + u ≤ (p + C) ^ C := by linarith
    exact ⟨g, ⟨{ M with complexity := M.complexity.mono h211 }⟩,
      (Real.exp_le_exp.mpr (neg_le_neg hc)).trans hcorr⟩

theorem exists_cyclicNativeInverse_add_two (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse (d + 2) C := by
  induction d with
  | zero => exact exists_cyclicNativeInverse_two
  | succ d ih =>
      obtain ⟨I, _, hI⟩ := ih
      exact exists_cyclicNativeInverse_step d hI

theorem exists_cyclicNativeInverse_ge_two (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse s C := by
  have h : s - 2 + 2 = s := Nat.sub_add_cancel hs
  simpa only [h] using exists_cyclicNativeInverse_add_two (s - 2)

end Erdos3

end

section

namespace Erdos3

theorem exists_cyclicNativeInverse_positive (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse s C := by
  cases s with
  | zero => omega
  | succ s =>
      cases s with
      | zero => exact ⟨2, le_rfl, cyclicNativeInverse_one⟩
      | succ s => exact exists_cyclicNativeInverse_add_two s

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_native_inverse_on_cyclic_encoding (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
      (Q : Finset (σ → ℤ)), Q.Nonempty → ∀ (φ : (σ → ℤ) →+ ℤ),
      ReflectsPairSums ((Int.castAddHom (ZMod N)).comp φ) (Q : Set (σ → ℤ)) →
      (∀ x ∈ Q, 0 ≤ φ x ∧ φ x < (N : ℤ)) →
      ∀ {p q : ℝ}, 2 ≤ p → 0 ≤ q → Real.exp (-q) ≤ (Q.card : ℝ) / (N : ℝ) →
      ∀ f : (σ → ℤ) → ℂ, (∀ x ∈ Q, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) Q f →
      ∃ V : NativeSampleCorrelation (fun _ : σ => 1) s ((p + q + C) ^ C) Q id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_cyclicNativeInverse_positive s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ N _ Q hQ φ hφ hrep p q hp hq hden f hf hGowers
  let ψ : (σ → ℤ) →+ ZMod N := (Int.castAddHom (ZMod N)).comp φ
  let F := imageExtension ψ Q f
  have hF : ∀ y, ‖F y‖ ≤ 1 := imageExtension_norm_le_one ψ Q f hφ.injOn hf
  have hG : Real.exp (-(p + q)) ≤ gowersNorm (s + 1) F :=
    exp_le_gowers_imageExtension s ψ Q hφ f (by simpa only [ZMod.card] using hden) hGowers
  obtain ⟨g, ⟨M⟩, hcorr⟩ := hinverse (by linarith : 2 ≤ p + q) F hF hG
  let T := M.test.linearPullbackHom (fun _ : Unit => φ)
  have heval (x : σ → ℤ) (hx : x ∈ Q) : T.eval x = g (ψ x) := by
    change (M.test.linearPullbackHom (fun _ : Unit => φ)).eval x = g (ψ x)
    rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, M.eval]
    change M.test.eval (fun _ => φ x) = M.test.eval (fun _ => (((φ x : ZMod N).val) : ℤ))
    simp only [ZMod.val_intCast, Int.emod_eq_of_lt (hrep x hx).1 (hrep x hx).2]
  refine ⟨{
    L := M.L
    dim := M.dim
    model := M.model
    test := T
    complexity := M.complexity
    correlation := ?_ }, ?_⟩
  · have hmean : (𝔼 x ∈ Q, f x * star (T.eval x)) =
        (𝔼 x ∈ Q, f x * star (g (ψ x))) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [heval x hx]
    change Real.exp (-((p + q + C) ^ C)) ≤ ‖𝔼 x ∈ Q, f x * star (T.eval x)‖
    rw [hmean]
    exact hcorr.trans (norm_expect_imageExtension_mul_le ψ Q hQ hφ.injOn f (fun y => star (g y)))
  · exact M.norm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_native_detector_of_gowers (s : ℕ) (hs : 1 ≤ s) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {u : ℝ}, 2 ≤ u →
      ∀ (X : Seminorm ℂ (ZMod N → ℂ)) (K M tau : ℝ),
      K / tau ≤ Real.exp u → Real.exp (-u) ≤ tau / M ^ 2 →
      (∀ v : ZMod N → ℂ, (∀ x, ‖v x‖ ≤ 1) →
        Real.exp (-(2 * u)) ≤ X v →
        Real.exp (-((2 * u + 2) ^ A)) ≤ gowersNorm (s + 1) v) →
      NativeModelDetector s N ((u + C) ^ C) X K M
        (Real.exp (-((u + C) ^ C))) tau := by
  obtain ⟨B, _, hinverse⟩ := exists_cyclicNativeInverse_positive s hs
  let Y : Polynomial ℕ := Polynomial.X
  let P := (2 * Y + 2) ^ A + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ u hu X K M tau hcap hthreshold hdetect psi hpsi hlarge
  let v : ZMod N → ℂ := fun x => (Real.exp (-u) : ℂ) * psi x
  have hu0 : 0 ≤ u := by linarith
  have hv : ∀ x, ‖v x‖ ≤ 1 := by
    intro x
    calc
      _ = Real.exp (-u) * ‖psi x‖ := by
        simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-u) * (K / tau) := mul_le_mul_of_nonneg_left (hpsi x) (Real.exp_nonneg _)
      _ ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hXv : X v = Real.exp (-u) * X psi := by
    change X ((Real.exp (-u) : ℂ) • psi) = _
    rw [map_smul_eq_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hnorm : Real.exp (-(2 * u)) ≤ X v := by
    rw [hXv]
    calc
      _ = Real.exp (-u) * Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-u) * (tau / M ^ 2) := mul_le_mul_of_nonneg_left hthreshold (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (Real.exp_nonneg _)
  let q := (2 * u + 2) ^ A + 2
  have hq : 2 ≤ q := by
    dsimp [q]
    have hp := pow_nonneg (by linarith : 0 ≤ 2 * u + 2) A
    linarith
  have hG : Real.exp (-q) ≤ gowersNorm (s + 1) v :=
    (Real.exp_le_exp.mpr (by dsimp [q]; linarith)).trans (hdetect v hv hnorm)
  obtain ⟨g, ⟨G⟩, hg⟩ := hinverse hq v hv hG
  have hcost : (q + B) ^ B ≤ (u + C) ^ C := by
    simpa [Y, P, q, Polynomial.eval₂_pow] using hbudget u hu0
  have hmean : ‖𝔼 x, v x * star (g x)‖ = Real.exp (-u) * ‖𝔼 x, psi x * star (g x)‖ := by
    have heq : (𝔼 x, v x * star (g x)) = (Real.exp (-u) : ℂ) * (𝔼 x, psi x * star (g x)) := by
      simp only [v, Finset.mul_expect, mul_assoc]
    rw [heq, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hc : Real.exp (-u) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨g, ⟨{ G with complexity := G.complexity.mono hcost }⟩, ?_⟩
  apply (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans
  apply hg.trans
  rw [hmean]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

end Erdos3

end

section

namespace Erdos3.PositiveShiftBasis

universe u

theorem exists_testingFamily_native_detectors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N q a J) {u : ℝ}, 2 ≤ u → q + 2 ≤ u →
      ∀ (W : ZMod N → ℂ), (∀ x, ‖W x‖ ≤ Real.exp u) →
      ∀ K M tau : ℝ, K / tau ≤ Real.exp u → Real.exp (-u) ≤ tau / M ^ 2 →
      NativeModelDetector (s + 1) N ((u + C) ^ C)
        (shiftTestingSeminorm W B.testingFamily) K M (Real.exp (-((u + C) ^ C))) tau ∧
      NativeModelDetector (s + 1) N ((u + C) ^ C)
        (shiftTestingSeminorm W (translatedTestFamily B.testingFamily))
        K M (Real.exp (-((u + C) ^ C))) tau := by
  obtain ⟨A, _, hGowers⟩ := exists_testingFamily_gowers_detection.{u} s
  obtain ⟨C, hC, hnative⟩ := exists_native_detector_of_gowers (s + 1) (by omega) A
  refine ⟨C, hC, ?_⟩
  intro N _ q a J B u hu hqu W hW K M tau hcap hthreshold
  have hW₂ (x) : ‖W x‖ ≤ Real.exp (2 * u) :=
    (hW x).trans (Real.exp_le_exp.mpr (by linarith))
  constructor
  · apply hnative hu (shiftTestingSeminorm W B.testingFamily) K M tau hcap hthreshold
    intro v hv hlarge
    exact (hGowers B (by linarith) (by linarith) v W hv hW₂).1 hlarge
  · apply hnative hu (shiftTestingSeminorm W (translatedTestFamily B.testingFamily))
      K M tau hcap hthreshold
    intro v hv hlarge
    exact (hGowers B (by linarith) (by linarith) v W hv hW₂).2 hlarge

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open NativeModelingNumerics

universe u

theorem exists_bounded_testingFamily_native_detectors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N q a J) {p : ℝ}, 2 ≤ p → q ≤ p →
      ∀ b : ZMod N → ℂ, (∀ x, ‖b x‖ ≤ Real.exp p) →
      ∃ p₁ p₂ beta₁ beta₂ : ℝ,
        p ≤ (p + C) ^ C ∧ 2 ≤ p₁ ∧ 2 ≤ p₂ ∧ p₁ ≤ (p + C) ^ C ∧ p₂ ≤ (p + C) ^ C ∧
        0 < beta₁ ∧ 0 < beta₂ ∧
        2 / beta₁ ≤ Real.exp ((p + C) ^ C) ∧ 2 / beta₂ ≤ Real.exp ((p + C) ^ C) ∧
        (1 + 4 * Real.exp p ^ 2 /
          (beta₁ ^ 2 * (Real.exp (-(2 * q + 2)) / 4) ^ 2)) *
        (1 + 4 / (beta₂ ^ 2 *
          (Real.exp (-(2 * q + 2)) * beta₁ / 8) ^ 2)) ≤ Real.exp ((p + C) ^ C) ∧
        NativeModelDetector (s + 1) N p₁ (shiftTestingSeminorm b B.testingFamily)
          (Real.exp p) (Real.exp (p + 2)) beta₁ (Real.exp (-(2 * q + 2)) / 4) ∧
        (∀ f ∈ nativeCyclicFunctions (s + 1) N p₁,
          NativeModelDetector (s + 1) N p₂
            (shiftTestingSeminorm f (translatedTestFamily B.testingFamily))
            1 (Real.exp p) beta₂ (Real.exp (-(2 * q + 2)) * beta₁ / 8)) := by
  obtain ⟨D, hD, hdetector⟩ := exists_testingFamily_native_detectors.{u} s
  let Y : Polynomial ℕ := Polynomial.X
  let R := (8 * Y + 8 + Polynomial.C D) ^ D
  let S := (8 * Y + 8 + R + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (1000 * (Y + S + 2))
  refine ⟨C, hC, ?_⟩
  intro N _ q a J B p hp hqp b hb
  let u₁ := 8 * p + 8
  let p₁ := (u₁ + D) ^ D
  let p₂ := (u₁ + p₁ + D) ^ D
  have hp0 : 0 ≤ p := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hu₁ : 2 ≤ u₁ := by dsimp [u₁]; linarith
  have hbase : 1 ≤ u₁ + D := by linarith
  have hp₁base : u₁ + D ≤ p₁ := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by omega : 1 ≤ D)
  have hp₁ : 2 ≤ p₁ := by linarith
  have hp₁₂ : p₁ ≤ p₂ := by
    change (u₁ + (D : ℝ)) ^ D ≤ (u₁ + p₁ + D) ^ D
    exact pow_le_pow_left₀ (by linarith) (by linarith) D
  have hp₂ : 2 ≤ p₂ := hp₁.trans hp₁₂
  have hq : 0 ≤ q := (Nat.cast_nonneg B.dim).trans B.geometry.1
  have hcost : 1000 * (p + p₂ + 2) ≤ (p + C) ^ C := by
    simpa [Y, R, S, p₁, p₂, u₁, Polynomial.eval₂_pow] using hbudget p hp0
  have hpcost : p ≤ (p + C) ^ C := by linarith
  have hp₁cost : p₁ + 2 ≤ (p + C) ^ C := by linarith
  have hp₂cost : p₂ + 2 ≤ (p + C) ^ C := by linarith
  obtain ⟨hcap₁, hthreshold₁, hcap₂, hthreshold₂⟩ :=
    sequential_thresholds (r := p₁) hp hqp
  refine ⟨p₁, p₂, Real.exp (-p₁), Real.exp (-p₂), hpcost, hp₁, hp₂,
    by linarith, by linarith, Real.exp_pos _, Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (coefficient_bound p₁).trans (Real.exp_le_exp.mpr hp₁cost)
  · exact (coefficient_bound p₂).trans (Real.exp_le_exp.mpr hp₂cost)
  · exact (length_product_bound hp hq hqp (by linarith) hp₁₂).trans (Real.exp_le_exp.mpr hcost)
  · exact (hdetector B hu₁ (by dsimp [u₁]; linarith) b
      (fun x => (hb x).trans (Real.exp_le_exp.mpr (by dsimp [u₁]; linarith)))
      (Real.exp p) (Real.exp (p + 2)) (Real.exp (-(2 * q + 2)) / 4)
      hcap₁ hthreshold₁).1
  · intro f hf
    have hu₂ : 2 ≤ u₁ + p₁ := by linarith
    have hfunit (x) : ‖f x‖ ≤ Real.exp (u₁ + p₁) :=
      (nativeCyclicFunctions_norm hf x).trans (Real.one_le_exp_iff.mpr (by linarith))
    exact (hdetector B hu₂ (by dsimp [u₁]; linarith) f hfunit
      1 (Real.exp p) (Real.exp (-(2 * q + 2)) * Real.exp (-p₁) / 8)
      hcap₂ hthreshold₂).2

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

universe u

theorem CyclicNiltestUpperComparison.mono_budget
    {degree N : ℕ} [NeZero N] {P Q epsilon delta : ℝ} {f g : ZMod N → ℝ}
    (h : CyclicNiltestUpperComparison.{u} degree N Q epsilon f g)
    (hPQ : P ≤ Q) (hdelta : epsilon ≤ delta) :
    CyclicNiltestUpperComparison.{u} degree N P delta f g := by
  intro L _ _ s dim _ _ _ _ D hs T hT hcomp
  exact (h D hs T hT (hcomp.mono hPQ)).trans hdelta

theorem cyclic_difference_norm_bound {N : ℕ} [NeZero N] {p epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) (x : ZMod N) :
    ‖((f x - (1 + epsilon) * g x : ℝ) : ℂ)‖ ≤ Real.exp (p + 2) := by
  have hm0 : 0 ≤ (1 + epsilon) * g x := mul_nonneg (by linarith) (hg x).1
  have hm : (1 + epsilon) * g x ≤ 2 * Real.exp p :=
    (mul_le_mul_of_nonneg_right (by linarith : 1 + epsilon ≤ 2) (hg x).1).trans
      (mul_le_mul_of_nonneg_left (hg x).2 (by norm_num))
  have hnorm : |f x - (1 + epsilon) * g x| ≤ 2 * Real.exp p := by
    rw [abs_le]
    constructor <;> linarith [(hf x).1, (hf x).2, Real.exp_pos p]
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply hnorm.trans
  exact NativeModelingNumerics.mul_exp_le_exp
    (by linarith [Real.add_one_le_exp (2 : ℝ)]) le_rfl

namespace PositiveShiftBasis

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_bounded_native_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {f g J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f n - (1 + epsilon) * g n) J)
      (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Odd N → Real.exp ((p + C) ^ C) ≤ N →
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} (s + 2) N ((p + C) ^ C)
        (Real.exp (-((p + C) ^ C))) f g → False := by
  obtain ⟨D, _, hdetectors⟩ := exists_bounded_testingFamily_native_detectors (s + 1)
  obtain ⟨E, _, hcontra⟩ := exists_native_detector_contradiction s c hc hepsilon hepsilon1 hshift
  let Y : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Y + Polynomial.C D) ^ D + Polynomial.C E) ^ E)
  refine ⟨C, hC, ?_⟩
  intro N _ q f g J B w hw p hp hqp hodd hN hf hg hJ hcompare
  have hJnorm (x) : ‖(J x : ℂ)‖ ≤ Real.exp p := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hJ x).1] using (hJ x).2
  obtain ⟨p₁, p₂, beta₁, beta₂, hpwide, hp₁, hp₂, hp₁wide, hp₂wide,
    hbeta₁, hbeta₂, hcoeff₁, hcoeff₂, hlength, hdet₁, hdet₂⟩ :=
    hdetectors B hp hqp (fun x => (J x : ℂ)) hJnorm
  have hcost : ((p + D) ^ D + E) ^ E ≤ (p + C) ^ C := by
    simpa [Y, Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hcap (v : ZMod N → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp p) :
      ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp ((p + D) ^ D) :=
    fun x => ⟨(hv x).1, (hv x).2.trans (Real.exp_le_exp.mpr hpwide)⟩
  exact hcontra B w hw (hp.trans hpwide) hp₁ hp₂ (hqp.trans hpwide) hp₁wide hp₂wide
    (Real.exp_pos _) (Real.exp_pos _) hbeta₁ hbeta₂
    (cyclic_difference_norm_bound hepsilon hepsilon1 f g hf hg) hJnorm
    hcoeff₁ hcoeff₂ hlength hdet₁ hdet₂ hodd
    ((Real.exp_le_exp.mpr hcost).trans hN) (hcap f hf) (hcap g hg) (hcap J hJ)
    (hcompare.mono_budget hcost (Real.exp_le_exp.mpr (neg_le_neg hcost)))

end PositiveShiftBasis
end Erdos3

end

section

namespace Erdos3

theorem exists_cyclicShiftComparison_step (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicShiftComparison.{0} (s + 2) epsilon C := by
  obtain ⟨A, _, hextract⟩ := exists_adapted_basis_of_shift_failure.{0} (s + 1)
  obtain ⟨B, _, hcontra⟩ :=
    PositiveShiftBasis.exists_bounded_native_contradiction s c hc hepsilon hepsilon1 hshift
  let Y : Polynomial ℕ := Polynomial.X
  let R := Y + (Y + Polynomial.C A) ^ A + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((R + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hodd hN f g J hf hg hJ hcompare
  by_contra hfailure
  obtain ⟨basis, w, hw⟩ := hextract (by linarith) hepsilon.le hepsilon1.le f g J hf hg hJ hfailure
  let q := (p + A) ^ A
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hcost : (r + B) ^ B ≤ (p + 2) ^ C := by
    simpa [Y, R, q, r, Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hcap (v : ZMod N → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp p) :
      ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp r :=
    fun x => ⟨(hv x).1, (hv x).2.trans (Real.exp_le_exp.mpr hpr)⟩
  exact hcontra basis w hw hr hqr hodd ((Real.exp_le_exp.mpr hcost).trans hN)
    (hcap f hf) (hcap g hg) (hcap J hJ)
    (hcompare.mono_budget hcost (Real.exp_le_exp.mpr (neg_le_neg hcost)))

theorem exists_cyclicShiftComparison_succ (s : ℕ) :
    ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
      ∃ C : ℕ, 2 ≤ C ∧ CyclicShiftComparison.{0} (s + 1) epsilon C := by
  induction s with
  | zero =>
    intro epsilon hepsilon hepsilon1
    exact exists_degree_one_cyclicShiftComparison hepsilon hepsilon1
  | succ s ih =>
    intro epsilon hepsilon hepsilon1
    obtain ⟨c, hc, hshift⟩ := ih (epsilon / 2) (by linarith) (by linarith)
    exact exists_cyclicShiftComparison_step s c hc hepsilon hepsilon1 hshift

theorem exists_cyclicShiftComparison_positive (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicShiftComparison.{0} s epsilon C := by
  cases s with
  | zero => omega
  | succ s => exact exists_cyclicShiftComparison_succ s epsilon hepsilon hepsilon1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def CyclicTranslatedNiltestShiftBound (degree N : ℕ) [NeZero N]
    (p error : ℝ) (a J : ZMod N → ℝ) (E : Finset (ZMod N)) : Prop :=
  ∀ h ∉ E, ∀ f : ZMod N → ℝ, PositiveCyclicNiltest.{0} degree N p f →
    ∀ b : ZMod N, (𝔼 x, a x * J (x + h) * f (b + x)) ≤ error

theorem exists_cyclicShiftComparison_translated (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 2 ≤ p → Odd N →
      Real.exp ((p + 2) ^ C) ≤ N → ∀ f g J : ZMod N → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) →
      (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C) (Real.exp (-((p + 2) ^ C))) f g →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicTranslatedNiltestShiftBound (s - 1) N p (Real.exp (-p))
          (fun x => f x - (1 + epsilon) * g x) J E := by
  obtain ⟨c, hc, hshift⟩ := exists_cyclicShiftComparison_positive s hs hepsilon hepsilon1
  obtain ⟨D, _, htesting⟩ := exists_translated_shift_testing_bound 1
  let Y : Polynomial ℕ := Polynomial.X
  let Q := 8 * Y + 8
  let B := (Q + Polynomial.C D) ^ D
  let R := B + Q + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((R + 2) ^ c)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hodd hN f g J hf hg hJ hcompare
  let q := 8 * p + 8
  let b₀ := (q + D) ^ D
  let r := b₀ + q + 10
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hb : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := hpq.trans hqr
  have hr : 2 ≤ r := hp.trans hpr
  have hrr : r ≤ (r + 2) ^ c := le_power_budget (by linarith) (by omega)
  have hcost : (r + 2) ^ c ≤ (p + 2) ^ C := by
    simpa [Y, Q, B, R, q, b₀, r, Polynomial.eval₂_pow] using hbudget p hp0
  have hNr : Real.exp ((r + 2) ^ c) ≤ N := (Real.exp_le_exp.mpr hcost).trans hN
  have hcap (v : ZMod N → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp p) :
      ∀ x, 0 ≤ v x ∧ v x ≤ Real.exp r :=
    fun x => ⟨(hv x).1, (hv x).2.trans (Real.exp_le_exp.mpr hpr)⟩
  obtain ⟨E, hE, hbound⟩ := hshift N r hr hodd hNr f g J (hcap f hf) (hcap g hg) (hcap J hJ)
    (hcompare.mono_budget hcost (Real.exp_le_exp.mpr (neg_le_neg hcost)))
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hpr)) (Nat.cast_nonneg _)), ?_⟩
  intro h hh T hT b
  have hweight (x) : |(f x - (1 + epsilon) * g x) * J (x + h)| ≤ Real.exp (2 * p + 2) := by
    have hd := cyclic_difference_norm_bound hepsilon hepsilon1 f g hf hg x
    rw [Complex.norm_real, Real.norm_eq_abs] at hd
    rw [abs_mul, abs_of_nonneg (hJ (x + h)).1]
    calc
      _ ≤ Real.exp (p + 2) * Real.exp p := mul_le_mul hd (hJ (x + h)).2 (hJ (x + h)).1 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hinv : 1 / Real.exp (-q) ≤ Real.exp ((q + 2) ^ (1 : ℕ)) := by
    rw [Real.exp_neg, one_div, inv_inv, pow_one]
    exact Real.exp_le_exp.mpr (by linarith)
  have htest := htesting hq (Real.exp_pos (-q)) hinv
    (by dsimp [r, b₀]; linarith : (q + D) ^ D ≤ r) (Real.exp_nonneg (-r))
    (Real.exp_nonneg (2 * p + 2)) (fun x => f x - (1 + epsilon) * g x) J E
    hbound h hh hweight T (hT.mono le_rfl hpq) b
  apply htest.trans
  exact translated_shift_error_bound hp hb ((Real.exp_le_exp.mpr hrr).trans hNr)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem exists_axis_compression (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N n : ℕ} [NeZero N] {p r g : ℝ},
      0 ≤ p → 2 ≤ r → p ≤ r → (n : ℝ) * p ≤ r → 1 ≤ g → g ≤ Real.exp r →
      Odd N → Real.exp ((r + 2) ^ C) ≤ N →
      ∀ f : Fin n → ZMod N → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ Real.exp p) →
      (∀ i, CyclicNiltestUpperComparison.{0} s N ((r + 2) ^ C)
        (Real.exp (-((r + 2) ^ C))) (f i) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ (n : ℝ) * Real.exp (-r) * (N : ℝ) ^ n ∧
        (∀ t y, 0 ≤ normalizedAxisProduct f t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct f t ((1 + epsilon) * g) y ≤ Real.exp ((n : ℝ) * p)) ∧
        ∀ t, t ∉ S → CyclicNiltestUpperComparison.{0} (s - 1) N r
          ((n : ℝ) * Real.exp (-r)) (normalizedAxisProduct f t ((1 + epsilon) * g)) (fun _ => 1) := by
  classical
  obtain ⟨C, hC, hshift⟩ := exists_cyclicShiftComparison_translated s hs hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro N n _ p r g hp hr hpr hnpr hg hgb hodd hN f hf hcompare
  let c := (1 + epsilon) * g
  have hc : 1 ≤ c := by
    dsimp [c]
    calc
      1 ≤ g := hg
      _ = 1 * g := (one_mul g).symm
      _ ≤ (1 + epsilon) * g := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hex (i : Fin n) (t : Fin n → ZMod N) :
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-r) * N ∧
        CyclicTranslatedNiltestShiftBound (s - 1) N r (Real.exp (-r))
          (fun x => f i x - c) (axisSuffix f t i) E := by
    apply hshift N hr hodd hN (f i) (fun _ => g) (axisSuffix f t i)
    · intro x
      exact ⟨(hf i x).1, (hf i x).2.trans (Real.exp_le_exp.mpr hpr)⟩
    · intro x
      exact ⟨by linarith, hgb⟩
    · intro x
      exact ⟨axisSuffix_nonneg f (fun j y => (hf j y).1) t i x,
        (axisSuffix_le_exp hp f hf t i x).trans (Real.exp_le_exp.mpr hnpr)⟩
    · exact hcompare i
  choose E hE hbound using hex
  let A : Fin n → (Fin n → ZMod N) → Finset (ZMod N) :=
    fun i t => E i (Function.update t i 0)
  have hA (i) (t) : ((A i t).card : ℝ) ≤ Real.exp (-r) * Fintype.card (ZMod N) := by
    simpa only [A, ZMod.card] using hE i (Function.update t i 0)
  have hAi (i) (t) (a : ZMod N) : A i (Function.update t i a) = A i t := by
    simp only [A, Function.update_idem]
  obtain ⟨S, hS, hgood⟩ := exists_coordinate_exception_union A hA hAi
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card, Nat.cast_pow] using hS
  · intro t y
    exact normalizedAxisProduct_bounds f hf t hc y
  · intro t ht L _ _ degree dim _ _ _ _ D hdegree T hT hTc
    let U : ZMod N → ℝ := fun x => (T.evalCyclic N (fun _ => x)).re
    have hU : PositiveCyclicNiltest.{0} (s - 1) N r U :=
      .of_test D hdegree T hT hTc (fun _ => rfl)
    apply normalizedAxisProduct_tested_le f t c hc U (Real.exp_nonneg (-r))
    intro i
    have hi := hgood t ht i
    have hb := hbound i (Function.update t i 0)
    have hJ : axisSuffix f (Function.update t i 0) i = axisSuffix f t i := by
      funext y
      exact axisSuffix_update f t i 0 y
    rw [hJ] at hb
    have hcorr := hb (-(t i)) hi U hU (-(t i))
    have heq : (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * U y) =
        𝔼 x, (f i x - c) * axisSuffix f t i (x + -(t i)) * U (-(t i) + x) := by
      apply Fintype.expect_equiv (Equiv.addRight (t i))
      intro y
      simp [add_assoc, add_comm]
    exact heq.trans_le hcorr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialAxisCompression
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_polynomial_axis_compression (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N n : ℕ} [NeZero N] {p L g : ℝ},
      2 ≤ p → 2 ≤ L → (n : ℝ) ≤ p → 1 ≤ g → g ≤ Real.exp p →
      Odd N → Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ f : Fin n → ZMod N → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ Real.exp p) →
      (∀ i, CyclicNiltestUpperComparison.{0} s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f i) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ Real.exp (-L) * (N : ℝ) ^ n ∧
        (∀ t y, 0 ≤ normalizedAxisProduct f t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct f t ((1 + epsilon) * g) y ≤ Real.exp (p ^ 2)) ∧
        ∀ t, t ∉ S → CyclicNiltestUpperComparison.{0} (s - 1) N L (Real.exp (-L))
          (normalizedAxisProduct f t ((1 + epsilon) * g)) (fun _ => 1) := by
  obtain ⟨c, _, hcompress⟩ := exists_axis_compression s hs hepsilon hepsilon1
  let Y : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (((Y + 2) ^ 2 + 2) ^ c)
  refine ⟨C, hC, ?_⟩
  intro N n _ p L g hp hL hn hg hgb hodd hN f hf hcompare
  let r := (p + L + 2) ^ 2
  have hp0 : 0 ≤ p := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hsum : p + L ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + L)]
  have hpr : p ≤ r := by linarith
  have hLr : L ≤ r := by linarith
  have hp2 : p ^ 2 ≤ r := pow_le_pow_left₀ hp0 (by linarith : p ≤ p + L + 2) 2
  have hnp : (n : ℝ) * p ≤ p ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hn hp0
  have hcost : (r + 2) ^ c ≤ (p + L + 2) ^ C := by
    simpa [Y, r, Polynomial.eval₂_pow] using hbudget (p + L) (by linarith)
  obtain ⟨S, hS, hcap, hgood⟩ := hcompress hp0 (hp.trans hpr) hpr (hnp.trans hp2) hg
    (hgb.trans (Real.exp_le_exp.mpr hpr)) hodd ((Real.exp_le_exp.mpr hcost).trans hN) f hf
    (fun i => CyclicNiltestUpperComparison.mono_budget (hcompare i) hcost
      (Real.exp_le_exp.mpr (neg_le_neg hcost)))
  have hnexp : (n : ℝ) ≤ Real.exp p := hn.trans (by linarith [Real.add_one_le_exp p])
  have herr : (n : ℝ) * Real.exp (-r) ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp p * Real.exp (-r) := mul_le_mul_of_nonneg_right hnexp (Real.exp_nonneg _)
      _ = Real.exp (p - r) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨S, hS.trans (mul_le_mul_of_nonneg_right herr (pow_nonneg (Nat.cast_nonneg N) n)), ?_, ?_⟩
  · intro t y
    exact ⟨(hcap t y).1, (hcap t y).2.trans (Real.exp_le_exp.mpr hnp)⟩
  · intro t ht
    exact CyclicNiltestUpperComparison.mono_budget (hgood t ht) hLr herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SimultaneousAxisCompression
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_simultaneous_axis_compression (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] {N n : ℕ} [NeZero N] {p L g : ℝ},
      2 ≤ p → 2 ≤ L → (n : ℝ) ≤ p → 1 ≤ g → g ≤ Real.exp p →
      Odd N → Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ f : I → Fin n → ZMod N → ℝ, (∀ i j x, 0 ≤ f i j x ∧ f i j x ≤ Real.exp p) →
      (∀ i j, CyclicNiltestUpperComparison.{0} s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f i j) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ (Fintype.card I : ℝ) * Real.exp (-L) * (N : ℝ) ^ n ∧
        (∀ i t y, 0 ≤ normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ≤ Real.exp (p ^ 2)) ∧
        ∀ t, t ∉ S → ∀ i, CyclicNiltestUpperComparison.{0} (s - 1) N L (Real.exp (-L))
          (normalizedAxisProduct (f i) t ((1 + epsilon) * g)) (fun _ => 1) := by
  classical
  obtain ⟨C, hC, hcompress⟩ := exists_polynomial_axis_compression s hs hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro I _ N n _ p L g hp hL hn hg hgb hodd hN f hf hcompare
  have hex (i : I) := hcompress hp hL hn hg hgb hodd hN (f i) (hf i) (hcompare i)
  choose S hS hcap hgood using hex
  let E := Finset.univ.biUnion S
  have hsub (i : I) : S i ⊆ E := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
  refine ⟨E, ?_, hcap, ?_⟩
  · calc
      (E.card : ℝ) ≤ ∑ i, ((S i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : E.card ≤ ∑ i, (S i).card)
      _ ≤ ∑ _i : I, Real.exp (-L) * (N : ℝ) ^ n := Finset.sum_le_sum (fun i _ => hS i)
      _ = _ := by simp [mul_assoc]
  · intro t ht i
    exact hgood i t (fun hi => ht (hsub i hi))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PositiveGridFamily
noncomputable section
namespace OAI

section

namespace Erdos3

theorem positiveGrid_normalization_bound {g b : ℝ} (hg : 0 ≤ g) (hb : 1 ≤ b)
    (s V W : ℕ) (hWV : W ≤ V) :
    (b * g) ^ V * (b ^ (s + 1)) ^ W ≤ (g * b ^ (s + 2)) ^ V := by
  calc
    _ ≤ (b * g) ^ V * (b ^ (s + 1)) ^ V :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hb) hWV)
        (pow_nonneg (mul_nonneg (by linarith) hg) _)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
      ring

theorem positiveGrid_compression_errors {q L B R T c : ℝ} (V W : ℕ)
    (hq : 1 ≤ q) (hV : (V : ℝ) * q ≤ B) (hWV : W ≤ V)
    (hc : 0 ≤ c) (hcb : c ≤ Real.exp (2 * q))
    (hR : L + 2 * B + 2 ≤ R) (hRT : R ≤ T) :
    c ^ V * Real.exp (-R) + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) ≤
      Real.exp (-L) := by
  have hcpow : c ^ V ≤ Real.exp (2 * B) := by
    calc
      _ ≤ (Real.exp (2 * q)) ^ V := pow_le_pow_left₀ hc hcb V
      _ = Real.exp (2 * ((V : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hWB : (W : ℝ) ≤ B := by
    have hcast : (W : ℝ) ≤ V := by exact_mod_cast hWV
    have hvq : (V : ℝ) ≤ (V : ℝ) * q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg V)
    exact hcast.trans (hvq.trans hV)
  have hWexp : (W : ℝ) ≤ Real.exp B := hWB.trans (by linarith [Real.add_one_le_exp B])
  have hfirst : c ^ V * Real.exp (-R) ≤ Real.exp (2 * B - R) := by
    calc
      _ ≤ Real.exp (2 * B) * Real.exp (-R) :=
        mul_le_mul_of_nonneg_right hcpow (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; rfl
  have hsecond : Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) ≤
      Real.exp (2 * B - R) := by
    calc
      _ ≤ (Real.exp B * Real.exp B) * Real.exp (-T) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul (Real.exp_le_exp.mpr hV) hWexp (Nat.cast_nonneg W) (Real.exp_nonneg B)
      _ = Real.exp (2 * B - T) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2 * Real.exp (2 * B - R) := by linarith
    _ ≤ Real.exp 2 * Real.exp (2 * B - R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (2 + 2 * B - R) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem exists_positiveGrid_base_budget {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → Real.exp (-((p + 2) ^ C)) ≤ epsilon := by
  obtain ⟨a, ha⟩ := exists_nat_ge (-Real.log epsilon)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (Polynomial.C a)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have haP : (a : ℝ) ≤ (p + 2) ^ C := by simpa using hbudget p (by linarith)
  calc
    _ ≤ Real.exp (-(a : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg haP)
    _ ≤ Real.exp (Real.log epsilon) := Real.exp_le_exp.mpr (by linarith)
    _ = epsilon := Real.exp_log hepsilon

end Erdos3

end

section

namespace Erdos3

open Filter Topology

theorem exists_positiveGrid_slack (s : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      (1 + epsilon) ^ (s + 2) ≤ 1 + delta / 2 := by
  have hcontinuous : ContinuousAt (fun x : ℝ => (1 + x) ^ (s + 2)) 0 := by fun_prop
  have htend : Tendsto (fun x : ℝ => (1 + x) ^ (s + 2)) (𝓝 0) (𝓝 1) := by
    simpa using hcontinuous.tendsto
  have heventually : ∀ᶠ x : ℝ in 𝓝 0, (1 + x) ^ (s + 2) < 1 + delta / 2 :=
    htend.eventually_lt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp heventually
  let epsilon := min r 1 / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hepsilon1 : epsilon < 1 := by
    dsimp [epsilon]
    have h := min_le_right r (1 : ℝ)
    linarith
  have hepsilonr : epsilon < r := by
    dsimp [epsilon]
    have h := min_le_left r (1 : ℝ)
    linarith
  refine ⟨epsilon, hepsilon, hepsilon1, le_of_lt (hball epsilon ?_)⟩
  simpa [Real.dist_eq, abs_of_pos hepsilon] using hepsilonr

theorem positiveGrid_power_gap {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {V : ℕ} (hV : 1 ≤ V) : a ^ V + (b - a) ≤ b ^ V := by
  cases V with
  | zero => omega
  | succ n =>
    rw [pow_succ, pow_succ]
    have hgap : b - a ≤ a ^ n * (b - a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ ha) (sub_nonneg.mpr hab)
    calc
      _ ≤ a ^ n * a + a ^ n * (b - a) := add_le_add le_rfl hgap
      _ = a ^ n * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hab n) (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev PositiveGridVertex {j : ℕ} (a : Fin j → ℕ) := ∀ i, Fin (a i)

abbrev PositiveGridShifts {j : ℕ} (a : Fin j → ℕ) (G : Type*) := ∀ i, Fin (a i) → G

def positiveGridVolume {j : ℕ} (a : Fin j → ℕ) : ℕ := ∏ i, a i

noncomputable def positiveGridProduct {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) : ℝ :=
  ∏ b, f b (∑ i, t i (b i))

noncomputable def positiveGridMean {j : ℕ} (a : Fin j → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) : ℝ :=
  𝔼 t, positiveGridProduct a f t

theorem positiveGridVertex_card {j : ℕ} (a : Fin j → ℕ) :
    Fintype.card (PositiveGridVertex a) = positiveGridVolume a := by
  simp [PositiveGridVertex, positiveGridVolume, Fintype.card_pi]

theorem positiveGridVolume_succ {j : ℕ} (a : Fin (j + 1) → ℕ) :
    positiveGridVolume a = a 0 * positiveGridVolume (fun i => a i.succ) := by
  exact Fin.prod_univ_succ a

theorem positiveGridVolume_pos {j : ℕ} (a : Fin j → ℕ) (ha : ∀ i, 0 < a i) :
    0 < positiveGridVolume a := Finset.prod_pos (fun i _ => ha i)

theorem positiveGridVolume_le {j : ℕ} (a : Fin j → ℕ) {p : ℝ}
    (ha : ∀ i, (a i : ℝ) ≤ p) : (positiveGridVolume a : ℝ) ≤ p ^ j := by
  calc
    _ = ∏ i, (a i : ℝ) := by simp [positiveGridVolume]
    _ ≤ ∏ _i : Fin j, p := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => ha i)
    _ = _ := by simp

theorem positiveGridProduct_nonneg {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (hf : ∀ b x, 0 ≤ f b x) (t) :
    0 ≤ positiveGridProduct a f t := Finset.prod_nonneg (fun b _ => hf b _)

theorem positiveGridProduct_le_exp {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    {p : ℝ} (f : PositiveGridVertex a → G → ℝ)
    (hf : ∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) (t) :
    positiveGridProduct a f t ≤ Real.exp ((positiveGridVolume a : ℝ) * p) := by
  calc
    _ ≤ ∏ _b : PositiveGridVertex a, Real.exp p :=
      Finset.prod_le_prod₀ (fun b _ => (hf b _).1) (fun b _ => (hf b _).2)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, positiveGridVertex_card, Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem prod_dependent_fin_cons {j : ℕ} {X : Fin (j + 1) → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [CommMonoid M] (F : (∀ i, X i) → M) :
    (∏ x, F x) = ∏ y : ∀ i : Fin j, X i.succ, ∏ a : X 0, F (Fin.cons a y) := by
  calc
    _ = ∏ p : X 0 × (∀ i : Fin j, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by rw [Fintype.prod_prod_type, Finset.prod_comm]

noncomputable def positiveGridFiber {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*} [Add G]
    (f : PositiveGridVertex a → G → ℝ) (t : Fin (a 0) → G) (c : ℝ)
    (b : PositiveGridVertex (fun i => a i.succ)) : G → ℝ :=
  normalizedAxisProduct (fun i => f (Fin.cons i b)) t c

theorem positiveGridProduct_cons {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] (f : PositiveGridVertex a → G → ℝ) (t : Fin (a 0) → G)
    (u : PositiveGridShifts (fun i => a i.succ) G) {c : ℝ} (hc : c ≠ 0) :
    positiveGridProduct a f (Fin.cons t u) = c ^ positiveGridVolume a *
      positiveGridProduct (fun i => a i.succ) (positiveGridFiber a f t c) u := by
  have heq (b : PositiveGridVertex (fun i => a i.succ)) :
      (∏ i : Fin (a 0), f (Fin.cons i b) (∑ k, (Fin.cons t u : PositiveGridShifts a G) k ((Fin.cons i b : PositiveGridVertex a) k))) =
        c ^ a 0 * positiveGridFiber a f t c b (∑ k, u k (b k)) := by
    simp only [positiveGridFiber, normalizedAxisProduct, axisProduct, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hc)]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (f (Fin.cons i b)) (add_comm _ _)
  unfold positiveGridProduct
  rw [prod_dependent_fin_cons]
  simp_rw [heq]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, positiveGridVertex_card]
  rw [← pow_mul, positiveGridVolume_succ]

theorem positiveGridMean_first_axis {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f = 𝔼 t : Fin (a 0) → G,
      𝔼 u : PositiveGridShifts (fun i => a i.succ) G,
        positiveGridProduct a f (Fin.cons t u) := by
  exact expect_dependent_fin_cons (fun t => positiveGridProduct a f t)

theorem positiveGridMean_fiber {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ)
    (t : Fin (a 0) → G) {c : ℝ} (hc : c ≠ 0) :
    (𝔼 u : PositiveGridShifts (fun i => a i.succ) G, positiveGridProduct a f (Fin.cons t u)) =
      c ^ positiveGridVolume a * positiveGridMean (fun i => a i.succ) (positiveGridFiber a f t c) := by
  simp only [positiveGridProduct_cons a f t _ hc, positiveGridMean, Finset.mul_expect]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_product {R : Type*} [AddCommMonoid R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) (root : Fin r → R) (z : Fin l → Fin q → R) :
    positiveGridProduct (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) (Fin.cons root z) =
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  simp only [positiveGridProduct, prod_dependent_fin_cons, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rfl

theorem rootGrid_mean {R : Type*} [AddCommMonoid R] [Fintype R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    positiveGridMean (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) =
      𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
        ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  rw [positiveGridMean_first_axis, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro root _
  exact rootGrid_product r q l F root z

theorem scaledRootGrid_mean {R : Type*} [CommRing R] [Fintype R] (r q l : ℕ)
    (coeff : Fin l → R) (hcoeff : ∀ i, IsUnit (coeff i))
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, coeff a * z a (beta a))) =
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun beta => F (beta 0) (fun i => beta i.succ)) := by
  classical
  choose u hu using hcoeff
  let e : (Fin l → Fin q → R) ≃ (Fin l → Fin q → R) :=
    Equiv.piCongrRight (fun a => Equiv.piCongrRight (fun _ : Fin q => (u a).mulLeft))
  have he (z : Fin l → Fin q → R) (a : Fin l) (b : Fin q) : e z a b = coeff a * z a b := by
    change (u a : R) * z a b = coeff a * z a b
    rw [hu]
  rw [rootGrid_mean]
  apply Fintype.expect_equiv e
  intro z
  simp only [he]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positiveGridProduct_zero (a : Fin 0 → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) :
    positiveGridProduct a f t = f (fun i => Fin.elim0 i) 0 := by
  unfold positiveGridProduct
  rw [Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp

theorem positiveGridProduct_one_axis (a : Fin 1 → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) :
    positiveGridProduct a f t =
      ∏ i : Fin (a 0), f (Fin.cons i (fun j => Fin.elim0 j)) (t 0 i) := by
  unfold positiveGridProduct
  rw [prod_dependent_fin_cons, Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.sum_univ_zero, add_zero]

theorem positiveGridMean_one_axis (a : Fin 1 → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f =
      ∏ i : Fin (a 0), (𝔼 x, f (Fin.cons i (fun j => Fin.elim0 j)) x) := by
  rw [positiveGridMean_first_axis]
  simp only [positiveGridProduct_one_axis, Fin.cons_zero, Fintype.expect_const]
  exact (FixedDensity.prod_mean (fun i x => f (Fin.cons i (fun j => Fin.elim0 j)) x)).symm

theorem positiveGridMean_one_axis_le (a : Fin 1 → ℕ) {N s : ℕ} [NeZero N]
    {P error g : ℝ} (hP : 2 ≤ P) (f : PositiveGridVertex a → ZMod N → ℝ)
    (hf : ∀ b x, 0 ≤ f b x)
    (hcompare : ∀ b, CyclicNiltestUpperComparison.{0} s N P error (f b) (fun _ => g)) :
    positiveGridMean a f ≤ (g + error) ^ positiveGridVolume a := by
  rw [positiveGridMean_one_axis]
  calc
    _ ≤ ∏ _i : Fin (a 0), (g + error) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.expect_nonneg (fun x _ => hf _ x)
      · intro i _
        exact CyclicNiltestUpperComparison.mean_le_const (hcompare _) hP
    _ = _ := by simp [positiveGridVolume]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def PositiveGridEstimate (s : ℕ) (epsilon : ℝ) (C : ℕ) : Prop :=
  ∀ {N j : ℕ} [NeZero N] {p L g : ℝ}, 2 ≤ p → 2 ≤ L → 1 ≤ g → g ≤ Real.exp p →
    Odd N → Real.exp ((p + L + 2) ^ C) ≤ N → 1 ≤ j → j ≤ s + 1 →
    ∀ a : Fin j → ℕ, (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ p) →
    ∀ f : PositiveGridVertex a → ZMod N → ℝ,
    (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
    (∀ b, CyclicNiltestUpperComparison.{0} s N ((p + L + 2) ^ C)
      (Real.exp (-((p + L + 2) ^ C))) (f b) (fun _ => g)) →
    positiveGridMean a f ≤ (g * (1 + epsilon) ^ (s + 1)) ^ positiveGridVolume a + Real.exp (-L)

theorem positiveGridMean_one_axis_slack (a : Fin 1 → ℕ) {N s : ℕ} [NeZero N]
    {P error epsilon g : ℝ} (hP : 2 ≤ P) (hepsilon : 0 ≤ epsilon) (hg : 1 ≤ g)
    (herror0 : 0 ≤ error) (herror : error ≤ epsilon) (f : PositiveGridVertex a → ZMod N → ℝ)
    (hf : ∀ b x, 0 ≤ f b x)
    (hcompare : ∀ b, CyclicNiltestUpperComparison.{0} s N P error (f b) (fun _ => g)) :
    positiveGridMean a f ≤ (g * (1 + epsilon)) ^ positiveGridVolume a := by
  have hmean := positiveGridMean_one_axis_le a hP f hf hcompare
  apply hmean.trans
  apply pow_le_pow_left₀ (by linarith : 0 ≤ g + error)
  nlinarith [mul_nonneg hepsilon (sub_nonneg.mpr hg)]

theorem exists_positiveGridEstimate_zero {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ PositiveGridEstimate 0 epsilon C := by
  obtain ⟨C, hC, hbase⟩ := exists_positiveGrid_base_budget hepsilon
  refine ⟨C, hC, ?_⟩
  intro N j _ p L g hp hL hg _ _ _ hj hj1 a _ f hf hcompare
  have hjeq : j = 1 := by omega
  subst j
  have hP : 2 ≤ (p + L + 2) ^ C :=
    (by linarith : 2 ≤ p + L).trans (le_power_budget (by linarith) (by omega))
  have h := positiveGridMean_one_axis_slack a hP hepsilon.le hg (Real.exp_nonneg _) (hbase (by linarith)) f
    (fun b x => (hf b x).1) hcompare
  simpa only [zero_add, pow_one] using h.trans (le_add_of_nonneg_right (Real.exp_nonneg (-L)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positiveGrid_compression_bound (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {j N : ℕ} [NeZero N] {p L g A : ℝ},
      2 ≤ p → 2 ≤ L → 1 ≤ g → g ≤ Real.exp p → 0 ≤ A → Odd N →
      Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ (a : Fin (j + 1) → ℕ), (a 0 : ℝ) ≤ p →
      ∀ f : PositiveGridVertex a → ZMod N → ℝ,
      (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
      (∀ b, CyclicNiltestUpperComparison.{0} s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f b) (fun _ => g)) →
      (∀ h : PositiveGridVertex (fun i => a i.succ) → ZMod N → ℝ,
        (∀ b x, 0 ≤ h b x ∧ h b x ≤ Real.exp (p ^ 2)) →
        (∀ b, CyclicNiltestUpperComparison.{0} (s - 1) N L (Real.exp (-L)) (h b) (fun _ => 1)) →
        positiveGridMean (fun i => a i.succ) h ≤ A) →
      positiveGridMean a f ≤ ((1 + epsilon) * g) ^ positiveGridVolume a * A +
        Real.exp ((positiveGridVolume a : ℝ) * p) *
          (positiveGridVolume (fun i => a i.succ) : ℝ) * Real.exp (-L) := by
  classical
  obtain ⟨C, hC, hcompress⟩ := exists_simultaneous_axis_compression s hs hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro j N _ p L g A hp hL hg hgb hA hodd hN a ha f hf hcompare htail
  let c := (1 + epsilon) * g
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  obtain ⟨S, hS, hcap, hgood⟩ := hcompress hp hL ha hg hgb hodd hN
    (fun b i => f (Fin.cons i b)) (fun b i => hf (Fin.cons i b))
    (fun b i => hcompare (Fin.cons i b))
  have hSc : (S.card : ℝ) ≤
      ((positiveGridVolume (fun i => a i.succ) : ℝ) * Real.exp (-L)) *
        Fintype.card (Fin (a 0) → ZMod N) := by
    simpa only [positiveGridVertex_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow] using hS
  let F : (Fin (a 0) → ZMod N) → ℝ := fun t =>
    𝔼 u : PositiveGridShifts (fun i => a i.succ) (ZMod N), positiveGridProduct a f (Fin.cons t u)
  have hbound (t) : F t ≤ Real.exp ((positiveGridVolume a : ℝ) * p) := by
    exact (Finset.expect_le_expect (fun u _ => positiveGridProduct_le_exp a f hf _)).trans_eq
      (Fintype.expect_const _)
  have hgoodF (t) (ht : t ∉ S) : F t ≤ c ^ positiveGridVolume a * A := by
    dsimp only [F]
    rw [positiveGridMean_fiber a f t hc.ne']
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    apply htail
    · exact fun b x => hcap b t x
    · exact hgood t ht
  rw [positiveGridMean_first_axis]
  have hresult := expect_le_of_exceptional_set S F (mul_nonneg (pow_nonneg hc.le _) hA)
    (Real.exp_nonneg _) hSc hbound hgoodF
  simpa only [F, c, mul_assoc] using hresult

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positiveGridEstimate_step (s cPrevious : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hprevious : PositiveGridEstimate s epsilon cPrevious) :
    ∃ C : ℕ, 2 ≤ C ∧ PositiveGridEstimate (s + 1) epsilon C := by
  obtain ⟨cBase, _, hsmall⟩ := exists_positiveGrid_base_budget hepsilon
  obtain ⟨cCompression, _, hcompression⟩ :=
    exists_positiveGrid_compression_bound (s + 1) (by omega) hepsilon hepsilon1
  let X : Polynomial ℕ := Polynomial.X
  let RP := X + 4 * X ^ (s + 3) + 4
  let QP := (X ^ 2 + RP + 2) ^ cPrevious
  let TP := QP + RP
  let PP := (X + TP + 2) ^ cCompression
  obtain ⟨C, hC, hbudget⟩ :=
    exists_natPolynomial_fixed_power_budget (PP + QP + (X + 2) ^ cBase + 2)
  refine ⟨C, hC, ?_⟩
  intro N j _ p L g hp hL hg hgb hodd hN hjpos hj a ha f hf hcompare
  let q := p + L
  let B := q ^ (s + 3)
  let R := q + 4 * B + 4
  let Q := (q ^ 2 + R + 2) ^ cPrevious
  let T := Q + R
  let P := (q + T + 2) ^ cCompression
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hLq : L ≤ q := by dsimp [q]; linarith
  have hB : 0 ≤ B := pow_nonneg hq0 _
  have hR : 2 ≤ R := by dsimp [R]; linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hT : 2 ≤ T := by dsimp [T]; linarith
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hcBase : 0 ≤ (q + 2) ^ cBase := pow_nonneg (by linarith) _
  have hcost : P + Q + (q + 2) ^ cBase + 2 ≤ (q + 2) ^ C := by
    simpa [X, RP, QP, TP, PP, P, T, Q, R, B, Polynomial.eval₂_pow] using hbudget q hq0
  have hcostP : P ≤ (q + 2) ^ C := by linarith
  have hcostQ : Q ≤ (q + 2) ^ C := by linarith
  have hcostBase : (q + 2) ^ cBase ≤ (q + 2) ^ C := by linarith
  have hQT : Q ≤ T := by dsimp [T]; linarith
  have hRT : R ≤ T := by dsimp [T]; linarith
  have hinput : 2 ≤ (q + 2) ^ C := hq.trans (le_power_budget hq0 (by omega))
  have hsmallC : Real.exp (-((q + 2) ^ C)) ≤ epsilon :=
    (Real.exp_le_exp.mpr (neg_le_neg hcostBase)).trans (hsmall hq)
  have hg0 : 0 ≤ g := by linarith
  have hb : 1 ≤ 1 + epsilon := by linarith
  have hb0 : 0 ≤ 1 + epsilon := by linarith
  by_cases hjone : j = 1
  · subst j
    have hmean := positiveGridMean_one_axis_slack a hinput hepsilon.le hg
      (Real.exp_nonneg _) hsmallC f (fun b x => (hf b x).1) hcompare
    have hbase : g * (1 + epsilon) ≤ g * (1 + epsilon) ^ (s + 2) := by
      apply mul_le_mul_of_nonneg_left _ hg0
      simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ s + 2 by omega)
    calc
      _ ≤ (g * (1 + epsilon)) ^ positiveGridVolume a := hmean
      _ ≤ (g * (1 + epsilon) ^ (s + 2)) ^ positiveGridVolume a :=
        pow_le_pow_left₀ (mul_nonneg hg0 hb0) hbase _
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg (-L))
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    let V := positiveGridVolume a
    let W := positiveGridVolume (fun i => a i.succ)
    let c := (1 + epsilon) * g
    let A := ((1 + epsilon) ^ (s + 1)) ^ W + Real.exp (-R)
    have hA : 0 ≤ A := add_nonneg (pow_nonneg (pow_nonneg hb0 _) _) (Real.exp_nonneg _)
    have hqSquare : q ≤ q ^ 2 := by nlinarith
    have hqSquare2 : 2 ≤ q ^ 2 := hq.trans hqSquare
    have htail : ∀ h : PositiveGridVertex (fun i => a i.succ) → ZMod N → ℝ,
        (∀ b x, 0 ≤ h b x ∧ h b x ≤ Real.exp (q ^ 2)) →
        (∀ b, CyclicNiltestUpperComparison.{0} ((s + 1) - 1) N T (Real.exp (-T)) (h b) (fun _ => 1)) →
        positiveGridMean (fun i => a i.succ) h ≤ A := by
      intro h hcap htest
      have hh := hprevious hqSquare2 hR (le_refl (1 : ℝ))
        (Real.one_le_exp (by positivity : 0 ≤ q ^ 2)) hodd
        ((Real.exp_le_exp.mpr hcostQ).trans hN) (show 1 ≤ k + 1 by omega)
        (show k + 1 ≤ s + 1 by omega) (fun i => a i.succ)
        (fun i => ⟨(ha i.succ).1, (ha i.succ).2.trans (hpq.trans hqSquare)⟩) h hcap
        (fun b => CyclicNiltestUpperComparison.mono_budget (htest b) hQT
          (Real.exp_le_exp.mpr (neg_le_neg hQT)))
      simpa only [one_mul] using hh
    have hgrid := hcompression hq hT hg (hgb.trans (Real.exp_le_exp.mpr hpq)) hA hodd
      ((Real.exp_le_exp.mpr hcostP).trans hN) a ((ha 0).2.trans hpq) f
      (fun b x => ⟨(hf b x).1, (hf b x).2.trans (Real.exp_le_exp.mpr hpq)⟩)
      (fun b => CyclicNiltestUpperComparison.mono_budget (hcompare b) hcostP
        (Real.exp_le_exp.mpr (neg_le_neg hcostP))) htail
    have hWV : W ≤ V := by
      calc
        W = 1 * W := by omega
        _ ≤ a 0 * W := Nat.mul_le_mul_right W (ha 0).1
        _ = V := (positiveGridVolume_succ a).symm
    have hV : (V : ℝ) * q ≤ B := by
      have hvolume : (V : ℝ) ≤ q ^ (s + 2) :=
        (positiveGridVolume_le a (fun i => (ha i).2.trans hpq)).trans
          (pow_le_pow_right₀ hq1 hj)
      calc
        _ ≤ q ^ (s + 2) * q := mul_le_mul_of_nonneg_right hvolume hq0
        _ = B := (pow_succ q (s + 2)).symm
    have hc0 : 0 ≤ c := mul_nonneg hb0 hg0
    have hcb : c ≤ Real.exp (2 * q) := by
      calc
        c ≤ 2 * Real.exp q := mul_le_mul (by linarith) (hgb.trans (Real.exp_le_exp.mpr hpq)) hg0 (by norm_num)
        _ ≤ Real.exp q * Real.exp q :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp q]) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have herr := positiveGrid_compression_errors V W hq1 hV hWV hc0 hcb
      (show L + 2 * B + 2 ≤ R by dsimp [R]; linarith) hRT
    have hmain := positiveGrid_normalization_bound hg0 hb s V W hWV
    calc
      positiveGridMean a f ≤ c ^ V * A + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) := hgrid
      _ = c ^ V * ((1 + epsilon) ^ (s + 1)) ^ W +
          (c ^ V * Real.exp (-R) + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T)) := by
        dsimp [A]
        ring
      _ ≤ (g * (1 + epsilon) ^ (s + 2)) ^ V + Real.exp (-L) := add_le_add hmain herr

theorem exists_positiveGridEstimate (s : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ PositiveGridEstimate s epsilon C := by
  induction s with
  | zero => exact exists_positiveGridEstimate_zero hepsilon
  | succ s ih =>
    obtain ⟨cPrevious, _, hprevious⟩ := ih
    exact exists_positiveGridEstimate_step s cPrevious hepsilon hepsilon1 hprevious

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positiveGrid_counting (s : ℕ) {delta C0 : ℝ}
    (hdelta : 0 < delta) (hC0 : 1 ≤ C0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧ ∀ {N j : ℕ} [NeZero N] {p xi : ℝ},
      2 ≤ p → 0 < xi → xi ≤ xi0 → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      1 ≤ j → j ≤ s + 1 → ∀ a : Fin j → ℕ,
      (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ C0 * p) →
      ∀ f : PositiveGridVertex a → ZMod N → ℝ,
      (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
      (∀ b, CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (f b) (fun _ => 1 + xi)) →
      positiveGridMean a f ≤ (1 + delta) ^ positiveGridVolume a := by
  obtain ⟨epsilon, hepsilon, hepsilon1, hslack⟩ := exists_positiveGrid_slack s hdelta
  obtain ⟨c, _, hgrid⟩ := exists_positiveGridEstimate s hepsilon hepsilon1
  obtain ⟨A, hA⟩ := exists_nat_ge C0
  obtain ⟨ell, hell⟩ := exists_nat_ge (max 2 (-Real.log (delta / 2)))
  have hell2 : (2 : ℝ) ≤ ell := (le_max_left _ _).trans hell
  have hlog : -Real.log (delta / 2) ≤ ell := (le_max_right _ _).trans hell
  have herror : Real.exp (-(ell : ℝ)) ≤ delta / 2 := by
    calc
      _ ≤ Real.exp (Real.log (delta / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log (by linarith)
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.C A * (X + 1) + Polynomial.C ell + 2) ^ c)
  refine ⟨C, hC, epsilon, hepsilon, ?_⟩
  intro N j _ p xi hp hxi hxiepsilon hodd hN hj hjbound a ha f hf hcompare
  let q : ℝ := A * (p + 1)
  have hA1 : (1 : ℝ) ≤ A := hC0.trans hA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hp0 : 0 ≤ p := by linarith
  have hpq : p ≤ q := by
    dsimp [q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (show 0 ≤ p + 1 by linarith)]
  have hq : 2 ≤ q := hp.trans hpq
  have hcost : (q + ell + 2) ^ c ≤ (p + 2) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp0
  have hgb : 1 + xi ≤ Real.exp q := by
    have h := Real.add_one_le_exp q
    linarith
  have hbound (i) : (a i : ℝ) ≤ q := by
    calc
      _ ≤ C0 * p := (ha i).2
      _ ≤ (A : ℝ) * p := mul_le_mul_of_nonneg_right hA hp0
      _ ≤ q := mul_le_mul_of_nonneg_left (by linarith : p ≤ p + 1) hA0
  have h := hgrid hq hell2 (by linarith : 1 ≤ 1 + xi) hgb hodd
    ((Real.exp_le_exp.mpr hcost).trans hN) hj hjbound a
    (fun i => ⟨(ha i).1, hbound i⟩) f
    (fun b x => ⟨(hf b x).1, (hf b x).2.trans (Real.exp_le_exp.mpr hpq)⟩)
    (fun b => CyclicNiltestUpperComparison.mono_budget (hcompare b) hcost
      (Real.exp_le_exp.mpr (neg_le_neg hcost)))
  have hb0 : 0 ≤ 1 + epsilon := by linarith
  have hmain : (1 + xi) * (1 + epsilon) ^ (s + 1) ≤ 1 + delta / 2 := by
    calc
      _ ≤ (1 + epsilon) * (1 + epsilon) ^ (s + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 _)
      _ = (1 + epsilon) ^ (s + 2) := (pow_succ' _ _).symm
      _ ≤ _ := hslack
  have hvolume : 1 ≤ positiveGridVolume a :=
    positiveGridVolume_pos a (fun i => (ha i).1)
  have hgap := positiveGrid_power_gap (by linarith : 1 ≤ 1 + delta / 2)
    (by linarith : 1 + delta / 2 ≤ 1 + delta) hvolume
  calc
    _ ≤ ((1 + xi) * (1 + epsilon) ^ (s + 1)) ^ positiveGridVolume a + Real.exp (-(ell : ℝ)) := h
    _ ≤ (1 + delta / 2) ^ positiveGridVolume a + delta / 2 :=
      add_le_add (pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg hb0 _)) hmain _) herror
    _ ≤ _ := by convert hgap using 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem CyclicNiltestUpperComparison.of_pointwise.{universeLevel} {s N : ℕ} [NeZero N]
    {P error : ℝ} {f g : ZMod N → ℝ} (hfg : ∀ x, f x ≤ g x) (herror : 0 ≤ error) :
    CyclicNiltestUpperComparison.{universeLevel} s N P error f g := by
  intro L _ _ degree dim _ _ _ _ D _ T hT _
  apply le_trans _ herror
  refine (Finset.expect_le_expect (fun x _ => ?_)).trans_eq (Fintype.expect_const (0 : ℝ))
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfg x))
    (T.unit_interval_evalCyclic hT N (fun _ => x)).2.1

theorem exists_positiveGrid_family_counting (s : ℕ) {delta C0 : ℝ}
    (hdelta : 0 < delta) (hC0 : 1 ≤ C0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {I : Type*} {N j : ℕ} [NeZero N] {p xi : ℝ},
      2 ≤ p → 0 < xi → xi ≤ xi0 → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      1 ≤ j → j ≤ s + 1 → ∀ a : Fin j → ℕ,
      (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ C0 * p) → ∀ f : I → ZMod N → ℝ,
      (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
      (∀ b, CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (f b) (fun _ => 1 + xi)) →
      ∀ choice : PositiveGridVertex a → Option I,
      positiveGridMean a (fun b x => (choice b).elim 1 (fun i => f i x)) ≤
        (1 + delta) ^ positiveGridVolume a := by
  obtain ⟨C, hC, xi0, hxi0, hgrid⟩ := exists_positiveGrid_counting s hdelta hC0
  refine ⟨C, hC, xi0, hxi0, ?_⟩
  intro I N j _ p xi hp hxi hxib hodd hN hj hjb a ha f hf hcompare choice
  apply hgrid hp hxi hxib hodd hN hj hjb a ha
  · intro b x
    cases hc : choice b with
    | none => simpa only [hc, Option.elim_none] using
        (show (0 : ℝ) ≤ 1 ∧ 1 ≤ Real.exp p from ⟨zero_le_one, Real.one_le_exp (by linarith)⟩)
    | some i => simpa only [hc, Option.elim_some] using hf i x
  · intro b
    cases hc : choice b with
    | none =>
      change CyclicNiltestUpperComparison s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (fun _ => 1) (fun _ => 1 + xi)
      exact CyclicNiltestUpperComparison.of_pointwise (fun _ => by linarith) (Real.exp_nonneg _)
    | some i =>
      change CyclicNiltestUpperComparison s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (f i) (fun _ => 1 + xi)
      exact @hcompare i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PivotStageBoundary
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_independent_product {G : Type*} [Fintype G] [Nonempty G]
    (q : ℕ) (f : G → ℝ) :
    (𝔼 t : Fin q → G, ∏ i, f (t i)) = (𝔼 x, f x) ^ q := by
  simpa [FixedDensity.mean] using (FixedDensity.prod_mean (fun _i : Fin q => f)).symm

theorem expect_common_shift_product {G : Type*} [AddGroup G] [Fintype G]
    (q : ℕ) (d : G) (f : G → ℝ) :
    (𝔼 t : Fin q → G, ∏ i, f (d + t i)) = (𝔼 x, f x) ^ q := by
  rw [expect_independent_product q (fun x => f (d + x))]
  congr 1
  apply Fintype.expect_equiv (Equiv.addLeft d)
  intro x
  rfl

theorem expect_pivot_change {R : Type*} [Ring R] [Fintype R]
    (p : R) (F : R → R → ℝ) :
    (𝔼 x, 𝔼 d, F x d) = 𝔼 w, 𝔼 d, F (w - p * d) d := by
  rw [Finset.expect_comm, Finset.expect_comm (Finset.univ : Finset R) (Finset.univ : Finset R)
    (fun w d => F (w - p * d) d)]
  apply Finset.expect_congr rfl
  intro d _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (-(p * d)))
  intro w
  change F (w - p * d) d = F (w + -(p * d)) d
  rw [sub_eq_add_neg]

theorem pivot_even_moment {R : Type*} [CommRing R] [Fintype R]
    (q : ℕ) (hq : Even q) (p : R) (H : R → R → ℝ) :
    (𝔼 x, 𝔼 d, 𝔼 t : Fin q → R, ∏ i, H (x - p * t i) (d + t i)) =
      𝔼 w, |𝔼 d, H (w - p * d) d| ^ q := by
  rw [expect_pivot_change p]
  apply Finset.expect_congr rfl
  intro w _
  have hpoint (d : R) :
      (𝔼 t : Fin q → R, ∏ i, H ((w - p * d) - p * t i) (d + t i)) =
        (𝔼 a, H (w - p * a) a) ^ q := by
    have heq (t : Fin q → R) (i : Fin q) :
        H ((w - p * d) - p * t i) (d + t i) = H (w - p * (d + t i)) (d + t i) := by
      congr 1
      ring
    simp_rw [heq]
    exact expect_common_shift_product q d (fun a => H (w - p * a) a)
  simp only [hpoint, Fintype.expect_const, hq.pow_abs]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem twoSlopeMap_bijective {R : Type*} [CommRing R] (a b : R) (hab : IsUnit (b - a)) :
    Function.Bijective (fun z : R × R => (z.1 + a * z.2, z.1 + b * z.2)) := by
  obtain ⟨u, hu⟩ := hab
  constructor
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hd : (u : R) * x.2 = (u : R) * y.2 := by
      rw [hu]
      dsimp at h1 h2
      linear_combination h2 - h1
    have hxy : x.2 = y.2 := u.isUnit.mul_left_cancel hd
    apply Prod.ext
    · dsimp at h1
      rw [hxy] at h1
      exact add_right_cancel h1
    · exact hxy
  · rintro ⟨y, z⟩
    let d := (↑(u⁻¹) : R) * (z - y)
    refine ⟨(y - a * d, d), ?_⟩
    apply Prod.ext
    · dsimp
      ring
    · change y - a * d + b * d = z
      have hd : (b - a) * d = z - y := by
        rw [← hu]
        dsimp [d]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      linear_combination hd

theorem expect_two_slopes {R : Type*} [CommRing R] [Fintype R]
    (a b : R) (hab : IsUnit (b - a)) (F : R → R → ℝ) :
    (𝔼 x, 𝔼 d, F (x + a * d) (x + b * d)) = 𝔼 y, 𝔼 z, F y z := by
  let e := Equiv.ofBijective _ (twoSlopeMap_bijective a b hab)
  have h : (𝔼 q : R × R, F (q.1 + a * q.2) (q.1 + b * q.2)) =
      𝔼 q : R × R, F q.1 q.2 := by
    apply Fintype.expect_equiv e
    intro q
    rfl
  simpa only [expect_prod_split] using h

theorem expect_two_slope_product {R : Type*} [CommRing R] [Fintype R]
    (a b : R) (hab : IsUnit (b - a)) (f g : R → ℝ) :
    (𝔼 x, 𝔼 d, f (x + a * d) * g (x + b * d)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  rw [expect_two_slopes a b hab (fun x y => f x * g y)]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem FiniteProbabilityWeights.mean_pow_two_pow_le {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    p.mean f ^ (2 ^ n) ≤ p.mean (fun x => f x ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (p.mean f ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (p.mean (fun x => f x ^ (2 ^ n))) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (p.mean_nonneg hf) _) ih 2
      _ ≤ p.mean (fun x => (f x ^ (2 ^ n)) ^ 2) := p.mean_square_le _
      _ = _ := by simp only [pow_succ, pow_mul]

theorem weighted_dyadic_holder {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (D F : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ x, 0 ≤ D x) (hcap : ∀ x, D x ≤ B) :
    |𝔼 x, D x * F x| ^ (2 ^ n) ≤
      (𝔼 x, D x) ^ (2 ^ n - 1) * B * (𝔼 x, |F x| ^ (2 ^ n)) := by
  have hq : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hq0 : 2 ^ n ≠ 0 := by positivity
  have hmean : 0 ≤ 𝔼 x, D x := Finset.expect_nonneg (fun x _ => hD x)
  by_cases hm : (𝔼 x, D x) = 0
  · have hsum : ∑ x, D x = 0 := by
      have h := Fintype.card_mul_expect D
      rw [hm, mul_zero] at h
      exact h.symm
    have hzero : ∀ x, D x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hD y)).mp hsum x (Finset.mem_univ x)
    simp only [hzero, zero_mul, Fintype.expect_const, abs_zero, zero_pow hq0]
    positivity
  · have hmpos : 0 < 𝔼 x, D x := lt_of_le_of_ne hmean (Ne.symm hm)
    let p := FiniteProbabilityWeights.uniform X
    have hpm : 0 < p.mean D := by simpa only [p, FiniteProbabilityWeights.uniform_mean] using hmpos
    let w := p.reweightPositive D hD hpm
    have hnorm := w.mean_pow_two_pow_le n (fun x => |F x|) (fun x => abs_nonneg _)
    have hnorm' : ((𝔼 x, D x * |F x|) / (𝔼 x, D x)) ^ (2 ^ n) ≤
        (𝔼 x, D x * |F x| ^ (2 ^ n)) / (𝔼 x, D x) := by
      simpa only [w, FiniteProbabilityWeights.reweightPositive_mean, p,
        FiniteProbabilityWeights.uniform_mean] using hnorm
    rw [div_pow] at hnorm'
    have hweighted := (div_le_iff₀ (pow_pos hmpos (2 ^ n))).mp hnorm'
    have hfactor : (𝔼 x, D x) ^ (2 ^ n) = (𝔼 x, D x) ^ (2 ^ n - 1) * (𝔼 x, D x) := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    have hpoint (x : X) : |D x * F x| = D x * |F x| := by rw [abs_mul, abs_of_nonneg (hD x)]
    have habs : |𝔼 x, D x * F x| ≤ 𝔼 x, D x * |F x| := by
      simpa only [Real.norm_eq_abs, hpoint] using
        (RCLike.norm_expect_le (K := ℝ) (f := fun x => D x * F x))
    have hmoment : (𝔼 x, D x * |F x| ^ (2 ^ n)) ≤ B * (𝔼 x, |F x| ^ (2 ^ n)) := by
      calc
        _ ≤ 𝔼 x, B * |F x| ^ (2 ^ n) :=
          Finset.expect_le_expect (fun x _ => mul_le_mul_of_nonneg_right (hcap x) (pow_nonneg (abs_nonneg _) _))
        _ = _ := (Finset.mul_expect _ _ _).symm
    calc
      _ ≤ (𝔼 x, D x * |F x|) ^ (2 ^ n) := pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ ((𝔼 x, D x * |F x| ^ (2 ^ n)) / (𝔼 x, D x)) * (𝔼 x, D x) ^ (2 ^ n) := hweighted
      _ = (𝔼 x, D x) ^ (2 ^ n - 1) * (𝔼 x, D x * |F x| ^ (2 ^ n)) := by
        rw [hfactor]
        field_simp [hm]
      _ ≤ (𝔼 x, D x) ^ (2 ^ n - 1) * (B * (𝔼 x, |F x| ^ (2 ^ n))) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hmean _)
      _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem expect_single_slope {R : Type*} [Ring R] [Fintype R] (a : R) (f : R → ℝ) :
    (𝔼 x, 𝔼 d, f (x + a * d)) = 𝔼 x, f x := by
  rw [Finset.expect_comm]
  have h (d : R) : (𝔼 x, f (x + a * d)) = 𝔼 x, f x := by
    apply Fintype.expect_equiv (Equiv.addRight (a * d))
    intro x
    rfl
  simp only [h, Fintype.expect_const]

theorem product_near_one {a b delta : ℝ} (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (ha : |a - 1| ≤ delta) (hb : |b - 1| ≤ delta) : |a * b - 1| ≤ 3 * delta := by
  have ha' : |a| ≤ 1 + delta := by
    have h := abs_add_le (a - 1) (1 : ℝ)
    norm_num at h
    linarith
  calc
    |a * b - 1| = |a * (b - 1) + (a - 1)| := by congr 1; ring
    _ ≤ |a * (b - 1)| + |a - 1| := abs_add_le _ _
    _ = |a| * |b - 1| + |a - 1| := by rw [abs_mul]
    _ ≤ (1 + delta) * delta + delta :=
      add_le_add (mul_le_mul ha' hb (abs_nonneg _) (by linarith)) ha
    _ ≤ 3 * delta := by nlinarith

theorem twoSlope_average_near_one {R : Type*} [CommRing R] [Fintype R]
    (a b : R) (hab : IsUnit (b - a)) (f g : R → ℝ)
    {delta : ℝ} (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hf : |(𝔼 x, f x) - 1| ≤ delta) (hg : |(𝔼 x, g x) - 1| ≤ delta) :
    |(𝔼 x, 𝔼 d, f (x + a * d) * g (x + b * d)) - 1| ≤ 3 * delta := by
  rw [expect_two_slope_product a b hab]
  exact product_near_one hdelta hdelta1 hf hg

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def pivotCellForm {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (z : Fin l → Fin q → R) (x d : R) (beta : Fin l → Fin q) : R :=
  x + slope * d + ∑ a, (slope - v a) * z a (beta a)

noncomputable def pivotGridFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  ∏ beta : Fin l → Fin q, f (pivotCellForm v slope z x d beta)

noncomputable def pivotRootFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (w : R) : ℝ :=
  ∏ beta : Fin l → Fin q, f (w + ∑ a, (slope - v a) * z a (beta a))

noncomputable def pivotKernelFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (a b : R) (parameter : ℝ) (f g : R → ℝ)
    (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  ∏ beta : Fin l → Fin q, countingKernel parameter
    (f (pivotCellForm v a z x d beta)) (g (pivotCellForm v b z x d beta))

noncomputable def pivotStageIntegrand {I R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  (∏ i ∈ S, pivotGridFactor v (slopes i) (mu i) z x d) *
    pivotKernelFactor v a b parameter f g z x d

noncomputable def pivotStageCount {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) : ℝ :=
  𝔼 z : Fin l → Fin q → R, 𝔼 x, 𝔼 d, pivotStageIntegrand v S slopes mu a b parameter f g z x d

theorem pivotGridFactor_root {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (x d : R) :
    pivotGridFactor v slope f z x d = pivotRootFactor v slope f z (x + slope * d) := rfl

theorem pivotRootFactor_nonneg {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (hf : ∀ x, 0 ≤ f x)
    (z : Fin l → Fin q → R) (w : R) : 0 ≤ pivotRootFactor v slope f z w :=
  Finset.prod_nonneg (fun _ _ => hf _)

theorem pivotRootFactor_le_exp {R : Type*} [CommRing R] {l q : ℕ} {p : ℝ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p)
    (z : Fin l → Fin q → R) (w : R) :
    pivotRootFactor v slope f z w ≤ Real.exp ((q ^ l : ℕ) * p) := by
  calc
    _ ≤ ∏ _beta : Fin l → Fin q, Real.exp p :=
      Finset.prod_le_prod₀ (fun beta _ => (hf _).1) (fun beta _ => (hf _).2)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivot_weighted_dyadic_step {R Z : Type*} [CommRing R] [Fintype R]
    [Fintype Z] [Nonempty Z] (n : ℕ) (p : R) (D : Z → R → ℝ) (H : Z → R → R → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hD : ∀ z w, 0 ≤ D z w) (hcap : ∀ z w, D z w ≤ B) :
    |𝔼 z, 𝔼 x, 𝔼 d, D z (x + p * d) * H z x d| ^ (2 ^ (n + 1)) ≤
      (𝔼 z, 𝔼 w, D z w) ^ (2 ^ (n + 1) - 1) * B *
        (𝔼 z, 𝔼 x, 𝔼 d, 𝔼 t : Fin (2 ^ (n + 1)) → R, ∏ i, H z (x - p * t i) (d + t i)) := by
  have heven : Even (2 ^ (n + 1)) := by
    refine ⟨2 ^ n, ?_⟩
    rw [pow_succ]
    omega
  have hchange (z : Z) :
      (𝔼 x, 𝔼 d, D z (x + p * d) * H z x d) =
        𝔼 w, D z w * (𝔼 d, H z (w - p * d) d) := by
    rw [expect_pivot_change p]
    simp only [sub_add_cancel, ← Finset.mul_expect]
  let D' : Z × R → ℝ := fun u => D u.1 u.2
  let H' : Z × R → ℝ := fun u => 𝔼 d, H u.1 (u.2 - p * d) d
  have h := weighted_dyadic_holder (n + 1) D' H' hB (fun u => hD u.1 u.2) (fun u => hcap u.1 u.2)
  have hm (z : Z) := pivot_even_moment (2 ^ (n + 1)) heven p (H z)
  simpa only [D', H', expect_prod_split, hchange, hm] using h

end Erdos3

end

section

namespace Erdos3

def PivotCompatible {I R : Type*} [CommRing R] {l : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (a b : R) : Prop :=
  IsUnit (b - a) ∧
    (∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) ∧
    (∀ j, IsUnit (a - v j) ∧ IsUnit (b - v j) ∧
      ∀ i ∈ S, IsUnit (slopes i - v j))

theorem PivotCompatible.cons_erase {I R : Type*} [DecidableEq I] [CommRing R] {l : ℕ}
    {v : Fin l → R} {S : Finset I} {slopes : I → R} {a b : R}
    (h : PivotCompatible v S slopes a b) {i : I} (hi : i ∈ S) :
    PivotCompatible (Fin.cons (slopes i) v) (S.erase i) slopes a b := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro j hj
    exact h.2.1 j (Finset.mem_of_mem_erase hj)
  · intro j hj k hk hjk
    exact h.2.2.1 j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨(h.2.1 i hi).1, (h.2.1 i hi).2, ?_⟩
      intro k hk
      exact h.2.2.1 k (Finset.mem_of_mem_erase hk) i hi (Finset.ne_of_mem_erase hk)
    · exact ⟨(h.2.2.2 j).1, (h.2.2.2 j).2.1,
        fun k hk => (h.2.2.2 j).2.2 k (Finset.mem_of_mem_erase hk)⟩

theorem pivotCompatible_zero {I R : Type*} [CommRing R]
    (v : Fin 0 → R) (S : Finset I) (slopes : I → R) (a b : R)
    (hab : IsUnit (b - a))
    (hends : ∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i))
    (hpairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) :
    PivotCompatible v S slopes a b :=
  ⟨hab, hends, hpairs, fun j => Fin.elim0 j⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotCellForm_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot slope : R) (z : Fin l → Fin q → R) (t : Fin q → R)
    (x d : R) (i : Fin q) (beta : Fin l → Fin q) :
    pivotCellForm (Fin.cons pivot v) slope (Fin.cons t z) x d (Fin.cons i beta) =
      pivotCellForm v slope z (x - pivot * t i) (d + t i) beta := by
  simp only [pivotCellForm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem pivotGridFactor_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (t : Fin q → R)
    (x d : R) :
    pivotGridFactor (Fin.cons pivot v) slope f (Fin.cons t z) x d =
      ∏ i : Fin q, pivotGridFactor v slope f z (x - pivot * t i) (d + t i) := by
  unfold pivotGridFactor
  rw [prod_dependent_fin_cons]
  simp only [pivotCellForm_cons]
  rw [Finset.prod_comm]

theorem pivotKernelFactor_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot a b : R) (parameter : ℝ) (f g : R → ℝ)
    (z : Fin l → Fin q → R) (t : Fin q → R) (x d : R) :
    pivotKernelFactor (Fin.cons pivot v) a b parameter f g (Fin.cons t z) x d =
      ∏ i : Fin q, pivotKernelFactor v a b parameter f g z (x - pivot * t i) (d + t i) := by
  unfold pivotKernelFactor
  rw [prod_dependent_fin_cons]
  simp only [pivotCellForm_cons]
  rw [Finset.prod_comm]

theorem pivotStageIntegrand_cons {I R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot : R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (t : Fin q → R) (x d : R) :
    pivotStageIntegrand (Fin.cons pivot v) S slopes mu a b parameter f g (Fin.cons t z) x d =
      ∏ i : Fin q, pivotStageIntegrand v S slopes mu a b parameter f g z
        (x - pivot * t i) (d + t i) := by
  simp only [pivotStageIntegrand, pivotGridFactor_cons, pivotKernelFactor_cons, Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

theorem pivotStageIntegrand_peel {I R : Type*} [DecidableEq I] [CommRing R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (x d : R)
    {i : I} (hi : i ∈ S) :
    pivotStageIntegrand v S slopes mu a b parameter f g z x d =
      pivotRootFactor v (slopes i) (mu i) z (x + slopes i * d) *
        pivotStageIntegrand v (S.erase i) slopes mu a b parameter f g z x d := by
  unfold pivotStageIntegrand
  rw [← Finset.mul_prod_erase S _ hi, pivotGridFactor_root]
  ring

theorem pivotStageCount_cons {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (pivot : R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) (Fin.cons pivot v) S slopes mu a b parameter f g =
      𝔼 z : Fin l → Fin q → R, 𝔼 x, 𝔼 d, 𝔼 t : Fin q → R,
        ∏ i : Fin q, pivotStageIntegrand v S slopes mu a b parameter f g z
          (x - pivot * t i) (d + t i) := by
  rw [pivotStageCount, expect_fin_cons]
  simp only [pivotStageIntegrand_cons]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotStageCount_cons_nonneg {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (hq : Even q) (v : Fin l → R) (pivot : R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) :
    0 ≤ pivotStageCount (q := q) (Fin.cons pivot v) S slopes mu a b parameter f g := by
  rw [pivotStageCount_cons]
  have hm (z : Fin l → Fin q → R) :=
    pivot_even_moment q hq pivot (pivotStageIntegrand v S slopes mu a b parameter f g z)
  simp only [hm]
  exact Finset.expect_nonneg (fun z _ => Finset.expect_nonneg (fun w _ => pow_nonneg (abs_nonneg _) _))

theorem pivotStageCount_step {I R : Type*} [DecidableEq I] [CommRing R] [Fintype R]
    {l : ℕ} (n : ℕ) (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) {i : I} (hi : i ∈ S) {p : ℝ}
    (hmu : ∀ x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) :
    |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ^ (2 ^ (n + 1)) ≤
      (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w, pivotRootFactor v (slopes i) (mu i) z w) ^
        (2 ^ (n + 1) - 1) * Real.exp (((2 ^ (n + 1)) ^ l : ℕ) * p) *
      pivotStageCount (q := 2 ^ (n + 1)) (Fin.cons (slopes i) v) (S.erase i) slopes mu a b parameter f g := by
  let D : (Fin l → Fin (2 ^ (n + 1)) → R) → R → ℝ := pivotRootFactor v (slopes i) (mu i)
  let H : (Fin l → Fin (2 ^ (n + 1)) → R) → R → R → ℝ :=
    pivotStageIntegrand v (S.erase i) slopes mu a b parameter f g
  have h := pivot_weighted_dyadic_step n (slopes i) D H (Real.exp_nonneg _)
    (fun z w => pivotRootFactor_nonneg v (slopes i) (mu i) (fun x => (hmu x).1) z w)
    (fun z w => pivotRootFactor_le_exp v (slopes i) (mu i) hmu z w)
  have hleft : (𝔼 z, 𝔼 x, 𝔼 d, D z (x + slopes i * d) * H z x d) =
      pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g := by
    unfold pivotStageCount
    apply Finset.expect_congr rfl
    intro z _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro d _
    exact (pivotStageIntegrand_peel v S slopes mu a b parameter f g z x d hi).symm
  have hright : (𝔼 z, 𝔼 x, 𝔼 d, 𝔼 t : Fin (2 ^ (n + 1)) → R,
      ∏ j, H z (x - slopes i * t j) (d + t j)) =
        pivotStageCount (q := 2 ^ (n + 1)) (Fin.cons (slopes i) v) (S.erase i) slopes mu a b parameter f g := by
    exact (pivotStageCount_cons v (slopes i) (S.erase i) slopes mu a b parameter f g).symm
  rw [hleft, hright] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotGridFactor_zero {R : Type*} [CommRing R] {q : ℕ}
    (v : Fin 0 → R) (slope : R) (f : R → ℝ) (z : Fin 0 → Fin q → R) (x d : R) :
    pivotGridFactor v slope f z x d = f (x + slope * d) := by
  unfold pivotGridFactor
  rw [Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp [pivotCellForm]

theorem pivotKernelFactor_zero {R : Type*} [CommRing R] {q : ℕ}
    (v : Fin 0 → R) (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin 0 → Fin q → R) (x d : R) :
    pivotKernelFactor v a b parameter f g z x d = countingKernel parameter (f (x + a * d)) (g (x + b * d)) := by
  unfold pivotKernelFactor
  rw [Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp [pivotCellForm]

theorem pivotStageCount_zero {I R : Type*} [CommRing R] [Fintype R] {q : ℕ}
    (v : Fin 0 → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) v S slopes mu a b parameter f g =
      𝔼 x, 𝔼 d, (∏ i ∈ S, mu i (x + slopes i * d)) *
        countingKernel parameter (f (x + a * d)) (g (x + b * d)) := by
  simp only [pivotStageCount, pivotStageIntegrand, pivotGridFactor_zero,
    pivotKernelFactor_zero, Fintype.expect_const]

theorem pivotStageCount_terminal {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (hab : IsUnit (b - a)) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) v (∅ : Finset I) slopes mu a b parameter f g =
      𝔼 z : Fin l → Fin q → R, countingKernelProductAverage parameter
        (fun (beta : Fin l → Fin q) (u : R) => f (u + ∑ j, (a - v j) * z j (beta j)))
        (fun (beta : Fin l → Fin q) (w : R) => g (w + ∑ j, (b - v j) * z j (beta j))) := by
  simp only [pivotStageCount, pivotStageIntegrand, Finset.prod_empty, one_mul]
  apply Finset.expect_congr rfl
  intro z _
  exact expect_two_slopes a b hab (fun u w => ∏ beta : Fin l → Fin q,
    countingKernel parameter (f (u + ∑ j, (a - v j) * z j (beta j)))
      (g (w + ∑ j, (b - v j) * z j (beta j))))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PivotGridBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_volume (r q l : ℕ) :
    positiveGridVolume (Fin.cons r (fun _ : Fin l => q)) = r * q ^ l := by
  simp [positiveGridVolume, Fin.prod_univ_succ]

theorem pivotRootFactor_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 w, pivotRootFactor v slope f z w) =
      positiveGridMean (Fin.cons 1 (fun _ : Fin l => q)) (fun _ => f) := by
  rw [← scaledRootGrid_mean 1 q l (fun j => slope - v j) hunit (fun _ _ => f)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const, pivotRootFactor]

theorem pivot_boolean_product_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ)
    (choice : (Fin l → Fin q) → Bool) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
      if choice beta then
        f (u + ∑ j, (slope - v j) * z j (beta j)) *
        f (w + ∑ j, (slope - v j) * z j (beta j)) else 1) =
      positiveGridMean (Fin.cons 2 (fun _ : Fin l => q))
        (fun beta x => if choice (fun j => beta j.succ) then f x else 1) := by
  rw [← scaledRootGrid_mean 2 q l (fun j => slope - v j) hunit
    (fun _ beta x => if choice beta then f x else 1)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro u _
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro w _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const]
  apply Finset.prod_congr rfl
  intro beta _
  by_cases h : choice beta
  · simp only [h, ite_true]
  · simp only [h, Bool.false_eq_true, ite_false, mul_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_pivot_grid_bounds (s : ℕ) {delta C0 : ℝ} (hdelta : 0 < delta) (hC0 : 1 ≤ C0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {N l q : ℕ} [NeZero N] {p xi : ℝ}, 2 ≤ p → 0 < xi → xi ≤ xi0 →
      Odd N → Real.exp ((p + 2) ^ C) ≤ N → l ≤ s → 1 ≤ q → (q : ℝ) ≤ C0 * p →
      ∀ (v : Fin l → ZMod N) (slope : ZMod N), (∀ j, IsUnit (slope - v j)) →
      ∀ f : ZMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) f (fun _ => 1 + xi) →
      (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 w, pivotRootFactor v slope f z w) ≤
        (1 + delta) ^ (q ^ l) ∧
      ∀ choice : (Fin l → Fin q) → Bool,
        (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
          if choice beta then
            f (u + ∑ j, (slope - v j) * z j (beta j)) *
            f (w + ∑ j, (slope - v j) * z j (beta j)) else 1) ≤
          (1 + delta) ^ (2 * q ^ l) := by
  obtain ⟨C, hC, xi0, hxi0, hgrid⟩ := exists_positiveGrid_family_counting s hdelta hC0
  refine ⟨C, hC, xi0, hxi0, ?_⟩
  intro N l q _ p xi hp hxi hxib hodd hN hl hq hqcap v slope hunit f hf hcompare
  have hrootcap : (2 : ℝ) ≤ C0 * p := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC0) (show 0 ≤ p by linarith)]
  have hshape (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ∀ i : Fin (l + 1), 1 ≤ (Fin.cons r (fun _ : Fin l => q) : Fin (l + 1) → ℕ) i ∧
        (((Fin.cons r (fun _ : Fin l => q) : Fin (l + 1) → ℕ) i : ℕ) : ℝ) ≤ C0 * p := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact ⟨hr, (show (r : ℝ) ≤ 2 by exact_mod_cast hr2).trans hrootcap⟩
    · exact ⟨hq, hqcap⟩
  have hbound (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2)
      (ch : PositiveGridVertex (Fin.cons r (fun _ : Fin l => q)) → Option Unit) :
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun beta x => (ch beta).elim 1 (fun _ => f x)) ≤ (1 + delta) ^ (r * q ^ l) := by
    have h := hgrid hp hxi hxib hodd hN (show 1 ≤ l + 1 by omega)
      (show l + 1 ≤ s + 1 by omega) (Fin.cons r (fun _ : Fin l => q)) (hshape r hr hr2)
      (fun _ : Unit => f) (fun _ => hf) (fun _ => @hcompare) ch
    simpa only [rootGrid_volume] using h
  constructor
  · rw [pivotRootFactor_mean_grid v slope hunit]
    simpa only [Option.elim_some, one_mul] using hbound 1 (by omega) (by omega) (fun _ => some ())
  · intro choice
    rw [pivot_boolean_product_mean_grid v slope hunit f choice]
    let ch : PositiveGridVertex (Fin.cons 2 (fun _ : Fin l => q)) → Option Unit :=
      fun beta => if choice (fun j => beta j.succ) then some () else none
    have h := hbound 2 (by omega) (by omega) ch
    have heq : (fun beta x => (ch beta).elim 1 (fun _ => f x)) =
        (fun (beta : PositiveGridVertex (Fin.cons 2 (fun _ : Fin l => q))) x =>
          if choice (fun j => beta j.succ) then f x else 1) := by
      funext beta x
      dsimp only [ch]
      split_ifs <;> rfl
    rw [heq] at h
    exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PivotNativeIteration
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def pivotIterationBound (q r m : ℕ) (p B : ℝ) : ℝ :=
  Real.exp ((r : ℝ) * p * m / q) * B ^ ((r + 2) * m)

theorem pivotIterationBound_nonneg (q r m : ℕ) (p : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ pivotIterationBound q r m p B :=
  mul_nonneg (Real.exp_nonneg _) (pow_nonneg hB _)

theorem pivotIterationBound_zero (q m : ℕ) (p B : ℝ) :
    pivotIterationBound q 0 m p B = B ^ (2 * m) := by
  simp [pivotIterationBound]

theorem pivotIterationBound_step {q : ℕ} (hq : 1 ≤ q) (r m : ℕ) (p : ℝ)
    {B : ℝ} (hB : 1 ≤ B) :
    (B ^ m) ^ (q - 1) * Real.exp ((m : ℝ) * p) *
        pivotIterationBound q r (q * m) p B ≤
      (pivotIterationBound q (r + 1) m p B) ^ q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he : (m : ℝ) * p + r * p * (q * m) / q =
      q * (((r + 1 : ℕ) : ℝ) * p * m / q) := by
    push_cast
    field_simp [hq0]
    ring
  have hn : m * (q - 1) + (r + 2) * (q * m) ≤ ((r + 1 + 2) * m) * q := by
    have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq
    nlinarith
  unfold pivotIterationBound
  simp only [Nat.cast_mul]
  rw [mul_pow, ← Real.exp_nat_mul]
  calc
    (B ^ m) ^ (q - 1) * Real.exp ((m : ℝ) * p) *
        (Real.exp ((r : ℝ) * p * (q * m) / q) * B ^ ((r + 2) * (q * m))) =
      (Real.exp ((m : ℝ) * p) * Real.exp ((r : ℝ) * p * (q * m) / q)) *
        ((B ^ m) ^ (q - 1) * B ^ ((r + 2) * (q * m))) := by ring
    _ = Real.exp (q * (((r + 1 : ℕ) : ℝ) * p * m / q)) *
        B ^ (m * (q - 1) + (r + 2) * (q * m)) := by
      rw [← Real.exp_add, he, ← pow_mul, ← pow_add]
    _ ≤ Real.exp (q * (((r + 1 : ℕ) : ℝ) * p * m / q)) *
        B ^ (((r + 1 + 2) * m) * q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hn) (Real.exp_nonneg _)
    _ = _ := by rw [pow_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotStageCount_terminal_le {I R : Type*} [CommRing R] [Fintype R]
    {l q : ℕ} (v : Fin l → R) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (hab : IsUnit (b - a)) {parameter A : ℝ}
    (hparameter : 0 ≤ parameter) (hparameter1 : parameter ≤ 1) (hA : 0 ≤ A)
    (f g : R → ℝ)
    (hf : ∀ choice : (Fin l → Fin q) → Bool,
      (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
        if choice beta then
          f (u + ∑ j, (a - v j) * z j (beta j)) *
          f (w + ∑ j, (a - v j) * z j (beta j)) else 1) ≤ A)
    (hg : ∀ choice : (Fin l → Fin q) → Bool,
      (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
        if choice beta then
          g (u + ∑ j, (b - v j) * z j (beta j)) *
          g (w + ∑ j, (b - v j) * z j (beta j)) else 1) ≤ A) :
    |pivotStageCount (q := q) v (∅ : Finset I) slopes mu a b parameter f g| ≤ A := by
  rw [pivotStageCount_terminal v slopes mu a b hab]
  exact countingKernelProductAverage_outer_abs_le hparameter hparameter1 hA _ _ hf hg

theorem pivotStageCount_iterate {I R : Type*} [DecidableEq I] [CommRing R] [Fintype R]
    (s n : ℕ) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) {p B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p)
    (hroot : ∀ {l : ℕ}, l ≤ s → ∀ (v : Fin l → R) (i : I),
      (∀ j, IsUnit (slopes i - v j)) →
      (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
        pivotRootFactor v (slopes i) (mu i) z w) ≤ B ^ ((2 ^ (n + 1)) ^ l))
    (hterminal : ∀ {l : ℕ}, l ≤ s → ∀ (v : Fin l → R),
      PivotCompatible v (∅ : Finset I) slopes a b →
      |pivotStageCount (q := 2 ^ (n + 1)) v (∅ : Finset I) slopes mu a b parameter f g| ≤
        B ^ (2 * (2 ^ (n + 1)) ^ l))
    {l : ℕ} (v : Fin l → R) (S : Finset I) (hsize : l + S.card ≤ s)
    (hcompatible : PivotCompatible v S slopes a b) :
    |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ≤
      pivotIterationBound (2 ^ (n + 1)) S.card ((2 ^ (n + 1)) ^ l) p B := by
  have hq : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  induction S using Finset.induction_on generalizing l with
  | empty =>
      simpa only [Finset.card_empty, pivotIterationBound_zero] using
        hterminal (by simpa only [Finset.card_empty, add_zero] using hsize) v hcompatible
  | @insert i S hi ih =>
      have hmem : i ∈ insert i S := Finset.mem_insert_self i S
      have hc := hcompatible.cons_erase hmem
      rw [Finset.erase_insert hi] at hc
      have hs : (l + 1) + S.card ≤ s := by
        rw [Finset.card_insert_of_notMem hi] at hsize
        omega
      have hn := ih (Fin.cons (slopes i) v) hs hc
      have hrep : (2 ^ (n + 1)) ^ (l + 1) = 2 ^ (n + 1) * (2 ^ (n + 1)) ^ l := by
        rw [pow_succ, Nat.mul_comm]
      rw [hrep] at hn
      have hr := pivotStageCount_step n v (insert i S) slopes mu a b parameter f g hmem (hmu i)
      rw [Finset.erase_insert hi] at hr
      have hd := hroot (show l ≤ s by omega) v i
        (fun j => (hcompatible.2.2.2 j).2.2 i hmem)
      have hd0 : 0 ≤ (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
          pivotRootFactor v (slopes i) (mu i) z w) :=
        Finset.expect_nonneg (fun z _ => Finset.expect_nonneg
          (fun w _ => pivotRootFactor_nonneg v (slopes i) (mu i) (fun x => (hmu i x).1) z w))
      have hcoef := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd (2 ^ (n + 1) - 1))
        (Real.exp_nonneg (((2 ^ (n + 1)) ^ l : ℕ) * p))
      have hcoef0 : 0 ≤ (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
          pivotRootFactor v (slopes i) (mu i) z w) ^ (2 ^ (n + 1) - 1) *
          Real.exp (((2 ^ (n + 1)) ^ l : ℕ) * p) :=
        mul_nonneg (pow_nonneg hd0 _) (Real.exp_nonneg _)
      have hpower := hr.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hcoef0).trans
        (mul_le_mul hcoef hn (abs_nonneg _)
          (mul_nonneg (pow_nonneg (pow_nonneg hB0 _) _) (Real.exp_nonneg _))))
      have hfinal := hpower.trans
        (pivotIterationBound_step hq S.card ((2 ^ (n + 1)) ^ l) p hB)
      rw [Finset.card_insert_of_notMem hi]
      exact le_of_pow_le_pow_left₀ (by omega)
        (pivotIterationBound_nonneg _ _ _ _ hB0) hfinal

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_pivot_stage_bound (s : ℕ) {delta C0 : ℝ} (hdelta : 0 < delta) (hC0 : 1 ≤ C0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {N : ℕ} [NeZero N] {p xi : ℝ}, 2 ≤ p → 0 < xi → xi ≤ xi0 →
      Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ) ≤ C0 * p →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ)
        (a b : ZMod N) (parameter : ℝ) (f g : ZMod N → ℝ),
      0 ≤ parameter → parameter ≤ 1 →
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (mu i) (fun _ => 1 + xi)) →
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) f (fun _ => 1 + xi) →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) g (fun _ => 1 + xi) →
      ∀ {l : ℕ} (v : Fin l → ZMod N) (S : Finset I), l + S.card ≤ s →
        PivotCompatible v S slopes a b →
        |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ≤
          pivotIterationBound (2 ^ (n + 1)) S.card ((2 ^ (n + 1)) ^ l) p (1 + delta) := by
  obtain ⟨C, hC, xi0, hxi0, hgrid⟩ := exists_pivot_grid_bounds s hdelta hC0
  refine ⟨C, hC, xi0, hxi0, ?_⟩
  intro N _ p xi hp hxi hxib hodd hN n hqcap I _ slopes mu a b parameter f g
    hparameter hparameter1 hmu hcompare hf hfcompare hg hgcompare l v S hsize hcompatible
  have hq : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  have hB0 : 0 ≤ 1 + delta := by linarith
  apply pivotStageCount_iterate s n slopes mu a b parameter f g (by linarith) hmu
    (hroot := ?_) (hterminal := ?_) v S hsize hcompatible
  · intro k hk u i hunit
    exact (hgrid hp hxi hxib hodd hN hk hq hqcap u (slopes i) hunit (mu i)
      (hmu i) (@hcompare i)).1
  · intro k hk u hc
    apply pivotStageCount_terminal_le u slopes mu a b hc.1 hparameter hparameter1
      (pow_nonneg hB0 _) f g
    · exact (hgrid hp hxi hxib hodd hN hk hq hqcap u a
        (fun j => (hc.2.2.2 j).1) f hf hfcompare).2
    · exact (hgrid hp hxi hxib hodd hN hk hq hqcap u b
        (fun j => (hc.2.2.2 j).2.1) g hg hgcompare).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerBoxInverse
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_native_integer_box_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + n + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, htransfer⟩ := exists_native_inverse_on_cyclic_encoding s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((4 * X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + 4 * (n : ℝ) + A) ^ A ≤ (p + n + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + 4 * (n : ℝ) + A ≤ 4 * (p + n) + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + n) (by positivity)
  obtain ⟨V, hV⟩ := htransfer (integerBox T) (integerBox_nonempty T) (boxIntegerCode T)
    (boxCyclicCode_reflectsPairSums T) (fun x hx => boxIntegerCode_bounds T x hx)
    hp (by positivity : (0 : ℝ) ≤ 4 * n) (boxCode_density_lower T) f hf hGowers
  exact ⟨V.mono hcost, hV⟩

theorem exists_native_integer_box_inverse_bounded_dimension (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → (n : ℝ) ≤ (p + D) ^ D → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, hinverse⟩ := exists_native_integer_box_inverse s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + (X + Polynomial.C D) ^ D + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp hn f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + n + A) ^ A ≤ (p + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + (n : ℝ) + A ≤ p + (p + D) ^ D + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp0
  obtain ⟨V, hV⟩ := hinverse T hp f hf hGowers
  exact ⟨V.mono hcost, hV⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DyadicCountingParameters
noncomputable section
namespace OAI

section

namespace Erdos3

open Filter Topology

theorem exists_counting_kernel_parameters (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧
      ∀ p : ℝ, 2 ≤ p → ∃ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ) ≤ C0 * p ∧
        ∀ r : ℕ, r ≤ s →
          pivotIterationBound (2 ^ (n + 1)) r 1 p (1 + delta) < 1 + tau := by
  have hcontinuous : ContinuousAt
      (fun x : ℝ => Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2)) 0 := by fun_prop
  have htend : Tendsto (fun x : ℝ => Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2))
      (𝓝 0) (𝓝 1) := by simpa using hcontinuous.tendsto
  have heventually : ∀ᶠ x : ℝ in 𝓝 0,
      Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2) < 1 + tau :=
    htend.eventually_lt_const (by linarith)
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff_ball.mp heventually
  let delta := min a 1 / 2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdelta1 : delta < 1 := by
    dsimp [delta]
    have h := min_le_right a (1 : ℝ)
    linarith
  have hdeltaa : delta < a := by
    dsimp [delta]
    have h := min_le_left a (1 : ℝ)
    linarith
  have hsmall : Real.exp ((s : ℝ) * delta) * (1 + delta) ^ (s + 2) < 1 + tau :=
    hball delta (by simpa [Real.dist_eq, abs_of_pos hdelta] using hdeltaa)
  refine ⟨delta, hdelta, 2 / delta, ?_, ?_⟩
  · apply (le_div_iff₀ hdelta).2
    linarith
  · intro p hp
    have hp0 : 0 < p := by linarith
    have hnear : 1 ≤ p / delta := by
      apply (le_div_iff₀ hdelta).2
      linarith
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hnear (show (1 : ℝ) < 2 by norm_num)
    have hq0 : 0 < ((2 ^ (n + 1) : ℕ) : ℝ) := by positivity
    have hqcap : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (2 / delta) * p := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      calc
        (2 : ℝ) ^ n * 2 ≤ (p / delta) * 2 := mul_le_mul_of_nonneg_right hlo (by norm_num)
        _ = _ := by ring
    have hpq : p / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ delta := by
      apply (div_le_iff₀ hq0).2
      have hhi' : p / delta < ((2 ^ (n + 1) : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hhi
      have h := (div_lt_iff₀ hdelta).mp hhi'
      nlinarith
    refine ⟨n, hqcap, ?_⟩
    intro r hrs
    have hexp : (r : ℝ) * p / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ s * delta := by
      rw [mul_div_assoc]
      exact mul_le_mul (by exact_mod_cast hrs) hpq (le_of_lt (div_pos hp0 hq0))
        (Nat.cast_nonneg s)
    have hpow : (1 + delta) ^ (r + 2) ≤ (1 + delta) ^ (s + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    unfold pivotIterationBound
    simp only [Nat.cast_one, mul_one]
    exact (mul_le_mul (Real.exp_le_exp.mpr hexp) hpow
      (pow_nonneg (by linarith) _) (Real.exp_nonneg _)).trans_lt hsmall

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CubeMixtureNativeDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_native_partner_of_cube_mixture (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
      {I : Type*} [Fintype I] (p : ℝ), 0 ≤ p → (n : ℝ) ≤ p →
      ∀ (f : (Fin n → ℤ) → ℂ) (c : I → ℂ)
        (twist : I → (Fin (s + 1) → Bool) → (Fin n → ℤ) → ℂ),
      (∀ x ∈ integerBox N, ‖f x‖ ≤ 1) →
      (∀ i ω x, x ∈ integerBox N → ‖twist i ω x‖ ≤ 1) →
      (∑ i, ‖c i‖) ≤ Real.exp p →
      ∀ z : ℂ, Real.exp (-p) ≤ z.re →
      ‖z - ∑ i, c i * normalizedSupportedCubeSum (s + 1) (integerBox N)
        (fun ω x => f x * twist i ω x)‖ ≤ Real.exp (-p) / 2 →
      ∀ ω : Fin (s + 1) → Bool,
      ∃ (i : I) (V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + 2) ^ C)
        (integerBox N) id (fun x => f x * twist i ω x)),
        V.test.normBound ≤ 1 ∧
        Real.exp (-((p + 2) ^ C)) ≤
          ‖𝔼 x ∈ integerBox N, f x * star (star (twist i ω x) * V.test.eval x)‖ := by
  obtain ⟨A, _, hinverse⟩ := exists_native_integer_box_inverse s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((3 * X + 2 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n N _ I _ p hp hn f c twist hf htwist hc z hz herr ω
  let F := fun i ω x => f x * twist i ω x
  have hF (i) (ω) (x) (hx : x ∈ integerBox N) : ‖F i ω x‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_mul (hf x hx) (htwist i ω x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hlarge : Real.exp (-p) / 2 ≤
      ‖∑ i, c i * normalizedSupportedCubeSum (s + 1) (integerBox N) (F i)‖ := by
    have h := norm_sub_norm_le z (∑ i, c i * normalizedSupportedCubeSum (s + 1) (integerBox N) (F i))
    have hreal := Complex.re_le_norm z
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term c
    (fun i => normalizedSupportedCubeSum (s + 1) (integerBox N) (F i))
    (half_pos (Real.exp_pos _)) (Real.exp_pos p) hc hlarge
  have hG : Real.exp (-(2 * p + 2)) ≤ integerBoxGowersNorm N (s + 1) (F i ω) := by
    have he : Real.exp (-(2 * p)) / 2 = (Real.exp (-p) / 2) / Real.exp p := by
      rw [div_right_comm, ← Real.exp_sub]
      congr 2
      ring
    have hsmall : Real.exp (-(2 * p + 2)) ≤ Real.exp (-(2 * p)) / 2 :=
      (Real.exp_le_exp.mpr (by linarith : -(2 * p + 2) ≤ -(2 * p) - 1)).trans
        (exp_sub_one_le_half_exp (-(2 * p)))
    rw [he] at hsmall
    exact (hsmall.trans hi).trans
      (normalizedSupportedCubeSum_le_vertex (boxReduction_reflectsPairSums N) s (F i) (hF i) ω)
  obtain ⟨V, hV⟩ := hinverse N (by linarith : 2 ≤ 2 * p + 2) (F i ω) (hF i ω) hG
  have hcost : (2 * p + 2 + n + A) ^ A ≤ (p + 2) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show 2 * p + 2 + (n : ℝ) + A ≤ 3 * p + 2 + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨i, V.mono hcost, hV, ?_⟩
  simpa only [star_mul, star_star, F, id_eq, mul_assoc, mul_left_comm, mul_comm] using
    (V.mono hcost).correlation

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProgressionKernelBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_progression_kernel_bound (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {N : ℕ} [NeZero N] {p xi : ℝ}, 2 ≤ p → 0 < xi → xi ≤ xi0 →
      Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ)
        (a b : ZMod N) (parameter : ℝ) (f g : ZMod N → ℝ),
      0 ≤ parameter → parameter ≤ 1 →
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (mu i) (fun _ => 1 + xi)) →
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) f (fun _ => 1 + xi) →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) g (fun _ => 1 + xi) →
      ∀ S : Finset I, S.card ≤ s → IsUnit (b - a) →
        (∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i)) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) →
        |𝔼 x, 𝔼 d, (∏ i ∈ S, mu i (x + slopes i * d)) *
          countingKernel parameter (f (x + a * d)) (g (x + b * d))| < 1 + tau := by
  obtain ⟨delta, hdelta, C0, hC0, hparameters⟩ := exists_counting_kernel_parameters s htau
  obtain ⟨C, hC, xi0, hxi0, hstage⟩ := exists_pivot_stage_bound s hdelta hC0
  refine ⟨C, hC, xi0, hxi0, ?_⟩
  intro N _ p xi hp hxi hxib hodd hN I _ slopes mu a b parameter f g
    hparameter hparameter1 hmu hcompare hf hfcompare hg hgcompare S hS hab hends hpairs
  obtain ⟨n, hqcap, hsmall⟩ := hparameters p hp
  let v : Fin 0 → ZMod N := Fin.elim0
  have hc := pivotCompatible_zero v S slopes a b hab hends hpairs
  have h := hstage hp hxi hxib hodd hN n hqcap slopes mu a b parameter f g
    hparameter hparameter1 hmu hcompare hf hfcompare hg hgcompare v S
    (by simpa only [zero_add] using hS) hc
  rw [pivotStageCount_zero] at h
  simpa only [pow_zero] using h.trans_lt (hsmall S.card hS)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalCubeNativeDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem conjugationPower_twice (n : ℕ) (z : ℂ) :
    conjugationPower n (conjugationPower n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (conjugationPower n (star (conjugationPower n z))) = z
    rw [conjugationPower_star, ih, star_star]

namespace BooleanCubeKernel

def vertexFinsetEquiv (j : ℕ) : (Fin j → Bool) ≃ Finset (Fin j) where
  toFun ω := Finset.univ.filter (fun i => ω i)
  invFun s := fun i => decide (i ∈ s)
  left_inv ω := by funext i; simp
  right_inv s := by ext i; simp

theorem vertexFinsetEquiv_card {j : ℕ} (ω : Fin j → Bool) :
    (vertexFinsetEquiv j ω).card = booleanWeight ω := by
  simp only [vertexFinsetEquiv, Equiv.coe_fn_mk, booleanWeight]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem physical_twisted_cube_product {X : Type*} (j : ℕ)
    (f : (X → ℤ) → ℂ) (twist : Finset (Fin j) → (X → ℤ) → ℂ)
    (u : X → (Unit ⊕ Fin j) → ℤ) :
    (∏ s, conjugationPower s.card (f (physicalCubeVertexValue u s)) *
      twist s (physicalCubeVertexValue u s)) =
    mixedCubeProduct (fun ω x => f x * conjugationPower (booleanWeight ω)
      (twist (vertexFinsetEquiv j ω) x))
      (physicalCubeParametersEquiv X j u).1 (physicalCubeParametersEquiv X j u).2 := by
  rw [← (vertexFinsetEquiv j).prod_comp]
  apply Finset.prod_congr rfl
  intro ω _
  rw [vertexFinsetEquiv_card]
  change conjugationPower (booleanWeight ω)
      (f (physicalCubeVertexValue u (Finset.univ.filter (fun i => ω i)))) *
      twist (vertexFinsetEquiv j ω) (physicalCubeVertexValue u (Finset.univ.filter (fun i => ω i))) = _
  rw [physicalCubeParametersEquiv_vertex, map_mul, conjugationPower_twice]

theorem physical_twisted_cube_mean {X : Type*} (j : ℕ)
    (Q : Finset (X → ℤ)) (f : (X → ℤ) → ℂ)
    (twist : Finset (Fin j) → (X → ℤ) → ℂ) :
    (𝔼 cube : SupportedCube j (Q : Set (X → ℤ)),
      let u := (physicalCubeParametersEquiv X j).symm cube.val
      ∏ s, conjugationPower s.card (f (physicalCubeVertexValue u s)) *
        twist s (physicalCubeVertexValue u s)) =
      normalizedSupportedCubeSum j Q (fun ω x => f x *
        conjugationPower (booleanWeight ω) (twist (vertexFinsetEquiv j ω) x)) := by
  simp_rw [physical_twisted_cube_product, Equiv.apply_symm_apply]
  simp only [normalizedSupportedCubeSum, supportedCubeSum, Fintype.expect_eq_sum_div_card,
    Nat.card_eq_fintype_card]

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

noncomputable def integerSelfSiteTest {X : Type*} (q : ℕ) (f : (X → ℤ) → ℂ)
    (site : Finset (Fin q)) (y : X → ℝ) : ℂ :=
  conjugationPower site.card (f (fun x => ⌊y x⌋))

theorem integerSelfSiteTest_norm_le {X : Type*} (q : ℕ) (f : (X → ℤ) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (site : Finset (Fin q)) (y : X → ℝ) :
    ‖integerSelfSiteTest q f site y‖ ≤ 1 := by
  rw [integerSelfSiteTest, conjugationPower_norm]
  exact hf _

theorem physicalCubeSiteTest_self_joint {X K : Type*} [Fintype K] (q : ℕ)
    (f : (X → ℤ) → ℂ) (root : K → ℤ) (D : Matrix (Fin q) K ℤ)
    (base : X → ℤ) (z : Option K × X → ℤ) :
    physicalCubeSiteTest (integerSelfSiteTest q f) (physicalCubeRootDifferences root D base z) =
      mixedCubeProduct (fun _ t => f (jointIntegerPhysicalSite t (base, z))) D root := by
  simp only [physicalCubeSiteTest, integerSelfSiteTest, Int.floor_intCast]
  rw [← (vertexFinsetEquiv q).prod_comp]
  apply Finset.prod_congr rfl
  intro ω _
  rw [vertexFinsetEquiv_card]
  change conjugationPower (booleanWeight ω) (f (physicalCubeVertexValue
    (physicalCubeRootDifferences root D base z) (vertexFinsetEquiv q ω))) =
      conjugationPower (booleanWeight ω) (f (jointIntegerPhysicalSite (root + cubeShift D ω) (base, z)))
  congr 2
  have hroot : integerAffineCube root D (vertexFinsetEquiv q ω) = root + cubeShift D ω := by
    funext k
    simp only [integerAffineCube, vertexFinsetEquiv, Equiv.coe_fn_mk,
      cubeShift, Pi.add_apply, Finset.sum_apply, Finset.sum_filter, ite_apply, Pi.zero_apply]
  funext x
  change physicalCubeRootDifferences root D base z x (.inl ()) +
    ∑ i ∈ vertexFinsetEquiv q ω, physicalCubeRootDifferences root D base z x (.inr i) = _
  rw [physicalCubeRootDifferences_vertex, hroot]

theorem normalizedSupportedCubeSum_joint {X K : Type*} [Fintype K] (q : ℕ)
    (Q : Finset (K → ℤ)) (f : (X → ℤ) → ℂ)
    (base : X → ℤ) (z : Option K × X → ℤ) :
    normalizedSupportedCubeSum q Q (fun _ t => f (jointIntegerPhysicalSite t (base, z))) =
      𝔼 cube : SupportedCube q (Q : Set (K → ℤ)),
        physicalCubeSiteTest (integerSelfSiteTest q f)
          (physicalCubeRootDifferences cube.val.2 cube.val.1 base z) := by
  calc
    _ = (𝔼 cube : SupportedCube q (Q : Set (K → ℤ)),
        mixedCubeProduct (fun _ t => f (jointIntegerPhysicalSite t (base, z))) cube.val.1 cube.val.2) := by
      simp only [normalizedSupportedCubeSum, supportedCubeSum,
        Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]
    _ = _ := Finset.expect_congr rfl (fun cube _ =>
      (physicalCubeSiteTest_self_joint q f cube.val.2 cube.val.1 base z).symm)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators

theorem commonStridePoint_cube {K : Type*} (q : ℕ) (c root : K → ℤ) (d : ℕ)
    (D : Fin q → K → ℤ) (ω : Fin q → Bool) :
    commonStridePoint c d (root + cubeShift D ω) =
      commonStridePoint c d root + cubeShift (fun j k => (d : ℤ) * D j k) ω := by
  funext k
  simp only [commonStridePoint, cubeShift, Pi.add_apply, Finset.sum_apply]
  rw [mul_add, Finset.mul_sum]
  rw [add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  cases ω j <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Pi.zero_apply, mul_zero]

theorem mixedCubeProduct_commonStride {K : Type*} (q : ℕ) (c root : K → ℤ) (d : ℕ)
    (D : Fin q → K → ℤ) (F : (Fin q → Bool) → (K → ℤ) → ℂ) :
    mixedCubeProduct (fun ω u => F ω (commonStridePoint c d u)) D root =
      mixedCubeProduct F (fun j k => (d : ℤ) * D j k) (commonStridePoint c d root) := by
  unfold mixedCubeProduct
  apply Finset.prod_congr rfl
  intro ω _
  dsimp only
  rw [commonStridePoint_cube]

theorem commonStride_normalized_cube_source {K X : Type*} [Fintype K] [DecidableEq K]
    (q : ℕ) (H : K → ℕ) (hH : ∀ k, 0 < H k) (c : K → ℤ) (d : ℕ)
    (f : (X → ℤ) → ℂ) (base : X → ℤ) (z : Option K × X → ℤ) :
    normalizedSupportedCubeSum q (integerBox H)
        (fun _ u => f (jointIntegerPhysicalSite (commonStridePoint c d u) (base, z))) =
      (FiniteProbabilityWeights.pi (fun k => integerScalarCubeWeights (Fin q) (H k) (hH k))).complexMean
        (fun u => physicalCubeSiteTest (integerSelfSiteTest q f)
          (physicalCubeRootDifferences
            (commonStridePoint c d (fun k => (u k none : ℤ)))
            (fun j k => (d : ℤ) * (u k (some j) : ℤ)) base z)) := by
  rw [normalizedSupportedCubeSum_eq_scalarProduct H hH]
  congr 1
  funext u
  exact (mixedCubeProduct_commonStride q c (fun k => (u k none : ℤ)) d
    (fun j k => (u k (some j) : ℤ)) (fun _ t => f (jointIntegerPhysicalSite t (base, z)))).trans
    (physicalCubeSiteTest_self_joint q f _ _ base z).symm

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_native_partner_of_physical_cube_mixture (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
      {I : Type*} [Fintype I] (p : ℝ), 0 ≤ p → (n : ℝ) ≤ p →
      ∀ (f : (Fin n → ℤ) → ℂ) (c : I → ℂ)
        (twist : I → Finset (Fin (s + 1)) → (Fin n → ℤ) → ℂ),
      (∀ x ∈ integerBox N, ‖f x‖ ≤ 1) →
      (∀ i ω x, x ∈ integerBox N → ‖twist i ω x‖ ≤ 1) →
      (∑ i, ‖c i‖) ≤ Real.exp p →
      ∀ z : ℂ, Real.exp (-p) ≤ z.re →
      ‖z - ∑ i, c i * (𝔼 cube : SupportedCube (s + 1) (integerBox N : Set ((Fin n) → ℤ)),
        let u := (physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val
        ∏ ω, conjugationPower ω.card (f (physicalCubeVertexValue u ω)) *
          twist i ω (physicalCubeVertexValue u ω))‖ ≤ Real.exp (-p) / 2 →
      ∃ (i : I) (V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + 2) ^ C)
        (integerBox N) id (fun x => f x * twist i ∅ x)),
        V.test.normBound ≤ 1 ∧
        Real.exp (-((p + 2) ^ C)) ≤
          ‖𝔼 x ∈ integerBox N, f x * star (star (twist i ∅ x) * V.test.eval x)‖ := by
  obtain ⟨C, hC, hdetect⟩ := exists_native_partner_of_cube_mixture s hs
  refine ⟨C, hC, ?_⟩
  intro n N _ I _ p hp hn f c twist hf htwist hc z hz herr
  simp_rw [physical_twisted_cube_mean] at herr
  have ht : ∀ i ω x, x ∈ integerBox N →
      ‖conjugationPower (booleanWeight ω) (twist i (vertexFinsetEquiv (s + 1) ω) x)‖ ≤ 1 := by
    intro i ω x hx
    rw [conjugationPower_norm]
    exact htwist i _ x hx
  have h := hdetect N p hp hn f c
    (fun i ω x => conjugationPower (booleanWeight ω) (twist i (vertexFinsetEquiv (s + 1) ω) x))
    hf ht hc z hz herr (fun _ => false)
  have hweight : booleanWeight (fun _ : Fin (s + 1) => false) = 0 := by
    simp [booleanWeight]
  have hsite : vertexFinsetEquiv (s + 1) (fun _ => false) = ∅ := by
    ext i
    simp [vertexFinsetEquiv]
  rw [hweight, hsite] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MaskedCenteredCounting
noncomputable section
namespace OAI

universe u

section

namespace Erdos3

open scoped BigOperators

def maskedNormalized {X : Type*} (mu phi : X → ℝ) (x : X) : ℝ :=
  1 + phi x * (mu x - 1)

theorem maskedNormalized_bounds {X : Type*} (mu phi : X → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ x, 0 ≤ mu x ∧ mu x ≤ B) (hphi : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1) (x : X) :
    0 ≤ maskedNormalized mu phi x ∧ maskedNormalized mu phi x ≤ B := by
  have h1 := mul_nonneg (hphi x).1 (hmu x).1
  have h2 := mul_nonneg (hphi x).1 (sub_nonneg.mpr (hmu x).2)
  have h3 := mul_nonneg (sub_nonneg.mpr (hphi x).2) (sub_nonneg.mpr hB)
  dsimp [maskedNormalized]
  constructor <;> nlinarith [(hphi x).2]

theorem maskedNormalized_score_le {X : Type*} (mu phi : X → ℝ) {xi xi' : ℝ}
    (hxi : 0 ≤ xi) (hxi' : xi ≤ xi') (hphi : ∀ x, phi x ≤ 1) (x : X) :
    maskedNormalized mu phi x - (1 + xi') ≤ mu x * phi x - (1 + xi) * phi x := by
  have h := mul_le_mul_of_nonneg_left (hphi x) hxi
  dsimp [maskedNormalized]
  nlinarith

theorem maskedNormalized_mean {X : Type*} [Fintype X] [Nonempty X]
    (mu phi : X → ℝ) {xi error : ℝ} (hxi : 0 ≤ xi)
    (hmean : (𝔼 x, mu x) = 1) (hphi : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1)
    (hupper : (𝔼 x, (mu x - (1 + xi)) * phi x) ≤ error)
    (hlower : (𝔼 x, (mu x - (1 + xi)) * (1 - phi x)) ≤ error) :
    |(𝔼 x, maskedNormalized mu phi x) - 1| ≤ xi + error := by
  have hphimean : 0 ≤ (𝔼 x, phi x) ∧ (𝔼 x, phi x) ≤ 1 := by
    constructor
    · exact Finset.expect_nonneg (fun x _ => (hphi x).1)
    · exact (Finset.expect_le_expect (fun x _ => (hphi x).2)).trans_eq (Fintype.expect_const 1)
  have he (x : X) : maskedNormalized mu phi x = 1 + (mu x - (1 + xi)) * phi x + xi * phi x := by
    dsimp [maskedNormalized]
    ring
  have hcomp (x : X) : (mu x - (1 + xi)) * (1 - phi x) =
      mu x - (1 + xi) - (mu x - (1 + xi)) * phi x := by ring
  simp only [hcomp, Finset.expect_sub_distrib, Fintype.expect_const, hmean] at hlower
  simp only [he, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hxi hphimean.1,
    mul_le_mul_of_nonneg_left hphimean.2 hxi]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem CyclicNiltestUpperComparison.masked {degree N : ℕ} [NeZero N]
    {P R error xi xi' : ℝ} {mu phi : ZMod N → ℝ}
    (hcompare : CyclicNiltestUpperComparison.{u} degree N P error mu (fun _ => 1 + xi))
    (hphi : PositiveCyclicNiltest.{u} degree N R phi) (hR : 0 ≤ R)
    (hbudget : productNiltestBudget (raisedNiltestBudget R) ≤ P)
    (hxi : 0 ≤ xi) (hxi' : xi ≤ xi') :
    CyclicNiltestUpperComparison.{u} degree N R error
      (maskedNormalized mu phi) (fun _ => 1 + xi') := by
  have h : CyclicNiltestUpperComparison.{u} degree N R error
      (fun x => mu x * phi x) (fun x => (1 + xi) * phi x) :=
    hphi.mul_upperComparison (low := degree) (@hcompare) le_rfl hR hbudget
  intro L _ _ s dim _ _ _ _ D hs T hT hTc
  apply le_trans _ (h D hs T hT hTc)
  apply Finset.expect_le_expect
  intro x _
  exact mul_le_mul_of_nonneg_right
    (maskedNormalized_score_le mu phi hxi hxi' (fun y => (hphi.unit_interval y).2) x)
    (T.unit_interval_evalCyclic hT N (fun _ => x)).2.1

theorem CyclicNiltestUpperComparison.masked_mean {degree N : ℕ} [NeZero N]
    {P R error xi : ℝ} {mu phi : ZMod N → ℝ}
    (hcompare : CyclicNiltestUpperComparison.{u} degree N P error mu (fun _ => 1 + xi))
    (hphi : PositiveCyclicNiltest.{u} degree N R phi) (hRP : R + 1 ≤ P)
    (hxi : 0 ≤ xi) (hmean : (𝔼 x, mu x) = 1) :
    |(𝔼 x, maskedNormalized mu phi x) - 1| ≤ xi + error :=
  maskedNormalized_mean mu phi hxi hmean hphi.unit_interval
    (hcompare.test_positive hphi (by linarith))
    (hcompare.test_positive hphi.complement hRP)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positive_progression_counting (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {N : ℕ} [NeZero N] {p xi : ℝ}, 2 ≤ p → 0 < xi → xi ≤ xi0 →
      Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, |(𝔼 x, mu i x) - 1| ≤ 2 * xi) →
      (∀ i, CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (mu i) (fun _ => 1 + xi)) →
      ∀ T : Finset I, T.card ≤ s + 2 →
        |(𝔼 x, 𝔼 d, ∏ i ∈ T, mu i (x + slopes i * d)) - 1| ≤ tau := by
  let delta := tau / (18 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨C, hC, xi1, hxi1, hkernel⟩ := exists_progression_kernel_bound s
    (show 0 < delta / 16 by positivity)
  refine ⟨C, hC, min xi1 (delta / 2), lt_min hxi1 (by positivity), ?_⟩
  intro N _ p xi hp hxi hxib hodd hN I _ slopes mu hsep hmu hmean hcompare T hT
  have hxi1b : xi ≤ xi1 := hxib.trans (min_le_left _ _)
  have hxid : 2 * xi ≤ delta := by
    have h := hxib.trans (min_le_right xi1 (delta / 2))
    linarith
  let F : I → (ZMod N × ZMod N) → ℝ := fun i z => mu i (z.1 + slopes i * z.2)
  have hmeanF (i : I) : |(𝔼 z, F i z) - 1| ≤ delta := by
    dsimp only [F]
    rw [expect_prod_split, expect_single_slope]
    exact (hmean i).trans hxid
  have hkernelF (S : Finset I) (hS : S.card ≤ s) (i j : I)
      (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (b : ℝ) (hb : b = 1 ∨ b = 1 / 4) :
      countingKernelAverage b (fun z => ∏ k ∈ S, F k z) (F i) (F j) ≤ 1 + delta / 16 := by
    have hb0 : 0 ≤ b := by rcases hb with rfl | rfl <;> norm_num
    have hb1 : b ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
    have h := hkernel hp hxi hxi1b hodd hN slopes mu (slopes i) (slopes j) b (mu i) (mu j)
      hb0 hb1 hmu hcompare (hmu i) (@hcompare i) (hmu j) (@hcompare j) S hS
      (hsep j i (Ne.symm hij))
      (fun k hk => ⟨hsep i k (by rintro rfl; exact hi hk),
        hsep j k (by rintro rfl; exact hj hk)⟩)
      (fun k _ l _ hkl => hsep k l hkl)
    unfold countingKernelAverage
    rw [expect_prod_split]
    exact (le_abs_self _).trans (le_of_lt h)
  have h := finite_products_near_one_of_kernel_bound s hdelta F hmeanF hkernelF T hT
  dsimp only [F] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    (18 : ℝ) ^ T.card * delta ≤ (18 : ℝ) ^ (s + 2) * delta :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hT) (le_of_lt hdelta)
    _ = tau := by dsimp [delta]; field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_masked_positive_counting (s a : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) → (𝔼 x, mu x) = 1 →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) mu (fun _ => 1 + xi) →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (phi : I → ZMod N → ℝ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      (∀ i, PositiveCyclicNiltest.{0} s N ((p + 2) ^ a) (phi i)) →
      ∀ T : Finset I, T.card ≤ s + 2 →
        |(𝔼 x, 𝔼 d, ∏ i ∈ T, maskedNormalized mu (phi i) (x + slopes i * d)) - 1| ≤ tau := by
  obtain ⟨B, _, xi, hxi, hcount⟩ := exists_positive_progression_counting s htau
  obtain ⟨C, hC, hbudget⟩ := exists_masked_comparison_budget a B hxi
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ p hp hodd hN mu hmu hmean hcompare I _ slopes phi hsep hphi T hT
  obtain ⟨haR, hBR, hRP, hproduct, herror⟩ := hbudget p hp
  let R := (p + 2) ^ (max a B)
  have hR : 0 ≤ R := pow_nonneg (by linarith) _
  have hBP : (p + 2) ^ B ≤ (p + 2) ^ C := by linarith
  have hphiR (i : I) : PositiveCyclicNiltest.{0} s N R (phi i) :=
    (hphi i).mono le_rfl haR
  apply hcount (N := N) (p := p) (xi := xi) hp hxi le_rfl hodd
    ((Real.exp_le_exp.mpr hBP).trans hN) slopes (fun i => maskedNormalized mu (phi i)) hsep
    (fun i x => maskedNormalized_bounds mu (phi i) (Real.one_le_exp (by linarith))
      hmu (hphiR i).unit_interval x) ?_ ?_ T hT
  · intro i
    have h := CyclicNiltestUpperComparison.masked_mean hcompare (hphiR i) hRP hxi.le hmean
    exact h.trans (by linarith)
  · intro i
    exact CyclicNiltestUpperComparison.mono_budget
      (CyclicNiltestUpperComparison.masked hcompare (hphiR i) hR hproduct hxi.le le_rfl)
      hBR (Real.exp_le_exp.mpr (neg_le_neg hBP))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem consecutive_slopes_unit {N k : ℕ}
    (hunit : ∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod N))
    (i j : Fin k) (hij : i ≠ j) : IsUnit ((i.val : ZMod N) - (j.val : ZMod N)) := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hij' with hlt | hgt
  · have h := (hunit (j.val - i.val) (by omega) (by omega)).neg
    simpa only [Nat.cast_sub (Nat.le_of_lt hlt), neg_sub] using h
  · simpa only [Nat.cast_sub (Nat.le_of_lt hgt)] using
      hunit (i.val - j.val) (by omega) (by omega)

theorem exists_positive_counting (k : ℕ) (hk : 3 ≤ k) {tau : ℝ} (htau : 0 < tau) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi0 : ℝ, 0 < xi0 ∧
    ∀ {N : ℕ} [NeZero N] {p xi : ℝ}, 2 ≤ p → 0 < xi → xi ≤ xi0 →
      (∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod N)) →
      Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : Fin k → ZMod N → ℝ,
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, |(𝔼 x, mu i x) - 1| ≤ 2 * xi) →
      (∀ i, CyclicNiltestUpperComparison.{0} (k - 2) N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (mu i) (fun _ => 1 + xi)) →
      ∀ (c : ZMod N) (T : Finset (Fin k)),
        |(𝔼 x, 𝔼 d, ∏ i ∈ T, mu i (x + ((i.val : ZMod N) + c) * d)) - 1| ≤ tau := by
  obtain ⟨C, hC, xi0, hxi0, hcount⟩ := exists_positive_progression_counting (k - 2) htau
  refine ⟨C, hC, xi0, hxi0, ?_⟩
  intro N _ p xi hp hxi hxib hunit hN mu hmu hmean hcompare c T
  have hodd : Odd N := Nat.coprime_two_left.mp
    ((ZMod.isUnit_iff_coprime 2 N).mp (hunit 2 (by omega) (by omega)))
  have hcard : T.card ≤ k - 2 + 2 := by
    have h := Finset.card_le_univ T
    simp only [Fintype.card_fin] at h
    omega
  have hsep : ∀ i j : Fin k, i ≠ j →
      IsUnit (((i.val : ZMod N) + c) - ((j.val : ZMod N) + c)) := by
    intro i j hij
    simpa only [add_sub_add_right_eq_sub] using consecutive_slopes_unit hunit i j hij
  exact hcount (N := N) (p := p) (xi := xi) hp hxi hxib hodd hN
    (I := Fin k) (fun (i : Fin k) => (i.val : ZMod N) + c) mu
    hsep hmu hmean hcompare T hcard

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_masked_centered_counting (s a : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) → (𝔼 x, mu x) = 1 →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) mu (fun _ => 1 + xi) →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (phi : I → ZMod N → ℝ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      (∀ i, PositiveCyclicNiltest.{0} s N ((p + 2) ^ a) (phi i)) →
      ∀ T : Finset I, T.Nonempty → T.card ≤ s + 2 →
        |𝔼 x, 𝔼 d, ∏ i ∈ T, phi i (x + slopes i * d) * (mu (x + slopes i * d) - 1)| ≤
          epsilon := by
  let tau := epsilon / (2 : ℝ) ^ (s + 2)
  have htau : 0 < tau := by dsimp [tau]; positivity
  obtain ⟨C, hC, xi, hxi, hcount⟩ := exists_masked_positive_counting s a htau
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ p hp hodd hN mu hmu hmean hcompare I _ slopes phi hsep hphi T hT hcard
  let F : I → (ZMod N × ZMod N) → ℝ :=
    fun i z => maskedNormalized mu (phi i) (z.1 + slopes i * z.2)
  have hsub (U : Finset I) (hU : U ⊆ T) : |(𝔼 z, ∏ i ∈ U, F i z) - 1| ≤ tau := by
    dsimp only [F]
    rw [expect_prod_split]
    exact hcount hp hodd hN mu hmu hmean hcompare slopes phi hsep hphi U
      ((Finset.card_le_card hU).trans hcard)
  have h := centered_product_mean_abs_le T hT F hsub
  have heq (i : I) (z : ZMod N × ZMod N) :
      F i z - 1 = phi i (z.1 + slopes i * z.2) * (mu (z.1 + slopes i * z.2) - 1) := by
    dsimp [F, maskedNormalized]
    ring
  simp only [heq] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    (2 : ℝ) ^ T.card * tau ≤ (2 : ℝ) ^ (s + 2) * tau :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) htau.le
    _ = epsilon := by dsimp [tau]; field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PreparedModularGeneralCenteredLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

namespace FiniteProbabilityWeights

theorem reweightPositive_weight_measurable {X C : Type*} [Fintype X]
    [MeasurableSpace C] (p : FiniteProbabilityWeights X)
    (D : C → X → ℝ) (hDm : ∀ x, Measurable (fun c => D c x))
    (hD0 : ∀ c x, 0 ≤ D c x) (hD : ∀ c, 0 < p.mean (D c)) (x : X) :
    Measurable (fun c => (p.reweightPositive (D c) (hD0 c) (hD c)).weight x) := by
  simp only [reweightPositive_weight]
  exact ((hDm x).const_mul (p.weight x)).div (p.mean_measurable D hDm)

end FiniteProbabilityWeights

section Joint

variable {C B K I : Type*} [MeasurableSpace C] [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)

include hA hW hZ in

theorem selectedJointDensityMass_measurable
    (D : C → B → (K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z)) :
    Measurable (fun c => selectedJointDensityMass A modulus T W (D c)) := by
  have h := (selectedJointReference A hA modulus T W hW hZ).mean_measurable
    (fun c z => D c z.1.val z.2.val) (fun z => hDm z.1.val z.2.val)
  simpa only [selectedJointReference_densityMass] using h

theorem selectedJointFiniteLaw_weight_measurable
    (D : C → B → (K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus T W (D c))
    (z : A × rectangularWeightIndices 0 W 1) :
    Measurable (fun c =>
      (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).weight z) := by
  simp only [selectedJointFiniteLaw_weight]
  exact ((hDm z.1.val z.2.val).const_mul _).div
    (selectedJointDensityMass_measurable A hA modulus T W hW hZ D hDm)

theorem selectedJointFiniteLaw_realTest_measurable
    (D : C → B → (K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus T W (D c))
    (f : B → (K × I → ℤ) → ℝ) :
    Measurable (fun c =>
      (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).mean
        (fun z => f z.1.val z.2.val)) :=
  Finset.measurable_sum _ (fun z _ =>
    (selectedJointFiniteLaw_weight_measurable A hA modulus T W hW hZ D hDm hD0 hD z).mul_const _)

theorem selectedJointFiniteLaw_realTest_integrable
    (μ : Measure C) [IsFiniteMeasure μ]
    (D : C → B → (K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus T W (D c))
    (f : B → (K × I → ℤ) → ℝ) (hf : ∀ a z, |f a z| ≤ 1) :
    Integrable (fun c =>
      (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).mean
        (fun z => f z.1.val z.2.val)) μ := by
  apply Integrable.of_bound
    (selectedJointFiniteLaw_realTest_measurable A hA modulus T W hW hZ D hDm hD0 hD f).aestronglyMeasurable 1
  apply ae_of_all
  intro c
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ((selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).mean_mem_Icc
    (fun z => f z.1.val z.2.val) (fun z => abs_le.mp (hf z.1.val z.2.val)))

end Joint

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

omit [Fintype X] in

theorem jointSelectedPhysicalDensity_measurable_center
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (a : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    Measurable (fun center =>
      jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center a z) :=
  (translatedSelectedPhysicalDensity_measurable_center B U b hb o R σ hR hσ L₀
    (fun j => translate (fun i => (a i : ℝ)) (p j))
    (fun j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j)) z).comp
      (coefficientConstantCenter_continuous U).measurable

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

noncomputable def allocatedJointBaseDensity (base : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) : ℝ :=
  allocatedCoefficientDensity B U b hb o hR hσ S (affineSampleCoefficientTorus U
    (fun j => translate (fun t => (base t : ℝ)) (poly j))
    (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (poly j) (hmem j))
    (fun k t => (z (k, t) : ℝ)))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype X] in
theorem allocatedJointBaseDensity_nonneg (base : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    0 ≤ allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem base z :=
  canonicalCoefficientDensity_nonneg U b hb o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerPMFs B U b hR hσ S)
    (allocatedLayerWidths_pos B U b hR hσ S) _

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

noncomputable def allocatedOriginalJointLaw :
    FiniteProbabilityWeights
      (PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) ×
        (bases × rectangularWeightIndices 0 widths 1)) :=
  selectedJointTupleLaw bases hbases stride cells widths hwidths hmass baseDensity
    (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X poly hmem) htotal whole

omit [DecidableEq G] in
theorem allocatedOriginalJointLaw_source (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) :
    (allocatedOriginalJointLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells hmass
      bases hbases htotal).complexMean
        (fun z => test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z.1)
          (allocatedPhysicalCubeDirections B U b S x z.1) z.2.1.val z.2.2.val)) =
      𝔼 base ∈ bases, allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
        base cells hmass test (selectedJointDensityMass bases stride cells widths baseDensity) poly hmem := by
  exact selectedJointTupleLaw_complexMean bases hbases stride cells widths hwidths hmass baseDensity
    (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X poly hmem) htotal whole
    (fun y base z => test (physicalCubeRootDifferences
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U b S x y) base z))

include hbases htotal in
omit [DecidableEq G] in
theorem allocatedOriginalSource_base_average_bound (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖𝔼 base ∈ bases, allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
      base cells hmass test (selectedJointDensityMass bases stride cells widths baseDensity) poly hmem‖ ≤ 1 := by
  rw [← allocatedOriginalJointLaw_source B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
    hmass bases hbases htotal x test]
  let law := allocatedOriginalJointLaw (dim := dim) B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
    stride cells hmass bases hbases htotal
  apply (law.norm_complexMean_le_mean_norm _).trans
  exact (law.mean_mono (fun z => htest _)).trans_eq (law.mean_const 1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

noncomputable def allocatedOriginalPathLaw :
    FiniteProbabilityWeights (bases × rectangularWeightIndices 0 widths 1) :=
  selectedJointFiniteLaw bases hbases stride cells widths hwidths hmass baseDensity
    (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X poly hmem) htotal

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin dim) S.value S.positive)

theorem allocatedOriginalPathLaw_cube_source
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) :
    (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
      hmass bases hbases htotal).complexMean (fun z =>
        𝔼 cube : SupportedCube dim (integerBox sides : Set (LayerSamplerVariables G I n B → ℤ)),
          test (physicalCubeRootDifferences cube.val.2 cube.val.1 z.1.val z.2.val)) =
      (kernelLaw).complexMean (fun x =>
        𝔼 base ∈ bases, allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
          base cells hmass test (selectedJointDensityMass bases stride cells widths baseDensity) poly hmem) := by
  let law := allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
    stride cells hmass bases hbases htotal
  let value := fun (z : bases × rectangularWeightIndices 0 widths 1)
      (x : G → IntegerScalarCubeBox (Fin dim) S.value)
      (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)) =>
    test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val)
  calc
    _ = law.complexMean (fun z => (kernelLaw).complexMean (fun x => (whole).complexMean (value z x))) := by
      apply congrArg law.complexMean
      funext z
      refine (integerBox_cube_mean_split S.value S.positive
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S) dim
        (fun cube => test (physicalCubeRootDifferences cube.2 cube.1 z.1.val z.2.val))).trans ?_
      apply congrArg (kernelLaw).complexMean
      funext x
      apply congrArg (whole).complexMean
      funext y
      have hroot : allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y =
          Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) := by
        funext k
        exact zero_add _
      dsimp only [value]
      rw [hroot]
      rfl
    _ = (kernelLaw).complexMean (fun x => law.complexMean (fun z => (whole).complexMean (value z x))) :=
      FiniteProbabilityWeights.complexMean_commute law (kernelLaw) _
    _ = (kernelLaw).complexMean (fun x => (whole).complexMean (fun y => law.complexMean (fun z => value z x y))) := by
      apply congrArg (kernelLaw).complexMean
      funext x
      exact FiniteProbabilityWeights.complexMean_commute law (whole) _
    _ = _ := by
      apply congrArg (kernelLaw).complexMean
      funext x
      have h := allocatedOriginalJointLaw_source B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
        stride cells hmass bases hbases htotal x test
      simpa only [allocatedOriginalJointLaw, selectedJointTupleLaw,
        FiniteProbabilityWeights.complexMean_prod, law, allocatedOriginalPathLaw, value] using h

theorem allocatedOriginalPathLaw_self_cube_source (f : (X → ℤ) → ℂ) :
    (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
      hmass bases hbases htotal).complexMean (fun z =>
        normalizedSupportedCubeSum dim (integerBox sides)
          (fun _ t => f (jointIntegerPhysicalSite t (z.1.val, z.2.val)))) =
      (kernelLaw).complexMean (fun x =>
        𝔼 base ∈ bases, allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
          base cells hmass (physicalCubeSiteTest (integerSelfSiteTest dim f))
          (selectedJointDensityMass bases stride cells widths baseDensity) poly hmem) := by
  calc
    _ = (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
        hmass bases hbases htotal).complexMean (fun z =>
        𝔼 cube : SupportedCube dim (integerBox sides : Set (LayerSamplerVariables G I n B → ℤ)),
          physicalCubeSiteTest (integerSelfSiteTest dim f)
            (physicalCubeRootDifferences cube.val.2 cube.val.1 z.1.val z.2.val)) := by
      congr 1
      funext z
      exact normalizedSupportedCubeSum_joint dim (integerBox sides) f z.1.val z.2.val
    _ = _ := allocatedOriginalPathLaw_cube_source B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
      stride cells hmass bases hbases htotal (physicalCubeSiteTest (integerSelfSiteTest dim f))

theorem allocatedOriginalPathLaw_finite_self_cube_source
    {T : Type*} [Nonempty T] (e : T → LayerSamplerVariables G I n B → ℤ)
    (he : Function.Injective e)
    (hcover : ∀ t ∈ integerBox sides, ∃ u, e u = t) (f : (X → ℤ) → ℂ) :
    (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
      hmass bases hbases htotal).complexMean (fun z =>
        normalizedSupportedCubeSum dim (integerBox sides)
          (fun _ t => finiteSiteExtension e
            (fun u => f (jointIntegerPhysicalSite (e u) (z.1.val, z.2.val))) t)) =
      (kernelLaw).complexMean (fun x =>
        𝔼 base ∈ bases, allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
          base cells hmass (physicalCubeSiteTest (integerSelfSiteTest dim f))
          (selectedJointDensityMass bases stride cells widths baseDensity) poly hmem) := by
  calc
    _ = (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
        hmass bases hbases htotal).complexMean (fun z =>
        normalizedSupportedCubeSum dim (integerBox sides)
          (fun _ t => f (jointIntegerPhysicalSite t (z.1.val, z.2.val)))) := by
      apply congrArg (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
        N hN hW hτ hξ stride cells hmass bases hbases htotal).complexMean
      funext z
      exact normalizedSupportedCubeSum_finiteSiteExtension dim (integerBox sides) e he hcover
        (fun t => f (jointIntegerPhysicalSite t (z.1.val, z.2.val)))
    _ = _ := allocatedOriginalPathLaw_self_cube_source B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases hbases htotal f

noncomputable def allocatedSlicedCubeSource
    (H : LayerSamplerVariables G I n B → ℕ) (hH : ∀ k, 0 < H k)
    (c : LayerSamplerVariables G I n B → ℤ) (step : ℕ) (f : (X → ℤ) → ℂ) : ℂ :=
  (FiniteProbabilityWeights.pi (fun k => integerScalarCubeWeights (Fin dim) (H k) (hH k))).complexMean
    (fun cube =>
      (𝔼 base ∈ bases, ∑' z,
        ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
          (physicalCubeSiteTest (integerSelfSiteTest dim f)
            (physicalCubeRootDifferences
              (commonStridePoint c step (fun k => (cube k none : ℤ)))
              (fun j k => (step : ℤ) * (cube k (some j) : ℤ)) base z) *
            (baseDensity base z : ℂ))) / (selectedJointDensityMass bases stride cells widths baseDensity : ℂ))

theorem allocatedOriginalPathLaw_sliced_cube_source
    (H : LayerSamplerVariables G I n B → ℕ) (hH : ∀ k, 0 < H k)
    (c : LayerSamplerVariables G I n B → ℤ) (step : ℕ) (f : (X → ℤ) → ℂ) :
    (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
      hmass bases hbases htotal).complexMean (fun z =>
        normalizedSupportedCubeSum dim (integerBox H)
          (fun _ t => f (jointIntegerPhysicalSite (commonStridePoint c step t) (z.1.val, z.2.val)))) =
      allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells hmass
        bases H hH c step f := by
  let law := allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
    stride cells hmass bases hbases htotal
  let cubeLaw := FiniteProbabilityWeights.pi
    (fun k => integerScalarCubeWeights (Fin dim) (H k) (hH k))
  let value := fun (cube : ∀ k, IntegerScalarCubeBox (Fin dim) (H k)) (base : X → ℤ)
      (z : Option (LayerSamplerVariables G I n B) × X → ℤ) =>
    physicalCubeSiteTest (integerSelfSiteTest dim f)
      (physicalCubeRootDifferences (commonStridePoint c step (fun k => (cube k none : ℤ)))
        (fun j k => (step : ℤ) * (cube k (some j) : ℤ)) base z)
  calc
    _ = law.complexMean (fun z => cubeLaw.complexMean (fun cube => value cube z.1.val z.2.val)) := by
      apply congrArg law.complexMean
      funext z
      exact commonStride_normalized_cube_source dim H hH c step f z.1.val z.2.val
    _ = cubeLaw.complexMean (fun cube => law.complexMean (fun z => value cube z.1.val z.2.val)) :=
      FiniteProbabilityWeights.complexMean_commute law cubeLaw _
    _ = _ := by
      apply congrArg cubeLaw.complexMean
      funext cube
      exact selectedJointFiniteLaw_weighted_expectation bases hbases stride cells widths hwidths hmass
        baseDensity (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X poly hmem) htotal (value cube)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j) (c : ∀ j, U j)

omit [DecidableEq G] [Fintype X] [∀ index, DecidableEq (I index)]
  [∀ axis, DecidableEq (B axis)] in
theorem allocatedJointBaseDensity_subtractConstant_affine (a : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedJointBaseDensity B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)) a z =
      allocatedAffineDensity B U b hb o hR hσ S poly hmem c
        (fun k i => (jointIntegerFrame (a, z) k i : ℝ)) := by
  unfold allocatedJointBaseDensity
  rw [affineSampleCoefficientTorus_joint_frame U
    (fun j => subtractConstant (c j).val (poly j))
    (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)) a z,
    affineSampleCoefficientTorus_subtractConstant U poly hmem c]
  rfl

omit [DecidableEq G] [Fintype X] [∀ index, DecidableEq (I index)]
  [∀ axis, DecidableEq (B axis)] in
theorem allocatedJointBaseDensity_subtractConstant_selected (L₀ : ℕ)
    (hS : S = selectedLayerSamplerScale B U b R σ hR hσ L₀)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1)))) :
    allocatedJointBaseDensity B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)) =
      jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center := by
  funext a z
  exact allocatedJointDensity_subtractConstant B U b hb o R σ hR hσ L₀
    S hS poly hmem center c hc a z

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (N : X → ℕ) (hN : ∀ i, 0 < N i)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X
    (fun j => subtractConstant (c j).val (poly j))
    (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))))

omit [DecidableEq G] [∀ index, DecidableEq (I index)]
  [∀ axis, DecidableEq (B axis)] in
theorem allocatedOriginalPathLaw_positive_affine
    (z : bases × rectangularWeightIndices 0 widths 1)
    (hz : 0 < (allocatedOriginalPathLaw B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))
      N hN hW hτ hξ stride cells hmass bases hbases htotal).weight z) :
    allocatedAffineDensity B U b hb o hR hσ S poly hmem c
      (fun k i => (jointIntegerFrame (z.1.val, z.2.val) k i : ℝ)) ≠ 0 := by
  have h := (selectedJointFiniteLaw_support bases hbases stride cells widths
    (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
    (allocatedJointBaseDensity B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)))
    (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))) htotal z hz).2
  rw [allocatedJointBaseDensity_subtractConstant_affine B U b hb o hR hσ S poly hmem c] at h
  exact h.ne'

omit [DecidableEq G] [∀ index, DecidableEq (I index)]
  [∀ axis, DecidableEq (B axis)] in
theorem allocatedOriginalPathLaw_subtractConstant_eq_selected (L₀ : ℕ)
    (hS : S = selectedLayerSamplerScale B U b R σ hR hσ L₀)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (hselected : 0 < selectedJointDensityMass bases stride cells widths
      (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center)) :
    allocatedOriginalPathLaw B U b hb o hR hσ S X (fun j => subtractConstant (c j).val (poly j)) (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))
      N hN hW hτ hξ stride cells hmass bases hbases htotal =
      selectedJointFiniteLaw bases hbases stride cells widths
        (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
        (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center)
        (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ poly hmem center) hselected := by
  unfold allocatedOriginalPathLaw
  simp only [allocatedJointBaseDensity_subtractConstant_selected B U b hb o hR hσ S poly hmem c L₀ hS center hc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

noncomputable def allocatedCenteredJointDensity
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) : ℝ :=
  allocatedCoefficientDensity B U b hb o hR hσ S
    (coefficientConstantCenter U center +
      affineSampleCoefficientTorus U poly hmem
        (fun k i => (jointIntegerFrame (a, z) k i : ℝ)))

omit [Fintype X] in
theorem allocatedCenteredJointDensity_eq_affine
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z =
      allocatedAffineDensity B U b hb o hR hσ S poly hmem c
        (fun k i => (jointIntegerFrame (a, z) k i : ℝ)) := by
  unfold allocatedCenteredJointDensity allocatedAffineDensity
  rw [centeredAffineCoefficientTorus_eq_subtractive, ← hc]

omit [Fintype X] in
theorem allocatedJointBaseDensity_subtractConstant_centered
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1)))) :
    allocatedJointBaseDensity B U b hb o hR hσ S X
      (fun j => subtractConstant (c j).val (poly j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)) =
    allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center := by
  funext a z
  rw [allocatedJointBaseDensity_subtractConstant_affine,
    allocatedCenteredJointDensity_eq_affine B U b hb o hR hσ S poly hmem center c hc]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [Fintype X] in
theorem allocatedCenteredJointDensity_nonneg
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    0 ≤ allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z :=
  canonicalCoefficientDensity_nonneg U b hb o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerPMFs B U b hR hσ S)
    (allocatedLayerWidths_pos B U b hR hσ S) _

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

omit [Fintype X] [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCenteredJointDensity_measurable_center
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    Measurable (fun center =>
      allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z) :=
  (canonicalCoefficientDensity_measurable U b hb o
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S)).comp
      ((coefficientConstantCenter_continuous U).measurable.add measurable_const)

variable (N : X → ℕ) (hN : ∀ i, 0 < N i)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)

omit [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
theorem allocatedOriginalPathLaw_subtractConstant_eq_centered
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (htotal : 0 < selectedJointDensityMass bases stride cells widths
      (allocatedJointBaseDensity B U b hb o hR hσ S X
        (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))))
    (hcenter : 0 < selectedJointDensityMass bases stride cells widths
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center)) :
    allocatedOriginalPathLaw B U b hb o hR hσ S X
      (fun j => subtractConstant (c j).val (poly j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))
      N hN hW hτ hξ stride cells hmass bases hbases htotal =
    selectedJointFiniteLaw bases hbases stride cells widths
      (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center) hcenter := by
  unfold allocatedOriginalPathLaw
  simp only [allocatedJointBaseDensity_subtractConstant_centered B U b hb o hR hσ S poly hmem center c hc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)

variable {X : Type*}
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
variable (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ)

include hC hV hσ1 hCinv hchart hsmall in

theorem allocatedCenteredJointDensity_cap :
    allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z ≤
      (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) := by
  exact (allocatedCoefficientDensity_bounds B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall _).2

include hC hV hσ1 hCinv hchart hsmall in

theorem allocatedCenteredJointDensity_fixedScale_le_exp
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hSP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    : allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z ≤
      Real.exp (allocatedFourierLogBudget m P) := by
  exact allocatedCoefficientDensity_fixedScale_le_exp B U b hb o hR hσ S C V
    hC hV hσ1 Cinv hCinv hchart hsmall hP hm hK hRP hσP hcount hI hn hJ
    hAP hSP hCP hVP _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem allocatedFixedScale_center_mixture_compare
    {m : ℕ} {X G : Type*} [Fintype X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hσ1 : ∀ j, σ j ≤ 1) (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z)
    (base : X → ℤ) (root : LayerSamplerVariables G I n B → ℤ)
    (hlocal : ∀ center, 0 < selectedResidueDensityMass stride T W
      (allocatedCenteredJointDensity B U b hb o hR hσ S p hm center base))
    {P : ℝ}
    (hclose : ∀ center, |selectedResidueDensityMass stride T W
      (allocatedCenteredJointDensity B U b hb o hR hσ S p hm center base) - 1| ≤
        3 * positiveProjectionAccuracy P)
    (hcomparison : ∀ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
      (φ : (X → ℝ) → ℂ), (∀ v, ‖φ v‖ ≤ 1) →
      let sample := fun z => affineSampleCoefficientTorus U p hm
        (fun k i => (jointIntegerFrame (base,z) k i : ℝ))
      let D₀ := allocatedCoefficientDensity B U b hb o hR hσ S
      let fiber := fun z => coefficientFiberAverage U μ root
        (fun x => D₀ (coefficientConstantCenter U center + x))
        (coefficientEvaluationTorus U root (sample z))
      ‖(∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
        (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) *
          (allocatedCenteredJointDensity B U b hb o hR hσ S p hm center base z : ℂ))) -
        (∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤
        3 * positiveProjectionAccuracy P) :
    ∀ ψ : (X → ℝ) → ℂ, (∀ v, ‖ψ v‖ ≤ 1) →
      ‖(∫ center, ∑' z, ((selectedResidueDensityPMF stride T W hW hZ
          (allocatedCenteredJointDensity B U b hb o hR hσ S p hm center base)
          (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S p hm center base)
          (hlocal center) z).toReal : ℂ) * ψ (physicalAffineSite root z) ∂μ) -
        ∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          ψ (physicalAffineSite root z)‖ ≤ 6 * positiveProjectionAccuracy P := by
  intro ψ hψ
  let D₀ := allocatedCoefficientDensity B U b hb o hR hσ S
  have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ S
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hcap := allocatedCoefficientDensity_bounds B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall
  have hbound (x) : ‖D₀ x‖ ≤
      (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hcap x).1]
    exact (hcap x).2
  let D := fun center => allocatedCenteredJointDensity B U b hb o hR hσ S p hm center base
  let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
    affineSampleCoefficientTorus U p hm
    (fun k i => (jointIntegerFrame (base,z) k i : ℝ))
  let F := fun center z => coefficientFiberAverage U μ root
    (fun x => D₀ (coefficientConstantCenter U center + x))
    (coefficientEvaluationTorus U root (sample z))
  apply selectedResidue_center_mixture_compare μ stride T W hW hZ D
    (fun z => allocatedCenteredJointDensity_measurable_center B U b hb o hR hσ S p hm base z)
    (fun center => allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S p hm center base)
    hlocal F
    (fun z => coefficientMixedFiber_integrable U μ D₀ hspec.1 hbound root _)
    (fun z => (coefficientMixedFiber_average U μ D₀ hspec.1 hbound root _).trans hspec.2.2.2.1)
    (fun z => ψ (physicalAffineSite root z)) (fun _ => hψ _)
  intro center
  have hraw := hcomparison center (fun v => ψ (v - (fun i => (base i : ℝ))))
    (fun _ => hψ _)
  dsimp only at hraw
  simp only [add_sub_cancel_left] at hraw
  have herr := selectedResidueDensityPMF_error_of_bounded_test stride T W hW hZ (D center)
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S p hm center base)
    (hlocal center) (fun z => ψ (physicalAffineSite root z)) (fun _ => hψ _) hraw (hclose center)
  exact herr.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

omit [Fintype X] [∀ j, Fintype (J j)] in
theorem preparedModularGeneralCentered_degree
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) (c : ∀ j, U j) :
    ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (subtractConstant (c j).val (poly j)) :=
  fun j => (hp j).subtractConstant (c j).val

omit [Fintype X] in
theorem preparedModularGeneralCentered_rank (T : X → ℝ) (rank : ℝ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) T rank (U j) (poly j)) (c : ∀ j, U j) :
    ∀ j, HasLayerSamplingRank (j.val + 1) T rank (U j)
      (subtractConstant (c j).val (poly j)) :=
  fun j => (hasLayerSamplingRank_subtractConstant_iff (Nat.succ_pos j.val)
    T rank (U j) (c j).val (poly j)).mpr (hrank j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (N : X → ℕ) (hN : ∀ i, 0 < N i)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)

omit [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
theorem preparedModularGeneralCenteredLaw
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (hcenter : 0 < selectedJointDensityMass bases stride cells widths
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center)) :
    ∃ htotal : 0 < selectedJointDensityMass bases stride cells widths
      (allocatedJointBaseDensity B U b hb o hR hσ S X
        (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))),
      allocatedOriginalPathLaw B U b hb o hR hσ S X
        (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))
        N hN hW hτ hξ stride cells hmass bases hbases htotal =
      selectedJointFiniteLaw bases hbases stride cells widths
        (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
        (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center)
        (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center) hcenter := by
  have htotal : 0 < selectedJointDensityMass bases stride cells widths
      (allocatedJointBaseDensity B U b hb o hR hσ S X
        (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j))) := by
    rw [allocatedJointBaseDensity_subtractConstant_centered B U b hb o hR hσ S poly hmem center c hc]
    exact hcenter
  exact ⟨htotal, allocatedOriginalPathLaw_subtractConstant_eq_centered B U b hb o hR hσ S
    poly hmem N hN hW hτ hξ stride cells hmass bases hbases center c hc htotal hcenter⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ConfigurationCharacters
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def twoSlopeAddHom {R : Type*} [CommRing R] (a b : R) : (R × R) →+ (R × R) where
  toFun z := (z.1 + a * z.2, z.1 + b * z.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem exists_two_slope_characters {R : Type*} [CommRing R]
    (a b : R) (hab : IsUnit (b - a)) (Psi : AddChar (R × R) ℂ) :
    ∃ chi rho : AddChar R ℂ, ∀ x d, Psi (x, d) = chi (x + a * d) * rho (x + b * d) := by
  let e : (R × R) ≃+ (R × R) := AddEquiv.ofBijective (twoSlopeAddHom a b)
    (twoSlopeMap_bijective a b hab)
  let L : R →+ (R × R) := { toFun := fun x => (x, 0), map_zero' := rfl, map_add' := by intros; simp }
  let M : R →+ (R × R) := { toFun := fun y => (0, y), map_zero' := rfl, map_add' := by intros; simp }
  refine ⟨Psi.compAddMonoidHom (e.symm.toAddMonoidHom.comp L),
    Psi.compAddMonoidHom (e.symm.toAddMonoidHom.comp M), ?_⟩
  intro x d
  change Psi (x, d) = Psi (e.symm (x + a * d, 0)) * Psi (e.symm (0, x + b * d))
  have hpair : (x + a * d, 0) + (0, x + b * d) = e (x, d) := by
    change (x + a * d, 0) + (0, x + b * d) = (x + a * d, x + b * d)
    simp
  rw [← AddChar.map_add_eq_mul, ← map_add, hpair, e.symm_apply_apply]

theorem exists_single_slope_characters {R : Type*} [CommRing R]
    (a : R) (Psi : AddChar (R × R) ℂ) :
    ∃ chi rho : AddChar R ℂ, ∀ u d, Psi (u - a * d, d) = chi u * rho d := by
  let L : R →+ (R × R) := { toFun := fun u => (u, 0), map_zero' := rfl, map_add' := by intros; simp }
  let M : R →+ (R × R) := {
    toFun := fun d => (-a * d, d)
    map_zero' := by simp
    map_add' := by intro x y; ext <;> simp [mul_add] }
  refine ⟨Psi.compAddMonoidHom L, Psi.compAddMonoidHom M, ?_⟩
  intro u d
  change Psi (u - a * d, d) = Psi (u, 0) * Psi (-a * d, d)
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ext <;> simp [sub_eq_add_neg]

theorem complex_expect_pivot_change {R : Type*} [Ring R] [Fintype R]
    (a : R) (F : R → R → ℂ) :
    (𝔼 x, 𝔼 d, F x d) = 𝔼 u, 𝔼 d, F (u - a * d) d := by
  rw [Finset.expect_comm, Finset.expect_comm (Finset.univ : Finset R) (Finset.univ : Finset R)
    (fun u d => F (u - a * d) d)]
  apply Finset.expect_congr rfl
  intro d _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (-(a * d)))
  intro u
  change F (u - a * d) d = F (u + -(a * d)) d
  rw [sub_eq_add_neg]

theorem complex_expect_single_slope {R : Type*} [Ring R] [Fintype R]
    (a : R) (f : R → ℂ) : (𝔼 x, 𝔼 d, f (x + a * d)) = 𝔼 u, f u := by
  rw [complex_expect_pivot_change a]
  simp only [sub_add_cancel, Fintype.expect_const]

theorem exists_single_slope_character_bound {R : Type*} [CommRing R] [Fintype R]
    (a : R) (Psi : AddChar (R × R) ℂ) (f : R → ℂ) :
    ∃ chi : AddChar R ℂ,
      ‖𝔼 x, 𝔼 d, Psi (x, d) * f (x + a * d)‖ ≤ ‖𝔼 u, chi u * f u‖ := by
  obtain ⟨chi, rho, hfactor⟩ := exists_single_slope_characters a Psi
  refine ⟨chi, ?_⟩
  rw [complex_expect_pivot_change a]
  simp only [sub_add_cancel, hfactor]
  have he : (𝔼 u, 𝔼 d, chi u * rho d * f u) =
      (𝔼 u, chi u * f u) * (𝔼 d, rho d) := by
    have hpoint (u d : R) : chi u * rho d * f u = (chi u * f u) * rho d := by ring
    simp only [hpoint, ← Finset.mul_expect, ← Finset.expect_mul]
  rw [he, norm_mul]
  have hrho : ‖𝔼 d, rho d‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    simp only [AddChar.norm_apply, Fintype.expect_const]
    exact le_rfl
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hrho (norm_nonneg _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CharacterCenteredCounting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct NNReal

theorem positiveCyclicNiltest_characterMask {N degree : ℕ} [NeZero N]
    (hdegree : 1 ≤ degree) (chi : AddChar (ZMod N) ℂ) (t : Bool × Bool) :
    PositiveCyclicNiltest.{0} degree N 13 (fun x => complexPositiveMask t (chi x)) := by
  obtain ⟨T, hTnorm, hTc, hTeval⟩ := exists_cyclic_character_niltest chi
  have hbound (z) := complexPositiveMask_bounds t ((T.norm_le z).trans (by exact_mod_cast hTnorm))
  let S : (RationalTorus.nilmanifold 1).Niltest (fun _ : Unit => 1) := {
    orbit := T.orbit
    observable := fun z => (complexPositiveMask t (T.observable z) : ℂ)
    normBound := 1
    lipBound := T.lipBound
    norm_le := fun z => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound z).1, NNReal.coe_one] using (hbound z).2
    lipschitz := by
      let := (RationalTorus.nilmanifold 1).metricSpace
      simpa only [one_mul, Function.comp_def] using
        Complex.isometry_ofReal.lipschitzWith.comp ((complexPositiveMask_lipschitz t).comp T.lipschitz) }
  have hS : S.UnitIntervalValued := by
    intro z
    exact ⟨rfl, hbound z⟩
  have hSc : S.ComplexityLE 13 := by
    refine ⟨hTc.1.mono _ (by norm_num), ?_⟩
    change Real.log (2 + 1 + (T.lipBound : ℝ)) ≤ 13
    apply (Real.log_le_iff_le_exp (by positivity)).2
    have h := T.observable_budget hTc
    have he : Real.exp 13 = Real.exp 12 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he]
    nlinarith [T.normBound.coe_nonneg, Real.add_one_le_exp (1 : ℝ), Real.exp_pos (12 : ℝ)]
  refine .of_test (RationalTorus.nilmanifold 1) hdegree S hS hSc ?_
  intro x
  change complexPositiveMask t (chi x) = complexPositiveMask t (T.evalCyclic N (fun _ => x))
  rw [hTeval]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_character_centered_counting (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) → (𝔼 x, mu x) = 1 →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) mu (fun _ => 1 + xi) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I ≤ s + 2 →
      ∀ (slopes : I → ZMod N) (chi : I → AddChar (ZMod N) ℂ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ‖𝔼 x, 𝔼 d, ∏ i, chi i (x + slopes i * d) * ((mu (x + slopes i * d) - 1 : ℝ) : ℂ)‖ ≤
        epsilon := by
  let delta := epsilon / (4 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨C, hC, xi, hxi, hcount⟩ := exists_masked_centered_counting s 2 hdelta
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ p hp hodd hN mu hmu hmean hcompare I _ _ _ hI slopes chi hsep
  let A : I → (Bool × Bool) → (ZMod N × ZMod N) → ℂ := fun i t z =>
    (complexPositiveMask t (chi i (z.1 + slopes i * z.2)) : ℂ) *
      ((mu (z.1 + slopes i * z.2) - 1 : ℝ) : ℂ)
  have hcost : (13 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  have hA (choice : I → Bool × Bool) : ‖𝔼 z, ∏ i, A i (choice i) z‖ ≤ delta := by
    let phi : I → ZMod N → ℝ := fun i x => complexPositiveMask (choice i) (chi i x)
    have hphi (i : I) : PositiveCyclicNiltest.{0} s N ((p + 2) ^ 2) (phi i) :=
      (positiveCyclicNiltest_characterMask hs (chi i) (choice i)).mono le_rfl hcost
    have h := hcount hp hodd hN mu hmu hmean hcompare slopes phi hsep hphi
      Finset.univ Finset.univ_nonempty (by simpa using hI)
    have he : (𝔼 z, ∏ i, A i (choice i) z) =
        (((𝔼 x, 𝔼 d, ∏ i, phi i (x + slopes i * d) * (mu (x + slopes i * d) - 1)) : ℝ) : ℂ) := by
      simp only [A, ← Complex.ofReal_mul, ← Complex.ofReal_prod]
      rw [expect_prod_split]
      simp only [phi, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [he]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have h := norm_expect_product_sum_le (fun _ : I => complexMaskCoefficient) A
    (fun _ t => complexMaskCoefficient_norm t) hA
  have he (i : I) (z : ZMod N × ZMod N) :
      (∑ t, complexMaskCoefficient t * A i t z) =
        chi i (z.1 + slopes i * z.2) * ((mu (z.1 + slopes i * z.2) - 1 : ℝ) : ℂ) := by
    dsimp only [A]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    exact (complexPositiveMask_expansion _).symm
  simp only [he, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    ((2 : ℝ) * 2) ^ Fintype.card I * delta ≤ (4 : ℝ) ^ (s + 2) * delta := by
      norm_num only [show (2 : ℝ) * 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hdelta.le
    _ = epsilon := by dsimp [delta]; field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConfigurationCenteredCounting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_configuration_centered_counting (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) → (𝔼 x, mu x) = 1 →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) mu (fun _ => 1 + xi) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I ≤ s + 2 →
      ∀ (slopes : I → ZMod N), (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ∀ Psi : AddChar (ZMod N × ZMod N) ℂ,
      ‖𝔼 x, 𝔼 d, Psi (x, d) * (∏ i, ((mu (x + slopes i * d) - 1 : ℝ) : ℂ))‖ ≤ epsilon := by
  classical
  obtain ⟨C, hC, xi, hxi, hcount⟩ := exists_character_centered_counting s hs hepsilon
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ p hp hodd hN mu hmu hmean hcompare I _ _ _ hI slopes hsep Psi
  by_cases hsmall : Fintype.card I ≤ 1
  · let : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hsmall
    let i : I := Classical.arbitrary I
    obtain ⟨chi, hchi⟩ := exists_single_slope_character_bound (slopes i) Psi
      (fun u => ((mu u - 1 : ℝ) : ℂ))
    have hsingle := hcount hp hodd hN mu hmu hmean hcompare (I := Unit)
      (by simp) (fun _ => (0 : ZMod N)) (fun _ => chi)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have hsingle' : ‖𝔼 u, chi u * ((mu u - 1 : ℝ) : ℂ)‖ ≤ epsilon := by
      simpa using hsingle
    have hprod (x d : ZMod N) :
        (∏ j : I, ((mu (x + slopes j * d) - 1 : ℝ) : ℂ)) =
          ((mu (x + slopes i * d) - 1 : ℝ) : ℂ) := Fintype.prod_subsingleton _ i
    simp only [hprod]
    exact hchi.trans hsingle'
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset I).card by simpa using (show 1 < Fintype.card I by omega))
  obtain ⟨chi, rho, hfactor⟩ := exists_two_slope_characters (slopes i) (slopes j)
    (hsep j i (Ne.symm hij)) Psi
  let theta : I → AddChar (ZMod N) ℂ := fun k => if k = i then chi else if k = j then rho else 0
  have htheta (x d : ZMod N) :
      (∏ k : I, theta k (x + slopes k * d)) = Psi (x, d) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => theta k (x + slopes k * d)) (Finset.mem_univ i)]
    have hi : theta i (x + slopes i * d) = chi (x + slopes i * d) := by simp [theta]
    have hj : (∏ k ∈ (Finset.univ : Finset I).erase i, theta k (x + slopes k * d)) =
        rho (x + slopes j * d) := by
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      · simp [theta, Ne.symm hij]
      · intro k hk hkj
        simp [theta, Finset.ne_of_mem_erase hk, hkj]
    rw [hi, hj, ← hfactor]
  have h := hcount hp hodd hN mu hmu hmean hcompare hI slopes theta hsep
  simpa only [Finset.prod_mul_distrib, htheta] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FourierWeightedCounting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def configurationFourierWeight {R J : Type*} [AddMonoid R] [Fintype J]
    (c : J → ℂ) (Psi : J → AddChar (R × R) ℂ) (z : R × R) : ℂ :=
  ∑ j, c j * Psi j z

theorem exists_fourier_weighted_counting (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N → Real.exp ((p + 2) ^ C) ≤ N →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) → (𝔼 x, mu x) = 1 →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) mu (fun _ => 1 + xi) →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ∀ S : Finset I, S.card ≤ s + 2 →
      ∀ {J : Type} [Fintype J] (c : J → ℂ) (Psi : J → AddChar (ZMod N × ZMod N) ℂ),
        ‖(𝔼 x, 𝔼 d, configurationFourierWeight c Psi (x, d) *
            (∏ i ∈ S, (mu (x + slopes i * d) : ℂ))) -
          (𝔼 x, 𝔼 d, configurationFourierWeight c Psi (x, d))‖ ≤ (∑ j, ‖c j‖) * epsilon := by
  let delta := epsilon / (2 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨C, hC, xi, hxi, hcount⟩ := exists_configuration_centered_counting s hs hdelta
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ p hp hodd hN mu hmu hmean hcompare I _ slopes hsep S hS J _ c Psi
  let F : I → (ZMod N × ZMod N) → ℂ := fun i z => (mu (z.1 + slopes i * z.2) : ℂ)
  let W := configurationFourierWeight c Psi
  let L : ℝ := ∑ j, ‖c j‖
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hcenter (U : Finset I) (hUS : U ⊆ S) (hU : U.Nonempty) :
      ‖𝔼 z, W z * (∏ i ∈ U, (F i z - 1))‖ ≤ L * delta := by
    let : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
    apply norm_expect_finite_weighted_sum_le c (fun j z => Psi j z) (fun z => ∏ i ∈ U, (F i z - 1))
    intro j
    have hcard : Fintype.card U ≤ s + 2 := by
      simpa only [Fintype.card_coe] using (Finset.card_le_card hUS).trans hS
    have h := hcount hp hodd hN mu hmu hmean hcompare (I := U) hcard
      (fun i => slopes i.val)
      (fun i k hik => hsep i.val k.val (fun h => hik (Subtype.ext h))) (Psi j)
    have hprod (x d : ZMod N) :
        (∏ i : U, ((mu (x + slopes i.val * d) - 1 : ℝ) : ℂ)) =
          ∏ i ∈ U, ((mu (x + slopes i * d) - 1 : ℝ) : ℂ) :=
      Finset.prod_coe_sort (s := U) (f := fun i : I => ((mu (x + slopes i * d) - 1 : ℝ) : ℂ))
    simp only [hprod] at h
    rw [expect_prod_split]
    simpa only [F, Complex.ofReal_sub, Complex.ofReal_one] using h
  have h := weighted_product_count_of_centered S F W (mul_nonneg hL hdelta.le) hcenter
  have hbound : (2 : ℝ) ^ S.card * (L * delta) ≤ L * epsilon := by
    calc
      _ = L * ((2 : ℝ) ^ S.card * delta) := by ring
      _ ≤ L * ((2 : ℝ) ^ (s + 2) * delta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) hdelta.le) hL
      _ = L * epsilon := by congr 1; dsimp [delta]; field_simp
  simpa only [expect_prod_split, F, W, L] using h.trans hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AbsoluteCRTWindow
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem distinct_prime_moduli_coprime {J : Type*} (N : J → ℕ)
    (hprime : ∀ j, (N j).Prime) (hinj : Function.Injective N) :
    Pairwise (fun i j => Nat.Coprime (N i) (N j)) := by
  intro i j hij
  exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun h => hij (hinj h))

theorem prime_product_unit_of_lt {J : Type*} [Fintype J] (N : J → ℕ)
    (hprime : ∀ j, (N j).Prime) {a : ℕ} (ha : 0 < a) (hlt : ∀ j, a < N j) :
    IsUnit (a : ZMod (∏ j, N j)) := by
  apply (ZMod.isUnit_iff_coprime a _).mpr
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  exact ((hprime j).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (hlt j))).symm

theorem modulus_le_product {J : Type*} [Fintype J] (N : J → ℕ)
    (hpos : ∀ j, 0 < N j) (j : J) : N j ≤ ∏ i, N i :=
  Finset.single_le_prod (fun i _ => hpos i) (Finset.mem_univ j)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_crt_counting_contradiction {J : Type*} [Fintype J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {p : ℝ},
      2 ≤ p → Odd (∏ j, N j) → Real.exp ((p + 2) ^ C) ≤ (∏ j, N j) →
      (∀ j, 64 * k ≤ N j) →
      (∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod (∏ j, N j))) →
      ∀ f : ((j : J) → ZMod (N j)) → ℝ,
      (∀ u, 0 ≤ f u ∧ f u ≤ Real.exp p) →
      (𝔼 x : ZMod (∏ j, N j), f (ZMod.prodEquivPi N hN x)) = 1 →
      IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
      ¬ CyclicNiltestUpperComparison.{0} (k - 2) (∏ j, N j) ((p + 2) ^ C)
        (Real.exp (-((p + 2) ^ C))) (fun x => f (ZMod.prodEquivPi N hN x)) (fun _ => 1 + xi) := by
  classical
  let beta : ℝ := min 1 (1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)))
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbeta : 0 < beta := lt_min (by norm_num) (by positivity)
  have hbeta1 : beta ≤ 1 := min_le_left _ _
  let eta := beta / 8
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨F, inst, frequency, c, happ⟩ := exists_crtProgressionWeight_fourier (J := J) k heta
  let _ := inst
  let L : ℝ := ∑ a, ‖c a‖
  have hL : 0 ≤ L := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  let epsilon := beta / (8 * (L + 1))
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hL1 : L + 1 ≠ 0 := by linarith
  have heq : (L + 1) * epsilon = beta / 8 := by dsimp [epsilon]; field_simp [hL1]
  have hepsilon1 : epsilon ≤ 1 := by nlinarith [mul_nonneg hL hepsilon.le]
  have hsmall : L * epsilon + eta * ((2 : ℝ) + 1) < beta := by dsimp [eta]; nlinarith
  obtain ⟨C, hC, xi, hxi, hcount⟩ := exists_fourier_weighted_counting (k - 2) (by omega) hepsilon
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ _ hN p hp hodd hlarge hsize hunit f hf hmean hfree hcompare
  let mu : ZMod (∏ j, N j) → ℝ := fun x => f (ZMod.prodEquivPi N hN x)
  let slopes : Fin k → ZMod (∏ j, N j) := fun i => i.val
  have hsep (i j : Fin k) (hij : i ≠ j) : IsUnit (slopes i - slopes j) :=
    consecutive_slopes_unit hunit i j hij
  have hcard : (Finset.univ : Finset (Fin k)).card ≤ k - 2 + 2 := by simp; omega
  let G : (ZMod (∏ j, N j) × ZMod (∏ j, N j)) → ℝ :=
    fun z => ∏ i : Fin k, mu (z.1 + slopes i * z.2)
  have hG0 (z) : 0 ≤ G z := Finset.prod_nonneg (fun i _ => (hf _).1)
  have hconst := hcount hp hodd hlarge mu (fun x => hf _) hmean hcompare
    slopes hsep Finset.univ hcard (fun _ : Unit => (1 : ℂ)) (fun _ => 1)
  have hGclose : ‖(𝔼 z, (G z : ℂ)) - 1‖ ≤ epsilon := by
    simpa [configurationFourierWeight, expect_prod_split, G, Complex.ofReal_prod] using hconst
  have hGmean : (𝔼 z, G z) ≤ 2 :=
    (real_mean_le_of_complex_mean_close G hGclose).trans (by linarith)
  let Psi : F → AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ :=
    fun a => crtConfigurationCharacter N hN (frequency a)
  let H := configurationFourierWeight c Psi
  have hH : ‖(𝔼 z, H z * (G z : ℂ)) - (𝔼 z, H z)‖ ≤ L * epsilon := by
    have h := hcount hp hodd hlarge mu (fun x => hf _) hmean hcompare
      slopes hsep Finset.univ hcard c Psi
    simpa only [expect_prod_split, G, Complex.ofReal_prod, H, L] using h
  apply positive_weight_counting_contradiction (crtProgressionWeight N hN k) G H hbeta
    ((min_le_right _ _).trans (crtProgressionWeight_mean N hN (by omega) hsize))
    hG0 hGmean _ heta.le (happ N hN) hH hsmall
  intro z
  exact crtProgressionWeight_mul_prod_eq_zero N hN (by omega) f hfree z.1 z.2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_absolute_crt_score {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ Csc : ℕ, 2 ≤ Csc ∧ ∃ C : ℕ, 2 ≤ C ∧ Csc < C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hprime : ∀ j, (N j).Prime) (hinj : Function.Injective N)
      (f : ((j : J) → ZMod (N j)) → ℝ) {alpha p : ℝ},
      0 < alpha → 2 ≤ p → Real.log (1 / alpha) ≤ p →
      (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
      (∀ u, 0 ≤ f u ∧ f u ≤ 1) → (𝔼 u, f u) = alpha →
      IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
      let hN := distinct_prime_moduli_coprime N hprime hinj
      ∃ T : ZMod (∏ j, N j) → ℝ,
        PositiveCyclicNiltest.{0} (k - 2) (∏ j, N j) ((p + 2) ^ Csc) T ∧
        Real.exp (-((p + 2) ^ Csc)) ≤
          (𝔼 x, (f (ZMod.prodEquivPi N hN x) - (1 + xi) * alpha) * T x) ∧
        ((∏ j, N j : ℕ) : ℝ)⁻¹ ≤
          (𝔼 x, (f (ZMod.prodEquivPi N hN x) - (1 + xi) * alpha) * T x) /
            (100 * (1 + xi)) := by
  classical
  obtain ⟨C0, hC0, xi, hxi, hcontra⟩ := exists_crt_counting_contradiction (J := J) k hk
  let Csc := C0 + 1
  obtain ⟨C, hC, hstrict, hbudget⟩ := exists_absolute_side_budget Csc k (by omega) hxi
  refine ⟨Csc, by dsimp [Csc]; omega, C, hC, hstrict, xi, hxi, ?_⟩
  intro N _ _ hprime hinj f alpha p halpha hp hlog hsize hf hmean hfree
  let hN := distinct_prime_moduli_coprime N hprime hinj
  let original : ZMod (∏ j, N j) → ℝ := fun x => f (ZMod.prodEquivPi N hN x)
  let normalized : ((j : J) → ZMod (N j)) → ℝ := fun u => f u / alpha
  have hlower := density_lower_bound_of_log_inverse halpha hlog
  have hnumb := absolute_normalization_budget C0 hp halpha hlower
  have hb := hbudget p hp
  have hside (j) : 64 * k ≤ N j := by exact_mod_cast hb.2.1.trans (hsize j)
  let j0 : J := Classical.choice inferInstance
  have hprod : (N j0 : ℝ) ≤ (∏ j, N j : ℕ) := by
    exact_mod_cast modulus_le_product N (fun j => (hprime j).pos) j0
  have hlarge : Real.exp ((p + 2) ^ C0) ≤ (∏ j, N j : ℕ) :=
    (Real.exp_le_exp.mpr (hnumb.1.trans hb.1)).trans ((hsize j0).trans hprod)
  have hunit (a : ℕ) (ha : 1 ≤ a) (hak : a < k) : IsUnit (a : ZMod (∏ j, N j)) := by
    apply prime_product_unit_of_lt N hprime ha
    intro j
    have hj := hside j
    omega
  have hodd : Odd (∏ j, N j) := Nat.coprime_two_left.mp
    ((ZMod.isUnit_iff_coprime 2 _).mp (hunit 2 (by omega) (by omega)))
  have horiginal : (𝔼 x, original x) = alpha := by
    calc
      _ = 𝔼 u, f u := Fintype.expect_equiv (ZMod.prodEquivPi N hN).toEquiv _ _ (fun _ => rfl)
      _ = alpha := hmean
  have hnormalized : (𝔼 x : ZMod (∏ j, N j), normalized (ZMod.prodEquivPi N hN x)) = 1 :=
    normalized_density_mean original halpha horiginal
  have hnormfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support normalized) k := by
    dsimp only [normalized]
    rw [support_normalized_density f halpha.ne']
    exact hfree
  have hnot := hcontra N hN hp hodd hlarge hside hunit normalized
    (normalized_density_bounds f halpha hlower hf) hnormalized hnormfree
  have hnotScore : ¬ CyclicNiltestUpperComparison.{0} (k - 2) (∏ j, N j)
      ((p + 2) ^ Csc) (Real.exp (-((p + 2) ^ Csc))) original (fun _ => (1 + xi) * alpha) := by
    intro hcomp
    have hn : CyclicNiltestUpperComparison.{0} (k - 2) (∏ j, N j)
        ((p + 2) ^ Csc) (Real.exp (-((p + 2) ^ Csc)) / alpha)
        (fun x => original x / alpha) (fun _ => 1 + xi) :=
      CyclicNiltestUpperComparison.normalize hcomp halpha
    exact hnot (CyclicNiltestUpperComparison.mono_budget hn hnumb.1 hnumb.2)
  obtain ⟨T, hT, hscore⟩ := exists_positive_score_of_not_upperComparison hnotScore
  refine ⟨T, hT, hscore.le, ?_⟩
  have hbig : 100 * (1 + xi) * Real.exp ((p + 2) ^ Csc) ≤ (∏ j, N j : ℕ) :=
    hb.2.2.trans ((hsize j0).trans hprod)
  have hM : 0 < 100 * (1 + xi) := by positivity
  calc
    _ = 1 / ((∏ j, N j : ℕ) : ℝ) := (one_div _).symm
    _ ≤ 1 / (100 * (1 + xi) * Real.exp ((p + 2) ^ Csc)) :=
      one_div_le_one_div_of_le (mul_pos hM (Real.exp_pos _)) hbig
    _ = Real.exp (-((p + 2) ^ Csc)) / (100 * (1 + xi)) := by
      simp [Real.exp_neg, div_eq_mul_inv, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right hscore.le hM.le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_absolute_crt_increment {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
    ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hprime : ∀ j, (N j).Prime) (hinj : Function.Injective N)
      (f : ((j : J) → ZMod (N j)) → ℝ) {alpha : ℝ},
      0 < alpha → (∀ u, 0 ≤ f u ∧ f u ≤ 1) → (𝔼 u, f u) = alpha →
      IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
      let p := max 2 (Real.log (1 / alpha))
      (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
      let hN := distinct_prime_moduli_coprime N hprime hinj
      ∃ T : ZMod (∏ j, N j) → ℝ,
        PositiveCyclicNiltest.{0} (k - 2) (∏ j, N j) ((p + 2) ^ C) T ∧
        (∀ x, 0 ≤ T x ∧ T x ≤ 1) ∧
        Real.exp (-((p + 2) ^ C)) ≤
          𝔼 x, (f (ZMod.prodEquivPi N hN x) - (1 + xi) * alpha) * T x := by
  obtain ⟨Csc, _, C, hC, hstrict, xi, hxi, hscore⟩ := exists_absolute_crt_score (J := J) k hk
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro N _ _ hprime hinj f alpha halpha hf hmean hfree p hsize
  have hp : 2 ≤ p := le_max_left _ _
  have hlog : Real.log (1 / alpha) ≤ p := le_max_right _ _
  obtain ⟨T, hT, hs, _⟩ := hscore N hprime hinj f halpha hp hlog hsize hf hmean hfree
  have hcost : (p + 2) ^ Csc ≤ (p + 2) ^ C :=
    pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hstrict.le
  exact ⟨T, hT.mono le_rfl hcost, hT.unit_interval,
    (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hs⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem density_test_score_abs_le {f T alpha xi : ℝ}
    (hf : 0 ≤ f ∧ f ≤ 1) (hT : 0 ≤ T ∧ T ≤ 1)
    (halpha : 0 ≤ alpha ∧ alpha ≤ 1) (hxi : 0 ≤ xi) :
    |(f - (1 + xi) * alpha) * T| ≤ 1 + xi := by
  have hM : 0 ≤ 1 + xi := by positivity
  have hc0 := mul_nonneg hM halpha.1
  have hc1 : (1 + xi) * alpha ≤ 1 + xi :=
    mul_le_of_le_one_right hM halpha.2
  have hdiff : |f - (1 + xi) * alpha| ≤ 1 + xi := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg hT.1]
  exact (mul_le_mul_of_nonneg_right hdiff hT.1).trans (mul_le_of_le_one_right hM hT.2)

theorem exists_absolute_crt_window {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ Csc : ℕ, 2 ≤ Csc ∧ ∃ C : ℕ, 2 ≤ C ∧ Csc < C ∧
      ∃ Cwindow : ℕ, 2 ≤ Cwindow ∧ ∃ xi : ℝ, 0 < xi ∧
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
        (hprime : ∀ j, (N j).Prime) (hinj : Function.Injective N)
        (f : ((j : J) → ZMod (N j)) → ℝ) {alpha p : ℝ},
        0 < alpha → 2 ≤ p → Real.log (1 / alpha) ≤ p →
        (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
        (∀ u, 0 ≤ f u ∧ f u ≤ 1) → (𝔼 u, f u) = alpha →
        IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
        let hN := distinct_prime_moduli_coprime N hprime hinj
        ∃ (T : ZMod (∏ j, N j) → ℝ) (w : RepresentativeWindow),
          PositiveCyclicNiltest.{0} (k - 2) (∏ j, N j) ((p + 2) ^ Csc) T ∧
          Real.log (2 + (w.lip : ℝ)) ≤ (p + 2) ^ Cwindow ∧
          Real.exp (-((p + 2) ^ Cwindow)) ≤
            𝔼 u : (j : J) → ZMod (N j),
              ((f u - (1 + xi) * alpha) * T ((ZMod.prodEquivPi N hN).symm u)) *
                (w.crtPatch N hN (k - 2) (by omega)).value (fun j => ((u j).val : ℝ)) := by
  obtain ⟨Csc, hCsc, C, hC, hstrict, xi, hxi, habsolute⟩ :=
    exists_absolute_crt_score (J := J) k hk
  obtain ⟨D, hD, hwindow⟩ := exists_polynomial_scored_crt_representative_patch
  obtain ⟨a, ha⟩ := exists_nat_ge (Real.log (1 + xi))
  obtain ⟨Cwindow, hCwindow, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (((Polynomial.X + 2) ^ Csc + Polynomial.C a + 2) ^ D)
  refine ⟨Csc, hCsc, C, hC, hstrict, Cwindow, hCwindow, xi, hxi, ?_⟩
  intro N _ _ hprime hinj f alpha p halpha hp hlog hsize hf hmean hfree
  let hN := distinct_prime_moduli_coprime N hprime hinj
  obtain ⟨T, hT, hscore, hmod⟩ := habsolute N hprime hinj f halpha hp hlog hsize hf hmean hfree
  let F : ZMod (∏ j, N j) → ℝ :=
    fun x => (f (ZMod.prodEquivPi N hN x) - (1 + xi) * alpha) * T x
  let sigma : ℝ := 𝔼 x, F x
  let q : ℝ := (p + 2) ^ Csc + a
  have hp0 : 0 ≤ p := by linarith
  have hpow0 : 0 ≤ (p + 2) ^ Csc := by positivity
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hq : 0 ≤ q := add_nonneg hpow0 ha0
  have hM : 0 < 1 + xi := by positivity
  have hMexp : 1 + xi ≤ Real.exp q := by
    apply (Real.log_le_iff_le_exp hM).mp
    exact ha.trans (by dsimp only [q]; linarith)
  have hsig : Real.exp (-q) ≤ sigma :=
    (Real.exp_le_exp.mpr (show -q ≤ -((p + 2) ^ Csc) by dsimp only [q]; linarith)).trans hscore
  have halpha1 : alpha ≤ 1 := by
    rw [← hmean]
    exact (Finset.expect_le_expect (fun u _ => (hf u).2)).trans_eq (Fintype.expect_const 1)
  have hcap (x : ZMod (∏ j, N j)) : |F x| ≤ 1 + xi :=
    density_test_score_abs_le (hf _) (hT.unit_interval x) ⟨halpha.le, halpha1⟩ hxi.le
  obtain ⟨w, hw, hws⟩ := hwindow N hN (k - 2) (by omega) F hq hM hMexp hsig
    hcap le_rfl (by simpa only [one_div] using hmod)
  have hb : (q + 2) ^ D ≤ (p + 2) ^ Cwindow := by
    simpa [Polynomial.eval₂_pow, q] using hbudget p hp0
  refine ⟨T, w, hT, hw.trans hb, ?_⟩
  have hs := (Real.exp_le_exp.mpr (neg_le_neg hb)).trans hws
  have he (u : (j : J) → ZMod (N j)) :
      F ((ZMod.prodEquivPi N hN).symm u) =
        (f u - (1 + xi) * alpha) * T ((ZMod.prodEquivPi N hN).symm u) := by
    dsimp only [F]
    rw [RingEquiv.apply_symm_apply]
  simpa only [he] using hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AbsoluteCRTPolynomialPatch
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_absolute_crt_patch {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
        (_hprime : ∀ j, (N j).Prime) (_hinj : Function.Injective N)
        (f : ((j : J) → ZMod (N j)) → ℝ) {alpha p : ℝ},
        0 < alpha → 2 ≤ p → Real.log (1 / alpha) ≤ p →
        (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (𝔼 x, f x) = alpha →
        IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
        ∃ d : ℕ, ∃ P : PolynomialPatch J (k - 2) d,
          (d : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
          Real.exp (-((p + 2) ^ C)) ≤
            (𝔼 x, (f x - (1 + xi) * alpha) * P.value (fun j => ((x j).val : ℝ))) := by
  obtain ⟨Csc, _, Cside, hCside, _, Cwindow, _, xi, hxi, hwindow⟩ :=
    exists_absolute_crt_window (J := J) k hk
  obtain ⟨A, _, hconvert⟩ := exists_scored_windowed_crt_patch.{0} (k - 2) (by omega)
  obtain ⟨B, _, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (((Polynomial.X + 2) ^ (max Csc Cwindow) + 2) ^ A)
  let C := max Cside B
  refine ⟨C, hCside.trans (le_max_left _ _), xi, hxi, ?_⟩
  intro N _ _ hprime hinj f alpha p halpha hp hlog hsize hf hmean hfree
  have hp0 : 0 ≤ p := by linarith
  have hbase : 1 ≤ p + 2 := by linarith
  have hside : (p + 2) ^ Cside ≤ (p + 2) ^ C :=
    pow_le_pow_right₀ hbase (le_max_left _ _)
  obtain ⟨T, w, hT, hw, hscore⟩ := hwindow N hprime hinj f halpha hp hlog
    (fun j => (Real.exp_le_exp.mpr hside).trans (hsize j)) hf hmean hfree
  let q := (p + 2) ^ (max Csc Cwindow)
  have hq : 0 ≤ q := pow_nonneg (by linarith) _
  have hsc : (p + 2) ^ Csc ≤ q := pow_le_pow_right₀ hbase (le_max_left _ _)
  have hwin : (p + 2) ^ Cwindow ≤ q := pow_le_pow_right₀ hbase (le_max_right _ _)
  let hN := distinct_prime_moduli_coprime N hprime hinj
  have hs : Real.exp (-q) ≤
      (𝔼 x, ((f x - (1 + xi) * alpha) * T ((ZMod.prodEquivPi N hN).symm x)) *
        w.value ((((ZMod.prodEquivPi N hN).symm x).val : ℝ) / (∏ j, N j : ℕ))) := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hwin)).trans
    simpa only [RepresentativeWindow.crtPatch_value_residues] using hscore
  obtain ⟨d, P, hP, hscoreP⟩ := hconvert N hN T w (fun x => f x - (1 + xi) * alpha)
    hq (hT.mono le_rfl hsc) (hw.trans hwin) hs
  have hbound : (q + 2) ^ A ≤ (p + 2) ^ C := by
    apply le_trans _ (pow_le_pow_right₀ hbase (le_max_right _ _))
    simpa [q, Polynomial.eval₂_pow] using hbudget p hp0
  exact ⟨d, P, hP.trans hbound, (Real.exp_le_exp.mpr (neg_le_neg hbound)).trans hscoreP⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ProductiveAbsoluteCRTPatches
noncomputable section
namespace OAI

section

namespace Erdos3

namespace IntegerVectorAPFree

variable {I J : Type*} {k : ℕ}

theorem mono {A B : Set (I → ℤ)} (hA : IntegerVectorAPFree A k) (hBA : B ⊆ A) :
    IntegerVectorAPFree B k := by
  intro a d hd
  obtain ⟨i, hi⟩ := hA a d hd
  exact ⟨i, fun h => hi (hBA h)⟩

theorem affine_preimage {A : Set (J → ℤ)} (hA : IntegerVectorAPFree A k)
    (hk : 2 ≤ k) (L : (I → ℤ) →+ (J → ℤ)) (b : J → ℤ)
    (domain : Set (I → ℤ))
    (hinj : Set.InjOn (fun x => b + L x) domain) :
    IntegerVectorAPFree (domain ∩ (fun x => b + L x) ⁻¹' A) k := by
  intro a d hd
  by_contra! h
  have ha : a ∈ domain := by simpa using (h ⟨0, by omega⟩).1
  have had : a + d ∈ domain := by simpa using (h ⟨1, by omega⟩).1
  have hLd : L d ≠ 0 := by
    intro hzero
    have he : b + L (a + d) = b + L a := by simp [hzero]
    have he' : a + d = a := hinj had ha he
    apply hd
    exact add_left_cancel (show a + d = a + 0 by simpa using he')
  obtain ⟨i, hi⟩ := hA (b + L a) (L d) hLd
  apply hi
  have hp := (h i).2
  simpa only [Set.mem_preimage, map_add, map_zsmul, add_assoc] using hp

end IntegerVectorAPFree

namespace BooleanCubeKernel

theorem joint_sample_progression_free {K X : Type*} [Fintype K]
    {A : Set (X → ℤ)} {k : ℕ} (hA : IntegerVectorAPFree A k) (hk : 2 ≤ k)
    (z : (X → ℤ) × (Option K × X → ℤ)) (domain : Set (K → ℤ))
    (hinj : Set.InjOn (fun x => jointIntegerPhysicalSite x z) domain) :
    IntegerVectorAPFree (domain ∩ (fun x => jointIntegerPhysicalSite x z) ⁻¹' A) k := by
  classical
  let L : (K → ℤ) →+ (X → ℤ) :=
    (Matrix.of (fun i j => z.2 (some j,i))).mulVecLin.toAddMonoidHom
  let b : X → ℤ := fun i => z.1 i + z.2 (none,i)
  have he (x : K → ℤ) : jointIntegerPhysicalSite x z = b + L x := by
    funext i
    change z.1 i + (z.2 (none,i) + ∑ j, x j * z.2 (some j,i)) =
      (z.1 i + z.2 (none,i)) + ∑ j, z.2 (some j,i) * x j
    rw [← add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := hA.affine_preimage hk L b domain (by simpa only [he] using hinj)
  simpa only [he] using h

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

namespace IntegerVectorAPFree

theorem affine_residue_support {K X : Type*} {k : ℕ}
    (f : (X → ℤ) → ℝ) (hfree : IntegerVectorAPFree (Function.support f) k)
    (hk : 2 ≤ k) (N : K → ℕ) (L : (K → ℤ) →+ (X → ℤ)) (b : X → ℤ)
    (hinj : Function.Injective (fun u => b + L (residueBoxIntegerPoint N u))) :
    IntegerVectorAPFree
      (residueBoxIntegerPoint N ''
        Function.support (fun u => f (b + L (residueBoxIntegerPoint N u)))) k := by
  have hi : Set.InjOn (fun x => b + L x) (Set.range (residueBoxIntegerPoint N)) := by
    intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact congrArg (residueBoxIntegerPoint N) (hinj hxy)
  apply (hfree.affine_preimage hk L b (Set.range (residueBoxIntegerPoint N)) hi).mono
  rintro x ⟨u, hu, rfl⟩
  exact ⟨⟨u, rfl⟩, hu⟩

end IntegerVectorAPFree

namespace BooleanCubeKernel

theorem joint_residue_sample_progression_free {K X : Type*} [Fintype K] {k : ℕ}
    (f : (X → ℤ) → ℝ) (hfree : IntegerVectorAPFree (Function.support f) k)
    (hk : 2 ≤ k) (N : K → ℕ)
    (z : (X → ℤ) × (Option K × X → ℤ))
    (hinj : Function.Injective
      (fun u => jointIntegerPhysicalSite (residueBoxIntegerPoint N u) z)) :
    IntegerVectorAPFree
      (residueBoxIntegerPoint N '' Function.support
        (fun u => f (jointIntegerPhysicalSite (residueBoxIntegerPoint N u) z))) k := by
  have hi : Set.InjOn (fun x => jointIntegerPhysicalSite x z)
      (Set.range (residueBoxIntegerPoint N)) := by
    intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact congrArg (residueBoxIntegerPoint N) (hinj hxy)
  apply (joint_sample_progression_free hfree hk z
    (Set.range (residueBoxIntegerPoint N)) hi).mono
  rintro x ⟨u, hu, rfl⟩
  exact ⟨⟨u, rfl⟩, hu⟩

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem PolynomialPatch.positive_score_target_lt_one {σ Ω : Type*} [Fintype Ω]
    {s d : ℕ} (P : PolynomialPatch σ s d) (t : Ω → σ → ℝ) (f : Ω → ℝ)
    (hf : ∀ x, f x ≤ 1) {b : ℝ}
    (hscore : 0 < 𝔼 x, (f x - b) * P.value (t x)) : b < 1 := by
  by_contra h
  have hb : 1 ≤ b := le_of_not_gt h
  have hnonpos : (𝔼 x, (f x - b) * P.value (t x)) ≤ 0 := by
    calc
      _ ≤ 𝔼 _x : Ω, (0 : ℝ) := Finset.expect_le_expect
        (fun x _ => mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hf x]) (P.value_mem_Icc _).1)
      _ = 0 := by simp
  exact (not_lt_of_ge hnonpos) hscore

theorem exists_absolute_crt_threshold_rule {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
      ∀ {p a : ℝ}, 2 ≤ p → Real.exp (-p) ≤ a →
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)],
        (∀ j, (N j).Prime) → Function.Injective N →
        (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
        ∀ f : ((j : J) → ZMod (N j)) → ℝ,
          (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → a ≤ (𝔼 x, f x) →
          IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
          (1 + xi) * a < 1 ∧ ∃ d : ℕ, ∃ P : PolynomialPatch J (k - 2) d,
            (d : ℝ) ≤ (p + 2) ^ C ∧
            (P.kernel.lip : ℝ) + 1 ≤ Real.exp ((p + 2) ^ C) ∧
            Real.exp (-((p + 2) ^ C)) ≤
              (𝔼 x, (f x - (1 + xi) * a) * P.value (fun j => ((x j).val : ℝ))) := by
  obtain ⟨C, hC, xi, hxi, hpatch⟩ := exists_absolute_crt_patch (J := J) k hk
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro p a hp ha N _ _ hprime hinj hsize f hf hmean hfree
  let alpha := 𝔼 x, f x
  have halpha : 0 < alpha := (Real.exp_pos (-p)).trans_le (ha.trans hmean)
  have hlog : Real.log (1 / alpha) ≤ p := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log (Real.exp_pos (-p)) (ha.trans hmean)
    rw [Real.log_exp] at h
    linarith
  obtain ⟨d, P, hcost, hscore⟩ := hpatch N hprime hinj f halpha hp hlog hsize hf rfl hfree
  have hlognonneg : 0 ≤ Real.log (2 + (P.kernel.lip : ℝ)) :=
    Real.log_nonneg (by linarith [P.kernel.lip.coe_nonneg])
  have hlip : Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C := by
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hscore' : Real.exp (-((p + 2) ^ C)) ≤
      (𝔼 x, (f x - (1 + xi) * a) * P.value (fun j => ((x j).val : ℝ))) := by
    apply hscore.trans
    apply Finset.expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_right _ (P.value_mem_Icc _).1
    have h := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 1 + xi by linarith)
    dsimp only [alpha] at *
    linarith
  refine ⟨P.positive_score_target_lt_one _ f (fun x => (hf x).2)
    ((Real.exp_pos _).trans_le hscore'), d, P, by linarith, ?_, hscore'⟩
  · have h := Real.exp_le_exp.mpr hlip
    rw [Real.exp_log (by positivity : 0 < 2 + (P.kernel.lip : ℝ))] at h
    linarith

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_productive_absolute_crt_patches
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
      ∀ {H X : Type*} [Fintype H] (productive : Finset H), productive.Nonempty →
      ∀ {p a : ℝ}, 2 ≤ p → Real.exp (-p) ≤ a →
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)],
        (∀ j, (N j).Prime) → Function.Injective N →
        (∀ j, Real.exp ((p + 2) ^ C) ≤ N j) →
      ∀ (f : (X → ℤ) → ℝ) (z : H → (X → ℤ) × (Option J × X → ℤ)),
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree (Function.support f) k →
        (∀ h ∈ productive, Function.Injective
          (fun u => BooleanCubeKernel.jointIntegerPhysicalSite (residueBoxIntegerPoint N u) (z h))) →
        (∀ h ∈ productive, a ≤ 𝔼 u,
          f (BooleanCubeKernel.jointIntegerPhysicalSite (residueBoxIntegerPoint N u) (z h))) →
      (1 + xi) * a < 1 ∧
      ∃ (d : H → ℕ) (patch : ∀ h : H, PolynomialPatch J (k - 2) (d h)),
        (∀ h : H,
          (d h : ℝ) ≤ (p + 2) ^ C ∧
          ((patch h).kernel.lip : ℝ) + 1 ≤ Real.exp ((p + 2) ^ C)) ∧
        ∀ h ∈ productive, Real.exp (-((p + 2) ^ C)) ≤
            𝔼 u, (f (BooleanCubeKernel.jointIntegerPhysicalSite (residueBoxIntegerPoint N u) (z h)) -
              (1 + xi) * a) * (patch h).value (fun j => ((u j).val : ℝ)) := by
  obtain ⟨C, hC, xi, hxi, habsolute⟩ := exists_absolute_crt_threshold_rule (J := J) k hk
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro H X _ productive hne p a hp ha N _ _ hprime hinj hsize f z hf hfree hzinj hmean
  have hpatch (h : productive) := habsolute hp ha N hprime hinj hsize
    (fun u => f (BooleanCubeKernel.jointIntegerPhysicalSite (residueBoxIntegerPoint N u) (z h)))
    (fun _ => hf _) (hmean h h.property)
    (BooleanCubeKernel.joint_residue_sample_progression_free f hfree (by omega) N (z h)
      (hzinj h h.property))
  obtain ⟨h0, hh0⟩ := hne
  refine ⟨(hpatch ⟨h0,hh0⟩).1, ?_⟩
  choose d patch hcost using fun h => (hpatch h).2
  let chosen (h : H) : productive := if hh : h ∈ productive then ⟨h,hh⟩ else ⟨h0,hh0⟩
  refine ⟨fun h => d (chosen h), fun h => patch (chosen h),
    fun h => ⟨(hcost (chosen h)).1, (hcost (chosen h)).2.1⟩, ?_⟩
  intro h hh
  have hchosen : chosen h = ⟨h,hh⟩ := by simp [chosen, hh]
  dsimp only
  rw [hchosen]
  exact (hcost ⟨h,hh⟩).2.2

end Erdos3

end

end OAI
end

