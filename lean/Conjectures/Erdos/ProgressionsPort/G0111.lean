import Conjectures.Erdos.ProgressionsPort.G0106

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.NativeMixedReflectionBridge
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedSlotInput {n : ℕ} {α : Type*} (h t : α) (v : Fin n → α) :
    MixedReplicatedIndex (n + 1) → α := mixedReplicatedInput h (Fin.cons t v)

theorem mixedSlotInput_update {n : ℕ} {α : Type*} (h t u : α) (v : Fin n → α) :
    Function.update (mixedSlotInput h t v) (mixedReplica 0) u = mixedSlotInput h u v := by
  classical
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · have hne : mixedHead (n + 1) ≠ mixedReplica (0 : Fin (n + 1)) := by
      intro heq
      have hf := congrArg (fun a : MixedReplicatedIndex (n + 1) => a.1) heq
      norm_num [mixedHead, mixedReplica] at hf
    simp only [Function.update_of_ne hne, mixedSlotInput, mixedReplicatedInput_head]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Function.update_self, mixedSlotInput, mixedReplicatedInput_replica, Fin.cons_zero]
    · have hne : mixedReplica i.succ ≠ mixedReplica (0 : Fin (n + 1)) :=
        fun heq => Fin.succ_ne_zero i (mixedReplica_injective (n + 1) heq)
      simp only [Function.update_of_ne hne, mixedSlotInput, mixedReplicatedInput_replica, Fin.cons_succ]

def mixedExchangeCoordinate (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

def mixedReflectionLinear (n : ℕ) (j : Option (MixedReplicatedIndex (n + 1))) :
    (Fin (n + 2) → ℤ) →+ ℤ :=
  let ev (i : Fin (n + 2)) : (Fin (n + 2) → ℤ) →+ ℤ :=
    ⟨⟨fun x => x i, rfl⟩, fun _ _ => rfl⟩
  match j with
  | none => ev 1
  | some a => mixedSlotInput (ev 0) (-ev 0 - ev 1) (fun i => ev i.succ.succ) a

def mixedReflectionOffset (n : ℕ) (c : ℤ) : Option (MixedReplicatedIndex (n + 1)) → ℤ
  | none => 0
  | some j => mixedSlotInput 0 c (fun _ : Fin n => 0) j

def mixedReflectionAffineInput (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ)
    (j : Option (MixedReplicatedIndex (n + 1))) : ℤ :=
  mixedReflectionOffset n c j + mixedReflectionLinear n j x

theorem mixedReflectionAffineInput_none (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ) :
    mixedReflectionAffineInput n c x none = x 1 := by
  simp [mixedReflectionAffineInput, mixedReflectionOffset, mixedReflectionLinear]

theorem mixedReflectionAffineInput_some (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ)
    (j : MixedReplicatedIndex (n + 1)) :
    mixedReflectionAffineInput n c x (some j) =
      mixedSlotInput (x 0) (c - x 0 - x 1) (fun i => x i.succ.succ) j := by
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · simp [mixedReflectionAffineInput, mixedReflectionOffset, mixedReflectionLinear,
      mixedSlotInput, mixedReplicatedInput_head]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [mixedReflectionAffineInput, mixedReflectionOffset, mixedReflectionLinear,
        mixedSlotInput, mixedReplicatedInput_replica, sub_eq_add_neg, add_assoc]
    · simp [mixedReflectionAffineInput, mixedReflectionOffset, mixedReflectionLinear,
        mixedSlotInput, mixedReplicatedInput_replica]

theorem mixedReflectionInput_sum (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ) :
    coordinateAdditionInputs (mixedReplica 0) (mixedReflectionAffineInput n c x) 0 =
      mixedSlotInput (x 0) (c - x 0) (fun i => x i.succ.succ) := by
  rw [coordinateAdditionInputs_sum]
  simp only [mixedReflectionAffineInput_some, mixedReflectionAffineInput_none]
  rw [show mixedSlotInput (x 0) (c - x 0 - x 1) (fun i => x i.succ.succ) (mixedReplica 0) =
    c - x 0 - x 1 from rfl, sub_add_cancel, mixedSlotInput_update]

theorem mixedReflectionInput_left (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ) :
    coordinateAdditionInputs (mixedReplica 0) (mixedReflectionAffineInput n c x) 1 =
      mixedSlotInput (x 0) (c - x 0 - x 1) (fun i => x i.succ.succ) := by
  funext j
  exact mixedReflectionAffineInput_some n c x j

theorem mixedReflectionInput_right (n : ℕ) (c : ℤ) (x : Fin (n + 2) → ℤ) :
    coordinateAdditionInputs (mixedReplica 0) (mixedReflectionAffineInput n c x) 2 =
      mixedSlotInput (x 0) (x 1) (fun i => x i.succ.succ) := by
  rw [coordinateAdditionInputs_right]
  simp only [mixedReflectionAffineInput_some, mixedReflectionAffineInput_none, mixedSlotInput_update]

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_separated_sample_correlation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ {J K : Type*} [Fintype J] [Fintype K]
        {chi : J → (Fin (s + 1) → ℤ) → ℂ} {eta : K → (Fin (s + 1) → ℤ) → ℂ},
      NativeIntegerVectorEquivalence s p chi eta →
      (∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) →
      ∀ {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (sample : Ω → Fin (s + 1) → ℤ) (f : Ω → ℂ),
      (∀ u ∈ S, ‖f u‖ ≤ 1) →
      ∀ (j : J) (A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
      (∀ i x, ‖A i x‖ ≤ 1) →
      (∀ i x y, (∀ l, l ≠ i → x l = y l) → A i x = A i y) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S, f u * star (chi j (sample u)) * ∏ i, A i (sample u)‖ →
      ∃ (k : K) (B : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
        (∀ i x, ‖B i x‖ ≤ 1) ∧
        (∀ i x y, (∀ l, l ≠ i → x l = y l) → B i x = B i y) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 u ∈ S, f u * star (eta k (sample u)) * ∏ i, B i (sample u)‖ := by
  obtain ⟨a, _, habsorb⟩ := exists_absorb_missing_coordinate_error s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * X + 2 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p hp J K _ _ chi eta E hunit Ω S hS sample f hf j A hA hAind hcorr
  classical
  have heta (k : K) (x : Fin (s + 1) → ℤ) : ‖eta k x‖ ≤ 1 := by
    have hle : ‖eta k x‖ ^ 2 ≤ ∑ l, ‖eta l x‖ ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖eta l x‖) (Finset.mem_univ k)
    rw [hunit] at hle
    nlinarith only [hle, norm_nonneg (eta k x)]
  obtain ⟨k, l, htransfer⟩ := E.transfer_sample_correlation S sample j
    (fun u => f u * ∏ i, A i (sample u)) (fun u _ => hunit (sample u)) (by
      simpa only [mul_right_comm] using hcorr)
  let T := (E.selectedExpansion j k).test l
  let r := 3 * p + 2
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have h3pr : p + 2 * p ≤ r := by dsimp only [r]; linarith
  let F (u : Ω) := f u * star (eta k (sample u)) * ∏ i, A i (sample u)
  have hF : ∀ u ∈ S, ‖F u‖ ≤ 1 := by
    intro u hu
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_star, norm_prod]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) (hf u hu)).trans (heta k _))).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i _))
  have hT : T.ComplexityLE r := ((E.selectedExpansion j k).complexity l).mono hpr
  have hFcorr : Real.exp (-r) ≤ ‖𝔼 u ∈ S, F u * star (T.eval (sample u))‖ := by
    simpa only [F, T, mul_right_comm] using
      (Real.exp_le_exp.mpr (neg_le_neg h3pr)).trans htransfer
  obtain ⟨D, hD, hDind, H, _, hH, _, hfinal⟩ := habsorb T hT
    (Finset.univ : Finset Unit) Finset.univ_nonempty (fun _ => S) (fun _ _ => hS)
    (fun _ => sample) (fun _ => F) (fun _ _ u hu => hF u hu) (fun _ _ => hFcorr)
  obtain ⟨u, hu⟩ := hH
  have hcost : (r + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨k, (fun i x => A i x * D i x), ?_, ?_, ?_⟩
  · intro i x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i x)).trans (hD i x)
  · intro i x y hxy
    change A i x * D i x = A i y * D i y
    rw [hAind i x y hxy, hDind i x y hxy]
  · simpa only [F, Finset.prod_mul_distrib, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hfinal u hu)

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def mixedReflectionSource {n : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
    (c : ℤ) (a : Fin W.outputDim × Fin W.outputDim) (x : Fin (n + 2) → ℤ) : ℂ :=
  W.eval a.1 (mixedSlotInput (x 0) (c - x 0 - x 1) (fun j => x j.succ.succ)) *
    star (W.eval a.2 (mixedSlotInput (x 1) (c - x 0 - x 1) (fun j => x j.succ.succ)))

noncomputable def mixedReflectionTarget {n : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
    (c : ℤ) (a : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim))
    (x : Fin (n + 2) → ℤ) : ℂ :=
  W.eval a.1.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)) *
    star (W.eval a.2.1 (mixedSlotInput (x 1) (c - x 1) (fun j => x j.succ.succ))) *
    star (W.eval a.1.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ))) *
    W.eval a.2.2 (mixedSlotInput (x 1) (x 0) (fun j => x j.succ.succ))

theorem exists_mixed_reflected_factor_equivalence (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence (n + 1) ((p + C) ^ C)
        (fun i (x : Fin (n + 2) → ℤ) => W.eval i
          (mixedSlotInput (x 0) (c - x 0 - x 1) (fun j => x j.succ.succ)))
        (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval a.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)) *
            star (W.eval a.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ)))) := by
  obtain ⟨C, hC, hadd⟩ := exists_addition_equivalence
    (fun _ : MixedReplicatedIndex (n + 1) => 1)
  refine ⟨C, hC, ?_⟩
  intro p W c
  have hdegree : (∑ _ : MixedReplicatedIndex (n + 1), 1) - 1 = n + 1 := by
    have hc : Fintype.card (MixedReplicatedIndex (n + 1)) = n + 2 := replicatedMixed_card (n + 1)
    simp only [Finset.sum_const, Finset.card_univ, hc, smul_eq_mul, mul_one]
    omega
  have E := (hadd W (mixedReplica 0) rfl).affinePullbackHom
    (mixedReflectionLinear n) (mixedReflectionOffset n c)
  have hinput (x : Fin (n + 2) → ℤ) :
      (fun j => mixedReflectionOffset n c j + mixedReflectionLinear n j x) =
        mixedReflectionAffineInput n c x := rfl
  have E' : NativeIntegerVectorEquivalence (n + 1) ((p + C) ^ C)
      (fun i (x : Fin (n + 2) → ℤ) => W.eval i
        (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)))
      (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval a.1 (mixedSlotInput (x 0) (c - x 0 - x 1) (fun j => x j.succ.succ)) *
          W.eval a.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ))) := by
    simpa only [hdegree, coordinateSumVector, coordinateTensorVector,
      hinput, mixedReflectionInput_sum,
      mixedReflectionInput_left, mixedReflectionInput_right] using E
  refine ⟨E'.left_dimension, E'.right_dimension, ?_⟩
  intro i a
  obtain ⟨R⟩ := E'.symm.expansion (i, a.2) a.1
  have heq :
      (fun x : Fin (n + 2) → ℤ =>
        (W.eval i (mixedSlotInput (x 0) (c - x 0 - x 1) (fun j => x j.succ.succ)) *
          W.eval a.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ))) *
            star (W.eval a.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)))) =
      (fun x => W.eval i (mixedSlotInput (x 0) (c - x 0 - x 1) (fun j => x j.succ.succ)) *
        star (W.eval a.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)) *
          star (W.eval a.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ))))) := by
    funext x
    simp only [star_mul, star_star]
    ring
  exact ⟨heq ▸ R⟩

theorem exists_mixed_reflected_pair_equivalence (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence (n + 1) ((p + C) ^ C)
        (W.mixedReflectionSource c) (W.mixedReflectionTarget c) := by
  obtain ⟨a, _, hfactor⟩ := exists_mixed_reflected_factor_equivalence n
  obtain ⟨b, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have E := hfactor W c
  have F := (E.coordinatePullback (mixedExchangeCoordinate n)).conjugate
  have R := htensor hq E F
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have h0 : mixedExchangeCoordinate n 0 = 1 := rfl
  have h1 : mixedExchangeCoordinate n 1 = 0 := rfl
  have ht (i : Fin n) : mixedExchangeCoordinate n i.succ.succ = i.succ.succ := rfl
  have hsub (x : Fin (n + 2) → ℤ) : c - x 1 - x 0 = c - x 0 - x 1 := by abel
  unfold mixedReflectionSource mixedReflectionTarget
  simpa only [h0, h1, ht, hsub, star_mul, star_star, mul_assoc, mul_comm, mul_left_comm]
    using R.mono hcost

theorem mixed_reflection_target_unit {n : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
    (c : ℤ) (x : Fin (n + 2) → ℤ) :
    ∑ a, ‖W.mixedReflectionTarget c a x‖ ^ 2 = 1 := by
  have heq (a : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim)) :
      W.mixedReflectionTarget c a x =
        (W.eval a.1.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)) *
          star (W.eval a.1.2 (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ)))) *
        star (W.eval a.2.1 (mixedSlotInput (x 1) (c - x 1) (fun j => x j.succ.succ)) *
          star (W.eval a.2.2 (mixedSlotInput (x 1) (x 0) (fun j => x j.succ.succ)))) := by
    simp only [mixedReflectionTarget, star_mul, star_star]
    ring
  simp only [heq, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type,
    ← Finset.mul_sum, W.unit_eval, mul_one]

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_separated_family_correlation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ {J K : Type*} [Fintype J] [Fintype K]
        {chi : J → (Fin (s + 1) → ℤ) → ℂ} {eta : K → (Fin (s + 1) → ℤ) → ℂ},
      NativeIntegerVectorEquivalence s p chi eta →
      (∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) →
      ∀ {G Ω : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset Ω), (∀ h ∈ H, (S h).Nonempty) →
      ∀ (sample : G → Ω → Fin (s + 1) → ℤ) (f : G → Ω → ℂ),
      (∀ h ∈ H, ∀ u ∈ S h, ‖f h u‖ ≤ 1) →
      ∀ (j : J) (A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
      (∀ i x, ‖A i x‖ ≤ 1) →
      (∀ i x y, (∀ l, l ≠ i → x l = y l) → A i x = A i y) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 u ∈ S h, f h u * star (chi j (sample h u)) * ∏ i, A i (sample h u)‖) →
      ∃ (k : K) (B : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
        (∀ i x, ‖B i x‖ ≤ 1) ∧
        (∀ i x y, (∀ l, l ≠ i → x l = y l) → B i x = B i y) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 u ∈ S h, f h u * star (eta k (sample h u)) * ∏ i, B i (sample h u)‖ := by
  obtain ⟨a, _, habsorb⟩ := exists_absorb_missing_coordinate_error s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (2 * X + (3 * X + 2 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p hp J K _ _ chi eta E hunit G Ω H hH S hS sample f hf j A hA hAind hcorr
  classical
  let P := Σ k : K, Fin (E.selectedExpansion j k).count
  let rel (h : G) (_ : Unit) (c : P) : Prop :=
    Real.exp (-(p + 2 * p)) ≤ ‖𝔼 u ∈ S h,
      (f h u * ∏ i, A i (sample h u)) * star (eta c.1 (sample h u)) *
        star (((E.selectedExpansion j c.1).test c.2).eval (sample h u))‖
  have hchoice : ∀ h ∈ H, ∀ u, ∃ c, rel h u c := by
    intro h hh _
    obtain ⟨k, l, hl⟩ := E.transfer_sample_correlation (S h) (sample h) j
      (fun u => f h u * ∏ i, A i (sample h u)) (fun u _ => hunit (sample h u)) (by
        simpa only [mul_right_comm] using hcorr h hh)
    exact ⟨⟨k, l⟩, hl⟩
  have hcount : (Fintype.card P : ℝ) ≤ Real.exp (2 * p) := by
    change (Fintype.card (Σ k : K, Fin (E.selectedExpansion j k).count) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _k : K, Real.exp p := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [Fintype.card_fin] using (E.selectedExpansion j k).count_bound
      _ = (Fintype.card K : ℝ) * Real.exp p := by simp
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul_of_nonneg_right E.right_dimension (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, two_mul]
  obtain ⟨c, H₁, hsub₁, hH₁, hsize₁, hfixed⟩ :=
    exists_large_fixed_choices H hH rel hchoice hcount
  have hsize₁' : Real.exp (-(2 * p)) * (H.card : ℝ) ≤ (H₁.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize₁
  let T := (E.selectedExpansion j (c ()).1).test (c ()).2
  let r := 3 * p + 2
  let t := (r + a) ^ a
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have h3pr : p + 2 * p ≤ r := by dsimp only [r]; linarith
  have htotal : 2 * p + t ≤ (p + C) ^ C := by
    simpa [X, r, t, Polynomial.eval₂_pow] using hbudget p hp
  have htc : t ≤ (p + C) ^ C := by linarith
  have heta (x : Fin (s + 1) → ℤ) : ‖eta (c ()).1 x‖ ≤ 1 := by
    have hle : ‖eta (c ()).1 x‖ ^ 2 ≤ ∑ k, ‖eta k x‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖eta k x‖) (Finset.mem_univ _)
    rw [hunit] at hle
    nlinarith only [hle, norm_nonneg (eta (c ()).1 x)]
  let F (h : G) (u : Ω) := f h u * star (eta (c ()).1 (sample h u)) * ∏ i, A i (sample h u)
  have hF : ∀ h ∈ H₁, ∀ u ∈ S h, ‖F h u‖ ≤ 1 := by
    intro h hh u hu
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_star, norm_prod]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) (hf h (hsub₁ hh) u hu)).trans (heta _))).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i _))
  have hFcorr : ∀ h ∈ H₁, Real.exp (-r) ≤
      ‖𝔼 u ∈ S h, F h u * star (T.eval (sample h u))‖ := by
    intro h hh
    have ht := hfixed h hh ()
    dsimp only [rel] at ht
    simpa only [F, T, mul_right_comm] using
      (Real.exp_le_exp.mpr (neg_le_neg h3pr)).trans ht
  obtain ⟨D, hD, hDind, H₂, hsub₂, hH₂, hsize₂, hfinal⟩ := habsorb T
    (((E.selectedExpansion j (c ()).1).complexity (c ()).2).mono hpr)
    H₁ hH₁ S (fun h hh => hS h (hsub₁ hh)) sample F hF hFcorr
  refine ⟨(c ()).1, (fun i x => A i x * D i x), ?_, ?_, H₂, hsub₂.trans hsub₁, hH₂, ?_, ?_⟩
  · intro i x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i x)).trans (hD i x)
  · intro i x y hxy
    change A i x * D i x = A i y * D i y
    rw [hAind i x y hxy, hDind i x y hxy]
  · calc
      _ ≤ Real.exp (-(2 * p + t)) * (H.card : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htotal)) (Nat.cast_nonneg _)
      _ = Real.exp (-t) * (Real.exp (-(2 * p)) * (H.card : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-t) * (H₁.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsize₁' (Real.exp_nonneg _)
      _ ≤ _ := hsize₂
  · intro h hh
    simpa only [F, Finset.prod_mul_distrib, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg htc)).trans (hfinal h hh)

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def mixedAntisymmetric {n : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
    (a b : Fin W.outputDim) (x : Fin (n + 2) → ℤ) : ℂ :=
  W.eval a (mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ)) *
    star (W.eval b (mixedSlotInput (x 1) (x 0) (fun j => x j.succ.succ)))

theorem exists_mixed_reflection_weights {n : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
    (c : ℤ) (a : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim))
    (B : Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ)
    (hB : ∀ i x, ‖B i x‖ ≤ 1)
    (hBind : ∀ i x y, (∀ l, l ≠ i → x l = y l) → B i x = B i y) :
    ∃ C : Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ,
      (∀ i x, ‖C i x‖ ≤ 1) ∧
      (∀ i x y, (∀ l, l ≠ i → x l = y l) → C i x = C i y) ∧
      ∀ x, star (W.mixedReflectionTarget c a x) * (∏ i, B i x) =
        W.mixedAntisymmetric a.1.2 a.2.2 x * ∏ i, C i x := by
  classical
  let F (i : Fin 2) (x : Fin (n + 2) → ℤ) : ℂ :=
    Fin.cases
      (W.eval a.2.1 (mixedSlotInput (x 1) (c - x 1) (fun j => x j.succ.succ)))
      (fun _ => star (W.eval a.1.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ)))) i
  have hF0 (x : Fin (n + 2) → ℤ) : F 0 x =
      W.eval a.2.1 (mixedSlotInput (x 1) (c - x 1) (fun j => x j.succ.succ)) := rfl
  have hF1 (x : Fin (n + 2) → ℤ) : F 1 x =
      star (W.eval a.1.1 (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ))) := rfl
  have hF : ∀ i x, ‖F i x‖ ≤ 1 := by
    intro i x
    fin_cases i
    · exact W.norm_eval _ _
    · change ‖F 1 x‖ ≤ 1
      simpa only [hF1, norm_star] using W.norm_eval a.1.1
        (mixedSlotInput (x 0) (c - x 0) (fun j => x j.succ.succ))
  have hFind : ∀ i, ∃ k : Fin (n + 2), ∀ x y,
      (∀ l, l ≠ k → x l = y l) → F i x = F i y := by
    intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      intro x y hxy
      have ht : (fun j : Fin n => x j.succ.succ) = fun j => y j.succ.succ :=
        funext (fun j => hxy j.succ.succ (Fin.succ_ne_zero j.succ))
      change W.eval a.2.1 (mixedSlotInput (x 1) (c - x 1) _) =
        W.eval a.2.1 (mixedSlotInput (y 1) (c - y 1) _)
      rw [hxy 1 (Fin.succ_ne_zero (0 : Fin (n + 1))), ht]
    · refine ⟨1, ?_⟩
      intro x y hxy
      have hne (j : Fin n) : j.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro heq
        exact Fin.succ_ne_zero j (Fin.succ_injective (n + 1) heq)
      have ht : (fun j : Fin n => x j.succ.succ) = fun j => y j.succ.succ :=
        funext (fun j => hxy j.succ.succ (hne j))
      change star (W.eval a.1.1 (mixedSlotInput (x 0) (c - x 0) _)) =
        star (W.eval a.1.1 (mixedSlotInput (y 0) (c - y 0) _))
      rw [hxy 0 (Fin.succ_ne_zero (0 : Fin (n + 1))).symm, ht]
  obtain ⟨D, hD, hDind, hDprod⟩ := exists_missing_coordinate_product_factors F hF hFind
  refine ⟨(fun i x => B i x * D i x), ?_, ?_, ?_⟩
  · intro i x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB i x)).trans (hD i x)
  · intro i x y hxy
    change B i x * D i x = B i y * D i y
    rw [hBind i x y hxy, hDind i x y hxy]
  · intro x
    rw [Finset.prod_mul_distrib, hDprod]
    simp only [Fin.prod_univ_two, hF0, hF1,
      mixedReflectionTarget, mixedAntisymmetric, star_mul, star_star]
    ring

theorem exists_mixed_antisymmetric_family (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      (c : ℤ) (i j : Fin W.outputDim),
      ∀ {G Ω : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset Ω), (∀ h ∈ H, (S h).Nonempty) →
      ∀ (sample : G → Ω → Fin (n + 2) → ℤ) (f : G → Ω → ℂ),
      (∀ h ∈ H, ∀ u ∈ S h, ‖f h u‖ ≤ 1) →
      ∀ (A : Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ),
      (∀ k x, ‖A k x‖ ≤ 1) →
      (∀ k x y, (∀ l, l ≠ k → x l = y l) → A k x = A k y) →
      (∀ h ∈ H, Real.exp (-p) ≤ ‖𝔼 u ∈ S h,
        f h u * star (W.mixedReflectionSource c (i, j) (sample h u)) * ∏ k, A k (sample h u)‖) →
      ∃ (i' j' : Fin W.outputDim) (B : Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ),
        (∀ k x, ‖B k x‖ ≤ 1) ∧
        (∀ k x y, (∀ l, l ≠ k → x l = y l) → B k x = B k y) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 u ∈ S h, f h u * W.mixedAntisymmetric i' j' (sample h u) * ∏ k, B k (sample h u)‖ := by
  obtain ⟨a, _, hreflect⟩ := exists_mixed_reflected_pair_equivalence n
  obtain ⟨b, _, htransfer⟩ := exists_separated_family_correlation (n + 1)
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Q + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W c i j G Ω H hH S hS sample f hf A hA hAind hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  have E := hreflect W c
  obtain ⟨k, B, hB, hBind, H', hsub, hH', hsize, hBcorr⟩ := htransfer hr (E.mono hqr)
    (W.mixed_reflection_target_unit c) H hH S hS sample f hf (i, j) A hA hAind
    (fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans (hcorr h hh))
  obtain ⟨D, hD, hDind, hpoint⟩ := W.exists_mixed_reflection_weights c k B hB hBind
  have hcost : (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨k.1.2, k.2.2, D, hD, hDind, H', hsub, hH', ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost))
      (Nat.cast_nonneg _)).trans hsize
  · intro h hh
    have heq : (𝔼 u ∈ S h, f h u * star (W.mixedReflectionTarget c k (sample h u)) *
        ∏ l, B l (sample h u)) =
        𝔼 u ∈ S h, f h u * W.mixedAntisymmetric k.1.2 k.2.2 (sample h u) * ∏ l, D l (sample h u) := by
      apply Finset.expect_congr rfl
      intro u _
      rw [mul_assoc, hpoint, ← mul_assoc]
    rw [← heq]
    exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hBcorr h hh)

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_separated_correlation (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
        W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) = W.eval k x) →
      ∀ {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (sample : Ω → Fin (s + 1) → ℤ) (f : Ω → ℂ),
      (∀ u ∈ S, ‖f u‖ ≤ 1) →
      ∀ (j : Fin W.outputDim) (A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
      (∀ i x, ‖A i x‖ ≤ 1) →
      (∀ i x y, (∀ l, l ≠ i → x l = y l) → A i x = A i y) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S, f u * star (W.eval j
        (mixedReplicatedInput (sample u 0) (fun _ : Fin s => ∑ l : Fin s, sample u l.succ))) *
          ∏ i, A i (sample u)‖ →
      ∃ (a : Equiv.Perm (Fin s) → Fin W.outputDim)
        (B : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
        (∀ i x, ‖B i x‖ ≤ 1) ∧
        (∀ i x y, (∀ l, l ≠ i → x l = y l) → B i x = B i y) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 u ∈ S, f u * star (mixedPermutationProduct W.eval a (sample u)) *
            ∏ i, B i (sample u)‖ := by
  obtain ⟨a, _, hexpand⟩ := exists_mixed_permutation_partition_expansion s hs
  obtain ⟨b, _, htransfer⟩ := exists_separated_sample_correlation s
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Q + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W hsym Ω S hS sample f hf j A hA hAind hcorr
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  have E : NativeIntegerVectorEquivalence s q
      (fun i (x : Fin (s + 1) → ℤ) => W.eval i
        (mixedReplicatedInput (x 0) (fun _ : Fin s => ∑ l : Fin s, x l.succ)))
      (mixedAssignmentPartitionVector W.eval) := hexpand W hsym
  obtain ⟨k, B, hB, hBind, hBcorr⟩ := htransfer hr (E.mono hqr)
    (mixedAssignmentPartitionVector_unit W.eval W.unit_eval) S hS sample f hf j A hA hAind
    ((Real.exp_le_exp.mpr (neg_le_neg hpr)).trans hcorr)
  obtain ⟨D, hD, hDind, hDprod⟩ := W.exists_mixed_missing_factors (fun v => k (Sum.inr v))
  have hcost : (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨(fun e => k (Sum.inl e)), (fun i x => B i x * star (D i x)), ?_, ?_, ?_⟩
  · intro i x
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB i x)).trans (hD i x)
  · intro i x y hxy
    change B i x * star (D i x) = B i y * star (D i y)
    rw [hBind i x y hxy, hDind i x y hxy]
  · simp only [Finset.prod_mul_distrib, ← star_prod, hDprod]
    simpa only [mixedAssignmentPartitionVector, star_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hBcorr

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators Classical

theorem exists_mixed_sum_antisymmetric_correlation (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      {N : ℕ} [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (i : Fin W.outputDim) (A : Fin (n + 2) → (Fin (n + 2) → ZMod N) → ℂ),
      (∀ j x, ‖A j x‖ ≤ 1) → (∀ j, MissesBoxCoordinate (A j) j) →
      Real.exp (-p) ≤ ‖𝔼 u : Fin n → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
        f (m + h + ∑ j, u j) * star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
          ∏ j, A j (Fin.cons h (Fin.cons m u))‖ →
      ∃ (j k : Fin W.outputDim) (B : Fin (n + 2) → (Fin (n + 2) → ℤ) → ℂ),
        (∀ j x, ‖B j x‖ ≤ 1) ∧
        (∀ j x y, (∀ l, l ≠ j → x l = y l) → B j x = B j y) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 u : Fin n → ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
            W.mixedAntisymmetric j k
                (Fin.cons (h.val : ℤ) (Fin.cons (h'.val : ℤ) (fun l => (u l).val))) *
              ∏ l, B l (Fin.cons (h.val : ℤ) (Fin.cons (h'.val : ℤ) (fun j => (u j).val)))‖ := by
  obtain ⟨b, _, htransfer⟩ := exists_mixed_antisymmetric_family n
  let X : Polynomial ℕ := Polynomial.X
  let R := X + Polynomial.C (2 * 2 ^ (n + 1)) * X + 12
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W N _ f hf i A hA hmiss hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := 2 * ((2 ^ (n + 1) : ℕ) : ℝ) * p + 10
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  let K (_ : Unit) (h m : ℤ) (u : Fin n → ℤ) := star (W.eval i (mixedSlotInput h m u))
  have hK : ∀ t h m u, ‖K t h m u‖ ≤ 1 := by
    intro t h m u
    simpa only [K, norm_star] using W.norm_eval i (mixedSlotInput h m u)
  obtain ⟨z, carry, D, hD, hDind, hreflect⟩ := exists_cyclic_mixed_reflection n hp K hK
    (fun _ => f) (fun _ => hf) (fun _ => A) (fun _ => hA) (fun _ => hmiss) (by
      simpa only [K, Fintype.expect_const] using hcorr)
  let c : ℤ := z.val + (carry.val : ℤ) * N
  let V := W.mono hpr
  let sample (t : (Fin n → ZMod N) × (ZMod N × ZMod N)) : Fin (n + 2) → ℤ :=
    Fin.cons (t.2.1.val : ℤ) (Fin.cons (t.2.2.val : ℤ) (fun l => (t.1 l).val))
  have hpoint (u : Fin n → ZMod N) (h h' : ZMod N) :
      star (V.mixedReflectionSource c (i, i) (sample (u, (h, h')))) =
        K () h.val (c - h.val - h'.val) (fun l => (u l).val) *
          star (K () h'.val (c - h.val - h'.val) (fun l => (u l).val)) := by
    change star (W.eval i (mixedSlotInput (h.val : ℤ) (c - h.val - h'.val) (fun l => (u l).val)) *
      star (W.eval i (mixedSlotInput (h'.val : ℤ) (c - h.val - h'.val) (fun l => (u l).val)))) =
        star (W.eval i (mixedSlotInput (h.val : ℤ) (c - h.val - h'.val) (fun l => (u l).val))) *
          star (star (W.eval i (mixedSlotInput (h'.val : ℤ) (c - h.val - h'.val) (fun l => (u l).val))))
    simp only [star_mul, star_star]
    exact mul_comm _ _
  have hsource : Real.exp (-r) ≤
      ‖𝔼 t : (Fin n → ZMod N) × (ZMod N × ZMod N),
        star (V.mixedReflectionSource c (i, i) (sample t)) * ∏ l, D () l (sample t)‖ := by
    simp_rw [expect_prod_split, hpoint]
    simpa only [Fintype.univ_unit, Finset.expect_singleton, sample, c] using
      (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans hreflect
  obtain ⟨j, k, B, hB, hBind, H, _, hH, _, hfinal⟩ := htransfer V c i i
    (Finset.univ : Finset Unit) Finset.univ_nonempty
    (fun _ => (Finset.univ : Finset ((Fin n → ZMod N) × (ZMod N × ZMod N))))
    (fun _ _ => Finset.univ_nonempty) (fun _ => sample) (fun _ _ => (1 : ℂ))
    (fun _ _ _ _ => by norm_num) (D ()) (hD ()) (hDind ())
    (fun _ _ => by simpa only [one_mul] using hsource)
  obtain ⟨t, ht⟩ := hH
  have hcost : (r + b) ^ b ≤ (p + C) ^ C := by
    convert hbudget p hp using 1
    simp [X, R, r, q, Polynomial.eval₂_pow, Nat.cast_mul]
    ring
  have hmono (x : Fin (n + 2) → ℤ) :
      V.mixedAntisymmetric j k x = W.mixedAntisymmetric j k x := rfl
  simp_rw [hmono] at hfinal
  refine ⟨j, k, B, hB, hBind, ?_⟩
  simpa only [expect_prod_split, sample, one_mul] using
    (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hfinal t ht)

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticPairCorrelator
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_antisymmetric_anchor_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (i j : Fin W.outputDim) (a : Fin 2 → ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
        (boxAnchorFactor (W.antisymmetricKernel i j) a)) := by
  obtain ⟨A, _, hslice⟩ := exists_antisymmetric_coordinate_slice
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let R := Q + (Q + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j a
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A
  let r := q + (q + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hqr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hbr : (q + B) ^ B ≤ r := le_add_of_nonneg_left hq
  obtain ⟨Ex⟩ := hslice W i j 0 (a 1)
  obtain ⟨Ey⟩ := hslice W i j 1 (a 0)
  change NativeIntegerExpansion (fun _ : Unit => 1) 1 q
    (fun x => W.antisymmetricKernel i j (x ()) (a 1)) at Ex
  change NativeIntegerExpansion (fun _ : Unit => 1) 1 q
    (fun x => W.antisymmetricKernel i j (a 0) (x ())) at Ey
  let Ex' := Ex.linearPullbackHom (fun _ : Unit =>
    ({ toFun := fun z : Fin 2 → ℤ => z 0, map_zero' := rfl, map_add' := fun _ _ => rfl }))
  let Ey' := Ey.linearPullbackHom (fun _ : Unit =>
    ({ toFun := fun z : Fin 2 → ℤ => z 1, map_zero' := rfl, map_add' := fun _ _ => rfl }))
  have Ec : NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q
      (fun _ => W.antisymmetricKernel i j (a 0) (a 1)) := by
    simpa [integerAffineMap] using Ex.affinePullback
      (fun (_ : Unit) (_ : Fin 2) => (0 : ℤ)) (fun _ => a 0)
  obtain ⟨E⟩ := hmul hq Ey'.conjugate Ex'.conjugate
  obtain ⟨F⟩ := hmul hr (E.mono hbr) (Ec.mono hqr)
  have hcost : (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [R, Q, X, r, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨F.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def NativeIntegerExpansion.boxSlice {s : ℕ} {p : ℝ}
    {F : (Fin 4 → ℤ) → ℂ} (E : NativeIntegerExpansion (fun _ : Fin 4 => 1) s p F)
    (a : Fin 2 → ℤ) : NativeIntegerExpansion (fun _ : Fin 2 => 1) s p
      (fun z => F (Erdos3.boxSlice a z)) := by
  let A : Fin 4 → Fin 2 → ℤ := ![![1, 0], ![0, 0], ![0, 1], ![0, 0]]
  let b : Fin 4 → ℤ := ![0, a 0, 0, a 1]
  have hmap (z : Fin 2 → ℤ) : integerAffineMap A b z = Erdos3.boxSlice a z := by
    funext i
    fin_cases i <;> norm_num [A, b, integerAffineMap, Erdos3.boxSlice, Fin.sum_univ_two]
  have heq : (fun z => F (integerAffineMap A b z)) = (fun z => F (Erdos3.boxSlice a z)) := by
    funext z
    rw [hmap]
  exact heq ▸ E.affinePullback A b

theorem exists_antisymmetric_pair_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      {N : ℕ} [NeZero N] (i j : Fin W.outputDim) (F : (Fin 4 → ℤ) → ℂ),
      0 ≤ q → NativeIntegerExpansion (fun _ : Fin 4 => 1) 1 q F →
      ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
      δ ≤ (finiteBoxCorrelation (fun x y : ZMod N =>
        W.antisymmetricKernel i j (x.val : ℤ) (y.val : ℤ))).re →
      (𝔼 x : Fin 4 → ZMod N,
        ‖W.antisymmetricBoxValue i j (fun k => ((x k).val : ℤ)) -
          F (fun k => ((x k).val : ℤ))‖) ≤ ε →
      ∃ D G : (Fin 2 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C) D) ∧
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C) G) ∧
        (∀ z, ‖D z‖ ≤ 1) ∧
        δ ^ 2 / 2 ≤ (𝔼 z : Fin 2 → ZMod N, ‖D (fun k => ((z k).val : ℤ))‖ ^ 2) ∧
        δ ^ 2 / 2 ≤ (𝔼 z : Fin 2 → ZMod N,
          ‖W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ) *
            D (fun k => ((z k).val : ℤ))‖ ^ 2) ∧
        (𝔼 z : Fin 2 → ZMod N,
          ‖W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ) *
              D (fun k => ((z k).val : ℤ)) - G (fun k => ((z k).val : ℤ))‖) ≤
          2 * ε / δ ^ 2 := by
  obtain ⟨A, _, hanchor⟩ := NativeMultidegreeNilcharacter.exists_antisymmetric_anchor_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + Polynomial.C A) ^ A + X)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ i j F hq EF δ ε hδ hε hbias herr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let K := fun x y : ZMod N => W.antisymmetricKernel i j (x.val : ℤ) (y.val : ℤ)
  let Fc := fun x : Fin 4 → ZMod N => F (fun k => ((x k).val : ℤ))
  obtain ⟨a, hmass, henergy, herror⟩ := exists_box_anchor_approximation K
    (fun x y => W.antisymmetricKernel_norm i j _ _) Fc hδ hε hbias herr
  let b : Fin 2 → ℤ := fun k => ((a k).val : ℤ)
  let D := boxAnchorFactor (W.antisymmetricKernel i j) b
  let G := fun z : Fin 2 → ℤ => F (boxSlice b z)
  obtain ⟨ED⟩ := hanchor W i j b
  have hsum : (p + q + A) ^ A + (p + q) ≤ (p + q + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  have hDb : (p + A) ^ A ≤ (p + q + C) ^ C := by
    have hmono : (p + A) ^ A ≤ (p + q + A) ^ A := by gcongr; linarith
    exact hmono.trans ((le_add_of_nonneg_right (add_nonneg hp hq)).trans hsum)
  have hGb : q ≤ (p + q + C) ^ C := by
    have hpow : 0 ≤ (p + q + A) ^ A := by positivity
    linarith
  have hcan (z : Fin 2 → ZMod N) :
      (fun k => ((boxSlice a z k).val : ℤ)) = boxSlice b (fun k => ((z k).val : ℤ)) := by
    funext k
    fin_cases k <;> rfl
  refine ⟨D, G, ⟨ED.mono hDb⟩, ⟨(EF.boxSlice b).mono hGb⟩, ?_, hmass, henergy, ?_⟩
  · exact boxAnchorFactor_norm_le_one _ (W.antisymmetricKernel_norm i j) b
  · simpa only [Fc, hcan, K, D, G, boxAnchorFactor, b] using herror

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_antisymmetric_pair_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
        {N : ℕ} [NeZero N] (i j : Fin W.outputDim),
      Real.exp (-p) ≤ (finiteBoxCorrelation (fun x y : ZMod N =>
        star (W.evalCyclic N i (correlationInput x y)) *
          W.evalCyclic N j (correlationInput y x))).re →
      Nonempty (NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))) := by
  obtain ⟨A, _, hanchor⟩ := NativeMultidegreeNilcharacter.exists_antisymmetric_anchor_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p hp W N _ i j hbox
  let K (x y : ZMod N) := W.antisymmetricKernel i j (x.val : ℤ) (y.val : ℤ)
  have hbias : Real.exp (-p) ≤ (finiteBoxCorrelation K).re := by
    simpa only [K, W.antisymmetricKernel_cyclic] using hbox
  obtain ⟨a, ha⟩ := exists_box_anchor_correlation K
  obtain ⟨E⟩ := hanchor W i j (fun k => ((a k).val : ℤ))
  have hcorr : Real.exp (-p) ≤ ‖𝔼 z : Fin 2 → ZMod N,
      W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ) *
        star (star (boxAnchorFactor (W.antisymmetricKernel i j)
          (fun k => ((a k).val : ℤ)) (fun k => ((z k).val : ℤ))))‖ := by
    simpa only [K, boxAnchorFactor, star_star] using hbias.trans ha
  obtain ⟨V⟩ := NativeSampleCorrelation.exists_of_expansion E.conjugate hp hcorr
  have hcost : p + (p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨V.mono hcost⟩

end Erdos3

end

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

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def pairComponent (out : Fin W.outputDim) (a b : Fin 2) :
    W.model.Niltest (fun _ : Fin 2 => 1) :=
  (W.component out).linearPullbackHom
    ![{ toFun := fun n => n a, map_zero' := rfl, map_add' := fun _ _ => rfl },
      { toFun := fun n => n b, map_zero' := rfl, map_add' := fun _ _ => rfl }]

theorem pairComponent_eval (out : Fin W.outputDim) (a b : Fin 2) (n : Fin 2 → ℤ) :
    (W.pairComponent out a b).eval n = W.eval out (correlationInput (n a) (n b)) := by
  rw [pairComponent, Niltest.eval_linearPullbackHom, component_eval]
  apply congrArg (W.eval out)
  funext k
  fin_cases k <;> rfl

theorem pairComponent_vertical (out : Fin W.outputDim) (a b : Fin 2)
    (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
    (x : W.model.Space) :
    (W.pairComponent out a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (W.pairComponent out a b).observable x :=
  W.vertical.vertical out z (by rwa [W.multi.realSubgroup_top]) x

end NativeMultidegreeNilcharacter

def antisymmetricPairBudget (p q : ℝ) : ℝ := p + q + raisedNiltestBudget (p + q) + 4

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))

abbrev AntisymmetricPairAlgebra :=
  ∀ k : Option (Fin 2), optionLieSpace V.L (fun _ : Fin 2 => W.L) k

noncomputable def antisymmetricPairModels : ∀ k : Option (Fin 2),
    RationalFilteredNilmanifold (optionLieSpace V.L (fun _ : Fin 2 => W.L) k)
      (∑ l, mixedCorrelationDegree 1 l) (optionDimension V.dim (fun _ : Fin 2 => W.dim) k) :=
  optionFactors (V.model.raiseStep (by decide)) (fun _ : Fin 2 => W.model)

noncomputable def antisymmetricPairTests :
    ∀ k, (V.antisymmetricPairModels k).Niltest (fun _ : Fin 2 => 1)
  | none => (V.test.raiseStep (by decide)).conjugate
  | some k => ![(W.pairComponent i 0 1).conjugate, W.pairComponent j 1 0] k

noncomputable def antisymmetricPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![-W.vertical.frequency, W.vertical.frequency] k

theorem antisymmetricPairTests_eval (n : Fin 2 → ℤ) :
    (∏ k, (V.antisymmetricPairTests k).eval n) =
      W.antisymmetricKernel i j (n 0) (n 1) * star (V.test.eval n) := by
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change (V.test.raiseStep (by decide : 1 ≤ ∑ l, mixedCorrelationDegree 1 l)).conjugate.eval n *
    ((W.pairComponent i 0 1).conjugate.eval n * (W.pairComponent j 1 0).eval n) = _
  rw [Niltest.eval_conjugate, Niltest.raiseStep_eval, Niltest.eval_conjugate,
    W.pairComponent_eval, W.pairComponent_eval]
  unfold NativeMultidegreeNilcharacter.antisymmetricKernel
  ring

theorem antisymmetricPairTests_vertical (k : Option (Fin 2))
    (z : (V.antisymmetricPairModels k).RealGroup)
    (hz : z ∈ (V.antisymmetricPairModels k).filtration.realification.subgroup
      (∑ l, mixedCorrelationDegree 1 l))
    (x : (V.antisymmetricPairModels k).Space) :
    (V.antisymmetricPairTests k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.antisymmetricPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.antisymmetricPairTests k).observable x := by
  cases k with
  | none =>
    exact V.test.conjugate.raiseStep_top_vertical
      (by decide : 1 < ∑ l, mixedCorrelationDegree 1 l) z hz x
  | some k =>
    fin_cases k
    · exact Niltest.conjugate_vertical _ _ (W.pairComponent_vertical i 0 1) z hz x
    · exact W.pairComponent_vertical j 1 0 z hz x

include V in
theorem antisymmetricPairBudget_four_le : 4 ≤ antisymmetricPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  unfold antisymmetricPairBudget raisedNiltestBudget
  nlinarith [sq_nonneg (p + q + 2)]

theorem antisymmetricPairTests_complexity (k : Option (Fin 2)) :
    (V.antisymmetricPairTests k).ComplexityLE (antisymmetricPairBudget p q) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpq : 0 ≤ p + q := add_nonneg hp hq
  have hr : 0 ≤ raisedNiltestBudget (p + q) := hpq.trans (le_raisedNiltestBudget _)
  cases k with
  | none =>
    exact (V.test.raiseStep_complexity (by decide) hpq
      (V.complexity.mono (le_add_of_nonneg_left hp))).mono
        (by unfold antisymmetricPairBudget; linarith)
  | some k =>
    have hcost : p + 4 ≤ antisymmetricPairBudget p q := by
      unfold antisymmetricPairBudget
      linarith
    fin_cases k
    · exact (W.component_complexity i).mono hcost
    · exact (W.component_complexity j).mono hcost

end NativeSampleCorrelation

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_pair_correlator :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ i' j' : Fin M.outputDim,
                Nonempty (NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
                  Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
                  (fun z => M.antisymmetricKernel i' j' ((z 0).val : ℤ) ((z 1).val : ℤ))) := by
  obtain ⟨A, _, hbox⟩ := exists_quadratic_antisymmetric_box
  obtain ⟨B, _, hpair⟩ := exists_antisymmetric_pair_correlation
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : q + (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (q + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hq).trans hcost
  obtain ⟨H, hH, hdense, M, i, hcorr, i', j', hbias⟩ := hbox hp f hf hG
  obtain ⟨V⟩ := hpair hq M i' j' hbias
  exact ⟨q, hq, hqC, H, hH, hdense, M, i, hcorr, i', j', ⟨V.mono hBC⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SharedFreeAffineOrbitFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

theorem affine_petal_decomposition
    {μ ι V : Type*} [Fintype μ] [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (b : Basis μ ℚ V) (U : Submodule ℚ V) (K : Submodule ℚ (Fin 4 → V))
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (ι → ℚ)) (hker : LinearMap.ker ℓ = K)
    (σ : (ι → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] V))
    (hσU : ∀ y, σ y ∈ U.baseChange ℝ)
    (hσ : ∀ w ∈ U.baseChange ℝ,
      realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0))
          (σ (realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) w)) =
        realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) w)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y, ‖(b.baseChange ℝ).equivFun (σ y)‖ ≤ C * ‖y‖)
    {l m : ℕ} (hgrid : ∀ y ∈ realDenominatorGrid l,
      (b.baseChange ℝ).equivFun (σ y) ∈ realDenominatorGrid m)
    {r : ℕ} (α : ι → ℝ) (β : Fin r → ι → ℝ) (x : Fin r → ℤ)
    (w : ℝ ⊗[ℚ] V) (hw : w ∈ U.baseChange ℝ) (q : ι → ℝ)
    (hq : q ∈ realDenominatorGrid l) {ε : ℝ}
    (he : ‖realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) w -
      (α + ∑ j, (x j : ℝ) • β j) - q‖ ≤ ε) :
    ∃ E Q P : ℝ ⊗[ℚ] V, E ∈ U.baseChange ℝ ∧ Q ∈ U.baseChange ℝ ∧
      P ∈ (fourPetalSpace U K).baseChange ℝ ∧
      w = (σ α + ∑ j, (x j : ℝ) • σ (β j)) + E + Q + P ∧
      ‖(b.baseChange ℝ).equivFun E‖ ≤ C * ε ∧
      (b.baseChange ℝ).equivFun Q ∈ realDenominatorGrid m := by
  let φ := ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)
  let a := realifyCoordinateMap φ w
  let e := a - (α + ∑ j, (x j : ℝ) • β j) - q
  let P := w - σ a
  have hPU : P ∈ U.baseChange ℝ := (U.baseChange ℝ).sub_mem hw (hσU a)
  have hzero : realifyCoordinateMap φ P = 0 := by
    change realifyCoordinateMap φ (w - σ a) = 0
    rw [map_sub, hσ w hw, sub_self]
  have hP : P ∈ (fourPetalSpace U K).baseChange ℝ := by
    apply (mem_real_petal_annihilator_iff U K ℓ hker P).mpr
    refine ⟨hPU, fun j => ?_⟩
    exact congrFun hzero j
  refine ⟨σ e, σ q, P, hσU e, hσU q, hP, ?_, ?_, hgrid q hq⟩
  · dsimp [P, e]
    simp only [map_sub, map_add, map_sum, map_smul]
    abel
  · exact (hbound e).trans (mul_le_mul_of_nonneg_left he hC)

end Erdos3

end

section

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

theorem exists_shared_free_affine_recovery
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∃ (n : Fin s → ℕ)
        (ℓ : ∀ d : Fin s, (Fin 4 → D.CoefficientFreeLieAlgebra) →ₗ[ℚ] (Fin (n d) → ℚ))
        (m : Fin s → ℕ),
        (∀ d, n d ≤ 4 * finrank ℚ D.CoefficientFreeLieAlgebra ∧
          Function.Surjective (ℓ d) ∧ LinearMap.ker (ℓ d) =
            fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
              (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩) ∧
          (∀ k i j, rationalLogHeight (ℓ d (LinearMap.single ℚ
            (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) k (E.basis i)) j) ≤
              fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P')) ∧
          0 < m d ∧ (m d : ℝ) ≤ Real.exp Λ) ∧
        let a := fun h (d : Fin s) => realifyCoordinateMap
          ((ℓ d).comp (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0))
          (coefficients (v h).log (Finsupp.single () (d.val + 1)))
        let n₀ := Fintype.card (Σ d : Fin s, Fin (n d))
        (n₀ : ℝ) ≤ 4 * (s : ℝ) * P' ∧
        ∃ J ⊆ H', J.Nonempty ∧
          Real.exp (-Λ) * H'.card ≤ (J.card : ℝ) ∧
          ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N)
            (h₀ : ZMod N) (α : ∀ d, Fin (n d) → ℝ) (β : Fin r₀ → ∀ d, Fin (n d) → ℝ),
            (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧
            (∀ d i, α d i ∈ Set.Ico (0 : ℝ) (1 / m d)) ∧
            (∀ j d i, β j d i ∈ Set.Ico (0 : ℝ) (1 / m d)) ∧
            ∀ h ∈ J, ∃ x : Fin r₀ → ℤ,
              (∀ j, |x j| ≤ (R₀ j : ℤ)) ∧ h = h₀ + η x ∧
              ∀ d, ∃ q ∈ realDenominatorGrid (m d),
                ‖a h d - (α d + ∑ j, (x j : ℝ) • β j d) - q‖ ≤
                  Real.exp Λ / (N : ℝ) ^ (d.val + 1) := by
  intro B Λ
  classical
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let z₀ := 8 * sharedRefinementInputBudget s P' + 1
  let A := sharedFreeEquationInputBudget s Q P'
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hbudget₀ := (sharedFreeAffineConstant_spec s).2 Q P' hQ hQP' hP' 0
    (by simpa only [Nat.cast_zero] using
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg s)) hP')
  have hcut := sharedFreeRecoveryThreshold_spec s hQ hP' N
    ((Real.exp_le_exp.mpr hbudget₀.1).trans hN)
  have hcoeff := sharedFreeRecoveryThreshold_coefficient_bounds s hQ hP'
  obtain ⟨D₁, hsub, hspaces, hblocks⟩ :=
    D.exists_controlled_shared_free_equations E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hcut.1
  choose n hn ℓ hsurj hker hheight m hm hmA hnear using hblocks
  have hdenom (d : Fin s) : (m d : ℝ) ≤ Real.exp Λ :=
    (hmA d).trans (Real.exp_le_exp.mpr (hcoeff.1.trans hbudget₀.1))
  have hnum : 2 * (Real.exp ((A + 2) ^ 3) *
      (Real.exp z₀ + Real.exp ((z₀ + 2) ^ 3 + (z₀ + 2) ^ 18 + z₀))) ≤ Real.exp Λ :=
    hcoeff.2.trans (Real.exp_le_exp.mpr hbudget₀.1)
  let a := fun h (d : Fin s) => realifyCoordinateMap
    ((ℓ d).comp (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0))
    (coefficients (v h).log (Finsupp.single () (d.val + 1)))
  let c := fun d : Fin s => realifyCoordinateMap ((ℓ d).comp (fourDiagonalMap (R := ℚ)))
    (coefficients ξ.log (Finsupp.single () (d.val + 1)))
  let ε := fun d : Fin s => Real.exp ((A + 2) ^ 3) *
    ((Real.exp z₀ + Real.exp ((z₀ + 2) ^ 3 + (z₀ + 2) ^ 18 + z₀)) / (N : ℝ) ^ (d.val + 1))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hε : ∀ d, 0 < ε d := by intro d; dsimp [ε]; positivity
  have hsmall : ∀ d, 2 * (m d : ℝ) * ε d ≤ 1 := by
    intro d
    exact hcut.2 (m d) (d.val + 1) (by omega) (hmA d)
  have hnear' : ∀ t ∈ D₁.quadruples, ∀ d, ∃ q ∈ realDenominatorGrid (m d),
      ‖c d + (a (rankQuadrupleParameters t 1) d + a (rankQuadrupleParameters t 2) d -
        a (rankQuadrupleParameters t 0) d - a (rankQuadrupleParameters t 3) d) - q‖ ≤ ε d := by
    intro t ht d
    simpa only [a, c, ε, monomialScale, Finsupp.prod_single_index, pow_zero] using hnear d t ht
  have hdim : (Fintype.card (Σ d : Fin s, Fin (n d)) : ℝ) ≤ 4 * (s : ℝ) * P' := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp only [Fintype.card_fin]
    calc
      (∑ d : Fin s, (n d : ℝ)) ≤ ∑ _d : Fin s, 4 * P' := by
        apply Finset.sum_le_sum
        intro d _hd
        have hnR := (Nat.cast_le (α := ℝ)).mpr (hn d)
        simp only [Nat.cast_mul, Nat.cast_ofNat] at hnR
        exact hnR.trans (mul_le_mul_of_nonneg_left (hT.1.1.trans hQP') (by norm_num))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨D₁, hsub, hspaces, n, ℓ, m, ?_, hdim, ?_⟩
  · intro d
    exact ⟨hn d, hsurj d, hker d, hheight d, hm d, hdenom d⟩
  · obtain ⟨J, hJH, hJ, hsize, r₀, R₀, η, h₀, α, β, hrank, hproper, hα, hβ, hrepr⟩ :=
      D₁.degreewise_proper_affine_recovery hB a c m hm ε hε hsmall hnear'
    have hbudget := sharedFreeAffineConstant_proper_spec s hP' _ hdim
    refine ⟨J, hJH, hJ, ?_, r₀, R₀, η, h₀, α, β, hrank.trans hbudget.2.2, hproper, hα, hβ, ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hbudget.1)) (Nat.cast_nonneg _)).trans hsize
    · intro h hh
      obtain ⟨x, hx, hspace, herr⟩ := hrepr h hh
      refine ⟨x, hx, hspace, ?_⟩
      intro d
      obtain ⟨q, hq, he⟩ := herr d
      refine ⟨q, hq, he.trans ?_⟩
      simpa only [ε, mul_div_assoc] using
        div_le_div_of_nonneg_right hnum (pow_nonneg (Nat.cast_nonneg N) (d.val + 1))

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def sharedFreePetalLiftInput (s : ℕ) (q p : ℝ) : ℝ :=
  4 * p + fourRefinementAnnihilatorBudget (q + coefficientFourHeightBudget p) +
    (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s

noncomputable def sharedFreePetalLiftBudget (s : ℕ) (q p : ℝ) : ℝ :=
  let t := (sharedFreePetalLiftInput s q p + 2) ^ 4 + 1
  (t + 2) ^ 3 + (t + 2) ^ 36 + (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s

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

theorem exists_shared_free_affine_petal
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let L := sharedFreePetalLiftBudget s Q P'
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-Λ) * H'.card ≤ (J.card : ℝ) ∧
        ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
          (m : Fin s → ℕ) (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
          (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
          (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ (∀ d, 0 < m d ∧ (m d : ℝ) ≤ Real.exp L) ∧
          (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp L) ∧
          (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp L) ∧
          ∀ h ∈ J, ∃ x : Fin r₀ → ℤ,
            (∀ j, |x j| ≤ (R₀ j : ℤ)) ∧ h = h₀ + η x ∧
            ∀ d, ∃ e q u : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra,
              e ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
              q ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
              u ∈ (fourPetalSpace (D.dependentFreeSpan d)
                (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                  (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ ∧
              coefficients (v h).log (Finsupp.single () (d.val + 1)) =
                (α d + ∑ j, (x j : ℝ) • β j d) + e + q + u ∧
              ‖(E.basis.baseChange ℝ).equivFun e‖ ≤ Real.exp L / (N : ℝ) ^ (d.val + 1) ∧
              (E.basis.baseChange ℝ).equivFun q ∈ realDenominatorGrid (m d) := by
  intro B Λ L
  classical
  obtain ⟨D₁, hsub, hspaces, n, ℓ, l, hdata, _hdim, J, hJH, hJ, hcard,
      r₀, R₀, η, h₀, α, β, hrank, hproper, hα, hβ, hrepr⟩ :=
    D.exists_shared_free_affine_recovery E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  let A := sharedFreePetalLiftInput s Q P'
  let t := (A + 2) ^ 4 + 1
  let C := (t + 2) ^ 3 + (t + 2) ^ 18
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have ha : 0 ≤ fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P') :=
    fourRefinementAnnihilatorBudget_nonneg (add_nonneg hQ (coefficientFourHeightBudget_nonneg hP'))
  have hA : 0 ≤ A := by dsimp [A, sharedFreePetalLiftInput]; positivity
  have h4A : 4 * P' ≤ A := by dsimp [A, sharedFreePetalLiftInput]; linarith
  have hPA : P' ≤ A := by linarith
  have hQA : Q ≤ A := hQP'.trans hPA
  have hΛA : Λ ≤ A := by dsimp [A, sharedFreePetalLiftInput]; linarith
  have haA : fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P') ≤ A := by
    dsimp [A, sharedFreePetalLiftInput]
    linarith
  have hsections (d : Fin s) :
      ∃ (σ : (Fin (n d) → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)) (m : ℕ),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((t + 2) ^ 3 + (t + 2) ^ 36) ∧
        (∀ y, σ y ∈ (D.dependentFreeSpan d).baseChange ℝ) ∧
        (∀ w ∈ (D.dependentFreeSpan d).baseChange ℝ,
          realifyCoordinateMap ((ℓ d).comp (LinearMap.single ℚ
            (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0))
              (σ (realifyCoordinateMap ((ℓ d).comp (LinearMap.single ℚ
                (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0)) w)) =
            realifyCoordinateMap ((ℓ d).comp (LinearMap.single ℚ
              (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0)) w) ∧
        (∀ y, ‖(E.basis.baseChange ℝ).equivFun (σ y)‖ ≤ Real.exp C * ‖y‖) ∧
        ∀ y ∈ realDenominatorGrid (l d),
          (E.basis.baseChange ℝ).equivFun (σ y) ∈ realDenominatorGrid m := by
    obtain ⟨c, hc⟩ := D.exists_dependentFreeSpan_basis E.basis F (by omega) d
    obtain ⟨hn, _hsurj, _hker, hheight, hl, hlΛ⟩ := hdata d
    have hcspan : Submodule.span ℚ (Set.range (fun j => (c j : D.CoefficientFreeLieAlgebra))) =
        D.dependentFreeSpan d := by
      change Submodule.span ℚ (Set.range ((D.dependentFreeSpan d).subtype ∘ c)) = _
      rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top, Submodule.range_subtype]
    apply exists_logHeight_subspace_image_section E.basis (D.dependentFreeSpan d)
      (fun j => (c j : D.CoefficientFreeLieAlgebra)) hcspan
      ((ℓ d).comp (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0))
      (l d) hl hA
    · simpa only [Fintype.card_fin] using (hT.1.1.trans hQP').trans hPA
    · have hnR := (Nat.cast_le (α := ℝ)).mpr hn
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hnR
      have hdim := mul_le_mul_of_nonneg_left (hT.1.1.trans hQP') (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [Fintype.card_fin] using hnR.trans (hdim.trans h4A)
    · have hcR : (finrank ℚ (D.dependentFreeSpan d) : ℝ) ≤
          finrank ℚ D.CoefficientFreeLieAlgebra := by
        exact_mod_cast Submodule.finrank_le (D.dependentFreeSpan d)
      simpa only [Fintype.card_fin] using hcR.trans ((hT.1.1.trans hQP').trans hPA)
    · intro j i
      exact (hc j i).trans hQA
    · intro i j
      exact (hheight 0 i j).trans haA
    · exact hlΛ.trans (Real.exp_le_exp.mpr hΛA)
  choose σ m hm hmb hσU hσfix hσnorm hσgrid using hsections
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h18 : (t + 2) ^ 18 ≤ (t + 2) ^ 36 := pow_le_pow_right₀ (by linarith) (by decide)
  have hL : L = (t + 2) ^ 3 + (t + 2) ^ 36 + Λ := rfl
  have hCL : C + Λ ≤ L := by dsimp [C]; rw [hL]; linarith
  have hCL' : C ≤ L := (le_add_of_nonneg_right hΛ).trans hCL
  have hunit (d : Fin s) (y : Fin (n d) → ℝ)
      (hy : ∀ i, y i ∈ Set.Ico (0 : ℝ) (1 / l d)) : ‖y‖ ≤ 1 := by
    have hl : 0 < l d := (hdata d).2.2.2.2.1
    have hlR : (0 : ℝ) < l d := by exact_mod_cast hl
    have hl1 : (1 : ℝ) ≤ l d := by exact_mod_cast hl
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hy i).1]
    exact (hy i).2.le.trans ((div_le_one hlR).mpr hl1)
  have hσunit (d : Fin s) (y : Fin (n d) → ℝ)
      (hy : ∀ i, y i ∈ Set.Ico (0 : ℝ) (1 / l d)) :
      ‖(E.basis.baseChange ℝ).equivFun (σ d y)‖ ≤ Real.exp L := by
    calc
      _ ≤ Real.exp C * ‖y‖ := hσnorm d y
      _ ≤ Real.exp C * 1 := mul_le_mul_of_nonneg_left (hunit d y hy) (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.mpr hCL'
  refine ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m,
    (fun d => σ d (α d)), (fun j d => σ d (β j d)), hrank, hproper, ?_, ?_, ?_, ?_⟩
  · intro d
    exact ⟨hm d, (hmb d).trans (Real.exp_le_exp.mpr (by rw [hL]; linarith))⟩
  · intro d
    exact ⟨hσU d _, hσunit d _ (hα d)⟩
  · intro j d
    exact ⟨hσU d _, hσunit d _ (hβ j d)⟩
  · intro h hh
    obtain ⟨x, hx, hspace, herr⟩ := hrepr h hh
    refine ⟨x, hx, hspace, ?_⟩
    intro d
    obtain ⟨q, hq, he⟩ := herr d
    obtain ⟨e, q', u, heU, hqU, hu, heq, hbound, hgrid⟩ :=
      affine_petal_decomposition E.basis (D.dependentFreeSpan d) _ (ℓ d) (hdata d).2.2.1
        (σ d) (hσU d) (hσfix d) (Real.exp_pos _).le (hσnorm d) (hσgrid d)
        (α d) (fun j => β j d) x (coefficients (v h).log (Finsupp.single () (d.val + 1)))
        (hv h d) q hq he
    refine ⟨e, q', u, heU, hqU, hu, heq, hbound.trans ?_, hgrid⟩
    calc
      Real.exp C * (Real.exp Λ / (N : ℝ) ^ (d.val + 1)) =
          Real.exp (C + Λ) / (N : ℝ) ^ (d.val + 1) := by rw [← mul_div_assoc, ← Real.exp_add]
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hCL) (by positivity)

end Erdos3.NativeRankRelation.CommonData

end

section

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

theorem exists_shared_free_affine_orbit_family
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let L := sharedFreePetalLiftBudget s Q P'
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-Λ) * H'.card ≤ (J.card : ℝ) ∧
        ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
          (m : ℕ) (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
          (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
          (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * L) ∧
          (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp L) ∧
          (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp L) ∧
          ∀ h ∈ J, ∃ x : Fin r₀ → ℤ,
            (∀ j, |x j| ≤ (R₀ j : ℤ)) ∧ h = h₀ + η x ∧
            ∃ A ε ρ U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
              A.log = positiveUnivariate (fun d => α d + ∑ j, (x j : ℝ) • β j d) ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 A = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ρ = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 U = 1 ∧
              CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ)) (Real.exp L) ε.log ∧
              CoefficientGrid (E.basis.baseChange ℝ) m ρ.log ∧
              ∀ d : Fin s,
                coefficients U.log (Finsupp.single () (d.val + 1)) ∈
                  (fourPetalSpace (D.dependentFreeSpan d)
                    (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ ∧
                coefficients (v h).log (Finsupp.single () (d.val + 1)) =
                  coefficients A.log (Finsupp.single () (d.val + 1)) +
                  coefficients ε.log (Finsupp.single () (d.val + 1)) +
                  coefficients ρ.log (Finsupp.single () (d.val + 1)) +
                  coefficients U.log (Finsupp.single () (d.val + 1)) := by
  intro B Λ L
  classical
  obtain ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, l, α, β,
      hrank, hproper, hl, hα, hβ, hrepr⟩ :=
    D.exists_shared_free_affine_petal E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  let m := ∏ d, l d
  have hm : 0 < m := Finset.prod_pos (fun d _ => (hl d).1)
  have hdiv (d : Fin s) : l d ∣ m := Finset.dvd_prod_of_mem l (Finset.mem_univ d)
  have hmb : (m : ℝ) ≤ Real.exp ((s : ℝ) * L) := by
    change ((∏ d, l d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _d : Fin s, Real.exp L :=
        Finset.prod_le_prod₀ (fun d _ => Nat.cast_nonneg (l d)) (fun d _ => (hl d).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  refine ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m, α, β,
    hrank, hproper, hm, hmb, hα, hβ, ?_⟩
  intro h hh
  obtain ⟨x, hx, hspace, hcoeff⟩ := hrepr h hh
  choose e q u he hq hu heq herr hgrid using hcoeff
  have hdep (d : Fin s) :=
    Submodule.baseChange_mono ℝ (D.dependentFreeSpan_le_coefficientFreeSpan d)
  have ha (d : Fin s) : α d + ∑ j, (x j : ℝ) • β j d ∈
      (D.coefficientFreeSpan d).baseChange ℝ := by
    apply hdep d
    exact Submodule.add_mem _ (hα d).1
      (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hβ j d).1))
  have huC (d : Fin s) : u d ∈ (D.coefficientFreeSpan d).baseChange ℝ :=
    hdep d (Submodule.baseChange_mono ℝ inf_le_left (hu d))
  obtain ⟨A, hA, hA0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hTfil _ ha
  obtain ⟨ε, hε, hε0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hTfil e
    (fun d => hdep d (he d))
  obtain ⟨ρ, hρ, hρ0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hTfil q
    (fun d => hdep d (hq d))
  obtain ⟨U, hU, hU0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hTfil u huC
  refine ⟨x, hx, hspace, A, ε, ρ, U, hA, hA0, hε0, hρ0, hU0, ?_, ?_, ?_⟩
  · rw [hε]
    apply positiveUnivariate_coefficientBound (E.basis.baseChange ℝ) e
      (fun _ : Unit => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N) (Real.exp_pos L).le
    intro d
    simpa only [monomialScale, Finsupp.prod_single_index, pow_zero] using herr d
  · rw [hρ]
    apply positiveUnivariate_coefficientGrid
    exact fun d => realDenominatorGrid_subset_of_dvd (hl d).1 (hdiv d) (hgrid d)
  · intro d
    rw [hA, hε, hρ, hU, positiveUnivariate_coefficient, positiveUnivariate_coefficient,
      positiveUnivariate_coefficient, positiveUnivariate_coefficient]
    exact ⟨hu d, heq d⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeMixedCoordinateSlices
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedInputCoordinate (n : ℕ) : MixedReplicatedIndex (n + 1) → Fin (n + 2) :=
  mixedSlotInput 0 1 (fun j => j.succ.succ)

def mixedCoordinateIndex (n : ℕ) : Fin (n + 2) → MixedReplicatedIndex (n + 1) :=
  Fin.cases (mixedHead (n + 1)) (fun j => mixedReplica j)

theorem mixedInputCoordinate_index (n : ℕ) (k : Fin (n + 2)) :
    mixedInputCoordinate n (mixedCoordinateIndex n k) = k := by
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) k <;> rfl

theorem mixedInputCoordinate_eval (n : ℕ) {α : Type*} (x : Fin (n + 2) → α) :
    (fun j => x (mixedInputCoordinate n j)) =
      mixedSlotInput (x 0) (x 1) (fun j => x j.succ.succ) := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨k, rfl⟩
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) k <;> rfl

theorem mixedExchangeCoordinate_involutive (n : ℕ) :
    Function.Involutive (mixedExchangeCoordinate n) := by
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) k <;> rfl

theorem mixedExchangeCoordinate_update (n : ℕ) {α : Type*}
    (x : Fin (n + 2) → α) (d : Fin (n + 2)) (c : α) :
    Function.update (fun k => x (mixedExchangeCoordinate n k)) (mixedExchangeCoordinate n d) c =
      fun k => (Function.update x d c) (mixedExchangeCoordinate n k) := by
  funext k
  have hi (k : Fin (n + 2)) :
      mixedExchangeCoordinate n (mixedExchangeCoordinate n k) = k :=
    mixedExchangeCoordinate_involutive n k
  by_cases h : k = mixedExchangeCoordinate n d
  · subst k
    simp only [Function.update_self, hi]
  · have hk : mixedExchangeCoordinate n k ≠ d := by
      intro heq
      apply h
      have h' := congrArg (mixedExchangeCoordinate n) heq
      simpa only [hi] using h'
    simp only [Function.update_of_ne h, Function.update_of_ne hk]

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open Module
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_mixed_frozen_affine_expansion (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : (MixedReplicatedIndex (n + 1)) => 1) p)
      (d : (MixedReplicatedIndex (n + 1))) (A : (MixedReplicatedIndex (n + 1)) → Fin (n + 2) → ℤ)
      (b : (MixedReplicatedIndex (n + 1)) → ℤ) (out : Fin W.outputDim),
      (∀ k, A d k = 0) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        (fun x => W.eval out (integerAffineMap A b x))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_freezing_niltest (fun _ : (MixedReplicatedIndex (n + 1)) => 1)
  refine ⟨C, hC, ?_⟩
  intro p W d A b out hA
  classical
  let S : Finset (MixedReplicatedIndex (n + 1)) := Finset.univ.erase d
  have hcard : Fintype.card (MixedReplicatedIndex (n + 1)) = n + 2 :=
    replicatedMixed_card (n + 1)
  have hdegree : (∑ j ∈ S, (1 : ℕ)) = n + 1 := by simp [S, hcard]
  obtain ⟨t, dim, ht, _hdim, D, hD⟩ := hfreeze W S b out
  have ht3 : t = n + 1 := ht.trans hdegree
  rcases ht3 with rfl
  let K := W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 D.basis
  obtain ⟨T, _hTnorm, hT, _hzero, heval⟩ := hD
  let U := T.affinePullback (fun j k => A j.val k) (fun j => b j.val)
  have hU : U.ComplexityLE ((p + C) ^ C) := hT
  have hvalue (x : Fin (n + 2) → ℤ) : U.eval x = W.eval out (integerAffineMap A b x) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, heval]
    apply congrArg (W.eval out)
    funext j
    by_cases hj : j ∈ S
    · simp [freezeCoordinates, hj, integerAffineMap]
    · have hjd : j = d := by simpa [S] using hj
      subst j
      simp [freezeCoordinates, hj, integerAffineMap, hA]
  let E : NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C) U.eval :=
    NativeIntegerExpansion.ofTest U hU (fun _ => rfl)
  have heq : U.eval = (fun x => W.eval out (integerAffineMap A b x)) := funext hvalue
  exact ⟨heq ▸ E⟩

theorem exists_mixed_scalar_coordinate_slice (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      (out : Fin W.outputDim) (d : Fin (n + 2)) (c : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        (fun x => let z := Function.update x d c
          W.eval out (mixedSlotInput (z 0) (z 1) (fun l => z l.succ.succ)))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_mixed_frozen_affine_expansion n
  refine ⟨C, hC, ?_⟩
  intro p W out d c
  let coord := mixedInputCoordinate n
  let index := mixedCoordinateIndex n
  have hindex (k : Fin (n + 2)) : coord (index k) = k := mixedInputCoordinate_index n k
  let A : MixedReplicatedIndex (n + 1) → Fin (n + 2) → ℤ := fun j k =>
    if coord j = d then 0 else if k = coord j then 1 else 0
  let b : MixedReplicatedIndex (n + 1) → ℤ := fun j => if coord j = d then c else 0
  obtain ⟨E⟩ := hfreeze W (index d) A b out (by intro k; simp [A, hindex])
  have hmap (x : Fin (n + 2) → ℤ) (j : MixedReplicatedIndex (n + 1)) :
      integerAffineMap A b x j = (Function.update x d c) (coord j) := by
    by_cases hj : coord j = d <;> simp [integerAffineMap, A, b, hj, ite_mul]
  have heq (x : Fin (n + 2) → ℤ) : integerAffineMap A b x =
      mixedSlotInput ((Function.update x d c) 0) ((Function.update x d c) 1)
        (fun l => (Function.update x d c) l.succ.succ) := by
    funext j
    rw [hmap]
    exact congrFun (mixedInputCoordinate_eval n (Function.update x d c)) j
  exact ⟨by simpa only [heq] using E⟩

theorem exists_mixed_kernel_coordinate_slice (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      (i j : Fin W.outputDim) (d : Fin (n + 2)) (c : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        (fun x => W.mixedAntisymmetric i j (Function.update x d c))) := by
  obtain ⟨A, _, hscalar⟩ := exists_mixed_scalar_coordinate_slice n
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j d c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let e := mixedExchangeCoordinate n
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = 0 := rfl
  have hetail (l : Fin n) : e l.succ.succ = l.succ.succ := rfl
  have hswap (x : Fin (n + 2) → ℤ) : Function.update (fun k => x (e k)) (e d) c =
      fun k => (Function.update x d c) (e k) := mixedExchangeCoordinate_update n x d c
  obtain ⟨L⟩ := hscalar W i d c
  obtain ⟨R⟩ := hscalar W j (e d) c
  have R' : NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) q
      (fun x => let z := Function.update x d c
        W.eval j (mixedSlotInput (z 1) (z 0) (fun l => z l.succ.succ))) := by
    have E : NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) q
        (fun x => let z := Function.update (fun k => x (e k)) (e d) c
          W.eval j (mixedSlotInput (z 0) (z 1) (fun l => z l.succ.succ))) :=
      R.linearPullbackHom (fun k => ⟨⟨fun x => x (e k), rfl⟩, fun _ _ => rfl⟩)
    simpa only [hswap, he0, he1, hetail] using E
  obtain ⟨F⟩ := hmul hq L R'.conjugate
  have hcost : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨F.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeComparisonDescent
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def rankUnitDescentConstant (s : ℕ) : ℕ :=
  (RationalFilteredNilmanifold.UnitVerticalObservable.exists_lower_rank_family.{0, 0, 0} s).choose

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.comparison_lower_rank_family
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B.freeFrequency D) (pM : ℝ) (hpM : 0 ≤ pM) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    ∀ [TopologicalSpace (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))]
      [T2Space (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))]
      (J : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
        (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1)))) (U : M.DegreeRankStructure (r + 1)),
      U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree →
      U.ComplexityLE pM →
      ∀ Z : M.UnitVerticalObservable (U.realSubgroup s (r + 1))
          (Fin W.family.outputDim × Fin W.family.outputDim) pM,
        Z.frequency = (pairDifferenceFunctional V.frequency).comp
          (SubspaceFreeLift.evaluation S J
            (RationalFilteredNilmanifold.piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS).toLinearMap →
        ∀ u : M.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
          RationalFilteredNilmanifold.HasLowerRankUnitFamily M U Z.observable u
            ((pM + rankUnitDescentConstant s) ^ rankUnitDescentConstant s) := by
  intro S hS _ _ _ _ J M U hU hUc Z hZ u
  have hzero := B.native_comparison_frequency_zero D E T hbQ hT V g hg D'
    hTfil hfreq J M U hU Z.frequency hZ
  obtain ⟨n, hn, Q', U', hQF, _, _, hU'c, hK⟩ :=
    (RationalFilteredNilmanifold.UnitVerticalObservable.exists_lower_rank_family.{0, 0, 0} s).choose_spec.2
      M U Z u hpM hUc hzero
  refine ⟨n, hn, Q', U', hU'c, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    (SubspaceFreeLift.Algebra S (r + 1) ⧸ U.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (SubspaceFreeLift.Algebra S (r + 1) ⧸ U.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q'.basis
  obtain ⟨K, hKo, hKn, hKc, hKu, _, hKe⟩ := hK
  exact ⟨U.rankQuotientOrbit Q' hQF u, K, hKo, hKn, hKc, hKu, hKe⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AntisymmetricPairNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

noncomputable def antisymmetricPairNiltest :
    (pi V.antisymmetricPairModels).Niltest (fun _ : Fin 2 => 1) :=
  piNiltest V.antisymmetricPairModels V.antisymmetricPairTests
    ((by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le)
    (by simpa using (show (3 : ℝ) ≤ antisymmetricPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le))
    V.antisymmetricPairTests_complexity

theorem antisymmetricPairNiltest_complexity :
    V.antisymmetricPairNiltest.ComplexityLE (productNiltestBudget (antisymmetricPairBudget p q)) :=
  piNiltest_complexity V.antisymmetricPairModels V.antisymmetricPairTests _ _ _

theorem antisymmetricPairNiltest_eval (n : Fin 2 → ℤ) :
    V.antisymmetricPairNiltest.eval n =
      W.antisymmetricKernel i j (n 0) (n 1) * star (V.test.eval n) := by
  rw [antisymmetricPairNiltest, piNiltest_eval]
  exact V.antisymmetricPairTests_eval n

theorem antisymmetricPairNiltest_vertical
    (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z ∈ (pi V.antisymmetricPairModels).filtration.realification.subgroup
      (∑ l, mixedCorrelationDegree 1 l)) (x : (pi V.antisymmetricPairModels).Space) :
    V.antisymmetricPairNiltest.observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.antisymmetricPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * V.antisymmetricPairNiltest.observable x :=
  piNiltest_vertical V.antisymmetricPairModels V.antisymmetricPairTests
    V.antisymmetricPairFrequencies _ _ _ V.antisymmetricPairTests_vertical z hz x

theorem antisymmetricPairNiltest_bias :
    Real.exp (-q) ≤ ‖𝔼 n ∈ integerBox (fun _ : Fin 2 => N), V.antisymmetricPairNiltest.eval n‖ := by
  rw [integerBox_expect_eq_zmod]
  simp_rw [V.antisymmetricPairNiltest_eval]
  exact V.correlation

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SharedFreeCommonPolynomialCorrections
noncomputable section
namespace OAI

section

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

theorem exists_shared_free_common_polynomial_corrections
    (hTfil : T.filtration = D.coefficientFreeFiltration)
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
    ∃ (m : ℕ) (Γ ε ρ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * L) ∧
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ρ = 1 ∧
      CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ)) (Real.exp L) ε.log ∧
      CoefficientGrid (E.basis.baseChange ℝ) m ρ.log ∧
      ∀ d : Fin s,
        coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
          ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ ∧
        coefficients ξ.log (Finsupp.single () (d.val + 1)) =
          coefficients Γ.log (Finsupp.single () (d.val + 1)) +
          coefficients ε.log (Finsupp.single () (d.val + 1)) +
          coefficients ρ.log (Finsupp.single () (d.val + 1)) := by
  intro L
  obtain ⟨l, γ, e, q, hdata⟩ := D.exists_shared_free_filtered_common E T hbQ hT F V g hg D'
    hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  obtain ⟨m, hm, hmb, _hdiv, Γ, ε, ρ, hΓ, hε, hρ, hΓ0, hε0, hρ0, hbound, hgrid⟩ :=
    D.exists_native_freeCoefficient_corrections E T hTfil γ e q
      (fun d => (hdata d).2.2.2.1)
      (fun d => (hdata d).2.2.2.2.1)
      (fun d => (hdata d).2.2.2.2.2.1)
      l (fun d => (hdata d).1) (fun d => (hdata d).2.1)
      (fun d => (hdata d).2.2.2.2.2.2.2.1)
      (fun d => (hdata d).2.2.2.2.2.2.2.2)
  refine ⟨m, Γ, ε, ρ, hm, hmb, hΓ0, hε0, hρ0, hbound, hgrid, ?_⟩
  intro d
  rw [hΓ, hε, hρ, positiveUnivariate_coefficient, positiveUnivariate_coefficient,
    positiveUnivariate_coefficient]
  exact ⟨(hdata d).2.2.1, (hdata d).2.2.2.2.2.2.1⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedAntisymmetricBox
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_mixed_tuple {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin (n + 2) → X) → ℂ) :
    (𝔼 x, F x) = 𝔼 u : Fin n → X, 𝔼 h, 𝔼 m, F (Fin.cons h (Fin.cons m u)) := by
  simp_rw [expect_dependent_fin_cons]
  calc
    _ = 𝔼 h, 𝔼 u : Fin n → X, 𝔼 m, F (Fin.cons h (Fin.cons m u)) :=
      Finset.expect_congr rfl (fun _ _ => Finset.expect_comm _ _ _)
    _ = _ := Finset.expect_comm _ _ _

namespace NativeMultidegreeNilcharacter

theorem exists_mixed_sum_antisymmetric_box (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      {N : ℕ} [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (i : Fin W.outputDim) (A : Fin (n + 2) → (Fin (n + 2) → ZMod N) → ℂ),
      (∀ j x, ‖A j x‖ ≤ 1) → (∀ j, MissesBoxCoordinate (A j) j) →
      Real.exp (-p) ≤ ‖𝔼 u : Fin n → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
        f (m + h + ∑ j, u j) * star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
          ∏ j, A j (Fin.cons h (Fin.cons m u))‖ →
      ∃ j k : Fin W.outputDim, Real.exp (-((p + C) ^ C)) ≤
        (boxPhaseMoment (n + 2) (fun x : Fin (n + 2) → ZMod N =>
          W.mixedAntisymmetric j k (fun l => (x l).val))).re := by
  obtain ⟨a, _, hcorr⟩ := exists_mixed_sum_antisymmetric_correlation n
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Polynomial.C (2 ^ (n + 2)) * Q)
  refine ⟨C, hC, ?_⟩
  intro p W N _ f hf i A hA hmiss hinput
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨j, k, B, hB, hBind, hpositive⟩ := hcorr W f hf i A hA hmiss hinput
  let F (x : Fin (n + 2) → ZMod N) := W.mixedAntisymmetric j k (fun l => (x l).val)
  let U (l : Fin (n + 2)) (x : Fin (n + 2) → ZMod N) := B l (fun l => (x l).val)
  have hvals (h m : ZMod N) (u : Fin n → ZMod N) :
      (fun l => (((Fin.cons h (Fin.cons m u) : Fin (n + 2) → ZMod N) l).val : ℤ)) =
        Fin.cons (h.val : ℤ) (Fin.cons (m.val : ℤ) (fun l => (u l).val)) := by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) l <;> rfl
  have hmean : boxTestCorrelation F U =
      𝔼 u : Fin n → ZMod N, 𝔼 h : ZMod N, 𝔼 h' : ZMod N,
        W.mixedAntisymmetric j k (Fin.cons (h.val : ℤ) (Fin.cons (h'.val : ℤ) (fun l => (u l).val))) *
          ∏ l, B l (Fin.cons (h.val : ℤ) (Fin.cons (h'.val : ℤ) (fun j => (u j).val))) := by
    rw [boxTestCorrelation, expect_mixed_tuple]
    simp only [F, U, hvals]
  have hU : ∀ l, MissesBoxCoordinate (U l) l := by
    intro l x v
    apply hBind l
    intro m hml
    change (((Function.update x l v) m).val : ℤ) = ((x m).val : ℤ)
    rw [Function.update_of_ne hml]
  have hbox := boxTest_cauchySchwarz (n + 1) F U (fun l x => hB l _) hU
  have hscore : Real.exp (-((2 ^ (n + 2) : ℕ) : ℝ) * ((p + a) ^ a)) ≤
      (boxPhaseMoment (n + 2) F).re := by
    have hpower : Real.exp (-((2 ^ (n + 2) : ℕ) : ℝ) * ((p + a) ^ a)) =
        Real.exp (-((p + a) ^ a)) ^ (2 ^ (n + 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hpower]
    apply (pow_le_pow_left₀ (Real.exp_nonneg _) ?_ _).trans hbox
    rwa [hmean]
  have hcost : ((2 ^ (n + 2) : ℕ) : ℝ) * ((p + a) ^ a) ≤ (p + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨j, k, ?_⟩
  exact (Real.exp_le_exp.mpr (by linarith)).trans hscore

end NativeMultidegreeNilcharacter

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedFreeFullOrbitBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_sharedFreePetalLiftBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreePetalLiftBudget s q p ≤ (p + C) ^ C := by
  let R (X : Polynomial ℕ) := ((X + 1 + (X + 3) ^ 7 + 2) ^ 9 + X + 4) ^ 4
  let H (X : Polynomial ℕ) := X + R X + 2
  let G (X : Polynomial ℕ) := X + X * ((X + 2) ^ 7 + X)
  let V (X : Polynomial ℕ) := G (X + (X + (X + 3) ^ 7 + 2) ^ 4 + 1)
  let F (X : Polynomial ℕ) := (4 * X + (X + V (4 * X)) + 3) ^ 7
  let Λ : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C (sharedFreeAffineConstant s)) ^ sharedFreeAffineConstant s
  let A : Polynomial ℕ := 4 * Polynomial.X + F (Polynomial.X + H Polynomial.X) + Λ
  let T₀ : Polynomial ℕ := (A + 2) ^ 4 + 1
  let T : Polynomial ℕ := (T₀ + 2) ^ 3 + (T₀ + 2) ^ 36 + Λ
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hheight : 0 ≤ coefficientFourHeightBudget p := coefficientFourHeightBudget_nonneg hp
  have hF : fourRefinementAnnihilatorBudget (q + coefficientFourHeightBudget p) ≤
      fourRefinementAnnihilatorBudget (p + coefficientFourHeightBudget p) := by
    unfold fourRefinementAnnihilatorBudget fourRefinementBasisBudget preimageBasisBudget
      sparseGeneratorBudget
    gcongr
  have hA : sharedFreePetalLiftInput s q p ≤ sharedFreePetalLiftInput s p p := by
    unfold sharedFreePetalLiftInput
    linarith
  have hA0 : 0 ≤ sharedFreePetalLiftInput s q p := by
    have h := fourRefinementAnnihilatorBudget_nonneg (add_nonneg hq hheight)
    unfold sharedFreePetalLiftInput
    positivity
  have hupper : sharedFreePetalLiftBudget s q p ≤ sharedFreePetalLiftBudget s p p := by
    dsimp only [sharedFreePetalLiftBudget]
    gcongr
  apply hupper.trans
  simpa [T, T₀, A, Λ, F, V, G, H, R, sharedFreePetalLiftBudget, sharedFreePetalLiftInput,
    coefficientFourHeightBudget, refiltrationCoordinateBudget, fourRefinementAnnihilatorBudget,
    fourRefinementBasisBudget, preimageBasisBudget, sparseGeneratorBudget, Polynomial.eval₂_pow]
      using hbound p hp

end Erdos3

end

section

namespace Erdos3

theorem exists_sharedFreeCommonCorrectionBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeCommonCorrectionBudget s q p ≤ (p + C) ^ C := by
  let Λ : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C (sharedFreeAffineConstant s)) ^ sharedFreeAffineConstant s
  let T₀ : Polynomial ℕ := 2 * Polynomial.X + Λ + 1
  let T : Polynomial ℕ := (T₀ + 2) ^ 3 + (T₀ + 2) ^ 36 + Λ
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hupper : sharedFreeCommonCorrectionBudget s q p ≤
      sharedFreeCommonCorrectionBudget s p p := by
    dsimp only [sharedFreeCommonCorrectionBudget]
    gcongr
  apply hupper.trans
  simpa [T, T₀, Λ, sharedFreeCommonCorrectionBudget, two_mul, Polynomial.eval₂_pow]
    using hbound p hp

theorem exists_sharedFreeCommonPolynomialCorrectionBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeCommonCorrectionBudget s q p ≤ (p + C) ^ C ∧
      (s : ℝ) * sharedFreeCommonCorrectionBudget s q p ≤ (p + C) ^ C := by
  obtain ⟨c, _hc, hbase⟩ := exists_sharedFreeCommonCorrectionBudget_bound s
  let T : Polynomial ℕ := Polynomial.C (s + 1) * (Polynomial.X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have heval : ((s : ℝ) + 1) * (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [T, Polynomial.eval₂_pow] using hbound p hp
  have hsmall := hbase q p hq hqp hp
  have hnonneg : 0 ≤ (p + c) ^ c := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have hprod : 0 ≤ (s : ℝ) * (p + c) ^ c := mul_nonneg (Nat.cast_nonneg s) hnonneg
  constructor <;> nlinarith

end Erdos3

end

section

namespace Erdos3

theorem exists_sharedFreeFullOrbitBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ≤ (p + C) ^ C ∧
      sharedFreeCommonCorrectionBudget s q p ≤ (p + C) ^ C ∧
      sharedFreePetalLiftBudget s q p ≤ (p + C) ^ C ∧
      (s : ℝ) * (sharedFreeCommonCorrectionBudget s q p + sharedFreePetalLiftBudget s q p) ≤
        (p + C) ^ C ∧
      Real.exp (sharedFreeCommonCorrectionBudget s q p) + Real.exp (sharedFreePetalLiftBudget s q p) ≤
        Real.exp ((p + C) ^ C) := by
  obtain ⟨c, _hc, hcommon⟩ := exists_sharedFreeCommonCorrectionBudget_bound s
  obtain ⟨v, _hv, hpetal⟩ := exists_sharedFreePetalLiftBudget_bound s
  let Pc : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  let Pv : Polynomial ℕ := (Polynomial.X + Polynomial.C v) ^ v
  let Pa : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C (sharedFreeAffineConstant s)) ^ sharedFreeAffineConstant s
  let T : Polynomial ℕ := Polynomial.C s * (Pc + Pv) + (Pc + Pv + 2) + Pa
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  let Bc := (p + c) ^ c
  let Bv := (p + v) ^ v
  let Λ := (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
  have hBc : 0 ≤ Bc := pow_nonneg (add_nonneg hp (Nat.cast_nonneg c)) _
  have hBv : 0 ≤ Bv := pow_nonneg (add_nonneg hp (Nat.cast_nonneg v)) _
  have hΛ : 0 ≤ Λ := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have htotal : (s : ℝ) * (Bc + Bv) + (Bc + Bv + 2) + Λ ≤ (p + C) ^ C := by
    simpa [T, Pc, Pv, Pa, Bc, Bv, Λ, Polynomial.eval₂_pow] using hbound p hp
  have hprod : 0 ≤ (s : ℝ) * (Bc + Bv) := mul_nonneg hs0 (add_nonneg hBc hBv)
  have hplain : Bc + Bv + 2 ≤ (p + C) ^ C := by linarith only [htotal, hprod, hΛ]
  have hc := hcommon q p hq hqp hp
  have hv := hpetal q p hq hqp hp
  change sharedFreeCommonCorrectionBudget s q p ≤ Bc at hc
  change sharedFreePetalLiftBudget s q p ≤ Bv at hv
  have hscaled := mul_le_mul_of_nonneg_left (add_le_add hc hv) hs0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Λ ≤ _
    linarith only [htotal, hprod, hBc, hBv]
  · linarith only [hc, hplain, hBv]
  · linarith only [hv, hplain, hBc]
  · linarith only [hscaled, htotal, hBc, hBv, hΛ]
  · calc
      _ ≤ Real.exp Bc + Real.exp Bv :=
        add_le_add (Real.exp_le_exp.mpr hc) (Real.exp_le_exp.mpr hv)
      _ ≤ Real.exp Bc + Real.exp Bc + Real.exp Bv := by linarith only [Real.exp_pos Bc]
      _ ≤ Real.exp (Bc + Bv + 2) := exp_repeated_add_le hBc hBv
      _ ≤ _ := Real.exp_le_exp.mpr hplain

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedAnchorExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def NativeIntegerExpansion.boxCornerPullback {n s : ℕ} {p : ℝ}
    {F : (Fin n → ℤ) → ℂ} (E : NativeIntegerExpansion (fun _ : Fin n => 1) s p F)
    (a : Fin n → ℤ) (ω : Fin n → Bool) :
    NativeIntegerExpansion (fun _ : Fin n => 1) s p (fun x => F (boxCorner x a ω)) := by
  let A : Fin n → Fin n → ℤ := fun i j => if ω i then 0 else if j = i then 1 else 0
  let b : Fin n → ℤ := fun i => if ω i then a i else 0
  have hmap (x : Fin n → ℤ) : integerAffineMap A b x = boxCorner x a ω := by
    funext i
    cases h : ω i <;> simp [integerAffineMap, A, b, boxCorner, h, ite_mul]
  simpa only [hmap] using E.affinePullback A b

noncomputable def NativeIntegerExpansion.conjugationPower {σ : Type*} {w : σ → ℕ}
    {s : ℕ} {p : ℝ} {F : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion w s p F) (n : ℕ) :
    NativeIntegerExpansion w s p (fun x => Erdos3.conjugationPower n (F x)) := by
  by_cases h : n % 2 = 0
  · simpa only [conjugationPower_eq_if_mod, h, ite_true] using E
  · simpa only [conjugationPower_eq_if_mod, h, ite_false] using E.conjugate

theorem NativeMultidegreeNilcharacter.exists_quartic_corner_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (i j : Fin W.outputDim) (a : Fin 4 → ℤ) (ω : Fin 4 → Bool),
      ω ≠ (fun _ => false) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        (fun x => W.quarticAntisymmetric i j (boxCorner x a ω))) := by
  obtain ⟨C, hC, hslice⟩ := NativeMultidegreeNilcharacter.exists_quartic_kernel_coordinate_slice
  refine ⟨C, hC, ?_⟩
  intro p W i j a ω hω
  obtain ⟨k, hk⟩ := exists_true_of_ne_false hω
  obtain ⟨E⟩ := hslice W i j k (a k)
  have hupdate (x : Fin 4 → ℤ) :
      Function.update (boxCorner x a ω) k (a k) = boxCorner x a ω := by
    funext l
    by_cases h : l = k
    · subst l
      simp [boxCorner, hk]
    · simp [h]
  exact ⟨by simpa only [hupdate] using E.boxCornerPullback a ω⟩

theorem NativeMultidegreeNilcharacter.exists_quartic_anchor_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (i j : Fin W.outputDim) (a : Fin 4 → ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        (boxCornerAnchor (W.quarticAntisymmetric i j) a)) := by
  obtain ⟨A, _, hcorner⟩ := NativeMultidegreeNilcharacter.exists_quartic_corner_expansion
  obtain ⟨B, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget 15
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j a
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let S : Finset (Fin 4 → Bool) := Finset.univ.erase (fun _ => false)
  have hS : Fintype.card S = 15 := by norm_num [S, Fintype.card_fun]
  let e : Fin 15 ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let f : Fin 15 → (Fin 4 → ℤ) → ℂ := fun l x =>
    conjugationPower (booleanWeight (e l).val)
      (W.quarticAntisymmetric i j (boxCorner x a (e l).val))
  have hf (l : Fin 15) : Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 q (f l)) := by
    have hne : (e l).val ≠ (fun _ => false) := (Finset.mem_erase.mp (e l).property).1
    obtain ⟨E⟩ := hcorner W i j a (e l).val hne
    exact ⟨E.conjugationPower (booleanWeight (e l).val)⟩
  obtain ⟨E⟩ := hprod f hq hf
  have hcost : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have heq (x : Fin 4 → ℤ) : (∏ l, f l x) = boxCornerAnchor (W.quarticAntisymmetric i j) a x := by
    exact boxCornerAnchor_prod_equiv e (W.quarticAntisymmetric i j) a x
  exact ⟨by simpa only [heq] using E.mono hcost⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem NativeMultidegreeNilcharacter.exists_mixed_corner_expansion (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      (i j : Fin W.outputDim) (a : Fin (n + 2) → ℤ) (ω : Fin (n + 2) → Bool),
      ω ≠ (fun _ => false) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        (fun x => W.mixedAntisymmetric i j (boxCorner x a ω))) := by
  obtain ⟨C, hC, hslice⟩ := NativeMultidegreeNilcharacter.exists_mixed_kernel_coordinate_slice n
  refine ⟨C, hC, ?_⟩
  intro p W i j a ω hω
  obtain ⟨k, hk⟩ := exists_true_of_ne_false hω
  obtain ⟨E⟩ := hslice W i j k (a k)
  have hupdate (x : Fin (n + 2) → ℤ) :
      Function.update (boxCorner x a ω) k (a k) = boxCorner x a ω := by
    funext l
    by_cases h : l = k
    · subst l
      simp [boxCorner, hk]
    · simp [h]
  exact ⟨by simpa only [hupdate] using E.boxCornerPullback a ω⟩

theorem NativeMultidegreeNilcharacter.exists_mixed_anchor_expansion (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      (i j : Fin W.outputDim) (a : Fin (n + 2) → ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        (boxCornerAnchor (W.mixedAntisymmetric i j) a)) := by
  obtain ⟨A, _, hcorner⟩ := NativeMultidegreeNilcharacter.exists_mixed_corner_expansion n
  obtain ⟨B, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget (2 ^ (n + 2) - 1)
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j a
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let S : Finset (Fin (n + 2) → Bool) := Finset.univ.erase (fun _ => false)
  have hS : Fintype.card S = 2 ^ (n + 2) - 1 := by simp [S]
  let e : Fin (2 ^ (n + 2) - 1) ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let f : Fin (2 ^ (n + 2) - 1) → (Fin (n + 2) → ℤ) → ℂ := fun l x =>
    conjugationPower (booleanWeight (e l).val)
      (W.mixedAntisymmetric i j (boxCorner x a (e l).val))
  have hf (l : Fin (2 ^ (n + 2) - 1)) : Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) q (f l)) := by
    have hne : (e l).val ≠ (fun _ => false) := (Finset.mem_erase.mp (e l).property).1
    obtain ⟨E⟩ := hcorner W i j a (e l).val hne
    exact ⟨E.conjugationPower (booleanWeight (e l).val)⟩
  obtain ⟨E⟩ := hprod f hq hf
  have hcost : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have heq (x : Fin (n + 2) → ℤ) : (∏ l, f l x) = boxCornerAnchor (W.mixedAntisymmetric i j) a x := by
    exact boxCornerAnchor_prod_equiv e (W.mixedAntisymmetric i j) a x
  exact ⟨by simpa only [heq] using E.mono hcost⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedFreeLowerComparisonBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def sharedFreeLowerComparisonBudget (s : ℕ) (q p : ℝ) : ℝ :=
  (sharedFreeComparisonModelBudget s q p + rankUnitDescentConstant s) ^ rankUnitDescentConstant s

theorem exists_sharedFreeLowerComparisonBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeLowerComparisonBudget s q p ≤ (p + C) ^ C := by
  obtain ⟨b, _, hb⟩ := exists_sharedFreeComparisonModelBudget_bound s
  let a := rankUnitDescentConstant s
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C b) ^ b + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hM : 0 ≤ sharedFreeComparisonModelBudget s q p := by
    have hH := sharedFreeComparisonBasisBudget_nonneg hq hp
    unfold sharedFreeComparisonModelBudget
    positivity
  have hsmall : sharedFreeComparisonModelBudget s q p + a ≤ (p + b) ^ b + a := by
    linarith [hb q p hq hqp hp]
  apply (pow_le_pow_left₀ (add_nonneg hM (Nat.cast_nonneg a)) hsmall a).trans
  simpa [P, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AntisymmetricPairPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))

noncomputable def antisymmetricPairPolynomial :
    ((pi V.antisymmetricPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 2 => 1)).Group :=
  let o := NilpotentLieFiltration.piRealOrbit (fun k => (V.antisymmetricPairModels k).filtration)
    (fun k => (V.antisymmetricPairTests k).orbit)
  ⟨⟨o.log, o.property⟩⟩

def antisymmetricPairProjection (k : Fin 2) : V.AntisymmetricPairAlgebra →ₗ⁅ℚ⁆ W.L :=
  liePiEval (some k)

theorem antisymmetricPairFrequency_apply (x : V.AntisymmetricPairAlgebra) :
    piFrequency V.antisymmetricPairFrequencies x =
      W.vertical.frequency (V.antisymmetricPairProjection 1 x) -
        W.vertical.frequency (V.antisymmetricPairProjection 0 x) := by
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  change 0 + (-W.vertical.frequency (x (some 0)) + W.vertical.frequency (x (some 1))) =
    W.vertical.frequency (x (some 1)) - W.vertical.frequency (x (some 0))
  ring

theorem antisymmetricPairFrequency_real (x : ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) :
    realifyFunctional (piFrequency V.antisymmetricPairFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 1) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 0) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul scalar element =>
    simp only [realifyFunctional_tmul, V.antisymmetricPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add left right hleft hright => simp only [map_add, hleft, hright]; ring

variable [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

theorem antisymmetricPairPolynomial_eq_test : V.antisymmetricPairPolynomial =
    ⟨⟨V.antisymmetricPairNiltest.orbit.log, V.antisymmetricPairNiltest.orbit.property⟩⟩ := rfl

theorem antisymmetricPairNiltest_symbol {ι : Type*}
    (b : Module.Basis ι ℚ V.AntisymmetricPairAlgebra) (w : ι → ℕ)
    (hF : ∀ k, (pi V.antisymmetricPairModels).filtration.layer k =
      Submodule.span ℚ (b '' {a | k ≤ w a})) :
    V.antisymmetricPairNiltest.symbol b w hF =
      (pi V.antisymmetricPairModels).filtration.realPolynomialSymbolHom b w hF
        (fun _ : Fin 2 => 1) V.antisymmetricPairPolynomial := rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MixedSumKernelCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_mixed_kernel_correlation (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
        {N : ℕ} [NeZero N] (i j : Fin W.outputDim),
      Real.exp (-p) ≤ (boxPhaseMoment (n + 2) (fun x : Fin (n + 2) → ZMod N =>
        W.mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))).re →
      Nonempty (NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
        Finset.univ (fun x : Fin (n + 2) → ZMod N => fun k => ((x k).val : ℤ))
        (fun x => W.mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))) := by
  obtain ⟨A, _, hanchor⟩ := NativeMultidegreeNilcharacter.exists_mixed_anchor_expansion n
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p hp W N _ i j hbias
  let K := W.mixedAntisymmetric i j
  let Kc := fun x : Fin (n + 2) → ZMod N => K (fun k => ((x k).val : ℤ))
  obtain ⟨a, ha⟩ := exists_box_corner_anchor_correlation Kc
  obtain ⟨E⟩ := hanchor W i j (fun k => ((a k).val : ℤ))
  have hmap (x : Fin (n + 2) → ZMod N) : boxCornerAnchor Kc a x =
      boxCornerAnchor K (fun k => ((a k).val : ℤ)) (fun k => ((x k).val : ℤ)) :=
    boxCornerAnchor_map (fun z : ZMod N => (z.val : ℤ)) K a x
  have hcorr : Real.exp (-p) ≤ ‖𝔼 x : Fin (n + 2) → ZMod N,
      K (fun k => ((x k).val : ℤ)) *
        star (star (boxCornerAnchor K (fun k => ((a k).val : ℤ))
          (fun k => ((x k).val : ℤ))))‖ := by
    have h := hbias.trans ha
    simp_rw [hmap] at h
    simpa only [Kc, star_star] using h
  obtain ⟨S⟩ := NativeSampleCorrelation.exists_of_expansion E.conjugate hp hcorr
  have hcost : p + (p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨S.mono hcost⟩

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_sum_kernel_correlation (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)
      {N : ℕ} [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (i : Fin W.outputDim) (A : Fin (n + 2) → (Fin (n + 2) → ZMod N) → ℂ),
      (∀ j x, ‖A j x‖ ≤ 1) → (∀ j, MissesBoxCoordinate (A j) j) →
      Real.exp (-p) ≤ ‖𝔼 u : Fin n → ZMod N, 𝔼 m : ZMod N, 𝔼 h : ZMod N,
        f (m + h + ∑ j, u j) * star (W.eval i (mixedSlotInput (h.val : ℤ) m.val (fun j => (u j).val))) *
          ∏ j, A j (Fin.cons h (Fin.cons m u))‖ →
      ∃ j k : Fin W.outputDim,
        Nonempty (NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) ((p + C) ^ C)
          Finset.univ (fun x : Fin (n + 2) → ZMod N => fun l => ((x l).val : ℤ))
          (fun x => W.mixedAntisymmetric j k (fun l => ((x l).val : ℤ)))) := by
  obtain ⟨a, _, hbox⟩ := exists_mixed_sum_antisymmetric_box n
  obtain ⟨b, _, hkernel⟩ := exists_mixed_kernel_correlation n
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  let R := X + Q + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W N _ f hf i A hA hmiss hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  have hr : 0 ≤ r := hp.trans hpr
  obtain ⟨j, k, hmoment⟩ := hbox W f hf i A hA hmiss hcorr
  have hmono (x : Fin (n + 2) → ℤ) :
      (W.mono hpr).mixedAntisymmetric j k x = W.mixedAntisymmetric j k x := rfl
  have hinput : Real.exp (-r) ≤
      (boxPhaseMoment (n + 2) (fun x : Fin (n + 2) → ZMod N =>
        (W.mono hpr).mixedAntisymmetric j k (fun l => (x l).val))).re := by
    simpa only [hmono] using (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans hmoment
  obtain ⟨S⟩ := hkernel hr (W.mono hpr) j k hinput
  have hcost : (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨j, k, ⟨S.mono hcost⟩⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeFrozenComparison
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def nativeLowerPairModelBudget (s : ℕ) (p : ℝ) : ℝ :=
  ((p + nativePairModelConstant s) ^ nativePairModelConstant s + rankUnitDescentConstant s) ^
    rankUnitDescentConstant s

theorem exists_nativeLowerPairModelBudget_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
      nativeLowerPairModelBudget s p ≤ (p + C) ^ C := by
  let a := nativePairModelConstant s
  let b := rankUnitDescentConstant s
  let A : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (A + (A + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ ((p + a) ^ a + b) ^ b := by positivity
  have hsum : (p + a) ^ a + ((p + a) ^ a + b) ^ b ≤ (p + C) ^ C := by
    simpa [A, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨(le_add_of_nonneg_right hb).trans hsum, (le_add_of_nonneg_left ha).trans hsum⟩

end Erdos3

namespace Erdos3.SubspaceFreeLift

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_uniform_lower_pair_model {L I : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure (r + 1))
    (S : Fin s → Submodule ℚ (Fin 2 → L))
    (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
    (hS : ∀ j, S j ≤ (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration.layer (j.val + 1) 0)
    {p : ℝ} (hp : 2 ≤ p) (hT : T.ComplexityLE p)
    (hB : ∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => D.basis)).repr
      (B j a : Fin 2 → L) i) ≤ p)
    (V : D.UnitVerticalObservable (T.realSubgroup s (r + 1)) I p)
    (hzero : ∀ x ∈ (filtration S T.filtration.rank_le_degree).layer s (r + 1),
      pairDifferenceFunctional V.frequency
        (evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS x) = 0) :
    let pM := (p + nativePairModelConstant s) ^ nativePairModelConstant s
    let φ := evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS
    ∃ M : RationalFilteredNilmanifold (Algebra S (r + 1)) s (finrank ℚ (Algebra S (r + 1))),
      ∃ U : M.DegreeRankStructure (r + 1),
        U.filtration = filtration S T.filtration.rank_le_degree ∧ U.ComplexityLE pM ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S (r + 1))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S (r + 1)) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 M.basis
         ∃ Z : M.UnitVerticalObservable (U.realSubgroup s (r + 1)) (I × I) pM,
           (∀ i x, Z.observable i (QuotientGroup.mk x) =
             V.pairedObservable T i (QuotientGroup.mk (realificationMap
               (hnil := M.filtration.lowerCentralSeries_eq_bot)
               (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot) φ x))) ∧
           M.HasUniformLowerRankUnitFamily U Z.observable (fun _ : Unit => 1)
             (nativeLowerPairModelBudget s p)) := by
  intro pM φ
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (Pi.basis (fun _ : Fin 2 => D.basis))
  obtain ⟨M, U, hU, hUc, _, _, _, _, hZ⟩ :=
    (exists_native_pair_model.{0, 0} s).choose_spec.2 L I (r + 1) d D T S B hS p hp hT hB V
  refine ⟨M, U, hU, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S (r + 1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S (r + 1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 M.basis
  obtain ⟨Z, hfreq, hobs⟩ := hZ
  refine ⟨Z, hobs, ?_⟩
  have hZzero : ∀ x ∈ U.filtration.layer s (r + 1), Z.frequency x = 0 := by
    intro x hx
    rw [hfreq]
    exact hzero x (by simpa only [hU] using hx)
  exact UnitVerticalObservable.hasUniformLowerRankUnitFamily M U Z (fun _ : Unit => 1)
    ((Nat.cast_nonneg _).trans hUc.1.1) hUc hZzero

private theorem covered_pair_model_bound {L I : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure (r + 1))
    (S : Fin s → Submodule ℚ (Fin 2 → L))
    (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
    (hS : ∀ j, S j ≤ (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration.layer (j.val + 1) 0)
    {p : ℝ} (hp : 2 ≤ p) (hT : T.ComplexityLE p)
    (hB : ∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => D.basis)).repr
      (B j a : Fin 2 → L) i) ≤ p)
    {p₁ : ℝ} (V : D.UnitVerticalObservable (T.realSubgroup s (r + 1)) I p₁) (h₁ : p₁ ≤ p)
    (pM pU : ℝ) (hM : (p + nativePairModelConstant s) ^ nativePairModelConstant s = pM)
    (hU : nativeLowerPairModelBudget s p = pU)
    (hzero : ∀ x ∈ (filtration S T.filtration.rank_le_degree).layer s (r + 1),
      pairDifferenceFunctional V.frequency
        (evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS x) = 0) :
    let φ := evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS
    ∃ M : RationalFilteredNilmanifold (Algebra S (r + 1)) s (finrank ℚ (Algebra S (r + 1))),
      ∃ U : M.DegreeRankStructure (r + 1),
        U.filtration = filtration S T.filtration.rank_le_degree ∧ U.ComplexityLE pM ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S (r + 1))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S (r + 1)) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 M.basis
         ∃ Z : M.UnitVerticalObservable (U.realSubgroup s (r + 1)) (I × I) pM,
           (∀ i x, Z.observable i (QuotientGroup.mk x) =
             V.pairedObservable T i (QuotientGroup.mk (realificationMap
               (hnil := M.filtration.lowerCentralSeries_eq_bot)
               (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot) φ x))) ∧
           M.HasUniformLowerRankUnitFamily U Z.observable (fun _ : Unit => 1)
             pU) := by
  subst pM pU
  exact exists_uniform_lower_pair_model D T S B hS hp hT hB (V.mono h₁) hzero

end Erdos3.SubspaceFreeLift

end

section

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
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_covered_comparison
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P')
    (Λ : Subgroup E.filtration.Group) (m : ℕ) (hm : 0 < m)
    (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates E.basis Λ)
    (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid m)
    {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hT₁ : (T.withLattice Λ m hm hin hout).ComplexityLE p₁)
    (V₁ : (E.withLattice Λ m hm hin hout).UnitVerticalObservable
      ((T.withLattice Λ m hm hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) p₁)
    (hV₁ : V₁.frequency = V.frequency) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    let q₁ := p₁ + sharedFreeComparisonBasisBudget Q P' + 2
    let E₁ := E.withLattice Λ m hm hin hout
    let T₁ := T.withLattice Λ m hm hin hout
    let pM := (q₁ + nativePairModelConstant s) ^ nativePairModelConstant s
    ∃ J : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j),
      (∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
        (J j a : Fin 2 → D.CoefficientFreeLieAlgebra) i) ≤ sharedFreeComparisonBasisBudget Q P') ∧
      let φ := SubspaceFreeLift.evaluation S J (piRank (fun _ : Fin 2 => E₁) (fun _ => T₁)).filtration hS
      ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
          (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
        ∃ U : M.DegreeRankStructure (r + 1),
          U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
          U.ComplexityLE pM ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1)) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 M.basis
           ∃ Z : M.UnitVerticalObservable (U.realSubgroup s (r + 1))
               (Fin W.family.outputDim × Fin W.family.outputDim) pM,
             (∀ i x, Z.observable i (QuotientGroup.mk x) =
               V₁.pairedObservable T₁ i (QuotientGroup.mk (realificationMap
                 (hnil := M.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => E₁)).filtration.lowerCentralSeries_eq_bot) φ x))) ∧
             M.HasUniformLowerRankUnitFamily U Z.observable (fun _ : Unit => 1)
               (nativeLowerPairModelBudget s q₁)) := by
  intro S hS q₁ E₁ T₁ pM
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hB := sharedFreeComparisonBasisBudget_nonneg hQ hP'
  have hq : 2 ≤ q₁ := le_add_of_nonneg_left (add_nonneg hp₁ hB)
  have hpq : p₁ ≤ q₁ :=
    (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right zero_le_two)
  have hBq : sharedFreeComparisonBasisBudget Q P' ≤ q₁ :=
    (le_add_of_nonneg_left hp₁).trans (le_add_of_nonneg_right zero_le_two)
  obtain ⟨J, hJ⟩ := D.exists_comparisonCoefficientBases E T hbQ hT F V g hg D'
    hTfil hs hP' hQP'
  refine ⟨J, hJ, ?_⟩
  refine SubspaceFreeLift.covered_pair_model_bound E₁ T₁ S J hS hq
    (hT₁.mono T₁ hpq) (fun j a i => (hJ j a i).trans hBq) V₁ hpq pM
    (nativeLowerPairModelBudget s q₁) rfl rfl ?_
  intro x hx
  change pairDifferenceFunctional V₁.frequency
    (SubspaceFreeLift.evaluation S J (piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS x) = 0
  rw [hV₁]
  exact B₀.comparison_free_top_frequency D E T hbQ hT V g hg D' hTfil hfreq J x hx

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_covered_factored_family {τ : Type*}
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P')
    (Λ : Subgroup E.filtration.Group) (m : ℕ) (hm : 0 < m)
    (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates E.basis Λ)
    (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid m)
    {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hT₁ : (T.withLattice Λ m hm hin hout).ComplexityLE p₁)
    (V₁ : (E.withLattice Λ m hm hin hout).UnitVerticalObservable
      ((T.withLattice Λ m hm hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) p₁)
    (hV₁ : V₁.frequency = V.frequency)
    (A K U : τ → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A t) = 1)
    (hK0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K t) = 1)
    (hU0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U t) = 1)
    (hA : ∀ t (d : Fin s), coefficients (A t).log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hK : ∀ t (d : Fin s), coefficients (K t).log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ t (d : Fin s), coefficients (U t).log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let q₁ := p₁ + sharedFreeComparisonBasisBudget Q P' + 2
    ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
        (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
      ∃ Tm : M.DegreeRankStructure (r + 1),
        Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
        Tm.ComplexityLE ((q₁ + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
        M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
          (fun t (i : Fin W.family.outputDim × Fin W.family.outputDim) x =>
            V₁.observable i.1 (QuotientGroup.mk
              (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (A t * K t * U t))) *
            star (V₁.observable i.2 (QuotientGroup.mk
              (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (A t)))))
          (nativeLowerPairModelBudget s q₁) := by
  intro S q₁
  let E₁ := E.withLattice Λ m hm hin hout
  let T₁ := T.withLattice Λ m hm hin hout
  obtain ⟨J, _, M, Tm, hTm, hTmc, hZ⟩ :=
    B₀.exists_covered_comparison D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP' Λ m hm hin hout hp₁ hT₁ V₁ hV₁
  refine ⟨M, Tm, hTm, hTmc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 M.basis
  obtain ⟨Z, hobs, huniform⟩ := hZ
  apply huniform.realizeFamily
  intro t
  obtain ⟨u, hu0, _, hu⟩ := D.exists_native_factored_comparison_orbit E T hbQ hT V g hg D'
    hTfil (by omega) (A t) (K t) (U t) (hA0 t) (hK0 t) (hU0 t) (hA t) (hK t) (hU t)
    J M Tm hTm
  refine ⟨u, hu0, ?_⟩
  intro i x
  exact SubspaceFreeLift.native_pair_observable_eval E₁ T₁ S J
    (D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil)
    M Tm V₁ Z hobs ![A t * K t * U t, A t] u hu i x

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def sharedFreeFrozenCoverBudget (s : ℕ) (p : ℝ) : ℝ :=
  (p + (RationalFilteredNilmanifold.exists_shared_frozen_unit_observable.{0, 0, 0} s 1).choose) ^
    (RationalFilteredNilmanifold.exists_shared_frozen_unit_observable.{0, 0, 0} s 1).choose

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_frozen_comparison {τ : Type}
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hf : ∀ x, ‖f x‖ ≤ 1)
    {pF ε : ℝ} (hpF : 0 ≤ pF) (hQF : Q ≤ pF) (hε : 0 < ε) (hεF : 1 / ε ≤ Real.exp pF)
    (q₀ : ℕ) (hq₀ : 0 < q₀) (hqF : (q₀ : ℝ) ≤ Real.exp pF)
    (J₀ : Finset τ) (hJ₀ : J₀.Nonempty) (a u : τ → E.RealGroup)
    (ha : ∀ t ∈ J₀, ∀ i, |(E.basis.baseChange ℝ).repr (a t).coord i| ≤ Real.exp ((pF + 2) ^ 1))
    (hu : ∀ t ∈ J₀, ∀ i, |(E.basis.baseChange ℝ).repr (u t).coord i| ≤ Real.exp ((pF + 2) ^ 1))
    (hugrid : ∀ t ∈ J₀, (E.basis.baseChange ℝ).equivFun (u t).coord ∈ realDenominatorGrid q₀)
    (A K U : τ → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA0 : ∀ t ∈ J₀, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A t) = 1)
    (hK0 : ∀ t ∈ J₀, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K t) = 1)
    (hU0 : ∀ t ∈ J₀, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U t) = 1)
    (hA : ∀ t ∈ J₀, ∀ d : Fin s, coefficients (A t).log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hK : ∀ t ∈ J₀, ∀ d : Fin s, coefficients (K t).log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ t ∈ J₀, ∀ d : Fin s, coefficients (U t).log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) :
    let p₁ := sharedFreeFrozenCoverBudget s pF
    let q₁ := p₁ + sharedFreeComparisonBasisBudget Q P' + 2
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ Λ : Subgroup E.filtration.Group, Λ ≤ E.lattice ∧
      (Λ.subgroupOf E.lattice).Characteristic ∧ (Λ.subgroupOf E.lattice).Normal ∧
      (Λ.subgroupOf E.lattice).FiniteIndex ∧ (Λ.relIndex E.lattice : ℝ) ≤ Real.exp p₁ ∧
      ∃ (m : ℕ) (hm : 0 < m)
        (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates E.basis Λ)
        (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid m),
        (T.withLattice Λ m hm hin hout).ComplexityLE p₁ ∧
        ∃ J : Finset τ, J ⊆ J₀ ∧ J.Nonempty ∧ Real.exp (-p₁) * J₀.card ≤ (J.card : ℝ) ∧
        ∃ V₁ : (E.withLattice Λ m hm hin hout).UnitVerticalObservable
            ((T.withLattice Λ m hm hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) p₁,
          V₁.frequency = V.frequency ∧
          (∀ t ∈ J, ∀ i (b c : E.RealGroup),
            ‖V.observable i (QuotientGroup.mk (a t * b * u t)) -
              ∑ j, (V₁.observable i (QuotientGroup.mk b) *
                star (V₁.observable j (QuotientGroup.mk c))) *
                V₁.observable j (QuotientGroup.mk c)‖ ≤ (V.lipBound : ℝ) * ε) ∧
          (∀ t ∈ J, ∀ (h : ZMod N) (v : ZMod N → E.RealGroup) (pC : ℝ),
            (V.lipBound : ℝ) * ε ≤ Real.exp (-(2 * pC)) / 2 →
            Nonempty (NativeVectorCorrelation (s - 1) N pC
              (W.replacedRankResidual h (fun i x => V.observable i
                (QuotientGroup.mk (a t * v x * u t))))) →
            Nonempty (NativeVectorCorrelation (s - 1) N (pC + 1)
              (W.replacedRankResidual h (fun i x => V₁.observable i
                (QuotientGroup.mk (v x)))))) ∧
          ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
              (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
            ∃ Tm : M.DegreeRankStructure (r + 1),
              Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
              Tm.ComplexityLE ((q₁ + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
              M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                (fun (t : {t // t ∈ J}) (i : Fin W.family.outputDim × Fin W.family.outputDim) x =>
                  V₁.observable i.1 (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x
                      (A t.val * K t.val * U t.val))) *
                  star (V₁.observable i.2 (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (A t.val)))))
                (nativeLowerPairModelBudget s q₁) := by
  intro p₁ q₁ S
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout,
      hT₁, J, hsub, hJ, hdense, V₁, hV₁, happ⟩ :=
    (RationalFilteredNilmanifold.exists_shared_frozen_unit_observable.{0, 0, 0} s 1).choose_spec.2
      E T hpF (hT.mono T hQF) hε hεF q₀ hq₀ hqF (V.mono hQF) J₀ a u hJ₀ ha hu hugrid
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout,
    hT₁, J, hsub, hJ, hdense, V₁, hV₁, ?_, ?_, ?_⟩
  · intro t ht i b c
    rw [← complex_unit_vector_resolution (fun j => V₁.observable j (QuotientGroup.mk c))
      (V₁.unit (QuotientGroup.mk c)) (V₁.observable i (QuotientGroup.mk b))]
    exact happ t ht i b
  · intro t ht h v pC hsmall hcorr
    obtain ⟨C⟩ := hcorr
    apply C.exists_of_uniform_approx
    intro ij x
    exact (W.replacedRankResidual_norm_sub_le hf h _ _ ij x).trans
      ((happ t ht ij.2 (v x)).trans hsmall)
  · exact B₀.exists_covered_factored_family D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP' Λ m hm hin hout ((Nat.cast_nonneg _).trans hT₁.1.1) hT₁ V₁ hV₁
      (fun t : {t // t ∈ J} => A t.val) (fun t : {t // t ∈ J} => K t.val)
      (fun t : {t // t ∈ J} => U t.val)
      (fun t => hA0 t.val (hsub t.property)) (fun t => hK0 t.val (hsub t.property))
      (fun t => hU0 t.val (hsub t.property)) (fun t => hA t.val (hsub t.property))
      (fun t => hK t.val (hsub t.property)) (fun t => hU t.val (hsub t.property))

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeLowerFactorization
noncomputable section
namespace OAI

section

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

theorem exists_shared_free_full_orbit_factorization
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let Lc := sharedFreeCommonCorrectionBudget s Q P'
    let Lv := sharedFreePetalLiftBudget s Q P'
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-Λ) * H'.card ≤ (J.card : ℝ) ∧
        ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
          (m : ℕ) (Γ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
          (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
          (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * (Lc + Lv)) ∧
          E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
          (∀ d : Fin s, coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
            ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
              (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ) ∧
          (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp Lv) ∧
          (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp Lv) ∧
          ∀ h ∈ J, ∃ x : Fin r₀ → ℤ,
            (∀ j, |x j| ≤ (R₀ j : ℤ)) ∧ h = h₀ + η x ∧
            ∃ ε A K U ρ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
              A.log = Γ.log + positiveUnivariate (fun d => α d + ∑ j, (x j : ℝ) • β j d) ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 A = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 K = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 U = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ρ = 1 ∧
              CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                (Real.exp Lc + Real.exp Lv) ε.log ∧
              CoefficientGrid (E.basis.baseChange ℝ) m ρ.log ∧
              ε * A * K * U * ρ = g h ∧
              ∀ d : Fin s,
                coefficients K.log (Finsupp.single () (d.val + 1)) ∈
                  (T.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
                coefficients U.log (Finsupp.single () (d.val + 1)) ∈
                  (fourPetalSpace (D.dependentFreeSpan d)
                    (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ := by
  intro B Λ Lc Lv
  classical
  obtain ⟨mc, Γ, εc, ρc, hmc, hmcb, hΓ0, hεc0, hρc0, hεc, hρc, hcommon⟩ :=
    D.exists_shared_free_common_polynomial_corrections E T hbQ hT F V g hg D'
      hTfil hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  obtain ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, mv, α, β,
      hrank, hproper, hmv, hmvb, hα, hβ, hfamily⟩ :=
    D.exists_shared_free_affine_orbit_family E T hbQ hT F V g hg D'
      hTfil hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  let m := mc * mv
  have hm : 0 < m := Nat.mul_pos hmc hmv
  have hmcdiv : mc ∣ m := ⟨mv, rfl⟩
  have hmvdiv : mv ∣ m := ⟨mc, Nat.mul_comm _ _⟩
  have hmb : (m : ℝ) ≤ Real.exp ((s : ℝ) * (Lc + Lv)) := by
    change ((mc * mv : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((s : ℝ) * Lc) * Real.exp ((s : ℝ) * Lv) :=
        mul_le_mul hmcb hmvb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, mul_add]
  have hρcM : CoefficientGrid (E.basis.baseChange ℝ) m ρc.log :=
    fun a => realDenominatorGrid_subset_of_dvd hmc hmcdiv (hρc a)
  refine ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m, Γ, α, β,
    hrank, hproper, hm, hmb, hΓ0, (fun d => (hcommon d).1), hα, hβ, ?_⟩
  intro h hh
  obtain ⟨x, hx, hspace, Av, εv, ρv, U, hAv, hAv0, hεv0, hρv0, hU0,
      hεv, hρv, hdependent⟩ := hfamily h hh
  let ε := εc.logSum εv
  let ρ := ρc.logSum ρv
  let A := Γ.logSum Av
  have hε0 := εc.logSum_normalized εv hεc0 hεv0
  have hρ0 := ρc.logSum_normalized ρv hρc0 hρv0
  have hA0 := Γ.logSum_normalized Av hΓ0 hAv0
  have hρvM : CoefficientGrid (E.basis.baseChange ℝ) m ρv.log :=
    fun a => realDenominatorGrid_subset_of_dvd hmv hmvdiv (hρv a)
  have hcoeff (d : Fin s) : coefficients (g h).log (Finsupp.single () (d.val + 1)) -
      (coefficients ε.log (Finsupp.single () (d.val + 1)) +
        coefficients A.log (Finsupp.single () (d.val + 1)) +
        coefficients U.log (Finsupp.single () (d.val + 1)) +
        coefficients ρ.log (Finsupp.single () (d.val + 1))) ∈
      (T.filtration.layer (Finsupp.weight (fun _ : Unit => 1)
        (Finsupp.single () (d.val + 1))) 2).baseChange ℝ := by
    have hp := T.polynomialOrbit_mul_coefficient_sub_mem_rank_two (by omega)
      (fun _ : Unit => 1) (Finsupp.single () (d.val + 1)) ξ (v h)
    rw [← hsplit h, (hcommon d).2, (hdependent d).2] at hp
    convert hp using 1
    simp only [ε, ρ, A, NilpotentLieFiltration.PolynomialOrbit.logSum_log,
      map_add, Finsupp.add_apply]
    abel
  obtain ⟨K, hK0, hprod, hK⟩ := T.exists_polynomialOrbit_factorization_rank_two (by omega)
    (fun _ : Unit => 1) (fun d : Fin s => Finsupp.single () (d.val + 1))
    (g h) ε A U ρ (hg h) hε0 hA0 hU0 hρ0 hcoeff
  refine ⟨x, hx, hspace, ε, A, K, U, ρ, ?_, hε0, hA0, hK0, hU0, hρ0,
    CoefficientBound.add _ _ hεc hεv, CoefficientGrid.add _ _ hρcM hρvM, hprod, ?_⟩
  · exact congrArg (fun z => Γ.log + z) hAv
  · intro d
    exact ⟨by simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using hK d,
      (hdependent d).1⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial
open scoped TensorProduct NNReal

theorem exists_sharedFreeFactorFreezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) {q p : ℝ},
      0 ≤ q → q ≤ p → 0 ≤ p → D.GeometryComplexityLE q →
      ∀ m : ℕ, 0 < m →
      (m : ℝ) ≤ Real.exp ((s : ℝ) *
        (sharedFreeCommonCorrectionBudget s q p + sharedFreePetalLiftBudget s q p)) →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ ρ : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
          CoefficientGrid (D.basis.baseChange ℝ) m ρ.log →
          ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
            ((QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
              (fun _ : Unit => 1) x ρ) : D.Space) =
              QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
                (fun _ : Unit => 1) y ρ)) ∧
            ((QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
              (fun _ : Unit => 1) x ρ)⁻¹ : D.Space) =
              QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
                (fun _ : Unit => 1) y ρ)⁻¹)) ∧
        ∀ (Φ : D.Space → ℂ) (K : ℝ≥0), (∀ z, ‖Φ z‖ ≤ 1) →
          (letI := D.metricSpace; LipschitzWith K Φ) → (K : ℝ) ≤ Real.exp q →
          ∀ ε a ρ g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
            ε * a * ρ = g → ∀ T : ℝ, 0 < T →
            CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => T)
              (Real.exp (sharedFreeCommonCorrectionBudget s q p) +
                Real.exp (sharedFreePetalLiftBudget s q p)) ε.log →
            CoefficientGrid (D.basis.baseChange ℝ) m ρ.log →
            ∀ (x y : Unit → ℤ) (δ : ℝ), 0 ≤ δ →
              (∀ j, |(x j : ℝ)| ≤ T) → (∀ j, |(y j : ℝ)| ≤ T) →
              (∀ j, |(x j : ℝ) - y j| ≤ T * δ) →
              (∀ j, (M : ℤ) ∣ x j - y j) →
              ‖Φ (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) x g)) -
                Φ (QuotientGroup.mk
                  (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y ε *
                   D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x a *
                   D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y ρ))‖ ≤
                Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨a, _, hfull⟩ := exists_sharedFreeFullOrbitBudget_bound s
  obtain ⟨b, _, hperiod⟩ := exists_native_orbit_rational_period s
  obtain ⟨c, _, hfreeze⟩ := exists_orbit_factor_freezing s 1
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((B + Polynomial.C b) ^ b + (B + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D q p hq hqp hp hD m hm hmb
  let t := (p + a) ^ a + p + 2
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hqt : q ≤ t := by dsimp only [t]; linarith
  have hbt : (p + a) ^ a ≤ t := by dsimp only [t]; linarith
  have ht1 : (1 : ℝ) ≤ t := by dsimp only [t]; linarith
  have hsum : (t + b) ^ b + (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [B, t, Polynomial.eval₂_pow] using hbudget p hp
  have hbC : (t + b) ^ b ≤ (p + C) ^ C := by
    linarith [show 0 ≤ (t + c) ^ c by positivity]
  have hcC : (t + c) ^ c ≤ (p + C) ^ C := by
    linarith [show 0 ≤ (t + b) ^ b by positivity]
  obtain ⟨_, _, _, hden, hslow⟩ := hfull q p hq hqp hp
  obtain ⟨M, hM, hMb, hsolve⟩ := hperiod D (fun _ : Unit => 1)
    (fun _ => Nat.zero_lt_one) t ht (hD.mono D hqt)
    (by simpa only [Fintype.card_unit, Nat.cast_one] using ht1) m hm
    (hmb.trans (Real.exp_le_exp.mpr (hden.trans hbt)))
  refine ⟨M, hM, hMb.trans (Real.exp_le_exp.mpr hbC), hsolve, ?_⟩
  intro Φ K hΦ hLip hK ε a₀ ρ g hprod T hT hε hρ x y δ hδ hx hy hxy hres
  have hε' : CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => T)
      (Real.exp ((t + 2) ^ 1)) ε.log :=
    CoefficientBound.mono _ _ (fun _ => hT) hε
      (hslow.trans (Real.exp_le_exp.mpr (by simpa only [pow_one] using
        (hbt.trans (show t ≤ t + 2 by linarith)))))
  exact (hfreeze D (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) t ht
    (hD.mono D hqt) (by simpa only [Fintype.card_unit, Nat.cast_one] using ht1)
    Φ K hΦ hLip (hK.trans (Real.exp_le_exp.mpr hqt)) ε a₀ ρ g hprod
    (fun _ : Unit => T) (fun _ => hT) hε' x y δ hδ hx hy hxy
    (hsolve ρ hρ x y hres).1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcC) hδ)

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3

noncomputable def sharedFreeFactorFreezingConstant (s : ℕ) : ℕ :=
  (RationalFilteredNilmanifold.exists_sharedFreeFactorFreezing.{0} s).choose

end Erdos3

end

section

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
  (B₀ : D.CoefficientBases Q)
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

theorem CoefficientBases.exists_invariant_native_comparison_model
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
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
             (∀ x ∈ U.filtration.layer s r, Z.frequency x = 0) ∧
             (∀ i z, z ∈ U.realSubgroup s r → ∀ x, Z.observable i (z • x) = Z.observable i x) ∧
             ∀ i x, Z.observable i (QuotientGroup.mk x) =
               V.pairedObservable T i (QuotientGroup.mk (realificationMap
                 (hnil := M.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ x))) := by
  intro S hS
  obtain ⟨J, hJ, M, U, hU, hUc, hcentral, hframe, hmatrix, hlattice, hZ⟩ :=
    D.exists_native_comparison_model E T hbQ hT F V g hg D' hTfil hs hP' hQP'
  refine ⟨J, hJ, M, U, hU, hUc, hcentral, hframe, hmatrix, hlattice, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S r) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 M.basis
  obtain ⟨Z, hfreqZ, hobs⟩ := hZ
  have hzero := B₀.native_comparison_frequency_zero D E T hbQ hT V g hg D'
    hTfil hfreq J M U hU Z.frequency hfreqZ
  exact ⟨Z, hfreqZ, hzero,
    (fun i z hz x => Z.rank_invariant_of_frequency_zero U hzero z hz i x), hobs⟩

end Erdos3.NativeRankRelation.CommonData

end

section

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
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_uniform_lower_comparison_model
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    let hS := D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil
    ∃ B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j),
      (∀ j a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => E.basis)).repr
        (B j a : Fin 2 → D.CoefficientFreeLieAlgebra) i) ≤ sharedFreeComparisonBasisBudget Q P') ∧
      let φ := SubspaceFreeLift.evaluation S B (piRank (fun _ : Fin 2 => E) (fun _ => T)).filtration hS
      ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
          (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
        ∃ U : M.DegreeRankStructure (r + 1),
          U.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
          U.ComplexityLE (sharedFreeComparisonModelBudget s Q P') ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1)) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 M.basis
           ∃ Z : M.UnitVerticalObservable (U.realSubgroup s (r + 1))
               (Fin W.family.outputDim × Fin W.family.outputDim) (sharedFreeComparisonModelBudget s Q P'),
             (∀ i x, Z.observable i (QuotientGroup.mk x) =
               V.pairedObservable T i (QuotientGroup.mk (realificationMap
                 (hnil := M.filtration.lowerCentralSeries_eq_bot)
                 (hM := (pi (fun _ : Fin 2 => E)).filtration.lowerCentralSeries_eq_bot) φ x))) ∧
             M.HasUniformLowerRankUnitFamily U Z.observable (fun _ : Unit => 1)
               (sharedFreeLowerComparisonBudget s Q P')) := by
  intro S hS
  obtain ⟨J, hJ, M, U, hU, hUc, _, _, _, _, hZ⟩ :=
    B₀.exists_invariant_native_comparison_model D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP'
  refine ⟨J, hJ, M, U, hU, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 M.basis
  obtain ⟨Z, _, hzero, _, hobs⟩ := hZ
  refine ⟨Z, hobs, ?_⟩
  have hpM : 0 ≤ sharedFreeComparisonModelBudget s Q P' :=
    (Nat.cast_nonneg _).trans hUc.1.1
  exact UnitVerticalObservable.hasUniformLowerRankUnitFamily M U Z
    (fun _ : Unit => 1) hpM hUc hzero

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_lower_factored_family {τ : Type*}
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P')
    (A K U : τ → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hA0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A t) = 1)
    (hK0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K t) = 1)
    (hU0 : ∀ t, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U t) = 1)
    (hA : ∀ t (d : Fin s), coefficients (A t).log (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ)
    (hK : ∀ t (d : Fin s), coefficients (K t).log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (hU : ∀ t (d : Fin s), coefficients (U t).log (Finsupp.single () (d.val + 1)) ∈
      (fourPetalSpace (D.dependentFreeSpan d)
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) :
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
        (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
      ∃ Tm : M.DegreeRankStructure (r + 1),
        Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
        Tm.ComplexityLE (sharedFreeComparisonModelBudget s Q P') ∧
        M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
          (fun t (i : Fin W.family.outputDim × Fin W.family.outputDim) x =>
            V.observable i.1 (QuotientGroup.mk
              (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (A t * K t * U t))) *
            star (V.observable i.2 (QuotientGroup.mk
              (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (A t)))))
          (sharedFreeLowerComparisonBudget s Q P') := by
  intro S
  obtain ⟨J, _, M, Tm, hTm, hTmc, hZ⟩ :=
    B₀.exists_uniform_lower_comparison_model D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP'
  refine ⟨M, Tm, hTm, hTmc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] SubspaceFreeLift.Algebra S (r + 1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 M.basis
  obtain ⟨Z, hobs, huniform⟩ := hZ
  apply huniform.realizeFamily
  intro t
  obtain ⟨u, hu0, _, hu⟩ := D.exists_native_factored_comparison_orbit E T hbQ hT V g hg D'
    hTfil (by omega) (A t) (K t) (U t) (hA0 t) (hK0 t) (hU0 t) (hA t) (hK t) (hU t)
    J M Tm hTm
  refine ⟨u, hu0, ?_⟩
  intro i x
  exact SubspaceFreeLift.native_pair_observable_eval E T S J
    (D.comparisonCoefficientSpace_le_layer E T hbQ hT V g hg D' hTfil)
    M Tm V Z hobs ![A t * K t * U t, A t] u hu i x

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_shared_free_lower_factorization
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let Lc := sharedFreeCommonCorrectionBudget s Q P'
    let Lv := sharedFreePetalLiftBudget s Q P'
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-Λ) * H'.card ≤ (J.card : ℝ) ∧
        ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
          (m : ℕ) (Γ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
          (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
          (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * (Lc + Lv)) ∧
          E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
          (∀ d : Fin s, coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
            ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
              (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ) ∧
          (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp Lv) ∧
          (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
            ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp Lv) ∧
          ∃ (x : {h // h ∈ J} → Fin r₀ → ℤ)
            (ε A K U ρ : {h // h ∈ J} →
              E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ h : {h // h ∈ J},
              (∀ j, |x h j| ≤ (R₀ j : ℤ)) ∧ h.val = h₀ + η (x h) ∧
              (A h).log = Γ.log + positiveUnivariate
                (fun d => α d + ∑ j, (x h j : ℝ) • β j d) ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (ε h) = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A h) = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K h) = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U h) = 1 ∧
              E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (ρ h) = 1 ∧
              CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                (Real.exp Lc + Real.exp Lv) (ε h).log ∧
              CoefficientGrid (E.basis.baseChange ℝ) m (ρ h).log ∧
              ε h * A h * K h * U h * ρ h = g h.val ∧
              ∀ d : Fin s,
                coefficients (K h).log (Finsupp.single () (d.val + 1)) ∈
                  (T.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
                coefficients (U h).log (Finsupp.single () (d.val + 1)) ∈
                  (fourPetalSpace (D.dependentFreeSpan d)
                    (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) ∧
            (∃ M₀ : ℕ, 0 < M₀ ∧
              (M₀ : ℝ) ≤ Real.exp ((P' + sharedFreeFactorFreezingConstant s) ^
                sharedFreeFactorFreezingConstant s) ∧
              (∀ (h : {h // h ∈ J}) (y z : Unit → ℤ),
                (∀ j, (M₀ : ℤ) ∣ y j - z j) →
                ((QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) y (ρ h)) : E.Space) =
                  QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) z (ρ h))) ∧
                ((QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) y (ρ h))⁻¹ : E.Space) =
                  QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) z (ρ h))⁻¹)) ∧
              ∀ (h : {h // h ∈ J}) i (y z : Unit → ℤ) (δ : ℝ), 0 ≤ δ →
                (∀ j, |(y j : ℝ)| ≤ N) → (∀ j, |(z j : ℝ)| ≤ N) →
                (∀ j, |(y j : ℝ) - z j| ≤ (N : ℝ) * δ) →
                (∀ j, (M₀ : ℤ) ∣ y j - z j) →
                ‖V.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y (g h.val))) -
                  V.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (ε h) *
                     E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y
                       (A h * K h * U h) *
                     E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (ρ h)))‖ ≤
                  Real.exp ((P' + sharedFreeFactorFreezingConstant s) ^
                    sharedFreeFactorFreezingConstant s) * δ) ∧
            let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
            ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
                (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
              ∃ Tm : M.DegreeRankStructure (r + 1),
                Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
                Tm.ComplexityLE (sharedFreeComparisonModelBudget s Q P') ∧
                M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                  (fun h (i : Fin W.family.outputDim × Fin W.family.outputDim) y =>
                    V.observable i.1 (QuotientGroup.mk
                      (E.filtration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) y (A h * K h * U h))) *
                    star (V.observable i.2 (QuotientGroup.mk
                      (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y (A h)))))
                  (sharedFreeLowerComparisonBudget s Q P') := by
  intro B Λ Lc Lv
  classical
  obtain ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m, Γ, α, β,
      hrank, hproper, hm, hmb, hΓ0, hΓ, hα, hβ, hfamily⟩ :=
    D.exists_shared_free_full_orbit_factorization E T hbQ hT F V g hg D'
      hTfil hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  choose x hx hspace ε A K U ρ hAl hε0 hA0 hK0 hU0 hρ0 hε hρ hprod hKU using
    (fun h : {h // h ∈ J} => hfamily h.val h.property)
  have hAc : ∀ (h : {h // h ∈ J}) (d : Fin s),
      coefficients (A h).log (Finsupp.single () (d.val + 1)) ∈
        ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ := by
    intro h d
    rw [hAl h]
    exact affine_refined_coefficient_mem D.coefficientFreeSpan D.dependentFreeSpan
      (fun d : Fin s => D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)
      Γ.log α β (fun j => (x h j : ℝ)) hΓ (fun d => (hα d).1) (fun j d => (hβ j d).1) d
  refine ⟨D₁, hsub, hspaces, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m, Γ, α, β,
    hrank, hproper, hm, hmb, hΓ0, hΓ, hα, hβ, x, ε, A, K, U, ρ, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, hspace h, hAl h, hε0 h, hA0 h, hK0 h, hU0 h, hρ0 h,
      hε h, hρ h, hprod h, hKU h⟩
  · have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
    obtain ⟨M₀, hM₀, hM₀b, hperiod, hfreeze⟩ :=
      (RationalFilteredNilmanifold.exists_sharedFreeFactorFreezing.{0} s).choose_spec.2
        E hQ hQP' hP' hT.1 m hm hmb
    refine ⟨M₀, hM₀, hM₀b, (fun h y z hres => hperiod (ρ h) (hρ h) y z hres), ?_⟩
    intro h i y z δ hδ hy hz hyz hres
    exact hfreeze (V.observable i) V.lipBound (V.norm i) (V.lipschitz i) V.lip_bound
      (ε h) (A h * K h * U h) (ρ h) (g h.val)
      (by simpa only [mul_assoc] using hprod h) (N : ℝ)
      (by exact_mod_cast NeZero.pos N) (hε h) (hρ h) y z δ hδ hy hz hyz hres
  · exact B₀.exists_lower_factored_family D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP' A K U hA0 hK0 hU0 hAc
      (fun h d => (hKU h d).1) (fun h d => (hKU h d).2)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticPairStepDrop
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_intrinsic_step_drop (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p →
      ∀ T : D.Niltest (fun _ : σ => 1), T.ComplexityLE p →
      ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
        (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (e '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
        ∀ η : L →ₗ[ℚ] ℚ,
          (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
            T.observable (z • x) = CircleFourier.character
              ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
          D.filtration.ControlledSymbolFactorization e ω hF η (fun i => (lengths i : ℝ))
            (T.symbol e ω hF) ((p + C) ^ C) := by
  cases s with
  | zero => omega
  | succ s =>
    have hs' : 1 ≤ s := by omega
    obtain ⟨c, _, hI⟩ := exists_translated_step_drop s hs'
    obtain ⟨C, hC, hstep⟩ := exists_biased_chosen_basis_step_drop s c hI
    refine ⟨C, hC, ?_⟩
    intro σ L _ _ _ _ d _ _ _ _ D p hp T hT
    obtain ⟨a, v, _grid, _hv, _central, hA, _rest⟩ := D.exists_controlled_adapted_basis hp hT.1
    obtain ⟨τS, hSA, hSM, hST⟩ := exists_real_module_topology
      (D.filtration.squareFinBasis a v (hA 2))
    let : TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := τS
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hSA
    let : ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hSM
    let : T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) := hST
    obtain ⟨τQ, hQA, hQM, hQT⟩ := exists_real_module_topology
      (D.filtration.reducedSquareBasis a v hA)
    let : TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := τQ
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := hQA
    let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := hQM
    let : T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := hQT
    obtain ⟨e, ω, hF, _N, _hN, _hin, _hout, he, _geometry, hconstruct⟩ :=
      hstep hs' D p hp T hT
    obtain ⟨g, hg⟩ := D.filtration.nativePolynomialOrbit_surjective
      (fun _ : σ => 1) e ω hF T.orbit
    refine ⟨e, ω, hF, he, ?_⟩
    intro η hvert origin lengths hlengths hσ hlarge hbias
    have hresult := hconstruct g hg η hvert origin lengths hlengths hσ hlarge hbias
    rw [← T.symbol_of_native e ω hF g hg] at hresult
    exact hresult

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

structure NativeAntisymmetricPairFactorization {p q : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
    (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
      Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))) (r : ℝ) where
  [topology : TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  basis : Basis (Fin (finrank ℚ V.AntisymmetricPairAlgebra)) ℚ V.AntisymmetricPairAlgebra
  weight : Fin (finrank ℚ V.AntisymmetricPairAlgebra) → ℕ
  adapted : ∀ k, (pi V.antisymmetricPairModels).filtration.layer k =
    Submodule.span ℚ (basis '' {l | k ≤ weight l})
  height : ∀ a b, rationalLogHeight ((pi V.antisymmetricPairModels).basis.repr (basis a) b) ≤ r
  factorization : (pi V.antisymmetricPairModels).filtration.ControlledSymbolFactorization
    basis weight adapted (piFrequency V.antisymmetricPairFrequencies) (fun _ : Fin 2 => (N : ℝ))
    (V.antisymmetricPairNiltest.symbol basis weight adapted) r

noncomputable def NativeAntisymmetricPairFactorization.mono {p q r r' : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
    {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
      Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
    (F : NativeAntisymmetricPairFactorization V r) (hrr' : r ≤ r') :
    NativeAntisymmetricPairFactorization V r' := by
  letI := F.topology
  letI := F.topologicalAdd
  letI := F.continuousSMul
  letI := F.hausdorff
  exact { F with
    height := fun a b => (F.height a b).trans hrr'
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.antisymmetricPairModels).filtration F.basis F.weight F.adapted F.factorization hrr'
      (fun _ => by exact_mod_cast NeZero.pos N) }

theorem exists_antisymmetric_pair_step_drop :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))),
      Real.exp ((p + q + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeAntisymmetricPairFactorization V ((p + q + C) ^ C)) := by
  obtain ⟨a, _, hstep⟩ := exists_intrinsic_step_drop (∑ k, mixedCorrelationDegree 1 k)
    (by decide)
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + (X + 2) ^ 2 + 3) + 4
  let R := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 1 + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ i j V hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let r := productNiltestBudget (antisymmetricPairBudget p q) + (p + q) + 2
  have hprod : 0 ≤ productNiltestBudget (antisymmetricPairBudget p q) := by
    have hbase := V.antisymmetricPairBudget_four_le
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hqr : q ≤ r := by dsimp [r]; linarith
  have h2r : 2 ≤ r := by dsimp [r]; linarith
  have hTr : productNiltestBudget (antisymmetricPairBudget p q) ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hq.trans hqr
  have hcost : r + 1 + (r + a) ^ a ≤ (p + q + C) ^ C := by
    simpa [X, Q, R, r, antisymmetricPairBudget, raisedNiltestBudget,
      productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget (p + q) (add_nonneg hp hq)
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hheight : r + 1 ≤ (p + q + C) ^ C := by linarith
  have hfactor : (r + a) ^ a ≤ (p + q + C) ^ C := by linarith
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology (productFinBasis V.antisymmetricPairModels)
  let : TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := htM
  let : T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := htT
  let D := pi V.antisymmetricPairModels
  let T := V.antisymmetricPairNiltest
  obtain ⟨e, ω, hF, he, hconstruct⟩ := hstep D hr T (V.antisymmetricPairNiltest_complexity.mono hTr)
  have hbias : Real.exp (-r) ≤ ‖𝔼 n ∈ translatedIntegerBox 0 (fun _ : Fin 2 => N), T.eval n‖ := by
    have hzero : translatedIntegerBox 0 (fun _ : Fin 2 => N) = integerBox (fun _ : Fin 2 => N) := by
      ext n
      simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
    rw [hzero]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans V.antisymmetricPairNiltest_bias
  have hf := hconstruct (piFrequency V.antisymmetricPairFrequencies)
    V.antisymmetricPairNiltest_vertical 0 (fun _ : Fin 2 => N)
    (fun _ => NeZero.pos N) (by simpa using h2r)
    (fun _ => (Real.exp_le_exp.mpr hfactor).trans hN) hbias
  exact ⟨{
    topology := τ
    topologicalAdd := htA
    continuousSMul := htM
    hausdorff := htT
    basis := e
    weight := ω
    adapted := hF
    height := fun a b => (he a b).trans hheight
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration e ω hF hf hfactor (fun _ => by exact_mod_cast NeZero.pos N) }⟩

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

structure NativeCubicPairFactorization {p q : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
    {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
    (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
      Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))) (r : ℝ) where
  [topology : TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  basis : Basis (Fin (finrank ℚ V.CubicPairAlgebra)) ℚ V.CubicPairAlgebra
  weight : Fin (finrank ℚ V.CubicPairAlgebra) → ℕ
  adapted : ∀ k, (pi V.cubicPairModels).filtration.layer k =
    Submodule.span ℚ (basis '' {l | k ≤ weight l})
  height : ∀ a b, rationalLogHeight ((pi V.cubicPairModels).basis.repr (basis a) b) ≤ r
  factorization : (pi V.cubicPairModels).filtration.ControlledSymbolFactorization
    basis weight adapted (piFrequency V.cubicPairFrequencies) (fun _ : Fin 3 => (N : ℝ))
    (V.cubicPairNiltest.symbol basis weight adapted) r

noncomputable def NativeCubicPairFactorization.mono {p q r r' : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
    {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
    {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
      Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
    (F : NativeCubicPairFactorization V r) (hrr' : r ≤ r') : NativeCubicPairFactorization V r' := by
  letI := F.topology
  letI := F.topologicalAdd
  letI := F.continuousSMul
  letI := F.hausdorff
  exact { F with
    height := fun a b => (F.height a b).trans hrr'
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.cubicPairModels).filtration F.basis F.weight F.adapted F.factorization hrr'
      (fun _ => by exact_mod_cast NeZero.pos N) }

theorem exists_cubic_pair_step_drop :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))),
      Real.exp ((p + q + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeCubicPairFactorization V ((p + q + C) ^ C)) := by
  obtain ⟨a, _, hstep⟩ := exists_intrinsic_step_drop (∑ _ : CubicReplicatedIndex, 1) (by decide)
  let X : Polynomial ℕ := Polynomial.X
  let Q := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let R := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 1 + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ i j shift V hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let r := productNiltestBudget (cubicPairBudget p q) + (p + q) + 3
  have hprod : 0 ≤ productNiltestBudget (cubicPairBudget p q) := by
    have hbase := V.cubicPairBudget_six_le
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hqr : q ≤ r := by dsimp only [r]; linarith only [hp, hprod]
  have h3r : 3 ≤ r := by dsimp only [r]; linarith only [hp, hq, hprod]
  have hTr : productNiltestBudget (cubicPairBudget p q) ≤ r := by dsimp only [r]; linarith only [hp, hq]
  have hr : 0 ≤ r := hq.trans hqr
  have hcost : r + 1 + (r + a) ^ a ≤ (p + q + C) ^ C := by
    simpa [X, Q, R, r, cubicPairBudget, raisedNiltestBudget,
      productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget (p + q) (add_nonneg hp hq)
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hheight : r + 1 ≤ (p + q + C) ^ C := by linarith only [hcost, hpow]
  have hfactor : (r + a) ^ a ≤ (p + q + C) ^ C := by linarith only [hcost, hr]
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology (productFinBasis V.cubicPairModels)
  let : TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra) := htM
  let : T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra) := htT
  let D := pi V.cubicPairModels
  let T := V.cubicPairNiltest
  obtain ⟨e, ω, hF, he, hconstruct⟩ := hstep D hr T (V.cubicPairNiltest_complexity.mono hTr)
  have hbias : Real.exp (-r) ≤ ‖𝔼 n ∈ translatedIntegerBox 0 (fun _ : Fin 3 => N), T.eval n‖ := by
    have hzero : translatedIntegerBox 0 (fun _ : Fin 3 => N) = integerBox (fun _ : Fin 3 => N) := by
      ext n
      simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
    rw [hzero]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans V.cubicPairNiltest_bias
  have hf := hconstruct (piFrequency V.cubicPairFrequencies) V.cubicPairNiltest_vertical
    0 (fun _ : Fin 3 => N) (fun _ => NeZero.pos N) (by simpa using h3r)
    (fun _ => (Real.exp_le_exp.mpr hfactor).trans hN) hbias
  exact ⟨{
    topology := τ
    topologicalAdd := htA
    continuousSMul := htM
    hausdorff := htT
    basis := e
    weight := ω
    adapted := hF
    height := fun a b => (he a b).trans hheight
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration e ω hF hf hfactor (fun _ => by exact_mod_cast NeZero.pos N) }⟩

end Erdos3

end

section

namespace Erdos3
open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_finite_product_vertical_step_drop (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
      {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (T : ∀ i, (D i).Niltest (fun _ : σ => 1)) {p : ℝ} (hp : 0 ≤ p)
      (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p),
      ∃ (b : Basis (Fin (finrank ℚ (∀ i, L i))) ℚ (∀ i, L i))
        (ω : Fin (finrank ℚ (∀ i, L i)) → ℕ)
        (hF : ∀ j, (pi D).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi D).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        ∀ eta : ∀ i, L i →ₗ[ℚ] ℚ,
          (∀ i z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
            (T i).observable (z • x) = CircleFourier.character
              ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
                (T i).observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, ∏ i, (T i).eval x‖ →
          (pi D).filtration.ControlledSymbolFactorization b ω hF (piFrequency eta)
            (fun i => (lengths i : ℝ)) ((piNiltest D T hp hι hT).symbol b ω hF)
            ((p + C) ^ C) := by
  obtain ⟨a, _ha, hstep⟩ := exists_intrinsic_step_drop s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + 1 + (Q + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro ι σ _ _ _ L _ _ d _ _ _ _ _ _ _ _ D T p hp hι hT
  let q := productNiltestBudget p + p + 2
  have hprod : 0 ≤ productNiltestBudget p := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hTq : productNiltestBudget p ≤ q := by dsimp [q]; linarith
  have hcost : q + 1 + (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Q, q, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget p hp
  have hheight : q + 1 ≤ (p + C) ^ C := by
    have : 0 ≤ (q + a) ^ a := by positivity
    linarith
  have hfactor : (q + a) ^ a ≤ (p + C) ^ C := by linarith
  obtain ⟨b, ω, hF, hb, hconstruct⟩ :=
    hstep (pi D) hq (piNiltest D T hp hι hT)
      ((piNiltest_complexity D T hp hι hT).mono hTq)
  refine ⟨b, ω, hF, fun i j => (hb i j).trans hheight, ?_⟩
  intro eta hvert origin lengths hlength hσ hlarge hbias
  have hpair : Real.exp (-q) ≤
      ‖𝔼 x ∈ translatedIntegerBox origin lengths, (piNiltest D T hp hι hT).eval x‖ := by
    simp_rw [piNiltest_eval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias
  have hf := hconstruct (piFrequency eta) (piNiltest_vertical D T eta hp hι hT hvert)
    origin lengths hlength (hσ.trans hpq)
    (fun i => (Real.exp_le_exp.mpr hfactor).trans (hlarge i)) hpair
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono
    (pi D).filtration b ω hF hf hfactor (fun i => by exact_mod_cast hlength i)

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_antisymmetric_pair_orbit_factors :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (_F : NativeAntisymmetricPairFactorization V r), 0 ≤ r →
      Real.exp ((p + q + r + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) ((p + q + r + C) ^ C)) := by
  obtain ⟨a, _, hconstruct⟩ := exists_native_polynomial_orbit_factors
    (∑ k, mixedCorrelationDegree 1 k)
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V F hr hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := u + raisedNiltestBudget u + 4
  let t := productNiltestBudget b + u + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have h2t : 2 ≤ t := by dsimp [t]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  let := F.topology
  let := F.topologicalAdd
  let := F.continuousSMul
  let := F.hausdorff
  let D := pi V.antisymmetricPairModels
  have hfactor : D.filtration.ControlledSymbolFactorization F.basis F.weight F.adapted
      (piFrequency V.antisymmetricPairFrequencies) (fun _ : Fin 2 => (N : ℝ))
      (D.filtration.realPolynomialSymbolHom F.basis F.weight F.adapted
        (fun _ => 1) V.antisymmetricPairPolynomial) t := by
    have h := F.factorization
    rw [V.antisymmetricPairNiltest_symbol] at h
    exact NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration F.basis F.weight F.adapted h hrt (fun _ => by exact_mod_cast NeZero.pos N)
  obtain ⟨R⟩ := hconstruct D F.basis F.weight F.adapted ht
    (V.antisymmetricPairNiltest_complexity.1.mono D htest) (by simpa using h2t)
    (fun a b => (F.height a b).trans hrt) V.antisymmetricPairPolynomial
    (piFrequency V.antisymmetricPairFrequencies) (fun _ : Fin 2 => (N : ℝ))
    (fun _ => (Real.exp_le_exp.mpr hcost).trans hN) hfactor
  exact ⟨R.mono hcost (fun _ => by exact_mod_cast NeZero.pos N)⟩

end Erdos3

end

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

theorem pair_top_agreement (x : ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)
    (hx : x ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ k, mixedCorrelationDegree 1 k)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 1) x) := by
  have h := R.kills_top x hx
  rw [V.antisymmetricPairFrequency_real] at h
  linarith

theorem pair_middle_top_agreement (α : (Fin 2) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
        (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.antisymmetricPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
        (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) α)) := by
  apply R.pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem pair_middle_bracket_agreement (α β : (Fin 2) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.antisymmetricPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
            (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) α),
        realificationLieHom (V.antisymmetricPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
            (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.antisymmetricPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
            (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) α),
        realificationLieHom (V.antisymmetricPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin 2) ℚ
            (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) β)⁆ := by
  have h := R.middle_bracket_frequency α β hαβ
  rw [V.antisymmetricPairFrequency_real] at h
  simp only [LieHom.map_lie] at h
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

theorem pair_eval_factors (n : Fin 2 → ℤ) :
    W.antisymmetricKernel i j (n 0) (n 1) * star (V.test.eval n) =
      V.antisymmetricPairNiltest.observable (QuotientGroup.mk
        ((pi V.antisymmetricPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 2 => 1) (fun k => (n k : ℝ)) R.slow *
          (pi V.antisymmetricPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 2 => 1) (fun k => (n k : ℝ)) R.middle *
          (pi V.antisymmetricPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin 2 => 1) (fun k => (n k : ℝ)) R.rational)) := by
  rw [← V.antisymmetricPairNiltest_eval n]
  exact R.eval_niltest V.antisymmetricPairNiltest V.antisymmetricPairPolynomial_eq_test n

theorem pair_top_layer_invariant (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ k, mixedCorrelationDegree 1 k)) (x : (pi V.antisymmetricPairModels).Space) :
    V.antisymmetricPairNiltest.observable (z • x) = V.antisymmetricPairNiltest.observable x := by
  have htop : z ∈ (pi V.antisymmetricPairModels).filtration.realification.subgroup
      (∑ k, mixedCorrelationDegree 1 k) :=
    (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.antisymmetricPairNiltest_vertical z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.NativePolynomialOrbitFactors

end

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

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))

noncomputable def pairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.antisymmetricPairModels k).Niltest (fun _ : Fin 2 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some k => ![(W.pairComponent a 0 1).conjugate, W.pairComponent b 1 0] k

theorem pairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.pairComparisonTests a b k).ComplexityLE (antisymmetricPairBudget p q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le)
      (V.antisymmetricPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact V.antisymmetricPairTests_complexity (some 0)
    · exact V.antisymmetricPairTests_complexity (some 1)

theorem pairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.antisymmetricPairModels k).RealGroup)
    (hz : z ∈ (V.antisymmetricPairModels k).filtration.realification.subgroup
      (∑ l, mixedCorrelationDegree 1 l)) (x : (V.antisymmetricPairModels k).Space) :
    (V.pairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.antisymmetricPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.pairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact Niltest.conjugate_vertical _ _ (W.pairComponent_vertical a 0 1) z hz x
    · exact W.pairComponent_vertical b 1 0 z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

noncomputable def pairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.antisymmetricPairModels).Niltest (fun _ : Fin 2 => 1) :=
  piNiltest V.antisymmetricPairModels (V.pairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le)
    (by simpa using (show (3 : ℝ) ≤ antisymmetricPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le))
    (V.pairComparisonTests_complexity a b)

theorem pairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.pairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (antisymmetricPairBudget p q)) :=
  piNiltest_complexity V.antisymmetricPairModels (V.pairComparisonTests a b) _ _ _

theorem pairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.pairComparisonNiltest a b).orbit = V.antisymmetricPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.antisymmetricPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem pairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.antisymmetricPairModels).Space) :
    (V.pairComparisonNiltest a b).observable x =
      star (W.vertical.observable a (productProjection V.antisymmetricPairModels (some 0) x)) *
        W.vertical.observable b (productProjection V.antisymmetricPairModels (some 1) x) := by
  change (∏ k, (V.pairComparisonTests a b k).observable
    (productProjection V.antisymmetricPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (star (W.vertical.observable a
    (productProjection V.antisymmetricPairModels (some 0) x)) *
      W.vertical.observable b (productProjection V.antisymmetricPairModels (some 1) x)) = _
  exact one_mul _

theorem pairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z ∈ (pi V.antisymmetricPairModels).filtration.realification.subgroup
      (∑ l, mixedCorrelationDegree 1 l)) (x : (pi V.antisymmetricPairModels).Space) :
    (V.pairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.antisymmetricPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.pairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.antisymmetricPairModels (V.pairComparisonTests a b)
    V.antisymmetricPairFrequencies _ _ _ (V.pairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

theorem pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ k, mixedCorrelationDegree 1 k)) (x : (pi V.antisymmetricPairModels).Space) :
    (V.pairComparisonNiltest a b).observable (z • x) =
      (V.pairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.antisymmetricPairModels).filtration.realification.subgroup
      (∑ k, mixedCorrelationDegree 1 k) :=
    (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.pairComparisonNiltest_vertical a b z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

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

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

noncomputable def pairFrozenVector (k : Fin 2)
    (a b : (pi V.antisymmetricPairModels).RealGroup) (out : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.vertical.observable out (productProjection V.antisymmetricPairModels (some k)
    (QuotientGroup.mk (R.frozenMiddleValue a b x)))

theorem pairFrozenVector_unit (k : Fin 2)
    (a b : (pi V.antisymmetricPairModels).RealGroup) (x : Fin 2 → ℤ) :
    ∑ out, ‖R.pairFrozenVector k a b out x‖ ^ 2 = 1 :=
  W.vertical.unit _

def HasPairFrozenEquivalence (u b : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp u →
    ∀ a r : (pi V.antisymmetricPairModels).RealGroup,
      (∀ i, |((pi V.antisymmetricPairModels).basis.baseChange ℝ).repr a.coord i| ≤ Real.exp u) →
      ((pi V.antisymmetricPairModels).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
      NativeIntegerVectorEquivalence 1 b (R.pairFrozenVector 0 a r) (R.pairFrozenVector 1 a r)

end NativePolynomialOrbitFactors

theorem exists_antisymmetric_pair_frozen_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)],
      0 ≤ r → 0 ≤ u → R.HasPairFrozenEquivalence u ((p + q + r + u + C) ^ C) := by
  obtain ⟨a, _, hfrozen⟩ := exists_native_frozen_middle_expansion 1
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j V R _ _ _ _ hr hu m hm hmb left right hleft hright
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u
  let b := v + raisedNiltestBudget v + 4
  let t := productNiltestBudget b + v + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have htC : t ≤ (p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + a) ^ a ≤ (p + q + r + u + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hsum
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + q + r + u + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr (hpt.trans htC))
  refine ⟨hdim, hdim, ?_⟩
  intro out₀ out₁
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨F⟩ := hfrozen (pi V.antisymmetricPairModels) (R.mono hrt hN)
    (V.pairComparisonNiltest out₀ out₁) ht ((V.pairComparisonNiltest_complexity out₀ out₁).mono htest)
    (R.pair_comparison_invariant out₀ out₁) m hm (hmb.trans (Real.exp_le_exp.mpr hut)) left right
    (fun k => (hleft k).trans (Real.exp_le_exp.mpr hut)) hright
  have hF : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
      ((p + q + r + u + C) ^ C) (fun x =>
        star ((V.pairComparisonNiltest out₀ out₁).observable
          (QuotientGroup.mk (R.frozenMiddleValue left right x))))) :=
    ⟨F.conjugate.mono hcost⟩
  simpa only [V.pairComparisonNiltest_observable, star_mul, star_star,
    NativePolynomialOrbitFactors.pairFrozenVector, mul_comm] using hF

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_pair_step_drop :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q r : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧ 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ i' j' : Fin M.outputDim,
                ∃ V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 r
                  Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
                  (fun z => M.antisymmetricKernel i' j' ((z 0).val : ℤ) ((z 1).val : ℤ)),
                  Nonempty (NativeAntisymmetricPairFactorization V ((p + C) ^ C)) := by
  obtain ⟨A, _, hcorr⟩ := exists_quadratic_pair_correlator
  obtain ⟨B, _, hdrop⟩ := exists_antisymmetric_pair_step_drop
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (2 * T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let t := (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcost : t + (2 * t + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (2 * t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hcost
  obtain ⟨q, hq, hqt, H, hH, hdense, M, i, hderiv, i', j', ⟨V⟩⟩ := hcorr hp f hf hG
  have hpair : (q + t + B) ^ B ≤ (p + C) ^ C := by
    apply le_trans _ hBC
    apply pow_le_pow_left₀ (by positivity)
    change q + t + B ≤ 2 * t + B
    linarith
  obtain ⟨F⟩ := hdrop V ((Real.exp_le_exp.mpr hpair).trans hN)
  exact ⟨q, t, hq, hqt.trans htC, ht, htC, H, hH, hdense, M, i, hderiv, i', j', V,
    ⟨F.mono hpair⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OriginalMixedRootEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedSampledInput {d : ℕ} (π : Fin (d + 3) → Fin 2) (x : Fin 2 → ℤ) :
    MixedReplicatedIndex (d + 2) → ℤ :=
  mixedReplicatedInput (x (π 0)) (fun j => x (π j.succ))

theorem mixedSampledInput_slots {d : ℕ} (π : Fin (d + 3) → Fin 2) (x : Fin 2 → ℤ) :
    mixedSampledInput π x =
      mixedSlotInput (x (π 0)) (x (π 1)) (fun j => x (π j.succ.succ)) := by
  unfold mixedSampledInput mixedSlotInput
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem mixedSampledInput_coordinates {d : ℕ} (π : Fin (d + 3) → Fin 2) (x : Fin 2 → ℤ) :
    (fun j => x (π (mixedInputCoordinate (d + 1) j))) = mixedSampledInput π x := by
  exact (mixedInputCoordinate_eval (d + 1) (fun k => x (π k))).trans
    (mixedSampledInput_slots π x).symm

theorem mixedSampledInput_map {d : ℕ} (π : Fin (d + 3) → Fin 2)
    (g : ℤ → ℤ) (x : Fin 2 → ℤ) :
    mixedSampledInput π (fun k => g (x k)) = fun k => g (mixedSampledInput π x k) := by
  rw [← mixedSampledInput_coordinates, ← mixedSampledInput_coordinates]

def mixedPermuteSample {d : ℕ} (e : Equiv.Perm (Fin (d + 2)))
    (π : Fin (d + 3) → Fin 2) : Fin (d + 3) → Fin 2 :=
  Fin.cases (π 0) (fun j => π (e j).succ)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mixedCoordinateIndex_coordinate (n : ℕ) (j : MixedReplicatedIndex (n + 1)) :
    mixedCoordinateIndex n (mixedInputCoordinate n j) = j := by
  rcases mixedReplicated_cases j with rfl | ⟨k, rfl⟩
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) k <;> rfl

def mixedAllCoordinates (s : ℕ) : List (MixedReplicatedIndex (s + 2)) :=
  List.ofFn (mixedCoordinateIndex (s + 1))

theorem mixedAllCoordinates_length (s : ℕ) : (mixedAllCoordinates s).length = s + 3 := by
  simp only [mixedAllCoordinates, List.length_ofFn]

theorem mixedAllCoordinates_nodup (s : ℕ) : (mixedAllCoordinates s).Nodup := by
  apply List.nodup_ofFn.mpr
  exact Function.LeftInverse.injective (mixedInputCoordinate_index (s + 1))

theorem mixedAllCoordinates_get (s : ℕ) (j : Fin (mixedAllCoordinates s).length) :
    (mixedAllCoordinates s).get j =
      mixedCoordinateIndex (s + 1) (Fin.cast (mixedAllCoordinates_length s) j) := by
  exact List.get_ofFn (mixedCoordinateIndex (s + 1)) j

theorem mem_mixedAllCoordinates (s : ℕ) (j : MixedReplicatedIndex (s + 2)) :
    j ∈ mixedAllCoordinates s := by
  apply List.mem_ofFn.mpr
  exact ⟨mixedInputCoordinate (s + 1) j, mixedCoordinateIndex_coordinate (s + 1) j⟩

def mixedCornerAssignmentEquiv (s : ℕ) :
    (Fin (mixedAllCoordinates s).length → Fin 2) ≃ (Fin (s + 3) → Fin 2) where
  toFun v j := v (Fin.cast (mixedAllCoordinates_length s).symm j)
  invFun v j := v (Fin.cast (mixedAllCoordinates_length s) j)
  left_inv v := by funext j; rfl
  right_inv v := by funext j; rfl

def mixedDiagonalCorner {s : ℕ} (v : Fin (s + 3) → Fin 2) (x : Fin 2 → ℤ) :
    MixedReplicatedIndex (s + 2) → ℤ := mixedSampledInput (fun k => (v k).rev) x

theorem mixedDiagonalCorner_zero {s : ℕ} (x : Fin 2 → ℤ) :
    mixedDiagonalCorner (fun _ : Fin (s + 3) => 0) x = fun _ => x 1 := by
  rw [mixedDiagonalCorner, ← mixedSampledInput_coordinates]
  rfl

def mixedDiagonalChoiceInput {s : ℕ} (x : Fin 2 → ℤ)
    (j : Fin 2 × MixedReplicatedIndex (s + 2)) : ℤ := x j.1.rev

theorem mixedDiagonalChoice_sum (s : ℕ) (x : Fin 2 → ℤ) :
    finiteChoiceCoordinateInput (mixedAllCoordinates s) (mixedDiagonalChoiceInput x) =
      fun _ => x 1 + x 0 := by
  funext j
  simp only [finiteChoiceCoordinateInput, mem_mixedAllCoordinates, ite_true,
    mixedDiagonalChoiceInput]
  change (∑ a : Fin 2, x a.rev) = x 1 + x 0
  exact Fin.sum_univ_two (fun a : Fin 2 => x a.rev)

theorem mixedDiagonalChoice_leaf (s : ℕ) (x : Fin 2 → ℤ)
    (v : Fin (mixedAllCoordinates s).length → Fin 2) :
    finiteChoiceLeafInput (mixedAllCoordinates s) v (mixedDiagonalChoiceInput x) =
      mixedDiagonalCorner (mixedCornerAssignmentEquiv s v) x := by
  rw [mixedDiagonalCorner, ← mixedSampledInput_coordinates]
  funext j
  let k : Fin (mixedAllCoordinates s).length :=
    Fin.cast (mixedAllCoordinates_length s).symm (mixedInputCoordinate (s + 1) j)
  have H := finiteChoiceLeafInput_get (mixedAllCoordinates s)
    (mixedAllCoordinates_nodup s) v (mixedDiagonalChoiceInput x) k
  rw [mixedAllCoordinates_get] at H
  have hk : mixedCoordinateIndex (s + 1) (Fin.cast (mixedAllCoordinates_length s) k) = j :=
    mixedCoordinateIndex_coordinate (s + 1) j
  rw [hk] at H
  exact H

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedDiagonalTensor
    (a : (Fin (s + 3) → Fin 2) → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∏ v, W.eval (a v) (mixedDiagonalCorner v x)

theorem mixedDiagonalTensor_norm
    (a : (Fin (s + 3) → Fin 2) → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.mixedDiagonalTensor a x‖ ≤ 1 := by
  rw [mixedDiagonalTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedDiagonalTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : (Fin (s + 3) → Fin 2) → Fin W.outputDim, ‖W.mixedDiagonalTensor a x‖ ^ 2 = 1 := by
  simp only [mixedDiagonalTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : Fin (s + 3) → Fin 2, ∑ a : Fin W.outputDim,
        ‖W.eval a (mixedDiagonalCorner v x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_diagonal_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p),
      NativeIntegerVectorEquivalence (s + 2) ((p + C) ^ C)
        (fun k (x : Fin 2 → ℤ) => W.eval k (fun _ => x 1 + x 0))
        W.mixedDiagonalTensor := by
  let : Nonempty (MixedReplicatedIndex (s + 2)) := replicatedMixed_nonempty (s + 2)
  obtain ⟨C, hC, hexpand⟩ := exists_finite_assignment_equivalence 1 (mixedAllCoordinates s)
  refine ⟨C, hC, ?_⟩
  intro p W
  let a : Fin 2 × MixedReplicatedIndex (s + 2) → Fin 2 := fun j => j.1.rev
  have hA (x : Fin 2 → ℤ) : (fun j => x (a j)) = mixedDiagonalChoiceInput x := rfl
  have E := (hexpand W (mixedAllCoordinates_nodup s)).coordinatePullback a
  have H : NativeIntegerVectorEquivalence (s + 2) ((p + C) ^ C)
      (fun k (x : Fin 2 → ℤ) => W.eval k (fun _ => x 1 + x 0))
      (fun b : (Fin (mixedAllCoordinates s).length → Fin 2) → Fin W.outputDim =>
        fun x => ∏ v, W.eval (b v) (mixedDiagonalCorner (mixedCornerAssignmentEquiv s v) x)) := by
    simpa only [hA, finiteChoiceExpansion, mixedDiagonalChoice_sum, mixedDiagonalChoice_leaf,
      replicatedMixed_card, Nat.add_sub_cancel] using E
  have hdim : (Fintype.card ((Fin (s + 3) → Fin 2) → Fin W.outputDim) : ℝ) ≤
      Real.exp ((p + C) ^ C) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, mixedAllCoordinates_length]
      using H.right_dimension
  apply H.of_coordinate_maps _ W.mixedDiagonalTensor id
    (fun b v => b (mixedCornerAssignmentEquiv s v)) (fun _ _ => rfl) _
    H.left_dimension hdim le_rfl
  intro b x
  exact ((mixedCornerAssignmentEquiv s).prod_comp
    (fun v => W.eval (b v) (mixedDiagonalCorner v x))).symm

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

abbrev MixedNonconstantCorner (s : ℕ) := {v : Fin (s + 3) → Fin 2 // v ≠ fun _ => 0}

theorem mixedNonconstantCorner_card (s : ℕ) :
    Fintype.card (MixedNonconstantCorner s) = 2 ^ (s + 3) - 1 := by
  simp [MixedNonconstantCorner, Fintype.card_subtype_compl]

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedDiagonalDerivative (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0))

noncomputable def mixedNonconstantTensor (a : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  star (∏ v, W.eval (a v) (mixedDiagonalCorner v.val x))

theorem mixedDiagonalDerivative_norm (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.mixedDiagonalDerivative a x‖ ≤ 1 := by
  rw [mixedDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem mixedNonconstantTensor_norm (a : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.mixedNonconstantTensor a x‖ ≤ 1 := by
  rw [mixedNonconstantTensor, norm_star, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedDiagonalDerivative_unit (x : Fin 2 → ℤ) :
    ∑ a, ‖W.mixedDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [mixedDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem mixedNonconstantTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : MixedNonconstantCorner s → Fin W.outputDim, ‖W.mixedNonconstantTensor a x‖ ^ 2 = 1 := by
  simp only [mixedNonconstantTensor, norm_star, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : MixedNonconstantCorner s, ∑ a : Fin W.outputDim,
        ‖W.eval a (mixedDiagonalCorner v.val x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem exists_mixed_diagonal_derivative_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p),
      NativeIntegerVectorEquivalence (s + 2) ((p + C) ^ C)
        W.mixedDiagonalDerivative W.mixedNonconstantTensor := by
  obtain ⟨A, _, hdiag⟩ := exists_mixed_diagonal_expansion s
  let m : ℕ := 2 ^ (s + 3) - 1
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C m * X + 2 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hsum : (p + A) ^ A + (m : ℝ) * p + 2 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hm : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have htwo : 2 * p ≤ (p + C) ^ C := by linarith
  have hnonconstant : (m : ℝ) * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hdimNonconstant : (Fintype.card (MixedNonconstantCorner s → Fin W.outputDim) : ℝ) ≤
      Real.exp ((m : ℝ) * p) := by
    simp only [Fintype.card_fun, mixedNonconstantCorner_card, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound m
      _ = _ := (Real.exp_nat_mul p m).symm
  refine ⟨(card_product_le_exp_two hdim hdim).trans (Real.exp_le_exp.mpr htwo),
    hdimNonconstant.trans (Real.exp_le_exp.mpr hnonconstant), ?_⟩
  intro a b
  let full : (Fin (s + 3) → Fin 2) → Fin W.outputDim := fun v =>
    if h : v = fun _ => 0 then a.1 else b ⟨v, h⟩
  obtain ⟨F⟩ := (hdiag W).expansion a.2 full
  have htensor (x : Fin 2 → ℤ) : W.mixedDiagonalTensor full x =
      W.eval a.1 (fun _ => x 1) *
        ∏ v : MixedNonconstantCorner s, W.eval (b v) (mixedDiagonalCorner v.val x) := by
    rw [mixedDiagonalTensor, Fintype.prod_eq_mul_prod_subtype_ne _ (fun _ => 0)]
    have hzero : full (fun _ => 0) = a.1 := by simp only [full, dite_eq_left rfl]
    have hfull (v : MixedNonconstantCorner s) : full v.val = b v := by
      simp only [full, dite_eq_right v.property]
    simp only [hzero, mixedDiagonalCorner_zero, hfull]
  have heq : (fun x : Fin 2 → ℤ => star (W.eval a.2 (fun _ => x 1 + x 0) *
      star (W.mixedDiagonalTensor full x))) =
      (fun x => W.mixedDiagonalDerivative a x * star (W.mixedNonconstantTensor b x)) := by
    funext x
    rw [htensor]
    simp only [mixedDiagonalDerivative, mixedNonconstantTensor, star_mul, star_star]
    ring
  exact ⟨heq ▸ F.conjugate.mono hcost⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mixedReplicated_totalDegree (n : ℕ) :
    (∑ _ : MixedReplicatedIndex (n + 1), (1 : ℕ)) = n + 2 := by
  have hc : Fintype.card (MixedReplicatedIndex (n + 1)) = n + 2 := replicatedMixed_card (n + 1)
  rw [Finset.sum_const, Finset.card_univ, hc]
  simp

namespace NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {n : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p)

noncomputable def mixedPairComponent (out : Fin W.outputDim) (v : Fin (n + 2) → Fin (n + 2)) :
    W.model.Niltest (fun _ : Fin (n + 2) => 1) :=
  (W.component out).linearPullbackHom (fun j =>
    { toFun := fun x => x (v (mixedInputCoordinate n j))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem mixedPairComponent_eval (out : Fin W.outputDim) (v : Fin (n + 2) → Fin (n + 2))
    (x : Fin (n + 2) → ℤ) :
    (W.mixedPairComponent out v).eval x =
      W.eval out (mixedSlotInput (x (v 0)) (x (v 1)) (fun j => x (v j.succ.succ))) := by
  rw [mixedPairComponent, Niltest.eval_linearPullbackHom, component_eval]
  exact congrArg (W.eval out) (mixedInputCoordinate_eval n (fun j => x (v j)))

theorem mixedPairComponent_complexity (out : Fin W.outputDim) (v : Fin (n + 2) → Fin (n + 2)) :
    (W.mixedPairComponent out v).ComplexityLE (p + 4) := W.component_complexity out

theorem mixedPairComponent_vertical (out : Fin W.outputDim) (v : Fin (n + 2) → Fin (n + 2))
    (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ _ : MixedReplicatedIndex (n + 1), 1))
    (x : W.model.Space) :
    (W.mixedPairComponent out v).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (W.mixedPairComponent out v).observable x := by
  exact W.vertical.vertical out z (by rwa [W.multi.realSubgroup_top]) x

theorem mixedPairComponent_orbit_eq (out out' : Fin W.outputDim) (v : Fin (n + 2) → Fin (n + 2)) :
    (W.mixedPairComponent out v).orbit = (W.mixedPairComponent out' v).orbit := rfl

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def mixedIntegrationRoot {d : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p) :
    NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1)
      (tensorPowerBudget ((d + 3) ^ (d + 2)) p) :=
  (W.rationalDilation (((d + 3 : ℕ) : ℚ)⁻¹)).tensorPower ((d + 3) ^ (d + 2))

theorem mixedIntegrationRoot_dim {d : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p) :
    W.mixedIntegrationRoot.dim = W.dim := rfl

theorem exists_mixed_integration_root_equivalence (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C)
        W.eval (tensorVector W.mixedIntegrationRoot.eval (d + 3)) := by
  obtain ⟨a, _, hdilation⟩ := exists_uniform_dilation_degree_equivalence (d + 2) ((d + 3 : ℕ) : ℤ)
  let n := (d + 3) ^ (d + 2)
  let X : Polynomial ℕ := Polynomial.X
  let B := Polynomial.C (n + 1) * (X + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C (d + 4) * B + X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + a) ^ a := by positivity
  have hB : 0 ≤ tensorPowerBudget n p := by unfold tensorPowerBudget; positivity
  have hqB : 0 ≤ (d + 3 : ℝ) * tensorPowerBudget n p := by positivity
  have hb : (p + a) ^ a + (d + 4 : ℝ) * tensorPowerBudget n p + p + 2 ≤ (p + C) ^ C := by
    simpa [X, B, tensorPowerBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by nlinarith
  have hAr : (p + a) ^ a ≤ (p + C) ^ C := by nlinarith
  have hdimBound : (d + 3 : ℝ) * tensorPowerBudget n p ≤ (p + C) ^ C := by nlinarith
  let V := W.rationalDilation (((d + 3 : ℕ) : ℚ)⁻¹)
  let R := V.tensorPower n
  have hscale : (((d + 3 : ℕ) : ℚ)⁻¹) * (((d + 3 : ℕ) : ℤ) : ℚ) = 1 := by
    rw [Int.cast_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hleft (i : Fin W.outputDim) (x : MixedReplicatedIndex (d + 2) → ℤ) :
      W.eval i x = integerDilationVector V.eval ((d + 3 : ℕ) : ℤ) i x :=
    (W.rationalDilation_eval_rescaled _ _ hscale i x).symm
  have hpos : 1 ≤ d + 3 := by omega
  have hright (b : Fin (d + 3) → Fin R.outputDim) (x : MixedReplicatedIndex (d + 2) → ℤ) :
      tensorVector R.eval (d + 3) b x = signedTensorVector V.eval (((d + 3 : ℕ) : ℤ) ^ (d + 3))
        (rootTensorIndex W.outputDim (d + 3) (d + 3) hpos b) x := by
    exact V.tensorPower_tensor_eval (d + 3) (d + 3) hpos b x
  have hdim : (Fintype.card (Fin (d + 3) → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget n p) ^ (d + 3) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) R.output_bound _
      _ = Real.exp ((d + 3 : ℝ) * tensorPowerBudget n p) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using (Real.exp_nat_mul (tensorPowerBudget n p) (d + 3)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimBound
  have hs : (∑ _ : MixedReplicatedIndex (d + 2), (1 : ℕ)) = d + 3 :=
    mixedReplicated_totalDegree (d + 1)
  exact (hdilation _ hs V).of_coordinate_maps W.eval (tensorVector R.eval (d + 3)) id
    (rootTensorIndex W.outputDim (d + 3) (d + 3) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedCyclicDiagonalDerivative {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) : ℂ :=
  W.eval a.1 (fun _ => ((x 1).val : ℤ)) *
    star (W.eval a.2 (fun _ => ((x 0 + x 1).val : ℤ)))

theorem mixedCyclicDiagonalDerivative_norm {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.mixedCyclicDiagonalDerivative a x‖ ≤ 1 := by
  rw [mixedCyclicDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem mixedCyclicDiagonalDerivative_unit {N : ℕ} [NeZero N]
    (x : Fin 2 → ZMod N) :
    ∑ a : Fin W.outputDim × Fin W.outputDim, ‖W.mixedCyclicDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [mixedCyclicDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

noncomputable def mixedWrappedDiagonalDerivative (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0 - N))

noncomputable def mixedDiagonalWrapCoefficient (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval k (fun _ => x 1 + x 0) * star (W.eval j (fun _ => x 1 + x 0 - N))

theorem mixedWrappedDiagonalDerivative_norm (N : ℕ) (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.mixedWrappedDiagonalDerivative N a x‖ ≤ 1 := by
  simp only [mixedWrappedDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem mixedDiagonalWrapCoefficient_norm (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.mixedDiagonalWrapCoefficient N j k x‖ ≤ 1 := by
  simp only [mixedDiagonalWrapCoefficient, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem mixedWrappedDiagonalDerivative_resolution (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.mixedWrappedDiagonalDerivative N a x =
      ∑ k, W.mixedDiagonalWrapCoefficient N a.2 k x * W.mixedDiagonalDerivative (a.1, k) x := by
  have h := complex_unit_vector_resolution
    (fun k => W.eval k (fun _ => x 1 + x 0)) (W.unit_eval _)
    (star (W.eval a.2 (fun _ => x 1 + x 0 - N)))
  calc
    _ = W.eval a.1 (fun _ => x 1) *
        ∑ k, (star (W.eval a.2 (fun _ => x 1 + x 0 - N)) *
          star (W.eval k (fun _ => x 1 + x 0))) * W.eval k (fun _ => x 1 + x 0) := by
      rw [← h]
      rfl
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mixedDiagonalWrapCoefficient, mixedDiagonalDerivative]
      ring

theorem mixedCyclicDiagonalDerivative_branches {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    W.mixedCyclicDiagonalDerivative a x =
      (1 - (cyclicCarry (x 0) (x 1) : ℂ)) *
          W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) +
        (cyclicCarry (x 0) (x 1) : ℂ) *
          W.mixedWrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) := by
  have hval := cyclic_representative_add (x 0) (x 1)
  have hlt := (x 0).val_lt
  by_cases hw : N ≤ (x 0).val + (x 1).val
  · have hcut : N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_true, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
      mixedCyclicDiagonalDerivative, mixedWrappedDiagonalDerivative]
    rw [hval, ite_eq_left hcut]
  · have hcut : ¬N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_false, Complex.ofReal_zero, sub_zero, zero_mul, one_mul, add_zero,
      mixedCyclicDiagonalDerivative, mixedDiagonalDerivative]
    rw [hval, ite_eq_right hcut, sub_zero]

theorem exists_mixedDiagonalWrapCoefficient_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p) (N : ℕ)
      (j k : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + C) ^ C)
        (W.mixedDiagonalWrapCoefficient N j k)) := by
  obtain ⟨C, hC, htranslate⟩ := exists_multidegree_integer_translation (s + 2)
  refine ⟨C, hC, ?_⟩
  intro p W N j k
  let A : MixedReplicatedIndex (s + 2) → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1 + x 0, map_zero' := by simp,
      map_add' := fun x y => by simp only [Pi.add_apply]; ring }
  obtain ⟨F⟩ := (htranslate (fun _ : MixedReplicatedIndex (s + 2) => 1) (mixedReplicated_totalDegree (s + 1)) W 0 (fun _ => -(N : ℤ))).expansion k j
  have H := F.linearPullbackHom A
  have heq : (fun x : Fin 2 → ℤ => W.eval k ((fun l => A l x) + 0) *
      star (W.eval j ((fun l => A l x) + fun _ => -(N : ℤ)))) =
      W.mixedDiagonalWrapCoefficient N j k := by
    funext x
    simp only [add_zero, mixedDiagonalWrapCoefficient, sub_eq_add_neg]
    rfl
  exact ⟨heq ▸ H⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_rational_division_equivalence (d D : ℕ) [NeZero D] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p)
      (π : Fin (d + 3) → Fin 2),
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) =>
          (W.rationalDilation ((D : ℚ)⁻¹)).eval j (mixedSampledInput π x))
        (fun j x => W.eval j (mixedSampledInput π (fun k => x k / (D : ℤ)))) := by
  obtain ⟨C, hC, h⟩ := exists_sampled_rational_division_equivalence D (d + 2) (by omega)
  refine ⟨C, hC, ?_⟩
  intro p W π
  simpa only [← mixedSampledInput_coordinates] using
    h (fun _ : MixedReplicatedIndex (d + 2) => 1) (mixedReplicated_totalDegree (d + 1)) W
      (fun j => π (mixedInputCoordinate (d + 1) j))

end Erdos3.NativeMultidegreeNilcharacter

end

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

def mixedPairBudget (p q : ℝ) : ℝ := 4 * (p + q + 1) + raisedNiltestBudget (p + q) + 6

namespace NativeSampleCorrelation

variable {n : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))

abbrev MixedPairAlgebra := ∀ k : Option (Fin 2), optionLieSpace V.L (fun _ : Fin 2 => W.L) k

noncomputable def mixedPairModels : ∀ k : Option (Fin 2),
    RationalFilteredNilmanifold (optionLieSpace V.L (fun _ : Fin 2 => W.L) k)
      (∑ _ : MixedReplicatedIndex (n + 1), 1) (optionDimension V.dim (fun _ : Fin 2 => W.dim) k) :=
  optionFactors (V.model.raiseStep (by rw [mixedReplicated_totalDegree]; omega : n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)) (fun _ : Fin 2 => W.model)

noncomputable def mixedPairTests :
    ∀ k, (V.mixedPairModels k).Niltest (fun _ : Fin (n + 2) => 1)
  | none => (V.test.raiseStep (by rw [mixedReplicated_totalDegree]; omega : n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)).conjugate
  | some k => ![W.mixedPairComponent i id,
      (W.mixedPairComponent j (mixedExchangeCoordinate n)).conjugate] k

noncomputable def mixedPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![W.vertical.frequency, -W.vertical.frequency] k

theorem mixedPairTests_eval (x : Fin (n + 2) → ℤ) :
    (∏ k, (V.mixedPairTests k).eval x) =
      W.mixedAntisymmetric i j x * star (V.test.eval x) := by
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change (V.test.raiseStep (by rw [mixedReplicated_totalDegree]; omega : n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)).conjugate.eval x *
    ((W.mixedPairComponent i id).eval x *
      (W.mixedPairComponent j (mixedExchangeCoordinate n)).conjugate.eval x) = _
  rw [Niltest.eval_conjugate, Niltest.raiseStep_eval, Niltest.eval_conjugate,
    W.mixedPairComponent_eval, W.mixedPairComponent_eval]
  have h0 : mixedExchangeCoordinate n 0 = 1 := rfl
  have h1 : mixedExchangeCoordinate n 1 = 0 := rfl
  have ht (k : Fin n) : mixedExchangeCoordinate n k.succ.succ = k.succ.succ := rfl
  simp only [id_eq, h0, h1, ht, NativeMultidegreeNilcharacter.mixedAntisymmetric]
  ring

theorem mixedPairTests_vertical (k : Option (Fin 2))
    (z : (V.mixedPairModels k).RealGroup)
    (hz : z ∈ (V.mixedPairModels k).filtration.realification.subgroup (∑ _ : MixedReplicatedIndex (n + 1), 1))
    (x : (V.mixedPairModels k).Space) :
    (V.mixedPairTests k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.mixedPairFrequencies k) z.coord : ℝ) : CircleFourier.Circle) *
          (V.mixedPairTests k).observable x := by
  cases k with
  | none =>
    exact V.test.conjugate.raiseStep_top_vertical
      (by rw [mixedReplicated_totalDegree]; omega : n + 1 < ∑ _ : MixedReplicatedIndex (n + 1), 1) z hz x
  | some k =>
    fin_cases k
    · exact W.mixedPairComponent_vertical i id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.mixedPairComponent_vertical j (mixedExchangeCoordinate n)) z hz x

include V in
theorem mixedPairBudget_six_le : 6 ≤ mixedPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  unfold mixedPairBudget raisedNiltestBudget
  nlinarith [sq_nonneg (p + q + 2)]

theorem mixedPairTests_complexity (k : Option (Fin 2)) :
    (V.mixedPairTests k).ComplexityLE (mixedPairBudget p q) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpq : 0 ≤ p + q := add_nonneg hp hq
  have hr : 0 ≤ raisedNiltestBudget (p + q) := hpq.trans (le_raisedNiltestBudget _)
  cases k with
  | none =>
    exact (V.test.raiseStep_complexity (by rw [mixedReplicated_totalDegree]; omega : n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1) hpq
      (V.complexity.mono (le_add_of_nonneg_left hp))).mono
        (by unfold mixedPairBudget; linarith)
  | some k =>
    have hcost : p + 4 ≤ mixedPairBudget p q := by
      unfold mixedPairBudget
      linarith
    fin_cases k
    · exact (W.mixedPairComponent_complexity i id).mono hcost
    · exact (W.mixedPairComponent_complexity j (mixedExchangeCoordinate n)).mono hcost

end NativeSampleCorrelation
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_original_mixed_root_equivalence (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (d + 2)) p)
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      NativeIntegerVectorEquivalence (d + 2) p M.eval
        (fun k x => W.eval k (fun j => x j.1)) →
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C) M.eval
        (fun a (x : Fin 2 → ℤ) => tensorVector W.mixedIntegrationRoot.eval (d + 3) a (fun j => x j.1)) := by
  obtain ⟨a, _, hroot⟩ := exists_mixed_integration_root_equivalence d
  obtain ⟨b, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + X + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p M W E
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let t := (p + a) ^ a + p
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_left (by positivity)
  have hAt : (p + a) ^ a ≤ t := le_add_of_nonneg_right hp
  have F := (hroot W).coordinatePullback (fun j : MixedReplicatedIndex (d + 2) => j.1)
  have H := htrans ht (E.mono hpt) (F.mono hAt) (fun x => W.unit_eval _)
  have hcost : (t + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, t, Polynomial.eval₂_pow] using hbudget p hp
  exact H.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedFreeCorrelationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def sharedFreeCorrelationInput (s : ℕ) (p : ℝ) : ℝ :=
  p + (p + (exists_sharedFreeFullOrbitBudget_bound s).choose) ^
      (exists_sharedFreeFullOrbitBudget_bound s).choose +
    (p + sharedFreeFactorFreezingConstant s) ^ sharedFreeFactorFreezingConstant s + 2

noncomputable def sharedFreeCorrelationBudget (s : ℕ) (hs : 2 ≤ s) (p : ℝ) : ℝ :=
  (sharedFreeCorrelationInput s p + sharedFactorCorrelationConstant s hs) ^
    sharedFactorCorrelationConstant s hs

theorem sharedFreeCorrelationInput_bounds (s : ℕ) {q p : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : 0 ≤ p) :
    2 ≤ sharedFreeCorrelationInput s p ∧ q ≤ sharedFreeCorrelationInput s p ∧
    (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ≤ sharedFreeCorrelationInput s p ∧
    (s : ℝ) * (sharedFreeCommonCorrectionBudget s q p + sharedFreePetalLiftBudget s q p) ≤
      sharedFreeCorrelationInput s p ∧
    Real.exp (sharedFreeCommonCorrectionBudget s q p) + Real.exp (sharedFreePetalLiftBudget s q p) ≤
      Real.exp ((sharedFreeCorrelationInput s p + 2) ^ 1) ∧
    (p + sharedFreeFactorFreezingConstant s) ^ sharedFreeFactorFreezingConstant s ≤
      sharedFreeCorrelationInput s p := by
  let a := (exists_sharedFreeFullOrbitBudget_bound s).choose
  let b := sharedFreeFactorFreezingConstant s
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have h2 : 2 ≤ sharedFreeCorrelationInput s p := by
    change 2 ≤ p + (p + a) ^ a + (p + b) ^ b + 2
    linarith
  have hpa : (p + a) ^ a ≤ sharedFreeCorrelationInput s p := by
    change (p + a) ^ a ≤ p + (p + a) ^ a + (p + b) ^ b + 2
    linarith
  have hpb : (p + b) ^ b ≤ sharedFreeCorrelationInput s p := by
    change (p + b) ^ b ≤ p + (p + a) ^ a + (p + b) ^ b + 2
    linarith
  have hqT : q ≤ sharedFreeCorrelationInput s p := by
    change q ≤ p + (p + a) ^ a + (p + b) ^ b + 2
    linarith
  obtain ⟨hΛ, _, _, hden, hslow⟩ := (exists_sharedFreeFullOrbitBudget_bound s).choose_spec.2 q p hq hqp hp
  refine ⟨h2, hqT, hΛ.trans hpa, hden.trans hpa, ?_, hpb⟩
  exact hslow.trans (Real.exp_le_exp.mpr (by simpa only [pow_one] using
    (hpa.trans (show sharedFreeCorrelationInput s p ≤ sharedFreeCorrelationInput s p + 2 by linarith))))

theorem sharedFreeCorrelationInput_le_budget (s : ℕ) (hs : 2 ≤ s) {p : ℝ} (hp : 0 ≤ p) :
    sharedFreeCorrelationInput s p ≤ sharedFreeCorrelationBudget s hs p := by
  let T := sharedFreeCorrelationInput s p
  let C := sharedFactorCorrelationConstant s hs
  have hT : 2 ≤ T := (sharedFreeCorrelationInput_bounds s hp le_rfl hp).1
  have hC : 2 ≤ C := (exists_shared_factor_correlations s hs).choose_spec.1
  have hbase : 1 ≤ T + C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  change T ≤ (T + C) ^ C
  exact (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) C)).trans
    ((pow_one (T + C)).symm.le.trans (pow_le_pow_right₀ hbase (by omega : 1 ≤ C)))

theorem exists_sharedFreeCorrelationBudget_bound (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      let B := sharedFreeCorrelationBudget s hs p
      let Q := B + sharedFreeComparisonBasisBudget q p + 2
      (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s + B ≤ (p + C) ^ C ∧
      (Q + nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
      nativeLowerPairModelBudget s Q ≤ (p + C) ^ C := by
  obtain ⟨b, _, hb⟩ := exists_sharedFreeComparisonBasisBudget_bound
  obtain ⟨c, _, hc⟩ := exists_nativeLowerPairModelBudget_bound s
  let a := (exists_sharedFreeFullOrbitBudget_bound s).choose
  let d := sharedFreeFactorFreezingConstant s
  let e := sharedFactorCorrelationConstant s hs
  let f := sharedFreeAffineConstant s
  let T : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a +
    (Polynomial.X + Polynomial.C d) ^ d + 2
  let B : Polynomial ℕ := (T + Polynomial.C e) ^ e
  let Q : Polynomial ℕ := B + (Polynomial.X + Polynomial.C b) ^ b + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + Polynomial.C f) ^ f + B + (Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp B₀ Q₀
  have hB₀ : 0 ≤ B₀ := by
    apply le_trans (show 0 ≤ sharedFreeCorrelationInput s p from
      (by linarith [(sharedFreeCorrelationInput_bounds s hq hqp hp).1]))
    exact sharedFreeCorrelationInput_le_budget s hs hp
  have hQ₀ : 0 ≤ Q₀ := by
    have := sharedFreeComparisonBasisBudget_nonneg hq hp
    dsimp only [Q₀]
    positivity
  let v := B₀ + (p + b) ^ b + 2
  have hQv : Q₀ ≤ v := by
    dsimp only [Q₀, v]
    linarith [hb q p hq hqp hp]
  have hv : 0 ≤ v := hQ₀.trans hQv
  have hΛ : 0 ≤ (p + f) ^ f := by positivity
  have hsum : (p + f) ^ f + B₀ + (v + c) ^ c ≤ (p + C) ^ C := by
    change (p + f) ^ f + (p + (p + a) ^ a + (p + d) ^ d + 2 + e) ^ e +
      ((p + (p + a) ^ a + (p + d) ^ d + 2 + e) ^ e + (p + b) ^ b + 2 + c) ^ c ≤ _
    simpa [T, B, Q, Polynomial.eval₂_pow] using hbudget p hp
  have htail : (v + c) ^ c ≤ (p + C) ^ C := by linarith
  have hfirst : (p + f) ^ f + B₀ ≤ (p + C) ^ C := by
    linarith [show 0 ≤ (v + c) ^ c by positivity]
  have hpow : (Q₀ + c) ^ c ≤ (v + c) ^ c :=
    pow_le_pow_left₀ (by positivity) (by linarith) c
  exact ⟨hfirst, (hc Q₀ hQ₀).1.trans (hpow.trans htail),
    (hc Q₀ hQ₀).2.trans (hpow.trans htail)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AntisymmetricPairProjections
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

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def pairComponentPolynomial (out : Fin W.outputDim) (a b : Fin 2) :
    (W.model.filtration.realification.adaptedPolynomialFiltration (fun _ : Fin 2 => 1)).Group :=
  ⟨⟨(W.pairComponent out a b).orbit.log, (W.pairComponent out a b).orbit.property⟩⟩

theorem pairComponentPolynomial_out_eq (i j : Fin W.outputDim) (a b : Fin 2) :
    W.pairComponentPolynomial i a b = W.pairComponentPolynomial j a b := rfl

end NativeMultidegreeNilcharacter

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))

theorem antisymmetricPairProjection_layers (k : Fin 2) (a : ℕ)
    (x : V.AntisymmetricPairAlgebra) (hx : x ∈ (pi V.antisymmetricPairModels).filtration.layer a) :
    V.antisymmetricPairProjection k x ∈ W.model.filtration.layer a :=
  (NilpotentLieFiltration.mem_pi_layer (fun l => (V.antisymmetricPairModels l).filtration) a x).mp hx (some k)

noncomputable def antisymmetricPairPolynomialMap (k : Fin 2) :
    ((pi V.antisymmetricPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 2 => 1)).Group →*
        (W.model.filtration.realification.adaptedPolynomialFiltration (fun _ : Fin 2 => 1)).Group :=
  (pi V.antisymmetricPairModels).filtration.realPolynomialGroupMap W.model.filtration
    (V.antisymmetricPairProjection k) (V.antisymmetricPairProjection_layers k) (fun _ : Fin 2 => 1)

theorem antisymmetricPairPolynomialMap_log (k : Fin 2)
    (g : ((pi V.antisymmetricPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 2 => 1)).Group) :
    ((V.antisymmetricPairPolynomialMap k g).coord : VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) =
      VectorPolynomial.map ((realificationLieHom (V.antisymmetricPairProjection k)).toLinearMap.restrictScalars ℚ)
        (g.coord : VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) := rfl

theorem antisymmetricPairPolynomialMap_eq (k : Fin 2) (out : Fin W.outputDim) :
    V.antisymmetricPairPolynomialMap k V.antisymmetricPairPolynomial =
      W.pairComponentPolynomial out k k.rev := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change VectorPolynomial.map ((realificationLieHom (liePiEval (some k))).toLinearMap.restrictScalars ℚ)
    (NilpotentLieFiltration.piRealOrbit (fun l => (V.antisymmetricPairModels l).filtration)
      (fun l => (V.antisymmetricPairTests l).orbit)).log = (W.pairComponent out k k.rev).orbit.log
  rw [NilpotentLieFiltration.piRealOrbit_projection_log]
  fin_cases k <;> rfl

theorem antisymmetricPairPolynomialMap_constant (k : Fin 2)
    (c : (pi V.antisymmetricPairModels).RealGroup) :
    V.antisymmetricPairPolynomialMap k
        ((pi V.antisymmetricPairModels).filtration.realification.adaptedConstantGroupHom
          (fun _ : Fin 2 => 1) c) =
      W.model.filtration.realification.adaptedConstantGroupHom (fun _ : Fin 2 => 1)
        (productProjectionHom V.antisymmetricPairModels (some k) c) :=
  (pi V.antisymmetricPairModels).filtration.realPolynomialGroupMap_constant W.model.filtration
    (V.antisymmetricPairProjection k) (V.antisymmetricPairProjection_layers k) (fun _ : Fin 2 => 1) c

theorem antisymmetricPairProjection_lattice (k : Fin 2)
    (c : (pi V.antisymmetricPairModels).RealGroup) (hc : c ∈ (pi V.antisymmetricPairModels).realLattice) :
    productProjectionHom V.antisymmetricPairModels (some k) c ∈ W.model.realLattice :=
  NilpotentLieBCHGroup.realificationMap_subgroup _ _ _
    (productProjection_lattice V.antisymmetricPairModels (some k)) hc

noncomputable def antisymmetricPairCoordinateIndex (k : Fin 2) (a : Fin W.dim) :
    Fin (Fintype.card (Σ l : Option (Fin 2), Fin (optionDimension V.dim (fun _ : Fin 2 => W.dim) l))) :=
  Fintype.equivFin (Σ l : Option (Fin 2), Fin (optionDimension V.dim (fun _ : Fin 2 => W.dim) l)) ⟨some k, a⟩

theorem antisymmetricPairProjection_repr (k : Fin 2) (x : V.AntisymmetricPairAlgebra) (a : Fin W.dim) :
    W.model.basis.repr (V.antisymmetricPairProjection k x) a =
      (pi V.antisymmetricPairModels).basis.repr x (V.antisymmetricPairCoordinateIndex k a) :=
  productFinBasis_repr_component V.antisymmetricPairModels x (some k) a

end NativeSampleCorrelation

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AntisymmetricPairCoordinateTest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))

noncomputable def pairCoordinateTests (k : Fin 2) (out : Fin W.outputDim) :
    ∀ l, (V.antisymmetricPairModels l).Niltest (fun _ : Fin 2 => 1)
  | none => (V.test.raiseStep (by decide)).oneOnOrbit
  | some l =>
      ![![W.pairComponent out 0 1, (W.pairComponent out 1 0).oneOnOrbit],
        ![(W.pairComponent out 0 1).oneOnOrbit, W.pairComponent out 1 0]] k l

theorem pairCoordinateTests_complexity (k : Fin 2) (out : Fin W.outputDim) (l : Option (Fin 2)) :
    (V.pairCoordinateTests k out l).ComplexityLE (antisymmetricPairBudget p q) := by
  have htwo : 2 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (2 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  cases l with
  | none => exact Niltest.oneOnOrbit_complexity _ htwo (V.antisymmetricPairTests_complexity none).1
  | some l =>
    fin_cases k <;> fin_cases l
    · exact V.antisymmetricPairTests_complexity (some 0)
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.antisymmetricPairTests_complexity (some 1)).1
    · exact Niltest.oneOnOrbit_complexity _ htwo (V.antisymmetricPairTests_complexity (some 0)).1
    · exact V.antisymmetricPairTests_complexity (some 1)

variable [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

noncomputable def pairCoordinateNiltest (k : Fin 2) (out : Fin W.outputDim) :
    (pi V.antisymmetricPairModels).Niltest (fun _ : Fin 2 => 1) :=
  piNiltest V.antisymmetricPairModels (V.pairCoordinateTests k out)
    ((by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le)
    (by simpa using (show (3 : ℝ) ≤ antisymmetricPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le))
    (V.pairCoordinateTests_complexity k out)

theorem pairCoordinateNiltest_complexity (k : Fin 2) (out : Fin W.outputDim) :
    (V.pairCoordinateNiltest k out).ComplexityLE
      (productNiltestBudget (antisymmetricPairBudget p q)) :=
  piNiltest_complexity V.antisymmetricPairModels (V.pairCoordinateTests k out) _ _ _

theorem pairCoordinateNiltest_observable (k : Fin 2) (out : Fin W.outputDim)
    (x : (pi V.antisymmetricPairModels).Space) :
    (V.pairCoordinateNiltest k out).observable x =
      W.vertical.observable out (productProjection V.antisymmetricPairModels (some k) x) := by
  change (∏ l, (V.pairCoordinateTests k out l).observable
    (productProjection V.antisymmetricPairModels l x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  fin_cases k
  · change 1 * (W.vertical.observable out
      (productProjection V.antisymmetricPairModels (some 0) x) * 1) = _
    simp only [one_mul, mul_one]
    rfl
  · change 1 * (1 * W.vertical.observable out
      (productProjection V.antisymmetricPairModels (some 1) x)) = _
    simp only [one_mul]
    rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeMixedPairNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {n : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))
  [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

noncomputable def mixedPairNiltest : (pi V.mixedPairModels).Niltest (fun _ : Fin (n + 2) => 1) :=
  piNiltest V.mixedPairModels V.mixedPairTests
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ mixedPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le))
    V.mixedPairTests_complexity

theorem mixedPairNiltest_complexity :
    V.mixedPairNiltest.ComplexityLE (productNiltestBudget (mixedPairBudget p q)) :=
  piNiltest_complexity V.mixedPairModels V.mixedPairTests _ _ _

theorem mixedPairNiltest_eval (x : Fin (n + 2) → ℤ) :
    V.mixedPairNiltest.eval x =
      W.mixedAntisymmetric i j x * star (V.test.eval x) := by
  rw [mixedPairNiltest, piNiltest_eval]
  exact V.mixedPairTests_eval x

theorem mixedPairNiltest_vertical (z : (pi V.mixedPairModels).RealGroup)
    (hz : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup (∑ _ : MixedReplicatedIndex (n + 1), 1))
    (x : (pi V.mixedPairModels).Space) :
    V.mixedPairNiltest.observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.mixedPairFrequencies) z.coord : ℝ) : CircleFourier.Circle) *
          V.mixedPairNiltest.observable x :=
  piNiltest_vertical V.mixedPairModels V.mixedPairTests V.mixedPairFrequencies _ _ _
    V.mixedPairTests_vertical z hz x

theorem mixedPairNiltest_bias :
    Real.exp (-q) ≤ ‖𝔼 x ∈ integerBox (fun _ : Fin (n + 2) => N), V.mixedPairNiltest.eval x‖ := by
  rw [integerBox_expect_eq_zmod]
  simp_rw [V.mixedPairNiltest_eval]
  exact V.correlation

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeCorrelatedFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem CoefficientBases.exists_correlated_lower_factorization
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (Hsource : Finset (ZMod N)) (hsource : Hsource.Nonempty)
    (hsourceDense : Real.exp (-Q) * Fintype.card (ZMod N) ≤ (Hsource.card : ℝ))
    (hHsource : H' ⊆ Hsource)
    (hcorr : ∀ h ∈ Hsource, Nonempty (NativeVectorCorrelation (s - 1) N Q
      (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (g h)))))))
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp (sharedFreeCorrelationBudget s hs P') ≤ (N : ℝ)) :
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let C := sharedFreeCorrelationBudget s hs P'
    let Qc := C + sharedFreeComparisonBasisBudget Q P' + 2
    let Lv := sharedFreePetalLiftBudget s Q P'
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-(Λ + C)) * H'.card ≤ (J.card : ℝ) ∧
      ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
        (Γ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
        (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
        (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
        (∀ d : Fin s, coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
          ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ) ∧
        (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
          ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp Lv) ∧
        (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
          ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp Lv) ∧
        ∃ (x : {h // h ∈ J} → Fin r₀ → ℤ)
          (A K U : {h // h ∈ J} → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
          (∀ h : {h // h ∈ J},
            (∀ j, |x h j| ≤ (R₀ j : ℤ)) ∧ h.val = h₀ + η (x h) ∧
            (A h).log = Γ.log + positiveUnivariate (fun d => α d + ∑ j, (x h j : ℝ) • β j d) ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U h) = 1 ∧
            ∀ d : Fin s,
              coefficients (K h).log (Finsupp.single () (d.val + 1)) ∈
                (T.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
              coefficients (U h).log (Finsupp.single () (d.val + 1)) ∈
                (fourPetalSpace (D.dependentFreeSpan d)
                  (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                    (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) ∧
          ∃ Δ : Subgroup E.filtration.Group, Δ ≤ E.lattice ∧
            (Δ.subgroupOf E.lattice).Characteristic ∧ (Δ.subgroupOf E.lattice).Normal ∧
            (Δ.subgroupOf E.lattice).FiniteIndex ∧ (Δ.relIndex E.lattice : ℝ) ≤ Real.exp C ∧
            ∃ (l : ℕ) (hl : 0 < l)
              (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates E.basis Δ)
              (hout : bchSubgroupCoordinates E.basis Δ ⊆ denominatorGrid l),
              (T.withLattice Δ l hl hin hout).ComplexityLE C ∧
              ∃ V₁ : (E.withLattice Δ l hl hin hout).UnitVerticalObservable
                  ((T.withLattice Δ l hl hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) C,
                V₁.frequency = V.frequency ∧
                (∀ h : {h // h ∈ J}, Nonempty (NativeVectorCorrelation (s - 1) N C
                  (W.replacedRankResidual h.val (fun i z => V₁.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                      (fun _ => (z.val : ℤ)) (A h * K h * U h))))))) ∧
                ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
                    (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
                  ∃ Tm : M.DegreeRankStructure (r + 1),
                    Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
                    Tm.ComplexityLE ((Qc + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
                    M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                      (fun h (i : Fin W.family.outputDim × Fin W.family.outputDim) z =>
                        V₁.observable i.1 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval
                            (fun _ : Unit => 1) z (A h * K h * U h))) *
                        star (V₁.observable i.2 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (A h)))))
                      (nativeLowerPairModelBudget s Qc) := by
  intro Λ C Qc Lv S
  classical
  let P₀ := sharedFreeCorrelationInput s P'
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  obtain ⟨hP₀, hQP₀, hΛP₀, hdenP₀, hslowP₀, hperiodP₀⟩ :=
    sharedFreeCorrelationInput_bounds s hQ0 hQP' hP'
  have hP₀C : P₀ ≤ C := sharedFreeCorrelationInput_le_budget s hs hP'
  have hC0 : 0 ≤ C := (show 0 ≤ P₀ by linarith).trans hP₀C
  obtain ⟨D₁, _, _, J, hJH, hJ, hcard, r₀, R₀, η, h₀, m, Γ, α, β,
      hrank, hproper, hm, hmb, hΓ0, hΓ, hα, hβ, x, ε, A, K, U, ρ, hdata, hperiod, _⟩ :=
    B₀.exists_shared_free_lower_factorization D E T hbQ hT F V g hg D'
      hTfil hfreq hs hp' hP' hQP' hpp' ξ v hsplit hξ hv
      ((Real.exp_le_exp.mpr (hΛP₀.trans hP₀C)).trans hN)
  obtain ⟨M₀, hM₀, hM₀b, hperiod, _⟩ := hperiod
  let X := W.replaceRank E T hbQ hT V g hg Hsource hsource hsourceDense hcorr
  let ε' (h : ZMod N) := if hh : h ∈ J then ε ⟨h, hh⟩ else 1
  let a' (h : ZMod N) := if hh : h ∈ J then A ⟨h, hh⟩ * K ⟨h, hh⟩ * U ⟨h, hh⟩ else 1
  let ρ' (h : ZMod N) := if hh : h ∈ J then ρ ⟨h, hh⟩ else 1
  have hprod' (h : ZMod N) (hh : h ∈ J) : ε' h * a' h * ρ' h = X.family.orbit h := by
    rcases hdata ⟨h, hh⟩ with ⟨_, _, _, _, _, _, _, _, _, _, hprod, _⟩
    change ε' h * a' h * ρ' h = g h
    simp only [ε', a', ρ', dite_eq_left hh]
    simpa only [mul_assoc] using hprod
  have hε' (h : ZMod N) (hh : h ∈ J) :
      CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((P₀ + 2) ^ 1)) (ε' h).log := by
    rcases hdata ⟨h, hh⟩ with ⟨_, _, _, _, _, _, _, _, hε, _, _, _⟩
    simp only [ε', dite_eq_left hh]
    exact CoefficientBound.mono _ _ (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) hε hslowP₀
  have hρ' (h : ZMod N) (hh : h ∈ J) : CoefficientGrid (E.basis.baseChange ℝ) m (ρ' h).log := by
    rcases hdata ⟨h, hh⟩ with ⟨_, _, _, _, _, _, _, _, _, hρ, _, _⟩
    simpa only [ρ', dite_eq_left hh] using hρ
  have hperiod' (h : ZMod N) (hh : h ∈ J) (z z' : Unit → ℤ)
      (hres : ∀ j, (M₀ : ℤ) ∣ z j - z' j) :
      (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) z (ρ' h)) : E.Space) =
      QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) z' (ρ' h)) := by
    simpa only [ρ', dite_eq_left hh] using (hperiod ⟨h, hh⟩ z z' hres).1
  obtain ⟨Δ, hΔ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout,
      hRank, J₂, hsub, hJ₂, hdense, V₁, hfreq₁, hcorr₁⟩ :=
    (exists_shared_factor_correlations s hs).choose_spec.2 X hf hP₀ hQP₀ m M₀ hm
      (hmb.trans (Real.exp_le_exp.mpr hdenP₀)) hM₀
      (hM₀b.trans (Real.exp_le_exp.mpr hperiodP₀)) J
      (fun h hh => hHsource (hJH hh)) hJ ε' a' ρ' hprod' hε' hρ' hperiod' hN
  let lift (h : {h // h ∈ J₂}) : {h // h ∈ J} := ⟨h.val, hsub h.property⟩
  refine ⟨J₂, (fun h hh => hJH (hsub hh)), hJ₂, ?_, r₀, R₀, η, h₀, Γ, α, β,
    hrank, hproper, hΓ0, hΓ, hα, hβ, (fun h => x (lift h)), (fun h => A (lift h)),
    (fun h => K (lift h)), (fun h => U (lift h)), ?_, Δ, hΔ, hchar, hnormal, hfinite,
    hindex, l, hl, hin, hout, hRank, V₁, hfreq₁, ?_, ?_⟩
  · calc
      _ = Real.exp (-C) * (Real.exp (-Λ) * H'.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-C) * J.card := mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
      _ ≤ _ := hdense
  · intro h
    rcases hdata (lift h) with ⟨hx, hs, hA, _, hA0, hK0, hU0, _, _, _, _, hKU⟩
    exact ⟨hx, hs, hA, hA0, hK0, hU0, hKU⟩
  · intro h
    have hc := hcorr₁ h.val h.property
    change Nonempty (NativeVectorCorrelation (s - 1) N C
      (W.replacedRankResidual h.val (fun i z => V₁.observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (z.val : ℤ)) (a' h.val)))))) at hc
    have ha : a' h.val = A (lift h) * K (lift h) * U (lift h) := by
      simp only [a', dite_eq_left (hsub h.property), lift]
    rw [ha] at hc
    exact hc
  · apply B₀.exists_covered_factored_family D E T hbQ hT F V g hg D'
      hTfil hfreq hs hP' hQP' Δ l hl hin hout hC0 hRank V₁ hfreq₁
      (fun h => A (lift h)) (fun h => K (lift h)) (fun h => U (lift h))
    · intro h
      rcases hdata (lift h) with ⟨_, _, _, _, hA0, _, _, _, _, _, _, _⟩
      exact hA0
    · intro h
      rcases hdata (lift h) with ⟨_, _, _, _, _, hK0, _, _, _, _, _, _⟩
      exact hK0
    · intro h
      rcases hdata (lift h) with ⟨_, _, _, _, _, _, hU0, _, _, _, _, _⟩
      exact hU0
    · intro h d
      rcases hdata (lift h) with ⟨_, _, hA, _, _, _, _, _, _, _, _, _⟩
      rw [hA]
      exact affine_refined_coefficient_mem D.coefficientFreeSpan D.dependentFreeSpan
        (fun d : Fin s => D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)
        Γ.log α β (fun j => (x (lift h) j : ℝ)) hΓ (fun d => (hα d).1) (fun j d => (hβ j d).1) d
    · intro h d
      rcases hdata (lift h) with ⟨_, _, _, _, _, _, _, _, _, _, _, hKU⟩
      exact (hKU d).1
    · intro h d
      rcases hdata (lift h) with ⟨_, _, _, _, _, _, _, _, _, _, _, hKU⟩
      exact (hKU d).2

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CommonLocalAffineFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

theorem exists_local_affine_polynomial_family
    {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℚ V]
    {s r N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p)
    (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (hdense : Real.exp (-p) * N ≤ (J.card : ℝ)) (x : ZMod N → Fin r → ℤ)
    (hx : ∀ h ∈ J, ∀ i, |x h i| ≤ (R i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (x h))
    (P : ZMod N → VectorPolynomial Unit ℚ V) (Γ : VectorPolynomial Unit ℚ V)
    (α : Fin s → V) (β : Fin r → Fin s → V) (U : Fin s → Submodule ℝ V)
    (hα : ∀ d, α d ∈ U d) (hβ : ∀ i d, β i d ∈ U d)
    (hP : ∀ h ∈ J, P h = Γ + positiveUnivariate (fun d => α d + ∑ i, (x h i : ℝ) • β i d)) :
    ∃ K ⊆ J, K.Nonempty ∧ Real.exp (-((p + 4) ^ 7)) * N ≤ (K.card : ℝ) ∧
      ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η),
        (∀ i j, |(b i : Fin r → ℝ) j| ≤
          properCyclicKernelBasisBound r (Real.exp (-p)) * ((R j : ℝ) + 1)) ∧
        ∃ (t c : Fin r → ℝ) (α' : Fin s → V) (β' : Fin r → Fin s → V),
          (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
          (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
          (∀ i, |c i| ≤ properCyclicCoordinateBound r (Real.exp (-p)) + 1 / 16) ∧
          (∀ d, α' d ∈ U d) ∧ (∀ i d, β' i d ∈ U d) ∧
          ∀ h ∈ K,
            (∀ i, |affineCyclicTorusLocalLift t c h₀ h i| ≤ 1 / 16) ∧
            P h = Γ + positiveUnivariate (fun d => α' d +
              ∑ i, affineCyclicTorusLocalLift t c h₀ h i • β' i d) := by
  obtain ⟨b, hb, t, ht, hperiod, K, hKJ, hK, hcard, c, hc, hdata⟩ :=
    exists_localized_cyclic_torus_chart η R hinj h₀ J hJ (Real.exp (-p))
      (Real.exp_pos (-p)) hdense x hx hrep 8 (by norm_num)
  let B := b.ofZLatticeBasis ℝ (cyclicIntegerKernel η)
  let α' := affineBasisConstant B α β c
  let β' := affineBasisCoefficient B β
  refine ⟨K, hKJ, hK, local_cyclic_torus_density hp hr J K hdense hcard,
    b, hb, t, c, α', β', ht, hperiod, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, div_div, show (2 : ℝ) * 8 = 16 by norm_num] using hc
  · exact affineBasisConstant_mem B α β c U hα hβ
  · exact affineBasisCoefficient_mem B β U hβ
  · intro h hh
    obtain ⟨_, hsmall, hcoord⟩ := hdata h hh
    refine ⟨?_, ?_⟩
    · norm_num at hsmall ⊢
      exact hsmall
    · rw [hP h (hKJ hh)]
      have he : (fun d => α d + ∑ i, (x h i : ℝ) • β i d) =
          fun d => α' d + ∑ i, affineCyclicTorusLocalLift t c h₀ h i • β' i d := by
        funext d
        change α d + ∑ i, integerVectorRealMap (x h) i • β i d = _
        rw [hcoord]
        exact affine_basis_change B α β c (affineCyclicTorusLocalLift t c h₀ h) d
      rw [he]

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_common_local_marked_family
    {t : ℕ} {B : ℝ} (hB : 0 ≤ B) (ht : (t : ℝ) ≤ B)
    (η : (Fin t → ℤ) →+ ZMod N) (radius : Fin t → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (radius i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (hdense : Real.exp (-B) * N ≤ (J.card : ℝ))
    (v : ZMod N → Fin t → ℤ) (hv : ∀ h ∈ J, ∀ i, |v h i| ≤ (radius i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (v h))
    (A : ZMod N → VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (Γ : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (hΓdeg : DegreeLE (fun _ : Unit => 1) s Γ) (hΓzero : coefficients Γ 0 = 0)
    (hΓ : ∀ j : Fin s, coefficients Γ (Finsupp.single () (j.val + 1)) ∈
      (D.coefficientFreeSpan j).baseChange ℝ)
    (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (β : Fin t → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hα : ∀ j, α j ∈ (D.dependentFreeSpan j).baseChange ℝ)
    (hβ : ∀ i j, β i j ∈ (D.dependentFreeSpan j).baseChange ℝ)
    (hA : ∀ h ∈ J, A h = Γ + positiveUnivariate (fun j => α j + ∑ i, (v h i : ℝ) • β i j)) :
    ∃ K ⊆ J, K.Nonempty ∧ Real.exp (-((B + 4) ^ 7)) * N ≤ (K.card : ℝ) ∧
      ∃ (u c : Fin t → ℝ)
        (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
        (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ),
        (∀ i, u i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * u i = (k : ℝ)) ∧
        (∀ i, |c i| ≤ properCyclicCoordinateBound t (Real.exp (-B)) + 1 / 16) ∧
        ∀ h ∈ K, (∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 16) ∧
          A h = positiveUnivariate (fun j => (x j).val +
            ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) ∧
          ∀ n : ℤ,
            (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t
                (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ))).baseChange ℝ
                  (D.localAffineMarkedLift t x y u c h₀ h n) = eval (fun _ => (n : ℚ)) (A h) := by
  obtain ⟨K, hKJ, hK, hcard, _, _, u, c, α', β', hu, hperiod, hc, hα', hβ', hlocal⟩ :=
    exists_local_affine_polynomial_family hB ht η radius hinj h₀ J hJ hdense v hv hrep
      A Γ α β (fun j => (D.dependentFreeSpan j).baseChange ℝ) hα hβ hA
  let x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ := fun j =>
    ⟨coefficients Γ (Finsupp.single () (j.val + 1)) + α' j,
      Submodule.add_mem _ (hΓ j) (Submodule.baseChange_mono ℝ
        (D.dependentFreeSpan_le_coefficientFreeSpan j) (hα' j))⟩
  let y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ :=
    fun j i => ⟨β' i j, hβ' i j⟩
  refine ⟨K, hKJ, hK, hcard, u, c, x, y, hu, hperiod, hc, ?_⟩
  intro h hh
  obtain ⟨hsmall, hpoly⟩ := hlocal h hh
  have he : A h = positiveUnivariate (fun j => (x j).val +
      ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
    rw [hpoly, ← positiveUnivariate_reconstruct Γ hΓdeg hΓzero]
    simp only [x, y, positiveUnivariate, monomial, TensorProduct.tmul_add,
      Finset.sum_add_distrib, add_assoc]
  exact ⟨hsmall, he, fun n => D.localAffineMarkedLift_eq_polynomial_eval t x y u c h₀ A h he n⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.QuarticKernelCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_quartic_kernel_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
        {N : ℕ} [NeZero N] (i j : Fin W.outputDim),
      Real.exp (-p) ≤ (boxPhaseMoment 4 (fun x : Fin 4 → ZMod N =>
        W.quarticAntisymmetric i j (fun k => ((x k).val : ℤ)))).re →
      Nonempty (NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        Finset.univ (fun x : Fin 4 → ZMod N => fun k => ((x k).val : ℤ))
        (fun x => W.quarticAntisymmetric i j (fun k => ((x k).val : ℤ)))) := by
  obtain ⟨A, _, hanchor⟩ := NativeMultidegreeNilcharacter.exists_quartic_anchor_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p hp W N _ i j hbias
  let K := W.quarticAntisymmetric i j
  let Kc := fun x : Fin 4 → ZMod N => K (fun k => ((x k).val : ℤ))
  obtain ⟨a, ha⟩ := exists_box_corner_anchor_correlation Kc
  obtain ⟨E⟩ := hanchor W i j (fun k => ((a k).val : ℤ))
  have hmap (x : Fin 4 → ZMod N) : boxCornerAnchor Kc a x =
      boxCornerAnchor K (fun k => ((a k).val : ℤ)) (fun k => ((x k).val : ℤ)) :=
    boxCornerAnchor_map (fun z : ZMod N => (z.val : ℤ)) K a x
  have hcorr : Real.exp (-p) ≤ ‖𝔼 x : Fin 4 → ZMod N,
      K (fun k => ((x k).val : ℤ)) *
        star (star (boxCornerAnchor K (fun k => ((a k).val : ℤ))
          (fun k => ((x k).val : ℤ))))‖ := by
    have h := hbias.trans ha
    simp_rw [hmap] at h
    simpa only [Kc, star_star] using h
  obtain ⟨S⟩ := NativeSampleCorrelation.exists_of_expansion E.conjugate hp hcorr
  have hcost : p + (p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨S.mono hcost⟩

end Erdos3

end

end OAI
end

