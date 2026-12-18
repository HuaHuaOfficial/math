import Conjectures.Erdos.ProgressionsPort.G0083
import Conjectures.Erdos.ProgressionsPort.G0084
import Conjectures.Erdos.ProgressionsPort.G0085

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.CubicCoordinateSlices
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open Module
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_cubic_frozen_affine_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (d : CubicReplicatedIndex) (A : CubicReplicatedIndex → Fin 3 → ℤ)
      (b : CubicReplicatedIndex → ℤ) (out : Fin V.outputDim),
      (∀ k, A d k = 0) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
        (fun x => V.eval out (integerAffineMap A b x))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_freezing_niltest (fun _ : CubicReplicatedIndex => 1)
  refine ⟨C, hC, ?_⟩
  intro p V d A b out hA
  classical
  let S : Finset CubicReplicatedIndex := Finset.univ.erase d
  have hcard : Fintype.card CubicReplicatedIndex = 3 := by
    calc
      _ = ∑ j : Fin 2, mixedCorrelationDegree 2 j := replicatedIndex_card _
      _ = 3 := by rw [Fin.sum_univ_two]; rfl
  have hdegree : (∑ j ∈ S, (1 : ℕ)) = 2 := by simp [S, hcard]
  obtain ⟨t, n, ht, _hn, D, hD⟩ := hfreeze V S b out
  have ht2 : t = 2 := ht.trans hdegree
  rcases ht2 with rfl
  let K := V.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 D.basis
  obtain ⟨T, _hTnorm, hT, _hzero, heval⟩ := hD
  let U := T.affinePullback (fun j k => A j.val k) (fun j => b j.val)
  have hU : U.ComplexityLE ((p + C) ^ C) := hT
  have hvalue (x : Fin 3 → ℤ) : U.eval x = V.eval out (integerAffineMap A b x) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, heval]
    apply congrArg (V.eval out)
    funext j
    by_cases hj : j ∈ S
    · simp [freezeCoordinates, hj, integerAffineMap]
    · have hjd : j = d := by simpa [S] using hj
      subst j
      simp [freezeCoordinates, hj, integerAffineMap, hA]
  let E : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 ((p + C) ^ C) U.eval :=
    NativeIntegerExpansion.ofTest U hU (fun _ => rfl)
  have heq : U.eval = (fun x => V.eval out (integerAffineMap A b x)) := funext hvalue
  exact ⟨heq ▸ E⟩

theorem exists_cubic_scalar_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (out : Fin V.outputDim) (d : Fin 3) (c shift : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
        (fun x => let z := Function.update x d c
          V.eval out (cubicTrilinearInput (z 1) (z 2) (z 0 + shift)))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_cubic_frozen_affine_expansion
  refine ⟨C, hC, ?_⟩
  intro p V out d c shift
  let coord : CubicReplicatedIndex → Fin 3 := fun j =>
    if j.1 = 0 then 1 else if j.2.val = 0 then 2 else 0
  let index : Fin 3 → CubicReplicatedIndex :=
    ![cubicRightReplica, ⟨0, ⟨0, by decide⟩⟩, cubicLeftReplica]
  have hindex (k : Fin 3) : coord (index k) = k := by fin_cases k <;> rfl
  let A : CubicReplicatedIndex → Fin 3 → ℤ := fun j k =>
    if coord j = d then 0 else if k = coord j then 1 else 0
  let b : CubicReplicatedIndex → ℤ := fun j =>
    (if coord j = d then c else 0) + (if coord j = 0 then shift else 0)
  obtain ⟨E⟩ := hfreeze V (index d) A b out (by intro k; simp [A, hindex])
  have hmap (x : Fin 3 → ℤ) (j : CubicReplicatedIndex) :
      integerAffineMap A b x j = (Function.update x d c) (coord j) +
        (if coord j = 0 then shift else 0) := by
    by_cases hj : coord j = d
    · simp [integerAffineMap, A, b, hj]
    · simp [integerAffineMap, A, b, hj, ite_mul]
      abel
  have heq (x : Fin 3 → ℤ) : integerAffineMap A b x =
      cubicTrilinearInput ((Function.update x d c) 1) ((Function.update x d c) 2)
        ((Function.update x d c) 0 + shift) := by
    funext j
    rw [hmap]
    by_cases hj : j.1 = 0
    · simp [coord, cubicTrilinearInput, hj]
    · by_cases hk : j.2.val = 0 <;> simp [coord, cubicTrilinearInput, hj, hk]
  exact ⟨by simpa only [heq] using E⟩

theorem exists_cubic_kernel_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (i j : Fin V.outputDim × Fin V.outputDim) (d : Fin 3) (c shift : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
        (fun x => let z := Function.update x d c
          V.cubicAntisymmetricPair i j (z 1) (z 2) (z 0 + shift))) := by
  obtain ⟨A, _, hscalar⟩ := exists_cubic_scalar_coordinate_slice
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Q + Polynomial.C B) ^ B + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p V i j d c shift
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let e : Fin 3 → Fin 3 := ![0, 2, 1]
  have he0 : e 0 = 0 := rfl
  have he1 : e 1 = 2 := rfl
  have he2 : e 2 = 1 := rfl
  have hswap (x : Fin 3 → ℤ) : Function.update (fun k => x (e k)) (e d) c =
      fun k => (Function.update x d c) (e k) := by
    funext k
    fin_cases d <;> fin_cases k <;> rfl
  have hright (out : Fin V.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
        (fun x => let z := Function.update x d c
          V.eval out (cubicTrilinearInput (z 2) (z 1) (z 0 + shift)))) := by
    obtain ⟨E⟩ := hscalar V out (e d) c shift
    have E' : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
        (fun x => let z := Function.update (fun k => x (e k)) (e d) c
          V.eval out (cubicTrilinearInput (z 1) (z 2) (z 0 + shift))) :=
      E.linearPullbackHom (fun k => ⟨⟨fun x => x (e k), rfl⟩, fun _ _ => rfl⟩)
    exact ⟨by simpa only [hswap, he0, he1, he2] using E'⟩
  obtain ⟨L₁⟩ := hscalar V i.1 d c shift
  obtain ⟨L₂⟩ := hscalar V i.2 d c shift
  obtain ⟨R₁⟩ := hright j.1
  obtain ⟨R₂⟩ := hright j.2
  obtain ⟨F₁⟩ := hmul hq L₁.conjugate R₁
  obtain ⟨F₂⟩ := hmul hq L₂.conjugate R₂
  obtain ⟨F⟩ := hmul (by positivity : 0 ≤ (q + B) ^ B) F₁ F₂
  have hcost : ((q + B) ^ B + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨F.mono hcost⟩

theorem cubicAntisymmetricPair_norm {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (i j : Fin V.outputDim × Fin V.outputDim) (h y k : ℤ) :
    ‖V.cubicAntisymmetricPair i j h y k‖ ≤ 1 := by
  simp only [cubicAntisymmetricPair, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval _ _)).trans
      (V.norm_eval _ _))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval _ _)).trans (V.norm_eval _ _))

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticSurvivorMultilinearization
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_ternary_expansion_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      l.Nodup → NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun j x => W.eval j (ternaryCoordinateInput l x))
        (ternaryCoordinateExpansion W.eval l) := by
  induction l with
  | nil =>
    obtain ⟨C, hC, hself⟩ := exists_integer_self_equivalence (σ := σ)
    refine ⟨C, hC, ?_⟩
    intro p W _
    have E := (hself W).coordinatePullback (fun j => ((0 : Fin 3), j))
    change NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
      (fun j (x : (Fin 3 × σ) → ℤ) => W.eval j (fun i => x (0, i)))
      (fun j x => W.eval j (fun i => x (0, i)))
    exact E
  | cons i l ih =>
    obtain ⟨A, _, hprevious⟩ := ih
    obtain ⟨B, _, hstep⟩ := exists_ternary_coordinate_equivalence (σ := σ)
    obtain ⟨D, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
    obtain ⟨F, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
    let X : Polynomial ℕ := Polynomial.X
    let U := (X + Polynomial.C A) ^ A
    let V := (U + Polynomial.C D) ^ D
    let T := (U + V + Polynomial.C D) ^ D
    let R := (X + Polynomial.C B) ^ B + T
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C F) ^ F)
    refine ⟨C, hC, ?_⟩
    intro p W hl
    have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
    let u := (p + A) ^ A
    let v := (u + D) ^ D
    let t := (u + v + D) ^ D
    let r := (p + B) ^ B + t
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hBt : (p + B) ^ B ≤ r := le_add_of_nonneg_right ht
    have htr : t ≤ r := le_add_of_nonneg_left (by positivity)
    have E := hprevious W hl.tail
    have E₁ := E.coordinatePullback (ternaryReplaceIndex i 1)
    have E₂ := E.coordinatePullback (ternaryReplaceIndex i 2)
    have E₁₂ := htensor hu E₁ E₂
    have Eall := htensor (add_nonneg hu hv)
      (E.mono (le_add_of_nonneg_right hv)) (E₁₂.mono (le_add_of_nonneg_left hu))
    have E' : NativeIntegerVectorEquivalence (Fintype.card σ - 1) t
        (fun a : Fin W.outputDim × (Fin W.outputDim × Fin W.outputDim) => fun x =>
          W.eval a.1 (ternaryCoordinateInput l x) *
            (W.eval a.2.1 (ternaryCoordinateInput l (ternaryReplaceInput i 1 x)) *
              W.eval a.2.2 (ternaryCoordinateInput l (ternaryReplaceInput i 2 x))))
        (ternaryCoordinateExpansion W.eval (i :: l)) := Eall
    have hunit (x : (Fin 3 × σ) → ℤ) :
        ∑ a : Fin W.outputDim × (Fin W.outputDim × Fin W.outputDim),
          ‖W.eval a.1 (ternaryCoordinateInput l x) *
            (W.eval a.2.1 (ternaryCoordinateInput l (ternaryReplaceInput i 1 x)) *
              W.eval a.2.2 (ternaryCoordinateInput l (ternaryReplaceInput i 2 x)))‖ ^ 2 = 1 := by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]
    have H := htrans hr ((hstep W l i (List.nodup_cons.mp hl).1).mono hBt) (E'.mono htr) hunit
    have hcost : (r + F) ^ F ≤ (p + C) ^ C := by
      simpa [X, U, V, T, R, u, v, t, r, Polynomial.eval₂_pow] using hbudget p hp
    exact H.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_ternary_assignment_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      l.Nodup → NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun j x => W.eval j (ternaryCoordinateInput l x))
        (fun a : (Fin l.length → Fin 3) → Fin W.outputDim => fun x =>
          ∏ v : Fin l.length → Fin 3, W.eval (a v) (ternaryLeafInput l v x)) := by
  obtain ⟨A, _, hexpand⟩ := exists_ternary_expansion_equivalence l
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C (3 ^ l.length) * X + X)
  refine ⟨C, hC, ?_⟩
  intro p W hl
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hsum : (p + A) ^ A + (3 ^ l.length : ℕ) * p + p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hnp : 0 ≤ (3 ^ l.length : ℕ) * p := by positivity
  have hAC : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hnC : (3 ^ l.length : ℕ) * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card ((Fin l.length → Fin 3) → Fin W.outputDim) : ℝ) ≤
      Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ (3 ^ l.length) := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound _
      _ = Real.exp ((3 ^ l.length : ℕ) * p) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnC
  apply (hexpand W hl).of_coordinate_maps _ _ id (ternaryIndexOfFunction l.length)
    (fun _ _ => rfl) _ _ hdim hAC
  · intro a x
    exact (ternaryCoordinateExpansion_leaves W.eval l a x).symm
  · simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpC)

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

abbrev QuarticReplicatedIndex := ReplicatedIndex (mixedCorrelationDegree 3)

def quarticReplica (j : Fin 3) : QuarticReplicatedIndex := ⟨1, ⟨j.val, j.isLt⟩⟩

def quarticRepeatedCoordinates : List QuarticReplicatedIndex :=
  [quarticReplica 0, quarticReplica 1, quarticReplica 2]

def quarticInput (h : ℤ) (v : Fin 3 → ℤ) (j : QuarticReplicatedIndex) : ℤ :=
  if j.1 = 0 then h else if j.2.val = 0 then v 0 else if j.2.val = 1 then v 1 else v 2

def quarticTernarySample (h : ℤ) (y : Fin 3 → ℤ) (j : Fin 3 × QuarticReplicatedIndex) : ℤ :=
  if j.2.1 = 0 then h else y j.1

theorem quarticInput_diagonal (h n : ℤ) :
    quarticInput h (fun _ => n) = fun j : QuarticReplicatedIndex => correlationInput h n j.1 := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;> simp [quarticInput, correlationInput] <;> rfl

theorem quarticTernarySample_sum (h : ℤ) (y : Fin 3 → ℤ) :
    ternaryCoordinateInput quarticRepeatedCoordinates (quarticTernarySample h y) =
      quarticInput h (fun _ => y 0 + y 1 + y 2) := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [ternaryCoordinateInput, quarticRepeatedCoordinates, quarticReplica,
      quarticTernarySample, quarticInput, Fin.sum_univ_three]

theorem quarticTernarySample_leaf (h : ℤ) (y : Fin 3 → ℤ) (v : Fin 3 → Fin 3) :
    ternaryLeafInput quarticRepeatedCoordinates v (quarticTernarySample h y) =
      quarticInput h (fun j => y (v j)) := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [ternaryLeafInput, quarticRepeatedCoordinates, quarticReplica,
      quarticTernarySample, quarticInput, ternaryReplaceInput, ternaryReplaceIndex,
      Fin.tail, Fin.ext_iff, -Fin.val_eq_zero_iff]

namespace NativeMultidegreeNilcharacter

theorem exists_quartic_ternary_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun j (x : Fin 4 → ℤ) => W.eval j (quarticInput (x 0) (fun _ => x 1 + x 2 + x 3)))
        (fun a : (Fin 3 → Fin 3) → Fin W.outputDim => fun x =>
          ∏ v : Fin 3 → Fin 3, W.eval (a v) (quarticInput (x 0) (fun j => x (v j).succ))) := by
  let := replicatedMixed_nonempty 3
  obtain ⟨C, hC, hexpand⟩ := exists_ternary_assignment_equivalence quarticRepeatedCoordinates
  refine ⟨C, hC, ?_⟩
  intro p W
  have hnodup : quarticRepeatedCoordinates.Nodup := by decide
  let A (j : Fin 3 × QuarticReplicatedIndex) : ((Fin 4 → ℤ) →+ ℤ) :=
    if j.2.1 = 0 then
      { toFun := fun x => x 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
    else { toFun := fun x => x j.1.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hA (x : Fin 4 → ℤ) : (fun j => A j x) = quarticTernarySample (x 0) (fun j => x j.succ) := by
    funext j
    simp only [A, quarticTernarySample]
    split_ifs <;> rfl
  have E := (hexpand W hnodup).linearPullbackHom A
  change NativeIntegerVectorEquivalence (Fintype.card QuarticReplicatedIndex - 1) ((p + C) ^ C)
    (fun j (x : Fin 4 → ℤ) => W.eval j
      (ternaryCoordinateInput quarticRepeatedCoordinates (fun j => A j x)))
    (fun a : (Fin 3 → Fin 3) → Fin W.outputDim => fun x =>
      ∏ v : Fin 3 → Fin 3, W.eval (a v)
        (ternaryLeafInput quarticRepeatedCoordinates v (fun j => A j x))) at E
  have h0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simpa only [hA, quarticTernarySample_sum, quarticTernarySample_leaf,
    replicatedMixed_card, Nat.reduceAdd, Nat.reduceSub, h0, h1, h2] using E

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev QuarticBinaryAssignment := Fin 3 → Fin 2

abbrev QuarticTernaryAssignment := Fin 3 → Fin 3

abbrev QuarticSurvivor :=
  {v : QuarticTernaryAssignment // (∃ j, v j = 1) ∧ ∃ j, v j = 2}

def quarticBinaryWord (b : Fin 2) (v : QuarticBinaryAssignment) : QuarticTernaryAssignment :=
  fun j => if v j = 0 then 0 else b.succ

def quarticAssignmentMap :
    (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor → Option QuarticTernaryAssignment
  | Sum.inl (b, v) => if b = 1 ∧ v = 0 then none else some (quarticBinaryWord b v)
  | Sum.inr v => some v.val

theorem quarticAssignmentMap_bijective : Function.Bijective quarticAssignmentMap := by
  decide

noncomputable def quarticAssignmentEquiv :
    (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor ≃ Option QuarticTernaryAssignment :=
  Equiv.ofBijective quarticAssignmentMap quarticAssignmentMap_bijective

theorem quarticSurvivor_card : Fintype.card QuarticSurvivor = 12 := by
  decide

theorem quarticAssignmentMap_word
    (r : (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor) :
    (quarticAssignmentMap r).getD 0 =
      Sum.elim (fun b => quarticBinaryWord b.1 b.2) Subtype.val r := by
  rcases r with ⟨b, v⟩ | v
  · simp only [quarticAssignmentMap, Sum.elim_inl]
    split_ifs with h
    · rcases h with ⟨_, rfl⟩
      funext j
      simp [quarticBinaryWord]
    · rfl
  · rfl

theorem quartic_assignment_product {I : Type*} (f : QuarticTernaryAssignment → I → ℂ)
    (a : (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor → I) :
    f 0 (a (quarticAssignmentEquiv.symm none)) *
        (∏ v : QuarticTernaryAssignment, f v (a (quarticAssignmentEquiv.symm (some v)))) =
      ((∏ v : QuarticBinaryAssignment, f (quarticBinaryWord 0 v) (a (Sum.inl (0, v)))) *
        (∏ v : QuarticBinaryAssignment, f (quarticBinaryWord 1 v) (a (Sum.inl (1, v))))) *
        ∏ v : QuarticSurvivor, f v.val (a (Sum.inr v)) := by
  let F (o : Option QuarticTernaryAssignment) := f (o.getD 0) (a (quarticAssignmentEquiv.symm o))
  calc
    _ = ∏ o : Option QuarticTernaryAssignment, F o := (Fintype.prod_option F).symm
    _ = ∏ r : (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor,
        F (quarticAssignmentEquiv r) := (quarticAssignmentEquiv.prod_comp F).symm
    _ = _ := by
      simp only [F, Equiv.symm_apply_apply]
      change (∏ r : (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor,
        f ((quarticAssignmentMap r).getD 0) (a r)) = _
      simp only [quarticAssignmentMap_word, Fintype.prod_sum_type, Fintype.prod_prod_type,
        Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticBinarySample (h : ℤ) (y : Fin 2 → ℤ) : Option QuarticReplicatedIndex → ℤ
  | none => y 1
  | some j => if j.1 = 0 then h else y 0

theorem quarticBinarySample_sum (h : ℤ) (y : Fin 2 → ℤ) :
    coordinateTranslatedInput quarticRepeatedCoordinates (quarticBinarySample h y) =
      quarticInput h (fun _ => y 0 + y 1) := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateTranslatedInput, quarticRepeatedCoordinates, quarticReplica,
      quarticBinarySample, quarticInput]

theorem quarticBinarySample_leaf (h : ℤ) (y : Fin 2 → ℤ) (v : Fin 3 → Fin 2) :
    binaryLeafInput quarticRepeatedCoordinates v (quarticBinarySample h y) =
      quarticInput h (fun j => y (v j)) := by
  have hf (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
  rcases hf (v 0) with h0 | h0 <;>
    rcases hf (v 1) with h1 | h1 <;>
      rcases hf (v 2) with h2 | h2
  all_goals
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [binaryLeafInput, quarticRepeatedCoordinates, quarticReplica,
        quarticBinarySample, quarticInput, coordinateReplaceInput, coordinateReplaceIndex,
        Fin.tail, h0, h1, h2, Fin.ext_iff, -Fin.val_eq_zero_iff]

namespace NativeMultidegreeNilcharacter

theorem exists_quartic_binary_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun j (x : Fin 3 → ℤ) => W.eval j (quarticInput (x 0) (fun _ => x 1 + x 2)))
        (fun a : (Fin 3 → Fin 2) → Fin W.outputDim => fun x =>
          ∏ v : Fin 3 → Fin 2, W.eval (a v) (quarticInput (x 0) (fun j => x (v j).succ))) := by
  let := replicatedMixed_nonempty 3
  obtain ⟨C, hC, hexpand⟩ := exists_binary_assignment_equivalence quarticRepeatedCoordinates
  refine ⟨C, hC, ?_⟩
  intro p W
  have hnodup : quarticRepeatedCoordinates.Nodup := by decide
  let A : Option QuarticReplicatedIndex → ((Fin 3 → ℤ) →+ ℤ)
    | none => { toFun := fun x => x 2, map_zero' := rfl, map_add' := fun _ _ => rfl }
    | some j => if j.1 = 0 then
        { toFun := fun x => x 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
      else { toFun := fun x => x 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hA (x : Fin 3 → ℤ) : (fun j => A j x) = quarticBinarySample (x 0) (fun j => x j.succ) := by
    funext j
    cases j with
    | none => rfl
    | some j =>
      simp only [A, quarticBinarySample]
      split_ifs <;> rfl
  have E := (hexpand W hnodup).linearPullbackHom A
  change NativeIntegerVectorEquivalence (Fintype.card QuarticReplicatedIndex - 1) ((p + C) ^ C)
    (fun j (x : Fin 3 → ℤ) => W.eval j
      (coordinateTranslatedInput quarticRepeatedCoordinates (fun j => A j x)))
    (fun a : (Fin 3 → Fin 2) → Fin W.outputDim => fun x =>
      ∏ v : Fin 3 → Fin 2, W.eval (a v)
        (binaryLeafInput quarticRepeatedCoordinates v (fun j => A j x))) at E
  have h0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  simpa only [hA, quarticBinarySample_sum, quarticBinarySample_leaf,
    replicatedMixed_card, Nat.reduceAdd, Nat.reduceSub, h0, h1] using E

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticReflectionMatrix : Option QuarticReplicatedIndex → Fin 4 → ℤ
  | none => ![0, 1, 0, 0]
  | some j => if j.1 = 0 then ![1, 0, 0, 0]
    else if j.2.val = 0 then ![-1, -1, 0, 0]
    else if j.2.val = 1 then ![0, 0, 1, 0] else ![0, 0, 0, 1]

def quarticReflectionOffset (c : ℤ) : Option QuarticReplicatedIndex → ℤ
  | none => 0
  | some j => if j.1 = 0 then 0 else if j.2.val = 0 then c else 0

theorem quarticReflectionInput_sum (c : ℤ) (x : Fin 4 → ℤ) :
    coordinateAdditionInputs (quarticReplica 0)
      (integerAffineMap quarticReflectionMatrix (quarticReflectionOffset c) x) 0 =
        quarticInput (x 0) ![c - x 0, x 2, x 3] := by
  have hne : (⟨1, ⟨2, by decide⟩⟩ : QuarticReplicatedIndex) ≠ ⟨1, ⟨0, by decide⟩⟩ := by decide
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateAdditionInputs, integerAffineMap, quarticReflectionMatrix,
      quarticReflectionOffset, quarticReplica, quarticInput, Fin.sum_univ_four, hne]
  ring

theorem quarticReflectionInput_left (c : ℤ) (x : Fin 4 → ℤ) :
    coordinateAdditionInputs (quarticReplica 0)
      (integerAffineMap quarticReflectionMatrix (quarticReflectionOffset c) x) 1 =
        quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3] := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateAdditionInputs, integerAffineMap, quarticReflectionMatrix,
      quarticReflectionOffset, quarticReplica, quarticInput, Fin.sum_univ_four]
  ring

theorem quarticReflectionInput_right (c : ℤ) (x : Fin 4 → ℤ) :
    coordinateAdditionInputs (quarticReplica 0)
      (integerAffineMap quarticReflectionMatrix (quarticReflectionOffset c) x) 2 =
        quarticInput (x 0) ![x 1, x 2, x 3] := by
  have hne : (⟨1, ⟨2, by decide⟩⟩ : QuarticReplicatedIndex) ≠ ⟨1, ⟨0, by decide⟩⟩ := by decide
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateAdditionInputs, integerAffineMap, quarticReflectionMatrix,
      quarticReflectionOffset, quarticReplica, quarticInput, Fin.sum_univ_four, hne]

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_quartic_second_multilinearization :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 3) p),
      ∃ W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) ((p + C) ^ C),
        W.dim ≤ 16 * M.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 3)) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 3) e).symm j)) =
            W.eval k x) ∧
        NativeIntegerVectorEquivalence 3 ((p + C) ^ C) M.eval
          (fun i x => W.eval i (quarticInput (x 0) (fun _ => x 1))) ∧
        NativeIntegerVectorEquivalence 3 ((p + C) ^ C) (M.mixedSecondDifferenceWithShift 0)
          (mixedSecondDifferenceVector (fun i x => W.eval i (quarticInput (x 0) (fun _ => x 1)))) := by
  obtain ⟨A, _, hmulti⟩ := exists_symmetric_multilinearization 3
  obtain ⟨B, _, hsecond⟩ := NativeIntegerVectorEquivalence.exists_second_difference_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p M
  have hp : 0 ≤ p := (Nat.cast_nonneg M.dim).trans M.complexity.1.1
  let q := (p + A) ^ A
  let r := (q + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + r ≤ (p + C) ^ C := by
    simpa [X, U, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨W, hdim, hsymm, E⟩ := hmulti (mixedCorrelationDegree 3)
    (by rw [Fin.sum_univ_two]; rfl) M
  have heq (x : Fin 2 → ℤ) : (fun j : QuarticReplicatedIndex => x j.1) =
      quarticInput (x 0) (fun _ => x 1) := by
    rw [quarticInput_diagonal]
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> rfl
  have E' : NativeIntegerVectorEquivalence 3 q M.eval
      (fun i x => W.eval i (quarticInput (x 0) (fun _ => x 1))) := by
    simpa only [heq] using E
  refine ⟨W.mono hqC, ?_, hsymm, E'.mono hqC, ?_⟩
  · exact hdim
  · rw [M.mixedSecondDifferenceWithShift_zero]
    exact (hsecond hq E').mono hrC

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

def quarticPermutationWord (a : Fin 6) : QuarticTernaryAssignment :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] a

theorem quarticPermutationWord_bijective (a : Fin 6) : Function.Bijective (quarticPermutationWord a) := by
  fin_cases a <;> decide

noncomputable def quarticWordPermutation (a : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (quarticPermutationWord a) (quarticPermutationWord_bijective a)

def quarticDoubleFirstWord (j : Fin 3) : QuarticTernaryAssignment :=
  fun i => if i = j then 2 else 1

def quarticDoubleSecondWord (j : Fin 3) : QuarticTernaryAssignment :=
  fun i => if i = j then 1 else 2

def quarticSurvivorClassMap : Fin 6 ⊕ (Fin 3 ⊕ Fin 3) → QuarticSurvivor
  | Sum.inl a => ⟨quarticPermutationWord a, by fin_cases a <;> decide⟩
  | Sum.inr (Sum.inl j) => ⟨quarticDoubleFirstWord j, by fin_cases j <;> decide⟩
  | Sum.inr (Sum.inr j) => ⟨quarticDoubleSecondWord j, by fin_cases j <;> decide⟩

theorem quarticSurvivorClassMap_bijective : Function.Bijective quarticSurvivorClassMap := by
  decide

noncomputable def quarticSurvivorClassEquiv : Fin 6 ⊕ (Fin 3 ⊕ Fin 3) ≃ QuarticSurvivor :=
  Equiv.ofBijective quarticSurvivorClassMap quarticSurvivorClassMap_bijective

theorem quartic_survivor_class_product (f : QuarticSurvivor → ℂ) :
    (∏ v, f v) =
      (∏ a : Fin 6, f (quarticSurvivorClassMap (Sum.inl a))) *
        ((∏ j : Fin 3, f (quarticSurvivorClassMap (Sum.inr (Sum.inl j)))) *
          ∏ j : Fin 3, f (quarticSurvivorClassMap (Sum.inr (Sum.inr j)))) := by
  calc
    _ = ∏ a : Fin 6 ⊕ (Fin 3 ⊕ Fin 3), f (quarticSurvivorClassEquiv a) :=
      (quarticSurvivorClassEquiv.prod_comp f).symm
    _ = _ := by simp only [Fintype.prod_sum_type]; rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticTerm {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (v : QuarticTernaryAssignment) (i : I) (x : Fin 4 → ℤ) : ℂ :=
  f i (quarticInput (x 0) (fun j => x (v j).succ))

noncomputable def quarticFaceVector {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (b : Fin 2) (a : QuarticBinaryAssignment → I) (x : Fin 4 → ℤ) : ℂ :=
  ∏ v, quarticTerm f (quarticBinaryWord b v) (a v) x

noncomputable def quarticCommonVector {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (a : (QuarticBinaryAssignment → I) × (QuarticBinaryAssignment → I)) (x : Fin 4 → ℤ) : ℂ :=
  quarticFaceVector f 0 a.1 x * quarticFaceVector f 1 a.2 x

noncomputable def quarticSurvivorVector {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (a : QuarticSurvivor → I) (x : Fin 4 → ℤ) : ℂ :=
  ∏ v, quarticTerm f v.val (a v) x

theorem quarticFaceVector_unit {I : Type*} [Fintype I] (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) (b : Fin 2) (x : Fin 4 → ℤ) :
    ∑ a, ‖quarticFaceVector f b a x‖ ^ 2 = 1 := by
  change (∑ a : QuarticBinaryAssignment → I,
    ‖∏ v : QuarticBinaryAssignment, quarticTerm f (quarticBinaryWord b v) (a v) x‖ ^ 2) = 1
  exact finite_product_unit_vector
    (fun (v : QuarticBinaryAssignment) (i : I) => quarticTerm f (quarticBinaryWord b v) i x)
    (fun _ => hf _)

theorem quarticCommonVector_unit {I : Type*} [Fintype I] (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) (x : Fin 4 → ℤ) :
    ∑ a, ‖quarticCommonVector f a x‖ ^ 2 = 1 := by
  simp only [quarticCommonVector, Fintype.sum_prod_type, norm_mul, mul_pow,
    ← Finset.mul_sum, quarticFaceVector_unit f hf, mul_one]

theorem quarticSurvivorVector_unit {I : Type*} [Fintype I] (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) (x : Fin 4 → ℤ) :
    ∑ a, ‖quarticSurvivorVector f a x‖ ^ 2 = 1 := by
  change (∑ a : QuarticSurvivor → I,
    ‖∏ v : QuarticSurvivor, quarticTerm f v.val (a v) x‖ ^ 2) = 1
  exact finite_product_unit_vector
    (fun (v : QuarticSurvivor) (i : I) => quarticTerm f v.val i x) (fun _ => hf _)

def quarticFaceCoordinate (b : Fin 2) (j : Fin 3) : Fin 4 :=
  if j = 0 then 0 else if j = 1 then 1 else b.succ.succ

theorem quarticFaceCoordinate_word (b : Fin 2) (v : QuarticBinaryAssignment) (j : Fin 3) :
    quarticFaceCoordinate b (v j).succ = (quarticBinaryWord b v j).succ := by
  generalize h : v j = z
  fin_cases z <;> fin_cases b <;> simp [quarticFaceCoordinate, quarticBinaryWord, h]

def quarticPartitionCoordinate {I : Type*}
    (a : ((QuarticBinaryAssignment → I) × (QuarticBinaryAssignment → I)) × (QuarticSurvivor → I)) :
    (Fin 2 × QuarticBinaryAssignment) ⊕ QuarticSurvivor → I
  | Sum.inl (b, v) => if b = 0 then a.1.1 v else a.1.2 v
  | Sum.inr v => a.2 v

noncomputable def quarticAssignmentReindex {I : Type*}
    (a : ((QuarticBinaryAssignment → I) × (QuarticBinaryAssignment → I)) × (QuarticSurvivor → I)) :
    I × (QuarticTernaryAssignment → I) :=
  (quarticPartitionCoordinate a (quarticAssignmentEquiv.symm none),
    fun v => quarticPartitionCoordinate a (quarticAssignmentEquiv.symm (some v)))

theorem quartic_product_reindex {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (a : ((QuarticBinaryAssignment → I) × (QuarticBinaryAssignment → I)) × (QuarticSurvivor → I))
    (x : Fin 4 → ℤ) :
    f (quarticAssignmentReindex a).1 (quarticInput (x 0) (fun _ => x 1)) *
        (∏ v, quarticTerm f v ((quarticAssignmentReindex a).2 v) x) =
      quarticCommonVector f a.1 x * quarticSurvivorVector f a.2 x := by
  have h := quartic_assignment_product (fun v i => quarticTerm f v i x) (quarticPartitionCoordinate a)
  simpa [quarticAssignmentReindex, quarticPartitionCoordinate, quarticTerm,
    quarticCommonVector, quarticFaceVector, quarticSurvivorVector] using h

noncomputable def quarticSecondVector {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ)
    (a : (I × I) × (I × I)) (x : Fin 4 → ℤ) : ℂ :=
  (f a.1.1 (quarticInput (x 0) (fun _ => x 1)) *
    star (f a.1.2 (quarticInput (x 0) (fun _ => x 1 + x 2)))) *
    star (f a.2.1 (quarticInput (x 0) (fun _ => x 1 + x 3)) *
      star (f a.2.2 (quarticInput (x 0) (fun _ => x 1 + x 2 + x 3))))

theorem quarticSecondVector_eq {I : Type*} (f : I → (QuarticReplicatedIndex → ℤ) → ℂ) :
    mixedSecondDifferenceVector (fun i x => f i (quarticInput (x 0) (fun _ => x 1))) =
      quarticSecondVector f := by
  funext a x
  change (f a.1.1 (quarticInput (x 0) (fun _ => x 1 + 0)) *
    star (f a.1.2 (quarticInput (x 0) (fun _ => x 1 + x 2)))) *
    star (f a.2.1 (quarticInput (x 0) (fun _ => x 1 + x 3)) *
      star (f a.2.2 (quarticInput (x 0) (fun _ => x 1 + (x 2 + x 3))))) = _
  simp only [quarticSecondVector, add_zero, add_assoc]

namespace NativeMultidegreeNilcharacter

theorem exists_quartic_face_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) (b : Fin 2),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun i (x : Fin 4 → ℤ) => W.eval i
          (quarticInput (x 0) (fun _ => x 1 + x b.succ.succ)))
        (quarticFaceVector W.eval b) := by
  obtain ⟨C, hC, hexpand⟩ := exists_quartic_binary_expansion
  refine ⟨C, hC, ?_⟩
  intro p W b
  have E := (hexpand W).coordinatePullback (quarticFaceCoordinate b)
  change NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
    (fun i (x : Fin 4 → ℤ) => W.eval i (quarticInput (x (quarticFaceCoordinate b 0))
      (fun _ => x (quarticFaceCoordinate b 1) + x (quarticFaceCoordinate b 2))))
    (fun a : QuarticBinaryAssignment → Fin W.outputDim => fun x =>
      ∏ v : QuarticBinaryAssignment, W.eval (a v) (quarticInput (x (quarticFaceCoordinate b 0))
        (fun j => x (quarticFaceCoordinate b (v j).succ)))) at E
  have h0 : quarticFaceCoordinate b 0 = 0 := rfl
  have h1 : quarticFaceCoordinate b 1 = 1 := rfl
  have h2 : quarticFaceCoordinate b 2 = b.succ.succ := rfl
  change NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
    (fun i (x : Fin 4 → ℤ) => W.eval i
      (quarticInput (x 0) (fun _ => x 1 + x b.succ.succ)))
    (fun a : QuarticBinaryAssignment → Fin W.outputDim => fun x =>
      ∏ v : QuarticBinaryAssignment, W.eval (a v)
        (quarticInput (x 0) (fun j => x (quarticBinaryWord b v j).succ)))
  simpa only [h0, h1, h2, quarticFaceCoordinate_word] using E

theorem exists_quartic_diagonal_self_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun i (x : Fin 4 → ℤ) => W.eval i (quarticInput (x 0) (fun _ => x 1)))
        (fun i (x : Fin 4 → ℤ) => W.eval i (quarticInput (x 0) (fun _ => x 1))) := by
  let := replicatedMixed_nonempty 3
  obtain ⟨C, hC, hself⟩ := exists_integer_self_equivalence (σ := QuarticReplicatedIndex)
  refine ⟨C, hC, ?_⟩
  intro p W
  have E := (hself W).coordinatePullback (fun j => if j.1 = 0 then (0 : Fin 4) else 1)
  have hinput (x : Fin 4 → ℤ) : (fun j : QuarticReplicatedIndex => x (if j.1 = 0 then 0 else 1)) =
      quarticInput (x 0) (fun _ => x 1) := by
    funext j
    by_cases h : j.1 = 0 <;> simp [quarticInput, h]
  simpa only [hinput, replicatedMixed_card, Nat.reduceAdd, Nat.reduceSub] using E

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticFirstReplica : QuarticReplicatedIndex := ⟨0, ⟨0, by decide⟩⟩

def quarticAllCoordinates : List QuarticReplicatedIndex :=
  [quarticFirstReplica, quarticReplica 0, quarticReplica 1, quarticReplica 2]

def quarticDiagonalSampleInput (x : Fin 2 → ℤ) : Option QuarticReplicatedIndex → ℤ
  | none => x 0
  | some _ => x 1

def quarticDiagonalCorner (v : Fin 4 → Fin 2) (x : Fin 2 → ℤ) : QuarticReplicatedIndex → ℤ :=
  quarticInput (x (v 0).rev) (fun j => x (v j.succ).rev)

theorem quarticDiagonalCorner_zero (x : Fin 2 → ℤ) :
    quarticDiagonalCorner (fun _ => 0) x = fun _ => x 1 := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;> rfl

theorem quarticDiagonalSample_sum (x : Fin 2 → ℤ) :
    coordinateTranslatedInput quarticAllCoordinates (quarticDiagonalSampleInput x) =
      fun _ => x 1 + x 0 := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateTranslatedInput, quarticAllCoordinates, quarticFirstReplica,
      quarticReplica, quarticDiagonalSampleInput]

theorem quarticDiagonalSample_leaf (v : Fin 4 → Fin 2) (x : Fin 2 → ℤ) :
    binaryLeafInput quarticAllCoordinates v (quarticDiagonalSampleInput x) =
      quarticDiagonalCorner v x := by
  have hf (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
  rcases hf (v 0) with h0 | h0 <;>
    rcases hf (v 1) with h1 | h1 <;>
      rcases hf (v 2) with h2 | h2 <;>
        rcases hf (v 3) with h3 | h3
  all_goals
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [binaryLeafInput, quarticAllCoordinates, quarticFirstReplica, quarticReplica,
        quarticDiagonalSampleInput, quarticDiagonalCorner, quarticInput,
        coordinateReplaceInput, coordinateReplaceIndex, Fin.tail,
        h0, h1, h2, h3, Fin.ext_iff, -Fin.val_eq_zero_iff]

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticDiagonalTensor
    (a : (Fin 4 → Fin 2) → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∏ v, W.eval (a v) (quarticDiagonalCorner v x)

theorem quarticDiagonalTensor_norm
    (a : (Fin 4 → Fin 2) → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.quarticDiagonalTensor a x‖ ≤ 1 := by
  rw [quarticDiagonalTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem quarticDiagonalTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : (Fin 4 → Fin 2) → Fin W.outputDim, ‖W.quarticDiagonalTensor a x‖ ^ 2 = 1 := by
  simp only [quarticDiagonalTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : Fin 4 → Fin 2, ∑ a : Fin W.outputDim, ‖W.eval a (quarticDiagonalCorner v x)‖ ^ 2 :=
      (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_quartic_survivor_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (quarticSecondVector W.eval) (quarticSurvivorVector W.eval) := by
  obtain ⟨A, _, hface⟩ := exists_quartic_face_expansion
  obtain ⟨B, _, hternary⟩ := exists_quartic_ternary_expansion
  obtain ⟨D, _, hself⟩ := exists_quartic_diagonal_self_equivalence
  obtain ⟨T, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  obtain ⟨F, _, hcancel⟩ := NativeIntegerVectorEquivalence.exists_cancel_left_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B +
    (X + Polynomial.C D) ^ D + 28 * X + 2
  let R := Q + (Q + Polynomial.C T) ^ T
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C F) ^ F)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A + (p + B) ^ B + (p + D) ^ D + 28 * p + 2
  let t := (q + T) ^ T
  let r := q + t
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hB : 0 ≤ (p + B) ^ B := by positivity
  have hD : 0 ≤ (p + D) ^ D := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hAq : (p + A) ^ A ≤ q := by dsimp [q]; linarith
  have hBq : (p + B) ^ B ≤ q := by dsimp [q]; linarith
  have hDq : (p + D) ^ D ≤ q := by dsimp [q]; linarith
  have h28q : 28 * p ≤ q := by dsimp [q]; linarith
  have hqr : q ≤ r := by dsimp [r]; linarith
  have htr : t ≤ r := by dsimp [r]; linarith
  have h12r : 12 * p ≤ r := by linarith
  have h28r : 28 * p ≤ r := h28q.trans hqr
  have hcost : (r + F) ^ F ≤ (p + C) ^ C := by
    have h := hbudget p hp
    have hsum : r + (r + F) ^ F ≤ (p + C) ^ C := by
      simpa [X, Q, R, q, t, r, Polynomial.eval₂_pow] using h
    linarith
  let I := Fin W.outputDim
  let J := QuarticBinaryAssignment → I
  let L := QuarticSurvivor → I
  have hI : (Fintype.card I : ℝ) ≤ Real.exp p := by
    simpa only [I, Fintype.card_fin] using W.output_bound
  have h8 : (Fintype.card J : ℝ) ≤ Real.exp (8 * p) := by
    simpa only [J, I, Fintype.card_fun, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat] using
      (function_card_le_exp (A := QuarticBinaryAssignment) hI)
  have h12 : (Fintype.card L : ℝ) ≤ Real.exp (12 * p) := by
    simpa only [L, I, quarticSurvivor_card, Nat.cast_ofNat] using
      (function_card_le_exp (A := QuarticSurvivor) hI)
  have h16 : (Fintype.card (J × J) : ℝ) ≤ Real.exp (16 * p) := by
    calc
      _ ≤ Real.exp (2 * (8 * p)) := card_product_le_exp_two h8 h8
      _ = _ := congrArg Real.exp (by ring)
  have h28 : (Fintype.card ((J × J) × L) : ℝ) ≤ Real.exp (28 * p) := by
    calc
      _ = (Fintype.card (J × J) : ℝ) * (Fintype.card L : ℝ) := by
        simp only [Fintype.card_prod, Nat.cast_mul]
      _ ≤ Real.exp (16 * p) * Real.exp (12 * p) :=
        mul_le_mul h16 h12 (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have E : NativeIntegerVectorEquivalence 3 t
      (fun a : I × I => fun x : Fin 4 → ℤ =>
        W.eval a.1 (quarticInput (x 0) (fun _ => x 1 + x 2)) *
          W.eval a.2 (quarticInput (x 0) (fun _ => x 1 + x 3)))
      (quarticCommonVector W.eval) :=
    htensor hq ((hface W 0).mono hAq) ((hface W 1).mono hAq)
  have H := htensor hq ((hself W).mono hDq) ((hternary W).mono hBq)
  have H' : NativeIntegerVectorEquivalence 3 r
      (fun a : I × I => fun x : Fin 4 → ℤ =>
        W.eval a.1 (quarticInput (x 0) (fun _ => x 1)) *
          W.eval a.2 (quarticInput (x 0) (fun _ => x 1 + x 2 + x 3)))
      (fun a : (J × J) × L => fun x =>
        quarticCommonVector W.eval a.1 x * quarticSurvivorVector W.eval a.2 x) := by
    apply H.of_coordinate_maps _ _ id quarticAssignmentReindex
      (fun _ _ => rfl) _ (H.left_dimension.trans (Real.exp_le_exp.mpr htr))
      (h28.trans (Real.exp_le_exp.mpr h28r)) htr
    intro a x
    exact (quartic_product_reindex W.eval a x).symm
  have K := hcancel hr (E.mono htr) H' (quarticCommonVector_unit W.eval W.unit_eval)
    (h12.trans (Real.exp_le_exp.mpr h12r))
  apply K.conjugate.of_coordinate_maps _ _
    (fun a : (I × I) × (I × I) => ((a.1.2, a.2.1), (a.1.1, a.2.2))) id
    _ _ (K.left_dimension.trans (Real.exp_le_exp.mpr hcost))
    (K.right_dimension.trans (Real.exp_le_exp.mpr hcost)) hcost
  · intro a x
    simp only [quarticSecondVector, star_mul, star_star]
    ring
  · intro a x
    exact (star_star (quarticSurvivorVector W.eval a x)).symm

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_quartic_survivor_multilinearization :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 3) p),
      ∃ W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) ((p + C) ^ C),
        W.dim ≤ 16 * M.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 3)) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree 3) e).symm j)) =
            W.eval k x) ∧
        NativeIntegerVectorEquivalence 3 ((p + C) ^ C) M.eval
          (fun i x => W.eval i (quarticInput (x 0) (fun _ => x 1))) ∧
        NativeIntegerVectorEquivalence 3 ((p + C) ^ C) (M.mixedSecondDifferenceWithShift 0)
          (quarticSurvivorVector W.eval) := by
  obtain ⟨A, _, hmulti⟩ := exists_quartic_second_multilinearization
  obtain ⟨B, _, hsurvive⟩ := exists_quartic_survivor_equivalence
  obtain ⟨D, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let R := (Q + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + R + 2 + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro p M
  have hp : 0 ≤ p := (Nat.cast_nonneg M.dim).trans M.complexity.1.1
  let q := (p + A) ^ A
  let r := (q + B) ^ B
  let s := q + r + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hqs : q ≤ s := by dsimp [s]; linarith
  have hrs : r ≤ s := by dsimp [s]; linarith
  have hD : 0 ≤ (s + D) ^ D := by positivity
  have htotal : q + (s + D) ^ D ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, s, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hDC : (s + D) ^ D ≤ (p + C) ^ C := by linarith
  obtain ⟨W, hdim, hsymm, Ebase, Esecond⟩ := hmulti M
  have E : NativeIntegerVectorEquivalence 3 q (M.mixedSecondDifferenceWithShift 0)
      (quarticSecondVector W.eval) := by
    simpa only [quarticSecondVector_eq] using Esecond
  have hunit (x : Fin 4 → ℤ) : ∑ a, ‖quarticSecondVector W.eval a x‖ ^ 2 = 1 := by
    simp only [quarticSecondVector, Fintype.sum_prod_type, norm_mul, norm_star,
      mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]
  have H := htrans hs (E.mono hqs) ((hsurvive W).mono hrs) hunit
  exact ⟨W.mono hqC, hdim, hsymm, Ebase.mono hqC, H.mono hDC⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubicAnchorExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def NativeIntegerExpansion.fixCoordinate {σ : Type*} [Fintype σ] [DecidableEq σ]
    {s : ℕ} {p : ℝ} {f : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion (fun _ : σ => 1) s p f) (d : σ) (c : ℤ) :
    NativeIntegerExpansion (fun _ : σ => 1) s p (fun x => f (Function.update x d c)) := by
  let A : σ → σ → ℤ := fun i j => if i = d then 0 else if j = i then 1 else 0
  let b : σ → ℤ := fun i => if i = d then c else 0
  have heq (x : σ → ℤ) : integerAffineMap A b x = Function.update x d c := by
    funext i
    by_cases hi : i = d
    · subst i
      simp [integerAffineMap, A, b]
    · simp [integerAffineMap, A, b, hi, ite_mul]
  simpa only [heq] using E.affinePullback A b

theorem NativeMultidegreeNilcharacter.exists_cubic_anchor_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ) (a : Fin 3 → ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
        (tripleBoxAnchorFactor (fun k h y => V.cubicAntisymmetricPair i j h y (k + shift)) a)) := by
  obtain ⟨A, _, hslice⟩ := NativeMultidegreeNilcharacter.exists_cubic_kernel_coordinate_slice
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let R := Q + (Q + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((R + Polynomial.C B) ^ B + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p V i j shift a
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let K := fun k h y => V.cubicAntisymmetricPair i j h y (k + shift)
  let q := (p + A) ^ A
  let r := q + (q + B) ^ B
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hqr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hbr : (q + B) ^ B ≤ r := le_add_of_nonneg_left hq
  obtain ⟨E₀⟩ := hslice V i j 0 (a 0) shift
  obtain ⟨E₁⟩ := hslice V i j 1 (a 1) shift
  obtain ⟨E₂⟩ := hslice V i j 2 (a 2) shift
  have E₀' : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (a 0) (z 1) (z 2)) := by simpa [K] using E₀
  have E₁' : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (z 0) (a 1) (z 2)) := by simpa [K] using E₁
  have E₂' : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (z 0) (z 1) (a 2)) := by simpa [K] using E₂
  have E₀₁ : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (a 0) (a 1) (z 2)) := by simpa using E₀'.fixCoordinate 1 (a 1)
  have E₀₂ : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (a 0) (z 1) (a 2)) := by simpa using E₀'.fixCoordinate 2 (a 2)
  have E₁₂ : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun z => K (z 0) (a 1) (a 2)) := by simpa using E₁'.fixCoordinate 2 (a 2)
  have E₀₁₂ : NativeIntegerExpansion (fun _ : Fin 3 => 1) 2 q
      (fun _ => K (a 0) (a 1) (a 2)) := by simpa using E₀₁.fixCoordinate 2 (a 2)
  obtain ⟨F₁⟩ := hmul hq E₀'.conjugate E₁'.conjugate
  obtain ⟨F₂⟩ := hmul hq E₀₁ E₂'.conjugate
  obtain ⟨F₃⟩ := hmul hq E₀₂ E₁₂
  obtain ⟨G₁⟩ := hmul hr (F₁.mono hbr) (F₂.mono hbr)
  obtain ⟨G₂⟩ := hmul hr (F₃.mono hbr) (E₀₁₂.conjugate.mono hqr)
  obtain ⟨H⟩ := hmul (by positivity : 0 ≤ (r + B) ^ B) G₁ G₂
  have hcost : ((r + B) ^ B + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨H.mono hcost⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedTrimmedVectorSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

noncomputable def allocatedPhysicalRootBudget : ℝ :=
  (∑ k, |(c k : ℝ)|) + Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ)

theorem allocatedPhysicalRootBudget_nonneg : 0 ≤ allocatedPhysicalRootBudget B U basis S c := by
  unfold allocatedPhysicalRootBudget
  positivity

noncomputable def allocatedPhysicalEntryBudget : ℝ :=
  1 + allocatedPhysicalRootBudget B U basis S c + (S.value : ℝ)

theorem allocatedPhysicalEntryBudget_one_le : 1 ≤ allocatedPhysicalEntryBudget B U basis S c := by
  have h := allocatedPhysicalRootBudget_nonneg B U basis S c
  unfold allocatedPhysicalEntryBudget
  linarith [Nat.cast_nonneg (α := ℝ) S.value]

omit [Fintype α] in
theorem allocatedPhysicalCube_directions_bound (i : α) (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeDirections B U basis S x y i k : ℝ)| ≤ S.value := by
  cases k with
  | inl g =>
    have hx := Finset.mem_Ico.mp (x g (some i)).property
    change |((x g (some i) : ℤ) : ℝ)| ≤ S.value
    exact_mod_cast abs_le.mpr ⟨hx.1, hx.2.le⟩
  | inr j =>
    have hy := Finset.mem_Ico.mp (y j (some i)).property
    have hbound : |(y j (some i) : ℤ)| ≤ allocatedPrincipalSides B U basis S j :=
      abs_le.mpr ⟨hy.1, hy.2.le⟩
    change |((y j (some i) : ℤ) : ℝ)| ≤ S.value
    exact (by exact_mod_cast hbound : |((y j (some i) : ℤ) : ℝ)| ≤
      allocatedPrincipalSides B U basis S j).trans
        (Nat.cast_le.mpr (allocatedPrincipalSides_le_scale B U basis S j))

omit [Fintype α] in
theorem allocatedPhysicalCube_root_bound (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeRoot B U basis S c x y k : ℝ)| ≤ |(c k : ℝ)| + S.value := by
  have hv : |((Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) k : ℤ) : ℝ)| ≤ S.value := by
    cases k with
    | inl g =>
      have hx := Finset.mem_Ico.mp (x g none).property
      change |((x g none : ℤ) : ℝ)| ≤ S.value
      exact_mod_cast abs_le.mpr ⟨hx.1, hx.2.le⟩
    | inr j =>
      have hy := Finset.mem_Ico.mp (y j none).property
      have hbound : |(y j none : ℤ)| ≤ allocatedPrincipalSides B U basis S j :=
        abs_le.mpr ⟨hy.1, hy.2.le⟩
      exact (by exact_mod_cast hbound : |((y j none : ℤ) : ℝ)| ≤
        allocatedPrincipalSides B U basis S j).trans
          (Nat.cast_le.mpr (allocatedPrincipalSides_le_scale B U basis S j))
  unfold allocatedPhysicalCubeRoot
  push_cast
  exact (abs_add_le _ _).trans (add_le_add le_rfl hv)

omit [Fintype α] in
theorem allocatedPhysicalCube_root_sum :
    (∑ k, |(allocatedPhysicalCubeRoot B U basis S c x y k : ℝ)|) ≤
      allocatedPhysicalRootBudget B U basis S c := by
  calc
    _ ≤ ∑ k, (|(c k : ℝ)| + (S.value : ℝ)) :=
      Finset.sum_le_sum (fun k _ => allocatedPhysicalCube_root_bound B U basis S c x y k)
    _ = _ := by simp [allocatedPhysicalRootBudget, Finset.sum_add_distrib]

omit [Fintype α] in
theorem allocatedPhysicalCube_root_budget (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeRoot B U basis S c x y k : ℝ)| ≤
      allocatedPhysicalRootBudget B U basis S c :=
  (Finset.single_le_sum (fun j _ => abs_nonneg (allocatedPhysicalCubeRoot B U basis S c x y j : ℝ))
    (Finset.mem_univ k)).trans (allocatedPhysicalCube_root_sum B U basis S c x y)

omit [Fintype α] in
theorem allocatedPhysicalCube_root_entry_bound (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeRoot B U basis S c x y k : ℝ)| ≤ allocatedPhysicalEntryBudget B U basis S c := by
  apply (allocatedPhysicalCube_root_budget B U basis S c x y k).trans
  unfold allocatedPhysicalEntryBudget
  linarith [Nat.cast_nonneg (α := ℝ) S.value]

omit [Fintype α] in
theorem allocatedPhysicalCube_direction_entry_bound (i : α) (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeDirections B U basis S x y i k : ℝ)| ≤ allocatedPhysicalEntryBudget B U basis S c := by
  apply (allocatedPhysicalCube_directions_bound B U basis S x y i k).trans
  have h := allocatedPhysicalRootBudget_nonneg B U basis S c
  unfold allocatedPhysicalEntryBudget
  linarith

omit [Fintype α] in
theorem allocatedPhysicalCube_kernel_range :
    (scalarCubeDifferenceMatrix x).mulVecLin.range ≤
      (allocatedPhysicalCubeDirections B U basis S x y).mulVecLin.range := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro v ⟨g, rfl⟩
  exact ⟨Sum.inl g, rfl⟩

theorem allocatedPhysicalCube_period {M : ℕ}
    (hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M) :
    HasBoundedScalarPeriod (allocatedPhysicalCubeDirections B U basis S x y).mulVecLin.range M := by
  obtain ⟨q, hq, hqM, hqrange⟩ := hperiod
  exact ⟨q, hq, hqM, hqrange.trans (allocatedPhysicalCube_kernel_range B U basis S x y)⟩

variable [DecidableEq α] [DecidableEq G]

theorem allocatedPhysicalCube_minor (selection : α ↪ G) :
    (Matrix.of (fun i j =>
      (allocatedPhysicalCubeDirections B U basis S x y i
        ((selection.trans Function.Embedding.inl) j) : ℝ) / (S.value : ℝ))).det =
      normalizedScalarCubeMinor selection x := by
  change (normalizedScalarCubePivot selection x).det = _
  exact normalizedScalarCubePivot_det selection x

theorem allocatedPhysicalCube_good_kernel (selection : α ↪ G) {κ : ℝ} {M : ℕ}
    (hx : GoodScalarKernelTuple selection κ M x) :
    κ ≤ |(Matrix.of (fun i j =>
      (allocatedPhysicalCubeDirections B U basis S x y i
        ((selection.trans Function.Embedding.inl) j) : ℝ) / (S.value : ℝ))).det| ∧
      HasBoundedScalarPeriod (allocatedPhysicalCubeDirections B U basis S x y).mulVecLin.range M := by
  rw [allocatedPhysicalCube_minor]
  exact ⟨hx.1.le, allocatedPhysicalCube_period B U basis S x y hx.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators NNReal

theorem anisotropicSpatialError_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (N : Type*) [Fintype N] (B : ℕ) {κ C ρ ξ : ℝ}
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hξ : 0 ≤ ξ) :
    0 ≤ anisotropicSpatialError s N B κ C ρ ξ := by
  unfold anisotropicSpatialError normalizedFiberErrorConstant integerFiberErrorConstant
    anisotropicSpatialDetAllowance physicalSpatialInverseBound spatialKernelErrorConstant
  positivity

theorem canonicalVectorSpatialSiteApprox_error {D I J N : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N]
    (s : I ↪ J) (root : J → ℤ) (M : Matrix I J ℤ)
    (hpivot : (selectedSpatialPivot root M s).det ≠ 0)
    (C : D → Matrix (Unit ⊕ I) N ℤ) (H T : D → ℝ)
    {W L κ E b r : ℝ} (hH : ∀ d, 0 < H d) (hT : ∀ d, 0 < T d)
    (hW : 0 ≤ W) (hL : 0 < L) (hL1 : 1 ≤ L) (hκ : 0 < κ)
    (hscale : ∀ d, H d = (1 + W) * T d)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) (hM : ∀ i j, |(M i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (M i (s j) : ℝ) / L)).det|)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root M s) (selectedSpatialFreeColumns root M s))
    (mass : D → ((Unit ⊕ I) → ℤ) → ℝ) (hE : 0 ≤ E) (hb : 0 < b) (hr : 0 < r)
    (hmass : ∀ d v, |mass d v -
      maskedIntegerImageDensity (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d))
        (physicalSpatialOutputScale I (H d) (T d) L)
        (anisotropicSpatialKernelDensity s root M hpivot (H d) (T d) L (hH d) (hT d) hL) v| ≤ E)
    (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ b) :
    let G := (m : ℝ) ^ Fintype.card (Unit ⊕ I)
    let f := canonicalSpatialSiteDensity s root M hpivot W L hW hL
    ‖((∏ d, mass d (v d) : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (liftResidueMatrix (integerResidueMatrix (C d) m)))
        m f (H d) b r (v d)‖ ≤
      Fintype.card D * (E + 4 * G * (anisotropicSpatialDensityLip s κ * (1 + W)) * r) *
        (1 + G * anisotropicSpatialDensityCap s κ + E) ^ Fintype.card D := by
  intro G f
  have hpfull (d : D) : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d)) := by
    rw [pivotFullImage_split]
    exact hp.trans le_sup_left
  have hi (d : D) :
      ((pivotFullImage (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d))).toAddSubgroup.index : ℝ) ≤ G := by
    dsimp only [G]
    exact_mod_cast residueLatticeImage_index_le _ m (hpfull d)
  have hreg := canonicalSpatialSiteDensity_bounds s root M hpivot hW hL hL1 hκ hroot hM hminor
  have he (d : D) (w : (Unit ⊕ I) → ℤ) : |mass d w -
      maskedIntegerImageDensity (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d)) (fun _ => H d) f w| ≤ E := by
    have h := hmass d w
    rw [anisotropicSpatial_mask_canonical s root M hpivot _ (hH d) (hT d) hW hL (hscale d)] at h
    exact h
  have h := vectorSpatialSiteApprox_error _ _ m hpfull (fun _ => f) (fun _ => hreg.2)
    H mass (by positivity) (anisotropicSpatialDensityCap_nonneg s hκ.le) hE hb hr hi
    (fun _ => hreg.1) he v hv
  have hid (d : D) := congrFun (spatialSiteApprox_eq_residue (selectedSpatialPivot root M s)
    (selectedSpatialFreeColumns root M s) (C d) m hp f (H d) b r) (v d)
  simpa only [hid, NNReal.coe_mul,
    Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg s hκ.le),
    Real.coe_toNNReal _ (by linarith : 0 ≤ 1 + W)] using h

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

omit [Fintype α] in
theorem allocatedPhysicalCube_direction_sum (i : α) :
    (∑ k, |(allocatedPhysicalCubeDirections B U basis S x y i k : ℝ)|) ≤
      allocatedPhysicalRootBudget B U basis S c := by
  calc
    _ ≤ ∑ _k : LayerSamplerVariables G I n B, (S.value : ℝ) :=
      Finset.sum_le_sum (fun k _ => allocatedPhysicalCube_directions_bound B U basis S x y i k)
    _ = Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ) := by simp
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => abs_nonneg (c k : ℝ)))

theorem allocatedTrimmedSpatial_window_bound {X : Type*} [Fintype X]
    (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (v : X → (Unit ⊕ α) → ℤ)
    (hv : v ∈ centeredPhysicalCubeWindow (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (residueProfileWidth q (trimmedSpatialWidths (K := LayerSamplerVariables G I n B) W τ N))) :
    ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / trimmedSpatialRootScale τ N q d| ≤ 3 := by
  apply centeredPhysicalCubeWindow_star_bound _ _ _ _ (fun d => trimmedSpatialSlopeScale W τ N q d)
    hW (fun d => (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1)
    (fun d => (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2.le)
    (fun d => trimmedSpatial_scale_ratio hW N q d)
    (fun d => trimmedSpatial_residue_scale W τ N q d)
    ((allocatedPhysicalCube_root_sum B U basis S c x y).trans hbudget)
    (fun i => (allocatedPhysicalCube_direction_sum B U basis S c x y i).trans hbudget) v hv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

theorem allocatedParameterSite_bound (t : integerBox sides) (k : LayerSamplerVariables G I n B) :
    |(t.val k : ℝ)| ≤ S.value := by
  have ht := (mem_integerBox sides t.val).mp t.property k
  have hk : sides k ≤ S.value := by
    cases k with
    | inl g => exact le_rfl
    | inr j => exact allocatedPrincipalSides_le_scale B U b S j
  have hk' : (sides k : ℤ) ≤ (S.value : ℤ) := by exact_mod_cast hk
  have ht' : |t.val k| ≤ (S.value : ℤ) := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.le.trans hk'
  exact_mod_cast ht'

theorem allocatedParameterSite_sum_bound (t : integerBox sides) :
    (∑ k, |(t.val k : ℝ)|) ≤ allocatedPhysicalRootBudget B U b S (fun _ => 0) := by
  calc
    _ ≤ ∑ _k : LayerSamplerVariables G I n B, (S.value : ℝ) :=
      Finset.sum_le_sum (fun k _ => allocatedParameterSite_bound B U b S t k)
    _ = _ := by simp [allocatedPhysicalRootBudget]

theorem allocatedParameterBox_nonempty : (integerBox sides).Nonempty := by
  have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
    cases k with
    | inl g => exact S.positive
    | inr j => exact allocatedPrincipalSides_pos B U b S j
  let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
  exact integerBox_nonempty sides

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

noncomputable def allocatedPrimitiveRootRatio (p : ℝ) : ℝ≥0 := Real.toNNReal (p + 1)

theorem allocatedPrimitiveRootRatio_bounds {p : ℝ} (hp : 0 ≤ p) :
    (allocatedPrimitiveRootRatio p : ℝ) = p + 1 ∧
      1 ≤ allocatedPrimitiveRootRatio p ∧
      (allocatedPrimitiveRootRatio p : ℝ) ≤ Real.exp (p + 1) := by
  have heq : (allocatedPrimitiveRootRatio p : ℝ) = p + 1 :=
    Real.coe_toNNReal _ (by linarith)
  refine ⟨heq, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ allocatedPrimitiveRootRatio p by rw [heq]; linarith)
  · rw [heq]
    linarith [Real.add_one_le_exp (p + 1)]

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedPhysicalRootBudget_zero :
    allocatedPhysicalRootBudget B U b S (fun _ => 0) =
      Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ) := by
  simp only [allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero, zero_add]

theorem allocatedPhysicalRootBudget_zero_ratio {p : ℝ} (hp : 0 ≤ p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p) :
    (1 + allocatedPhysicalRootBudget B U b S (fun _ => 0)) / (S.value : ℝ) ≤
      allocatedPrimitiveRootRatio p := by
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  rw [allocatedPhysicalRootBudget_zero, (allocatedPrimitiveRootRatio_bounds hp).1,
    add_div, mul_div_cancel_right₀ _ hS.ne']
  have hinv : 1 / (S.value : ℝ) ≤ 1 := (div_le_one hS).mpr hS1
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

theorem allocatedTrimmedSpatial_kernel_error (selection : α ↪ G) {M : ℕ}
    {X : Type*} (N q : X → ℕ) (d : X) (hN : ∀ a, 0 < N a) (hq : ∀ a, 0 < q a)
    {W τ κ C₀ ρ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hprincipalRoot : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * (1 + W))
    (hprincipalDir : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * S.value)
    (hsize : 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ) :
    let H := trimmedSpatialRootScale τ N q d
    let T := trimmedSpatialSlopeScale W τ N q d
    let hs := trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)
    let hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    ∀ v, |(∏ i, physicalSpatialOutputScale α H T S.value i) *
        (smoothMatrixImagePMF (physicalCubeCoefficient root dirs)
          (fun k => residueProfileWidth q (trimmedSpatialWidths (K := vars) W τ N) (k, d))
          (fun k => residueProfileWidth_pos q _ hq hV (k, d)) v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection) cols)
        (physicalSpatialOutputScale α H T S.value)
        (anisotropicSpatialKernelDensity selection ker (scalarCubeDifferenceMatrix x) hp H T S.value
          hs.1 hs.2 (Nat.cast_pos.mpr S.positive)) v| ≤
      anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ := by
  intro H T hs hV hp
  have hr (g : G) : |(ker g : ℝ)| * T ≤ H :=
    trimmedSpatial_root_control hW hτ N q d (hN d) (hq d) root
      ((allocatedPhysicalCube_root_sum B U basis S c x y).trans hbudget) (.inl g)
  have hrC (g : G) : |(ker g : ℝ)| ≤ C₀ :=
    ((allocatedPhysicalCube_root_budget B U basis S c x y (.inl g)).trans hbudget).trans hWC
  have hwidth : ∀ i j,
      ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) * T ≤
        ξ * physicalSpatialOutputScale α H T S.value i := by
    rintro (i | i) j
    · change _ ≤ ξ * H
      have he : H = (1 + W) * T := trimmedSpatial_scale_ratio hW N q d
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_right (hprincipalRoot j) hs.2.le]
    · change _ ≤ ξ * ((S.value : ℝ) * T)
      nlinarith [mul_le_mul_of_nonneg_right (hprincipalDir j) hs.2.le]
  have hscales := trimmedSpatial_scale_lower hW hρ.le N q d (hq d) hsize
  have h := allocatedPhysicalCube_anisotropic_error B U basis S c x y selection hs.1 hs.2 hκ hρ
    hx hC₀ hLC hr hrC hξ0 hξ1 hwidth hscales.1 hscales.2 hmesh
  simpa only [H, T, ← trimmedSpatial_residue_scale (K := vars) W τ N q d] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

theorem allocatedTrimmedSpatial_vector_site_error (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ b r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hprincipalRoot : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * (1 + W))
    (hprincipalDir : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * S.value)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (hb : 0 < b) (hr : 0 < r) (v : X → (Unit ⊕ α) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / trimmedSpatialRootScale τ N q d| ≤ b) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := trimmedSpatialWidths (K := vars) W τ N
    let hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let E := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    ‖(((∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i) *
        (((smoothProductPMF Q hQ).map (fun z d => physicalCubeCoefficient root dirs *ᵥ
          (fun k => z (k, d)))) v).toReal : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix cols modulus))) modulus f (H d) b r (v d)‖ ≤
      Fintype.card X * (E + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
        (1 + G₀ * anisotropicSpatialDensityCap selection κ + E) ^ Fintype.card X := by
  classical
  intro H T V hV Q hQ hpivot f E G₀
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h : |(ker g : ℝ)| ≤ W :=
      (allocatedPhysicalCube_root_budget B U basis S c x y (.inl g)).trans hbudget
    linarith
  have hD (i : α) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U basis S x y i (.inl g)
  have hminor : κ ≤ |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) /
      (S.value : ℝ))).det| := by
    change κ ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hE : 0 ≤ E := anisotropicSpatialError_nonneg selection _ M hκ.le
    (zero_le_one.trans hC₀) hρ.le hξ0
  have hpoint (d) := allocatedTrimmedSpatial_kernel_error B U basis S c x y selection N q d hN hq
    hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ0 hξ1 hprincipalRoot hprincipalDir (hsize d) hmesh
  rw [smoothProductPMF_matrix_image_scaled]
  exact canonicalVectorSpatialSiteApprox_error selection ker (scalarCubeDifferenceMatrix x) hpivot
    (fun _ => cols) H T hH hT hW (Nat.cast_pos.mpr S.positive)
    (by exact_mod_cast S.positive) hκ (fun d => trimmedSpatial_scale_ratio hW N q d)
    hroot hD hminor modulus hperiod _ hE hb hr hpoint v hv

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueInterpolationMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

noncomputable def principalSupportedCoordinateWeights (t : PrincipalTupleIndex B h) :
    FiniteProbabilityWeights (IntegerScalarCubeBox α (L t)) :=
  (integerScalarCubeWeights α (L t) (hL t)).condition
    (Finset.univ.filter (fun z => (fun i => ((z i : ℤ) : ZMod q)) = r t))
    (FiniteProbabilityWeights.coordinate_fiber_mass_pos
      (fun t => integerScalarCubeWeights α (L t) (hL t))
      (fun t (z : IntegerScalarCubeBox α (L t)) i => ((z i : ℤ) : ZMod q)) r hcell t)

local notation "coord" => principalSupportedCoordinateWeights B h L hL q r hcell
local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B h L hL)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

theorem principalSupportedResidueWeights_eq_pi :
    (conditioned) = FiniteProbabilityWeights.pi (coord) :=
  FiniteProbabilityWeights.pi_condition_positive_fiber
    (fun t => integerScalarCubeWeights α (L t) (hL t))
    (fun t (z : IntegerScalarCubeBox α (L t)) i => ((z i : ℤ) : ZMod q)) r hcell

theorem principalSupportedResiduePMF_eq_product :
    (conditioned).toPMF = dependentProductPMF (fun t => ((coord) t).toPMF) := by
  exact (congrArg (fun p : FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) => p.toPMF)
    (principalSupportedResidueWeights_eq_pi B h L hL q r hcell)).trans
      (FiniteProbabilityWeights.toPMF_pi (coord))

noncomputable def principalSupportedAxisTuplePMF (a : D) :
    PMF (∀ b : B a, ∀ v : Fin (h a), IntegerScalarCubeBox α (L ⟨a, b, v⟩)) :=
  dependentProductPMF (fun b => dependentProductPMF (fun v => ((coord) ⟨a, b, v⟩).toPMF))

theorem principalSupportedResidue_full_axis_law :
    (conditioned).toPMF.map (fun y (a : D) (b : B a) (v : Fin (h a)) => y ⟨a, b, v⟩) =
      dependentProductPMF (principalSupportedAxisTuplePMF B h L hL q r hcell) := by
  have hp := congrArg (fun p : PMF (PrincipalIntegerTuples B h α L) =>
    p.map (fun y (a : D) (b : B a) (v : Fin (h a)) => y ⟨a, b, v⟩))
    (principalSupportedResiduePMF_eq_product B h L hL q r hcell)
  exact hp.trans (dependentProductPMF_sigma_curry
    (fun a b v => ((coord) ⟨a, b, v⟩).toPMF))

theorem principalSupportedResidue_selected_axis_law {A : Type*} [Fintype A]
    (e : A → D) (he : Function.Injective e) :
    (conditioned).toPMF.map (fun y (a : A) (b : B (e a)) (v : Fin (h (e a))) => y ⟨e a, b, v⟩) =
      dependentProductPMF (fun a => principalSupportedAxisTuplePMF B h L hL q r hcell (e a)) := by
  have hp := congrArg (fun p : PMF (∀ a : D, ∀ b : B a, ∀ v : Fin (h a),
      IntegerScalarCubeBox α (L ⟨a, b, v⟩)) => p.map (fun y a => y (e a)))
    (principalSupportedResidue_full_axis_law B h L hL q r hcell)
  rw [PMF.map_comp] at hp
  exact hp.trans (dependentProductPMF_marginal
    (principalSupportedAxisTuplePMF B h L hL q r hcell) e he)

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem scalarCubeResidue_fiber_eq {α : Type*} [Fintype α] [DecidableEq α]
    (L q : ℕ) (r : Option α → ZMod q) :
    Finset.univ.filter (fun x : IntegerScalarCubeBox α L =>
      (fun i => ((x i : ℤ) : ZMod q)) = r) =
        scalarCubeResidueSet α L (fun _ => q) r := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_scalarCubeResidueSet, funext_iff]

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem principalSupportedResidue_marginal {V : Type*} [Fintype V]
    (e : V → PrincipalTupleIndex B h) (he : Function.Injective e)
    (hsize : ∀ v, (Fintype.card α + 1) * q ≤ L (e v)) :
    ((principalTupleWeights (α := α) B h L hL).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
        (fun y v => y (e v)) =
      dependentProductPMF (fun v =>
        (normalizedUniformCubeSource α (L (e v)) q (hL (e v)) (fun _ => q) (r (e v))
          (fun _ => hq) (fun _ => le_rfl) (hsize v)).source.toPMF) := by
  have hpositive : 0 < (FiniteProbabilityWeights.pi
      (fun t => integerScalarCubeWeights α (L t) (hL t))).mass
        (Finset.univ.filter (fun y => (fun t i => ((y t i : ℤ) : ZMod q)) = r)) := hcell
  have hp := FiniteProbabilityWeights.pi_condition_positive_fiber_marginal
    (fun t => integerScalarCubeWeights α (L t) (hL t))
    (fun t (x : IntegerScalarCubeBox α (L t)) i => ((x i : ℤ) : ZMod q)) r hpositive e he
  refine hp.trans ?_
  apply congrArg (fun p : ∀ v, PMF (IntegerScalarCubeBox α (L (e v))) => dependentProductPMF p)
  funext v
  rw [normalizedUniformCubeSource_toPMF]
  simp only [scalarCubeResidueWeights]
  congr 2
  exact scalarCubeResidue_fiber_eq (L (e v)) q (r (e v))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (a : D) (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ L ⟨a, b, v⟩)

noncomputable def principalSupportedAxisSources (b : B a) (v : Fin (h a)) :
    NormalizedScalarCubeSource α :=
  normalizedUniformCubeSource α (L ⟨a, b, v⟩) q (hL ⟨a, b, v⟩) (fun _ => q) (r ⟨a, b, v⟩)
    (fun _ => hq) (fun _ => le_rfl) (hsize b v)

local notation "sources" => principalSupportedAxisSources B h L hL q hq r a hsize

omit [Fintype D] [DecidableEq D] [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] in
theorem principalSupportedAxisSources_primitive (b : B a) (v : Fin (h a)) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget ((sources) b v) A (scalarCubePrimitiveEnvelope α A 1 0 q) :=
  normalizedUniformCubeSource_primitive α (L ⟨a, b, v⟩) q (hL ⟨a, b, v⟩) (fun _ => q)
    (r ⟨a, b, v⟩) (fun _ => hq) (fun _ => le_rfl) (hsize b v) A

variable (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem principalSupportedResidue_axis_marginal :
    ((principalTupleWeights (α := α) B h L hL).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
        (fun y (b : B a) (v : Fin (h a)) => y ⟨a, b, v⟩) =
      dependentProductPMF (fun b => dependentProductPMF (fun v => ((sources) b v).source.toPMF)) := by
  have hp := principalSupportedResidue_marginal B h L hL q hq r hcell
    (fun t : B a × Fin (h a) => ⟨a, t⟩)
    (by intro x y hxy; simpa using hxy) (fun t => hsize t.1 t.2)
  have ht := congrArg (fun p => p.map (fun x b v => x (b, v))) hp
  rw [PMF.map_comp] at ht
  exact ht.trans (dependentProductPMF_curry
    (fun b v => ((sources) b v).source.toPMF))

theorem principalSupportedResidue_axis_integer_law :
    ((principalTupleWeights (α := α) B h L hL).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
        (fun y (b : B a) (v : Fin (h a)) i => (y ⟨a, b, v⟩ i : ℤ)) =
      dependentProductPMF (fun b => (dependentProductPMF
        (fun v => ((sources) b v).source.toPMF)).map (fun y v i => (y v i : ℤ))) := by
  have hp := congrArg (fun p => p.map (fun x b v i => (x b v i : ℤ)))
    (principalSupportedResidue_axis_marginal B h L hL q hq r a hsize hcell)
  rw [PMF.map_comp] at hp
  exact hp.trans (dependentProductPMF_map
    (fun b => dependentProductPMF (fun v => ((sources) b v).source.toPMF))
    (fun _ y v i => (y v i : ℤ)))

theorem principalSupportedResidue_axis_jet_sum_law
    (c : B a → NormalizedScalarCubeSource Empty)
    (rows : Finset (Finset α)) (offset : B a → ℤ) (shift : rows → ℤ) :
    (weightedModerateIntegerProductSource c (sources)).toPMF.map
      (weightedModerateIntegerJetSum c (sources) rows offset shift) =
      (dependentProductPMF (fun b => (c b).source.toPMF.map (fun z => (z none : ℤ)))).bind
        (fun coeff => ((principalTupleWeights (α := α) B h L hL).condition
          (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
            (fun y => shift + ∑ b, fun t : rows => (offset b + coeff b) *
              integerBooleanBlockJet (fun v i => (y ⟨a, b, v⟩ i : ℤ)) t)) := by
  refine (weightedModerateProductSource_jet_sum_law c (sources) rows offset shift).trans ?_
  have hp := congrArg (fun p : PMF (B a → Fin (h a) → Option α → ℤ) =>
    (dependentProductPMF (fun b => (c b).source.toPMF.map (fun z => (z none : ℤ)))).bind
      (fun coeff => p.map (fun y => shift + ∑ b, fun t : rows =>
        (offset b + coeff b) * integerBooleanBlockJet (y b) t)))
    (principalSupportedResidue_axis_integer_law B h L hL q hq r a hsize hcell).symm
  simpa only [PMF.map_comp, Function.comp_def] using hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

noncomputable def principalSupportedAxisWeights (P : D → Prop) [DecidablePred P] :
    FiniteProbabilityWeights (PrincipalAxisTuples (α := α) P L) :=
  FiniteProbabilityWeights.pi
    (fun j : PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val) =>
      principalSupportedCoordinateWeights B h L hL q r hcell ⟨j.1.val, j.2⟩)

local notation "conditioned" => FiniteProbabilityWeights.condition (principalTupleWeights (α := α) B h L hL)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell
local notation "axisWeights" => principalSupportedAxisWeights B h L hL q r hcell

theorem principalSupportedResidueWeights_partition_weight
    (P : D → Prop) [DecidablePred P] (y : PrincipalIntegerTuples B h α L) :
    (conditioned).weight y =
      (axisWeights P).weight (principalAxisRestrict P y) *
      (axisWeights (fun d => ¬P d)).weight (principalAxisRestrict (fun d => ¬P d) y) := by
  rw [principalSupportedResidueWeights_eq_pi B h L hL q r hcell]
  exact principalCoordinateWeights_partition_weight P L
    (principalSupportedCoordinateWeights B h L hL q r hcell) y

theorem principalSupportedResidueWeights_partition
    (P : D → Prop) [DecidablePred P] (f : PrincipalIntegerTuples B h α L → ℂ) :
    (conditioned).complexMean f =
      (axisWeights P).complexMean (fun u =>
        (axisWeights (fun d => ¬P d)).complexMean (fun v => f (principalAxisJoin P u v))) := by
  rw [principalSupportedResidueWeights_eq_pi B h L hL q r hcell]
  exact principalCoordinateWeights_partition P L
    (principalSupportedCoordinateWeights B h L hL q r hcell) f

theorem principalSupportedResidueWeights_partition_mul
    (P : D → Prop) [DecidablePred P]
    (φ : PrincipalAxisTuples (α := α) P L → ℂ)
    (ψ : PrincipalAxisTuples (α := α) (fun d => ¬P d) L → ℂ) :
    (conditioned).complexMean (fun y =>
      φ (principalAxisRestrict P y) * ψ (principalAxisRestrict (fun d => ¬P d) y)) =
      (axisWeights P).complexMean φ * (axisWeights (fun d => ¬P d)).complexMean ψ := by
  rw [principalSupportedResidueWeights_partition B h L hL q r hcell P]
  simp only [principalAxisRestrict_join_left, principalAxisRestrict_join_right,
    FiniteProbabilityWeights.complexMean_mul_left]
  simp only [FiniteProbabilityWeights.complexMean, Finset.sum_mul, mul_assoc]

theorem principalSupportedAxisWeights_eq_residueWeights
    (P : D → Prop) [DecidablePred P] (hq : 0 < q)
    (hsize : ∀ j : PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val),
      (Fintype.card α + 1) * q ≤ principalAxisLength P L j) :
    axisWeights P =
      principalResidueWeights (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (fun j => hL ⟨j.1.val, j.2⟩) q hq
        (fun j => r ⟨j.1.val, j.2⟩) hsize := by
  unfold principalSupportedAxisWeights principalResidueWeights
  congr 1
  funext j
  simp only [principalSupportedCoordinateWeights, scalarCubeResidueWeights,
    principalAxisLength]
  congr 1
  exact scalarCubeResidue_fiber_eq (L ⟨j.1.val, j.2⟩) q (r ⟨j.1.val, j.2⟩)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "sides_pos" => allocatedPrincipalSides_pos B U basis S

noncomputable def allocatedActiveResidueSources
    (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) : NormalizedScalarCubeSource α :=
  principalSupportedAxisSources B (layerSamplerDegree I n) (sides) (sides_pos)
    q hq r ⟨j, Sum.inr i⟩
    (fun b v => by
      simpa only [allocatedPrincipalSides_active B U basis S j i hactive b v] using hsize) b v

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedActiveResidueSources_length (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    ((sources) b v).length = S.value :=
  allocatedPrincipalSides_active B U basis S j i hactive b v

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedActiveResidueSources_primitive
    (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget ((sources) b v) A (scalarCubePrimitiveEnvelope α A 1 0 q) :=
  principalSupportedAxisSources_primitive B (layerSamplerDegree I n) (sides) (sides_pos)
    q hq r ⟨j, Sum.inr i⟩ _ b v A

variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem allocatedActiveResidueSources_jet_sum_law
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    (weightedModerateIntegerProductSource
      (fun _ : B ⟨j, Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
      (sources)).toPMF.map
        (weightedModerateIntegerJetSum
          (fun _ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
          (sources) rows (fun _ => 0) shift) =
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
        (fun coeff => ((principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (sides) (sides_pos)).condition
            (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
              (fun y => shift + ∑ b, fun t : rows => coeff b *
                integerBooleanBlockJet (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t)) := by
  have hp := principalSupportedResidue_axis_jet_sum_law B (layerSamplerDegree I n)
    (sides) (sides_pos) q hq r ⟨j, Sum.inr i⟩
    (fun b v => by
      simpa only [allocatedPrincipalSides_active B U basis S j i hactive b v] using hsize)
    hcell (fun _ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
    rows (fun _ => 0) shift
  have hc : (dependentProductPMF (fun _ : B ⟨j, Sum.inr i⟩ =>
      (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).source.toPMF.map
        (fun z => (z none : ℤ)))) =
      dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)) :=
    congrArg (fun p : B ⟨j, Sum.inr i⟩ → PMF ℤ => dependentProductPMF p)
      (funext (fun b => allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b))
  rw [hc] at hp
  simp only [zero_add] at hp
  convert hp using 6 <;> rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize

theorem allocatedActiveResidueSources_coeff_jet_law
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    (weightedModerateIntegerProductSource
      (fun _ : B ⟨j, Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
      sources).toPMF.map
        (fun x => (fun b => ((x b).1 none : ℤ),
          weightedModerateIntegerJetSum
            (fun _ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
            sources rows (fun _ => 0) shift x)) =
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
        (fun coeff => ((principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).condition
            (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
              (fun y => (coeff, shift + ∑ b, fun t : rows => coeff b *
                integerBooleanBlockJet (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t))) := by
  let c := fun _ : B ⟨j, Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
  have hp := congrArg
    (fun p : PMF (B ⟨j, Sum.inr i⟩ → ℤ × (Fin (j.val + 1) → Option α → ℤ)) =>
      p.map (fun z => (fun b => (z b).1,
        shift + ∑ b, fun t : rows => (z b).1 * integerBooleanBlockJet (z b).2 t)))
    (weightedModerateProductSource_pair_law c sources)
  rw [PMF.map_comp, PMF.map_bind] at hp
  have hc : (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
      (c b).source.toPMF.map (fun z => (z none : ℤ)))) =
      dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)) :=
    congrArg (fun p : B ⟨j, Sum.inr i⟩ → PMF ℤ => dependentProductPMF p)
      (funext (fun b => allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b))
  rw [hc] at hp
  have ht := principalSupportedResidue_axis_integer_law B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    q hq r ⟨j, Sum.inr i⟩
    (fun b v => by simpa only [allocatedPrincipalSides_active B U basis S j i hactive b v] using hsize)
    hcell
  have htarget := congrArg
    (fun p : PMF (B ⟨j, Sum.inr i⟩ → Fin (j.val + 1) → Option α → ℤ) =>
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
        (fun coeff => p.map (fun y => (coeff,
          shift + ∑ b, fun t : rows => coeff b * integerBooleanBlockJet (y b) t)))) ht.symm
  simp only [PMF.map_comp, Function.comp_def] at hp
  dsimp only [layerSamplerDegree] at hp htarget ⊢
  have hfinal := hp.trans htarget
  simp only [PMF.map_comp, Function.comp_def] at hfinal
  convert hfinal using 2
  · funext x
    congr 1
    funext t
    simp only [weightedModerateIntegerJetSum, Pi.add_apply, Finset.sum_apply,
      weightedModerateIntegerBlock, zero_add]
  · rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

noncomputable def allocatedSupportedResidueJetPMF
    (rows : Finset (Finset α)) (shift : rows → ℤ) : PMF (rows → ℤ) :=
  (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
    (fun coeff => (conditioned).toPMF.map (fun y =>
      shift + ∑ b, fun t : rows => coeff b *
        integerBooleanBlockJet (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t))

theorem allocatedSupportedResidueJetPMF_source
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    (weightedModerateIntegerProductSource
      (fun _ : B ⟨j, Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
      (allocatedActiveResidueSources B U basis S j i hactive q hq r hsize)).toPMF.map
        (weightedModerateIntegerJetSum
          (fun _ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
          (allocatedActiveResidueSources B U basis S j i hactive q hq r hsize)
          rows (fun _ => 0) shift) =
      allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift :=
  allocatedActiveResidueSources_jet_sum_law B U basis S j i hactive q hq r hsize hcell
    hR hσ rows shift

theorem allocatedSupportedResidueJetPMF_constant_mixture
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) :
    (conditioned).toPMF.bind (fun y =>
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)) =
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)).bind
        (fun c => allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => c) t)) := by
  let p := (conditioned).toPMF
  let a := dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
  let c := allocatedLayerIntegerPMFs B U basis hR hσ S j i
    (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)
  let f (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
      (z : ℤ) (coeff : B ⟨j, Sum.inr i⟩ → ℤ) : rows → ℤ :=
    (fun t : rows => booleanCoefficient (fun _ : Finset α => z) t) +
      ∑ b, fun t : rows => coeff b * integerBooleanBlockJet
        (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t
  have hpoint y : integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      c.bind (fun z => a.map (f y z)) := by
    rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid,
      independentProductPMF_option, PMF.map_bind]
    simp only [PMF.map_comp]
    apply congrArg (fun k : ℤ → PMF (rows → ℤ) => c.bind k)
    funext z
    apply congrArg (fun g : (B ⟨j, Sum.inr i⟩ → ℤ) → rows → ℤ => a.map g)
    funext coeff t
    simp only [Function.comp_apply, f, Pi.add_apply, Finset.sum_apply,
      Option.elim_none, Option.elim_some]
  simp_rw [hpoint]
  change p.bind (fun y => c.bind (fun z => a.map (f y z))) =
    c.bind (fun z => a.bind (fun coeff => p.map (fun y => f y z coeff)))
  refine (PMF.bind_comm p c (fun y z => a.map (f y z))).trans ?_
  apply congrArg (fun k : ℤ → PMF (rows → ℤ) => c.bind k)
  funext z
  exact PMF.bind_comm p a (fun y coeff => PMF.pure (f y z coeff))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

theorem allocatedResidueInterpolation_constant_mixture
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℝ) :
    (conditioned).mean (fun y => integerRowMassInterpolation (basisAxisScale (basis j) i)
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)) z) =
      ∫ c, integerRowMassInterpolation (basisAxisScale (basis j) i)
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => c) t)) z ∂(constantLaw).toMeasure := by
  have hm := allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell
    j i hgrid rows x
  have he := congrArg (fun μ : PMF (rows → ℤ) =>
    integerRowMassInterpolation (basisAxisScale (basis j) i) μ z) hm
  rw [integerRowMassInterpolation_finite_bind _ (Nat.cast_nonneg _),
    integerRowMassInterpolation_bind _ (Nat.cast_nonneg _)] at he
  exact he

theorem allocatedNormalizedResidueInterpolation_constant_mixture
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℝ) :
    (conditioned).mean (fun y => normalizedIntegerRowInterpolation (basisAxisScale (basis j) i)
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)) z) =
      ∫ c, normalizedIntegerRowInterpolation (basisAxisScale (basis j) i)
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => c) t)) z ∂(constantLaw).toMeasure := by
  have hm := allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell
    j i hgrid rows x
  have he := congrArg (fun μ : PMF (rows → ℤ) =>
    normalizedIntegerRowInterpolation (basisAxisScale (basis j) i) μ z) hm
  rw [normalizedIntegerRowInterpolation_finite_bind _ (Nat.cast_nonneg _),
    normalizedIntegerRowInterpolation_bind _ (Nat.cast_nonneg _)] at he
  exact he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubicSevenCornerSymmetry
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_cubic_diagonal_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun k (x : Fin 2 → ℤ) => W.eval k (fun _ => x 1 + x 0))
        W.cubicDiagonalTensor := by
  let : Nonempty CubicReplicatedIndex := ⟨cubicFirstReplica⟩
  obtain ⟨C, hC, hexpand⟩ := exists_translation_expansion_equivalence
    [cubicFirstReplica, cubicLeftReplica, cubicRightReplica]
  refine ⟨C, hC, ?_⟩
  intro p W
  let a : Option CubicReplicatedIndex → Fin 2 := fun j => match j with
    | none => 0
    | some _ => 1
  have E := (hexpand W (by decide)).coordinatePullback a
  have hcard : Fintype.card CubicReplicatedIndex - 1 = 2 := by
    have hc : Fintype.card CubicReplicatedIndex = 3 := by
      calc
        _ = ∑ i : Fin 2, mixedCorrelationDegree 2 i := replicatedIndex_card _
        _ = 3 := by rw [Fin.sum_univ_two]; rfl
    omega
  rw [hcard] at E
  have hleft (k : Fin W.outputDim) (x : Fin 2 → ℤ) :
      W.eval k (coordinateTranslatedInput [cubicFirstReplica, cubicLeftReplica, cubicRightReplica]
        (fun j => x (a j))) = W.eval k (fun _ => x 1 + x 0) := by
    apply congrArg (W.eval k)
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateTranslatedInput, a, cubicFirstReplica, cubicLeftReplica, cubicRightReplica]
  have hright (k : Fin 8 → Fin W.outputDim) (x : Fin 2 → ℤ) :
      coordinateTranslationExpansion W.eval [cubicFirstReplica, cubicLeftReplica, cubicRightReplica]
        (((k 0, k 1), (k 2, k 3)), ((k 4, k 5), (k 6, k 7))) (fun j => x (a j)) =
          W.cubicDiagonalTensor k x := by
    simp only [cubicDiagonalTensor, coordinateTranslationExpansion, Fin.prod_univ_eight]
    change _ = W.eval (k 0) (cubicTrilinearInput (x 1) (x 1) (x 1)) *
      W.eval (k 1) (cubicTrilinearInput (x 1) (x 1) (x 0)) *
      W.eval (k 2) (cubicTrilinearInput (x 1) (x 0) (x 1)) *
      W.eval (k 3) (cubicTrilinearInput (x 1) (x 0) (x 0)) *
      W.eval (k 4) (cubicTrilinearInput (x 0) (x 1) (x 1)) *
      W.eval (k 5) (cubicTrilinearInput (x 0) (x 1) (x 0)) *
      W.eval (k 6) (cubicTrilinearInput (x 0) (x 0) (x 1)) *
      W.eval (k 7) (cubicTrilinearInput (x 0) (x 0) (x 0))
    simp only [mul_assoc]
    repeat' apply congrArg₂ (fun z w : ℂ => z * w)
    all_goals
      apply congrArg (W.eval _)
      funext j
      rcases j with ⟨j, l⟩
      fin_cases j <;> fin_cases l <;>
        simp [coordinateReplaceInput, coordinateReplaceIndex, a, cubicTrilinearInput,
          cubicFirstReplica, cubicLeftReplica, cubicRightReplica, Fin.ext_iff]
  refine ⟨E.left_dimension, ?_, ?_⟩
  · have hc : Fintype.card (Fin 8 → Fin W.outputDim) =
        Fintype.card (BinaryTensorIndex (Fin W.outputDim) 3) := by
      change Fintype.card (Fin 8 → Fin W.outputDim) =
        Fintype.card (((Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim)) ×
          ((Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim)))
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
      ring
    exact (congrArg (fun n : ℕ => (n : ℝ)) hc).trans_le E.right_dimension
  · intro k l
    obtain ⟨F⟩ := E.expansion k (((l 0, l 1), (l 2, l 3)), ((l 4, l 5), (l 6, l 7)))
    exact ⟨by simpa only [hleft, hright] using F⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicDiagonalDerivative (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0))

noncomputable def cubicMixedSeven (a : Fin 7 → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  star (∏ i : Fin 7, W.eval (a i) (cubicDiagonalCorner i.succ x))

theorem cubicDiagonalDerivative_norm (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.cubicDiagonalDerivative a x‖ ≤ 1 := by
  rw [cubicDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
    (W.norm_eval _ _)

theorem cubicMixedSeven_norm (a : Fin 7 → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.cubicMixedSeven a x‖ ≤ 1 := by
  rw [cubicMixedSeven, norm_star, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem cubicDiagonalDerivative_unit (x : Fin 2 → ℤ) :
    ∑ a, ‖W.cubicDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [cubicDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem cubicMixedSeven_unit (x : Fin 2 → ℤ) :
    ∑ a : Fin 7 → Fin W.outputDim, ‖W.cubicMixedSeven a x‖ ^ 2 = 1 := by
  simp only [cubicMixedSeven, norm_star, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ i : Fin 7, ∑ a : Fin W.outputDim, ‖W.eval a (cubicDiagonalCorner i.succ x)‖ ^ 2 :=
      (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem exists_cubic_diagonal_derivative_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        W.cubicDiagonalDerivative W.cubicMixedSeven := by
  obtain ⟨A, _, hdiag⟩ := exists_cubic_diagonal_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 7 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hsum : (p + A) ^ A + 7 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have htwo : 2 * p ≤ (p + C) ^ C := by linarith
  have hseven : 7 * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hdim7 : (Fintype.card (Fin 7 → Fin W.outputDim) : ℝ) ≤ Real.exp (7 * p) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound 7
      _ = _ := (Real.exp_nat_mul p 7).symm
  refine ⟨(card_product_le_exp_two hdim hdim).trans (Real.exp_le_exp.mpr htwo),
    hdim7.trans (Real.exp_le_exp.mpr hseven), ?_⟩
  intro a b
  obtain ⟨F⟩ := (hdiag W).expansion a.2 (Fin.cons a.1 b)
  have hzero (x : Fin 2 → ℤ) : cubicDiagonalCorner 0 x = fun _ => x 1 := by
    funext j
    simp [cubicDiagonalCorner, cubicTrilinearInput]
  have heq : (fun x : Fin 2 → ℤ => star (W.eval a.2 (fun _ => x 1 + x 0) *
      star (W.cubicDiagonalTensor (Fin.cons a.1 b) x))) =
      (fun x => W.cubicDiagonalDerivative a x * star (W.cubicMixedSeven b x)) := by
    funext x
    simp only [cubicDiagonalTensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hzero, cubicDiagonalDerivative, cubicMixedSeven, star_mul, star_star]
    ring
  exact ⟨heq ▸ F.conjugate.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

theorem cubicMixedSeven_explicit (a : Fin 7 → Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.cubicMixedSeven a x = star
      (W.eval (a 0) (cubicTrilinearInput (x 1) (x 1) (x 0)) *
        W.eval (a 1) (cubicTrilinearInput (x 1) (x 0) (x 1)) *
        W.eval (a 2) (cubicTrilinearInput (x 1) (x 0) (x 0)) *
        W.eval (a 3) (cubicTrilinearInput (x 0) (x 1) (x 1)) *
        W.eval (a 4) (cubicTrilinearInput (x 0) (x 1) (x 0)) *
        W.eval (a 5) (cubicTrilinearInput (x 0) (x 0) (x 1)) *
        W.eval (a 6) (cubicTrilinearInput (x 0) (x 0) (x 0))) := by
  rw [cubicMixedSeven, Fin.prod_univ_seven]
  rfl

theorem cubicMixedSeven_replica_reduction
    (hsymm : ∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) i x,
      W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
        W.eval i x)
    (a : Fin 7 → Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.cubicMixedSeven a x = star
      (W.eval (a 0) (cubicTrilinearInput (x 1) (x 0) (x 1)) *
        W.eval (a 1) (cubicTrilinearInput (x 1) (x 0) (x 1)) *
        W.eval (a 2) (cubicTrilinearInput (x 1) (x 0) (x 0)) *
        W.eval (a 3) (cubicTrilinearInput (x 0) (x 1) (x 1)) *
        W.eval (a 4) (cubicTrilinearInput (x 0) (x 0) (x 1)) *
        W.eval (a 5) (cubicTrilinearInput (x 0) (x 0) (x 1)) *
        W.eval (a 6) (cubicTrilinearInput (x 0) (x 0) (x 0))) := by
  rw [W.cubicMixedSeven_explicit]
  rw [W.eval_cubicTrilinearInput_swap hsymm (a 0) (x 1) (x 1) (x 0),
    W.eval_cubicTrilinearInput_swap hsymm (a 4) (x 0) (x 1) (x 0)]

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticAntisymmetricTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def quarticReflectionSource {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
    (c : ℤ) (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 4 → ℤ) : ℂ :=
  W.eval a.1 (quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3]) *
    star (W.eval a.2 (quarticInput (x 1) ![c - x 0 - x 1, x 2, x 3]))

noncomputable def quarticReflectionTarget {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
    (c : ℤ) (a : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim))
    (x : Fin 4 → ℤ) : ℂ :=
  W.eval a.1.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]) *
    star (W.eval a.2.1 (quarticInput (x 1) ![c - x 1, x 2, x 3])) *
    star (W.eval a.1.2 (quarticInput (x 0) ![x 1, x 2, x 3])) *
    W.eval a.2.2 (quarticInput (x 1) ![x 0, x 2, x 3])

theorem exists_quartic_reflected_factor_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun i (x : Fin 4 → ℤ) => W.eval i (quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3]))
        (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval a.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]) *
            star (W.eval a.2 (quarticInput (x 0) ![x 1, x 2, x 3]))) := by
  obtain ⟨C, hC, hadd⟩ := exists_addition_equivalence (fun _ : QuarticReplicatedIndex => 1)
  refine ⟨C, hC, ?_⟩
  intro p W c
  have hdegree : (∑ _ : QuarticReplicatedIndex, 1) - 1 = 3 := by
    have hc : Fintype.card QuarticReplicatedIndex = 4 := replicatedMixed_card 3
    simp only [Finset.sum_const, Finset.card_univ, hc]
    norm_num
  have E := (hadd W (quarticReplica 0) rfl).affinePullback
    quarticReflectionMatrix (quarticReflectionOffset c)
  have E' : NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
      (fun i (x : Fin 4 → ℤ) => W.eval i (quarticInput (x 0) ![c - x 0, x 2, x 3]))
      (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval a.1 (quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3]) *
          W.eval a.2 (quarticInput (x 0) ![x 1, x 2, x 3])) := by
    simpa only [hdegree, coordinateSumVector, coordinateTensorVector, quarticReflectionInput_sum,
      quarticReflectionInput_left, quarticReflectionInput_right] using E
  refine ⟨E'.left_dimension, E'.right_dimension, ?_⟩
  intro i a
  obtain ⟨R⟩ := E'.symm.expansion (i, a.2) a.1
  have heq : (fun x : Fin 4 → ℤ =>
      (W.eval i (quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3]) *
        W.eval a.2 (quarticInput (x 0) ![x 1, x 2, x 3])) *
          star (W.eval a.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]))) =
      (fun x => W.eval i (quarticInput (x 0) ![c - x 0 - x 1, x 2, x 3]) *
        star (W.eval a.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]) *
          star (W.eval a.2 (quarticInput (x 0) ![x 1, x 2, x 3])))) := by
    funext x
    simp only [star_mul, star_star]
    ring
  exact ⟨heq ▸ R⟩

theorem exists_quartic_reflected_pair_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (W.quarticReflectionSource c) (W.quarticReflectionTarget c) := by
  obtain ⟨a, _, hfactor⟩ := exists_quartic_reflected_factor_equivalence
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
  have F := (E.coordinatePullback (![1, 0, 2, 3] : Fin 4 → Fin 4)).conjugate
  have R := htensor hq E F
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hsub (x : Fin 4 → ℤ) : c - x 1 - x 0 = c - x 0 - x 1 := by abel
  unfold quarticReflectionSource quarticReflectionTarget
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    hsub, star_mul, star_star, mul_assoc, mul_comm, mul_left_comm] using R.mono hcost

theorem quartic_reflection_target_unit {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
    (c : ℤ) (x : Fin 4 → ℤ) :
    (∑ a, ‖W.quarticReflectionTarget c a x‖ ^ 2) = 1 := by
  have heq (a : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim)) :
      W.quarticReflectionTarget c a x =
        (W.eval a.1.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]) *
          star (W.eval a.1.2 (quarticInput (x 0) ![x 1, x 2, x 3]))) *
        star (W.eval a.2.1 (quarticInput (x 1) ![c - x 1, x 2, x 3]) *
          star (W.eval a.2.2 (quarticInput (x 1) ![x 0, x 2, x 3]))) := by
    simp only [quarticReflectionTarget, star_mul, star_star]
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

noncomputable def NativeMultidegreeNilcharacter.quarticAntisymmetric {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
    (i j : Fin W.outputDim) (x : Fin 4 → ℤ) : ℂ :=
  W.eval i (quarticInput (x 0) ![x 1, x 2, x 3]) *
    star (W.eval j (quarticInput (x 1) ![x 0, x 2, x 3]))

theorem exists_quartic_antisymmetric_transfer :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (c : ℤ) (i j : Fin W.outputDim) {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (sample : Ω → Fin 4 → ℤ) (A : Fin 4 → (Fin 4 → ℤ) → ℂ),
      (∀ i x, ‖A i x‖ ≤ 1) →
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S,
        star (W.quarticReflectionSource c (i, j) (sample u)) * ∏ k, A k (sample u)‖ →
      ∃ (i' j' : Fin W.outputDim) (B : Fin 4 → (Fin 4 → ℤ) → ℂ),
        (∀ i x, ‖B i x‖ ≤ 1) ∧
        (∀ i x y, (∀ k, k ≠ i → x k = y k) → B i x = B i y) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 u ∈ S,
          W.quarticAntisymmetric i' j' (sample u) * ∏ k, B k (sample u)‖ := by
  obtain ⟨e, _, hcompare⟩ := NativeMultidegreeNilcharacter.exists_quartic_reflected_pair_equivalence
  obtain ⟨d, _, habsorb⟩ := exists_absorb_missing_coordinate_error 3
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C e) ^ e
  let R := X + 2 * Q + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C d) ^ d)
  refine ⟨C, hC, ?_⟩
  intro p W c i j Ω S hS sample A hA hAind hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + e) ^ e
  let r := p + 2 * q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqr : q ≤ r := by dsimp only [r]; linarith
  have hpr : p + 2 * q ≤ r := by dsimp only [r]; linarith
  let E := hcompare W c
  obtain ⟨k, l, htransfer⟩ := E.transfer_sample_correlation S sample (i, j)
    (fun u => ∏ a, A a (sample u))
    (fun u _ => W.quartic_reflection_target_unit c (sample u)) (by
      simpa only [mul_comm] using hcorr)
  let T := (E.selectedExpansion (i, j) k).test l
  let B (a : Fin 4) (x : Fin 4 → ℤ) :=
    if a = 0 then A a x * W.eval k.2.1 (quarticInput (x 1) ![c - x 1, x 2, x 3])
    else if a = 1 then A a x * star (W.eval k.1.1 (quarticInput (x 0) ![c - x 0, x 2, x 3]))
    else A a x
  have hB : ∀ a x, ‖B a x‖ ≤ 1 := by
    intro a x
    by_cases h0 : a = 0
    · simp only [B, h0, ite_true, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA _ _)).trans (W.norm_eval _ _)
    · by_cases h1 : a = 1
      · subst a
        simp only [B, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hA _ _)).trans (W.norm_eval _ _)
      · simpa only [B, h0, h1, ite_false] using hA a x
  have hBind : ∀ a x y, (∀ k, k ≠ a → x k = y k) → B a x = B a y := by
    intro a x y hxy
    by_cases h0 : a = 0
    · subst a
      simp only [B, ite_true]
      rw [hAind 0 x y hxy, hxy 1 (by decide), hxy 2 (by decide), hxy 3 (by decide)]
    · by_cases h1 : a = 1
      · subst a
        simp only [B, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true]
        rw [hAind 1 x y hxy, hxy 0 (by decide), hxy 2 (by decide), hxy 3 (by decide)]
      · simpa only [B, h0, h1, ite_false] using hAind a x y hxy
  let F (u : Ω) := W.quarticAntisymmetric k.1.2 k.2.2 (sample u) * ∏ a, B a (sample u)
  have hF : ∀ u, ‖F u‖ ≤ 1 := by
    intro u
    dsimp only [F, NativeMultidegreeNilcharacter.quarticAntisymmetric]
    rw [norm_mul, norm_mul, norm_star, norm_prod]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _))).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hB a _))
  have hT : T.ComplexityLE r := ((E.selectedExpansion (i, j) k).complexity l).mono hqr
  have hpoint (u : Ω) :
      (∏ a, A a (sample u)) * star (W.quarticReflectionTarget c k (sample u)) = F u := by
    simp only [F, B, NativeMultidegreeNilcharacter.quarticAntisymmetric,
      NativeMultidegreeNilcharacter.quarticReflectionTarget, Fin.prod_univ_four,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, ite_true, ite_false, star_mul, star_star]
    ring
  have hFcorr : Real.exp (-r) ≤ ‖𝔼 u ∈ S, F u * star (T.eval (sample u))‖ := by
    change Real.exp (-(p + 2 * q)) ≤ ‖𝔼 u ∈ S,
      ((∏ a, A a (sample u)) * star (W.quarticReflectionTarget c k (sample u))) *
        star (T.eval (sample u))‖ at htransfer
    simpa only [hpoint] using (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans htransfer
  obtain ⟨D, hD, hDind, H, _, hH, _, hfinal⟩ := habsorb T hT
    (Finset.univ : Finset Unit) Finset.univ_nonempty (fun _ => S) (fun _ _ => hS)
    (fun _ => sample) (fun _ => F) (fun _ _ u _ => hF u) (fun _ _ => hFcorr)
  obtain ⟨u, hu⟩ := hH
  have hcost : (r + d) ^ d ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨k.1.2, k.2.2, (fun a x => B a x * D a x), ?_, ?_, ?_⟩
  · intro a x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB _ _)).trans (hD _ _)
  · intro a x y hxy
    change B a x * D a x = B a y * D a y
    rw [hBind a x y hxy, hDind a x y hxy]
  · simpa only [F, Finset.prod_mul_distrib, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hfinal u hu)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CubicKernelCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_triple_box_anchor_correlation {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → X → ℂ) :
    ∃ a : Fin 3 → X, (finiteTripleBoxCorrelation K).re ≤
      ‖𝔼 z : Fin 3 → X, K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z‖ := by
  have hmean : (finiteTripleBoxCorrelation K).re =
      𝔼 a : Fin 3 → X, (𝔼 z : Fin 3 → X,
        K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z).re := by
    rw [← tripleBoxKernel_mean, expect_tripleBoxSlice, expect_re]
    simp_rw [tripleBoxKernel_slice]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean.le
  exact ⟨a, ha.trans (Complex.re_le_norm _)⟩

theorem exists_cubic_kernel_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
        {N : ℕ} [NeZero N] (i j : Fin V.outputDim × Fin V.outputDim) (shift : ℤ),
      Real.exp (-p) ≤ (finiteTripleBoxCorrelation (fun k h y : ZMod N =>
        V.cubicAntisymmetricPair i j h.val y.val ((k.val : ℤ) + shift))).re →
      Nonempty (NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 ((p + C) ^ C)
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => V.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))) := by
  obtain ⟨A, _, hanchor⟩ := NativeMultidegreeNilcharacter.exists_cubic_anchor_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p hp V N _ i j shift hbias
  let K := fun k h y : ℤ => V.cubicAntisymmetricPair i j h y (k + shift)
  let Kc := fun k h y : ZMod N => K k.val h.val y.val
  obtain ⟨a, ha⟩ := exists_triple_box_anchor_correlation Kc
  obtain ⟨E⟩ := hanchor V i j shift (fun k => ((a k).val : ℤ))
  have hcorr : Real.exp (-p) ≤ ‖𝔼 z : Fin 3 → ZMod N,
      V.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift) *
        star (star (tripleBoxAnchorFactor K (fun k => ((a k).val : ℤ))
          (fun k => ((z k).val : ℤ))))‖ := by
    simpa only [Kc, K, tripleBoxAnchorFactor, star_star] using hbias.trans ha
  obtain ⟨W⟩ := NativeSampleCorrelation.exists_of_expansion E.conjugate hp hcorr
  have hcost : p + (p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨W.mono hcost⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedTrimmedResidueTest
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem selectedResidue_site_mass_bound {K X Y : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (T : Finset (ColumnResiduePattern K X q)) (V : K × X → ℝ)
    (hV : ∀ z, 0 < V z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (S : Finset Y) (φ : T → Y → ℂ) {A E B C : ℝ}
    (hA : 0 < A) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hφ : ∀ a v, v ∈ S → ‖φ a v‖ ≤ B) (hcard : (S.card : ℝ) ≤ C * A) :
    (∑ a : T, selectedResidueCellWeight q T V a * ((E / A) * ∑ v ∈ S, ‖φ a v‖)) ≤
      B * E * C := by
  have hpart (a : T) : (E / A) * (∑ v ∈ S, ‖φ a v‖) ≤ B * E * C := by
    have hs : (∑ v ∈ S, ‖φ a v‖) ≤ B * S.card := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum (fun v hv => hφ a v hv)
    calc
      _ ≤ (E / A) * (B * S.card) := mul_le_mul_of_nonneg_left hs (div_nonneg hE hA.le)
      _ ≤ (E / A) * (B * (C * A)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcard hB) (div_nonneg hE hA.le)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ a : T, selectedResidueCellWeight q T V a * (B * E * C) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpart a)
        (selectedResidueCellWeight_nonneg q T V a))
    _ = (∑ a : T, selectedResidueCellWeight q T V a) * (B * E * C) := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [selectedResidueCellWeight_sum q T V hV hmass, one_mul]

theorem physicalCenteredResidueMixture_site_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d)
    (T : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E Z : ℝ} (hA : 0 < A) (hZ : 0 < Z)
    (he : ∀ v ∈ centeredPhysicalCubeWindow root D (residueProfileWidth q V),
      ‖((A * (((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV)).map (centeredPhysicalCubeMap root D)) v).toReal : ℝ) : ℂ) -
        ψ v‖ ≤ E) :
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let window := centeredPhysicalCubeWindow root D Q
    let F := fun r : T => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative q r.val) q
    ‖(∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
          φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q r.val) q z)) /
          (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F r v)) / (Z : ℂ)‖ ≤
      (∑ r : T, selectedResidueCellWeight q T V r *
        ((E / A) * ∑ v ∈ window, ‖φ (F r v)‖)) / Z := by
  classical
  intro Q hQ window F
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (selectedResidueCellWeight_nonneg q T V r)]
  exact mul_le_mul_of_nonneg_left
    (smoothPhysicalResidue_site_error root D base (boundedColumnResidueRepresentative q r.val)
      q Q hQ ψ φ hA he) (selectedResidueCellWeight_nonneg q T V r)

theorem physicalSelectedResidue_site_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d)
    (T : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E Z B : ℝ}
    (hA : 0 < A) (hZ : 0 < Z) (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B)
    (he : ∀ v ∈ centeredPhysicalCubeWindow root D (residueProfileWidth q V),
      ‖((A * (((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV)).map (centeredPhysicalCubeMap root D)) v).toReal : ℝ) : ℂ) -
        ψ v‖ ≤ E) :
    let window := centeredPhysicalCubeWindow root D (residueProfileWidth q V)
    let F := fun r : T => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative q r.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F r v)) / (Z : ℂ)‖ ≤
      (B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : Option K × X, (q z.2 : ℝ) / V z)) / Z +
      (∑ r : T, selectedResidueCellWeight q T V r *
        ((E / A) * ∑ v ∈ window, ‖φ (F r v)‖)) / Z := by
  intro window F
  have hrec := physicalSelectedResidue_recenter_test root D base q hq T V hV hmass hlarge φ hB hφ hZ
  have hsite := physicalCenteredResidueMixture_site_error root D base q hq T V hV ψ φ hA hZ he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hrec hsite)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedResidue_coefficient_tail {K X Y : Type*} [Fintype K] [Fintype X]
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern K X stride))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (window : Finset Y) (ψ : Y → ℂ) (test : cells → Y → ℂ)
    (error : cells → Y → ℝ) {A C E Cwin : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hψ : ∀ v ∈ window, ‖ψ v‖ ≤ C) (htest : ∀ a v, ‖test a v‖ ≤ 1)
    (herror : ∀ a v, error a v ≤ E) (hcard : (window.card : ℝ) ≤ Cwin * A) :
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) *
        test t.1 t.2.val‖ * error t.1 t.2.val) ≤ C * E * Cwin := by
  have hφ (a : cells) (v : Y) (hv : v ∈ window) : ‖ψ v * test a v‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_mul (hψ v hv) (htest a v) (norm_nonneg _) hC).trans_eq (mul_one _)
  calc
    _ ≤ ∑ t : cells × window,
        ‖(selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) *
          test t.1 t.2.val‖ * E :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (herror t.1 t.2.val) (norm_nonneg _))
    _ = ∑ a : cells, selectedResidueCellWeight stride cells V a *
        ((E / A) * ∑ v ∈ window, ‖ψ v * test a v‖) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_coe_sort window (fun v => ‖ψ v * test a v‖),
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [norm_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_nonneg (selectedResidueCellWeight_nonneg stride cells V a), abs_of_pos hA]
      ring
    _ ≤ _ := selectedResidue_site_mass_bound stride cells V hV hmass window
      (fun a v => ψ v * test a v) hA hE hC hφ hcard

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedResidue_coefficient_tail_of_window_mass {K X Y : Type*} [Fintype K] [Fintype X]
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern K X stride))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (window : Finset Y) (ψ : Y → ℂ) (test : cells → Y → ℂ)
    (error : cells → Y → ℝ) {A C E : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ C) (htest : ∀ a w, ‖test a w‖ ≤ 1)
    (herror : ∀ a w, 0 ≤ error a w)
    (hmass : ∀ a, (∑ w ∈ window, error a w) ≤ E * A) :
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) *
        test t.1 t.2.val‖ * error t.1 t.2.val) ≤ C * E := by
  have hcell (a : cells) :
      (∑ w : window, ‖(selectedResidueCellWeight stride cells V a : ℂ) *
        (ψ w.val / (A : ℂ)) * test a w.val‖ * error a w.val) ≤
      selectedResidueCellWeight stride cells V a * (C * E) := by
    let w := selectedResidueCellWeight stride cells V a
    have hw : 0 ≤ w := selectedResidueCellWeight_nonneg stride cells V a
    have hn (v : window) :
        ‖(w : ℂ) * (ψ v.val / (A : ℂ)) * test a v.val‖ ≤ w / A * C := by
      have ht : ‖ψ v.val‖ * ‖test a v.val‖ ≤ C :=
        (mul_le_mul (hψ v.val v.property) (htest a v.val) (norm_nonneg _) hC).trans_eq (mul_one C)
      calc
        _ = w / A * (‖ψ v.val‖ * ‖test a v.val‖) := by
          simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hw, abs_of_pos hA]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (div_nonneg hw hA.le)
    calc
      _ ≤ ∑ v : window, (w / A * C) * error a v.val :=
        Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hn v) (herror a v.val))
      _ = (w / A * C) * ∑ v ∈ window, error a v := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort]
      _ ≤ (w / A * C) * (E * A) :=
        mul_le_mul_of_nonneg_left (hmass a) (mul_nonneg (div_nonneg hw hA.le) hC)
      _ = w * (C * E) := by field_simp [hA.ne']
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V a * (C * E) :=
      Finset.sum_le_sum (fun a _ => hcell a)
    _ = _ := by rw [← Finset.sum_mul, selectedResidueCellWeight_sum stride cells V hV hZ, one_mul]

theorem referenceErrorVolumeFactor_bound (q : ℕ) (X : Type*) [Fintype X]
    {W L D : ℝ} (hW : 0 ≤ W) (hL : 1 ≤ L) (hWL : W ≤ D * L) :
    (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
        (((1 + W) / L) ^ q) ^ Fintype.card X ≤
      (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
        ((1 + D) ^ q) ^ Fintype.card X := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hratio : (1 + W) / L ≤ 1 + D := (div_le_iff₀ hL0).mpr (by nlinarith)
  have hratio0 : 0 ≤ (1 + W) / L := div_nonneg (by linarith) hL0.le
  have hprofile := smoothProbabilityProfile_pos_zero
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (pow_nonneg hratio0 q) (pow_le_pow_left₀ hratio0 hratio q) _

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

theorem allocatedTrimmedSpatial_selected_site_test (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hprincipalRoot : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * (1 + W))
    (hprincipalDir : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * S.value)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (hr : 0 < r) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (trimmedSpatialWidths W τ N) z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {Cφ Z : ℝ}
    (hCφ : 0 ≤ Cφ) (hφ : ∀ v, ‖φ v‖ ≤ Cφ) (hZ : 0 < Z) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := trimmedSpatialWidths (K := vars) W τ N
    let hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
    let Q := residueProfileWidth q V
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ d,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix cols modulus))) modulus f (H d) 3 r (v d)
    let A := ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let E := Fintype.card X * (E₀ + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
      (1 + G₀ * anisotropicSpatialDensityCap selection κ + E₀) ^ Fintype.card X
    let Cwin := 7 ^ Fintype.card (X × (Unit ⊕ α)) *
      (((1 + W) / (S.value : ℝ)) ^ Fintype.card α) ^ Fintype.card X
    let window := centeredPhysicalCubeWindow root dirs Q
    let F := fun a : cells => physicalResidueReconstruction root dirs base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root dirs base z)) / (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      Cφ * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option vars × X) / ρ + E * Cwin) / Z := by
  classical
  intro H T V hV Q hpivot f ψ A E₀ G₀ E Cwin window F
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hA : 0 < A := Finset.prod_pos (fun d _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos α (hH d) (hT d) (Nat.cast_pos.mpr S.positive) i))
  have hwindow (v) (hv : v ∈ window) :=
    allocatedTrimmedSpatial_window_bound B U basis S c x y N q hN hq hW hτ hbudget v hv
  have he (v) (hv : v ∈ window) :
      ‖((A * (((smoothProductPMF Q (residueProfileWidth_pos q V hq hV)).map
        (centeredPhysicalCubeMap root dirs)) v).toReal : ℝ) : ℂ) - ψ v‖ ≤ E :=
    allocatedTrimmedSpatial_vector_site_error B U basis S c x y selection N q hN hq
      hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ0 hξ1 hprincipalRoot hprincipalDir hsize hmesh
      modulus hperiod (by norm_num : (0 : ℝ) < 3) hr v (hwindow v hv)
  have hρ1 : 1 ≤ ρ := by linarith [probabilityProfileLipschitz_one_le]
  have hcard : (window.card : ℝ) ≤ Cwin * A :=
    spatialStarWindow_card_anisotropic window H T
      (fun d => hρ1.trans (trimmedSpatial_scale_lower hW hρ.le N q d (hq d) (hsize d)).1)
      (Nat.cast_ne_zero.mpr S.positive.ne') (fun d => trimmedSpatial_scale_ratio hW N q d) hwindow
  have hE₀ : 0 ≤ E₀ := anisotropicSpatialError_nonneg selection _ M hκ.le
    (zero_le_one.trans hC₀) hρ.le hξ0
  have hcap := anisotropicSpatialDensityCap_nonneg selection hκ.le
  have hlip := anisotropicSpatialDensityLip_nonneg selection hκ.le
  have hE : 0 ≤ E := by dsimp only [E, G₀]; positivity
  have hmassBound := selectedResidue_site_mass_bound q cells V hV hmass window
    (fun a v => φ (F a v)) hA hE hCφ (fun _ _ _ => hφ _) hcard
  have hrec := physicalSelectedResidue_trimmed_recenter root dirs base q N hq hN cells
    hW hτ hρ8 hsize hmass φ hCφ hφ hZ
  have hsite := physicalCenteredResidueMixture_site_error root dirs base q hq cells V hV ψ φ hA hZ he
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hrec (hsite.trans (div_le_div_of_nonneg_right hmassBound hZ.le)))
  exact h.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedWholeResidueShift
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

omit [Fintype α] [DecidableEq α] in
theorem allocatedPhysicalCube_coefficient_entry_bound
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    (i : Unit ⊕ α) (k : Option vars) :
    |(physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) i k : ℝ)| ≤
        allocatedPhysicalEntryBudget B U basis S c := by
  cases k with
  | none =>
    cases i with
    | inl i =>
      simpa only [physicalCubeCoefficient, Int.cast_one, abs_one] using
        allocatedPhysicalEntryBudget_one_le B U basis S c
    | inr i =>
      simpa only [physicalCubeCoefficient, Int.cast_zero, abs_zero] using
        zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U basis S c)
  | some k =>
    cases i with
    | inl i => exact allocatedPhysicalCube_root_entry_bound B U basis S c x y k
    | inr i => exact allocatedPhysicalCube_direction_entry_bound B U basis S c x y i k

omit [Fintype α] [DecidableEq α] in
theorem allocatedPhysicalCube_residue_of_principal_label
    (u : PrincipalAxisTuples (α := α) grid sides)
    (w w₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (modulus : ℕ) (hlabel : principalResidueLabel modulus w = principalResidueLabel modulus w₀) :
    integerResidueMatrix (physicalCubeCoefficient
      (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w))) modulus =
    integerResidueMatrix (physicalCubeCoefficient
      (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w₀))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w₀))) modulus := by
  have hc : integerResidueMatrix (principalSpatialColumns (fun j => c (Sum.inr j)) id
      (principalAxisJoin grid u w)) modulus =
    integerResidueMatrix (principalSpatialColumns (fun j => c (Sum.inr j)) id
      (principalAxisJoin grid u w₀)) modulus := by
    rw [principalSpatialColumns_join_residue, principalSpatialColumns_join_residue, hlabel]
  ext i k
  cases k with
  | none => cases i <;> rfl
  | some k =>
    cases k with
    | inl g => cases i <;> rfl
    | inr j =>
      cases i with
      | inl i => exact congrFun (congrFun hc (.inl i)) j
      | inr i => exact congrFun (congrFun hc (.inr i)) j

omit [Fintype α] [DecidableEq α] in
theorem allocatedPhysicalResidue_shift_principal
    (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    {X : Type*} (r : Option vars × X → ℤ) (q : X → ℕ) :
    physicalResidueOffsetShift (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeRoot B U basis S c x y₀)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (allocatedPhysicalCubeDirections B U basis S x y₀) r q =
    fun d => residueMatrixShift (principalSpatialColumns (fun j => c (Sum.inr j)) id y)
      (principalSpatialColumns (fun j => c (Sum.inr j)) id y₀) (q d)
      (fun j => r (some (Sum.inr j), d)) := by
  funext d i
  unfold physicalResidueOffsetShift residueMatrixShift
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Fintype.sum_option,
    Fintype.sum_sum_type, allocatedPhysicalCube_principal_columns]
  cases i <;> simp [physicalCubeCoefficient, allocatedPhysicalCubeRoot, allocatedPhysicalCubeDirections]

omit [DecidableEq α] in
theorem allocatedPhysicalResidue_offset_shift
    (u : PrincipalAxisTuples (α := α) grid sides)
    (w w₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    {X : Type*} (base : X → ℤ) (r : Option vars × X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d) (period modulus : ℕ)
    (hdiv : ∀ d, q d * period ∣ modulus)
    (hlabel : principalResidueLabel modulus w = principalResidueLabel modulus w₀)
    (hr : ∀ k d, |(r (k, d) : ℝ)| ≤ q d) :
    let root := allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w)
    let root₀ := allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w₀)
    let dirs := allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w)
    let dirs₀ := allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w₀)
    let shift := physicalResidueOffsetShift root root₀ dirs dirs₀ r q
    (∀ d, shift d ∈ integerScalarLattice (Unit ⊕ α) (period : ℤ)) ∧
    (∀ v, physicalResidueReconstruction root dirs base r q v =
      physicalResidueReconstruction root₀ dirs₀ base r q (v + shift)) ∧
    (∀ d i, |(shift d i : ℝ)| ≤
      Fintype.card (Option vars) * (2 * allocatedPhysicalEntryBudget B U basis S c)) := by
  intro root root₀ dirs dirs₀ shift
  have hres (d) : integerResidueMatrix (physicalCubeCoefficient root dirs) (q d * period) =
      integerResidueMatrix (physicalCubeCoefficient root₀ dirs₀) (q d * period) :=
    integerResidueMatrix_reduce _ _ (hdiv d)
      (allocatedPhysicalCube_residue_of_principal_label B U basis S c x u w w₀ modulus hlabel)
  refine ⟨fun d => physicalResidueOffsetShift_mem root root₀ dirs dirs₀ r q hq period hres d,
    fun v => physicalResidueReconstruction_offset_shift root root₀ dirs dirs₀ base r q hq period hres v, ?_⟩
  intro d i
  apply (physicalResidueOffsetShift_bound root root₀ dirs dirs₀ r q hq period hres hr d i).trans
  calc
    _ ≤ ∑ _k : Option vars, 2 * allocatedPhysicalEntryBudget B U basis S c := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.cast_sub]
      apply (abs_sub _ _).trans
      have h₁ := allocatedPhysicalCube_coefficient_entry_bound B U basis S c x (principalAxisJoin grid u w) i k
      have h₂ := allocatedPhysicalCube_coefficient_entry_bound B U basis S c x (principalAxisJoin grid u w₀) i k
      linarith
    _ = _ := by simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

omit [Fintype α] [DecidableEq α] in
theorem allocatedPhysicalCube_residue_of_whole_label
    (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    (modulus : ℕ) (hlabel : principalResidueLabel modulus y = principalResidueLabel modulus y₀) :
    integerResidueMatrix (physicalCubeCoefficient
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y)) modulus =
    integerResidueMatrix (physicalCubeCoefficient
      (allocatedPhysicalCubeRoot B U basis S c x y₀)
      (allocatedPhysicalCubeDirections B U basis S x y₀)) modulus := by
  have hc : integerResidueMatrix (principalSpatialColumns (fun j => c (Sum.inr j)) id
      y) modulus =
    integerResidueMatrix (principalSpatialColumns (fun j => c (Sum.inr j)) id
      y₀) modulus := by
    rw [principalSpatialColumns_residue, principalSpatialColumns_residue, hlabel]
  ext i k
  cases k with
  | none => cases i <;> rfl
  | some k =>
    cases k with
    | inl g => cases i <;> rfl
    | inr j =>
      cases i with
      | inl i => exact congrFun (congrFun hc (.inl i)) j
      | inr i => exact congrFun (congrFun hc (.inr i)) j

omit [DecidableEq α] in
theorem allocatedPhysicalResidue_whole_offset_shift
    (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    {X : Type*} (base : X → ℤ) (r : Option vars × X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d) (period modulus : ℕ)
    (hdiv : ∀ d, q d * period ∣ modulus)
    (hlabel : principalResidueLabel modulus y = principalResidueLabel modulus y₀)
    (hr : ∀ k d, |(r (k, d) : ℝ)| ≤ q d) :
    let root := allocatedPhysicalCubeRoot B U basis S c x y
    let root₀ := allocatedPhysicalCubeRoot B U basis S c x y₀
    let dirs := allocatedPhysicalCubeDirections B U basis S x y
    let dirs₀ := allocatedPhysicalCubeDirections B U basis S x y₀
    let shift := physicalResidueOffsetShift root root₀ dirs dirs₀ r q
    (∀ d, shift d ∈ integerScalarLattice (Unit ⊕ α) (period : ℤ)) ∧
    (∀ v, physicalResidueReconstruction root dirs base r q v =
      physicalResidueReconstruction root₀ dirs₀ base r q (v + shift)) ∧
    (∀ d i, |(shift d i : ℝ)| ≤
      Fintype.card (Option vars) * (2 * allocatedPhysicalEntryBudget B U basis S c)) := by
  intro root root₀ dirs dirs₀ shift
  have hres (d) : integerResidueMatrix (physicalCubeCoefficient root dirs) (q d * period) =
      integerResidueMatrix (physicalCubeCoefficient root₀ dirs₀) (q d * period) :=
    integerResidueMatrix_reduce _ _ (hdiv d)
      (allocatedPhysicalCube_residue_of_whole_label B U basis S c x y y₀ modulus hlabel)
  refine ⟨fun d => physicalResidueOffsetShift_mem root root₀ dirs dirs₀ r q hq period hres d,
    fun v => physicalResidueReconstruction_offset_shift root root₀ dirs dirs₀ base r q hq period hres v, ?_⟩
  intro d i
  apply (physicalResidueOffsetShift_bound root root₀ dirs dirs₀ r q hq period hres hr d i).trans
  calc
    _ ≤ ∑ _k : Option vars, 2 * allocatedPhysicalEntryBudget B U basis S c := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.cast_sub]
      apply (abs_sub _ _).trans
      have h₁ := allocatedPhysicalCube_coefficient_entry_bound B U basis S c x y i k
      have h₂ := allocatedPhysicalCube_coefficient_entry_bound B U basis S c x y₀ i k
      linarith
    _ = _ := by simp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedSupportedResidueSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize

variable (hR : ∀ j, 0 < R j)

local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedActiveResidueSources_volume
    (b : B ⟨j, Sum.inr i⟩) :
    (|((0 : ℤ) : ℝ)| + ((csource).length : ℝ)) *
      (∏ v : Fin (j.val + 1), (((sources) b v).length : ℝ)) ≤
        4 * gamma * (basisAxisScale (basis j) i : ℝ) := by
  simpa only [Int.cast_zero, abs_zero, zero_add,
    allocatedActiveResidueSources_length B U basis S j i hactive q hq r hsize,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (allocatedPrincipalNormalizedSource_scale_bounds B U basis hR S j i hactive).2

theorem allocatedActiveResidueSpectrum_tail
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {C W ζ ε : ℝ} {t M : ℕ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε) (hM : 0 < M)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ s ∈ rows, s.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card t ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hcard : (M : ℝ) ^ rows.card ≤ W * (S.value : ℝ) ^ t)
    (haccuracy : (2 * positiveModerateSpectrumConstant j.val rows.card P (C / (2 * gamma)) *
        2 ^ positiveModerateSpectrumExponent j.val rows.card +
      W * (2 ^ positiveModerateLengthExponent j.val * positiveModerateLengthConstant j.val P) ^ t) * ζ ≤ ε) :
    spectrumTail
      (positiveModerateSpectrumCover rows M j.val P (C / (2 * gamma)) S.value ζ)
      (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
        weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε := by
  have hc : ScalarCubePrimitiveBudget csource A P :=
    (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
      ScalarCubePrimitiveBudget ((sources) b v) A P :=
    (allocatedActiveResidueSources_primitive B U basis S j i hactive q hq r hsize b v A).mono hsP
  have hlength (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
      (S.value : ℝ) ≤ ((sources) b v).length := by
    rw [allocatedActiveResidueSources_length B U basis S j i hactive q hq r hsize b v]
  have hproduct (b : B ⟨j, Sum.inr i⟩) :
      (∏ v : Fin (j.val + 1), (((sources) b v).length : ℝ)) =
        (S.value : ℝ) ^ (j.val + 1) := by
    simp only [allocatedActiveResidueSources_length B U basis S j i hactive q hq r hsize,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale (b : B ⟨j, Sum.inr i⟩) :
      (M : ℝ) / (((csource).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤
        C / (2 * gamma) := by
    rw [hproduct b]
    exact allocatedPrincipalNormalizedSource_grid_ratio B U basis hR S j i hactive hC hMK
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  exact weightedPositiveModerate_uniform_spectrum_tail
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources A hA hc.one_le (fun _ => hc) hs
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    (div_nonneg hC (by positivity)) hW (Nat.cast_nonneg S.value) hζ hζ1 hε hlength hM hscale
    rows hrows hB hcard haccuracy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i

theorem allocatedNaturalGridSpectrum_tail
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {H ε : ℝ} {M : ℕ} (hH : 0 ≤ H) (hM : 0 < M)
    (hMN : (M : ℝ) ≤ H * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    spectrumTail (positiveModerateSpectrumCover rows M j.val P H S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P H ((2 * H) ^ rows.card) ε))
      (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
        weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε := by
  have hc : ScalarCubePrimitiveBudget csource A P :=
    (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
      ScalarCubePrimitiveBudget ((sources) b v) A P :=
    (allocatedActiveResidueSources_primitive B U basis S j i hactive q hq r hsize b v A).mono hsP
  have hlength (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
      (S.value : ℝ) ≤ ((sources) b v).length := by
    rw [allocatedActiveResidueSources_length B U basis S j i hactive q hq r hsize b v]
  have hscale (b : B ⟨j, Sum.inr i⟩) :
      (M : ℝ) / (((csource).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤ H := by
    simp only [allocatedActiveResidueSources_length B U basis S j i hactive q hq r hsize,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact allocatedPrincipalGridScale_ratio B U basis hR S j i hactive hH hMN
  obtain ⟨hζ, hζ1, hacc⟩ := positiveModerateRetainedBias_spec j.val rows.card
    ((layerTailDegree m + 2) * rows.card) (V := H) hc.one_le
    (by positivity : (0 : ℝ) ≤ (2 * H) ^ rows.card) hε hε1
  exact weightedPositiveModerate_uniform_spectrum_tail
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources A hA hc.one_le (fun _ => hc) hs
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    hH (by positivity : (0 : ℝ) ≤ (2 * H) ^ rows.card) (Nat.cast_nonneg S.value)
    hζ hζ1 hε.le hlength hM hscale rows hrows hB
    (allocatedPrincipalGridScale_cardinality B U basis hR S j i hactive hgrid hgamma hH hMN rows.card)
    hacc

theorem allocatedNaturalGridSpectrum_absolute_cap
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {H : ℝ} {M : ℕ} (hH : 0 ≤ H) (hM : 0 < M)
    (hMN : (M : ℝ) ≤ H * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    (∑ k, ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤
        positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 2) * rows.card)
          P H ((2 * H) ^ rows.card) 1 + 1 := by
  have hP := ((allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP).one_le
  have ht := allocatedNaturalGridSpectrum_tail B U basis hR S j i hactive q hq r hsize
    hgrid hgamma A hA P hcP hsP hH hM hMN rows hrows hB zero_lt_one le_rfl
  exact weightedPositiveModerateSpectrum_absolute_cap
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources M ((layerTailDegree m + 2) * rows.card) rows
    hP hH (by positivity : (0 : ℝ) ≤ (2 * H) ^ rows.card) (Nat.cast_nonneg S.value)
    (allocatedPrincipalGridScale_cardinality B U basis hR S j i hactive hgrid hgamma hH hMN rows.card) ht

omit [Fintype α] in
include hR hactive in
theorem allocatedNaturalGridSpectrum_cover_card
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) {P H ε : ℝ} {M : ℕ}
    (hP : 1 ≤ P) (hH : 0 ≤ H) (hMN : (M : ℝ) ≤ H * scale)
    (rows : Finset (Finset α)) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((positiveModerateSpectrumCover rows M j.val P H S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P H ((2 * H) ^ rows.card) ε)).card : ℝ) ≤
      positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P H ((2 * H) ^ rows.card) ε := by
  have hc := positiveModerateSpectrumCover_card_budget rows M j.val
    ((layerTailDegree m + 2) * rows.card) hP hH
    (by positivity : (0 : ℝ) ≤ (2 * H) ^ rows.card) (Nat.cast_nonneg S.value) hε hε1
    (by simpa only [Fintype.card_coe] using
      allocatedPrincipalGridScale_cardinality B U basis hR S j i hactive hgrid hgamma hH hMN rows.card)
  simpa only [Fintype.card_coe] using hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedSupportedResidueSpectrum_tail
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {C ε : ℝ} {M : ℕ} (hC : 0 ≤ C) (hM : 0 < M)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    spectrumTail (positiveModerateSpectrumCover rows M j.val P (C / (2 * gamma)) S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 1) * rows.card)
        P (C / (2 * gamma)) (C ^ rows.card) ε))
      (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
        weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε := by
  have hP := ((allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP).one_le
  obtain ⟨hζ, hζ1, hacc⟩ := positiveModerateRetainedBias_spec j.val rows.card
    ((layerTailDegree m + 1) * rows.card) (V := C / (2 * gamma))
    hP (pow_nonneg hC _) hε hε1
  exact allocatedActiveResidueSpectrum_tail B U basis S j i hactive q hq r hsize hR
    A hA P hcP hsP hC (pow_nonneg hC _) hζ hζ1 hε.le hM hMK rows hrows hB
    (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card) hacc

theorem allocatedSupportedResidueSpectrum_absolute_cap
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C) (hM : 0 < M)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    (∑ k, ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤
        positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 1) * rows.card)
          P (C / (2 * gamma)) (C ^ rows.card) 1 + 1 := by
  have hP := ((allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP).one_le
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have ht := allocatedSupportedResidueSpectrum_tail B U basis hR S j i hactive q hq r hsize
    hgrid A hA P hcP hsP hC hM hMK rows hrows hB zero_lt_one le_rfl
  exact weightedPositiveModerateSpectrum_absolute_cap
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources M ((layerTailDegree m + 1) * rows.card) rows
    hP (div_nonneg hC (by positivity)) (pow_nonneg hC _) (Nat.cast_nonneg S.value)
    (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card) ht

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.QuarticIntegerTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_quartic_integer_translation_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (a b : QuarticReplicatedIndex → ℤ),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun i x => W.eval i (x + a)) (fun i x => W.eval i (x + b)) := by
  obtain ⟨C, hC, htranslate⟩ :=
    UnitVerticalObservable.exists_integer_translation_equivalence_budget 3
  refine ⟨C, hC, ?_⟩
  intro p W a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let U : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1))
      (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (W.multi.realSubgroup_top.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (W.multi.realSubgroup_top.symm ▸ hz) hL }
  have hI : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have E := htranslate W.model U (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hI a b
  have heval (i : Fin W.outputDim) (x : QuarticReplicatedIndex → ℤ) :
      U.observable i (QuotientGroup.mk
        (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x
          (W.multi.orbitToOrdinary W.orbit))) = W.eval i x := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  have hl : (fun i x => U.observable i (QuotientGroup.mk
      (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (x + a)
        (W.multi.orbitToOrdinary W.orbit)))) = (fun i x => W.eval i (x + a)) := by
    funext i x
    exact heval i (x + a)
  have hr : (fun i x => U.observable i (QuotientGroup.mk
      (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (x + b)
        (W.multi.orbitToOrdinary W.orbit)))) = (fun i x => W.eval i (x + b)) := by
    funext i x
    exact heval i (x + b)
  exact (congrArg₂ (fun f g : Fin W.outputDim → (QuarticReplicatedIndex → ℤ) → ℂ =>
    NativeIntegerVectorEquivalence 3 ((p + C) ^ C) f g) hl hr).mp E

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuarticCoordinateSlices
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open Module
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_quartic_frozen_affine_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (d : QuarticReplicatedIndex) (A : QuarticReplicatedIndex → Fin 4 → ℤ)
      (b : QuarticReplicatedIndex → ℤ) (out : Fin W.outputDim),
      (∀ k, A d k = 0) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        (fun x => W.eval out (integerAffineMap A b x))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_freezing_niltest (fun _ : QuarticReplicatedIndex => 1)
  refine ⟨C, hC, ?_⟩
  intro p W d A b out hA
  classical
  let S : Finset QuarticReplicatedIndex := Finset.univ.erase d
  have hcard : Fintype.card QuarticReplicatedIndex = 4 := by
    calc
      _ = ∑ j : Fin 2, mixedCorrelationDegree 3 j := replicatedIndex_card _
      _ = 4 := by rw [Fin.sum_univ_two]; rfl
  have hdegree : (∑ j ∈ S, (1 : ℕ)) = 3 := by simp [S, hcard]
  obtain ⟨t, n, ht, _hn, D, hD⟩ := hfreeze W S b out
  have ht3 : t = 3 := ht.trans hdegree
  rcases ht3 with rfl
  let K := W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 D.basis
  obtain ⟨T, _hTnorm, hT, _hzero, heval⟩ := hD
  let U := T.affinePullback (fun j k => A j.val k) (fun j => b j.val)
  have hU : U.ComplexityLE ((p + C) ^ C) := hT
  have hvalue (x : Fin 4 → ℤ) : U.eval x = W.eval out (integerAffineMap A b x) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, heval]
    apply congrArg (W.eval out)
    funext j
    by_cases hj : j ∈ S
    · simp [freezeCoordinates, hj, integerAffineMap]
    · have hjd : j = d := by simpa [S] using hj
      subst j
      simp [freezeCoordinates, hj, integerAffineMap, hA]
  let E : NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C) U.eval :=
    NativeIntegerExpansion.ofTest U hU (fun _ => rfl)
  have heq : U.eval = (fun x => W.eval out (integerAffineMap A b x)) := funext hvalue
  exact ⟨heq ▸ E⟩

theorem exists_quartic_scalar_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (out : Fin W.outputDim) (d : Fin 4) (c : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        (fun x => let z := Function.update x d c
          W.eval out (quarticInput (z 0) ![z 1, z 2, z 3]))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_quartic_frozen_affine_expansion
  refine ⟨C, hC, ?_⟩
  intro p W out d c
  let coord : QuarticReplicatedIndex → Fin 4 := fun j =>
    if j.1 = 0 then 0 else if j.2.val = 0 then 1 else if j.2.val = 1 then 2 else 3
  let index : Fin 4 → QuarticReplicatedIndex :=
    ![⟨0, ⟨0, by decide⟩⟩, quarticReplica 0, quarticReplica 1, quarticReplica 2]
  have hindex (k : Fin 4) : coord (index k) = k := by fin_cases k <;> rfl
  let A : QuarticReplicatedIndex → Fin 4 → ℤ := fun j k =>
    if coord j = d then 0 else if k = coord j then 1 else 0
  let b : QuarticReplicatedIndex → ℤ := fun j => if coord j = d then c else 0
  obtain ⟨E⟩ := hfreeze W (index d) A b out (by intro k; simp [A, hindex])
  have hmap (x : Fin 4 → ℤ) (j : QuarticReplicatedIndex) :
      integerAffineMap A b x j = (Function.update x d c) (coord j) := by
    by_cases hj : coord j = d <;> simp [integerAffineMap, A, b, hj, ite_mul]
  have heq (x : Fin 4 → ℤ) : integerAffineMap A b x =
      quarticInput ((Function.update x d c) 0)
        ![(Function.update x d c) 1, (Function.update x d c) 2,
          (Function.update x d c) 3] := by
    funext j
    rw [hmap]
    by_cases hj : j.1 = 0
    · simp [coord, quarticInput, hj]
    · by_cases hk : j.2.val = 0
      · simp [coord, quarticInput, hj, hk]
      · by_cases hl : j.2.val = 1 <;> simp [coord, quarticInput, hj, hk, hl]
  exact ⟨by simpa only [heq] using E⟩

theorem exists_quartic_kernel_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (i j : Fin W.outputDim) (d : Fin 4) (c : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 ((p + C) ^ C)
        (fun x => W.quarticAntisymmetric i j (Function.update x d c))) := by
  obtain ⟨A, _, hscalar⟩ := exists_quartic_scalar_coordinate_slice
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j d c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let e : Fin 4 → Fin 4 := ![1, 0, 2, 3]
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = 0 := rfl
  have he2 : e 2 = 2 := rfl
  have he3 : e 3 = 3 := rfl
  have hswap (x : Fin 4 → ℤ) : Function.update (fun k => x (e k)) (e d) c =
      fun k => (Function.update x d c) (e k) := by
    funext k
    fin_cases d <;> fin_cases k <;> rfl
  obtain ⟨L⟩ := hscalar W i d c
  obtain ⟨R⟩ := hscalar W j (e d) c
  have R' : NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 q
      (fun x => let z := Function.update x d c
        W.eval j (quarticInput (z 1) ![z 0, z 2, z 3])) := by
    have E : NativeIntegerExpansion (fun _ : Fin 4 => 1) 3 q
        (fun x => let z := Function.update (fun k => x (e k)) (e d) c
          W.eval j (quarticInput (z 0) ![z 1, z 2, z 3])) :=
      R.linearPullbackHom (fun k => ⟨⟨fun x => x (e k), rfl⟩, fun _ _ => rfl⟩)
    simpa only [hswap, he0, he1, he2, he3] using E
  obtain ⟨F⟩ := hmul hq L R'.conjugate
  have hcost : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨F.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubicRootPermutation
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicPairComponent (out : Fin W.outputDim × Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) : W.model.Niltest (fun _ : Fin 3 => 1) :=
  ((W.tensorPower 2).component ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2])).affinePullback
    (fun j l => if l = (if j.1 = 0 then h else if j.2.val = 0 then y else k) then 1 else 0)
    (fun j => if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift)

theorem cubicPairComponent_eval (out : Fin W.outputDim × Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) (n : Fin 3 → ℤ) :
    (W.cubicPairComponent out h y k shift).eval n =
      W.eval out.1 (cubicTrilinearInput (n h) (n y) (n k + shift)) *
        W.eval out.2 (cubicTrilinearInput (n h) (n y) (n k + shift)) := by
  let A : CubicReplicatedIndex → Fin 3 → ℤ := fun j l =>
    if l = (if j.1 = 0 then h else if j.2.val = 0 then y else k) then 1 else 0
  let b : CubicReplicatedIndex → ℤ := fun j =>
    if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift
  have hinput : integerAffineMap A b n = cubicTrilinearInput (n h) (n y) (n k + shift) := by
    funext j
    rcases j with ⟨j, a⟩
    fin_cases j <;> fin_cases a <;>
      simp [A, b, integerAffineMap, cubicTrilinearInput, ite_mul, add_comm]
  calc
    _ = ((W.tensorPower 2).component ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2])).eval
        (integerAffineMap A b n) :=
      Niltest.eval_affinePullback _ A b n
    _ = (W.tensorPower 2).eval ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2])
        (integerAffineMap A b n) := (W.tensorPower 2).component_eval _ _
    _ = ∏ a, W.eval ((tensorIndexEquiv W.outputDim 2).symm
        ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2]) a) (integerAffineMap A b n) :=
      W.tensorPower_eval 2 _ _
    _ = _ := by
      rw [Equiv.symm_apply_apply, Fin.prod_univ_two, hinput]
      rfl

theorem cubicPairComponent_complexity (out : Fin W.outputDim × Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) :
    (W.cubicPairComponent out h y k shift).ComplexityLE (tensorPowerBudget 2 p + 4) :=
  (W.tensorPower 2).component_complexity ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2])

theorem cubicPairComponent_vertical (out : Fin W.outputDim × Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : W.model.Space) :
    (W.cubicPairComponent out h y k shift).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (2 • W.vertical.frequency) z.coord : ℝ) : CircleFourier.Circle) *
          (W.cubicPairComponent out h y k shift).observable x := by
  exact (W.tensorPower 2).vertical.vertical ((tensorIndexEquiv W.outputDim 2) ![out.1, out.2])
    z (by
      change z ∈ W.multi.realSubgroup (fun _ : CubicReplicatedIndex => 1)
      rwa [W.multi.realSubgroup_top]) x

theorem cubicPairComponent_orbit_eq (out out' : Fin W.outputDim × Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) :
    (W.cubicPairComponent out h y k shift).orbit =
      (W.cubicPairComponent out' h y k shift).orbit := rfl

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicOriginalComponent (out : Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) : W.model.Niltest (fun _ : Fin 3 => 1) :=
  (W.component out).affinePullback
    (fun j l => if l = (if j.1 = 0 then h else if j.2.val = 0 then y else k) then 1 else 0)
    (fun j => if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift)

theorem cubicOriginalComponent_eval (out : Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) (n : Fin 3 → ℤ) :
    (W.cubicOriginalComponent out h y k shift).eval n =
      W.eval out (cubicTrilinearInput (n h) (n y) (n k + shift)) := by
  let A : CubicReplicatedIndex → Fin 3 → ℤ := fun j l =>
    if l = (if j.1 = 0 then h else if j.2.val = 0 then y else k) then 1 else 0
  let b : CubicReplicatedIndex → ℤ := fun j =>
    if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift
  have hinput : integerAffineMap A b n = cubicTrilinearInput (n h) (n y) (n k + shift) := by
    funext j
    rcases j with ⟨j, a⟩
    fin_cases j <;> fin_cases a <;>
      simp [A, b, integerAffineMap, cubicTrilinearInput, ite_mul, add_comm]
  calc
    _ = (W.component out).eval (integerAffineMap A b n) :=
      Niltest.eval_affinePullback _ A b n
    _ = W.eval out (integerAffineMap A b n) := W.component_eval _ _
    _ = _ := congrArg (W.eval out) hinput

theorem cubicOriginalComponent_complexity (out : Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) :
    (W.cubicOriginalComponent out h y k shift).ComplexityLE (p + 4) :=
  W.component_complexity out

theorem cubicOriginalComponent_vertical (out : Fin W.outputDim)
    (h y k : Fin 3) (shift : ℤ) (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : W.model.Space) :
    (W.cubicOriginalComponent out h y k shift).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (W.cubicOriginalComponent out h y k shift).observable x := by
  exact W.vertical.vertical out
    z (by
      change z ∈ W.multi.realSubgroup (fun _ : CubicReplicatedIndex => 1)
      rwa [W.multi.realSubgroup_top]) x

theorem cubicOriginalComponent_orbit_pair (out : Fin W.outputDim)
    (pair : Fin W.outputDim × Fin W.outputDim) (h y k : Fin 3) (shift : ℤ) :
    (W.cubicOriginalComponent out h y k shift).orbit =
      (W.cubicPairComponent pair h y k shift).orbit := rfl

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

def cubicPairBudget (p q : ℝ) : ℝ := 4 * (p + q + 1) + raisedNiltestBudget (p + q) + 6

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
  {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift)))

abbrev CubicPairAlgebra := ∀ k : Option (Fin 2), optionLieSpace V.L (fun _ : Fin 2 => W.L) k

noncomputable def cubicPairModels : ∀ k : Option (Fin 2),
    RationalFilteredNilmanifold (optionLieSpace V.L (fun _ : Fin 2 => W.L) k)
      (∑ _ : CubicReplicatedIndex, 1) (optionDimension V.dim (fun _ : Fin 2 => W.dim) k) :=
  optionFactors (V.model.raiseStep (by decide)) (fun _ : Fin 2 => W.model)

noncomputable def cubicPairTests :
    ∀ k, (V.cubicPairModels k).Niltest (fun _ : Fin 3 => 1)
  | none => (V.test.raiseStep (by decide)).conjugate
  | some k => ![(W.cubicPairComponent i 1 2 0 shift).conjugate,
      W.cubicPairComponent j 2 1 0 shift] k

noncomputable def cubicPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![-(2 • W.vertical.frequency), 2 • W.vertical.frequency] k

theorem cubicPairTests_eval (n : Fin 3 → ℤ) :
    (∏ k, (V.cubicPairTests k).eval n) =
      W.cubicAntisymmetricPair i j (n 1) (n 2) (n 0 + shift) * star (V.test.eval n) := by
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change (V.test.raiseStep (by decide : 2 ≤ ∑ _ : CubicReplicatedIndex, 1)).conjugate.eval n *
    ((W.cubicPairComponent i 1 2 0 shift).conjugate.eval n *
      (W.cubicPairComponent j 2 1 0 shift).eval n) = _
  rw [Niltest.eval_conjugate, Niltest.raiseStep_eval, Niltest.eval_conjugate,
    W.cubicPairComponent_eval, W.cubicPairComponent_eval]
  simp only [NativeMultidegreeNilcharacter.cubicAntisymmetricPair, star_mul]
  ring

theorem cubicPairTests_vertical (k : Option (Fin 2))
    (z : (V.cubicPairModels k).RealGroup)
    (hz : z ∈ (V.cubicPairModels k).filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : (V.cubicPairModels k).Space) :
    (V.cubicPairTests k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.cubicPairFrequencies k) z.coord : ℝ) : CircleFourier.Circle) *
          (V.cubicPairTests k).observable x := by
  cases k with
  | none =>
    exact V.test.conjugate.raiseStep_top_vertical
      (by decide : 2 < ∑ _ : CubicReplicatedIndex, 1) z hz x
  | some k =>
    fin_cases k
    · exact Niltest.conjugate_vertical _ _ (W.cubicPairComponent_vertical i 1 2 0 shift) z hz x
    · exact W.cubicPairComponent_vertical j 2 1 0 shift z hz x

include V in
theorem cubicPairBudget_six_le : 6 ≤ cubicPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  unfold cubicPairBudget raisedNiltestBudget
  nlinarith [sq_nonneg (p + q + 2)]

theorem cubicPairTests_complexity (k : Option (Fin 2)) :
    (V.cubicPairTests k).ComplexityLE (cubicPairBudget p q) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpq : 0 ≤ p + q := add_nonneg hp hq
  have hr : 0 ≤ raisedNiltestBudget (p + q) := hpq.trans (le_raisedNiltestBudget _)
  cases k with
  | none =>
    exact (V.test.raiseStep_complexity (by decide) hpq
      (V.complexity.mono (le_add_of_nonneg_left hp))).mono
        (by unfold cubicPairBudget; linarith)
  | some k =>
    have hcost : tensorPowerBudget 2 p + 4 ≤ cubicPairBudget p q := by
      unfold cubicPairBudget tensorPowerBudget
      norm_num
      linarith
    fin_cases k
    · exact (W.cubicPairComponent_complexity i 1 2 0 shift).mono hcost
    · exact (W.cubicPairComponent_complexity j 2 1 0 shift).mono hcost

end NativeSampleCorrelation
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_cubic_integer_translation_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (a b : CubicReplicatedIndex → ℤ),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun i x => W.eval i (x + a)) (fun i x => W.eval i (x + b)) := by
  obtain ⟨C, hC, htranslate⟩ :=
    UnitVerticalObservable.exists_integer_translation_equivalence_budget 2
  refine ⟨C, hC, ?_⟩
  intro p W a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let U : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
      (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (W.multi.realSubgroup_top.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (W.multi.realSubgroup_top.symm ▸ hz) hL }
  have hI : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have E := htranslate W.model U (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hI a b
  have heval (i : Fin W.outputDim) (x : CubicReplicatedIndex → ℤ) :
      U.observable i (QuotientGroup.mk
        (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x
          (W.multi.orbitToOrdinary W.orbit))) = W.eval i x := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  have hl : (fun i x => U.observable i (QuotientGroup.mk
      (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (x + a)
        (W.multi.orbitToOrdinary W.orbit)))) = (fun i x => W.eval i (x + a)) := by
    funext i x
    exact heval i (x + a)
  have hr : (fun i x => U.observable i (QuotientGroup.mk
      (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (x + b)
        (W.multi.orbitToOrdinary W.orbit)))) = (fun i x => W.eval i (x + b)) := by
    funext i x
    exact heval i (x + b)
  exact (congrArg₂ (fun f g : Fin W.outputDim → (CubicReplicatedIndex → ℤ) → ℂ =>
    NativeIntegerVectorEquivalence 2 ((p + C) ^ C) f g) hl hr).mp E

theorem exists_cubic_shifted_diagonal_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (shift : ℤ),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun out (x : Fin 2 → ℤ) => W.eval out (fun j => x j.1))
        (fun out x => W.eval out (cubicTrilinearInput (x 0) (x 1) (x 1 + shift))) := by
  obtain ⟨C, hC, htranslate⟩ := exists_cubic_integer_translation_equivalence
  refine ⟨C, hC, ?_⟩
  intro p W shift
  let b : CubicReplicatedIndex → ℤ := fun j =>
    if j.1 = 0 then 0 else if j.2.val = 0 then 0 else shift
  have E := (htranslate W 0 b).coordinatePullback (fun j => j.1)
  have hleft : (fun out (x : Fin 2 → ℤ) => W.eval out ((fun j => x j.1) + 0)) =
      (fun out x => W.eval out (fun j => x j.1)) := by
    funext out x
    rw [add_zero]
  have hright : (fun out (x : Fin 2 → ℤ) => W.eval out ((fun j => x j.1) + b)) =
      (fun out x => W.eval out (cubicTrilinearInput (x 0) (x 1) (x 1 + shift))) := by
    funext out x
    apply congrArg (W.eval out)
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;> simp [b, Pi.add_apply, cubicTrilinearInput]
  simpa only [hleft, hright] using E

theorem exists_cubic_mixed_shifted_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) p)
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) q),
      0 ≤ r → NativeIntegerVectorEquivalence 2 r M.eval (fun out x => W.eval out (fun j => x j.1)) →
      ∀ shift : ℤ, NativeIntegerVectorEquivalence 2 ((q + r + C) ^ C)
        M.eval (fun out x => W.eval out (cubicTrilinearInput (x 0) (x 1) (x 1 + shift))) := by
  obtain ⟨a, _, hshift⟩ := exists_cubic_shifted_diagonal_equivalence
  obtain ⟨b, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := X + (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((U + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p q r M W hr E shift
  have hq : 0 ≤ q := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let u := (q + r) + (q + r + a) ^ a
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hru : r ≤ u := by dsimp [u]; linarith [pow_nonneg (by positivity : 0 ≤ q + r + a) a]
  have hau : (q + a) ^ a ≤ u := by
    apply le_trans _ (le_add_of_nonneg_left (add_nonneg hq hr))
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hcost : (u + b) ^ b ≤ (q + r + C) ^ C := by
    simpa [X, U, u, Polynomial.eval₂_pow] using hbudget (q + r) (add_nonneg hq hr)
  exact (htrans hu (E.mono hru) ((hshift W shift).mono hau)
    (fun x => W.unit_eval _)).mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def cubicRoot {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) :
    NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) (tensorPowerBudget 9 p) :=
  (W.rationalDilation (1 / 3)).tensorPower 9

theorem cubicRoot_dim {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) :
    W.cubicRoot.dim = W.dim := rfl

theorem exists_explicit_cubic_root_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C) W.eval (tensorVector W.cubicRoot.eval 3) := by
  have hsum : (∑ _ : CubicReplicatedIndex, 1) = (3 : ℕ) := by decide
  have hpos : 1 ≤ ∑ _ : CubicReplicatedIndex, 1 := by rw [hsum]; norm_num
  obtain ⟨A, _, hdilation⟩ :=
    exists_dilation_degree_equivalence (fun _ : CubicReplicatedIndex => 1) hpos 3
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 30 * (X + 1) + X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hbound : (p + A) ^ A + 30 * (p + 1) + p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by linarith
  have hAr : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hdimBound : 3 * tensorPowerBudget 9 p ≤ (p + C) ^ C := by
    norm_num [tensorPowerBudget]
    linarith
  let V := W.rationalDilation (1 / 3)
  let R := V.tensorPower 9
  have hleft (i : Fin W.outputDim) (x : CubicReplicatedIndex → ℤ) :
      W.eval i x = integerDilationVector V.eval 3 i x :=
    (W.rationalDilation_eval_rescaled (1 / 3) 3 (by norm_num) i x).symm
  have hright (b : Fin 3 → Fin R.outputDim) (x : CubicReplicatedIndex → ℤ) :
      tensorVector R.eval 3 b x =
        signedTensorVector V.eval ((3 : ℤ) ^ ∑ _ : CubicReplicatedIndex, 1)
          (rootTensorIndex W.outputDim 3 (∑ _ : CubicReplicatedIndex, 1) hpos b) x := by
    exact V.tensorPower_tensor_eval 3 (∑ _ : CubicReplicatedIndex, 1) hpos b x
  have hdim : (Fintype.card (Fin 3 → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget 9 p) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) R.output_bound _
      _ = Real.exp (3 * tensorPowerBudget 9 p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (tensorPowerBudget 9 p) 3).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimBound
  have E := (hdilation V).of_coordinate_maps W.eval (tensorVector R.eval 3) id
    (rootTensorIndex W.outputDim 3 (∑ _ : CubicReplicatedIndex, 1) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr
  change NativeIntegerVectorEquivalence 2 ((p + C) ^ C) W.eval (tensorVector R.eval 3)
  simpa only [hsum, Nat.reduceSub] using E

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicCyclicDiagonalDerivative {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) : ℂ :=
  W.eval a.1 (fun _ => ((x 1).val : ℤ)) *
    star (W.eval a.2 (fun _ => ((x 0 + x 1).val : ℤ)))

noncomputable def cubicWrappedDiagonalDerivative (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0 - N))

noncomputable def cubicDiagonalWrapCoefficient (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval k (fun _ => x 1 + x 0) * star (W.eval j (fun _ => x 1 + x 0 - N))

theorem cubicWrappedDiagonalDerivative_norm (N : ℕ) (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.cubicWrappedDiagonalDerivative N a x‖ ≤ 1 := by
  simp only [cubicWrappedDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
    (W.norm_eval _ _)

theorem cubicDiagonalWrapCoefficient_norm (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.cubicDiagonalWrapCoefficient N j k x‖ ≤ 1 := by
  simp only [cubicDiagonalWrapCoefficient, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
    (W.norm_eval _ _)

theorem cubicWrappedDiagonalDerivative_resolution (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.cubicWrappedDiagonalDerivative N a x =
      ∑ k, W.cubicDiagonalWrapCoefficient N a.2 k x * W.cubicDiagonalDerivative (a.1, k) x := by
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
      simp only [cubicDiagonalWrapCoefficient, cubicDiagonalDerivative]
      ring

theorem cubicCyclicDiagonalDerivative_branches {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    W.cubicCyclicDiagonalDerivative a x =
      (1 - (cyclicCarry (x 0) (x 1) : ℂ)) *
          W.cubicDiagonalDerivative a (fun z => ((x z).val : ℤ)) +
        (cyclicCarry (x 0) (x 1) : ℂ) *
          W.cubicWrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) := by
  have hval := cyclic_representative_add (x 0) (x 1)
  have hlt := (x 0).val_lt
  by_cases hw : N ≤ (x 0).val + (x 1).val
  · have hcut : N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_true, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
      cubicCyclicDiagonalDerivative, cubicWrappedDiagonalDerivative]
    rw [hval, ite_eq_left hcut]
  · have hcut : ¬N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_false, Complex.ofReal_zero, sub_zero, zero_mul, one_mul, add_zero,
      cubicCyclicDiagonalDerivative, cubicDiagonalDerivative]
    rw [hval, ite_eq_right hcut, sub_zero]

theorem exists_cubicDiagonalWrapCoefficient_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (N : ℕ)
      (j k : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 ((p + C) ^ C)
        (W.cubicDiagonalWrapCoefficient N j k)) := by
  obtain ⟨C, hC, htranslate⟩ := exists_cubic_integer_translation_equivalence
  refine ⟨C, hC, ?_⟩
  intro p W N j k
  let A : CubicReplicatedIndex → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1 + x 0, map_zero' := by simp,
      map_add' := fun x y => by simp only [Pi.add_apply]; ring }
  obtain ⟨F⟩ := (htranslate W 0 (fun _ => -(N : ℤ))).expansion k j
  have H := F.linearPullbackHom A
  have heq : (fun x : Fin 2 → ℤ => W.eval k ((fun l => A l x) + 0) *
      star (W.eval j ((fun l => A l x) + fun _ => -(N : ℤ)))) =
      W.cubicDiagonalWrapCoefficient N j k := by
    funext x
    simp only [add_zero, cubicDiagonalWrapCoefficient, sub_eq_add_neg]
    rfl
  exact ⟨heq ▸ H⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem third_dilation_integer_representative {σ : Type*} [Fintype σ]
    {bound : σ → ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
    (x : σ → ℤ) (j : Fin W.outputDim) :
    (W.rationalDilation (1 / 3)).eval j (fun i => x i - ((x i : ZMod 3).val : ℤ)) =
      W.eval j (fun i => x i / 3) := by
  have hx : (fun i => x i - ((x i : ZMod 3).val : ℤ)) = (fun i => 3 * (x i / 3)) := by
    funext i
    rw [ZMod.val_intCast]
    omega
  rw [hx]
  exact W.rationalDilation_eval_rescaled (1 / 3) 3 (by norm_num) j _

theorem exists_cubic_third_dilation_pattern_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (a b c : Fin 2),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) =>
          (W.rationalDilation (1 / 3)).eval j (cubicTrilinearInput (x a) (x b) (x c)))
        (fun j x => W.eval j (cubicTrilinearInput (x a / 3) (x b / 3) (x c / 3))) := by
  obtain ⟨A, _, hshift⟩ := exists_cubic_integer_translation_equivalence
  obtain ⟨B, _, hresidue⟩ := exists_pairThirdIndicator_expansion
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + Polynomial.C B + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C D) ^ D + T + 9)
  refine ⟨C, hC, ?_⟩
  intro p W a b c
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let V := W.rationalDilation (1 / 3)
  let t : ℝ := (p + A) ^ A + B + p + 2
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hat : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hbt : (B : ℝ) ≤ t := by dsimp [t]; linarith
  have hbound : (t + D) ^ D + t + 9 ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (t + D) ^ D := by positivity
  have hpc : p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpc)
  refine ⟨hdim, hdim, ?_⟩
  intro i j
  let π : CubicReplicatedIndex → Fin 2 := fun k =>
    if k.1 = 0 then a else if k.2.val = 0 then b else c
  let inp := fun x : Fin 2 → ℤ => cubicTrilinearInput (x a) (x b) (x c)
  have hinput (x : Fin 2 → ℤ) : (fun k => x (π k)) = inp x := by
    funext k
    rcases k with ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> simp [π, inp, cubicTrilinearInput]
  let F (r : Fin 2 → ZMod 3) (x : Fin 2 → ℤ) :=
    V.eval i (inp x) * star (V.eval j (inp (fun k => x k - ((r k).val : ℤ))))
  have hF (r : Fin 2 → ZMod 3) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 t (F r)) := by
    obtain ⟨E⟩ := ((hshift V 0 (fun k => -((r (π k)).val : ℤ))).coordinatePullback π).expansion i j
    have hr (x : Fin 2 → ℤ) :
        (fun k => x (π k)) + (fun k => -((r (π k)).val : ℤ)) =
          inp (fun k => x k - ((r k).val : ℤ)) := by
      calc
        _ = (fun k => x (π k) - ((r (π k)).val : ℤ)) := by
          funext k
          simp only [Pi.add_apply, sub_eq_add_neg]
        _ = _ := hinput (fun k => x k - ((r k).val : ℤ))
    have heq : (fun x : Fin 2 → ℤ => V.eval i ((fun k => x (π k)) + 0) *
        star (V.eval j ((fun k => x (π k)) + (fun k => -((r (π k)).val : ℤ))))) = F r := by
      funext x
      rw [add_zero, hr, hinput]
    exact ⟨heq ▸ E.mono hat⟩
  have hterm (r : Fin 2 → ZMod 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2
      ((t + D) ^ D) (fun x => pairThirdIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hresidue r)).mono hbt) (Classical.choice (hF r))
  have hcoeff : (∑ _ : Fin 2 → ZMod 3, ‖(1 : ℂ)‖) ≤ Real.exp 9 := by
    simpa using card_pairThird_le_exp
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hterm r)) (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 9) card_pairThird_le_exp hcoeff
  have hrep (x : Fin 2 → ℤ) :
      V.eval j (inp (fun k => x k - ((x k : ZMod 3).val : ℤ))) =
        W.eval j (inp (fun k => x k / 3)) := by
    have hminus : inp (fun k => x k - ((x k : ZMod 3).val : ℤ)) =
        (fun k => inp x k - ((inp x k : ZMod 3).val : ℤ)) := by
      funext k
      rcases k with ⟨k, l⟩
      fin_cases k <;> fin_cases l <;> rfl
    have hdiv : inp (fun k => x k / 3) = (fun k => inp x k / 3) := by
      funext k
      rcases k with ⟨k, l⟩
      fin_cases k <;> fin_cases l <;> rfl
    rw [hminus, hdiv]
    exact W.third_dilation_integer_representative (inp x) j
  have heq : (fun x => ∑ r : Fin 2 → ZMod 3, (1 : ℂ) * (pairThirdIndicator r x * F r x)) =
      (fun x => V.eval i (inp x) * star (W.eval j (inp (fun k => x k / 3)))) := by
    funext x
    let r : Fin 2 → ZMod 3 := fun k => (x k : ZMod 3)
    rw [Finset.sum_eq_single r]
    · simp only [pairThirdIndicator, r, ite_true, one_mul, F, hrep]
    · intro z _ hz
      have hne : (fun k => (x k : ZMod 3)) ≠ z := fun h => hz h.symm
      simp only [pairThirdIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  rw [heq] at S
  exact ⟨S.mono (by linarith)⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_third_dilation_last_slots_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) = W.eval i x) →
      ∀ a b c : Fin 2, NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) =>
          (W.rationalDilation (1 / 3)).eval j (cubicTrilinearInput (x a) (x b) (x c)))
        (fun j x => (W.rationalDilation (1 / 3)).eval j (cubicTrilinearInput (x a) (x c) (x b))) := by
  obtain ⟨A, _, hcompare⟩ := exists_cubic_third_dilation_pattern_equivalence
  obtain ⟨B, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W hsymm a b c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hu : 0 ≤ (p + A) ^ A := by positivity
  have heq : (fun j (x : Fin 2 → ℤ) => W.eval j (cubicTrilinearInput (x a / 3) (x b / 3) (x c / 3))) =
      (fun j x => W.eval j (cubicTrilinearInput (x a / 3) (x c / 3) (x b / 3))) := by
    funext j x
    exact W.eval_cubicTrilinearInput_swap hsymm j _ _ _
  have F : NativeIntegerVectorEquivalence 2 ((p + A) ^ A)
      (fun j (x : Fin 2 → ℤ) => W.eval j (cubicTrilinearInput (x a / 3) (x b / 3) (x c / 3)))
      (fun j x => (W.rationalDilation (1 / 3)).eval j (cubicTrilinearInput (x a) (x c) (x b))) := by
    rw [heq]
    exact (hcompare W a c b).symm
  have H := htrans hu (hcompare W a b c) F (fun x => W.unit_eval _)
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact H.mono hcost

theorem exists_cubic_root_last_slots_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) = W.eval i x) →
      ∀ a b c : Fin 2, NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) => W.cubicRoot.eval j (cubicTrilinearInput (x a) (x b) (x c)))
        (fun j x => W.cubicRoot.eval j (cubicTrilinearInput (x a) (x c) (x b))) := by
  obtain ⟨A, _, hthird⟩ := exists_third_dilation_last_slots_equivalence
  obtain ⟨B, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_power_budget 9
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W hsymm a b c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hu : 0 ≤ (p + A) ^ A := by positivity
  have H := htensor hu (hthird W hsymm a b c)
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have E := H.mono hcost
  have houtput : (W.rationalDilation (1 / 3)).outputDim = W.outputDim := rfl
  have hdim : (Fintype.card (Fin W.cubicRoot.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    rw [Fintype.card_fin]
    change ((W.outputDim ^ 9 : ℕ) : ℝ) ≤ _
    simpa only [Fintype.card_fun, Fintype.card_fin, houtput] using E.left_dimension
  apply E.of_coordinate_maps _ _ (tensorIndexEquiv W.outputDim 9).symm
    (tensorIndexEquiv W.outputDim 9).symm _ _ hdim hdim (le_refl _)
  · intro j x
    rfl
  · intro j x
    rfl

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedNarrowSpatialLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Matrix

noncomputable def splitPhysicalSpatialInputScale (G N : Type*)
    (H T : ℝ) (Q : N → ℝ) : Option (G ⊕ N) → ℝ
  | none => H
  | some (.inl _) => T
  | some (.inr j) => Q j

theorem splitPhysicalSpatialInputScale_pos (G N : Type*)
    {H T : ℝ} {Q : N → ℝ} (hH : 0 < H) (hT : 0 < T) (hQ : ∀ j, 0 < Q j) :
    ∀ k, 0 < splitPhysicalSpatialInputScale G N H T Q k := by
  rintro (_ | (g | j))
  · exact hH
  · exact hT
  · exact hQ j

theorem splitPhysicalSpatialInputScale_reindex (G N : Type*)
    (H T : ℝ) (Q : N → ℝ) :
    splitPhysicalSpatialInputScale G N H T Q ∘ physicalSpatialSplitEquiv G N =
      Sum.elim (anisotropicSpatialScale G H T) Q := by
  funext j
  cases j with
  | inl j => cases j <;> rfl
  | inr j => rfl

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α]
variable (c : LayerSamplerVariables G I n B → ℤ)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "principal" => PrincipalTupleIndex B (layerSamplerDegree I n)
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

theorem allocatedPhysicalCube_split_width_law {H T : ℝ}
    (Q : principal → ℝ) (hH : 0 < H) (hT : 0 < T) (hQ : ∀ j, 0 < Q j) :
    smoothMatrixImagePMF (physicalCubeCoefficient root dirs)
      (splitPhysicalSpatialInputScale G principal H T Q)
      (splitPhysicalSpatialInputScale_pos G principal hH hT hQ) =
      anisotropicSpatialOutputLaw ker (scalarCubeDifferenceMatrix x) cols H T Q hH hT hQ := by
  have h := smoothMatrixImagePMF_reindex (physicalCubeCoefficient root dirs)
    (physicalSpatialSplitEquiv G principal)
    (splitPhysicalSpatialInputScale G principal H T Q)
    (splitPhysicalSpatialInputScale_pos G principal hH hT hQ)
  rw [allocatedPhysicalCube_split] at h
  simpa only [splitPhysicalSpatialInputScale_reindex, anisotropicSpatialOutputLaw] using h.symm

variable [DecidableEq α] [DecidableEq G]

theorem allocatedPhysicalCube_narrow_error (selection : α ↪ G) {M : ℕ}
    {H T W κ C₀ ρ ξ : ℝ} (hH : 0 < H) (hT : 0 < T) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hWT : W * T ≤ H) (hWC : W ≤ C₀) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hscaleH : ρ ≤ H) (hscaleQ : ρ ≤ ξ * T)
    (hmesh : anisotropicSpatialMeshThreshold selection principal C₀ ≤ ρ) :
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    ∀ v, |(∏ i, physicalSpatialOutputScale α H T S.value i) *
        (smoothMatrixImagePMF (physicalCubeCoefficient root dirs)
          (splitPhysicalSpatialInputScale G principal H T (fun _ => ξ * T))
          (splitPhysicalSpatialInputScale_pos G principal hH hT (fun _ => mul_pos hξ hT)) v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection) cols)
        (physicalSpatialOutputScale α H T S.value)
        (anisotropicSpatialKernelDensity selection ker (scalarCubeDifferenceMatrix x) hp H T S.value
          hH hT (Nat.cast_pos.mpr S.positive)) v| ≤
      anisotropicSpatialError selection principal M κ C₀ ρ ξ := by
  classical
  intro hp
  have hrall (k) : |(root k : ℝ)| ≤ W :=
    (allocatedPhysicalCube_root_budget B U basis S c x y k).trans hbudget
  have hr (g) : |(ker g : ℝ)| * T ≤ H :=
    (mul_le_mul_of_nonneg_right (hrall (.inl g)) hT.le).trans hWT
  have hrC (g) : |(ker g : ℝ)| ≤ C₀ := (hrall (.inl g)).trans hWC
  have hcols : ∀ i j, |(cols i j : ℝ)| * (ξ * T) ≤
      ξ * physicalSpatialOutputScale α H T S.value i := by
    rintro (i | i) j
    · change |(root (.inr j) : ℝ)| * (ξ * T) ≤ ξ * H
      calc
        _ = ξ * (|(root (.inr j) : ℝ)| * T) := by ring
        _ ≤ ξ * H := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (hrall (.inr j)) hT.le).trans hWT) hξ.le
    · change |(dirs i (.inr j) : ℝ)| * (ξ * T) ≤ ξ * ((S.value : ℝ) * T)
      calc
        _ ≤ (S.value : ℝ) * (ξ * T) := mul_le_mul_of_nonneg_right
          (allocatedPhysicalCube_directions_bound B U basis S x y i (.inr j)) (mul_pos hξ hT).le
        _ = _ := by ring
  have hscaleT : ρ ≤ T := hscaleQ.trans (mul_le_of_le_one_left hT.le hξ1)
  rw [allocatedPhysicalCube_split_width_law B U basis S c x y]
  exact goodScalarKernelTuple_anisotropic_error S.positive selection x ker cols (fun _ => ξ * T)
    hH hT hκ hρ hx hC₀ hLC hr hrC (fun _ => mul_pos hξ hT) hξ.le hξ1 hcols
    hscaleH hscaleT (fun _ => hscaleQ) hmesh

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedReferenceWindowTest
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem smoothPhysicalResidue_window_expectation {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ)
    (Q : Option K × X → ℝ) (hQ : ∀ z, 0 < Q z)
    (window : Finset (X → (Unit ⊕ α) → ℤ))
    (hwindow : centeredPhysicalCubeWindow root D Q ⊆ window)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) :
    (∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
      φ (physicalCubeResidueCoordinates root D base residue q z)) =
    ∑ v ∈ window, (((smoothProductPMF Q hQ).map (centeredPhysicalCubeMap root D) v).toReal : ℂ) *
      φ (physicalResidueReconstruction root D base residue q v) := by
  classical
  have h := pmf_image_finite_expectation (smoothProductPMF Q hQ)
    (rectangularWeightIndices 0 Q 1) (smoothProductPMF_toReal_zero_off Q hQ)
    (centeredPhysicalCubeMap root D) window
    (fun z hz => hwindow (centeredPhysicalCubeMap_mem_window root D Q z hz))
    (fun v => φ (physicalResidueReconstruction root D base residue q v))
  simpa only [physicalResidueReconstruction_centered] using h

theorem physicalCenteredResidueMixture_window_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d)
    (cells : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (window : Finset (X → (Unit ⊕ α) → ℤ))
    (hwindow : centeredPhysicalCubeWindow root D (residueProfileWidth q V) ⊆ window)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E Z : ℝ} (hA : 0 < A) (hZ : 0 < Z)
    (he : ∀ v ∈ window,
      ‖((A * (((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV)).map (centeredPhysicalCubeMap root D)) v).toReal : ℝ) : ℂ) -
        ψ v‖ ≤ E) :
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let F := fun a : cells => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
          φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q a.val) q z)) /
          (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      (∑ a : cells, selectedResidueCellWeight q cells V a *
        ((E / A) * ∑ v ∈ window, ‖φ (F a v)‖)) / Z := by
  classical
  intro Q hQ F
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (selectedResidueCellWeight_nonneg q cells V a)]
  apply mul_le_mul_of_nonneg_left _ (selectedResidueCellWeight_nonneg q cells V a)
  have h := pmf_image_finite_test_error (smoothProductPMF Q hQ)
    (rectangularWeightIndices 0 Q 1) (smoothProductPMF_toReal_zero_off Q hQ)
    (centeredPhysicalCubeMap root D) window
    (fun z hz => hwindow (centeredPhysicalCubeMap_mem_window root D Q z hz)) ψ
    (fun v => φ (F a v)) hA he
  simpa only [F, physicalResidueReconstruction_centered] using h

theorem physicalSelectedResidue_window_site_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d)
    (cells : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V z)
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (window : Finset (X → (Unit ⊕ α) → ℤ))
    (hwindow : centeredPhysicalCubeWindow root D (residueProfileWidth q V) ⊆ window)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E Z B : ℝ}
    (hA : 0 < A) (hZ : 0 < Z) (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B)
    (he : ∀ v ∈ window,
      ‖((A * (((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV)).map (centeredPhysicalCubeMap root D)) v).toReal : ℝ) : ℂ) -
        ψ v‖ ≤ E) :
    let F := fun a : cells => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      (B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : Option K × X, (q z.2 : ℝ) / V z)) / Z +
      (∑ a : cells, selectedResidueCellWeight q cells V a *
        ((E / A) * ∑ v ∈ window, ‖φ (F a v)‖)) / Z := by
  intro F
  have hrec := physicalSelectedResidue_recenter_test root D base q hq cells V hV hmass hlarge φ hB hφ hZ
  have hsite := physicalCenteredResidueMixture_window_error root D base q hq cells V hV window hwindow ψ φ hA hZ he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hrec hsite)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators NNReal

theorem canonicalVectorSpatialSiteApprox_shift_error {D I J N : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N]
    (s : I ↪ J) (root : J → ℤ) (M : Matrix I J ℤ)
    (hpivot : (selectedSpatialPivot root M s).det ≠ 0)
    (C R : D → Matrix (Unit ⊕ I) N ℤ) (H T : D → ℝ)
    {W L κ E δ b r : ℝ} (hH : ∀ d, 0 < H d) (hT : ∀ d, 0 < T d)
    (hW : 0 ≤ W) (hL : 0 < L) (hL1 : 1 ≤ L) (hκ : 0 < κ)
    (hscale : ∀ d, H d = (1 + W) * T d)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) (hM : ∀ i j, |(M i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (M i (s j) : ℝ) / L)).det|)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root M s) (selectedSpatialFreeColumns root M s))
    (q : D → ℕ) (hq : ∀ d, 0 < q d) (residue : D → N → ℤ)
    (hresidue : ∀ d j, |(residue d j : ℝ)| ≤ q d)
    (hCR : ∀ d, integerResidueMatrix (C d) (q d * m) = integerResidueMatrix (R d) (q d * m))
    (hδ : 0 ≤ δ)
    (hmove : ∀ d i, (∑ j, |((C d i j - R d i j : ℤ) : ℝ)|) ≤ δ * H d)
    (mass : D → ((Unit ⊕ I) → ℤ) → ℝ) (hE : 0 ≤ E) (hb : 0 < b) (hr : 0 < r)
    (hmass : ∀ d v, |mass d v -
      maskedIntegerImageDensity (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d))
        (physicalSpatialOutputScale I (H d) (T d) L)
        (anisotropicSpatialKernelDensity s root M hpivot (H d) (T d) L (hH d) (hT d) hL) v| ≤ E)
    (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ b) :
    let G := (m : ℝ) ^ Fintype.card (Unit ⊕ I)
    let f := canonicalSpatialSiteDensity s root M hpivot W L hW hL
    let shift := fun d => residueMatrixShift (C d) (R d) (q d) (residue d)
    let E' := E + G * (anisotropicSpatialDensityLip s κ * (1 + W)) * δ
    ‖((∏ d, mass d (v d - shift d) : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (liftResidueMatrix (integerResidueMatrix (R d) m)))
        m f (H d) b r (v d)‖ ≤
      Fintype.card D * (E' + 4 * G * (anisotropicSpatialDensityLip s κ * (1 + W)) * r) *
        (1 + G * anisotropicSpatialDensityCap s κ + E') ^ Fintype.card D := by
  intro G f shift E'
  have hpfull (d : D) : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (R d)) := by
    rw [pivotFullImage_split]
    exact hp.trans le_sup_left
  have hi (d : D) :
      ((pivotFullImage (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (R d))).toAddSubgroup.index : ℝ) ≤ G := by
    dsimp only [G]
    exact_mod_cast residueLatticeImage_index_le _ m (hpfull d)
  have hreg := canonicalSpatialSiteDensity_bounds s root M hpivot hW hL hL1 hκ hroot hM hminor
  have he (d : D) (w : (Unit ⊕ I) → ℤ) : |mass d w -
      maskedIntegerImageDensity (selectedSpatialPivot root M s)
        (Matrix.fromCols (selectedSpatialFreeColumns root M s) (C d)) (fun _ => H d) f w| ≤ E := by
    have h := hmass d w
    rw [anisotropicSpatial_mask_canonical s root M hpivot _ (hH d) (hT d) hW hL (hscale d)] at h
    exact h
  have h := refinedResidue_shifted_site_error _ _ C R m hp q hq residue hresidue hCR
    (fun _ => f) (fun _ => hreg.2) H hH mass (by positivity)
    (anisotropicSpatialDensityCap_nonneg s hκ.le) hE hδ hb hr hi
    (fun _ => hreg.1) he hmove v hv
  have hid (d : D) := congrFun (spatialSiteApprox_eq_residue (selectedSpatialPivot root M s)
    (selectedSpatialFreeColumns root M s) (R d) m hp f (H d) b r) (v d)
  simpa only [hid, NNReal.coe_mul,
    Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg s hκ.le),
    Real.coe_toNNReal _ (by linarith : 0 ≤ 1 + W)] using h

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem smoothPhysicalResidue_reference_window_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ d, 0 < q d) (modulus : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * modulus) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * modulus))
    (Q : Option K × X → ℝ) (hQ : ∀ z, 0 < Q z)
    (window : Finset (X → (Unit ⊕ α) → ℤ))
    (hwindow : ∀ v ∈ centeredPhysicalCubeWindow root D Q,
      v + physicalResidueOffsetShift root root₀ D D₀ r q ∈ window)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E : ℝ} (hA : 0 < A)
    (he : ∀ v ∈ window,
      ‖((A * (((smoothProductPMF Q hQ).map (centeredPhysicalCubeMap root D))
        (v - physicalResidueOffsetShift root root₀ D D₀ r q)).toReal : ℝ) : ℂ) - ψ v‖ ≤ E) :
    ‖(∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
        φ (physicalCubeResidueCoordinates root D base r q z)) -
      ∑ v ∈ window, (ψ v / (A : ℂ)) *
        φ (physicalResidueReconstruction root₀ D₀ base r q v)‖ ≤
      (E/A) * ∑ v ∈ window, ‖φ (physicalResidueReconstruction root₀ D₀ base r q v)‖ := by
  classical
  have h := pmf_image_shifted_finite_test_error (smoothProductPMF Q hQ)
    (rectangularWeightIndices 0 Q 1) (smoothProductPMF_toReal_zero_off Q hQ)
    (centeredPhysicalCubeMap root D) (physicalResidueOffsetShift root root₀ D D₀ r q)
    window (fun z hz => hwindow _ (centeredPhysicalCubeMap_mem_window root D Q z hz)) ψ
    (fun v => φ (physicalResidueReconstruction root₀ D₀ base r q v)) hA he
  simpa only [← physicalResidueReconstruction_offset_shift root root₀ D D₀ base r q hq modulus hres,
    physicalResidueReconstruction_centered] using h

theorem physicalCenteredResidueMixture_reference_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ d, 0 < q d) (modulus : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * modulus) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * modulus))
    (cells : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (window : Finset (X → (Unit ⊕ α) → ℤ))
    (hwindow : ∀ a : cells, ∀ v ∈ centeredPhysicalCubeWindow root D (residueProfileWidth q V),
      v + physicalResidueOffsetShift root root₀ D D₀ (boundedColumnResidueRepresentative q a.val) q ∈ window)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E Z : ℝ} (hA : 0 < A) (hZ : 0 < Z)
    (he : ∀ a : cells, ∀ v ∈ window,
      ‖((A * (((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV)).map (centeredPhysicalCubeMap root D))
          (v - physicalResidueOffsetShift root root₀ D D₀
            (boundedColumnResidueRepresentative q a.val) q)).toReal : ℝ) : ℂ) - ψ v‖ ≤ E) :
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let F := fun a : cells => physicalResidueReconstruction root₀ D₀ base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
          φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q a.val) q z)) /
          (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      (∑ a : cells, selectedResidueCellWeight q cells V a *
        ((E/A) * ∑ v ∈ window, ‖φ (F a v)‖)) / Z := by
  classical
  intro Q hQ F
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (selectedResidueCellWeight_nonneg q cells V a)]
  exact mul_le_mul_of_nonneg_left
    (smoothPhysicalResidue_reference_window_error root root₀ D D₀ base
      (boundedColumnResidueRepresentative q a.val) q hq modulus hres Q hQ window
      (hwindow a) ψ φ hA (he a)) (selectedResidueCellWeight_nonneg q cells V a)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

omit [DecidableEq α] in
theorem allocatedTrimmedSpatial_reference_window
    (u : PrincipalAxisTuples (α := α) grid sides)
    (w w₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    {X : Type*} [Fintype X] (N q : X → ℕ)
    (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (r : Option vars × X → ℤ) (hr : ∀ k d, |(r (k,d) : ℝ)| ≤ q d)
    (period modulus : ℕ) (hdiv : ∀ d, q d * period ∣ modulus)
    (hlabel : principalResidueLabel modulus w = principalResidueLabel modulus w₀)
    (hsmall : ∀ d, 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ trimmedSpatialRootScale τ N q d)
    (v : X → (Unit ⊕ α) → ℤ)
    (hv : v ∈ centeredPhysicalCubeWindow
      (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w))
      (residueProfileWidth q (trimmedSpatialWidths (K := vars) W τ N))) :
    v + physicalResidueOffsetShift
      (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w))
      (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w₀))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w₀)) r q ∈
      spatialWindow (trimmedSpatialRootScale τ N q) 4 := by
  let H := trimmedSpatialRootScale τ N q
  let shift := physicalResidueOffsetShift
    (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w))
    (allocatedPhysicalCubeRoot B U basis S c x (principalAxisJoin grid u w₀))
    (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w))
    (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u w₀)) r q
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hbound := (allocatedPhysicalResidue_offset_shift B U basis S c x u w w₀
    (0 : X → ℤ) r q hq period modulus hdiv hlabel hr).2.2
  have hs : shift ∈ spatialWindow H 1 := by
    have hcoord : ∀ d i, |(shift d i : ℝ)| ≤ H d * (1/2) := by
      intro d i
      have h := hbound d i
      have hh := hsmall d
      change |(shift d i : ℝ)| ≤ _ at h
      change 2 * _ ≤ H d at hh
      linarith
    have h := spatialWindow_of_coordinate_bound H (fun d => (hH d).le)
      (by norm_num : (0 : ℝ) ≤ 1/2) shift hcoord
    norm_num only at h
    exact h
  have hv' : v ∈ spatialWindow H 3 :=
    (mem_spatialWindow_scaled_iff H hH 3 v).mpr
      (allocatedTrimmedSpatial_window_bound B U basis S c x (principalAxisJoin grid u w)
        N q hN hq hW hτ hbudget v hv)
  have h := spatialWindow_add H hv' hs
  norm_num only at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "refcols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y₀
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

omit [DecidableEq G] [Fintype α] [DecidableEq α] in
include x in
theorem allocatedPrincipalColumns_difference_sum_bound (i : Unit ⊕ α) :
    (∑ j, |((cols i j - refcols i j : ℤ) : ℝ)|) ≤
      Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
        (2 * allocatedPhysicalEntryBudget B U basis S c) := by
  have hentry (z : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) (j) :
      |(principalSpatialColumns (fun j => c (Sum.inr j)) id z i j : ℝ)| ≤
        allocatedPhysicalEntryBudget B U basis S c := by
    rw [← allocatedPhysicalCube_principal_columns B U basis S c x z i j]
    exact allocatedPhysicalCube_coefficient_entry_bound B U basis S c x z i (some (Sum.inr j))
  calc
    _ ≤ ∑ _j : PrincipalTupleIndex B (layerSamplerDegree I n),
        2 * allocatedPhysicalEntryBudget B U basis S c := by
      apply Finset.sum_le_sum
      intro j _
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [hentry y j, hentry y₀ j])
    _ = _ := by simp

theorem allocatedTrimmedSpatial_shifted_vector_site_error (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ δ b r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hprincipalRoot : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * (1 + W))
    (hprincipalDir : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * S.value)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (residue : Option vars × X → ℤ) (hresidue : ∀ k d, |(residue (k,d) : ℝ)| ≤ q d)
    (hCR : ∀ d, integerResidueMatrix cols (q d * modulus) =
      integerResidueMatrix refcols (q d * modulus))
    (hδ : 0 ≤ δ)
    (hmove : ∀ d i, (∑ j, |((cols i j - refcols i j : ℤ) : ℝ)|) ≤
      δ * trimmedSpatialRootScale τ N q d)
    (hb : 0 < b) (hr : 0 < r) (v : X → (Unit ⊕ α) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / trimmedSpatialRootScale τ N q d| ≤ b) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := trimmedSpatialWidths (K := vars) W τ N
    let hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let E := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let shift := physicalResidueOffsetShift root (allocatedPhysicalCubeRoot B U basis S c x y₀)
      dirs (allocatedPhysicalCubeDirections B U basis S x y₀) residue q
    let E' := E + G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * δ
    ‖(((∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i) *
        (((smoothProductPMF Q hQ).map (fun z d => physicalCubeCoefficient root dirs *ᵥ
          (fun k => z (k, d)))) (v - shift)).toReal : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix refcols modulus))) modulus f (H d) b r (v d)‖ ≤
      Fintype.card X * (E' + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
        (1 + G₀ * anisotropicSpatialDensityCap selection κ + E') ^ Fintype.card X := by
  classical
  intro H T V hV Q hQ hpivot f E G₀ shift E'
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h : |(ker g : ℝ)| ≤ W :=
      (allocatedPhysicalCube_root_budget B U basis S c x y (.inl g)).trans hbudget
    linarith
  have hD (i : α) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U basis S x y i (.inl g)
  have hminor : κ ≤ |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) /
      (S.value : ℝ))).det| := by
    change κ ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hE : 0 ≤ E := anisotropicSpatialError_nonneg selection _ M hκ.le
    (zero_le_one.trans hC₀) hρ.le hξ0
  have hpoint (d) := allocatedTrimmedSpatial_kernel_error B U basis S c x y selection N q d hN hq
    hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ0 hξ1 hprincipalRoot hprincipalDir (hsize d) hmesh
  have hshift : shift = fun d => residueMatrixShift cols refcols (q d)
      (fun j => residue (some (Sum.inr j), d)) :=
    allocatedPhysicalResidue_shift_principal B U basis S c x y y₀ residue q
  rw [hshift, smoothProductPMF_matrix_image_scaled]
  exact canonicalVectorSpatialSiteApprox_shift_error selection ker (scalarCubeDifferenceMatrix x) hpivot
    (fun _ => cols) (fun _ => refcols) H T hH hT hW (Nat.cast_pos.mpr S.positive)
    (by exact_mod_cast S.positive) hκ (fun d => trimmedSpatial_scale_ratio hW N q d)
    hroot hD hminor modulus hperiod q hq (fun d j => residue (some (Sum.inr j), d))
    (fun d j => hresidue (some (Sum.inr j)) d) hCR hδ hmove _ hE hb hr hpoint v hv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (w w₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "y" => principalAxisJoin grid u w
local notation "y₀" => principalAxisJoin grid u w₀

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "refcols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y₀
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "root₀" => allocatedPhysicalCubeRoot B U basis S c x y₀
local notation "dirs₀" => allocatedPhysicalCubeDirections B U basis S x y₀

theorem allocatedTrimmedSpatial_reference_site_test (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ δ r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hprincipalRoot : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * (1 + W))
    (hprincipalDir : ∀ j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) ≤
      ξ * S.value)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ τ * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (refined : ℕ) (hdiv : ∀ d, q d * modulus ∣ refined)
    (hlabel : principalResidueLabel refined w = principalResidueLabel refined w₀)
    (hδ : 0 ≤ δ)
    (hρshift : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ ρ)
    (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c) ≤ δ * ρ)
    (hr : 0 < r) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (trimmedSpatialWidths W τ N) z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {Cφ Z : ℝ}
    (hCφ : 0 ≤ Cφ) (hφ : ∀ v, ‖φ v‖ ≤ Cφ) (hZ : 0 < Z) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := trimmedSpatialWidths (K := vars) W τ N
    let hV := trimmedSpatialWidths_pos (K := vars) hW hτ N hN
    let _Q := residueProfileWidth q V
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ d,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix refcols modulus))) modulus f (H d) 4 r (v d)
    let A := ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * δ
    let E := Fintype.card X * (E₁ + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
      (1 + G₀ * anisotropicSpatialDensityCap selection κ + E₁) ^ Fintype.card X
    let Cwin := 9 ^ Fintype.card (X × (Unit ⊕ α)) *
      (((1 + W) / (S.value : ℝ)) ^ Fintype.card α) ^ Fintype.card X
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction root₀ dirs₀ base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root dirs base z)) / (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      Cφ * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option vars × X) / ρ + E * Cwin) / Z := by
  classical
  intro H T V hV Q hpivot f ψ A E₀ G₀ E₁ E Cwin window F
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hshiftSmall (d) : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ H d :=
    hρshift.trans (trimmedSpatial_scale_lower hW hρ.le N q d (hq d) (hsize d)).1
  have hmoveSmall (d) : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c) ≤ δ * H d :=
    hρmove.trans (mul_le_mul_of_nonneg_left
      (trimmedSpatial_scale_lower hW hρ.le N q d (hq d) (hsize d)).1 hδ)
  have hA : 0 < A := Finset.prod_pos (fun d _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos α (hH d) (hT d) (Nat.cast_pos.mpr S.positive) i))
  have hCR (d) : integerResidueMatrix cols (q d * modulus) =
      integerResidueMatrix refcols (q d * modulus) := by
    apply integerResidueMatrix_reduce _ _ (hdiv d)
    rw [principalSpatialColumns_join_residue, principalSpatialColumns_join_residue, hlabel]
  have hphysical (d) : integerResidueMatrix (physicalCubeCoefficient root dirs) (q d * modulus) =
      integerResidueMatrix (physicalCubeCoefficient root₀ dirs₀) (q d * modulus) :=
    integerResidueMatrix_reduce _ _ (hdiv d)
      (allocatedPhysicalCube_residue_of_principal_label B U basis S c x u w w₀ refined hlabel)
  have hrep (a : cells) (k) (d) :
      |(boundedColumnResidueRepresentative q a.val (k,d) : ℝ)| ≤ q d := by
    have h := boundedColumnResidueRepresentative_bounds q hq a.val (k,d)
    rw [abs_of_nonneg (by exact_mod_cast h.1 :
      (0 : ℝ) ≤ boundedColumnResidueRepresentative q a.val (k,d))]
    exact_mod_cast h.2.le
  have hwindow (a : cells) (v) (hv : v ∈ centeredPhysicalCubeWindow root dirs Q) :
      v + physicalResidueOffsetShift root root₀ dirs dirs₀
        (boundedColumnResidueRepresentative q a.val) q ∈ window :=
    allocatedTrimmedSpatial_reference_window B U basis S c x u w w₀ N q hN hq hW hτ hbudget
      (boundedColumnResidueRepresentative q a.val) (hrep a) modulus refined hdiv hlabel hshiftSmall v hv
  have he (a : cells) (v) (hv : v ∈ window) :
      ‖((A * (((smoothProductPMF Q (residueProfileWidth_pos q V hq hV)).map
        (centeredPhysicalCubeMap root dirs))
          (v - physicalResidueOffsetShift root root₀ dirs dirs₀
            (boundedColumnResidueRepresentative q a.val) q)).toReal : ℝ) : ℂ) - ψ v‖ ≤ E :=
    allocatedTrimmedSpatial_shifted_vector_site_error B U basis S c x y y₀ selection N q hN hq
      hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ0 hξ1 hprincipalRoot hprincipalDir hsize hmesh
      modulus hperiod (boundedColumnResidueRepresentative q a.val) (hrep a) hCR hδ
      (fun d i => (allocatedPrincipalColumns_difference_sum_bound B U basis S c x y y₀ i).trans (hmoveSmall d))
      (by norm_num : (0 : ℝ) < 4) hr v ((mem_spatialWindow_scaled_iff H hH 4 v).mp hv)
  have hρ1 : 1 ≤ ρ := by linarith [probabilityProfileLipschitz_one_le]
  have hcard : (window.card : ℝ) ≤ Cwin * A := by
    have h := spatialWindow_card_anisotropic (α := α) H T
      (fun d => hρ1.trans (trimmedSpatial_scale_lower hW hρ.le N q d (hq d) (hsize d)).1)
      (by norm_num : (0 : ℝ) ≤ 4)
      (Nat.cast_ne_zero.mpr S.positive.ne') (fun d => trimmedSpatial_scale_ratio hW N q d)
    simpa only [show 2 * (4 : ℝ) + 1 = 9 by norm_num] using h
  have hE₀ : 0 ≤ E₀ := anisotropicSpatialError_nonneg selection _ M hκ.le
    (zero_le_one.trans hC₀) hρ.le hξ0
  have hcap := anisotropicSpatialDensityCap_nonneg selection hκ.le
  have hlip := anisotropicSpatialDensityLip_nonneg selection hκ.le
  have hE : 0 ≤ E := by dsimp only [E, E₁, G₀]; positivity
  have hmassBound := selectedResidue_site_mass_bound q cells V hV hmass window
    (fun a v => φ (F a v)) hA hE hCφ (fun _ _ _ => hφ _) hcard
  have hrec := physicalSelectedResidue_trimmed_recenter root dirs base q N hq hN cells
    hW hτ hρ8 hsize hmass φ hCφ hφ hZ
  have hsite := physicalCenteredResidueMixture_reference_error root root₀ dirs dirs₀ base q hq modulus hphysical
    cells V hV window hwindow ψ φ hA hZ he
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hrec (hsite.trans (div_le_div_of_nonneg_right hmassBound hZ.le)))
  exact h.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedActiveResiduePointMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedActiveResiduePointApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  if ∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card α) (j.val + 1) (Fintype.card (B ⟨j, Sum.inr i⟩))
        (4 * gamma) * basisAxisScale (basis j) i then
    weightedModerateGridApproximation (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources
      (basisAxisScale (basis j) i) M rows (fun _ => 0) shift z F
  else 0

theorem allocatedActiveResiduePointMass_error_of_tail
    {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedActiveResiduePointApproximation B U basis hR S q r j i hactive hq hsize
        M rows shift z F‖ ≤ ε := by
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  exact weightedModeratePointMass_error_cutoff (fun _ : B ⟨j, Sum.inr i⟩ => csource)
    sources (fun _ => 0) (by positivity) (basisAxisScale_pos (basis j) i)
    (allocatedActiveResidueSources_volume B U basis S j i hactive q hq r hsize hR)
    hM rows hrows shift z
    (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift)
    (allocatedSupportedResidueJetPMF_source B U basis hR hσ S q r hcell j i hactive hq hsize rows shift)
    F hε (by
      simp only [Int.cast_zero]
      exact htail)

theorem allocatedActiveResiduePointMass_error_of_grid
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {ζ ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (haccuracy : (2 * positiveModerateSpectrumConstant j.val rows.card P ((torus : ℝ) / (2 * gamma)) *
        2 ^ positiveModerateSpectrumExponent j.val rows.card +
      (torus : ℝ) ^ rows.card *
        (2 ^ positiveModerateLengthExponent j.val * positiveModerateLengthConstant j.val P) ^
          ((layerTailDegree m + 1) * rows.card)) * ζ ≤ ε)
    (shift z : rows → ℤ) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedActiveResiduePointApproximation B U basis hR S q r j i hactive hq hsize
        M rows shift z
          (positiveModerateSpectrumCover rows M j.val P ((torus : ℝ) / (2 * gamma)) S.value ζ)‖ ≤ ε := by
  have hMK : (M : ℝ) ≤ (torus : ℝ) * basisAxisScale (basis j) i := by
    simp only [hM, Nat.cast_mul, le_refl]
  apply allocatedActiveResiduePointMass_error_of_tail B U basis hR hσ S q r hcell j i hactive hq hsize
    hM rows hrows shift z _ hε
  exact allocatedActiveResidueSpectrum_tail B U basis S j i hactive q hq r hsize hR
    A hA P hcP hsP (Nat.cast_nonneg torus) (pow_nonneg (Nat.cast_nonneg torus) _)
    hζ hζ1 hε (Nat.pos_of_ne_zero (NeZero.ne M)) hMK rows hrows hB
    (allocatedGrid_modulus_cardinality B U basis S j i hgrid (Nat.cast_nonneg torus) hMK rows.card)
    haccuracy

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerDivision
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def divisionPolynomial {σ : Type*} (d : ℕ) (r : σ → ℤ) (i : σ) : MvPolynomial σ ℚ :=
  MvPolynomial.C (d : ℚ)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (r i : ℚ))

theorem divisionPolynomial_support {σ : Type*} (d : ℕ) (r : σ → ℤ) (i : σ) :
    divisionPolynomial d r i ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
  have hx : (MvPolynomial.X i : MvPolynomial σ ℚ) ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : σ => 1) (Finsupp.single i 1) (1 : ℚ)
  simpa only [divisionPolynomial, zero_add] using
    weightedSupportLE_mul (weightedSupportLE_C (fun _ : σ => 1) 0 (d : ℚ)⁻¹)
      (Submodule.sub_mem _ hx (weightedSupportLE_C _ 1 (r i : ℚ)))

theorem divisionPolynomial_eval {σ : Type*} (d : ℕ) [NeZero d] (r x : σ → ℤ)
    (hr : ∀ i, x i % (d : ℤ) = r i) (i : σ) :
    MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (divisionPolynomial d r i) =
      ((x i / (d : ℤ) : ℤ) : ℚ) := by
  have hi : x i = (d : ℤ) * (x i / (d : ℤ)) + r i := by
    calc
      _ = x i % (d : ℤ) + (d : ℤ) * (x i / (d : ℤ)) := (Int.emod_add_mul_ediv _ _).symm
      _ = _ := by rw [hr i]; ring
  have hiq : (x i : ℚ) = (d : ℚ) * ((x i / (d : ℤ) : ℤ) : ℚ) + (r i : ℚ) := by
    exact_mod_cast hi
  simp only [divisionPolynomial, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change (d : ℚ)⁻¹ * ((x i : ℚ) - (r i : ℚ)) = ((x i / (d : ℤ) : ℤ) : ℚ)
  rw [hiq, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]

noncomputable def pairResidueIndicator {d : ℕ} (r : Fin 2 → ZMod d) (x : Fin 2 → ℤ) : ℂ :=
  if (fun i => (x i : ZMod d)) = r then 1 else 0

theorem pairResidueIndicator_product {d : ℕ} (r : Fin 2 → ZMod d) (x : Fin 2 → ℤ) :
    pairResidueIndicator r x =
      (if (x 0 : ZMod d) = r 0 then 1 else 0) *
        (if (x 1 : ZMod d) = r 1 then 1 else 0) := by
  classical
  have heq : (fun i => (x i : ZMod d)) = r ↔ (x 0 : ZMod d) = r 0 ∧ (x 1 : ZMod d) = r 1 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;> assumption
  unfold pairResidueIndicator
  simp only [heq]
  split_ifs <;> simp_all

theorem exists_pairResidueIndicator_expansion (d s : ℕ) [NeZero d] (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ r : Fin 2 → ZMod d,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s (C : ℝ) (pairResidueIndicator r)) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let D := d + 2 + (d + 4) ^ 2 + 3
  refine ⟨(D + A) ^ A + 2, by omega, ?_⟩
  intro r
  have hd : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  obtain ⟨E0⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 0 (r 0) (Nat.cast_nonneg d) hd
  obtain ⟨E1⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 1 (r 1) (Nat.cast_nonneg d) hd
  have hraise : raisedNiltestBudget ((d : ℝ) + 2) = (D : ℝ) := by
    dsimp [D, raisedNiltestBudget]
    push_cast
    ring
  have F0 : NativeIntegerExpansion (fun _ : Fin 2 => 1) s D
      (fun x => if (x 0 : ZMod d) = r 0 then 1 else 0) := by
    simpa only [hraise] using E0.raiseStep hs (by positivity)
  have F1 : NativeIntegerExpansion (fun _ : Fin 2 => 1) s D
      (fun x => if (x 1 : ZMod d) = r 1 then 1 else 0) := by
    simpa only [hraise] using E1.raiseStep hs (by positivity)
  obtain ⟨F⟩ := hmul (Nat.cast_nonneg D) F0 F1
  have hb : ((D : ℝ) + A) ^ A ≤ (((D + A) ^ A + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have heq : (fun x => (if (x 0 : ZMod d) = r 0 then (1 : ℂ) else 0) *
      (if (x 1 : ZMod d) = r 1 then 1 else 0)) = pairResidueIndicator r := by
    funext x
    exact (pairResidueIndicator_product r x).symm
  rw [heq] at F
  exact ⟨F.mono hb⟩

theorem card_pairResidue_le_exp (d : ℕ) [NeZero d] :
    (Fintype.card (Fin 2 → ZMod d) : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  linarith [Real.add_one_le_exp ((d : ℝ) ^ 2)]

theorem NativeIntegerExpansion.exists_division_expansion (d s : ℕ) [NeZero d] (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {f : (Fin 2 → ℤ) → ℂ}, 0 ≤ p →
      NativeIntegerExpansion (fun _ : Fin 2 => 1) s p f →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s ((p + C) ^ C)
        (fun x => f (fun i => x i / (d : ℤ)))) := by
  obtain ⟨A, _, hresidue⟩ := exists_pairResidueIndicator_expansion d s hs
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A + 2 + Polynomial.C B) ^ B + Polynomial.C (d ^ 2))
  refine ⟨C, hC, ?_⟩
  intro p f hp E
  classical
  let t : ℝ := p + A + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hAt : (A : ℝ) ≤ t := by dsimp [t]; linarith
  let P (r : Fin 2 → ZMod d) := divisionPolynomial d (fun i => ((r i).val : ℤ))
  have hP (r : Fin 2 → ZMod d) (i : Fin 2) :
      P r i ∈ weightedSupportLE (fun _ : Fin 2 => 1) 1 := divisionPolynomial_support d _ i
  let F (r : Fin 2 → ZMod d) := E.substitutedValue (P r) (hP r)
  have hF (r : Fin 2 → ZMod d) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s
      ((t + B) ^ B) (fun x => pairResidueIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hresidue r)).mono hAt)
      ((E.substituteExpansion (P r) (hP r)).mono hpt)
  have hcost : (∑ _ : Fin 2 → ZMod d, ‖(1 : ℂ)‖) ≤ Real.exp ((d : ℝ) ^ 2) := by
    simpa using card_pairResidue_le_exp d
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hF r)) (fun _ => 1)
    (sq_nonneg (d : ℝ)) (card_pairResidue_le_exp d) hcost
  have heq : (fun x => ∑ r : Fin 2 → ZMod d, (1 : ℂ) * (pairResidueIndicator r x * F r x)) =
      (fun x => f (fun i => x i / (d : ℤ))) := by
    funext x
    let r : Fin 2 → ZMod d := fun i => (x i : ZMod d)
    rw [Finset.sum_eq_single r]
    · simp only [pairResidueIndicator, r, ite_true, one_mul]
      apply E.substitutedValue_eq (P r) (hP r) x (fun i => x i / (d : ℤ))
      exact divisionPolynomial_eval d _ x (fun i => (ZMod.val_intCast (x i)).symm)
    · intro a _ ha
      have hne : (fun i => (x i : ZMod d)) ≠ a := fun h => ha h.symm
      simp only [pairResidueIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  have hb : (t + B) ^ B + (d : ℝ) ^ 2 ≤ (p + C) ^ C := by
    simpa [t, X, Polynomial.eval₂_pow] using hbudget p hp
  rw [heq] at S
  exact ⟨S.mono hb⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticDiagonalWrap
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_quartic_diagonal_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun k (x : Fin 2 → ℤ) => W.eval k (fun _ => x 1 + x 0))
        W.quarticDiagonalTensor := by
  let := replicatedMixed_nonempty 3
  obtain ⟨C, hC, hexpand⟩ := exists_binary_assignment_equivalence quarticAllCoordinates
  refine ⟨C, hC, ?_⟩
  intro p W
  let a : Option QuarticReplicatedIndex → Fin 2
    | none => 0
    | some _ => 1
  have hA (x : Fin 2 → ℤ) : (fun j => x (a j)) = quarticDiagonalSampleInput x := by
    funext j
    cases j <;> rfl
  have E := (hexpand W (by decide)).coordinatePullback a
  change NativeIntegerVectorEquivalence (Fintype.card QuarticReplicatedIndex - 1) ((p + C) ^ C)
    (fun k (x : Fin 2 → ℤ) => W.eval k (coordinateTranslatedInput quarticAllCoordinates (fun j => x (a j))))
    (fun k : (Fin 4 → Fin 2) → Fin W.outputDim => fun x =>
      ∏ v : Fin 4 → Fin 2, W.eval (k v) (binaryLeafInput quarticAllCoordinates v (fun j => x (a j)))) at E
  have hdegree : Fintype.card QuarticReplicatedIndex - 1 = 3 := by
    simp only [replicatedMixed_card, Nat.reduceAdd, Nat.reduceSub]
  rw [hdegree] at E
  refine ⟨E.left_dimension, E.right_dimension, ?_⟩
  intro i k
  obtain ⟨F⟩ := E.expansion i k
  exact ⟨by simpa only [hA, quarticDiagonalSample_sum, quarticDiagonalSample_leaf,
    quarticDiagonalTensor] using F⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

abbrev QuarticNonconstantCorner := {v : Fin 4 → Fin 2 // v ≠ fun _ => 0}

theorem quarticNonconstantCorner_card : Fintype.card QuarticNonconstantCorner = 15 := by
  norm_num [QuarticNonconstantCorner, Fintype.card_subtype_compl]

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticDiagonalDerivative (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0))

noncomputable def quarticMixedFifteen (a : QuarticNonconstantCorner → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  star (∏ v, W.eval (a v) (quarticDiagonalCorner v.val x))

theorem quarticDiagonalDerivative_norm (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quarticDiagonalDerivative a x‖ ≤ 1 := by
  rw [quarticDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem quarticMixedFifteen_norm (a : QuarticNonconstantCorner → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quarticMixedFifteen a x‖ ≤ 1 := by
  rw [quarticMixedFifteen, norm_star, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem quarticDiagonalDerivative_unit (x : Fin 2 → ℤ) :
    ∑ a, ‖W.quarticDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [quarticDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem quarticMixedFifteen_unit (x : Fin 2 → ℤ) :
    ∑ a : QuarticNonconstantCorner → Fin W.outputDim, ‖W.quarticMixedFifteen a x‖ ^ 2 = 1 := by
  simp only [quarticMixedFifteen, norm_star, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : QuarticNonconstantCorner, ∑ a : Fin W.outputDim,
        ‖W.eval a (quarticDiagonalCorner v.val x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem exists_quartic_diagonal_derivative_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        W.quarticDiagonalDerivative W.quarticMixedFifteen := by
  obtain ⟨A, _, hdiag⟩ := exists_quartic_diagonal_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 15 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hsum : (p + A) ^ A + 15 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have htwo : 2 * p ≤ (p + C) ^ C := by linarith
  have hfifteen : 15 * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hdim15 : (Fintype.card (QuarticNonconstantCorner → Fin W.outputDim) : ℝ) ≤
      Real.exp (15 * p) := by
    simp only [Fintype.card_fun, quarticNonconstantCorner_card, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ 15 := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound 15
      _ = _ := (Real.exp_nat_mul p 15).symm
  refine ⟨(card_product_le_exp_two hdim hdim).trans (Real.exp_le_exp.mpr htwo),
    hdim15.trans (Real.exp_le_exp.mpr hfifteen), ?_⟩
  intro a b
  let full : (Fin 4 → Fin 2) → Fin W.outputDim := fun v =>
    if h : v = fun _ => 0 then a.1 else b ⟨v, h⟩
  obtain ⟨F⟩ := (hdiag W).expansion a.2 full
  have htensor (x : Fin 2 → ℤ) : W.quarticDiagonalTensor full x =
      W.eval a.1 (fun _ => x 1) *
        ∏ v : QuarticNonconstantCorner, W.eval (b v) (quarticDiagonalCorner v.val x) := by
    rw [quarticDiagonalTensor, Fintype.prod_eq_mul_prod_subtype_ne _ (fun _ => 0)]
    have hzero : full (fun _ => 0) = a.1 := by simp only [full, dite_eq_left rfl]
    have hfull (v : QuarticNonconstantCorner) : full v.val = b v := by
      simp only [full, dite_eq_right v.property]
    simp only [hzero, quarticDiagonalCorner_zero, hfull]
  have heq : (fun x : Fin 2 → ℤ => star (W.eval a.2 (fun _ => x 1 + x 0) *
      star (W.quarticDiagonalTensor full x))) =
      (fun x => W.quarticDiagonalDerivative a x * star (W.quarticMixedFifteen b x)) := by
    funext x
    rw [htensor]
    simp only [quarticDiagonalDerivative, quarticMixedFifteen, star_mul, star_star]
    ring
  exact ⟨heq ▸ F.conjugate.mono hcost⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def quarticRoot {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) :
    NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) (tensorPowerBudget 64 p) :=
  (W.rationalDilation (((4 : ℕ) : ℚ)⁻¹)).tensorPower 64

theorem quarticRoot_dim {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) :
    W.quarticRoot.dim = W.dim := rfl

theorem exists_explicit_quartic_root_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C) W.eval (tensorVector W.quarticRoot.eval 4) := by
  have hsum : (∑ _ : QuarticReplicatedIndex, 1) = (4 : ℕ) := by decide
  have hpos : 1 ≤ ∑ _ : QuarticReplicatedIndex, 1 := by rw [hsum]; norm_num
  obtain ⟨A, _, hdilation⟩ :=
    exists_dilation_degree_equivalence (fun _ : QuarticReplicatedIndex => 1) hpos 4
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 260 * (X + 1) + X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hbound : (p + A) ^ A + 260 * (p + 1) + p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by linarith
  have hAr : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hdimBound : 4 * tensorPowerBudget 64 p ≤ (p + C) ^ C := by
    norm_num [tensorPowerBudget]
    linarith
  let V := W.rationalDilation (((4 : ℕ) : ℚ)⁻¹)
  let R := V.tensorPower 64
  have hleft (i : Fin W.outputDim) (x : QuarticReplicatedIndex → ℤ) :
      W.eval i x = integerDilationVector V.eval 4 i x :=
    (W.rationalDilation_eval_rescaled (((4 : ℕ) : ℚ)⁻¹) 4 (by norm_num) i x).symm
  have hright (b : Fin 4 → Fin R.outputDim) (x : QuarticReplicatedIndex → ℤ) :
      tensorVector R.eval 4 b x =
        signedTensorVector V.eval ((4 : ℤ) ^ ∑ _ : QuarticReplicatedIndex, 1)
          (rootTensorIndex W.outputDim 4 (∑ _ : QuarticReplicatedIndex, 1) hpos b) x := by
    exact V.tensorPower_tensor_eval 4 (∑ _ : QuarticReplicatedIndex, 1) hpos b x
  have hdim : (Fintype.card (Fin 4 → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget 64 p) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) R.output_bound _
      _ = Real.exp (4 * tensorPowerBudget 64 p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (tensorPowerBudget 64 p) 4).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimBound
  have E := (hdilation V).of_coordinate_maps W.eval (tensorVector R.eval 4) id
    (rootTensorIndex W.outputDim 4 (∑ _ : QuarticReplicatedIndex, 1) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr
  change NativeIntegerVectorEquivalence 3 ((p + C) ^ C) W.eval (tensorVector R.eval 4)
  simpa only [hsum, Nat.reduceSub] using E

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticCyclicDiagonalDerivative {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) : ℂ :=
  W.eval a.1 (fun _ => ((x 1).val : ℤ)) *
    star (W.eval a.2 (fun _ => ((x 0 + x 1).val : ℤ)))

theorem quarticCyclicDiagonalDerivative_norm {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.quarticCyclicDiagonalDerivative a x‖ ≤ 1 := by
  rw [quarticCyclicDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem quarticCyclicDiagonalDerivative_unit {N : ℕ} [NeZero N]
    (x : Fin 2 → ZMod N) :
    ∑ a : Fin W.outputDim × Fin W.outputDim, ‖W.quarticCyclicDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [quarticCyclicDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

noncomputable def quarticWrappedDiagonalDerivative (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0 - N))

noncomputable def quarticDiagonalWrapCoefficient (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval k (fun _ => x 1 + x 0) * star (W.eval j (fun _ => x 1 + x 0 - N))

theorem quarticWrappedDiagonalDerivative_norm (N : ℕ) (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quarticWrappedDiagonalDerivative N a x‖ ≤ 1 := by
  simp only [quarticWrappedDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem quarticDiagonalWrapCoefficient_norm (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quarticDiagonalWrapCoefficient N j k x‖ ≤ 1 := by
  simp only [quarticDiagonalWrapCoefficient, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem quarticWrappedDiagonalDerivative_resolution (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.quarticWrappedDiagonalDerivative N a x =
      ∑ k, W.quarticDiagonalWrapCoefficient N a.2 k x * W.quarticDiagonalDerivative (a.1, k) x := by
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
      simp only [quarticDiagonalWrapCoefficient, quarticDiagonalDerivative]
      ring

theorem quarticCyclicDiagonalDerivative_branches {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    W.quarticCyclicDiagonalDerivative a x =
      (1 - (cyclicCarry (x 0) (x 1) : ℂ)) *
          W.quarticDiagonalDerivative a (fun z => ((x z).val : ℤ)) +
        (cyclicCarry (x 0) (x 1) : ℂ) *
          W.quarticWrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) := by
  have hval := cyclic_representative_add (x 0) (x 1)
  have hlt := (x 0).val_lt
  by_cases hw : N ≤ (x 0).val + (x 1).val
  · have hcut : N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_true, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
      quarticCyclicDiagonalDerivative, quarticWrappedDiagonalDerivative]
    rw [hval, ite_eq_left hcut]
  · have hcut : ¬N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_false, Complex.ofReal_zero, sub_zero, zero_mul, one_mul, add_zero,
      quarticCyclicDiagonalDerivative, quarticDiagonalDerivative]
    rw [hval, ite_eq_right hcut, sub_zero]

theorem exists_quarticDiagonalWrapCoefficient_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p) (N : ℕ)
      (j k : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 ((p + C) ^ C)
        (W.quarticDiagonalWrapCoefficient N j k)) := by
  obtain ⟨C, hC, htranslate⟩ := exists_quartic_integer_translation_equivalence
  refine ⟨C, hC, ?_⟩
  intro p W N j k
  let A : QuarticReplicatedIndex → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1 + x 0, map_zero' := by simp,
      map_add' := fun x y => by simp only [Pi.add_apply]; ring }
  obtain ⟨F⟩ := (htranslate W 0 (fun _ => -(N : ℤ))).expansion k j
  have H := F.linearPullbackHom A
  have heq : (fun x : Fin 2 → ℤ => W.eval k ((fun l => A l x) + 0) *
      star (W.eval j ((fun l => A l x) + fun _ => -(N : ℤ)))) =
      W.quarticDiagonalWrapCoefficient N j k := by
    funext x
    simp only [add_zero, quarticDiagonalWrapCoefficient, sub_eq_add_neg]
    rfl
  exact ⟨heq ▸ H⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CubicPairNiltest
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
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
  {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift)))
  [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

noncomputable def cubicPairNiltest : (pi V.cubicPairModels).Niltest (fun _ : Fin 3 => 1) :=
  piNiltest V.cubicPairModels V.cubicPairTests
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ cubicPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le))
    V.cubicPairTests_complexity

theorem cubicPairNiltest_complexity :
    V.cubicPairNiltest.ComplexityLE (productNiltestBudget (cubicPairBudget p q)) :=
  piNiltest_complexity V.cubicPairModels V.cubicPairTests _ _ _

theorem cubicPairNiltest_eval (n : Fin 3 → ℤ) :
    V.cubicPairNiltest.eval n =
      W.cubicAntisymmetricPair i j (n 1) (n 2) (n 0 + shift) * star (V.test.eval n) := by
  rw [cubicPairNiltest, piNiltest_eval]
  exact V.cubicPairTests_eval n

theorem cubicPairNiltest_vertical (z : (pi V.cubicPairModels).RealGroup)
    (hz : z ∈ (pi V.cubicPairModels).filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : (pi V.cubicPairModels).Space) :
    V.cubicPairNiltest.observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.cubicPairFrequencies) z.coord : ℝ) : CircleFourier.Circle) *
          V.cubicPairNiltest.observable x :=
  piNiltest_vertical V.cubicPairModels V.cubicPairTests V.cubicPairFrequencies _ _ _
    V.cubicPairTests_vertical z hz x

theorem cubicPairNiltest_bias :
    Real.exp (-q) ≤ ‖𝔼 n ∈ integerBox (fun _ : Fin 3 => N), V.cubicPairNiltest.eval n‖ := by
  rw [integerBox_expect_eq_zmod]
  simp_rw [V.cubicPairNiltest_eval]
  exact V.correlation

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedNaturalGridPoint
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4

theorem allocatedActiveResidueSources_natural_volume (b : B ⟨j, Sum.inr i⟩) :
    (|((0 : ℤ) : ℝ)| + ((csource).length : ℝ)) *
      (∏ v : Fin (j.val + 1), (((sources) b v).length : ℝ)) ≤ 4 * (scale : ℝ) := by
  calc
    _ ≤ 4 * gamma * (basisAxisScale (basis j) i : ℝ) :=
      allocatedActiveResidueSources_volume B U basis S j i hactive q hq r hsize hR b
    _ ≤ 4 * (scale : ℝ) := by
      have hl := (allocatedPrincipalGridScale_bounds B U basis hR S j i hactive).1
      linarith

noncomputable def allocatedNaturalGridPointApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  if ∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card α) (j.val + 1) (Fintype.card (B ⟨j, Sum.inr i⟩)) 4 * scale then
    weightedModerateGridApproximation (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources
      scale M rows (fun _ => 0) shift z F
  else 0

theorem allocatedNaturalGridPoint_error_of_tail
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε) :
    ‖(((scale : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedNaturalGridPointApproximation B U basis hR S q r j i hactive hq hsize
        M rows shift z F‖ ≤ ε := by
  exact weightedModeratePointMass_error_cutoff (fun _ : B ⟨j, Sum.inr i⟩ => csource)
    sources (fun _ => 0) (by norm_num) (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
    (allocatedActiveResidueSources_natural_volume B U basis hR S q r j i hactive hq hsize)
    hM rows hrows shift z
    (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift)
    (allocatedSupportedResidueJetPMF_source B U basis hR hσ S q r hcell j i hactive hq hsize rows shift)
    F hε (by simpa only [Int.cast_zero] using htail)

theorem allocatedNaturalGridPointApproximation_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) :
    ‖allocatedNaturalGridPointApproximation B U basis hR S q r j i hactive hq hsize
      M rows shift z F‖ ≤
      positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) 1 + 1 := by
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
      (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
  have hcap := allocatedNaturalGridSpectrum_absolute_cap B U basis hR S j i hactive q hq r hsize
    hgrid hgamma A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMN rows hrows hB
  have hnorm := weightedModerateGridApproximation_norm_le_cap
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources scale M rows
    (fun _ => 0) shift z F hscale (by simpa only [Int.cast_zero] using hcap)
  unfold allocatedNaturalGridPointApproximation
  split_ifs
  · exact hnorm
  · simpa only [norm_zero] using (norm_nonneg _).trans hnorm

noncomputable def allocatedNaturalGridBudgetApproximation (P ε : ℝ)
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (shift z : rows → ℤ) : ℂ :=
  allocatedNaturalGridPointApproximation B U basis hR S q r j i hactive hq hsize M rows shift z
    (positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε))

theorem allocatedNaturalGridBudgetApproximation_error
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (shift z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedNaturalGridBudgetApproximation B U basis hR S q r j i hactive hq hsize
        P ε M rows shift z‖ ≤ ε := by
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  exact allocatedNaturalGridPoint_error_of_tail B U basis hR hσ S q r j i hactive hq hsize hcell
    hM rows hrows shift z _ hε.le
    (allocatedNaturalGridSpectrum_tail B U basis hR S j i hactive q hq r hsize
      hgrid hgamma A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
      hMN rows hrows hB hε hε1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedPointBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedSupportedPointApproximation
    (P ε : ℝ) (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (shift z : rows → ℤ) : ℂ :=
  allocatedActiveResiduePointApproximation B U basis hR S q r j i hactive hq hsize M rows shift z
    (positiveModerateSpectrumCover rows M j.val P ((torus : ℝ) / (2 * gamma)) S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 1) * rows.card)
        P ((torus : ℝ) / (2 * gamma)) ((torus : ℝ) ^ rows.card) ε))

theorem allocatedSupportedPointApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (shift z : rows → ℤ) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedSupportedPointApproximation B U basis hR S q r j i hactive hq hsize
        P ε M rows shift z‖ ≤ ε := by
  have hMK : (M : ℝ) ≤ (torus : ℝ) * basisAxisScale (basis j) i := by
    simp only [hM, Nat.cast_mul, le_refl]
  unfold allocatedSupportedPointApproximation
  apply allocatedActiveResiduePointMass_error_of_tail B U basis hR hσ S q r hcell j i hactive hq hsize
    hM rows hrows shift z _ hε.le
  exact allocatedSupportedResidueSpectrum_tail B U basis hR S j i hactive q hq r hsize
    hgrid A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMK rows hrows hB hε hε1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedGridFamilyAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem positiveModerateSpectrumCardBudget_nonneg (n j t : ℕ) {P V W ε : ℝ}
    (hP : 1 ≤ P) (hW : 0 ≤ W) (hε : 0 ≤ ε) :
    0 ≤ positiveModerateSpectrumCardBudget n j t P V W ε := by
  have hL := (positiveModerateLengthConstant_pos n hP).le
  have hC : 0 ≤ positiveModerateSpectrumConstant n j P V := by
    unfold positiveModerateSpectrumConstant
    positivity
  have hD := positiveModerateAccuracyScale_one_le n j t (V := V) hP hW
  have hζ : 0 ≤ positiveModerateRetainedBias n j t P V W ε :=
    div_nonneg hε (zero_le_one.trans hD)
  unfold positiveModerateSpectrumCardBudget
  positivity

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

noncomputable def allocatedGridTorusFactor (a : Σ j : Fin m, Fin (n j)) : ℕ :=
  blockTorusFactor (Fintype.card α) (a.1.val + 1) (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 4

variable {α}

noncomputable def allocatedGridPointCap (P : ℝ) (a : Σ j : Fin m, Fin (n j))
    (rows : Finset (Finset α)) : ℝ :=
  let H := allocatedGridTorusFactor B α a
  positiveModerateSpectrumCardBudget a.1.val rows.card ((layerTailDegree m + 2) * rows.card)
    P (H : ℝ) ((2 * (H : ℝ)) ^ rows.card) 1 + 1

theorem allocatedGridPointCap_one_le {P : ℝ} (hP : 1 ≤ P)
    (a : Σ j : Fin m, Fin (n j)) (rows : Finset (Finset α)) :
    1 ≤ allocatedGridPointCap B P a rows := by
  have h := positiveModerateSpectrumCardBudget_nonneg a.1.val rows.card
    ((layerTailDegree m + 2) * rows.card) (V := (allocatedGridTorusFactor B α a : ℝ))
    hP (by positivity : (0 : ℝ) ≤ (2 * (allocatedGridTorusFactor B α a : ℝ)) ^ rows.card) zero_le_one
  change 1 ≤ _ + 1
  linarith

variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))

noncomputable def allocatedGridFamilyCap (P : ℝ) : ℝ :=
  ∑ a, allocatedGridPointCap B P a (rowFamily a)

theorem allocatedGridFamilyCap_nonneg {P : ℝ} (hP : 1 ≤ P) :
    0 ≤ allocatedGridFamilyCap B rowFamily P := by
  exact Finset.sum_nonneg (fun a _ => zero_le_one.trans (allocatedGridPointCap_one_le B hP a _))

theorem allocatedGridPointCap_le_family {P : ℝ} (hP : 1 ≤ P)
    (a : Σ j : Fin m, Fin (n j)) :
    allocatedGridPointCap B P a (rowFamily a) ≤ allocatedGridFamilyCap B rowFamily P := by
  exact Finset.single_le_sum
    (fun a _ => zero_le_one.trans (allocatedGridPointCap_one_le B hP a _)) (Finset.mem_univ a)

noncomputable def allocatedGridFamilyAccuracy (P δ : ℝ) : ℝ :=
  uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
    (allocatedGridFamilyCap B rowFamily P) δ

theorem allocatedGridFamilyAccuracy_spec {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) :
    0 < allocatedGridFamilyAccuracy B rowFamily P δ ∧
      allocatedGridFamilyAccuracy B rowFamily P δ ≤ 1 := by
  exact ⟨(uniformProductAccuracy_spec _ (allocatedGridFamilyCap_nonneg B rowFamily hP) hδ).1,
    (uniformProductAccuracy_spec _ (allocatedGridFamilyCap_nonneg B rowFamily hP) hδ).2.1⟩

end VectorPolynomial
end Erdos3

end

end OAI
end

