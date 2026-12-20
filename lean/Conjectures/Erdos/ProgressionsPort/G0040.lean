import Conjectures.Erdos.ProgressionsPort.G0034
import Conjectures.Erdos.ProgressionsPort.G0035
import Conjectures.Erdos.ProgressionsPort.G0036

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDifferencePermanentIndependence
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [CommRing R]

theorem polynomialIterDifference_zero (n : ℕ) (u : Fin n → I → R) :
    polynomialIterDifference n (0 : MvPolynomial I R) u = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [polynomialIterDifference, map_zero] using ih (Fin.tail u)

theorem polynomialIterDifference_sum {A : Type*} (n : ℕ) (S : Finset A)
    (P : A → MvPolynomial I R) (u : Fin n → I → R) :
    polynomialIterDifference n (∑ a ∈ S, P a) u =
      ∑ a ∈ S, polynomialIterDifference n (P a) u := by
  induction S using Finset.induction_on with
  | empty => simp [polynomialIterDifference_zero]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, polynomialIterDifference_add, ih]

theorem polynomialIterDifference_sub (n : ℕ) (P Q : MvPolynomial I R)
    (u : Fin n → I → R) :
    polynomialIterDifference n (P - Q) u =
      polynomialIterDifference n P u - polynomialIterDifference n Q u := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih => simp only [polynomialIterDifference, map_sub, ih]

theorem polynomialIterDifference_eq_zero_of_totalDegree_lt (n : ℕ)
    (P : MvPolynomial I R) (hP : P.totalDegree < n) (u : Fin n → I → R) :
    polynomialIterDifference n P u = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [polynomialIterDifference, polynomialIterDifference_commute]
    have hd := polynomialIterDifference_degree n 0 P (by omega) (Fin.tail u)
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    rw [he, polynomialDifference_C]

theorem pderiv_polynomialTranslate (i : I) (u : I → R) (P : MvPolynomial I R) :
    pderiv i (polynomialTranslate u P) = polynomialTranslate u (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    by_cases h : j = i
    · subst j
      simp only [map_mul, polynomialTranslate_X, pderiv_mul, map_add, pderiv_X_self,
        pderiv_C, add_zero, mul_one, hP]
    · simp only [map_mul, polynomialTranslate_X, pderiv_mul, map_add,
        pderiv_X_of_ne h, pderiv_C, add_zero, mul_zero, hP]

theorem pderiv_polynomialIterDifference (i : I) (n : ℕ)
    (P : MvPolynomial I R) (u : Fin n → I → R) :
    pderiv i (polynomialIterDifference n P u) =
      polynomialIterDifference n (pderiv i P) u := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [polynomialIterDifference, ih]
    congr 1
    simp only [polynomialDifference_apply, map_sub, pderiv_polynomialTranslate]

theorem polynomialIterDifference_linearCoeff (i : I) (n : ℕ)
    (P : MvPolynomial I R) (u : Fin n → I → R) :
    (polynomialIterDifference n P u).coeff (Finsupp.single i 1) =
      (polynomialIterDifference n (pderiv i P) u).coeff 0 := by
  rw [← pderiv_polynomialIterDifference, coeff_pderiv]
  simp

theorem pderiv_prod_X_of_notMem (S : Finset I) (i : I) (hi : i ∉ S) :
    pderiv i (∏ j ∈ S, X j : MvPolynomial I R) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    simp only [Finset.prod_insert hj, pderiv_mul, pderiv_X_of_ne (Ne.symm hi.1),
      ih hi.2, mul_zero, zero_mul, add_zero]

theorem pderiv_prod_X_of_mem (S : Finset I) (i : I) (hi : i ∈ S) :
    pderiv i (∏ j ∈ S, X j : MvPolynomial I R) = ∏ j ∈ S.erase i, X j := by
  rw [← Finset.mul_prod_erase S (fun j => (X j : MvPolynomial I R)) hi,
    pderiv_mul, pderiv_X_self, one_mul,
    pderiv_prod_X_of_notMem _ _ (Finset.notMem_erase _ _), mul_zero, add_zero]

theorem polynomialIterDifference_prod_X_linearCoeff_zero (S : Finset I) (i : I)
    (hi : i ∉ S) (n : ℕ) (u : Fin n → I → R) :
    (polynomialIterDifference n (∏ j ∈ S, X j : MvPolynomial I R) u).coeff
      (Finsupp.single i 1) = 0 := by
  rw [polynomialIterDifference_linearCoeff, pderiv_prod_X_of_notMem S i hi,
    polynomialIterDifference_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem totalDegree_prod_X_le (S : Finset I) :
    (∏ j ∈ S, X j : MvPolynomial I R).totalDegree ≤ S.card := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have he : (∏ j ∈ S, X j : MvPolynomial I R) = 0 := Subsingleton.elim _ _
    simp [he]
  | inr h =>
    exact (totalDegree_finsetProd S (fun j => (X j : MvPolynomial I R))).trans
      (by simp)

theorem polynomialDifference_prod_X (S : Finset I) (v : I → R) :
    polynomialDifference v (∏ j ∈ S, X j : MvPolynomial I R) =
      ∑ T ∈ S.powerset.erase ∅, (∏ j ∈ T, v j) •
        (∏ j ∈ S \ T, X j : MvPolynomial I R) := by
  rw [polynomialDifference_apply, map_prod]
  simp only [polynomialTranslate_X]
  have h := Finset.prod_add (fun j => (C (v j) : MvPolynomial I R)) X S
  simp only [← map_prod, ← smul_eq_C_mul] at h
  conv_lhs => arg 1; rw [show (∏ j ∈ S, (X j + C (v j))) =
    ∏ j ∈ S, (C (v j) + X j) by apply Finset.prod_congr rfl; intros; rw [add_comm]]
  rw [h, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset S))]
  simp

theorem polynomialIterDifference_prod_X_step (n : ℕ) (S : Finset I)
    (hS : S.card = n + 1) (v : I → R) (u : Fin n → I → R) :
    polynomialIterDifference n (polynomialDifference v (∏ j ∈ S, X j : MvPolynomial I R)) u =
      ∑ j ∈ S, v j • polynomialIterDifference n (∏ l ∈ S.erase j, X l) u := by
  rw [polynomialDifference_prod_X, polynomialIterDifference_sum]
  have hsub : S.image (fun j => ({j} : Finset I)) ⊆ S.powerset.erase ∅ := by
    intro T hT
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    simp [hj]
  have hz : ∀ T ∈ S.powerset.erase ∅, T ∉ S.image (fun j => ({j} : Finset I)) →
      polynomialIterDifference n ((∏ j ∈ T, v j) • (∏ j ∈ S \ T, X j)) u = 0 := by
    intro T hT hn
    obtain ⟨hne, hTS⟩ := Finset.mem_erase.mp hT
    have hTS := Finset.mem_powerset.mp hTS
    have hcard : 2 ≤ T.card := by
      have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      by_contra! h
      have he : T.card = 1 := by omega
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp he
      exact hn (Finset.mem_image.mpr ⟨j, hTS (by simp), rfl⟩)
    rw [polynomialIterDifference_smul]
    have hd : (∏ j ∈ S \ T, X j : MvPolynomial I R).totalDegree < n := by
      have htc := Finset.card_le_card hTS
      have hc := Finset.card_sdiff_of_subset hTS
      have hp := totalDegree_prod_X_le (R := R) (S \ T)
      omega
    rw [polynomialIterDifference_eq_zero_of_totalDegree_lt n _ hd, smul_zero]
  rw [← Finset.sum_subset hsub hz, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase,
      polynomialIterDifference_smul]
  · intro a ha b hb h
    exact Finset.singleton_injective h

theorem polynomialIterDifference_prod_X_eq_permanent (n : ℕ) (S : Finset I)
    (hS : S.card = n) (u : Fin n → I → R) :
    polynomialIterDifference n (∏ j ∈ S, X j : MvPolynomial I R) u =
      C (squarefreePermanent n S u) := by
  induction n generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp hS
    subst S
    simp [polynomialIterDifference, squarefreePermanent]
  | succ n ih =>
    rw [polynomialIterDifference, polynomialIterDifference_prod_X_step n S hS,
      squarefreePermanent, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih (S.erase j) (by rw [Finset.card_erase_of_mem hj, hS]; omega)]
    simp [smul_eq_C_mul]

theorem polynomialIterDifference_prod_X_linearCoeff_permanent (n : ℕ) (S : Finset I)
    (hS : S.card = n + 1) (i : I) (hi : i ∈ S) (u : Fin n → I → R) :
    (polynomialIterDifference n (∏ j ∈ S, X j : MvPolynomial I R) u).coeff
      (Finsupp.single i 1) = squarefreePermanent n (S.erase i) u := by
  rw [polynomialIterDifference_linearCoeff, pderiv_prod_X_of_mem S i hi,
    polynomialIterDifference_prod_X_eq_permanent n _
      (by rw [Finset.card_erase_of_mem hi, hS]; omega)]
  simp

theorem polynomialIterDifference_prod_X_linearCoeff_matrix_permanent
    (n : ℕ) (S : Finset I) (i : I) (hi : i ∈ S)
    (e : Fin n ≃ S.erase i) (u : Fin n → I → R) :
    (polynomialIterDifference n (∏ j ∈ S, X j : MvPolynomial I R) u).coeff
      (Finsupp.single i 1) = Matrix.permanent (fun a b => u a (e b).val) := by
  have hS : S.card = n + 1 := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hi] at hc
    have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨i, hi⟩)
    omega
  rw [polynomialIterDifference_prod_X_linearCoeff_permanent n S hS i hi,
    squarefreePermanent_eq_matrix_permanent n _ e]

theorem polynomialIterDifference_designated_linearCoeff {A : Type*} (J : Finset A)
    (S : A → Finset I) (c : A → R) (Q : MvPolynomial I R)
    (n : ℕ) (b : A) (hb : b ∈ J) (i : I) (hi : i ∈ S b)
    (hcard : (S b).card = n + 1)
    (hseparate : ∀ a ∈ J, a ≠ b → i ∉ S a) (u : Fin n → I → R) :
    (polynomialIterDifference n (Q + ∑ a ∈ J, c a • ∏ j ∈ S a, X j) u).coeff
      (Finsupp.single i 1) =
      (polynomialIterDifference n Q u).coeff (Finsupp.single i 1) +
        c b * squarefreePermanent n ((S b).erase i) u := by
  rw [polynomialIterDifference_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    polynomialIterDifference_sum]
  congr 1
  simp only [coeff_sum, polynomialIterDifference_smul, coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · rw [polynomialIterDifference_prod_X_linearCoeff_permanent n (S b) hcard i hi]
  · intro a ha hab
    rw [polynomialIterDifference_prod_X_linearCoeff_zero (S a) i
      (hseparate a ha hab), mul_zero]
  · exact fun hn => False.elim (hn hb)

theorem polynomialIterDifference_disjoint_designated_linearCoeff {A : Type*}
    (J : Finset A) (S : A → Finset I) (c : A → R) (Q : MvPolynomial I R)
    (n : ℕ) (b : A) (hb : b ∈ J) (i : I) (hi : i ∈ S b)
    (hcard : (S b).card = n + 1)
    (hdisjoint : (J : Set A).Pairwise (fun a b => Disjoint (S a) (S b)))
    (u : Fin n → I → R) :
    (polynomialIterDifference n (Q + ∑ a ∈ J, c a • ∏ j ∈ S a, X j) u).coeff
      (Finsupp.single i 1) =
      (polynomialIterDifference n Q u).coeff (Finsupp.single i 1) +
        c b * squarefreePermanent n ((S b).erase i) u := by
  apply polynomialIterDifference_designated_linearCoeff J S c Q n b hb i hi hcard
  intro a ha hab hia
  exact (Finset.disjoint_left.mp (hdisjoint ha hb hab)) hia hi

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem FiniteProbabilityWeights.pi_uniform_mean
    {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (X i))).mean f =
      𝔼 x, f x := by
  change (∑ x : ∀ i, X i, (∏ i, (Fintype.card (X i) : ℝ)⁻¹) * f x) = _
  have hcard : (∏ i, (Fintype.card (X i) : ℝ)⁻¹) =
      (Fintype.card (∀ i, X i) : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    simp only [Fintype.card_pi, Nat.cast_prod]
  rw [hcard]
  simp only [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact mul_comm _ _

theorem uniform_expect_coordinate_pullback
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (a : J → I) (ha : Function.Injective a) (f : (∀ j, X (a j)) → ℝ) :
    (𝔼 x : ∀ i, X i, f (fun j => x (a j))) = 𝔼 y : ∀ j, X (a j), f y := by
  let μ := fun i => FiniteProbabilityWeights.uniform (X i)
  have h := productMean_pullback μ a ha (fun i => Classical.choice (inferInstance : Nonempty (X i))) f
  simpa only [μ, FiniteProbabilityWeights.pi_uniform_mean] using h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem productMean_prod_disjoint {I A : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (J : Finset A)
    (S : A → Finset I) (f : A → (∀ i, X i) → ℝ)
    (hdisjoint : (J : Set A).Pairwise (fun a b => Disjoint (S a) (S b)))
    (hf : ∀ a ∈ J, ProductDependsOn (S a) (f a)) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ a ∈ J, f a x) =
      ∏ a ∈ J, (FiniteProbabilityWeights.pi μ).mean (f a) := by
  induction J using Finset.induction_on with
  | empty => simp [FiniteProbabilityWeights.mean_const]
  | @insert a J ha ih =>
    have hrest : (J : Set A).Pairwise (fun a b => Disjoint (S a) (S b)) :=
      fun b hb c hc hbc => hdisjoint (Finset.mem_insert_of_mem hb)
        (Finset.mem_insert_of_mem hc) hbc
    have hsep : Disjoint (S a) (J.biUnion S) := by
      rw [Finset.disjoint_left]
      intro i hi ht
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp ht
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      exact Finset.disjoint_left.mp
        (hdisjoint (Finset.mem_insert_self a J) (Finset.mem_insert_of_mem hb) hab) hi hib
    have hprod : ProductDependsOn (J.biUnion S) (fun x => ∏ b ∈ J, f b x) := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro b hb
      apply hf b (Finset.mem_insert_of_mem hb) x y
      intro i hi
      exact hxy i (Finset.mem_biUnion.mpr ⟨b,hb,hi⟩)
    simp only [Finset.prod_insert ha]
    rw [productMean_mul_disjoint μ (S a) (J.biUnion S) hsep (f a) _
      (hf a (Finset.mem_insert_self a J)) hprod]
    rw [ih hrest (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

theorem uniform_expect_prod_disjoint_tuples {I A K V : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    (J : Finset A) (v : A → K → I)
    (hv : ∀ a ∈ J, Function.Injective (v a))
    (hdisjoint : (J : Set A).Pairwise (fun a b =>
      Disjoint (Finset.univ.image (v a)) (Finset.univ.image (v b))))
    (f : A → (K → V) → ℝ) :
    (𝔼 x : I → V, ∏ a ∈ J, f a (fun k => x (v a k))) =
      ∏ a ∈ J, 𝔼 y : K → V, f a y := by
  have h := productMean_prod_disjoint
    (fun _ : I => FiniteProbabilityWeights.uniform V) J
    (fun a => Finset.univ.image (v a)) (fun a x => f a (fun k => x (v a k)))
    hdisjoint (by
      intro a ha x y hxy
      exact congrArg (f a) (funext fun k =>
        hxy (v a k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))
  simp only [FiniteProbabilityWeights.pi_uniform_mean] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro a ha
  exact uniform_expect_coordinate_pullback (X := fun _ : I => V) (v a) (hv a ha) (f a)

theorem uniform_expect_prod_disjoint_tuples_le {I A K V : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    (J : Finset A) (v : A → K → I)
    (hv : ∀ a ∈ J, Function.Injective (v a))
    (hdisjoint : (J : Set A).Pairwise (fun a b =>
      Disjoint (Finset.univ.image (v a)) (Finset.univ.image (v b))))
    (f : A → (K → V) → ℝ) (B : ℝ)
    (hf : ∀ a ∈ J, ∀ y, 0 ≤ f a y)
    (hmean : ∀ a ∈ J, (𝔼 y : K → V, f a y) ≤ B) :
    (𝔼 x : I → V, ∏ a ∈ J, f a (fun k => x (v a k))) ≤ B ^ J.card := by
  rw [uniform_expect_prod_disjoint_tuples J v hv hdisjoint f,
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro a ha
    exact Finset.expect_nonneg (fun y _ => hf a ha y)
  · exact hmean

theorem uniform_expect_prod_disjoint_permanents {I A R : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [CommRing R] (n : ℕ)
    (J : Finset A) (v : A → Fin n → I)
    (hv : ∀ a ∈ J, Function.Injective (v a))
    (hdisjoint : (J : Set A).Pairwise (fun a b =>
      Disjoint (Finset.univ.image (v a)) (Finset.univ.image (v b))))
    (f : A → R → ℝ) :
    (𝔼 x : (Fin n × I) → R,
      ∏ a ∈ J, f a (Matrix.permanent (fun i j => x (i, v a j)))) =
      ∏ a ∈ J, 𝔼 y : (Fin n × Fin n) → R,
        f a (Matrix.permanent (fun i j => y (i,j))) := by
  let w : A → (Fin n × Fin n) → (Fin n × I) := fun a k => (k.1, v a k.2)
  have hw : ∀ a ∈ J, Function.Injective (w a) := by
    intro a ha k l h
    exact Prod.ext (congrArg (fun z : Fin n × I => z.1) h)
      (hv a ha (congrArg (fun z : Fin n × I => z.2) h))
  have hsep : (J : Set A).Pairwise (fun a b =>
      Disjoint (Finset.univ.image (w a)) (Finset.univ.image (w b))) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hz1
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hz2
    have he : v a k.2 = v b l.2 := congrArg Prod.snd (hk.trans hl.symm)
    exact Finset.disjoint_left.mp (hdisjoint ha hb hab)
      (Finset.mem_image.mpr ⟨k.2, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨l.2, Finset.mem_univ _, he.symm⟩)
  exact uniform_expect_prod_disjoint_tuples J w hw hsep
    (fun a y => f a (Matrix.permanent (fun i j => y (i,j))))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteUniformCoordinateRefresh
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I J X : Type*}

noncomputable def coordinateResamplingEquiv (f : J → I) (hf : Function.Injective f) :
    ((I → X) × (J → X)) ≃ ((I → X) × (J → X)) where
  toFun p := (Function.extend f p.2 p.1, p.1 ∘ f)
  invFun p := (Function.extend f p.2 p.1, p.1 ∘ f)
  left_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        exact hf.extend_apply _ _ j
      · change Function.extend f (p.1 ∘ f) (Function.extend f p.2 p.1) i = p.1 i
        rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    · funext j
      exact hf.extend_apply _ _ j
  right_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        exact hf.extend_apply _ _ j
      · change Function.extend f (p.1 ∘ f) (Function.extend f p.2 p.1) i = p.1 i
        rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    · funext j
      exact hf.extend_apply _ _ j

theorem expect_coordinate_resampling [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype X] [Nonempty X]
    (f : J → I) (hf : Function.Injective f) (F : (I → X) → ℝ) :
    (𝔼 v : I → X, 𝔼 y : J → X, F (Function.extend f y v)) = 𝔼 v : I → X, F v := by
  have he := Fintype.expect_equiv (coordinateResamplingEquiv (X := X) f hf)
    (fun p => F (Function.extend f p.2 p.1)) (fun p => F p.1) (fun _ => rfl)
  simpa only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using he

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem expect_uniform_coordinate_refresh {B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [Nonempty X]
    (b : B) (F : (B → X) → ℝ) :
    (𝔼 c : B → X, 𝔼 d : X, F (Function.update c b d)) = 𝔼 c : B → X, F c := by
  let f : Unit → B := fun _ => b
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have he (c : B → X) (d : Unit → X) :
      Function.extend f d c = Function.update c b (d ()) := by
    funext i
    by_cases hi : i = b
    · subst i
      rw [show Function.extend f d c b = d () from hf.extend_apply d c ()]
      simp
    · have hni : i ∉ Set.range f := by
        rintro ⟨j, hj⟩
        exact hi hj.symm
      rw [Function.extend_apply' d c i hni]
      simp [hi]
  have hx (c : B → X) : (𝔼 d : X, F (Function.update c b d)) =
      𝔼 d : Unit → X, F (Function.extend f d c) := by
    apply Fintype.expect_equiv (Equiv.funUnique Unit X).symm
    intro d
    rw [he]
    rfl
  simp_rw [hx]
  exact expect_coordinate_resampling f hf F

theorem expect_uniform_coordinate {B : Type*} [Fintype B] [DecidableEq B]
    {X : B → Type*} [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    (b : B) (F : X b → ℝ) :
    (𝔼 c : ∀ j, X j, F (c b)) = 𝔼 d : X b, F d := by
  have h := uniform_expect_coordinate_pullback (X := X) (fun _ : Unit => b)
    (fun _ _ _ => Subsingleton.elim _ _) (fun y => F (y ()))
  calc
    _ = 𝔼 y : Unit → X b, F (y ()) := h
    _ = _ := by
      apply Fintype.expect_equiv (Equiv.funUnique Unit (X b))
      intro y
      rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularMultilinearAmbientSublevel
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Classical BigOperators

variable {I J R : Type*} [CommRing R]

theorem degreeOf_polynomialTranslate_le (P : MvPolynomial I R) (v : I → R) (i : I) :
    degreeOf i (polynomialTranslate v P) ≤ degreeOf i P := by
  let w : I → ℕ := Pi.single i 1
  have hP : P ∈ weightedSupportLE w (degreeOf i P) := by
    intro a ha
    change Finsupp.weight w a ≤ degreeOf i P
    rw [Finsupp.weight_single_one_apply]
    exact monomial_le_degreeOf i ha
  have ht := weightedSupportLE_aeval w w (fun j => X j + C (v j))
    (fun j => (weightedSupportLE w (w j)).add_mem
      (weightedSupportLE_X w j) (weightedSupportLE_C w (w j) (v j))) hP
  apply degreeOf_le_iff.mpr
  intro a ha
  have hh : Finsupp.weight w a ≤ degreeOf i P := ht ha
  simpa only [w, Finsupp.weight_single_one_apply] using hh

theorem top_coeff_polynomialTranslate (P : MvPolynomial I R) (v : I → R)
    (a : I →₀ ℕ) (hP : P.totalDegree ≤ a.degree) :
    (polynomialTranslate v P).coeff a = P.coeff a := by
  have ht := polynomialTranslate_sub_mem_weightedSupportLT v (1 : I → ℕ)
    (fun _ => by simp) ((mem_weightedSupportLE_one_iff P a.degree).mpr hP)
  have hz : (polynomialTranslate v P - P).coeff a = 0 := by
    by_contra hn
    have hh : Finsupp.weight (1 : I → ℕ) a < a.degree := ht (mem_support_iff.mpr hn)
    have he : Finsupp.weight (1 : I → ℕ) a = a.degree := by
      simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    rw [he] at hh
    exact (lt_irrefl _) hh
  simpa only [coeff_sub, sub_eq_zero] using hz

theorem degreeOf_killCompl_le (f : J → I) (hf : Function.Injective f)
    (P : MvPolynomial I R) (j : J) :
    degreeOf j (killCompl hf P) ≤ degreeOf (f j) P := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have ham : a.mapDomain f ∈ P.support := by
    simpa only [mem_support_iff, coeff_killCompl] using ha
  have hh := monomial_le_degreeOf (f j) ham
  simpa only [Finsupp.mapDomain_apply_of_injective hf] using hh

noncomputable def conditionPolynomial (f : J → I) (hf : Function.Injective f)
    (v : I → R) (P : MvPolynomial I R) : MvPolynomial J R :=
  killCompl hf (polynomialTranslate (fun i => if i ∈ Set.range f then 0 else v i) P)

theorem degreeOf_conditionPolynomial_le (f : J → I) (hf : Function.Injective f)
    (v : I → R) (P : MvPolynomial I R) (j : J) :
    degreeOf j (conditionPolynomial f hf v P) ≤ degreeOf (f j) P :=
  (degreeOf_killCompl_le f hf _ j).trans (degreeOf_polynomialTranslate_le P _ (f j))

theorem coeff_conditionPolynomial_top (f : J → I) (hf : Function.Injective f)
    (v : I → R) (P : MvPolynomial I R) (a : J →₀ ℕ)
    (hP : P.totalDegree ≤ a.degree) :
    (conditionPolynomial f hf v P).coeff a = P.coeff (a.mapDomain f) := by
  rw [conditionPolynomial, coeff_killCompl]
  apply top_coeff_polynomialTranslate
  simpa only [Finsupp.degree_mapDomain] using hP

theorem eval_conditionPolynomial (f : J → I) (hf : Function.Injective f)
    (v : I → R) (P : MvPolynomial I R) (y : J → R) :
    eval y (conditionPolynomial f hf v P) = eval (Function.extend f y v) P := by
  unfold conditionPolynomial
  induction P using MvPolynomial.induction_on with
  | C c => simp only [polynomialTranslate_C, killCompl_C, eval_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, hP, polynomialTranslate_X, map_add, killCompl_C, eval_C, eval_X]
    congr 1
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      simp only [show f j ∈ Set.range f from ⟨j, rfl⟩, ite_true, add_zero,
        hf.extend_apply]
      rw [← rename_X f j, killCompl_rename_app, eval_X]
    · simp only [hi, ite_false, Function.extend_apply' y v i hi]
      have hz : killCompl hf (X i : MvPolynomial I R) = 0 := by
        simp only [killCompl, aeval_X, hi, dite_false]
      rw [hz, map_zero, zero_add]

theorem conditionPolynomial_fullSquarefree {r : ℕ} (f : Fin r → I)
    (hf : Function.Injective f) (v : I → R) (P : MvPolynomial I R)
    (hP : P.totalDegree ≤ r) (hmulti : ∀ i, degreeOf i P ≤ 1) :
    (∀ j, degreeOf j (conditionPolynomial f hf v P) ≤ 1) ∧
      (conditionPolynomial f hf v P).coeff (fullShiftExponent r) =
        P.coeff ((fullShiftExponent r).mapDomain f) := by
  constructor
  · intro j
    exact (degreeOf_conditionPolynomial_le f hf v P j).trans (hmulti (f j))
  · apply coeff_conditionPolynomial_top
    change P.totalDegree ≤ (fullShiftExponent r).sum (fun _ e => e)
    rwa [fullShiftExponent_sum]

theorem fullShiftExponent_mapDomain [Fintype I] {r : ℕ} (f : Fin r → I)
    (hf : Function.Injective f) :
    (fullShiftExponent r).mapDomain f =
      (SquarefreeIndex.ofFinset (Finset.univ.image f)).val := by
  ext i
  rw [SquarefreeIndex.ofFinset_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective hf, fullShiftExponent_apply]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply, ite_true]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
    have hn : i ∉ Finset.univ.image f := by simpa only [Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_range] using hi
    simp only [hn, ite_false]

theorem expect_eval_conditionPolynomial [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype R]
    (f : J → I) (hf : Function.Injective f) (P : MvPolynomial I R) (F : R → ℝ) :
    (𝔼 v : I → R, 𝔼 y : J → R, F (eval y (conditionPolynomial f hf v P))) =
      𝔼 x : I → R, F (eval x P) := by
  simp only [eval_conditionPolynomial]
  exact expect_coordinate_resampling f hf (fun x => F (eval x P))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem modularPolynomial_zero_reduction {I : Type*} [Fintype I] [DecidableEq I]
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (P : MvPolynomial I (ZMod N)) :
    (𝔼 x : I → ZMod N,
      if ZMod.castHom hMN (ZMod M) (MvPolynomial.eval x P) = 0 then (1 : ℝ) else 0) =
      𝔼 y : I → ZMod M,
        if MvPolynomial.eval y (P.map (ZMod.castHom hMN (ZMod M))) = 0 then (1 : ℝ) else 0 := by
  let f : (I → ZMod N) →+ (I → ZMod M) :=
    { toFun := fun x i => ZMod.castHom hMN (ZMod M) (x i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; exact map_add (ZMod.castHom hMN (ZMod M)) (x i) (y i) }
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun i => ZMod.castHom_surjective hMN (y i)
    exact ⟨x, funext hx⟩
  have h := expect_surjective_hom f hf (fun y =>
    if MvPolynomial.eval y (P.map (ZMod.castHom hMN (ZMod M))) = 0 then (1 : ℝ) else 0)
  convert h using 1
  apply Finset.expect_congr rfl
  intro x _
  rw [MvPolynomial.map_eval]
  rfl

theorem modularAffine_zero_split {X R S : Type*} [Fintype X] [Nonempty X] [Fintype R]
    [Nonempty R] [DecidableEq R] [DecidableEq S] [Zero R] [Add R] [Mul R] [Zero S]
    (g h : X → R) (reduce : R → S) {ε : ℝ} (hε : 0 ≤ ε)
    (hfiber : ∀ c d : R, reduce c ≠ 0 →
      (𝔼 t : R, if t * c + d = 0 then (1 : ℝ) else 0) ≤ ε) :
    (𝔼 x : X, 𝔼 t : R, if t * g x + h x = 0 then (1 : ℝ) else 0) ≤
      (𝔼 x : X, if reduce (g x) = 0 then (1 : ℝ) else 0) + ε := by
  calc
    _ ≤ 𝔼 x : X, ((if reduce (g x) = 0 then (1 : ℝ) else 0) + ε) := by
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : reduce (g x) = 0
      · simp only [hx, ite_true]
        have hle : (𝔼 t : R, if t * g x + h x = 0 then (1 : ℝ) else 0) ≤ 1 := by
          calc
            _ ≤ 𝔼 _t : R, (1 : ℝ) := Finset.expect_le_expect (by intro t _; split_ifs <;> norm_num)
            _ = 1 := Fintype.expect_const _
        linarith
      · simpa only [hx, ite_false, zero_add] using hfiber (g x) (h x) hx
    _ ≤ _ := by
      rw [Finset.expect_add_distrib]
      rw [Fintype.expect_const]

end Erdos3

end

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

private theorem multiaffine_map {I R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial I R) (hP : ∀ i, degreeOf i P ≤ 1) :
    ∀ i, degreeOf i (P.map f) ≤ 1 := by
  intro i
  rw [degreeOf_le_iff]
  intro m hm
  exact degreeOf_le_iff.mp (hP i) m (support_map_subset f P hm)

theorem modularMultilinear_full_sublevel (r : ℕ) {p a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (P : MvPolynomial (Fin (r + 1)) (ZMod (p ^ a)))
    (hP : ∀ i, degreeOf i P ≤ 1)
    (hunit : IsUnit (P.coeff
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (r + 1)))).val)) :
    (𝔼 x : Fin (r + 1) → ZMod (p ^ a),
      if eval x P = 0 then (1 : ℝ) else 0) ≤
        ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
  induction r generalizing a with
  | zero =>
    let G := (finSuccEquiv (ZMod (p ^ a)) 0 P).coeff 1
    let H := (finSuccEquiv (ZMod (p ^ a)) 0 P).coeff 0
    let y : Fin 0 → ZMod (p ^ a) := fun i => Fin.elim0 i
    have hG : IsUnit (eval y G) := by
      have hcoef := fullSquarefree_finSuccEquiv_coeff P
      have hz : (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin 0))).val = 0 := by
        ext i; exact Fin.elim0 i
      rw [hz] at hcoef
      have he : eval y G = G.coeff 0 := by
        have hconst : G = C (G.coeff 0) := by
          have hh := (isEmptyRingEquiv (ZMod (p ^ a)) (Fin 0)).symm_apply_apply G
          simpa only [isEmptyRingEquiv_eq_coeff_zero,
            isEmptyRingEquiv_symm_apply] using hh.symm
        conv_lhs => rw [hconst, eval_C]
      rw [he, hcoef]
      exact hunit
    let : Fact (1 < p ^ 1) := ⟨by simpa using hp.one_lt⟩
    have hc : ZMod.castHom (pow_dvd_pow p (show 1 ≤ a by omega)) (ZMod (p ^ 1))
        (eval y G) ≠ 0 := by
      have hi := hG.map (ZMod.castHom (pow_dvd_pow p (show 1 ≤ a by omega)) (ZMod (p ^ 1)))
      exact hi.ne_zero
    have hf := zmod_prime_power_affine_zero_expect_le_rpow hp (show 1 ≤ 1 by omega)
      (show 1 ≤ a by omega) (eval y G) (eval y H) hc
    rw [expect_fin_cons]
    simp_rw [multiaffine_eval_fin_cons P (hP 0)]
    simp_rw [expect_empty_tuple]
    simp only [Nat.cast_one, zero_add, pow_zero, div_one, one_mul]
    convert hf using 1
    · congr 1; funext t; rw [mul_comm]
    · congr 1; ring
  | succ r ih =>
    let b := (a + 1) / 2
    have hb := modularSublevel_half_depth ha
    let f : ZMod (p ^ a) →+* ZMod (p ^ b) :=
      ZMod.castHom (pow_dvd_pow p hb.2.1) (ZMod (p ^ b))
    let G := (finSuccEquiv (ZMod (p ^ a)) (r + 1) P).coeff 1
    let H := (finSuccEquiv (ZMod (p ^ a)) (r + 1) P).coeff 0
    have hG : ∀ i, degreeOf i G ≤ 1 := multiaffine_finSuccEquiv_coeff P hP 1
    have hGu : IsUnit (G.coeff
        (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (r + 1)))).val) := by
      rw [fullSquarefree_finSuccEquiv_coeff]
      exact hunit
    have hGfu : IsUnit ((G.map f).coeff
        (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (r + 1)))).val) := by
      rw [coeff_map]
      exact hGu.map f
    have hsmall := ih hb.1 (G.map f) (multiaffine_map f G hG) hGfu
    have hbad : (𝔼 y : Fin (r + 1) → ZMod (p ^ a),
        if f (eval y G) = 0 then (1 : ℝ) else 0) ≤
          ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(b : ℝ) / (2 : ℝ) ^ r) := by
      change (𝔼 y : Fin (r + 1) → ZMod (p ^ a),
        if ZMod.castHom (pow_dvd_pow p hb.2.1) (ZMod (p ^ b)) (eval y G) = 0
          then (1 : ℝ) else 0) ≤ _
      rw [modularPolynomial_zero_reduction (pow_dvd_pow p hb.2.1)]
      exact hsmall
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hfiber (c d : ZMod (p ^ a)) (hc : f c ≠ 0) :
        (𝔼 t : ZMod (p ^ a), if t * c + d = 0 then (1 : ℝ) else 0) ≤
          (p : ℝ) ^ (-(a : ℝ) / 2) := by
      have h := zmod_prime_power_affine_zero_expect_le_rpow hp hb.1 hb.2.1 c d hc
      simpa only [mul_comm c] using h.trans (modularSublevel_fiber_exponent hp1 ha)
    have hsplit := modularAffine_zero_split (fun y => eval y G) (fun y => eval y H) f
      (Real.rpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(a : ℝ) / 2)) hfiber
    rw [expect_fin_cons]
    simp_rw [multiaffine_eval_fin_cons P (hP 0)]
    rw [Finset.expect_comm]
    apply hsplit.trans
    apply (add_le_add hbad (le_refl ((p : ℝ) ^ (-(a : ℝ) / 2)))).trans
    simpa only [Nat.succ_sub_one] using
      modularSublevel_induction_bound hp1 ha (Nat.succ_pos r)

end Erdos3

end

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

theorem modularMultilinear_sublevel {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) {p a : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (P : MvPolynomial I (ZMod (p ^ a))) (f : Fin (r + 1) → I)
    (hf : Function.Injective f) (hdeg : P.totalDegree ≤ r + 1)
    (hP : ∀ i, degreeOf i P ≤ 1)
    (hunit : IsUnit (P.coeff ((fullShiftExponent (r + 1)).mapDomain f))) :
    (𝔼 x : I → ZMod (p ^ a), if eval x P = 0 then (1 : ℝ) else 0) ≤
        ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
  rw [← expect_eval_conditionPolynomial f hf P (fun z => if z = 0 then (1 : ℝ) else 0)]
  calc
    _ ≤ 𝔼 _v : I → ZMod (p ^ a),
        ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
      apply Finset.expect_le_expect
      intro v _
      have h := conditionPolynomial_fullSquarefree f hf v P hdeg hP
      apply modularMultilinear_full_sublevel r hp ha _ h.1
      have he : (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (r + 1)))).val =
          fullShiftExponent (r + 1) := by
        ext i
        simp [SquarefreeIndex.ofFinset_apply, fullShiftExponent_apply]
      rw [he, h.2]
      exact hunit
    _ = _ := Fintype.expect_const _

theorem modularMultilinear_sublevel_of_pos {I : Type*} [Fintype I] [DecidableEq I]
    {r p a : ℕ} [NeZero p] (hr : 0 < r) (hp : p.Prime) (ha : 0 < a)
    (P : MvPolynomial I (ZMod (p ^ a))) (f : Fin r → I)
    (hf : Function.Injective f) (hdeg : P.totalDegree ≤ r)
    (hP : ∀ i, degreeOf i P ≤ 1)
    (hunit : IsUnit (P.coeff ((fullShiftExponent r).mapDomain f))) :
    (𝔼 x : I → ZMod (p ^ a), if eval x P = 0 then (1 : ℝ) else 0) ≤
        (r : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ (r - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simpa only [Nat.succ_sub_one] using modularMultilinear_sublevel r hp ha P f hf hdeg hP hunit

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ModularMultilinearAffineCost
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

theorem modularMultilinear_affine_mean_sublevel {I : Type*} [Fintype I] [DecidableEq I]
    {r p a : ℕ} [NeZero p] (hr : 0 < r) (hp : p.Prime) (ha : 0 < a)
    (P : MvPolynomial I (ZMod (p ^ a))) (f : Fin r → I)
    (hf : Function.Injective f) (hdeg : P.totalDegree ≤ r)
    (hP : ∀ i, degreeOf i P ≤ 1)
    (hunit : IsUnit (P.coeff ((fullShiftExponent r).mapDomain f)))
    (offset : (I → ZMod (p ^ a)) → ZMod (p ^ a)) :
    (𝔼 x : I → ZMod (p ^ a), 𝔼 t : ZMod (p ^ a),
      if t * eval x P + offset x = 0 then (1 : ℝ) else 0) ≤
        ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
  let b := (a + 1) / 2
  have hb := modularSublevel_half_depth ha
  let reduce : ZMod (p ^ a) →+* ZMod (p ^ b) :=
    ZMod.castHom (pow_dvd_pow p hb.2.1) (ZMod (p ^ b))
  have hmap : ∀ i, degreeOf i (P.map reduce) ≤ 1 := by
    intro i
    rw [degreeOf_le_iff]
    intro m hm
    exact degreeOf_le_iff.mp (hP i) m (support_map_subset reduce P hm)
  have hunit' : IsUnit ((P.map reduce).coeff ((fullShiftExponent r).mapDomain f)) := by
    rw [coeff_map]
    exact hunit.map reduce
  have hdeg' : (P.map reduce).totalDegree ≤ r := by
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact (le_totalDegree (support_map_subset reduce P hm)).trans hdeg
  have hsmall := modularMultilinear_sublevel_of_pos hr hp hb.1
    (P.map reduce) f hf hdeg' hmap hunit'
  have hbad : (𝔼 x : I → ZMod (p ^ a),
      if reduce (eval x P) = 0 then (1 : ℝ) else 0) ≤
        (r : ℝ) * (p : ℝ) ^ (-(b : ℝ) / (2 : ℝ) ^ (r - 1)) := by
    change (𝔼 x : I → ZMod (p ^ a),
      if ZMod.castHom (pow_dvd_pow p hb.2.1) (ZMod (p ^ b)) (eval x P) = 0
        then (1 : ℝ) else 0) ≤ _
    rw [modularPolynomial_zero_reduction (pow_dvd_pow p hb.2.1)]
    exact hsmall
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hfiber (c d : ZMod (p ^ a)) (hc : reduce c ≠ 0) :
      (𝔼 t : ZMod (p ^ a), if t * c + d = 0 then (1 : ℝ) else 0) ≤
        (p : ℝ) ^ (-(a : ℝ) / 2) := by
    have h := zmod_prime_power_affine_zero_expect_le_rpow hp hb.1 hb.2.1 c d hc
    simpa only [mul_comm c] using h.trans (modularSublevel_fiber_exponent hp1 ha)
  have hsplit := modularAffine_zero_split (fun x => eval x P) offset reduce
    (Real.rpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(a : ℝ) / 2)) hfiber
  exact hsplit.trans ((add_le_add hbad le_rfl).trans
    (modularSublevel_induction_bound hp1 ha hr))

theorem modularMultilinear_gcd_mean_sublevel {I : Type*} [Fintype I] [DecidableEq I]
    {r p a : ℕ} [NeZero p] (hr : 0 < r) (hp : p.Prime) (ha : 0 < a)
    (P : MvPolynomial I (ZMod (p ^ a))) (f : Fin r → I)
    (hf : Function.Injective f) (hdeg : P.totalDegree ≤ r)
    (hP : ∀ i, degreeOf i P ≤ 1)
    (hunit : IsUnit (P.coeff ((fullShiftExponent r).mapDomain f))) :
    (𝔼 x : I → ZMod (p ^ a), ((eval x P).val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)) ≤
        ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
  have h := modularMultilinear_affine_mean_sublevel hr hp ha P f hf hdeg hP hunit
    (fun _ => 0)
  rw [zmod_gcd_expect_eq_mul_zero_expect (p ^ a) (fun x => eval x P)]
  simpa only [add_zero, mul_comm] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDifferencePermanentBlocks
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

variable {R : Type*} [CommSemiring R]

noncomputable def permanentPolynomial (n : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  Matrix.permanent (fun i j => X (i, j))

noncomputable def permanentExponent (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Fin n × Fin n) →₀ ℕ := ∑ i, Finsupp.single (σ i, i) 1

theorem permanentExponent_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n × Fin n) :
    permanentExponent n σ j = if σ j.2 = j.1 then 1 else 0 := by
  rcases j with ⟨a, b⟩
  simp only [permanentExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq,
    and_comm, ite_and]
  simp

theorem permanentExponent_injective (n : ℕ) : Function.Injective (permanentExponent n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hh := congrArg (fun d => d (σ i, i)) h
  simp only [permanentExponent_apply, ite_true] at hh
  by_contra hi
  have hne : τ i ≠ σ i := Ne.symm hi
  simp [hne] at hh

theorem permanentPolynomial_eq_monomial_sum (n : ℕ) :
    permanentPolynomial n (R := R) = ∑ σ : Equiv.Perm (Fin n), monomial (permanentExponent n σ) 1 := by
  unfold permanentPolynomial Matrix.permanent permanentExponent
  apply Finset.sum_congr rfl
  intro σ _
  rw [monomial_sum_one]
  rfl

theorem permanentPolynomial_degreeOf (n : ℕ) (j : Fin n × Fin n) :
    degreeOf j (permanentPolynomial n (R := R)) ≤ 1 := by
  by_cases h : Subsingleton R
  · let := h
    have hp : permanentPolynomial n (R := R) = 0 := Subsingleton.elim _ _
    simp [hp]
  let : Nontrivial R := not_subsingleton_iff_nontrivial.mp h
  rw [permanentPolynomial_eq_monomial_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  rw [degreeOf_monomial_eq _ _ one_ne_zero, permanentExponent_apply]
  split_ifs <;> omega

theorem permanentPolynomial_totalDegree (n : ℕ) :
    (permanentPolynomial n (R := R)).totalDegree ≤ n := by
  by_cases h : Subsingleton R
  · let := h
    have hp : permanentPolynomial n (R := R) = 0 := Subsingleton.elim _ _
    simp [hp]
  let : Nontrivial R := not_subsingleton_iff_nontrivial.mp h
  unfold permanentPolynomial Matrix.permanent
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_finsetProd _ _).trans
  simp [totalDegree_X]

theorem permanentPolynomial_coeff (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permanentPolynomial n (R := R)).coeff (permanentExponent n σ) = 1 := by
  rw [permanentPolynomial_eq_monomial_sum, coeff_sum]
  simp only [coeff_monomial, (permanentExponent_injective n).eq_iff]
  simp

theorem permanentExponent_one_eq_diagonal (n : ℕ) :
    permanentExponent n 1 = (fullShiftExponent n).mapDomain (fun i => (i, i)) := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _)]
  simp only [fullShiftExponent_apply, permanentExponent, Equiv.Perm.one_apply]

theorem permanentPolynomial_diagonal_coefficient (n : ℕ) :
    (permanentPolynomial n (R := R)).coeff
      ((fullShiftExponent n).mapDomain (fun i => (i, i))) = 1 := by
  rw [← permanentExponent_one_eq_diagonal]
  exact permanentPolynomial_coeff n 1

theorem eval_permanentPolynomial (n : ℕ) (x : Fin n × Fin n → R) :
    eval x (permanentPolynomial n) = Matrix.permanent (fun i j => x (i, j)) := by
  simp only [permanentPolynomial, Matrix.permanent, map_sum, map_prod, eval_X]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem permanent_gcd_mean_sublevel {n p a : ℕ} [NeZero p]
    (hn : 0 < n) (hp : p.Prime) (ha : 0 < a) :
    (𝔼 x : (Fin n × Fin n) → ZMod (p ^ a),
      ((Matrix.permanent (fun i j => x (i, j))).val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)) ≤
        ((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n) := by
  have h := modularMultilinear_gcd_mean_sublevel hn hp ha
    (permanentPolynomial n) (fun i => (i, i))
    (fun _ _ h => congrArg Prod.fst h)
    (permanentPolynomial_totalDegree n) (permanentPolynomial_degreeOf n)
    (by rw [permanentPolynomial_diagonal_coefficient]; exact isUnit_one)
  simpa only [eval_permanentPolynomial] using h

theorem permanent_zero_gcd_mean {p a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) :
    (𝔼 x : (Fin 0 × Fin 0) → ZMod (p ^ a),
      ((Matrix.permanent (fun i j => x (i, j))).val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)) =
        1 / (p ^ a : ℕ) := by
  have hm : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hval : (1 : ZMod (p ^ a)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt hm
  have hperm (x : (Fin 0 × Fin 0) → ZMod (p ^ a)) :
      Matrix.permanent (fun i j => x (i, j)) = 1 := Matrix.permanent_isEmpty
  simp only [hperm, hval, Nat.gcd_one_left, Nat.cast_one,
    Fintype.expect_const]

theorem permanent_gcd_mean_sublevel_all {n p a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) :
    (𝔼 x : (Fin n × Fin n) → ZMod (p ^ a),
      ((Matrix.permanent (fun i j => x (i, j))).val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)) ≤
        ((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n) := by
  cases n with
  | zero =>
    rw [permanent_zero_gcd_mean hp ha]
    simp only [Nat.zero_add, Nat.cast_one, pow_zero, div_one, one_mul]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Nat.cast_pow, one_div]
  | succ n => exact permanent_gcd_mean_sublevel (Nat.succ_pos _) hp ha

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem disjoint_permanent_gcd_mean_bound {I A : Type*}
    [Fintype I] [DecidableEq I] {n p a : ℕ} [NeZero p]
    (hn : 0 < n) (hp : p.Prime) (ha : 0 < a)
    (J : Finset A) (v : A → Fin n → I)
    (hv : ∀ b ∈ J, Function.Injective (v b))
    (hdisjoint : (J : Set A).Pairwise (fun b c =>
      Disjoint (Finset.univ.image (v b)) (Finset.univ.image (v c)))) :
    (𝔼 x : (Fin n × I) → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => x (i, v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ J.card := by
  rw [uniform_expect_prod_disjoint_permanents n J v hv hdisjoint
    (fun _ (z : ZMod (p ^ a)) => (z.val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)),
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro b hb
    exact Finset.expect_nonneg (fun x _ => by positivity)
  · intro b hb
    exact permanent_gcd_mean_sublevel hn hp ha

theorem disjoint_permanent_gcd_mean_bound_curried {I A : Type*}
    [Fintype I] [DecidableEq I] {n p a : ℕ} [NeZero p]
    (hn : 0 < n) (hp : p.Prime) (ha : 0 < a)
    (J : Finset A) (v : A → Fin n → I)
    (hv : ∀ b ∈ J, Function.Injective (v b))
    (hdisjoint : (J : Set A).Pairwise (fun b c =>
      Disjoint (Finset.univ.image (v b)) (Finset.univ.image (v c)))) :
    (𝔼 u : Fin n → I → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => u i (v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ J.card := by
  have he : (𝔼 u : Fin n → I → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => u i (v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) =
      (𝔼 x : (Fin n × I) → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => x (i, v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) := by
    apply Fintype.expect_equiv (Equiv.curry (Fin n) I (ZMod (p ^ a))).symm
    intro x
    rfl
  rw [he]
  exact disjoint_permanent_gcd_mean_bound hn hp ha J v hv hdisjoint

theorem disjoint_permanent_gcd_mean_bound_all {I A : Type*}
    [Fintype I] [DecidableEq I] {n p a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (J : Finset A) (v : A → Fin n → I)
    (hv : ∀ b ∈ J, Function.Injective (v b))
    (hdisjoint : (J : Set A).Pairwise (fun b c =>
      Disjoint (Finset.univ.image (v b)) (Finset.univ.image (v c)))) :
    (𝔼 x : (Fin n × I) → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => x (i, v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ J.card := by
  rw [uniform_expect_prod_disjoint_permanents n J v hv hdisjoint
    (fun _ (z : ZMod (p ^ a)) => (z.val.gcd (p ^ a) : ℝ) / (p ^ a : ℕ)),
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro b hb
    exact Finset.expect_nonneg (fun x _ => by positivity)
  · intro b hb
    exact permanent_gcd_mean_sublevel_all hp ha

theorem disjoint_permanent_gcd_mean_bound_curried_all {I A : Type*}
    [Fintype I] [DecidableEq I] {n p a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (J : Finset A) (v : A → Fin n → I)
    (hv : ∀ b ∈ J, Function.Injective (v b))
    (hdisjoint : (J : Set A).Pairwise (fun b c =>
      Disjoint (Finset.univ.image (v b)) (Finset.univ.image (v c)))) :
    (𝔼 u : Fin n → I → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => u i (v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ J.card := by
  have he : (𝔼 u : Fin n → I → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => u i (v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) =
      (𝔼 x : (Fin n × I) → ZMod (p ^ a),
      ∏ b ∈ J, ((Matrix.permanent (fun i j => x (i, v b j))).val.gcd (p ^ a) : ℝ) /
        (p ^ a : ℕ)) := by
    apply Fintype.expect_equiv (Equiv.curry (Fin n) I (ZMod (p ^ a))).symm
    intro x
    rfl
  rw [he]
  exact disjoint_permanent_gcd_mean_bound_all hp ha J v hv hdisjoint

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ModularDesignatedCoefficientRank
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

theorem uniform_expect_coordinate_product {A R : Type*} [Fintype A] [DecidableEq A]
    [Fintype R] (f : A → R → ℝ) :
    (𝔼 c : A → R, ∏ b, f b (c b)) = ∏ b, 𝔼 t : R, f b t := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum, Finset.prod_div_distrib]
  simp [Nat.cast_pow]

theorem uniform_selected_row_zero_probability_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (N : ℕ) [NeZero N] (row : (A → ZMod N) → I → ZMod N)
    (selected : A → I) (offset multiplier : A → ZMod N)
    (hrow : ∀ c b, row c (selected b) = offset b + c b * multiplier b) :
    (𝔼 c : A → ZMod N, if row c = 0 then (1 : ℝ) else 0) ≤
      ∏ b, (Nat.gcd (multiplier b).val N : ℝ) / N := by
  calc
    _ ≤ 𝔼 c : A → ZMod N,
        ∏ b, if c b * multiplier b + offset b = 0 then (1 : ℝ) else 0 := by
      apply Finset.expect_le_expect
      intro c _
      by_cases hc : row c = 0
      · simp only [hc, ite_true]
        have he (b : A) : c b * multiplier b + offset b = 0 := by
          have hz := congrFun hc (selected b)
          rw [hrow] at hz
          simpa only [Pi.zero_apply, add_comm] using hz
        simp only [he, ite_true, Finset.prod_const_one, le_refl]
      · simp only [hc, ite_false]
        exact Finset.prod_nonneg (fun b _ => by split_ifs <;> norm_num)
    _ = ∏ b, 𝔼 t : ZMod N,
        if t * multiplier b + offset b = 0 then (1 : ℝ) else 0 :=
      uniform_expect_coordinate_product (A := A) (R := ZMod N)
        (fun b t => if t * multiplier b + offset b = 0 then (1 : ℝ) else 0)
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro b _
        exact Finset.expect_nonneg (fun t _ => by split_ifs <;> norm_num)
      · intro b _
        simpa only [mul_comm] using zmod_affine_zero_expect_le_gcd N (multiplier b) (offset b)

theorem designatedPolynomial_linearRow_zero_probability_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [decI : DecidableEq I]
    (N : ℕ) [NeZero N] (n : ℕ) (S : A → Finset I)
    (selected : A → I) (hselected : ∀ b, selected b ∈ S b)
    (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod N)) (u : Fin n → I → ZMod N) :
    (𝔼 c : A → ZMod N,
      if polynomialLinearRow (polynomialIterDifference n
        (Q + ∑ b, c b • ∏ i ∈ S b, X i) u) = 0 then (1 : ℝ) else 0) ≤
      ∏ b, (Nat.gcd (squarefreePermanent n ((S b).erase (selected b)) u).val N : ℝ) / N := by
  apply uniform_selected_row_zero_probability_le N _ selected
    (fun b => (polynomialIterDifference n Q u).coeff (Finsupp.single (selected b) 1))
    (fun b => squarefreePermanent n ((S b).erase (selected b)) u)
  intro c b
  have hd : decI =
      (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  rw [hd]
  exact polynomialIterDifference_disjoint_designated_linearCoeff
    Finset.univ S c Q n b (Finset.mem_univ _) (selected b) (hselected b) (hcard b)
      (fun _ _ _ _ hbc => hdisjoint hbc) u

theorem designatedPolynomial_expected_linearRow_zero_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [decI : DecidableEq I]
    {p a n : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (S : A → Finset I) (selected : A → I)
    (hselected : ∀ b, selected b ∈ S b) (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod (p ^ a))) :
    (𝔼 c : A → ZMod (p ^ a), 𝔼 u : Fin n → I → ZMod (p ^ a),
      if polynomialLinearRow (polynomialIterDifference n
        (Q + ∑ b, c b • ∏ i ∈ S b, X i) u) = 0 then (1 : ℝ) else 0) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A := by
  have hc (b : A) : Fintype.card ((S b).erase (selected b)) = n := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hselected b), hcard]
    omega
  let e (b : A) : Fin n ≃ (S b).erase (selected b) := (Fintype.equivFinOfCardEq (hc b)).symm
  let v (b : A) (j : Fin n) : I := (e b j).val
  have hv : ∀ b ∈ (Finset.univ : Finset A), Function.Injective (v b) := by
    intro b _ i j hij
    exact (e b).injective (Subtype.ext hij)
  have hsep : ((Finset.univ : Finset A) : Set A).Pairwise (fun b c =>
      Disjoint (Finset.univ.image (v b)) (Finset.univ.image (v c))) := by
    intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro i hib hic
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hib
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hic
    have hj : v b j ∈ S b := (Finset.mem_erase.mp (e b j).property).2
    have hk' : v b j ∈ S c := hk ▸ (Finset.mem_erase.mp (e c k).property).2
    exact Finset.disjoint_left.mp (hdisjoint hbc) hj hk'
  have hperm (b : A) (u : Fin n → I → ZMod (p ^ a)) :
      squarefreePermanent n ((S b).erase (selected b)) u =
        Matrix.permanent (fun i j => u i (v b j)) :=
    squarefreePermanent_eq_matrix_permanent n _ (e b) u
  rw [Finset.expect_comm]
  calc
    _ ≤ 𝔼 u : Fin n → I → ZMod (p ^ a),
        ∏ b, (Nat.gcd (squarefreePermanent n ((S b).erase (selected b)) u).val
          (p ^ a) : ℝ) / (p ^ a : ℕ) := by
      apply Finset.expect_le_expect
      intro u _
      exact designatedPolynomial_linearRow_zero_probability_le (p ^ a) n S selected
        hselected hcard hdisjoint Q u
    _ ≤ _ := by
      simp_rw [hperm]
      simpa only [Finset.card_univ] using
        disjoint_permanent_gcd_mean_bound_curried_all hp ha Finset.univ v hv hsep

theorem uniform_expect_unit_scaled_coefficients {A R : Type*}
    [Fintype A] [DecidableEq A] [Fintype R] [Monoid R]
    (unit : A → Rˣ) (F : (A → R) → ℝ) :
    (𝔼 c : A → R, F (fun b => (unit b : R) * c b)) = 𝔼 c : A → R, F c := by
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun b => Units.mulLeft (unit b)))
  intro c
  rfl

theorem designatedPolynomial_expected_unit_linearRow_zero_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p a n : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (S : A → Finset I) (selected : A → I)
    (hselected : ∀ b, selected b ∈ S b) (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod (p ^ a))) (unit : A → (ZMod (p ^ a))ˣ) :
    (𝔼 c : A → ZMod (p ^ a), 𝔼 u : Fin n → I → ZMod (p ^ a),
      if polynomialLinearRow (polynomialIterDifference n
        (Q + ∑ b, ((unit b : ZMod (p ^ a)) * c b) • ∏ i ∈ S b, X i) u) = 0
          then (1 : ℝ) else 0) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A := by
  have he := uniform_expect_unit_scaled_coefficients unit (fun c =>
    𝔼 u : Fin n → I → ZMod (p ^ a),
      if polynomialLinearRow (polynomialIterDifference n
        (Q + ∑ b, c b • ∏ i ∈ S b, X i) u) = 0 then (1 : ℝ) else 0)
  rw [he]
  exact designatedPolynomial_expected_linearRow_zero_le hp ha S selected
    hselected hcard hdisjoint Q

theorem designatedPolynomial_expected_rank_failure_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p a n : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (S : A → Finset I) (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod (p ^ a))) (unit : A → (ZMod (p ^ a))ˣ) :
    (𝔼 c : A → ZMod (p ^ a), 𝔼 u : Fin n → I → ZMod (p ^ a),
      if polynomialLinearRow (polynomialIterDifference n
        (Q + ∑ b, ((unit b : ZMod (p ^ a)) * c b) • ∏ i ∈ S b, X i) u) = 0
          then (1 : ℝ) else 0) ≤
      (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A := by
  have hnonempty (b : A) : (S b).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; omega)
  choose selected hselected using hnonempty
  exact designatedPolynomial_expected_unit_linearRow_zero_le hp ha S selected
    hselected hcard hdisjoint Q unit

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ConditionPolynomialMapDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Classical BigOperators

variable {I J R S : Type*} [CommRing R] [CommRing S]

theorem conditionPolynomial_totalDegree_le (f : J → I) (hf : Function.Injective f)
    (v : I → R) (P : MvPolynomial I R) :
    (conditionPolynomial f hf v P).totalDegree ≤ P.totalDegree := by
  let u : I → R := fun i => if i ∈ Set.range f then 0 else v i
  have ht : polynomialTranslate u P ∈ weightedSupportLE (1 : I → ℕ) P.totalDegree := by
    apply weightedSupportLE_aeval (1 : I → ℕ) (1 : I → ℕ)
      (fun i => X i + C (u i))
    · intro i
      exact (weightedSupportLE (1 : I → ℕ) 1).add_mem
        (weightedSupportLE_X _ i) (weightedSupportLE_C _ _ _)
    · exact (mem_weightedSupportLE_one_iff P _).mpr le_rfl
  apply (mem_weightedSupportLE_one_iff _ _).mp
  intro a ha
  change a ∈ (conditionPolynomial f hf v P).support at ha
  have hmem : a.mapDomain f ∈ (polynomialTranslate u P).support := by
    simpa only [conditionPolynomial, u, mem_support_iff, coeff_killCompl] using ha
  have h : Finsupp.weight (fun _ : I => 1) (a.mapDomain f) ≤ P.totalDegree := ht hmem
  change Finsupp.weight (fun _ : J => 1) a ≤ P.totalDegree
  simpa only [← Finsupp.degree_eq_weight_one, Finsupp.degree_mapDomain] using h

theorem conditionPolynomial_map (φ : R →+* S) (f : J → I)
    (hf : Function.Injective f) (v : I → R) (P : MvPolynomial I R) :
    map φ (conditionPolynomial f hf v P) =
      conditionPolynomial f hf (fun i => φ (v i)) (map φ P) := by
  unfold conditionPolynomial
  rw [← killCompl_map, polynomialTranslate_map_coefficients]
  apply congrArg (fun u : I → S => killCompl hf (polynomialTranslate u (map φ P)))
  funext i
  split_ifs <;> simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.BoundedKernelGridEnumerationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finite_card_real_grid_box {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (m N : ℕ) (hm : 0 < m) {B : ℝ}
    (hgrid : S ⊆ realDenominatorGrid m)
    (hbound : ∀ x ∈ S, ∀ i, |x i| ≤ B)
    (hN : (m : ℝ) * B ≤ N) :
    S.Finite ∧ S.ncard ≤ (2 * N + 1) ^ Fintype.card ι := by
  classical
  let z : S → ι → ℤ := fun x => Classical.choose (hgrid x.property)
  have hz (x : S) (i : ι) : (m : ℝ) * x.val i = (z x i : ℝ) :=
    (congrFun (Classical.choose_spec (hgrid x.property)) i).symm
  have hzi (x : S) (i : ι) : z x i ∈ Set.Icc (-(N : ℤ)) N := by
    have hb : |(z x i : ℝ)| ≤ (N : ℝ) := by
      rw [← hz x i, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact (mul_le_mul_of_nonneg_left (hbound x x.property i) (Nat.cast_nonneg m)).trans hN
    apply abs_le.mp
    exact_mod_cast hb
  let f : S → (ι → Set.Icc (-(N : ℤ)) N) := fun x i => ⟨z x i, hzi x i⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi : z x i = z y i := congrArg Subtype.val (congrFun hxy i)
    apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')
    rw [hz, hz, hi]
  let : Finite S := Finite.of_injective f hf
  have hcardI : Fintype.card (Set.Icc (-(N : ℤ)) N) = 2 * N + 1 := by
    have h := Int.card_fintype_Icc_of_le (-(N : ℤ)) N (show -(N : ℤ) ≤ N + 1 by omega)
    omega
  refine ⟨Set.toFinite S, ?_⟩
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcardI] using hc

end Erdos3

end

section

namespace Erdos3

private theorem real_grid_shifted_integer_bound {m N : ℕ} {B x c : ℝ} {z : ℤ}
    (hz : (m : ℝ) * x = z) (hxc : |x - c| ≤ B) (hN : (m : ℝ) * B ≤ N) :
    |((z - ⌊(m : ℝ) * c⌋ : ℤ) : ℝ)| ≤ (N : ℝ) + 1 := by
  have hfloor : |(m : ℝ) * c - (⌊(m : ℝ) * c⌋ : ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one ((m : ℝ) * c)]
  calc
    _ = |(m : ℝ) * (x - c) + ((m : ℝ) * c - (⌊(m : ℝ) * c⌋ : ℤ))| := by
      push_cast
      rw [← hz]
      congr 1
      ring
    _ ≤ |(m : ℝ) * (x - c)| + |(m : ℝ) * c - (⌊(m : ℝ) * c⌋ : ℤ)| := abs_add_le _ _
    _ ≤ (m : ℝ) * B + 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact add_le_add (mul_le_mul_of_nonneg_left hxc (Nat.cast_nonneg m)) hfloor
    _ ≤ _ := by linarith

theorem finite_card_real_grid_window {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (m N : ℕ) (hm : 0 < m) (center : ι → ℝ) {B : ℝ}
    (hgrid : S ⊆ realDenominatorGrid m)
    (hwindow : ∀ x ∈ S, ∀ i, |x i - center i| ≤ B)
    (hN : (m : ℝ) * B ≤ N) :
    S.Finite ∧ S.ncard ≤ (2 * N + 3) ^ Fintype.card ι := by
  classical
  let z : S → ι → ℤ := fun x => Classical.choose (hgrid x.property)
  have hz (x : S) (i : ι) : (m : ℝ) * x.val i = (z x i : ℝ) :=
    (congrFun (Classical.choose_spec (hgrid x.property)) i).symm
  let shift : ι → ℤ := fun i => ⌊(m : ℝ) * center i⌋
  have hzi (x : S) (i : ι) :
      z x i - shift i ∈ Set.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1) := by
    have hb := real_grid_shifted_integer_bound (hz x i) (hwindow x x.property i) hN
    apply abs_le.mp
    exact_mod_cast hb
  let f : S → (ι → Set.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1)) :=
    fun x i => ⟨z x i - shift i, hzi x i⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi : z x i - shift i = z y i - shift i := congrArg Subtype.val (congrFun hxy i)
    have hi' : z x i = z y i := by omega
    apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')
    rw [hz, hz, hi']
  let : Finite S := Finite.of_injective f hf
  have hcardI : Fintype.card (Set.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1)) = 2 * N + 3 := by
    have h := Int.card_fintype_Icc_of_le (-((N : ℤ) + 1)) ((N : ℤ) + 1)
      (show -((N : ℤ) + 1) ≤ (N : ℤ) + 1 + 1 by omega)
    omega
  refine ⟨Set.toFinite S, ?_⟩
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcardI] using hc

theorem exists_real_grid_window_enumeration {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 0 < m) (center : ι → ℝ) (B : ℝ) :
    ∃ n : ℕ, n ≤ (2 * ⌈(m : ℝ) * B⌉₊ + 3) ^ Fintype.card ι ∧
      ∃ candidate : Fin n → ι → ℝ,
        (∀ j, candidate j ∈ realDenominatorGrid m ∧ ∀ i, |candidate j i - center i| ≤ B) ∧
        ∀ x : ι → ℝ, x ∈ realDenominatorGrid m →
          (∀ i, |x i - center i| ≤ B) → ∃ j, candidate j = x := by
  classical
  let S : Set (ι → ℝ) := {x | x ∈ realDenominatorGrid m ∧ ∀ i, |x i - center i| ≤ B}
  obtain ⟨hSfin, hScard⟩ := finite_card_real_grid_window S m ⌈(m : ℝ) * B⌉₊ hm center
    (fun _ hx => hx.1) (fun _ hx => hx.2) (Nat.le_ceil _)
  let : Fintype S := hSfin.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, ?_, fun j => (e.symm j).val, fun j => (e.symm j).property, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hScard
  · intro x hx hxbound
    let v : S := ⟨x, hx, hxbound⟩
    exact ⟨e v, congrArg Subtype.val (e.symm_apply_apply v)⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_scalar_rational_grid_window (q : ℕ) (hq : 0 < q) (c B : ℝ) :
    ∃ S : Finset ℚ, S.card ≤ 2 * ⌈(q : ℝ) * B⌉₊ + 3 ∧
      ∀ r : ℚ, r ∈ S ↔
        (∃ z : ℤ, (r : ℝ) = (z : ℝ) / q) ∧ |(r : ℝ) - c| ≤ B := by
  classical
  let S : Set ℚ := {r | (∃ z : ℤ, (r : ℝ) = (z : ℝ) / q) ∧ |(r : ℝ) - c| ≤ B}
  let f : ℚ → Unit → ℝ := fun r _ => r
  let V : Set (Unit → ℝ) := f '' S
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hgrid : V ⊆ realDenominatorGrid q := by
    rintro v ⟨r, ⟨⟨z, hz⟩, _⟩, rfl⟩
    refine ⟨fun _ => z, ?_⟩
    funext i
    change (z : ℝ) = (q : ℝ) * (r : ℝ)
    rw [hz]
    field_simp
  have hwindow : ∀ v ∈ V, ∀ i, |v i - c| ≤ B := by
    rintro v ⟨r, hr, rfl⟩ i
    exact hr.2
  obtain ⟨hVfin, hVcard⟩ := finite_card_real_grid_window V q ⌈(q : ℝ) * B⌉₊ hq
    (fun _ => c) hgrid hwindow (Nat.le_ceil _)
  have hinj : Function.Injective f := by
    intro r t h
    have hr : (r : ℝ) = (t : ℝ) := congrFun h ()
    exact_mod_cast hr
  have hmaps : Set.MapsTo f S V := fun r hr => ⟨r, hr, rfl⟩
  have hSfin : S.Finite := Set.Finite.of_injOn hmaps hinj.injOn hVfin
  have hcard : S.ncard ≤ 2 * ⌈(q : ℝ) * B⌉₊ + 3 := by
    have h := (Set.ncard_le_ncard_of_injOn f hmaps hinj.injOn hVfin).trans hVcard
    simpa only [Fintype.card_unit, pow_one] using h
  refine ⟨hSfin.toFinset, ?_, ?_⟩
  · simpa only [Set.ncard_eq_toFinset_card S hSfin] using hcard
  · intro r
    exact hSfin.mem_toFinset

end Erdos3

end

section

namespace Erdos3

theorem real_grid_window_count_le_exp (d m : ℕ) {B p : ℝ}
    (hp : 0 ≤ p) (hB0 : 0 ≤ B) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ Real.exp p) (hB : B ≤ Real.exp p) :
    (((2 * ⌈(m : ℝ) * B⌉₊ + 3) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 3) ^ 3) := by
  have hprod : (m : ℝ) * B ≤ Real.exp (2 * p) := by
    simpa only [two_mul, Real.exp_add] using
      mul_le_mul hm hB hB0 (Real.exp_nonneg p)
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) hB0)).le
  have hone : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by linarith)
  have hseven : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hbase : ((2 * ⌈(m : ℝ) * B⌉₊ + 3 : ℕ) : ℝ) ≤ Real.exp (2 * p + 6) := by
    rw [Real.exp_add]
    push_cast
    have h := mul_le_mul_of_nonneg_left hseven (Real.exp_nonneg (2 * p))
    nlinarith
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (2 * p + 6)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = Real.exp ((d : ℝ) * (2 * p + 6)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (p * (2 * p + 6)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hp (sq_nonneg p)]

theorem exists_real_grid_window_enumeration_exp {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 0 < m) (center : ι → ℝ) {B p : ℝ}
    (hp : 0 ≤ p) (hB0 : 0 ≤ B) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hmp : (m : ℝ) ≤ Real.exp p) (hB : B ≤ Real.exp p) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∃ candidate : Fin n → ι → ℝ,
        (∀ j, candidate j ∈ realDenominatorGrid m ∧ ∀ i, |candidate j i - center i| ≤ B) ∧
        ∀ x : ι → ℝ, x ∈ realDenominatorGrid m →
          (∀ i, |x i - center i| ≤ B) → ∃ j, candidate j = x := by
  obtain ⟨n, hn, candidate, hmem, hcover⟩ := exists_real_grid_window_enumeration m hm center B
  exact ⟨n, (Nat.cast_le.mpr hn).trans
    (real_grid_window_count_le_exp (Fintype.card ι) m hp hB0 hd hmp hB), candidate, hmem, hcover⟩

theorem exists_uniform_real_grid_window_enumeration (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (m : ℕ), 0 < m →
      ∀ (center : ι → ℝ) (B p : ℝ), 0 ≤ p → 0 ≤ B → (Fintype.card ι : ℝ) ≤ p →
      (m : ℝ) ≤ Real.exp ((p + a) ^ a) → B ≤ Real.exp ((p + a) ^ a) →
      ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ candidate : Fin n → ι → ℝ,
          (∀ j, candidate j ∈ realDenominatorGrid m ∧ ∀ i, |candidate j i - center i| ≤ B) ∧
          ∀ x : ι → ℝ, x ∈ realDenominatorGrid m →
            (∀ i, |x i - center i| ≤ B) → ∃ j, candidate j = x := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro ι _ m hm center B p hp hB0 hd hmcap hBcap
  let q := p + (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
  have haq : (p + a) ^ a ≤ q := le_add_of_nonneg_left hp
  obtain ⟨n, hn, candidate, hmem, hcover⟩ := exists_real_grid_window_enumeration_exp m hm center
    hq hB0 (hd.trans hpq) (hmcap.trans (Real.exp_le_exp.mpr haq))
    (hBcap.trans (Real.exp_le_exp.mpr haq))
  refine ⟨n, hn.trans (Real.exp_le_exp.mpr ?_), candidate, hmem, hcover⟩
  simpa [q, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup
open Module

variable {ι L G : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra ℝ L] [Group G]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_bounded_kernel_grid_enumeration [IsScalarTower ℚ ℝ L] (b : Basis ι ℝ L)
    (π : NilpotentLieBCHGroup L s hnil →* G) (m N : ℕ) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (hN : (m : ℝ) * B ≤ N) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (2 * N + 1) ^ Fintype.card ι ∧
      ∃ center : Fin n → NilpotentLieBCHGroup L s hnil,
        (∀ j, π (center j) = 1 ∧ (∀ i, |b.repr (center j).coord i| ≤ B) ∧
          b.equivFun (center j).coord ∈ realDenominatorGrid m) ∧
        ∀ g : NilpotentLieBCHGroup L s hnil, π g = 1 →
          (∀ i, |b.repr g.coord i| ≤ B) →
          b.equivFun g.coord ∈ realDenominatorGrid m → ∃ j, center j = g := by
  classical
  let A : Set (ι → ℝ) := {x | x ∈ realDenominatorGrid m ∧ ∀ i, |x i| ≤ B}
  obtain ⟨hAfin, hAcard⟩ := finite_card_real_grid_box A m N hm
    (fun _ hx => hx.1) (fun _ hx => hx.2) hN
  let S : Set (NilpotentLieBCHGroup L s hnil) :=
    {g | π g = 1 ∧ (∀ i, |b.repr g.coord i| ≤ B) ∧
      b.equivFun g.coord ∈ realDenominatorGrid m}
  let f : NilpotentLieBCHGroup L s hnil → (ι → ℝ) := fun g => b.equivFun g.coord
  have hf : Function.Injective f := by
    intro g h hgh
    apply NilpotentLieBCHGroup.ext
    exact b.equivFun.injective hgh
  have hmaps : Set.MapsTo f S A := by
    intro g hg
    exact ⟨hg.2.2, by simpa only [f, Basis.equivFun_apply] using hg.2.1⟩
  have hSfin : S.Finite := Set.Finite.of_injOn hmaps hf.injOn hAfin
  have hScard : S.ncard ≤ (2 * N + 1) ^ Fintype.card ι :=
    (Set.ncard_le_ncard_of_injOn f hmaps hf.injOn hAfin).trans hAcard
  let : Fintype S := hSfin.fintype
  have hone : (1 : NilpotentLieBCHGroup L s hnil) ∈ S := by
    refine ⟨map_one π, ?_, ?_⟩
    · simpa only [coord_one, map_zero, Finsupp.zero_apply, abs_zero] using fun _ : ι => hB
    · simpa only [coord_one, map_zero] using realDenominatorGrid_zero (ι := ι) m
  let : Nonempty S := ⟨⟨1, hone⟩⟩
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, Fintype.card_pos, ?_, fun j => (e.symm j).val,
    fun j => (e.symm j).property, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hScard
  · intro g hmark hbound hgrid
    let x : S := ⟨g, hmark, hbound, hgrid⟩
    exact ⟨e x, congrArg Subtype.val (e.symm_apply_apply x)⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

private theorem real_grid_integer_box_count_bound (d m : ℕ) {B p : ℝ}
    (hp : 0 ≤ p) (hB0 : 0 ≤ B) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ Real.exp p) (hB : B ≤ Real.exp p) :
    (((2 * ⌈(m : ℝ) * B⌉₊ + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  have hprod : (m : ℝ) * B ≤ Real.exp (2 * p) := by
    simpa only [two_mul, Real.exp_add] using
      mul_le_mul hm hB hB0 (Real.exp_nonneg p)
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) hB0)).le
  have hone : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by linarith)
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbase : ((2 * ⌈(m : ℝ) * B⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp (2 * p + 4) := by
    rw [Real.exp_add]
    push_cast
    have h := mul_le_mul_of_nonneg_left hfive (Real.exp_nonneg (2 * p))
    nlinarith
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (2 * p + 4)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = Real.exp ((d : ℝ) * (2 * p + 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (p * (2 * p + 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hp (sq_nonneg p)]

namespace NilpotentLieBCHGroup
open Module

variable {ι L G : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L] [Group G]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_bounded_kernel_grid_enumeration_exp (b : Basis ι ℝ L)
    (π : NilpotentLieBCHGroup L s hnil →* G) (m : ℕ) (hm : 0 < m)
    {B p : ℝ} (hp : 0 ≤ p) (hB0 : 0 ≤ B) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hmp : (m : ℝ) ≤ Real.exp p) (hB : B ≤ Real.exp p) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ∃ center : Fin n → NilpotentLieBCHGroup L s hnil,
        (∀ j, π (center j) = 1 ∧ (∀ i, |b.repr (center j).coord i| ≤ B) ∧
          b.equivFun (center j).coord ∈ realDenominatorGrid m) ∧
        ∀ g : NilpotentLieBCHGroup L s hnil, π g = 1 →
          (∀ i, |b.repr g.coord i| ≤ B) →
          b.equivFun g.coord ∈ realDenominatorGrid m → ∃ j, center j = g := by
  obtain ⟨n, hn, hcard, center, hcenters, hcover⟩ :=
    exists_bounded_kernel_grid_enumeration b π m ⌈(m : ℝ) * B⌉₊ hm hB0 (Nat.le_ceil _)
  refine ⟨n, hn, ?_, center, hcenters, hcover⟩
  exact (Nat.cast_le.mpr hcard).trans
    (real_grid_integer_box_count_bound (Fintype.card ι) m hp hB0 hd hmp hB)

theorem exists_uniform_bounded_kernel_grid_enumeration (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L G : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L] [Group G]
      {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
      (b : Basis ι ℝ L) (π : NilpotentLieBCHGroup L s hnil →* G)
      (m : ℕ), 0 < m → ∀ (B p : ℝ), 0 ≤ p → 0 ≤ B →
      (Fintype.card ι : ℝ) ≤ p →
      (m : ℝ) ≤ Real.exp ((p + a) ^ a) → B ≤ Real.exp ((p + a) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ center : Fin n → NilpotentLieBCHGroup L s hnil,
          (∀ j, π (center j) = 1 ∧ (∀ i, |b.repr (center j).coord i| ≤ B) ∧
            b.equivFun (center j).coord ∈ realDenominatorGrid m) ∧
          ∀ g : NilpotentLieBCHGroup L s hnil, π g = 1 →
            (∀ i, |b.repr g.coord i| ≤ B) →
            b.equivFun g.coord ∈ realDenominatorGrid m → ∃ j, center j = g := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 2) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro ι L G _ _ _ _ _ _ s hnil b π m hm B p hp hB0 hd hmcap hBcap
  let q := p + (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
  have haq : (p + a) ^ a ≤ q := le_add_of_nonneg_left hp
  obtain ⟨n, hn, hcard, center, hcenters, hcover⟩ :=
    exists_bounded_kernel_grid_enumeration_exp b π m hm hq hB0 (hd.trans hpq)
      (hmcap.trans (Real.exp_le_exp.mpr haq)) (hBcap.trans (Real.exp_le_exp.mpr haq))
  refine ⟨n, hn, hcard.trans (Real.exp_le_exp.mpr ?_), center, hcenters, hcover⟩
  simpa [q, Polynomial.eval₂_pow] using hbudget p hp

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CylinderJointMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

structure FiniteProbabilityCoupling {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) where
  law : FiniteProbabilityWeights (X × Y)
  left_mean : ∀ f : X → ℝ, law.mean (fun z => f z.1) = p.mean f
  right_mean : ∀ f : Y → ℝ, law.mean (fun z => f z.2) = q.mean f

noncomputable def FiniteProbabilityCoupling.ofKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (K : X → FiniteProbabilityWeights Y)
    (hK : ∀ f : Y → ℝ, p.mean (fun x => (K x).mean f) = q.mean f) :
    FiniteProbabilityCoupling p q where
  law := p.joint K
  left_mean f := by simp only [FiniteProbabilityWeights.joint_mean, FiniteProbabilityWeights.mean_const]
  right_mean f := by rw [FiniteProbabilityWeights.joint_mean]; exact hK f

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

noncomputable def productCouplingPairing (f : (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) : ℝ :=
  (FiniteProbabilityWeights.pi (fun i => (c i).law)).mean
    (fun z => f (fun i => (z i).1) * g (fun i => (z i).2))

theorem productCoupling_left_mean (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => (c i).law)).mean (fun z => f (fun i => (z i).1)) =
      (FiniteProbabilityWeights.pi μ).mean f :=
  productMean_coordinate_transport _ μ (fun _ => Prod.fst) (fun i => (c i).left_mean) f

theorem productCoupling_right_mean (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => (c i).law)).mean (fun z => f (fun i => (z i).2)) =
      (FiniteProbabilityWeights.pi ν).mean f :=
  productMean_coordinate_transport _ ν (fun _ => Prod.snd) (fun i => (c i).right_mean) f

theorem productCouplingPairing_sq_le (f : (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) :
    productCouplingPairing c f g ^ 2 ≤
      (FiniteProbabilityWeights.pi μ).mean (fun x => f x ^ 2) *
      (FiniteProbabilityWeights.pi ν).mean (fun y => g y ^ 2) := by
  have h := (FiniteProbabilityWeights.pi (fun i => (c i).law)).mean_mul_sq_le
    (fun z => f (fun i => (z i).1)) (fun z => g (fun i => (z i).2))
  rw [productCoupling_left_mean c (fun x => f x ^ 2),
    productCoupling_right_mean c (fun y => g y ^ 2)] at h
  exact h

theorem productCouplingPairing_ANOVA_ne (S T : Finset ι) (hST : S ≠ T)
    (f : (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVA μ S f) (productANOVA ν T g) = 0 := by
  have h := productANOVA_orthogonal (fun i => (c i).law) S T hST
    (fun z => f (fun i => (z i).1)) (fun z => g (fun i => (z i).2))
  simpa only [productCouplingPairing, productANOVA_coordinate_transport _ μ (fun _ => Prod.fst) (fun i => (c i).left_mean),
    productANOVA_coordinate_transport _ ν (fun _ => Prod.snd) (fun i => (c i).right_mean)] using h

theorem productCouplingPairing_truncation (D : Finset (Finset ι))
    (f : (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVATruncation μ D f) (productANOVATruncation ν D g) =
      ∑ S ∈ D, productCouplingPairing c (productANOVA μ S f) (productANOVA ν S g) := by
  simp only [productCouplingPairing, productANOVATruncation, Finset.sum_mul,
    Finset.mul_sum, FiniteProbabilityWeights.mean_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_eq_single S]
  · intro T _ hTS
    simpa only [productCouplingPairing] using productCouplingPairing_ANOVA_ne c T S hTS f g
  · exact fun hn => False.elim (hn hS)

theorem productCouplingPairing_truncation_sq_le (D : Finset (Finset ι))
    (f : (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVATruncation μ D f) (productANOVATruncation ν D g) ^ 2 ≤
      productANOVAEnergy μ D f * productANOVAEnergy ν D g := by
  simpa only [productANOVAEnergy_square] using
    productCouplingPairing_sq_le c (productANOVATruncation μ D f) (productANOVATruncation ν D g)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem ProductDependsOn.coordinateMap {ι : Type*} {X Y : ι → Type*} {S : Finset ι}
    {f : (∀ i, Y i) → ℝ} (hf : ProductDependsOn S f) (F : ∀ i, X i → Y i) :
    ProductDependsOn S (fun x => f (fun i => F i (x i))) := by
  intro x y hxy
  exact hf _ _ (fun i hi => congrArg (F i) (hxy i hi))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_blocks (I J : Finset ι) (hIJ : Disjoint I J)
    (u v : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ)
    (hu : ProductDependsOn I u) (hv : ProductDependsOn J v)
    (hf : ProductDependsOn I f) (hg : ProductDependsOn J g) :
    productCouplingPairing c (fun x => u x * v x) (fun y => f y * g y) =
      productCouplingPairing c u f * productCouplingPairing c v g := by
  have hl : ProductDependsOn I (fun z : ∀ i, X i × Y i => u (fun i => (z i).1) * f (fun i => (z i).2)) := by
    simpa only [Finset.union_self] using (hu.coordinateMap (fun _ => Prod.fst)).mul
      (hf.coordinateMap (fun _ => Prod.snd))
  have hr : ProductDependsOn J (fun z : ∀ i, X i × Y i => v (fun i => (z i).1) * g (fun i => (z i).2)) := by
    simpa only [Finset.union_self] using (hv.coordinateMap (fun _ => Prod.fst)).mul
      (hg.coordinateMap (fun _ => Prod.snd))
  calc
    _ = (FiniteProbabilityWeights.pi (fun i => (c i).law)).mean
        (fun z => (u (fun i => (z i).1) * f (fun i => (z i).2)) *
          (v (fun i => (z i).1) * g (fun i => (z i).2))) := by
      unfold productCouplingPairing
      congr 1
      funext z
      ring
    _ = _ := productMean_mul_disjoint _ I J hIJ _ _ hl hr

theorem productCouplingPairing_ANOVA_blocks (I J A B : Finset ι) (hIJ : Disjoint I J)
    (hAI : A ⊆ I) (hBJ : B ⊆ J)
    (u v : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ)
    (hu : ProductDependsOn I u) (hv : ProductDependsOn J v)
    (hf : ProductDependsOn I f) (hg : ProductDependsOn J g) :
    productCouplingPairing c (productANOVA μ (A ∪ B) (fun x => u x * v x))
      (productANOVA ν (A ∪ B) (fun y => f y * g y)) =
      productCouplingPairing c (productANOVA μ A u) (productANOVA ν A f) *
        productCouplingPairing c (productANOVA μ B v) (productANOVA ν B g) := by
  have hx := funext (productANOVA_mul_blocks μ I J A B hIJ hAI hBJ u v hu hv)
  have hy := funext (productANOVA_mul_blocks ν I J A B hIJ hAI hBJ f g hf hg)
  rw [hx, hy]
  exact productCouplingPairing_blocks c A B (hIJ.mono hAI hBJ) _ _ _ _
    (productANOVA_depends μ A u) (productANOVA_depends μ B v)
    (productANOVA_depends ν A f) (productANOVA_depends ν B g)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_complete_inside (I J B : Finset ι) (hIJ : Disjoint I J) (hBJ : B ⊆ J)
    (u v : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ)
    (hu : ProductDependsOn I u) (hv : ProductDependsOn J v)
    (hf : ProductDependsOn I f) (hg : ProductDependsOn J g) :
    (∑ A ∈ I.powerset, productCouplingPairing c (productANOVA μ (A ∪ B) (fun x => u x * v x))
      (productANOVA ν (A ∪ B) (fun y => f y * g y))) =
      productCouplingPairing c u f * productCouplingPairing c (productANOVA μ B v) (productANOVA ν B g) := by
  calc
    _ = ∑ A ∈ I.powerset, productCouplingPairing c (productANOVA μ A u) (productANOVA ν A f) *
        productCouplingPairing c (productANOVA μ B v) (productANOVA ν B g) := by
      apply Finset.sum_congr rfl
      intro A hA
      exact productCouplingPairing_ANOVA_blocks c I J A B hIJ (Finset.mem_powerset.mp hA) hBJ u v f g hu hv hf hg
    _ = _ := by
      rw [← Finset.sum_mul, ← productCouplingPairing_truncation,
        productANOVATruncation_of_depends μ I u hu, productANOVATruncation_of_depends ν I f hf]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

noncomputable def productCouplingAtomMass (I : Finset ι) (x : ∀ i, X i) (y : ∀ i, Y i) : ℝ :=
  productFiberMass (FiniteProbabilityWeights.pi (fun i => (c i).law)).weight I (fun i => (x i, y i))

theorem productCouplingPairing_indicators (I : Finset ι) (x : ∀ i, X i) (y : ∀ i, Y i) :
    productCouplingPairing c (productFiberIndicator I x) (productFiberIndicator I y) =
      productCouplingAtomMass c I x y := by
  unfold productCouplingPairing productCouplingAtomMass productFiberMass FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  have he : (∀ i ∈ I, z i = (x i, y i)) ↔
      ((∀ i ∈ I, (z i).1 = x i) ∧ (∀ i ∈ I, (z i).2 = y i)) := by
    simp only [Prod.ext_iff, forall_and]
  unfold productFiberIndicator
  dsimp only
  split_ifs <;> norm_num <;> aesop

theorem productCouplingAtomMass_nonneg (I : Finset ι) (x : ∀ i, X i) (y : ∀ i, Y i) :
    0 ≤ productCouplingAtomMass c I x y :=
  productFiberMass_nonneg _ (FiniteProbabilityWeights.pi (fun i => (c i).law)).nonneg I _

theorem productCouplingAtomMass_le_one (I : Finset ι) (x : ∀ i, X i) (y : ∀ i, Y i) :
    productCouplingAtomMass c I x y ≤ 1 := by
  apply (FiniteProbabilityWeights.mean_mono _ (g := fun _ => (1 : ℝ)) _).trans_eq
    (FiniteProbabilityWeights.mean_const _ 1)
  intro z
  unfold productFiberIndicator
  split_ifs <;> norm_num

theorem productCouplingPairing_complete_atom (I B : Finset ι) (hB : B ⊆ Iᶜ)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    (∑ A ∈ I.powerset, productCouplingPairing c
      (productANOVA μ (A ∪ B) (fun z => productFiberIndicator I x z * w z))
      (productANOVA ν (A ∪ B) (fun z => productFiberIndicator I y z * f z))) =
      productCouplingAtomMass c I x y *
        productCouplingPairing c (productANOVA μ B (productSectionAverage μ I I x w))
          (productANOVA ν B (productSectionAverage ν I I y f)) := by
  rw [← productFiberIndicator_mul_section μ I x w, ← productFiberIndicator_mul_section ν I y f]
  rw [productCouplingPairing_complete_inside c I Iᶜ B disjoint_compl_right hB
    _ _ _ _ (productFiberIndicator_depends I x) (productSectionAverage_depends μ I I x w)
    (productFiberIndicator_depends I y) (productSectionAverage_depends ν I I y f),
    productCouplingPairing_indicators]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_sum_left {α : Type*} (s : Finset α)
    (f : α → (∀ i, X i) → ℝ) (g : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (fun x => ∑ a ∈ s, f a x) g =
      ∑ a ∈ s, productCouplingPairing c (f a) g := by
  simp only [productCouplingPairing, Finset.sum_mul, FiniteProbabilityWeights.mean_sum]

theorem productCouplingPairing_sum_right {α : Type*} (s : Finset α)
    (f : (∀ i, X i) → ℝ) (g : α → (∀ i, Y i) → ℝ) :
    productCouplingPairing c f (fun y => ∑ a ∈ s, g a y) =
      ∑ a ∈ s, productCouplingPairing c f (g a) := by
  simp only [productCouplingPairing, Finset.mul_sum, FiniteProbabilityWeights.mean_sum]

theorem productCouplingAtomMass_sum_right (I : Finset ι)
    (x : ∀ i, X i) (base : ∀ i, Y i) :
    (∑ a : ∀ i : I, Y i, productCouplingAtomMass c I x (productSubtypePoint I a base)) =
      productFiberMass (FiniteProbabilityWeights.pi μ).weight I x := by
  simp_rw [← productCouplingPairing_indicators]
  rw [← productCouplingPairing_sum_right]
  simp_rw [productFiberIndicator_sum_subtype]
  simpa only [productCouplingPairing, mul_one, productFiberMass, FiniteProbabilityWeights.mean]
    using productCoupling_left_mean c (productFiberIndicator I x)

theorem productCouplingAtomMass_sum_left (I : Finset ι)
    (base : ∀ i, X i) (y : ∀ i, Y i) :
    (∑ a : ∀ i : I, X i, productCouplingAtomMass c I (productSubtypePoint I a base) y) =
      productFiberMass (FiniteProbabilityWeights.pi ν).weight I y := by
  simp_rw [← productCouplingPairing_indicators]
  rw [← productCouplingPairing_sum_left]
  simp_rw [productFiberIndicator_sum_subtype]
  simpa only [productCouplingPairing, one_mul, productFiberMass, FiniteProbabilityWeights.mean]
    using productCoupling_right_mean c (productFiberIndicator I y)

theorem productCouplingAtomMass_sum (I : Finset ι) (baseX : ∀ i, X i) (baseY : ∀ i, Y i) :
    (∑ a : ∀ i : I, X i, ∑ b : ∀ i : I, Y i,
      productCouplingAtomMass c I (productSubtypePoint I a baseX) (productSubtypePoint I b baseY)) = 1 := by
  simp_rw [productCouplingAtomMass_sum_right]
  rw [productFiberMass_sum_subtype, (FiniteProbabilityWeights.pi μ).total]

theorem productCouplingPairing_atom_partition (I : Finset ι)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c w f =
      ∑ a : ∀ i : I, X i, ∑ b : ∀ i : I, Y i,
        productCouplingPairing c
          (fun x => productFiberIndicator I (productSubtypePoint I a baseX) x * w x)
          (fun y => productFiberIndicator I (productSubtypePoint I b baseY) y * f y) := by
  simp_rw [← productCouplingPairing_sum_right, productFiberIndicator_partition]
  rw [← productCouplingPairing_sum_left]
  simp_rw [productFiberIndicator_partition]

theorem productCouplingAtomMass_weighted_error (I : Finset ι)
    (x : ∀ i, X i) (base : ∀ i, Y i) (e : (∀ i : I, Y i) → ℝ) {E : ℝ}
    (he : ∀ a, |e a| ≤ E) :
    |∑ a : ∀ i : I, Y i, productCouplingAtomMass c I x (productSubtypePoint I a base) * e a| ≤
      productFiberMass (FiniteProbabilityWeights.pi μ).weight I x * E := by
  calc
    _ ≤ ∑ a : ∀ i : I, Y i, |productCouplingAtomMass c I x (productSubtypePoint I a base) * e a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ∀ i : I, Y i, productCouplingAtomMass c I x (productSubtypePoint I a base) * |e a| := by
      apply Finset.sum_congr rfl
      intro a _
      rw [abs_mul, abs_of_nonneg (productCouplingAtomMass_nonneg c I x _)]
    _ ≤ ∑ a : ∀ i : I, Y i, productCouplingAtomMass c I x (productSubtypePoint I a base) * E :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (he a) (productCouplingAtomMass_nonneg c I x _))
    _ = _ := by rw [← Finset.sum_mul, productCouplingAtomMass_sum_right]

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

noncomputable def ProductCylinder.referenceMass (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (c : ProductCylinder X) : ℝ :=
  productFiberMass (FiniteProbabilityWeights.pi μ).weight c.1 (c.assignment base)

theorem ProductCylinder.referenceMass_mul_mass (c : ProductCylinder X)
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) :
    c.referenceMass μ base * c.mass μ base (observedProductDensity μ p F w) = p.mean (c.cut F w) := by
  classical
  have h := observedProductDensity_fiber_identity μ hμ p F w c.1 (c.assignment base)
  change c.referenceMass μ base * c.mass μ base (observedProductDensity μ p F w) = _ at h
  rw [h]
  congr 1
  funext z
  unfold productFiberIndicator ProductCylinder.cut
  by_cases hc : c.Contains (F z)
  · have hc' := (c.contains_iff base (F z)).mp hc
    rw [ite_eq_left hc', ite_eq_left hc, mul_one]
  · have hc' : ¬ (∀ i ∈ c.1, F z i = c.assignment base i) :=
      fun hi => hc ((c.contains_iff base (F z)).mpr hi)
    rw [ite_eq_right hc', ite_eq_right hc, mul_zero]

theorem ProductCylinder.referenceMass_mul_cut_mass (c : ProductCylinder X)
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) :
    c.referenceMass μ base * c.mass μ base (observedProductDensity μ p F (c.cut F w)) =
      p.mean (c.cut F w) := by
  rw [c.mass_cut_self μ base p F w]
  exact c.referenceMass_mul_mass μ hμ base p F w

theorem CylinderRemovalChain.reference_mass_sum
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) :
    ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => cf.1.referenceMass μ base * cf.1.mass μ base (observedProductDensity μ p F cf.2))).sum =
      p.mean w - p.mean v := by
  induction hchain with
  | nil => simp only [removedCylinderWeights, List.zip_nil_left, List.map_nil, List.sum_nil, sub_self]
  | @cons w v cs c hsize hmass hbounded rest ih =>
    change c.referenceMass μ base * c.mass μ base (observedProductDensity μ p F (c.cut F w)) +
      ((cs.zip (removedCylinderWeights F (c.erase F w) cs)).map
        (fun cf => cf.1.referenceMass μ base * cf.1.mass μ base (observedProductDensity μ p F cf.2))).sum = _
    rw [c.referenceMass_mul_cut_mass μ hμ base p F w, ih]
    have he : p.mean (c.cut F w) + p.mean (c.erase F w) = p.mean w := by
      rw [← p.mean_add]
      congr 1
      funext z
      exact c.cut_add_erase F w z
    linarith

theorem CylinderRemovalChain.reference_mass_sum_le_one
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hw : ∀ z, w z ≤ 1) (hv : ∀ z, 0 ≤ v z) :
    ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => cf.1.referenceMass μ base * cf.1.mass μ base (observedProductDensity μ p F cf.2))).sum ≤ 1 := by
  rw [hchain.reference_mass_sum hμ]
  have hupper : p.mean w ≤ 1 := (p.mean_mono hw).trans_eq (p.mean_const 1)
  have hlower := p.mean_nonneg hv
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem CylinderRemovalChain.joint_mass_sum
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (baseY : ∀ i, Y i) :
    ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => ∑ a : ∀ i : cf.1.1, Y i,
        productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 a baseY) *
          cf.1.mass μ base (observedProductDensity μ p F cf.2))).sum = p.mean w - p.mean v := by
  simp_rw [← Finset.sum_mul, productCouplingAtomMass_sum_right]
  exact hchain.reference_mass_sum hμ

theorem CylinderRemovalChain.joint_mass_sum_le_one
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (baseY : ∀ i, Y i)
    (hw : ∀ z, w z ≤ 1) (hv : ∀ z, 0 ≤ v z) :
    ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => ∑ a : ∀ i : cf.1.1, Y i,
        productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 a baseY) *
          cf.1.mass μ base (observedProductDensity μ p F cf.2))).sum ≤ 1 := by
  simp_rw [← Finset.sum_mul, productCouplingAtomMass_sum_right]
  exact hchain.reference_mass_sum_le_one hμ hw hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteTriangularRationalCorrection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

private theorem exists_finite_triangular_correction_of_windows
    (B : ℝ) (hB : 0 ≤ B) (q W : ℕ)
    (hwindow : ∀ c : ℝ, ∃ S : Finset ℚ, S.card ≤ W ∧ ∀ r : ℚ,
      r ∈ S ↔ (∃ z : ℤ, r = (z : ℚ) / q) ∧ |(r : ℝ) - c| ≤ B) :
    ∀ n (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      (∀ i j, i < j → A i j = 0) →
      (∀ i, A i i ≠ 0 ∧ |A i i| ≤ 1) →
      ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℚ)), S.card ≤ W ^ n ∧
        ∀ sr, sr ∈ S ↔ sr ∈ triangularCorrectionSolutions A c B q := by
  classical
  choose window hcard hmem using hwindow
  intro n
  induction n with
  | zero =>
    intro A c htri hdiag
    let z : (Fin 0 → ℝ) × (Fin 0 → ℚ) := (0, 0)
    refine ⟨{z}, by simp, ?_⟩
    intro sr
    have he : sr = z := Subsingleton.elim _ _
    subst sr
    simp [triangularCorrectionSolutions]
  | succ n ih =>
    intro A c htri hdiag
    let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.castSucc j.castSucc
    let c' : Fin n → ℝ := fun i => c i.castSucc
    obtain ⟨S, hS, hSiff⟩ := ih A' c'
      (fun i j hij => htri i.castSucc j.castSucc hij) (fun i => hdiag i.castSucc)
    let center : ((Fin n → ℝ) × (Fin n → ℚ)) → ℝ :=
      fun u => c (Fin.last n) - ∑ j, A (Fin.last n) j.castSucc * u.1 j
    let extend : ((Fin n → ℝ) × (Fin n → ℚ)) → ℚ →
        ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℚ)) := fun u r =>
      (Fin.snoc u.1 ((center u - (r : ℝ)) / A (Fin.last n) (Fin.last n)), Fin.snoc u.2 r)
    let all := S.biUnion (fun u => (window (center u)).image (extend u))
    let out := all.filter (fun sr => sr ∈ triangularCorrectionSolutions A c B q)
    have hallcard : all.card ≤ W ^ (n + 1) := by
      calc
        all.card ≤ ∑ u ∈ S, ((window (center u)).image (extend u)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S, W := Finset.sum_le_sum
          (fun u _ => Finset.card_image_le.trans (hcard (center u)))
        _ = S.card * W := by simp
        _ ≤ W ^ n * W := Nat.mul_le_mul_right W hS
        _ = W ^ (n + 1) := (pow_succ W n).symm
    refine ⟨out, (Finset.card_filter_le _ _).trans hallcard, ?_⟩
    intro sr
    constructor
    · intro hs
      exact (Finset.mem_filter.mp hs).2
    · intro hsr
      apply Finset.mem_filter.mpr
      refine ⟨?_, hsr⟩
      let u : (Fin n → ℝ) × (Fin n → ℚ) :=
        (fun i => sr.1 i.castSucc, fun i => sr.2 i.castSucc)
      have hu : u ∈ S := (hSiff u).mpr
        (triangularCorrectionSolutions_prefix htri hsr)
      have hr : sr.2 (Fin.last n) ∈ window (center u) := by
        apply (hmem _ _).mpr
        refine ⟨hsr.2.1 (Fin.last n), ?_⟩
        exact triangularCorrectionSolutions_last_window hsr hB
          (hdiag (Fin.last n)).2
      apply Finset.mem_biUnion.mpr
      refine ⟨u, hu, Finset.mem_image.mpr ⟨sr.2 (Fin.last n), hr, ?_⟩⟩
      have hlast := triangularCorrectionSolutions_last_eq hsr
        (hdiag (Fin.last n)).1
      apply Prod.ext
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [extend, Fin.snoc_last, center, u] using hlast.symm
        · simp only [extend, Fin.snoc_castSucc, u]
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [extend, Fin.snoc_last]
        · simp only [extend, Fin.snoc_castSucc, u]

theorem exists_finite_triangular_rational_correction
    (q : ℕ) (hq : 0 < q) (B : ℝ) (hB : 0 ≤ B)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (htri : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℚ)),
      S.card ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ n ∧
      ∀ sr, sr ∈ S ↔ sr ∈ triangularCorrectionSolutions A c B q := by
  apply exists_finite_triangular_correction_of_windows B hB q
    (2 * ⌈(q : ℝ) * B⌉₊ + 3) ?_ n A c htri (fun i => ⟨hdiag i, hdiagBound i⟩)
  intro center
  obtain ⟨S, hS, hmem⟩ := exists_scalar_rational_grid_window q hq center B
  refine ⟨S, hS, ?_⟩
  intro r
  rw [hmem]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩

theorem exists_triangular_rational_correction_enumeration
    (q : ℕ) (hq : 0 < q) (B : ℝ) (hB : 0 ≤ B)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (htri : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ m : ℕ, m ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ n ∧
      ∃ candidate : Fin m → ((Fin n → ℝ) × (Fin n → ℚ)),
        (∀ j, candidate j ∈ triangularCorrectionSolutions A c B q) ∧
        ∀ sr, sr ∈ triangularCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  classical
  obtain ⟨S, hS, hmem⟩ := exists_finite_triangular_rational_correction q hq B hB
    n A c htri hdiag hdiagBound
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, ?_, fun j => (e.symm j).val, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hS
  · intro j
    exact (hmem _).mp (e.symm j).property
  · intro sr hsr
    let v : S := ⟨sr, (hmem sr).mpr hsr⟩
    exact ⟨e v, congrArg Subtype.val (e.symm_apply_apply v)⟩

theorem exists_triangular_rational_correction_enumeration_exp
    (q : ℕ) (hq : 0 < q) {B p : ℝ} (hp : 0 ≤ p) (hB : 0 ≤ B)
    (n : ℕ) (hn : (n : ℝ) ≤ p) (hqCap : (q : ℝ) ≤ Real.exp p)
    (hBCap : B ≤ Real.exp p)
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (htri : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∃ candidate : Fin m → ((Fin n → ℝ) × (Fin n → ℚ)),
        (∀ j, candidate j ∈ triangularCorrectionSolutions A c B q) ∧
        ∀ sr, sr ∈ triangularCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_triangular_rational_correction_enumeration q hq B hB n A c htri hdiag hdiagBound
  exact ⟨m, (Nat.cast_le.mpr hm).trans
    (real_grid_window_count_le_exp n q hp hB hn hqCap hBCap), candidate, hmem, hcover⟩

theorem exists_uniform_triangular_rational_correction_enumeration (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (q : ℕ), 0 < q → ∀ (B p : ℝ), 0 ≤ p → 0 ≤ B →
      ∀ (n : ℕ), (n : ℝ) ≤ p →
      (q : ℝ) ≤ Real.exp ((p + a) ^ a) → B ≤ Real.exp ((p + a) ^ a) →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      (∀ i j, i < j → A i j = 0) → (∀ i, A i i ≠ 0) → (∀ i, |A i i| ≤ 1) →
      ∃ m : ℕ, (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ candidate : Fin m → ((Fin n → ℝ) × (Fin n → ℚ)),
          (∀ j, candidate j ∈ triangularCorrectionSolutions A c B q) ∧
          ∀ sr, sr ∈ triangularCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro q hq B p hp hB n hn hqCap hBCap A c htri hdiag hdiagBound
  let p' := p + (p + a) ^ a
  have hp' : 0 ≤ p' := by dsimp [p']; positivity
  have hpp : p ≤ p' := le_add_of_nonneg_right (by positivity)
  have hap : (p + a) ^ a ≤ p' := le_add_of_nonneg_left hp
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_triangular_rational_correction_enumeration_exp q hq hp' hB n (hn.trans hpp)
      (hqCap.trans (Real.exp_le_exp.mpr hap)) (hBCap.trans (Real.exp_le_exp.mpr hap))
      A c htri hdiag hdiagBound
  refine ⟨m, hm.trans (Real.exp_le_exp.mpr ?_), candidate, hmem, hcover⟩
  simpa [p', Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductKernelPairing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace FiniteProbabilityWeights

theorem mean_pi_fin_cons {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (f : (∀ i, X i) → ℝ) :
    (pi p).mean f = (p 0).mean (fun a =>
      (pi (fun i : Fin n => p i.succ)).mean (fun y => f (Fin.cons a y))) := by
  have h := congrArg Complex.re (complexMean_pi_fin_cons p (fun x => (f x : ℂ)))
  simpa only [complexMean_re, Complex.ofReal_re] using h

theorem mean_empty_tuple {X : Fin 0 → Type*} [∀ i, Fintype (X i)]
    (p : FiniteProbabilityWeights (∀ i, X i)) (f : (∀ i, X i) → ℝ) :
    p.mean f = f (fun i => Fin.elim0 i) := by
  have hf : f = fun _ => f (fun i => Fin.elim0 i) := by
    funext x
    exact congrArg f (Subsingleton.elim _ _)
  rw [hf, p.mean_const]

end FiniteProbabilityWeights

noncomputable def productMatrixApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → ℝ)
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) : ℝ := ∑ y, (∏ i, A i (x i) (y i)) * f y

theorem productMatrixApply_empty {X Y : Fin 0 → Type*} [∀ i, Fintype (Y i)]
    (A : ∀ i, X i → Y i → ℝ) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productMatrixApply A f x = f (fun i => Fin.elim0 i) := by
  classical
  simp only [productMatrixApply, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
  congr 1

theorem productMatrixApply_fin_cons {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → ℝ) (f : (∀ i, Y i) → ℝ)
    (x : X 0) (u : ∀ i : Fin n, X i.succ) :
    productMatrixApply A f (Fin.cons x u) = ∑ y : Y 0, A 0 x y *
      productMatrixApply (fun i : Fin n => A i.succ) (fun v => f (Fin.cons y v)) u := by
  simp only [productMatrixApply, sum_dependent_fin_cons, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

theorem productMatrixApply_sq_le_fin {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (A : ∀ i, X i → Y i → ℝ) (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hA : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (∑ y, A i x y * f y) ^ 2) ≤
      C i * (ν i).mean (fun y => f y ^ 2)) (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productMatrixApply A f x ^ 2) ≤
      (∏ i, C i) * (FiniteProbabilityWeights.pi ν).mean (fun y => f y ^ 2) := by
  induction n with
  | zero =>
      simp only [productMatrixApply_empty, Fin.prod_univ_zero, one_mul,
        FiniteProbabilityWeights.mean_const, FiniteProbabilityWeights.mean_empty_tuple]
      exact le_rfl
  | succ n ih =>
      rw [FiniteProbabilityWeights.mean_pi_fin_cons]
      simp_rw [productMatrixApply_fin_cons]
      rw [FiniteProbabilityWeights.mean_comm]
      calc
        _ ≤ (FiniteProbabilityWeights.pi (fun i : Fin n => μ i.succ)).mean
            (fun x => C 0 * (ν 0).mean (fun y =>
              productMatrixApply (fun i : Fin n => A i.succ) (fun v => f (Fin.cons y v)) x ^ 2)) :=
          FiniteProbabilityWeights.mean_mono _ (fun x => hA 0 _)
        _ = C 0 * (ν 0).mean (fun y =>
            (FiniteProbabilityWeights.pi (fun i : Fin n => μ i.succ)).mean
              (fun x => productMatrixApply (fun i : Fin n => A i.succ) (fun v => f (Fin.cons y v)) x ^ 2)) := by
          rw [FiniteProbabilityWeights.mean_const_mul, FiniteProbabilityWeights.mean_comm]
        _ ≤ C 0 * (ν 0).mean (fun y => (∏ i : Fin n, C i.succ) *
            (FiniteProbabilityWeights.pi (fun i : Fin n => ν i.succ)).mean
              (fun v => f (Fin.cons y v) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (hC 0)
          apply FiniteProbabilityWeights.mean_mono
          intro y
          exact ih (fun i => μ i.succ) (fun i => ν i.succ) (fun i => A i.succ)
            (fun i => C i.succ) (fun i => hC i.succ) (fun i => hA i.succ) (fun v => f (Fin.cons y v))
        _ = _ := by
          rw [FiniteProbabilityWeights.mean_const_mul, Fin.prod_univ_succ,
            FiniteProbabilityWeights.mean_pi_fin_cons]
          ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

omit [∀ i, Fintype (X i)] in
theorem productMatrixApply_reindex (A : ∀ i, X i → Y i → ℝ) (e : κ ≃ ι)
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productMatrixApply A f x = productMatrixApply (fun j => A (e j))
      (fun y => f (Equiv.piCongrLeft Y e y)) (fun j => x (e j)) := by
  classical
  unfold productMatrixApply
  apply Fintype.sum_equiv (Equiv.piCongrLeft Y e).symm
  intro y
  simp only [Equiv.apply_symm_apply, Equiv.piCongrLeft_symm_apply]
  rw [e.prod_comp (fun i => A i (x i) (y i))]

omit [Fintype κ] [DecidableEq κ] in
theorem productMatrixApply_sq_le (μ : ∀ i, FiniteProbabilityWeights (X i))
    (ν : ∀ i, FiniteProbabilityWeights (Y i)) (A : ∀ i, X i → Y i → ℝ)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hA : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (∑ y, A i x y * f y) ^ 2) ≤
      C i * (ν i).mean (fun y => f y ^ 2)) (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productMatrixApply A f x ^ 2) ≤
      (∏ i, C i) * (FiniteProbabilityWeights.pi ν).mean (fun y => f y ^ 2) := by
  let e := (Fintype.equivFin ι).symm
  let eY := Equiv.piCongrLeft Y e
  have hh := productMatrixApply_sq_le_fin (fun j => μ (e j)) (fun j => ν (e j))
    (fun j => A (e j)) (fun j => C (e j)) (fun j => hC (e j)) (fun j => hA (e j))
    (fun y => f (eY y))
  have hleft := productMean_reindex μ e
    (fun x => productMatrixApply (fun j => A (e j)) (fun y => f (eY y)) x ^ 2)
  rw [← hleft] at hh
  have heval (x : ∀ i, X i) : productMatrixApply (fun j => A (e j))
      (fun y => f (eY y)) (fun j => x (e j)) = productMatrixApply A f x :=
    (productMatrixApply_reindex A e f x).symm
  simp_rw [heval] at hh
  have hright := productMean_reindex ν e (fun y => f (eY y) ^ 2)
  have he (y : ∀ i, Y i) : eY (fun j => y (e j)) = y := eY.apply_symm_apply y
  simp_rw [he] at hright
  rw [← hright, e.prod_comp C] at hh
  exact hh

omit [Fintype κ] [DecidableEq κ] in
theorem productMatrixApply_pairing_sq_le (μ : ∀ i, FiniteProbabilityWeights (X i))
    (ν : ∀ i, FiniteProbabilityWeights (Y i)) (A : ∀ i, X i → Y i → ℝ)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hA : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (∑ y, A i x y * f y) ^ 2) ≤
      C i * (ν i).mean (fun y => f y ^ 2))
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    ((FiniteProbabilityWeights.pi μ).mean (fun x => w x * productMatrixApply A f x)) ^ 2 ≤
      (∏ i, C i) * (FiniteProbabilityWeights.pi μ).mean (fun x => w x ^ 2) *
        (FiniteProbabilityWeights.pi ν).mean (fun y => f y ^ 2) := by
  have hc := (FiniteProbabilityWeights.pi μ).mean_mul_sq_le w (productMatrixApply A f)
  have ht := productMatrixApply_sq_le μ ν A C hC hA f
  have he := mul_le_mul_of_nonneg_left ht ((FiniteProbabilityWeights.pi μ).mean_nonneg (fun x => sq_nonneg (w x)))
  exact (hc.trans he).trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def productPairCoordinates {ι : Type*} (X Y : ι → Type*) :
    (∀ i, X i × Y i) ≃ (∀ i, X i) × (∀ i, Y i) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z := fun i => (z.1 i, z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem productJoint_mean (μ : ∀ i, FiniteProbabilityWeights (X i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (F : (∀ i, X i) → (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => (μ i).joint (K i))).mean
      (fun z => F (fun i => (z i).1) (fun i => (z i).2)) =
      (FiniteProbabilityWeights.pi μ).mean
        (fun x => (FiniteProbabilityWeights.pi (fun i => K i (x i))).mean (F x)) := by
  calc
    _ = ∑ z : (∀ i, X i) × (∀ i, Y i),
        (∏ i, (μ i).weight (z.1 i)) * (∏ i, (K i (z.1 i)).weight (z.2 i)) * F z.1 z.2 := by
      apply Fintype.sum_equiv (productPairCoordinates X Y)
      intro z
      change (∏ i, (μ i).weight (z i).1 * (K i (z i).1).weight (z i).2) * _ = _
      rw [Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type, FiniteProbabilityWeights.mean,
        FiniteProbabilityWeights.pi, Finset.mul_sum, mul_assoc]

theorem productCouplingPairing_ofKernel (μ : ∀ i, FiniteProbabilityWeights (X i))
    (ν : ∀ i, FiniteProbabilityWeights (Y i)) (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)) w f =
      (FiniteProbabilityWeights.pi μ).mean
        (fun x => w x * productMatrixApply (fun i x y => (K i x).weight y) f x) := by
  change (FiniteProbabilityWeights.pi (fun i => (μ i).joint (K i))).mean
    (fun z => w (fun i => (z i).1) * f (fun i => (z i).2)) = _
  rw [productJoint_mean μ K (fun x y => w x * f y)]
  simp only [FiniteProbabilityWeights.mean_const_mul]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteRankTriangularFinset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def finiteRankCorrectionSolutions {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (c : I → ℝ) (B : ℝ) (q : ℕ) :
    Set ((I → ℝ) × (I → ℚ)) :=
  {sr | (∀ i, |sr.1 i| ≤ B) ∧
    (∀ i, ∃ z : ℤ, sr.2 i = (z : ℚ) / q) ∧
    ∀ i, c i = ∑ j, A i j * sr.1 j + (sr.2 i : ℝ)}

theorem finiteRankCorrectionSolutions_reindex
    {I J : Type*} [Fintype I] [Fintype J] (e : J ≃ I)
    (A : Matrix I I ℝ) (c : I → ℝ) (B : ℝ) (q : ℕ)
    (sr : (I → ℝ) × (I → ℚ)) :
    sr ∈ finiteRankCorrectionSolutions A c B q ↔
      ((fun i => sr.1 (e i)), (fun i => sr.2 (e i))) ∈
        finiteRankCorrectionSolutions (fun i j => A (e i) (e j)) (fun i => c (e i)) B q := by
  constructor
  · intro hs
    refine ⟨fun i => hs.1 (e i), fun i => hs.2.1 (e i), ?_⟩
    intro i
    dsimp only
    have hsum : (∑ j, A (e i) (e j) * sr.1 (e j)) =
        ∑ j : I, A (e i) j * sr.1 j := e.sum_comp (fun j : I => A (e i) j * sr.1 j)
    rw [hsum]
    exact hs.2.2 (e i)
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa only [e.apply_symm_apply] using hs.1 (e.symm i)
    · intro i
      simpa only [e.apply_symm_apply] using hs.2.1 (e.symm i)
    · intro i
      have hi := hs.2.2 (e.symm i)
      dsimp only at hi
      have hsum : (∑ j, A i (e j) * sr.1 (e j)) =
          ∑ j : I, A i j * sr.1 j := e.sum_comp (fun j : I => A i j * sr.1 j)
      simpa only [e.apply_symm_apply, hsum] using hi

theorem exists_rank_triangular_equiv {I : Type*} [Fintype I]
    (rank : I → ℕ) (A : Matrix I I ℝ)
    (htri : ∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0) :
    ∃ e : Fin (Fintype.card I) ≃ I,
      (∀ i j, i ≤ j → rank (e j) ≤ rank (e i)) ∧
      ∀ i j, i < j → A (e i) (e j) = 0 := by
  obtain ⟨e, he⟩ := exists_finite_descending_rank_equiv rank
  refine ⟨e, he, ?_⟩
  intro i j hij
  exact htri (e i) (e j) (he i j hij.le)
    (fun h => hij.ne (e.injective h).symm)

theorem exists_finite_rank_triangular_correction_enumeration
    {I : Type*} [Fintype I] (q : ℕ) (hq : 0 < q) (B : ℝ) (hB : 0 ≤ B)
    (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ)
    (htri : ∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ m : ℕ, m ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ Fintype.card I ∧
      ∃ candidate : Fin m → ((I → ℝ) × (I → ℚ)),
        (∀ j, candidate j ∈ finiteRankCorrectionSolutions A c B q) ∧
        ∀ sr, sr ∈ finiteRankCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  obtain ⟨e, _, he⟩ := exists_rank_triangular_equiv rank A htri
  let A' : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℝ :=
    fun i j => A (e i) (e j)
  let c' : Fin (Fintype.card I) → ℝ := fun i => c (e i)
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_triangular_rational_correction_enumeration q hq B hB (Fintype.card I) A' c'
      he (fun i => hdiag (e i)) (fun i => hdiagBound (e i))
  let candidate' : Fin m → ((I → ℝ) × (I → ℚ)) :=
    fun j => (fun i => (candidate j).1 (e.symm i), fun i => (candidate j).2 (e.symm i))
  refine ⟨m, hm, candidate', ?_, ?_⟩
  · intro j
    apply (finiteRankCorrectionSolutions_reindex e A c B q (candidate' j)).mpr
    simpa only [candidate', e.symm_apply_apply, finiteRankCorrectionSolutions,
      triangularCorrectionSolutions, A', c'] using hmem j
  · intro sr hsr
    have hsr' := (finiteRankCorrectionSolutions_reindex e A c B q sr).mp hsr
    obtain ⟨j, hj⟩ := hcover (fun i => sr.1 (e i), fun i => sr.2 (e i)) hsr'
    refine ⟨j, ?_⟩
    dsimp only [candidate']
    rw [hj]
    simp only [e.apply_symm_apply]

theorem exists_finite_rank_triangular_correction_enumeration_exp
    {I : Type*} [Fintype I] (q : ℕ) (hq : 0 < q) {B p : ℝ}
    (hp : 0 ≤ p) (hB : 0 ≤ B) (hI : (Fintype.card I : ℝ) ≤ p)
    (hqCap : (q : ℝ) ≤ Real.exp p) (hBCap : B ≤ Real.exp p)
    (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ)
    (htri : ∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∃ candidate : Fin m → ((I → ℝ) × (I → ℚ)),
        (∀ j, candidate j ∈ finiteRankCorrectionSolutions A c B q) ∧
        ∀ sr, sr ∈ finiteRankCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_finite_rank_triangular_correction_enumeration q hq B hB rank A c htri hdiag hdiagBound
  exact ⟨m, (Nat.cast_le.mpr hm).trans
    (real_grid_window_count_le_exp (Fintype.card I) q hp hB hI hqCap hBCap),
    candidate, hmem, hcover⟩

theorem exists_uniform_finite_rank_triangular_correction_enumeration (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] (q : ℕ), 0 < q →
      ∀ (B p : ℝ), 0 ≤ p → 0 ≤ B → (Fintype.card I : ℝ) ≤ p →
      (q : ℝ) ≤ Real.exp ((p + a) ^ a) → B ≤ Real.exp ((p + a) ^ a) →
      ∀ (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ),
      (∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0) →
      (∀ i, A i i ≠ 0) → (∀ i, |A i i| ≤ 1) →
      ∃ m : ℕ, (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ candidate : Fin m → ((I → ℝ) × (I → ℚ)),
          (∀ j, candidate j ∈ finiteRankCorrectionSolutions A c B q) ∧
          ∀ sr, sr ∈ finiteRankCorrectionSolutions A c B q → ∃ j, candidate j = sr := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro I _ q hq B p hp hB hI hqCap hBCap rank A c htri hdiag hdiagBound
  let p' := p + (p + a) ^ a
  have hp' : 0 ≤ p' := by dsimp [p']; positivity
  have hpp : p ≤ p' := le_add_of_nonneg_right (by positivity)
  have hap : (p + a) ^ a ≤ p' := le_add_of_nonneg_left hp
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_finite_rank_triangular_correction_enumeration_exp q hq hp' hB (hI.trans hpp)
      (hqCap.trans (Real.exp_le_exp.mpr hap)) (hBCap.trans (Real.exp_le_exp.mpr hap))
      rank A c htri hdiag hdiagBound
  refine ⟨m, hm.trans (Real.exp_le_exp.mpr ?_), candidate, hmem, hcover⟩
  simpa [p', Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

section

namespace Erdos3

private theorem correction_finset_of_enumeration
    {I : Type*} [Fintype I] {A : Matrix I I ℝ} {c : I → ℝ} {B : ℝ} {q m : ℕ}
    (candidate : Fin m → ((I → ℝ) × (I → ℚ)))
    (hmem : ∀ j, candidate j ∈ finiteRankCorrectionSolutions A c B q)
    (hcover : ∀ sr, sr ∈ finiteRankCorrectionSolutions A c B q →
      ∃ j, candidate j = sr) :
    ∃ H : Finset ((I → ℝ) × (I → ℚ)), H.card ≤ m ∧
      ∀ sr, sr ∈ H ↔ sr ∈ finiteRankCorrectionSolutions A c B q := by
  classical
  refine ⟨Finset.univ.image candidate, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro sr
    constructor
    · intro hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      exact hmem j
    · intro hs
      obtain ⟨j, hj⟩ := hcover sr hs
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

theorem exists_finite_rank_triangular_correction_finset
    {I : Type*} [Fintype I] (q : ℕ) (hq : 0 < q) (B : ℝ) (hB : 0 ≤ B)
    (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ)
    (htri : ∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ H : Finset ((I → ℝ) × (I → ℚ)),
      H.card ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ Fintype.card I ∧
      ∀ sr, sr ∈ H ↔ sr ∈ finiteRankCorrectionSolutions A c B q := by
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_finite_rank_triangular_correction_enumeration q hq B hB rank A c htri hdiag hdiagBound
  obtain ⟨H, hH, heq⟩ := correction_finset_of_enumeration candidate hmem hcover
  exact ⟨H, hH.trans hm, heq⟩

theorem exists_finite_rank_triangular_correction_finset_exp
    {I : Type*} [Fintype I] (q : ℕ) (hq : 0 < q) {B p : ℝ}
    (hp : 0 ≤ p) (hB : 0 ≤ B) (hI : (Fintype.card I : ℝ) ≤ p)
    (hqCap : (q : ℝ) ≤ Real.exp p) (hBCap : B ≤ Real.exp p)
    (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ)
    (htri : ∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hdiagBound : ∀ i, |A i i| ≤ 1) :
    ∃ H : Finset ((I → ℝ) × (I → ℚ)),
      (H.card : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∀ sr, sr ∈ H ↔ sr ∈ finiteRankCorrectionSolutions A c B q := by
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    exists_finite_rank_triangular_correction_enumeration_exp q hq hp hB hI hqCap hBCap
      rank A c htri hdiag hdiagBound
  obtain ⟨H, hH, heq⟩ := correction_finset_of_enumeration candidate hmem hcover
  exact ⟨H, (Nat.cast_le.mpr hH).trans hm, heq⟩

theorem exists_uniform_finite_rank_triangular_correction_finset (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] (q : ℕ), 0 < q →
      ∀ (B p : ℝ), 0 ≤ p → 0 ≤ B → (Fintype.card I : ℝ) ≤ p →
      (q : ℝ) ≤ Real.exp ((p + a) ^ a) → B ≤ Real.exp ((p + a) ^ a) →
      ∀ (rank : I → ℕ) (A : Matrix I I ℝ) (c : I → ℝ),
      (∀ i j, rank j ≤ rank i → j ≠ i → A i j = 0) →
      (∀ i, A i i ≠ 0) → (∀ i, |A i i| ≤ 1) →
      ∃ H : Finset ((I → ℝ) × (I → ℚ)),
        (H.card : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ sr, sr ∈ H ↔ sr ∈ finiteRankCorrectionSolutions A c B q := by
  obtain ⟨C, hC, h⟩ := exists_uniform_finite_rank_triangular_correction_enumeration a
  refine ⟨C, hC, ?_⟩
  intro I _ q hq B p hp hB hI hqCap hBCap rank A c htri hdiag hdiagBound
  obtain ⟨m, hm, candidate, hmem, hcover⟩ :=
    h q hq B p hp hB hI hqCap hBCap rank A c htri hdiag hdiagBound
  obtain ⟨H, hH, heq⟩ := correction_finset_of_enumeration candidate hmem hcover
  exact ⟨H, (Nat.cast_le.mpr hH).trans hm, heq⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProductMixedLaws
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]

theorem productMean_mix_laws (p q : ∀ i, FiniteProbabilityWeights (Y i))
    (S : Finset ι) (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi p).mean (fun x => (FiniteProbabilityWeights.pi q).mean
      (fun y => f (productCoordinateMix S x y))) =
      (FiniteProbabilityWeights.pi (fun i => if i ∈ S then p i else q i)).mean f := by
  rw [← productJoint_mean p (fun i _ => q i) (fun x y => f (productCoordinateMix S x y))]
  have h : ∀ i (g : Y i → ℝ), ((p i).joint (fun _ => q i)).mean
      (fun z => g (if i ∈ S then z.1 else z.2)) =
        (if i ∈ S then p i else q i).mean g := by
    intro i g
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, FiniteProbabilityWeights.joint_mean, FiniteProbabilityWeights.mean_const]
    · simp only [hi, ite_false, FiniteProbabilityWeights.joint_mean, FiniteProbabilityWeights.mean_const]
  unfold productCoordinateMix
  exact productMean_coordinate_transport (fun i => (p i).joint (fun _ => q i))
      (fun i => if i ∈ S then p i else q i)
      (fun i (z : Y i × Y i) => if i ∈ S then z.1 else z.2) h f

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVATensorChoices
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {X : I → Type*} [∀ i, Fintype (X i)]

def ProductNoSingletonCoordinate (S : J → Finset I) {q : ℕ} (a : Fin q → J) : Prop :=
  ∀ i, (Finset.univ.filter (fun r => i ∈ S (a r))).card ≠ 1

noncomputable def productANOVAMomentChoices (S : J → Finset I) (q : ℕ) : Finset (Fin q → J) := by
  classical
  exact Finset.univ.filter (ProductNoSingletonCoordinate S)

theorem productANOVA_moment_expansion (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : J → Finset I) (f : J → (∀ i, X i) → ℝ) (q : ℕ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => (∑ j, productANOVA μ (S j) (f j) x) ^ q) =
      ∑ a : Fin q → J, (FiniteProbabilityWeights.pi μ).mean
        (fun x => ∏ r, productANOVA μ (S (a r)) (f (a r)) x) := by
  simp_rw [Fintype.sum_pow]
  exact FiniteProbabilityWeights.mean_sum _ _ _

omit [Fintype J] in
theorem productANOVA_term_zero_of_singleton_count (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : J → Finset I) (f : J → (∀ i, X i) → ℝ) {q : ℕ} (a : Fin q → J)
    (i : I) (hi : (Finset.univ.filter (fun r => i ∈ S (a r))).card = 1) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ r, productANOVA μ (S (a r)) (f (a r)) x) = 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hi
  have hi₀ : i ∈ S (a r₀) := by
    have hr : r₀ ∈ Finset.univ.filter (fun r => i ∈ S (a r)) := by
      rw [hr₀]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hr).2
  apply productANOVA_unique_coordinate_zero μ Finset.univ (fun r => S (a r))
    (fun r => f (a r)) (Finset.mem_univ r₀) hi₀
  intro r _ hne hir
  have hr : r ∈ Finset.univ.filter (fun r => i ∈ S (a r)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
  rw [hr₀] at hr
  exact hne (Finset.mem_singleton.mp hr)

theorem productANOVA_moment_without_singletons (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : J → Finset I) (f : J → (∀ i, X i) → ℝ) (q : ℕ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => (∑ j, productANOVA μ (S j) (f j) x) ^ q) =
      ∑ a ∈ productANOVAMomentChoices S q, (FiniteProbabilityWeights.pi μ).mean
        (fun x => ∏ r, productANOVA μ (S (a r)) (f (a r)) x) := by
  classical
  rw [productANOVA_moment_expansion]
  symm
  apply Finset.sum_subset (Finset.filter_subset (ProductNoSingletonCoordinate S) Finset.univ)
  intro a _ ha
  have hbad : ¬ ProductNoSingletonCoordinate S a := by
    simpa only [productANOVAMomentChoices, Finset.mem_filter, Finset.mem_univ, true_and] using ha
  unfold ProductNoSingletonCoordinate at hbad
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  exact productANOVA_term_zero_of_singleton_count μ S f a i hi

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

def coordinateUnionWeight (z : Sigma X) : ℝ := (μ z.1).weight z.2

omit [Fintype I] [LinearOrder I] in
theorem coordinateUnionWeight_nonneg (z : Sigma X) : 0 ≤ coordinateUnionWeight μ z :=
  (μ z.1).nonneg z.2

noncomputable def productANOVATensor (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X) : ℝ := by
  classical
  exact if h : StrictMono (fun j => (z j).1) then
    if (∏ j, coordinateUnionWeight μ (z j)) = 0 then 0 else
      productANOVA μ (Finset.univ.image (fun j => (z j).1)) f
        (productTuplePoint (fun j => (z j).1) h.injective (fun j => (z j).2) base)
    else 0

theorem productANOVATensor_zero_of_not_ordered (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X)
    (hz : ¬StrictMono (fun j => (z j).1)) : productANOVATensor μ k base f z = 0 := by
  simp only [productANOVATensor, hz, dite_false]

theorem productANOVATensor_zero_of_zero_weight (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X) (j : Fin k)
    (hj : coordinateUnionWeight μ (z j) = 0) : productANOVATensor μ k base f z = 0 := by
  have hw : (∏ i, coordinateUnionWeight μ (z i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hj
  simp [productANOVATensor, hw]

theorem productANOVATensor_zero_of_repeated (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X) (j l : Fin k)
    (hjl : j ≠ l) (he : (z j).1 = (z l).1) : productANOVATensor μ k base f z = 0 := by
  apply productANOVATensor_zero_of_not_ordered μ k base f z
  intro h
  exact hjl (h.injective he)

theorem productANOVATensor_basepoint (k : ℕ) (base base' : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (z : Fin k → Sigma X) :
    productANOVATensor μ k base f z = productANOVATensor μ k base' f z := by
  classical
  by_cases hz : StrictMono (fun j => (z j).1)
  · simp only [productANOVATensor, hz, dite_true]
    split_ifs with hw
    · rfl
    · apply productANOVA_depends μ (Finset.univ.image (fun j => (z j).1)) f
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact (productTuplePoint_apply _ hz.injective (fun j => (z j).2) base j).trans
        (productTuplePoint_apply _ hz.injective (fun j => (z j).2) base' j).symm
  · simp only [productANOVATensor, hz, dite_false]

theorem productANOVATensor_weighted_sq (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (a : Fin k → I) (v : ∀ j, X (a j)) :
    (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v *
      productANOVATensor μ k base f (fun j => ⟨a j, v j⟩) ^ 2 =
    if ha : StrictMono a then
      (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v *
        productANOVA μ (Finset.univ.image a) f (productTuplePoint a ha.injective v base) ^ 2
    else 0 := by
  classical
  by_cases ha : StrictMono a
  · simp only [productANOVATensor, ha, dite_true]
    change _ * (if (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v = 0 then 0 else _) ^ 2 = _
    by_cases hw : (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v = 0
    · simp only [hw, zero_mul]
    · simp only [hw, ite_false]
  · simp only [productANOVATensor, ha, dite_false, zero_pow (by decide : 2 ≠ 0), mul_zero]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_evaluate (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (a : Fin k → I) (x : ∀ i, X i)
    (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    productANOVATensor μ k base f (fun j => ⟨a j, x (a j)⟩) =
      if StrictMono a then productANOVA μ (Finset.univ.image a) f x else 0 := by
  classical
  have hw : (∏ j, coordinateUnionWeight μ (⟨a j, x (a j)⟩ : Sigma X)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Finset.prod_ne_zero_iff.mp hx (a j) (Finset.mem_univ _)
  by_cases ha : StrictMono a
  · simp only [productANOVATensor, ha, dite_true, hw, ite_false, ite_true]
    exact (productANOVA_depends μ (Finset.univ.image a) f).tuplePoint ha.injective x base
  · simp only [productANOVATensor, ha, dite_false, ite_false]

theorem productANOVATensor_sum_evaluate (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i)
    (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    (∑ a : Fin k → I, productANOVATensor μ k base f (fun j => ⟨a j, x (a j)⟩)) =
      ∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x := by
  simp_rw [productANOVATensor_evaluate μ k base f _ x hx]
  exact finiteOrderedSubset_sum k (fun S => productANOVA μ S f x)

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_null_section (k : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (s : Fin k → Bool) (z : Fin k → Sigma X)
    (j : Fin k) (hj : s j = true) (hz : coordinateUnionWeight μ (z j) = 0) :
    finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k s (productANOVATensor μ k base f) z = 0 := by
  apply finiteSectionL2Norm_eq_zero_of_fixed _ k s _ z j hj
  intro v hv
  apply productANOVATensor_zero_of_zero_weight μ k base f v j
  rw [hv, hz]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_moment_expansion (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean
      (fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q) =
      ∑ a : (Fin q × Fin k) → I, (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)) := by
  have h := (FiniteProbabilityWeights.pi μ).mean_congr_on_support
    (f := fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q)
    (g := fun x => (∑ a : Fin k → I,
      productANOVATensor μ k base f (fun j => ⟨a j, x (a j)⟩)) ^ q)
    (fun x hx => congrArg (fun t : ℝ => t ^ q) (productANOVATensor_sum_evaluate μ k base f x hx).symm)
  rw [h]
  simp_rw [Fintype.sum_pow]
  rw [FiniteProbabilityWeights.mean_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin q) (Fin k) I).symm _ _ (fun _ => rfl)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_mean_product (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (a : (Fin q × Fin k) → I)
    (horder : ∀ j, StrictMono (fun l => a (j, l))) :
    (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ j, productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)) =
      (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, productANOVA μ (Finset.univ.image (fun l => a (j, l))) f x) := by
  apply FiniteProbabilityWeights.mean_congr_on_support
  intro x hx
  apply Finset.prod_congr rfl
  intro j _
  rw [productANOVATensor_evaluate μ k base f (fun l => a (j, l)) x hx, ite_eq_left (horder j)]

theorem productANOVATensor_mean_zero_of_not_ordered (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (a : (Fin q × Fin k) → I) (j : Fin q)
    (hj : ¬ StrictMono (fun l => a (j, l))) :
    (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ b, productANOVATensor μ k base f (fun l => ⟨a (b, l), x (a (b, l))⟩)) = 0 := by
  have he : (fun x : ∀ i, X i => ∏ b, productANOVATensor μ k base f
      (fun l => ⟨a (b, l), x (a (b, l))⟩)) = fun _ => 0 := by
    funext x
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (productANOVATensor_zero_of_not_ordered μ k base f _ hj)
  rw [he, FiniteProbabilityWeights.mean_const]

theorem productANOVATensor_mean_zero_of_singleton (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (a : (Fin q × Fin k) → I)
    (horder : ∀ j, StrictMono (fun l => a (j, l))) (i : I)
    (hi : (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card = 1) :
    (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ j, productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)) = 0 := by
  rw [productANOVATensor_mean_product μ k q base f a horder]
  apply productANOVA_term_zero_of_singleton_count μ
    (fun j => Finset.univ.image (fun l => a (j, l))) (fun _ => f) (fun j => j) i
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hi

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I]

noncomputable def productANOVATensorChoices (k q : ℕ) : Finset ((Fin q × Fin k) → I) := by
  classical
  exact Finset.univ.filter (fun a => (∀ j, StrictMono (fun l => a (j, l))) ∧
    ∀ i, (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card ≠ 1)

theorem mem_productANOVATensorChoices (k q : ℕ) (a : (Fin q × Fin k) → I) :
    a ∈ productANOVATensorChoices k q ↔ (∀ j, StrictMono (fun l => a (j, l))) ∧
      ∀ i, (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card ≠ 1 := by
  classical
  simp only [productANOVATensorChoices, Finset.mem_filter, Finset.mem_univ, true_and]

variable {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVATensor_moment_admissible (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean
      (fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q) =
      ∑ a ∈ productANOVATensorChoices k q, (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)) := by
  classical
  rw [productANOVATensor_moment_expansion μ k q base f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  by_cases horder : ∀ j, StrictMono (fun l => a (j, l))
  · have hs : ¬∀ i, (Finset.univ.filter (fun j => ∃ l, a (j, l) = i)).card ≠ 1 := by
      intro hs
      exact ha ((mem_productANOVATensorChoices k q a).mpr ⟨horder, hs⟩)
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact productANOVATensor_mean_zero_of_singleton μ k q base f a horder i hi
  · push Not at horder
    obtain ⟨j, hj⟩ := horder
    exact productANOVATensor_mean_zero_of_not_ordered μ k q base f a j hj

theorem productANOVATensor_abs_moment_le (k q : ℕ) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) :
    |(FiniteProbabilityWeights.pi μ).mean
      (fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q)| ≤
      ∑ a ∈ productANOVATensorChoices k q, (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, |productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩)|) := by
  rw [productANOVATensor_moment_admissible μ k q base f]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  simpa only [Finset.abs_prod] using (FiniteProbabilityWeights.pi μ).abs_mean_le_mean_abs
    (fun x => ∏ j, productANOVATensor μ k base f (fun l => ⟨a (j, l), x (a (j, l))⟩))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AtomSupportBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem productFiberIndicator_sq_mean_le_one (μ : ∀ i, FiniteProbabilityWeights (X i))
    (I : Finset ι) (x : ∀ i, X i) :
    (FiniteProbabilityWeights.pi μ).mean (fun z => productFiberIndicator I x z ^ 2) ≤ 1 := by
  apply (FiniteProbabilityWeights.mean_mono _ (g := fun _ => (1 : ℝ)) _).trans_eq
    (FiniteProbabilityWeights.mean_const _ 1)
  intro z
  unfold productFiberIndicator
  split_ifs <;> norm_num

theorem productCouplingPairing_atom_component_le_one
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
    (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i)) (I A : Finset ι)
    (x : ∀ i, X i) (y : ∀ i, Y i) :
    |productCouplingPairing c (productANOVA μ A (productFiberIndicator I x))
      (productANOVA ν A (productFiberIndicator I y))| ≤ 1 := by
  have hx := (productANOVAEnergy_le_mean_sq μ {A} (productFiberIndicator I x)).trans
    (productFiberIndicator_sq_mean_le_one μ I x)
  have hy := (productANOVAEnergy_le_mean_sq ν {A} (productFiberIndicator I y)).trans
    (productFiberIndicator_sq_mean_le_one ν I y)
  simp only [productANOVAEnergy, Finset.sum_singleton] at hx hy
  have hc := productCouplingPairing_sq_le c (productANOVA μ A (productFiberIndicator I x))
    (productANOVA ν A (productFiberIndicator I y))
  have hb := hc.trans ((mul_le_of_le_one_left
    (FiniteProbabilityWeights.mean_nonneg _ (fun z => sq_nonneg (productANOVA ν A (productFiberIndicator I y) z))) hx).trans hy)
  apply (sq_le_sq₀ (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp
  simpa only [sq_abs, one_pow] using hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteNormalizedChartCorrection
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators Classical

variable {U B : Type*}

noncomputable def normalizedChartTagWeight : U ⊕ B → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem normalizedChart_spatial_support (P : MvPolynomial U ℝ) :
    rename (Sum.inl : U → U ⊕ B) P ∈ weightedSupportLE normalizedChartTagWeight 0 := by
  rw [rename_eq_aeval]
  apply weightedSupportLE_aeval (fun _ : U => 0) normalizedChartTagWeight
  · intro i
    exact weightedSupportLE_X _ (Sum.inl i)
  · intro α _
    simp [Finsupp.weight_apply]

theorem normalizedRealPolynomialChart_tag_support
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (i : U ⊕ B) :
    normalizedRealPolynomialChart H A i ∈
      weightedSupportLE normalizedChartTagWeight (normalizedChartTagWeight i) := by
  cases i with
  | inl i =>
    change C ((H i)⁻¹) * X (Sum.inl i) ∈ weightedSupportLE
      (normalizedChartTagWeight (U := U) (B := B)) 0
    exact weightedSupportLE_mul
      (w := normalizedChartTagWeight (U := U) (B := B)) (d := 0) (e := 0)
      (weightedSupportLE_C _ 0 ((H i)⁻¹)) (weightedSupportLE_X _ (Sum.inl i))
  | inr i =>
    change X (Sum.inr i) - rename Sum.inl (A i) ∈ weightedSupportLE
      (normalizedChartTagWeight (U := U) (B := B)) 1
    exact (weightedSupportLE (normalizedChartTagWeight (U := U) (B := B)) 1).sub_mem
      (weightedSupportLE_X _ (Sum.inr i))
      (weightedSupportLE_mono (Nat.zero_le 1) (normalizedChart_spatial_support (A i)))

theorem normalizedRealPolynomialChart_tag_coordinate_difference
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (i : U ⊕ B) :
    normalizedRealPolynomialChart H A i -
      normalizedRealPolynomialChart H (fun _ => 0) i ∈
        weightedSupportLT normalizedChartTagWeight (normalizedChartTagWeight i) := by
  cases i with
  | inl i =>
    simp only [normalizedRealPolynomialChart_inl, sub_self]
    exact Submodule.zero_mem _
  | inr i =>
    change (X (Sum.inr i) - rename Sum.inl (A i)) -
      (X (Sum.inr i) - rename Sum.inl (0 : MvPolynomial U ℝ)) ∈
        weightedSupportLT (normalizedChartTagWeight (U := U) (B := B)) 1
    rw [map_zero, sub_zero, sub_sub_cancel_left]
    exact (weightedSupportLT (normalizedChartTagWeight (U := U) (B := B)) 1).neg_mem
      (weightedSupportLE_lt_succ (normalizedChart_spatial_support (A i)))

private theorem normalizedChart_hom_tag_support
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (i : U ⊕ B) :
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A)) (X i) ∈
      weightedSupportLE normalizedChartTagWeight (normalizedChartTagWeight i) := by
  rw [aeval_X]
  exact normalizedRealPolynomialChart_tag_support H A i

private theorem normalizedChart_hom_tag_difference
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (i : U ⊕ B) :
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A)) (X i) -
      (aeval (R := ℝ) (normalizedRealPolynomialChart H (fun _ => 0))) (X i) ∈
        weightedSupportLT normalizedChartTagWeight (normalizedChartTagWeight i) := by
  rw [aeval_X, aeval_X]
  exact normalizedRealPolynomialChart_tag_coordinate_difference H A i

theorem normalizedRealPolynomialChart_tag_difference
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (α : (U ⊕ B) →₀ ℕ) :
    aeval (R := ℝ) (normalizedRealPolynomialChart H A) (monomial α 1) -
      aeval (R := ℝ) (normalizedRealPolynomialChart H (fun _ => 0)) (monomial α 1) ∈
        weightedSupportLT normalizedChartTagWeight (Finsupp.weight normalizedChartTagWeight α) :=
  weightedComparison_monomial_one
    (normalizedChartTagWeight (U := U) (B := B)) normalizedChartTagWeight
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A))
    (aeval (R := ℝ) (normalizedRealPolynomialChart H (fun _ => 0)))
    (normalizedChart_hom_tag_support H A)
    (normalizedChart_hom_tag_support H (fun _ => 0))
    (normalizedChart_hom_tag_difference H A) α

theorem aeval_coordinate_scaling_monomial {I : Type*}
    (c : I → ℝ) (α : I →₀ ℕ) :
    aeval (R := ℝ) (fun i => C (c i) * X i) (monomial α 1) =
      monomial α (α.prod (fun i n => c i ^ n)) := by
  classical
  rw [aeval_monomial]
  simp only [map_one, one_mul, Finsupp.prod,
    mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, monomial_eq]

noncomputable def normalizedChartDiagonal (H : U → ℝ) (α : (U ⊕ B) →₀ ℕ) : ℝ :=
  α.prod (fun i n => (Sum.elim (fun u => (H u)⁻¹) (fun _ : B => 1) i) ^ n)

theorem normalizedChart_zero_monomial (H : U → ℝ) (α : (U ⊕ B) →₀ ℕ) :
    aeval (R := ℝ) (normalizedRealPolynomialChart H (fun _ : B => 0)) (monomial α 1) =
      monomial α (normalizedChartDiagonal H α) := by
  have h : normalizedRealPolynomialChart H (fun _ : B => 0) =
      fun i => C (Sum.elim (fun u => (H u)⁻¹) (fun _ : B => 1) i) * X i := by
    funext i
    cases i <;> simp [normalizedRealPolynomialChart]
  rw [h]
  exact aeval_coordinate_scaling_monomial _ α

theorem normalizedChart_coeff_of_tag_le (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (α β : (U ⊕ B) →₀ ℕ)
    (h : Finsupp.weight normalizedChartTagWeight α ≤ Finsupp.weight normalizedChartTagWeight β) :
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A) (monomial α 1)).coeff β =
      if α = β then normalizedChartDiagonal H α else 0 := by
  classical
  have hd := normalizedRealPolynomialChart_tag_difference H A α
  have hz : (aeval (R := ℝ) (normalizedRealPolynomialChart H A) (monomial α 1) -
      aeval (R := ℝ) (normalizedRealPolynomialChart H (fun _ => 0)) (monomial α 1)).coeff β = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (hd (mem_support_iff.mpr hn))
  rw [coeff_sub, normalizedChart_zero_monomial, coeff_monomial] at hz
  exact sub_eq_zero.mp hz

theorem normalizedChartDiagonal_pos_le_one (H : U → ℝ) (hH : ∀ i, 1 ≤ H i)
    (α : (U ⊕ B) →₀ ℕ) :
    0 < normalizedChartDiagonal H α ∧ normalizedChartDiagonal H α ≤ 1 := by
  classical
  have hscale (i : U ⊕ B) :
      0 < Sum.elim (fun u => (H u)⁻¹) (fun _ : B => (1 : ℝ)) i ∧
        Sum.elim (fun u => (H u)⁻¹) (fun _ : B => (1 : ℝ)) i ≤ 1 := by
    cases i with
    | inl i => exact ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hH i)),
        inv_le_one_of_one_le₀ (hH i)⟩
    | inr i => exact ⟨zero_lt_one, le_rfl⟩
  unfold normalizedChartDiagonal Finsupp.prod
  refine ⟨Finset.prod_pos (fun i _ => pow_pos (hscale i).1 _), ?_⟩
  exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hscale i).1.le _)
    (fun i _ => pow_le_one₀ (hscale i).1.le (hscale i).2)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {U V : Type*}

def normalizedChartCorrectionSolutions
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ) (B : ℝ) (q : ℕ) :
    Set (MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℚ) :=
  {sr | sr.1.support ⊆ S ∧ sr.2.support ⊆ S ∧
    (∀ α, |sr.1.coeff α| ≤ B) ∧
    (∀ α, ∃ z : ℤ, sr.2.coeff α = (z : ℚ) / q) ∧
    P = aeval (R := ℝ) (normalizedRealPolynomialChart H A) sr.1 +
      MvPolynomial.map (Rat.castHom ℝ) sr.2}

noncomputable def normalizedChartCoefficientMatrix
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) : Matrix S S ℝ :=
  fun β α =>
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A) (monomial α.val 1)).coeff β.val

theorem normalizedChartCoefficientMatrix_triangular
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (α β : S)
    (h : Finsupp.weight normalizedChartTagWeight β.val ≤
      Finsupp.weight normalizedChartTagWeight α.val) (hne : β ≠ α) :
    normalizedChartCoefficientMatrix H A S α β = 0 := by
  classical
  have hval : β.val ≠ α.val := fun he => hne (Subtype.ext he)
  simp only [normalizedChartCoefficientMatrix, normalizedChart_coeff_of_tag_le H A β.val α.val h,
    hval, ite_false]

theorem normalizedChartCoefficientMatrix_diagonal
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (α : S) :
    normalizedChartCoefficientMatrix H A S α α ≠ 0 ∧
      |normalizedChartCoefficientMatrix H A S α α| ≤ 1 := by
  classical
  rw [normalizedChartCoefficientMatrix,
    normalizedChart_coeff_of_tag_le H A α.val α.val le_rfl]
  simp only [ite_true]
  obtain ⟨hpos, hle⟩ := normalizedChartDiagonal_pos_le_one H hH α.val
  exact ⟨hpos.ne', (abs_of_pos hpos).trans_le hle⟩

theorem normalizedChartCoefficientMatrix_coeff_aeval
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (slow : MvPolynomial (U ⊕ V) ℝ)
    (hsupport : slow.support ⊆ S) (β : S) :
    (aeval (R := ℝ) (normalizedRealPolynomialChart H A) slow).coeff β.val =
      ∑ α : S, normalizedChartCoefficientMatrix H A S β α * slow.coeff α.val := by
  classical
  unfold normalizedChartCoefficientMatrix
  conv_lhs => rw [← polynomialOfFiniteCoefficientVector_reconstruct S slow hsupport]
  rw [polynomialOfFiniteCoefficientVector, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro α _
  simp only [aeval_monomial, MvPolynomial.algebraMap_eq, map_one, one_mul, coeff_C_mul]
  exact mul_comm _ _

private theorem normalizedChartCorrectionSolutions_coefficients
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ) (B : ℝ) (q : ℕ)
    (sr : MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℚ)
    (hsr : sr ∈ normalizedChartCorrectionSolutions H A S P B q) :
    ((fun α : S => sr.1.coeff α.val), (fun α : S => sr.2.coeff α.val)) ∈
      finiteRankCorrectionSolutions (normalizedChartCoefficientMatrix H A S)
        (fun α : S => P.coeff α.val) B q := by
  classical
  rcases hsr with ⟨hslow, _, hbound, hgrid, hidentity⟩
  refine ⟨fun α => hbound α.val, fun α => hgrid α.val, ?_⟩
  intro β
  have heq := congrArg (fun polynomial : MvPolynomial (U ⊕ V) ℝ => polynomial.coeff β.val) hidentity
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map,
    normalizedChartCoefficientMatrix_coeff_aeval H A S sr.1 hslow β] at heq
  exact heq

theorem exists_finite_normalized_chart_corrections
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ)
    (B : ℝ) (hB : 0 ≤ B) (q : ℕ) (hq : 0 < q) :
    ∃ m : ℕ, m ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ S.card ∧
      ∃ candidate : Fin m → (MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℚ),
        (∀ j, candidate j ∈ normalizedChartCorrectionSolutions H A S P B q) ∧
        ∀ sr, sr ∈ normalizedChartCorrectionSolutions H A S P B q →
          ∃ j, candidate j = sr := by
  classical
  let rank := fun α : S => Finsupp.weight normalizedChartTagWeight α.val
  obtain ⟨n, hn, vectors, _, hcover⟩ :=
    exists_finite_rank_triangular_correction_enumeration q hq B hB rank
      (normalizedChartCoefficientMatrix H A S) (fun α : S => P.coeff α.val)
      (normalizedChartCoefficientMatrix_triangular H A S)
      (fun α => (normalizedChartCoefficientMatrix_diagonal H hH A S α).1)
      (fun α => (normalizedChartCoefficientMatrix_diagonal H hH A S α).2)
  let polynomials := fun j : Fin n =>
    (polynomialOfFiniteCoefficientVector S (vectors j).1,
      polynomialOfFiniteCoefficientVector S (vectors j).2)
  have hpolynomials (sr) (hsr : sr ∈ normalizedChartCorrectionSolutions H A S P B q) :
      ∃ j, polynomials j = sr := by
    obtain ⟨j, hj⟩ := hcover _
      (normalizedChartCorrectionSolutions_coefficients H A S P B q sr hsr)
    refine ⟨j, ?_⟩
    dsimp only [polynomials]
    rw [hj]
    exact Prod.ext (polynomialOfFiniteCoefficientVector_reconstruct S sr.1 hsr.1)
      (polynomialOfFiniteCoefficientVector_reconstruct S sr.2 hsr.2.1)
  obtain ⟨m, hm, candidate, hvalid, _, hcomplete⟩ :=
    exists_filtered_finite_enumeration polynomials
      (fun sr => sr ∈ normalizedChartCorrectionSolutions H A S P B q)
  refine ⟨m, ?_, candidate, hvalid, ?_⟩
  · exact hm.trans (by simpa only [Fintype.card_coe] using hn)
  · intro sr hsr
    exact hcomplete sr hsr (hpolynomials sr hsr)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelSupportContraction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (Y i)]

noncomputable def productKernelApply (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (FiniteProbabilityWeights.pi (fun i => K i (x i))).mean f

theorem productKernelApply_eq_matrix (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productKernelApply K f x = productMatrixApply (fun i x y => (K i x).weight y) f x := rfl

theorem productKernelApply_conditional (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (ν : ∀ i, FiniteProbabilityWeights (Y i)) (S : Finset ι)
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productKernelApply K (productConditionalMean ν S f) x =
      (FiniteProbabilityWeights.pi (fun i => if i ∈ S then K i (x i) else ν i)).mean f :=
  productMean_mix_laws (fun i => K i (x i)) ν S f

theorem productKernelApply_sum {J : Type*} (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (D : Finset J) (f : J → (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productKernelApply K (fun y => ∑ j ∈ D, f j y) x = ∑ j ∈ D, productKernelApply K (f j) x :=
  FiniteProbabilityWeights.mean_sum _ D f

theorem productKernelApply_smul (K : ∀ i, X i → FiniteProbabilityWeights (Y i))
    (c : ℝ) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productKernelApply K (fun y => c * f y) x = c * productKernelApply K f x :=
  FiniteProbabilityWeights.mean_const_mul _ c f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (Y i)]

noncomputable def anovaKernelMatrix (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (S : Finset ι)
    (i : ι) (x : X i) (y : Y i) : ℝ :=
  if i ∈ S then centeredKernelMatrix (ν i) (K i) x y else (ν i).weight y

theorem productKernelApply_ANOVA (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (S : Finset ι)
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productKernelApply K (productANOVA ν S f) x = productMatrixApply (anovaKernelMatrix ν K S) f x := by
  have hT (T : Finset ι) : productKernelApply K (productConditionalMean ν T f) x =
      ∑ y, (∏ i, if i ∈ T then (K i (x i)).weight (y i) else (ν i).weight (y i)) * f y := by
    rw [productKernelApply_conditional]
    simp only [FiniteProbabilityWeights.mean, FiniteProbabilityWeights.pi]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp only [hi, ite_true, ite_false]
  change productKernelApply K (fun y => ∑ U ∈ S.powerset,
    (-1 : ℝ) ^ U.card * productConditionalMean ν (S \ U) f y) x = _
  rw [productKernelApply_sum]
  simp_rw [productKernelApply_smul, hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold productMatrixApply
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
        (∏ i, if i ∈ S \ U then (K i (x i)).weight (y i) else (ν i).weight (y i))) * f y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      ring
    _ = _ := by
      rw [partial_product_difference]
      rfl

theorem productKernelApply_ANOVA_active (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (S : Finset ι)
    (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productMatrixApply (anovaKernelMatrix ν K S) (productANOVA ν S f) x =
      productKernelApply K (productANOVA ν S f) x := by
  rw [← productKernelApply_ANOVA]
  have he : productANOVA ν S (productANOVA ν S f) = productANOVA ν S f :=
    funext (productANOVA_idempotent ν S f)
  rw [he]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
  (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
  (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
    (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))

include hC hbound

theorem anovaKernelMatrix_sq_le (S : Finset ι) (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productMatrixApply (anovaKernelMatrix ν K S) f x ^ 2) ≤
      (∏ i ∈ S, C i) * (FiniteProbabilityWeights.pi ν).mean (fun y => f y ^ 2) := by
  have hc (i : ι) : 0 ≤ if i ∈ S then C i else 1 := by
    split_ifs
    · exact hC i
    · exact zero_le_one
  have ha (i : ι) (g : Y i → ℝ) :
      (μ i).mean (fun x => (∑ y, anovaKernelMatrix ν K S i x y * g y) ^ 2) ≤
        (if i ∈ S then C i else 1) * (ν i).mean (fun y => g y ^ 2) := by
    by_cases hi : i ∈ S
    · simp only [anovaKernelMatrix, hi, ite_true]
      exact centeredKernelMatrix_sq_le (μ i) (ν i) (K i) (hC i) (hbound i) g
    · simp only [anovaKernelMatrix, hi, ite_false, one_mul]
      change (μ i).mean (fun _ => (ν i).mean g ^ 2) ≤ _
      rw [FiniteProbabilityWeights.mean_const]
      exact (ν i).mean_square_le g
  simpa only [Fintype.prod_ite_mem] using
    productMatrixApply_sq_le μ ν (anovaKernelMatrix ν K S) (fun i => if i ∈ S then C i else 1) hc ha f

theorem productKernelApply_ANOVA_sq_le (S : Finset ι) (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productKernelApply K (productANOVA ν S f) x ^ 2) ≤
      (∏ i ∈ S, C i) * (FiniteProbabilityWeights.pi ν).mean (fun y => productANOVA ν S f y ^ 2) := by
  simpa only [productKernelApply_ANOVA_active] using
    anovaKernelMatrix_sq_le μ ν K C hC hbound S (productANOVA ν S f)

theorem productCouplingPairing_support_sq_le
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (S : Finset ι) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVA μ S w) (productANOVA ν S f) ^ 2 ≤
        (∏ i ∈ S, C i) * (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S w x ^ 2) *
          (FiniteProbabilityWeights.pi ν).mean (fun y => productANOVA ν S f y ^ 2) := by
  rw [productCouplingPairing_ofKernel]
  change ((FiniteProbabilityWeights.pi μ).mean
    (fun x => productANOVA μ S w x * productKernelApply K (productANOVA ν S f) x)) ^ 2 ≤ _
  have hcs := (FiniteProbabilityWeights.pi μ).mean_mul_sq_le (productANOVA μ S w)
    (productKernelApply K (productANOVA ν S f))
  have hn := productKernelApply_ANOVA_sq_le μ ν K C hC hbound S f
  have hm := mul_le_mul_of_nonneg_left hn
    ((FiniteProbabilityWeights.pi μ).mean_nonneg (fun x => sq_nonneg (productANOVA μ S w x)))
  exact (hcs.trans hm).trans_eq (by ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductTensorGroupedBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {J I : Type*} {X : I → Type*}

def finiteTaggedTupleEquiv : (J → Sigma X) ≃ Σ a : J → I, ∀ j, X (a j) where
  toFun z := ⟨fun j => (z j).1, fun j => (z j).2⟩
  invFun z j := ⟨z.1 j, z.2 j⟩
  left_inv z := by funext j; exact Sigma.eta (z j)
  right_inv z := by cases z; rfl

theorem finiteTaggedTuple_sum [Fintype I] [Fintype J] [DecidableEq J]
    [∀ i, Fintype (X i)] (F : (J → Sigma X) → ℝ) :
    (∑ z, F z) = ∑ a : J → I, ∑ v : ∀ j, X (a j), F (fun j => ⟨a j, v j⟩) := by
  classical
  calc
    (∑ z, F z) = ∑ av : Σ a : J → I, ∀ j, X (a j), F (fun j => ⟨av.1 j, av.2 j⟩) :=
      Fintype.sum_equiv finiteTaggedTupleEquiv _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_sigma _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem finiteProductIntegral_tagged (μ : ∀ i, FiniteProbabilityWeights (X i))
    (F : (J → Sigma X) → ℝ) :
    finiteProductIntegral (fun _ : J => coordinateUnionWeight μ) F =
      ∑ a : J → I, (FiniteProbabilityWeights.pi (fun j => μ (a j))).mean
        (fun v => F (fun j => ⟨a j, v j⟩)) := by
  unfold finiteProductIntegral
  rw [finiteTaggedTuple_sum]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)]

noncomputable def orderedFamilyTensor (k : ℕ) (base : ∀ i, X i)
    (F : Finset I → (∀ i, X i) → ℝ) (z : Fin k → Sigma X) : ℝ := by
  classical
  exact if h : StrictMono (fun j => (z j).1) then
    F (Finset.univ.image (fun j => (z j).1))
      (productTuplePoint (fun j => (z j).1) h.injective (fun j => (z j).2) base)
    else 0

theorem orderedFamilyTensor_energy (μ : ∀ i, FiniteProbabilityWeights (X i))
    (k : ℕ) (base : ∀ i, X i) (F : Finset I → (∀ i, X i) → ℝ)
    (hF : ∀ S, ProductDependsOn S (F S)) :
    finiteProductIntegral (fun _ : Fin k => coordinateUnionWeight μ)
      (fun z => orderedFamilyTensor k base F z ^ 2) =
        ∑ S ∈ Finset.univ.powersetCard k, (FiniteProbabilityWeights.pi μ).mean (fun x => F S x ^ 2) := by
  classical
  unfold finiteProductIntegral
  rw [finiteTaggedTuple_sum]
  calc
    _ = ∑ a : Fin k → I, if StrictMono a then
        (FiniteProbabilityWeights.pi μ).mean (fun x => F (Finset.univ.image a) x ^ 2) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : StrictMono a
      · simp only [orderedFamilyTensor, ha, dite_true, ite_true]
        refine productMean_tuple μ a ha.injective
          (fun x => F (Finset.univ.image a) x ^ 2) ?_ base
        intro x y hxy
        exact congrArg (fun t : ℝ => t ^ 2) (hF (Finset.univ.image a) x y hxy)
      · simp only [orderedFamilyTensor, ha, dite_false, ite_false,
          zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    _ = _ := finiteOrderedSubset_sum k (fun S => (FiniteProbabilityWeights.pi μ).mean (fun x => F S x ^ 2))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem productMean_sum_embeddings_le (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (G : (B → Sigma X) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    (∑ b : B ↪ I, (FiniteProbabilityWeights.pi μ).mean
      (fun x => G (fun j => ⟨b j, x (b j)⟩))) ≤
        finiteProductIntegral (fun _ : B => coordinateUnionWeight μ) G := by
  classical
  rw [finiteProductIntegral_tagged]
  apply Finset.sum_le_sum_of_injOn (fun b : B ↪ I => (b : B → I))
    Function.Embedding.coe_injective.injOn (Finset.subset_univ _) ?_ ?_
  · intro b _
    exact (productMean_pullback μ b b.injective base
      (fun v => G (fun j => ⟨b j, v j⟩))).le
  · intro a _ _
    exact FiniteProbabilityWeights.mean_nonneg _ (fun _ => hG _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)] {k : ℕ}

theorem productTensor_pattern_integral (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (r : Setoid (J × Fin k))
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableEq (Setoid (J × Fin k))]
    (A : J → (Fin k → Sigma X) → ℝ) :
    (∑ a : {a : (J × Fin k) → I // Setoid.ker a = r},
      (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, |A j (fun l => ⟨a.1 (j, l), x (a.1 (j, l))⟩)|)) ≤
      finiteProductIntegral (fun _ : Quotient r => coordinateUnionWeight μ)
        (fun z => ∏ j, |A j (fun l => z (Quotient.mk'' (j, l)))|) := by
  rw [finiteKernelFiber_sum r (fun a => (FiniteProbabilityWeights.pi μ).mean
    (fun x => ∏ j, |A j (fun l => ⟨a (j, l), x (a (j, l))⟩)|))]
  exact productMean_sum_embeddings_le μ base
    (fun z => ∏ j, |A j (fun l => z (Quotient.mk'' (j, l)))|)
    (fun z => Finset.prod_nonneg (fun j _ => abs_nonneg _))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)] {k : ℕ}

theorem productTensor_pattern_bound (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (x₀ : Sigma X) (r : Setoid (J × Fin k))
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel r]
    [DecidableEq (Setoid (J × Fin k))]
    (hrow : ∀ j l m, r (j, l) (j, m) → l = m)
    (hdeg : ∀ s, 2 ≤ (Finset.univ.filter (fun j => ∃ l, r (j, l) s)).card)
    (A : J → (Fin k → Sigma X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z,
      finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k t (A j) z ≤ C j) :
    (∑ a : {a : (J × Fin k) → I // Setoid.ker a = r},
      (FiniteProbabilityWeights.pi μ).mean (fun x =>
        ∏ j, |A j (fun l => ⟨a.1 (j, l), x (a.1 (j, l))⟩)|)) ≤ ∏ j, C j := by
  apply (productTensor_pattern_integral μ base r A).trans
  apply finiteHypergraph_abstract_bound (coordinateUnionWeight μ) (coordinateUnionWeight_nonneg μ)
    x₀ k (fun j l => Quotient.mk'' (j, l)) ?_ ?_ A C hC hsection
  · intro j l m h
    exact hrow j l m (Quotient.exact h)
  · intro b
    induction b using Quotient.inductionOn with
    | h s => simpa only [Quotient.eq] using hdeg s

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)] {k : ℕ}

theorem productTensor_grouped_bound (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (x₀ : Sigma X) (T : Finset ((J × Fin k) → I))
    (hrow : ∀ a ∈ T, ∀ j, Function.Injective (fun l => a (j, l)))
    (hdeg : ∀ a ∈ T, ∀ s,
      2 ≤ (Finset.univ.filter (fun j => ∃ l, a (j, l) = a s)).card)
    (A : J → (Fin k → Sigma X) → ℝ) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hsection : ∀ j t z,
      finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k t (A j) z ≤ C j) :
    (∑ a ∈ T, (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ j, |A j (fun l => ⟨a (j, l), x (a (j, l))⟩)|)) ≤
        ((Fintype.card J * k) ^ (Fintype.card J * k) : ℕ) * ∏ j, C j := by
  classical
  let G : ((J × Fin k) → I) → ℝ := fun a =>
    (FiniteProbabilityWeights.pi μ).mean (fun x =>
      ∏ j, |A j (fun l => ⟨a (j, l), x (a (j, l))⟩)|)
  have hg : ∀ a, 0 ≤ G a := fun a =>
    FiniteProbabilityWeights.mean_nonneg _ (fun x => Finset.prod_nonneg (fun j _ => abs_nonneg _))
  have hp : ∀ r ∈ T.image Setoid.ker,
      (∑ a : {a : (J × Fin k) → I // Setoid.ker a = r}, G a.1) ≤ ∏ j, C j := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    let : Fintype (Quotient (Setoid.ker a)) := Fintype.ofFinite _
    exact productTensor_pattern_bound μ base x₀ (Setoid.ker a)
      (fun j l m h => hrow a ha j h) (hdeg a ha) A C hC hsection
  have h := finiteKernel_sum_bound T G hg (∏ j, C j)
    (Finset.prod_nonneg (fun j _ => hC j)) hp
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FinitePrimitiveCorrectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

private theorem primitive_correction_denominator_bound (q d s : ℕ) {t : ℝ}
    (hq : (q : ℝ) ≤ Real.exp t) (hd : (d : ℝ) ≤ Real.exp t) :
    ((q * d ^ s : ℕ) : ℝ) ≤ Real.exp (((s : ℝ) + 1) * t) := by
  have hp : ((d ^ s : ℕ) : ℝ) ≤ Real.exp ((s : ℝ) * t) := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg d) hd s).trans_eq (Real.exp_nat_mul t s).symm
  calc
    _ = (q : ℝ) * ((d ^ s : ℕ) : ℝ) := by rw [Nat.cast_mul]
    _ ≤ Real.exp t * Real.exp ((s : ℝ) * t) :=
      mul_le_mul hq hp (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (((s : ℝ) + 1) * t) := by rw [← Real.exp_add]; congr 1; ring

private theorem primitive_correction_dimension_bound (u i r s : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hu : (u : ℝ) ≤ p) (hi : (i : ℝ) ≤ p) (hr : (r : ℝ) ≤ p) :
    ((((u + i + 1) ^ s) * r : ℕ) : ℝ) ≤ p * (2 * p + 1) ^ s := by
  have hbase : ((u + i + 1 : ℕ) : ℝ) ≤ 2 * p + 1 := by push_cast; linarith
  have hpw := pow_le_pow_left₀ (Nat.cast_nonneg (u + i + 1)) hbase s
  push_cast at hpw
  push_cast
  calc
    _ ≤ (2 * p + 1) ^ s * p :=
      mul_le_mul hpw hr (Nat.cast_nonneg _) (pow_nonneg (by positivity) s)
    _ = _ := mul_comm _ _

theorem exists_finite_primitive_correction_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (u b i r q d : ℕ) (p L M : ℝ),
      0 ≤ p → (u : ℝ) ≤ p → (b : ℝ) ≤ p → (i : ℝ) ≤ p → (r : ℝ) ≤ p →
      (q : ℝ) ≤ Real.exp ((p + a) ^ a) → (d : ℝ) ≤ Real.exp ((p + a) ^ a) →
      L ≤ Real.exp ((p + a) ^ a) → 0 ≤ M → M ≤ Real.exp ((p + a) ^ a) →
      let Rcap := ((((u + b : ℕ) : ℝ) + 1) ^ s * M) * (max 1 ((i : ℝ) * L)) ^ s
      ((((2 * ⌈((q * d ^ s : ℕ) : ℝ) * Rcap⌉₊ + 3) ^ ((u + i + 1) ^ s)) ^ r : ℕ) : ℝ) ≤
        Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let P := X * (2 * X + 1) ^ s + Polynomial.C s * (3 * X + 1) +
    Polynomial.C (s + 1) * (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro u b i r q d p L M hp hu hb hi hr hq hd hL hM hMcap Rcap
  let t := (p + a) ^ a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let p' := p * (2 * p + 1) ^ s + (s : ℝ) * (3 * p + 1) + ((s : ℝ) + 1) * t
  have hp' : 0 ≤ p' := by dsimp [p']; positivity
  have hfirst0 : 0 ≤ p * (2 * p + 1) ^ s := by positivity
  have hmid0 : 0 ≤ (s : ℝ) * (3 * p + 1) := by positivity
  have hlast0 : 0 ≤ ((s : ℝ) + 1) * t := by positivity
  have hdim : ((((u + i + 1) ^ s) * r : ℕ) : ℝ) ≤ p' :=
    (primitive_correction_dimension_bound u i r s hp hu hi hr).trans (by dsimp [p']; linarith)
  have hdenom : ((q * d ^ s : ℕ) : ℝ) ≤ Real.exp p' :=
    (primitive_correction_denominator_bound q d s hq hd).trans
      (Real.exp_le_exp.mpr (by dsimp [p']; linarith))
  have hR := primitiveCorrectionRadius_le_exp s u b i hp ht hu hb hi hM hMcap hL
  have hR0 : 0 ≤ Rcap := primitiveCorrectionRadius_nonneg s u b i L hM
  have hRcap : Rcap ≤ Real.exp p' := hR.trans
    (Real.exp_le_exp.mpr (by dsimp [p']; linarith))
  have hcount := real_grid_window_count_le_exp (((u + i + 1) ^ s) * r) (q * d ^ s)
    hp' hR0 hdim hdenom hRcap
  rw [pow_mul] at hcount
  exact hcount.trans (Real.exp_le_exp.mpr (by
    simpa [P, X, p', t, Polynomial.eval₂_pow] using hbudget p hp))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CorePairingSplit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_empty (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVA μ ∅ w) (productANOVA ν ∅ f) =
      (FiniteProbabilityWeights.pi μ).mean w * (FiniteProbabilityWeights.pi ν).mean f := by
  simp only [productCouplingPairing, productANOVA_empty, FiniteProbabilityWeights.mean_const]

theorem productCouplingPairing_core_split (J : Finset ι) {r b : ℕ} (hrb : r ≤ b)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVATruncation μ (restrictedDegreeSupports J b) w)
      (productANOVATruncation ν (restrictedDegreeSupports J b) f) =
      (FiniteProbabilityWeights.pi μ).mean w * (FiniteProbabilityWeights.pi ν).mean f +
        (∑ k ∈ Finset.range r, productCouplingPairing c
          (productANOVATruncation μ (J.powersetCard (k + 1)) w)
          (productANOVATruncation ν (J.powersetCard (k + 1)) f)) +
        productCouplingPairing c (productANOVATruncation μ (degreeTailSupports J r b) w)
          (productANOVATruncation ν (degreeTailSupports J r b) f) := by
  simp only [productCouplingPairing_truncation]
  rw [sum_restrictedDegreeSupports_split J hrb, sum_restrictedDegreeSupports_zero,
    productCouplingPairing_empty]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConditioningShellError
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def conditioningCoreSupports (I : Finset ι) (b : ℕ) : Finset (Finset ι) :=
  Iᶜ.powerset.filter (fun B => B.card ≤ b - I.card)

def conditioningShellSupports (I A : Finset ι) (b : ℕ) : Finset (Finset ι) :=
  Iᶜ.powerset.filter (fun B => b - I.card < B.card ∧ A.card + B.card ≤ b)

theorem mem_conditioningShellSupports (I A B : Finset ι) (b : ℕ) :
    B ∈ conditioningShellSupports I A b ↔ B ⊆ Iᶜ ∧ b - I.card < B.card ∧ A.card + B.card ≤ b := by
  simp only [conditioningShellSupports, Finset.mem_filter, Finset.mem_powerset]

variable {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_cutoff_blocks (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    (u v : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ)
    (hu : ProductDependsOn I u) (hv : ProductDependsOn Iᶜ v)
    (hf : ProductDependsOn I f) (hg : ProductDependsOn Iᶜ g) :
    productCouplingPairing c (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun x => u x * v x))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun y => f y * g y)) =
      productCouplingPairing c u f * productCouplingPairing c
        (productANOVATruncation μ (conditioningCoreSupports I b) v)
        (productANOVATruncation ν (conditioningCoreSupports I b) g) +
      ∑ A ∈ I.powerset, productCouplingPairing c (productANOVA μ A u) (productANOVA ν A f) *
        productCouplingPairing c (productANOVATruncation μ (conditioningShellSupports I A b) v)
          (productANOVATruncation ν (conditioningShellSupports I A b) g) := by
  let α := fun A => productCouplingPairing c (productANOVA μ A u) (productANOVA ν A f)
  let β := fun B => productCouplingPairing c (productANOVA μ B v) (productANOVA ν B g)
  have hinside : (∑ A ∈ I.powerset, α A) = productCouplingPairing c u f := by
    dsimp only [α]
    rw [← productCouplingPairing_truncation,
      productANOVATruncation_of_depends μ I u hu, productANOVATruncation_of_depends ν I f hf]
  calc
    _ = ∑ A ∈ I.powerset, ∑ B ∈ Iᶜ.powerset, if A.card + B.card ≤ b then α A * β B else 0 := by
      rw [productCouplingPairing_truncation, sum_support_cutoff_split I b]
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      split_ifs
      · exact productCouplingPairing_ANOVA_blocks c I Iᶜ A B disjoint_compl_right
          (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) u v f g hu hv hf hg
      · rfl
    _ = (∑ A ∈ I.powerset, α A) * (∑ B ∈ Iᶜ.powerset, if B.card ≤ b - I.card then β B else 0) +
        ∑ A ∈ I.powerset, α A *
          (∑ B ∈ Iᶜ.powerset, if b - I.card < B.card ∧ A.card + B.card ≤ b then β B else 0) :=
      sum_cutoff_core_shell I b hIb α β
    _ = _ := by
      rw [hinside]
      simp only [productCouplingPairing_truncation, conditioningCoreSupports, conditioningShellSupports,
        Finset.sum_filter, α, β]

theorem productCouplingPairing_cutoff_atom (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c
      (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I x z * w z))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I y z * f z)) =
      productCouplingAtomMass c I x y * productCouplingPairing c
        (productANOVATruncation μ (conditioningCoreSupports I b) (productSectionAverage μ I I x w))
        (productANOVATruncation ν (conditioningCoreSupports I b) (productSectionAverage ν I I y f)) +
      ∑ A ∈ I.powerset, productCouplingPairing c (productANOVA μ A (productFiberIndicator I x))
        (productANOVA ν A (productFiberIndicator I y)) * productCouplingPairing c
          (productANOVATruncation μ (conditioningShellSupports I A b) (productSectionAverage μ I I x w))
          (productANOVATruncation ν (conditioningShellSupports I A b) (productSectionAverage ν I I y f)) := by
  have h := productCouplingPairing_cutoff_blocks c I b hIb (productFiberIndicator I x)
    (productSectionAverage μ I I x w) (productFiberIndicator I y) (productSectionAverage ν I I y f)
    (productFiberIndicator_depends I x) (productSectionAverage_depends μ I I x w)
    (productFiberIndicator_depends I y) (productSectionAverage_depends ν I I y f)
  simpa only [productFiberIndicator_mul_section, productCouplingPairing_indicators] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_conditioning_error_le (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    {E : ℝ}
    (hshell : ∀ A ∈ I.powerset, |productCouplingPairing c
      (productANOVATruncation μ (conditioningShellSupports I A b) (productSectionAverage μ I I x w))
      (productANOVATruncation ν (conditioningShellSupports I A b) (productSectionAverage ν I I y f))| ≤ E) :
    |productCouplingPairing c
      (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I x z * w z))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I y z * f z)) -
      productCouplingAtomMass c I x y * productCouplingPairing c
        (productANOVATruncation μ (conditioningCoreSupports I b) (productSectionAverage μ I I x w))
        (productANOVATruncation ν (conditioningCoreSupports I b) (productSectionAverage ν I I y f))| ≤
      (2 : ℝ) ^ I.card * E := by
  rw [productCouplingPairing_cutoff_atom c I b hIb x y w f, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _A ∈ I.powerset, E := by
      apply Finset.sum_le_sum
      intro A hA
      rw [abs_mul]
      exact (mul_le_mul (productCouplingPairing_atom_component_le_one c I A x y)
        (hshell A hA) (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
    _ = _ := by simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FiniteNormalizedRealGridCorrection
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem exists_finiteSupport_rationalGridLift {V : Type*}
    (S : Finset (V →₀ ℕ)) (P : MvPolynomial V ℝ) (q : ℕ)
    (hsupport : P.support ⊆ S)
    (hgrid : ∀ α : V →₀ ℕ, ∃ z : ℤ, P.coeff α = (z : ℝ) / (q : ℝ)) :
    ∃ r : MvPolynomial V ℚ, r.support ⊆ S ∧
      (∀ α : V →₀ ℕ, ∃ z : ℤ, r.coeff α = (z : ℚ) / (q : ℚ)) ∧
      MvPolynomial.map (Rat.castHom ℝ) r = P := by
  classical
  let z : S → ℤ := fun α => Classical.choose (hgrid α.val)
  let c : S → ℚ := fun α => (z α : ℚ) / (q : ℚ)
  let r := polynomialOfFiniteCoefficientVector S c
  have hcoeff (α : S) : r.coeff α.val = c α :=
    polynomialOfFiniteCoefficientVector_coeff S c α
  have hzero (α : V →₀ ℕ) (hα : α ∉ S) : r.coeff α = 0 :=
    polynomialOfFiniteCoefficientVector_coeff_eq_zero_of_not_mem S c α hα
  refine ⟨r, polynomialOfFiniteCoefficientVector_support_subset S c, ?_, ?_⟩
  · intro α
    by_cases hα : α ∈ S
    · exact ⟨z ⟨α, hα⟩, hcoeff ⟨α, hα⟩⟩
    · refine ⟨0, ?_⟩
      rw [hzero α hα]
      simp only [Int.cast_zero, zero_div]
  · ext α
    rw [MvPolynomial.coeff_map]
    by_cases hα : α ∈ S
    · rw [hcoeff ⟨α, hα⟩]
      change (Rat.castHom ℝ) ((z ⟨α, hα⟩ : ℚ) / (q : ℚ)) = P.coeff α
      simp only [map_div₀, map_intCast, map_natCast]
      exact (Classical.choose_spec (hgrid α)).symm
    · rw [hzero α hα, map_zero]
      exact (MvPolynomial.notMem_support_iff.mp (fun h => hα (hsupport h))).symm

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U V : Type*}

def normalizedRealGridCorrectionSolutions
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ) (B : ℝ) (q : ℕ) :
    Set (MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℝ) :=
  {sr | sr.1.support ⊆ S ∧ sr.2.support ⊆ S ∧
    (∀ α, |sr.1.coeff α| ≤ B) ∧
    (∀ α, ∃ z : ℤ, sr.2.coeff α = (z : ℝ) / q) ∧
    P = aeval (R := ℝ) (normalizedRealPolynomialChart H A) sr.1 + sr.2}

private theorem normalizedChartCorrectionSolutions_map
    (H : U → ℝ) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ) (B : ℝ) (q : ℕ)
    (sr : MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℚ)
    (hsr : sr ∈ normalizedChartCorrectionSolutions H A S P B q) :
    (sr.1, MvPolynomial.map (Rat.castHom ℝ) sr.2) ∈
      normalizedRealGridCorrectionSolutions H A S P B q := by
  refine ⟨hsr.1, (support_map_subset (Rat.castHom ℝ) sr.2).trans hsr.2.1,
    hsr.2.2.1, ?_, hsr.2.2.2.2⟩
  intro α
  obtain ⟨z, hz⟩ := hsr.2.2.2.1 α
  refine ⟨z, ?_⟩
  rw [coeff_map, hz]
  simp

theorem exists_finite_normalized_real_grid_corrections
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : V → MvPolynomial U ℝ)
    (S : Finset ((U ⊕ V) →₀ ℕ)) (P : MvPolynomial (U ⊕ V) ℝ)
    (B : ℝ) (hB : 0 ≤ B) (q : ℕ) (hq : 0 < q) :
    ∃ m : ℕ, m ≤ (2 * ⌈(q : ℝ) * B⌉₊ + 3) ^ S.card ∧
      ∃ candidate : Fin m → (MvPolynomial (U ⊕ V) ℝ × MvPolynomial (U ⊕ V) ℝ),
        (∀ j, candidate j ∈ normalizedRealGridCorrectionSolutions H A S P B q) ∧
        ∀ sr, sr ∈ normalizedRealGridCorrectionSolutions H A S P B q →
          ∃ j, candidate j = sr := by
  obtain ⟨m, hm, candidate, hvalid, hcomplete⟩ :=
    exists_finite_normalized_chart_corrections H hH A S P B hB q hq
  refine ⟨m, hm, (fun j => ((candidate j).1,
    MvPolynomial.map (Rat.castHom ℝ) (candidate j).2)), ?_, ?_⟩
  · intro j
    exact normalizedChartCorrectionSolutions_map H A S P B q (candidate j) (hvalid j)
  · intro sr hsr
    obtain ⟨r, hrsupport, hrgrid, hrmap⟩ :=
      exists_finiteSupport_rationalGridLift S sr.2 q hsr.2.1 hsr.2.2.2.1
    have hr : (sr.1, r) ∈ normalizedChartCorrectionSolutions H A S P B q := by
      refine ⟨hsr.1, hrsupport, hsr.2.2.1, hrgrid, ?_⟩
      rw [hrmap]
      exact hsr.2.2.2.2
    obtain ⟨j, hj⟩ := hcomplete (sr.1, r) hr
    refine ⟨j, ?_⟩
    change ((candidate j).1, MvPolynomial.map (Rat.castHom ℝ) (candidate j).2) = sr
    rw [hj]
    exact Prod.ext rfl hrmap

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportPairingAggregation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem productCouplingPairing_truncation_abs_le
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (D : Finset (Finset ι)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hprod : ∀ S ∈ D, (∏ i ∈ S, C i) ≤ ρ ^ 2)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
        ρ * Real.sqrt (productANOVAEnergy μ D w) * Real.sqrt (productANOVAEnergy ν D f) := by
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  have ha (S : Finset ι) : 0 ≤ (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S w x ^ 2) :=
    FiniteProbabilityWeights.mean_nonneg _ (fun x => sq_nonneg (productANOVA μ S w x))
  have hb (S : Finset ι) : 0 ≤ (FiniteProbabilityWeights.pi ν).mean (fun x => productANOVA ν S f x ^ 2) :=
    FiniteProbabilityWeights.mean_nonneg _ (fun x => sq_nonneg (productANOVA ν S f x))
  have hpoint (S : Finset ι) (hS : S ∈ D) :
      productCouplingPairing c (productANOVA μ S w) (productANOVA ν S f) ^ 2 ≤
        (ρ ^ 2 * (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S w x ^ 2)) *
          (FiniteProbabilityWeights.pi ν).mean (fun x => productANOVA ν S f x ^ 2) :=
    (productCouplingPairing_support_sq_le μ ν K C hC hbound hK S w f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod S hS) (ha S)) (hb S))
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D
    (fun S _ => mul_nonneg (sq_nonneg ρ) (ha S)) (fun S _ => hb S) hpoint
  rw [← Finset.mul_sum] at hs
  change (∑ S ∈ D, productCouplingPairing c (productANOVA μ S w) (productANOVA ν S f)) ^ 2 ≤
    ρ ^ 2 * productANOVAEnergy μ D w * productANOVAEnergy ν D f at hs
  rw [productCouplingPairing_truncation]
  calc
    _ = Real.sqrt ((∑ S ∈ D, productCouplingPairing c (productANOVA μ S w) (productANOVA ν S f)) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (ρ ^ 2 * productANOVAEnergy μ D w * productANOVAEnergy ν D f) := Real.sqrt_le_sqrt hs
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg ρ) (productANOVAEnergy_nonneg μ D w)),
        Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVASectionNormalizedBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_smul (S : Finset I) (c : ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ S (fun y => c * f y) x = c * productANOVA μ S f x := by
  simp only [productANOVA, productConditionalMean_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  ring

theorem productANOVAEnergy_smul (D : Finset (Finset I)) (c : ℝ) (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ D (fun y => c * f y) = c ^ 2 * productANOVAEnergy μ D f := by
  simp only [productANOVAEnergy, productANOVA_smul, mul_pow,
    FiniteProbabilityWeights.mean_const_mul, Finset.mul_sum]

theorem sqrt_productANOVAEnergy_smul (D : Finset (Finset I)) (c : ℝ) (f : (∀ i, X i) → ℝ) :
    Real.sqrt (productANOVAEnergy μ D (fun y => c * f y)) =
      |c| * Real.sqrt (productANOVAEnergy μ D f) := by
  rw [productANOVAEnergy_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

noncomputable def productANOVASectionEnergy (T : Finset I) (D : Finset (Finset I))
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ U ∈ D, (FiniteProbabilityWeights.pi μ).mean
    (fun x => productANOVA μ (T ∪ U) f (productCoordinateMix T z x) ^ 2)

theorem productANOVASectionEnergy_nonneg (T : Finset I) (D : Finset (Finset I))
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    0 ≤ productANOVASectionEnergy μ T D z f :=
  Finset.sum_nonneg (fun _ _ => (FiniteProbabilityWeights.pi μ).mean_nonneg (fun _ => sq_nonneg _))

theorem sqrt_productANOVASectionEnergy_le (T : Finset I) (D : Finset (Finset I))
    (hD : ∀ U ∈ D, Disjoint T U) (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    Real.sqrt (productANOVASectionEnergy μ T D z f) ≤
      ∑ A ∈ T.powerset, Real.sqrt (productANOVAEnergy μ D (productSectionAverage μ T A z f)) := by
  have hsign (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  have h := (FiniteProbabilityWeights.pi μ).sqrt_sum_mean_sq_triangle T.powerset D
    (fun A U x => (-1 : ℝ) ^ (T.card - A.card) *
      productANOVA μ U (productSectionAverage μ T A z f) x)
  have he : productANOVASectionEnergy μ T D z f =
      ∑ U ∈ D, (FiniteProbabilityWeights.pi μ).mean (fun x =>
        (∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) *
          productANOVA μ U (productSectionAverage μ T A z f) x) ^ 2) := by
    apply Finset.sum_congr rfl
    intro U hU
    congr 1
    funext x
    rw [productANOVA_disjoint_section μ T U (hD U hU)]
  rw [he]
  simpa only [mul_pow, hsign, one_mul, productANOVAEnergy] using h

theorem sqrt_productANOVASectionEnergy_le_normalized (T : Finset I) (D : Finset (Finset I))
    (hD : ∀ U ∈ D, Disjoint T U) (z : ∀ i, X i) {K : ℝ} (hK : 0 < K)
    (f : (∀ i, X i) → ℝ) :
    Real.sqrt (productANOVASectionEnergy μ T D z f) ≤
      ∑ A ∈ T.powerset, K ^ A.card *
        Real.sqrt (productANOVAEnergy μ D (productNormalizedSection μ T A z K f)) := by
  apply (sqrt_productANOVASectionEnergy_le μ T D hD z f).trans_eq
  apply Finset.sum_congr rfl
  intro A _
  have he : productSectionAverage μ T A z f =
      fun x => K ^ A.card * productNormalizedSection μ T A z K f x :=
    funext (productSectionAverage_eq_normalized μ T A z hK.ne' f)
  rw [he, sqrt_productANOVAEnergy_smul, abs_of_nonneg (pow_nonneg hK.le _)]

theorem sqrt_productANOVASectionEnergy_le_of_normalized (T : Finset I) (D : Finset (Finset I))
    (hD : ∀ U ∈ D, Disjoint T U) (z : ∀ i, X i) {K B : ℝ} (hK : 0 < K)
    (f : (∀ i, X i) → ℝ)
    (hB : ∀ A ∈ T.powerset,
      Real.sqrt (productANOVAEnergy μ D (productNormalizedSection μ T A z K f)) ≤ B) :
    Real.sqrt (productANOVASectionEnergy μ T D z f) ≤ (1 + K) ^ T.card * B := by
  apply (sqrt_productANOVASectionEnergy_le_normalized μ T D hD z hK f).trans
  calc
    (∑ A ∈ T.powerset, K ^ A.card *
      Real.sqrt (productANOVAEnergy μ D (productNormalizedSection μ T A z K f)))
        ≤ ∑ A ∈ T.powerset, K ^ A.card * B :=
      Finset.sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hB A hA) (pow_nonneg hK.le _))
    _ = (1 + K) ^ T.card * B := by
      rw [← Finset.sum_mul]
      congr 1
      simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ : I => K) T).symm

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVASection_bound_of_lower_degree
    (T : Finset I) (D : Finset (Finset I)) (d r : ℕ) (hTr : T.card ≤ r)
    (hD : ∀ U ∈ D, Disjoint T U ∧ U.card = d)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {K M B : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (f : (∀ i, X i) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - T.card) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard d) g) ≤ B) :
    Real.sqrt (productANOVASectionEnergy μ T D z f) ≤ (1 + K) ^ T.card * B := by
  apply sqrt_productANOVASectionEnergy_le_of_normalized μ T D (fun U hU => (hD U hU).1)
    z (lt_of_lt_of_le zero_lt_one hK) f
  intro A hA
  have hAT : A ⊆ T := Finset.mem_powerset.mp hA
  have hcard : A.card ≤ T.card := Finset.card_le_card hAT
  have hG := productNormalizedSection_boundedMarginals μ T A hAT z hz hK (hcard.trans hTr) f hf
  apply (Real.sqrt_le_sqrt (productANOVAEnergy_le_level μ D d (fun U hU => (hD U hU).2)
    (productNormalizedSection μ T A z K f))).trans
  apply hLower (productNormalizedSection μ T A z K f)
    (productNormalizedSection_nonneg μ T A z (le_trans zero_le_one hK) f hf0)
    (productNormalizedSection_le μ T A z hK hM f hfM)
  intro J hJ x hx
  exact hG J (by omega) x hx

omit μ [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] in
theorem anovaSection_power_bound {j k : ℕ} (hjk : j ≤ k) {K R : ℝ}
    (hK : 1 ≤ K) (hR : 1 + K ≤ R) :
    (1 + K) ^ j * R ^ (2 * (k - j)) ≤ R ^ (2 * k - j) := by
  have hR0 : 0 ≤ R := by linarith
  calc
    (1 + K) ^ j * R ^ (2 * (k - j)) ≤ R ^ j * R ^ (2 * (k - j)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hR j) (pow_nonneg hR0 _)
    _ = R ^ (2 * k - j) := by
      rw [← pow_add]
      congr 1
      omega

omit μ [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] in
theorem anovaSection_power_bound_positive {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    {K R : ℝ} (hK : 1 ≤ K) (hR : 1 + K ≤ R) :
    (1 + K) ^ j * R ^ (2 * (k - j)) ≤ R ^ (2 * k - 1) :=
  (anovaSection_power_bound hjk hK hR).trans (pow_le_pow_right₀ (by linarith) (by omega))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

def disjointCoordinateLevel (T : Finset I) (d : ℕ) : Finset (Finset I) :=
  (Finset.univ.powersetCard d).filter (fun U => Disjoint T U)

omit μ [∀ i, Fintype (X i)] in
theorem mem_disjointCoordinateLevel (T U : Finset I) (d : ℕ) :
    U ∈ disjointCoordinateLevel T d ↔ Disjoint T U ∧ U.card = d := by
  simp only [disjointCoordinateLevel, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, and_comm]

noncomputable def productANOVASectionTensor (T : Finset I) (d : ℕ)
    (z base : ∀ i, X i) (f : (∀ i, X i) → ℝ) : (Fin d → Sigma X) → ℝ :=
  orderedFamilyTensor d base (fun U x =>
    if Disjoint T U then productANOVA μ (T ∪ U) f (productCoordinateMix T z x) else 0)

theorem productANOVASectionTensor_energy (T : Finset I) (d : ℕ)
    (z base : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    finiteProductIntegral (fun _ : Fin d => coordinateUnionWeight μ)
      (fun v => productANOVASectionTensor μ T d z base f v ^ 2) =
        productANOVASectionEnergy μ T (disjointCoordinateLevel T d) z f := by
  unfold productANOVASectionTensor
  rw [orderedFamilyTensor_energy μ]
  · simp only [productANOVASectionEnergy, disjointCoordinateLevel, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hTU : Disjoint T U
    · simp only [hTU, ite_true]
    · simp only [hTU, ite_false, zero_pow (by decide : 2 ≠ 0), FiniteProbabilityWeights.mean_const]
  · intro U
    by_cases hTU : Disjoint T U
    · simpa only [hTU, ite_true] using (productANOVA_depends μ (T ∪ U) f).mix z
    · intro x y _
      simp only [hTU, ite_false]

theorem productANOVASectionTensor_bound_of_lower_degree (T : Finset I) (d r : ℕ)
    (hTr : T.card ≤ r) (z base : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0) {K M B : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (f : (∀ i, X i) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) (hf : ProductBoundedMarginals μ f K r)
    (hLower : ∀ g : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) → ProductBoundedMarginals μ g K (r - T.card) →
        Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard d) g) ≤ B) :
    Real.sqrt (finiteProductIntegral (fun _ : Fin d => coordinateUnionWeight μ)
      (fun v => productANOVASectionTensor μ T d z base f v ^ 2)) ≤ (1 + K) ^ T.card * B := by
  rw [productANOVASectionTensor_energy]
  exact productANOVASection_bound_of_lower_degree μ T (disjointCoordinateLevel T d) d r hTr
    (fun U hU => (mem_disjointCoordinateLevel T U d).mp hU) z hz hK hM f hf0 hfM hf hLower

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVASectionTensor_bound_of_normalized (T : Finset I) (d : ℕ)
    (z base : ∀ i, X i) {K B : ℝ} (hK : 0 < K) (f : (∀ i, X i) → ℝ)
    (hLower : ∀ A ⊆ T,
      Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard d)
        (productNormalizedSection μ T A z K f)) ≤ B) :
    Real.sqrt (finiteProductIntegral (fun _ : Fin d => coordinateUnionWeight μ)
      (fun v => productANOVASectionTensor μ T d z base f v ^ 2)) ≤ (1 + K) ^ T.card * B := by
  rw [productANOVASectionTensor_energy]
  apply sqrt_productANOVASectionEnergy_le_of_normalized μ T (disjointCoordinateLevel T d)
    (fun U hU => ((mem_disjointCoordinateLevel T U d).mp hU).1) z hK f
  intro A hA
  apply (Real.sqrt_le_sqrt (productANOVAEnergy_le_level μ (disjointCoordinateLevel T d) d
    (fun U hU => ((mem_disjointCoordinateLevel T U d).mp hU).2)
    (productNormalizedSection μ T A z K f))).trans
  exact hLower A (Finset.mem_powerset.mp hA)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelCoreComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_support_factor_bound (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    {κ : ℝ} (hcap : ∀ i, C i ≤ κ ^ 2) (S : Finset ι) :
    (∏ i ∈ S, C i) ≤ (κ ^ S.card) ^ 2 := by
  calc
    _ ≤ ∏ _i ∈ S, κ ^ 2 := Finset.prod_le_prod₀ (fun i _ => hC i) (fun i _ => hcap i)
    _ = _ := by
      rw [Finset.prod_const, ← pow_mul, ← pow_mul, Nat.mul_comm 2 S.card]

variable {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
  (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
  (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
    (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
  (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)

include hC hbound

theorem productCouplingPairing_level_abs_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hcap : ∀ i, C i ≤ κ ^ 2) (k : ℕ) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ (Finset.univ.powersetCard k) w)
      (productANOVATruncation ν (Finset.univ.powersetCard k) f)| ≤
      κ ^ k * Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) *
        Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) := by
  apply productCouplingPairing_truncation_abs_le μ ν K C hC hbound hK _ (pow_nonneg hκ k) _ w f
  intro S hS
  have hc := (Finset.mem_powersetCard.mp hS).2
  simpa only [hc] using prod_support_factor_bound C hC hcap S

theorem productCouplingPairing_tail_abs_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcap : ∀ i, C i ≤ κ ^ 2) (r : ℕ) (D : Finset (Finset ι))
    (hmin : ∀ S ∈ D, r ≤ S.card) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
      κ ^ r * Real.sqrt (productANOVAEnergy μ D w) * Real.sqrt (productANOVAEnergy ν D f) := by
  apply productCouplingPairing_truncation_abs_le μ ν K C hC hbound hK D (pow_nonneg hκ0 r) _ w f
  intro S hS
  have hh := pow_le_pow_of_le_one hκ0 hκ1 (hmin S hS)
  exact (prod_support_factor_bound C hC hcap S).trans
    (pow_le_pow_left₀ (pow_nonneg hκ0 S.card) hh 2)

theorem productCouplingPairing_level_of_bounds {κ A B : ℝ} (hκ : 0 ≤ κ)
    (hcap : ∀ i, C i ≤ κ ^ 2) (k : ℕ) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) ≤ A)
    (hf : Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) ≤ B) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ (Finset.univ.powersetCard k) w)
      (productANOVATruncation ν (Finset.univ.powersetCard k) f)| ≤ κ ^ k * A * B := by
  apply (productCouplingPairing_level_abs_le μ ν K C hC hbound hK hκ hcap k w f).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw (pow_nonneg hκ k)) hf (Real.sqrt_nonneg _)
    (mul_nonneg (pow_nonneg hκ k) ((Real.sqrt_nonneg _).trans hw))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productCouplingPairing_low_levels_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    {κ A B : ℝ} (hκ : 0 ≤ κ) (hcap : ∀ i, C i ≤ κ ^ 2)
    (hsmall : κ * A ^ 2 * B ^ 2 ≤ 1 / 2) (r : ℕ)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) ≤ A ^ (2 * k))
    (hf : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) ≤ B ^ (2 * k)) :
    |∑ j ∈ Finset.range r, productCouplingPairing
      (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ (Finset.univ.powersetCard (j + 1)) w)
      (productANOVATruncation ν (Finset.univ.powersetCard (j + 1)) f)| ≤ 2 * (κ * A ^ 2 * B ^ 2) := by
  calc
    _ ≤ ∑ j ∈ Finset.range r, |productCouplingPairing
        (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
        (productANOVATruncation μ (Finset.univ.powersetCard (j + 1)) w)
        (productANOVATruncation ν (Finset.univ.powersetCard (j + 1)) f)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range r, (κ * A ^ 2 * B ^ 2) ^ (j + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hle : j + 1 ≤ r := Finset.mem_range.mp hj
      have hb := productCouplingPairing_level_of_bounds μ ν K C hC hbound hK hκ hcap (j + 1) w f
        (hw (j + 1) (by omega) hle) (hf (j + 1) (by omega) hle)
      exact hb.trans_eq (by rw [mul_pow, mul_pow, pow_mul, pow_mul])
    _ ≤ _ := low_level_series_bound (by positivity) hsmall r

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteKernel_contraction_sq {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteProbabilityWeights X) (ν : FiniteProbabilityWeights Y)
    (K : X → FiniteProbabilityWeights Y)
    (hK : ∀ f : Y → ℝ, μ.mean (fun x => (K x).mean f) = ν.mean f) (f : Y → ℝ) :
    μ.mean (fun x => (K x).mean f ^ 2) ≤ ν.mean (fun y => f y ^ 2) :=
  (μ.mean_mono (fun x => (K x).mean_square_le f)).trans_eq (hK (fun y => f y ^ 2))

theorem productCouplingPairing_restricted_tail_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (J : Finset ι) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcap : ∀ i ∈ J, C i ≤ κ ^ 2) (r : ℕ) (D : Finset (Finset ι))
    (hsub : ∀ S ∈ D, S ⊆ J) (hmin : ∀ S ∈ D, r ≤ S.card)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
      κ ^ r * Real.sqrt (productANOVAEnergy μ D w) * Real.sqrt (productANOVAEnergy ν D f) := by
  apply productCouplingPairing_truncation_abs_le μ ν K C hC hbound hK D (pow_nonneg hκ0 r) _ w f
  intro S hS
  have hp : (∏ i ∈ S, C i) ≤ (κ ^ S.card) ^ 2 := by
    calc
      _ ≤ ∏ _i ∈ S, κ ^ 2 := Finset.prod_le_prod₀ (fun i _ => hC i) (fun i hi => hcap i (hsub S hS hi))
      _ = _ := by rw [Finset.prod_const, ← pow_mul, ← pow_mul, Nat.mul_comm 2 S.card]
  exact hp.trans (pow_le_pow_left₀ (pow_nonneg hκ0 S.card)
    (pow_le_pow_of_le_one hκ0 hκ1 (hmin S hS)) 2)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productKernel_conditioning_shell_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    {κ M N : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcap : ∀ i ∉ I, C i ≤ κ ^ 2)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ A ∈ I.powerset,
      Real.sqrt (productANOVAEnergy μ (conditioningShellSupports I A b) (productSectionAverage μ I I x w)) ≤ M)
    (hf : ∀ A ∈ I.powerset,
      Real.sqrt (productANOVAEnergy ν (conditioningShellSupports I A b) (productSectionAverage ν I I y f)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    |productCouplingPairing c
      (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I x z * w z))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I y z * f z)) -
      productCouplingAtomMass c I x y * productCouplingPairing c
        (productANOVATruncation μ (conditioningCoreSupports I b) (productSectionAverage μ I I x w))
        (productANOVATruncation ν (conditioningCoreSupports I b) (productSectionAverage ν I I y f))| ≤
      (2 : ℝ) ^ I.card * (κ ^ (b - I.card) * M * N) := by
  dsimp only
  apply productCouplingPairing_conditioning_error_le _ I b hIb x y w f
  intro A hA
  have hs (S : Finset ι) (hS : S ∈ conditioningShellSupports I A b) :=
    (mem_conditioningShellSupports I A S b).mp hS
  have ht := productCouplingPairing_restricted_tail_abs_le μ ν K C hC hbound hK Iᶜ hκ0 hκ1
    (fun i hi => hcap i (Finset.mem_compl.mp hi)) (b - I.card) (conditioningShellSupports I A b)
    (fun S hS => (hs S hS).1) (fun S hS => (hs S hS).2.1.le)
    (productSectionAverage μ I I x w) (productSectionAverage ν I I y f)
  apply ht.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hw A hA) (pow_nonneg hκ0 _)) (hf A hA)
    (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hκ0 _) ((Real.sqrt_nonneg _).trans (hw A hA)))

theorem productKernel_conditioning_shell_of_truncated {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (I : Finset ι) (b : ℕ) (hIb : I.card ≤ b)
    {κ M N : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcap : ∀ i ∉ I, C i ≤ κ ^ 2)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b) (productSectionAverage μ I I x w)) ≤ M)
    (hf : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b) (productSectionAverage ν I I y f)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    |productCouplingPairing c
      (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I x z * w z))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I y z * f z)) -
      productCouplingAtomMass c I x y * productCouplingPairing c
        (productANOVATruncation μ (conditioningCoreSupports I b) (productSectionAverage μ I I x w))
        (productANOVATruncation ν (conditioningCoreSupports I b) (productSectionAverage ν I I y f))| ≤
      (2 : ℝ) ^ I.card * (κ ^ (b - I.card) * M * N) := by
  have hsub (A : Finset ι) : conditioningShellSupports I A b ⊆ lowDegreeCoordinateSets ι b := by
    intro S hS
    have hh := (mem_conditioningShellSupports I A S b).mp hS
    apply (mem_lowDegreeCoordinateSets ι b S).mpr
    omega
  apply productKernel_conditioning_shell_bound μ ν K C hC hbound hK I b hIb hκ0 hκ1 hcap x y w f
  · intro A _
    exact (Real.sqrt_le_sqrt (productANOVAEnergy_mono μ (hsub A) _)).trans hw
  · intro A _
    exact (Real.sqrt_le_sqrt (productANOVAEnergy_mono ν (hsub A) _)).trans hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
  (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
  (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
    (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
  (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)

include hC hbound

theorem productCouplingPairing_restricted_level_of_bounds (J : Finset ι)
    {κ A B : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∈ J, C i ≤ κ ^ 2)
    (k : ℕ) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) ≤ A)
    (hf : Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) ≤ B) :
    |productCouplingPairing (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ (J.powersetCard k) w)
      (productANOVATruncation ν (J.powersetCard k) f)| ≤ κ ^ k * A * B := by
  have hcard (S : Finset ι) (hS : S ∈ J.powersetCard k) := (Finset.mem_powersetCard.mp hS).2
  have hwr := (Real.sqrt_le_sqrt (productANOVAEnergy_le_level μ (J.powersetCard k) k hcard w)).trans hw
  have hfr := (Real.sqrt_le_sqrt (productANOVAEnergy_le_level ν (J.powersetCard k) k hcard f)).trans hf
  have ht := productCouplingPairing_restricted_tail_abs_le μ ν K C hC hbound hK J hκ0 hκ1 hcap k
    (J.powersetCard k) (fun S hS => (Finset.mem_powersetCard.mp hS).1)
    (fun S hS => (hcard S hS).ge) w f
  apply ht.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hwr (pow_nonneg hκ0 k)) hfr (Real.sqrt_nonneg _)
    (mul_nonneg (pow_nonneg hκ0 k) ((Real.sqrt_nonneg _).trans hwr))

theorem productCouplingPairing_restricted_low_levels_small (J : Finset ι)
    {κ A B : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∈ J, C i ≤ κ ^ 2)
    (hsmall : κ * A ^ 2 * B ^ 2 ≤ 1 / 2) (r : ℕ)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) ≤ A ^ (2 * k))
    (hf : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) ≤ B ^ (2 * k)) :
    |∑ j ∈ Finset.range r, productCouplingPairing
      (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
      (productANOVATruncation μ (J.powersetCard (j + 1)) w)
      (productANOVATruncation ν (J.powersetCard (j + 1)) f)| ≤ 2 * (κ * A ^ 2 * B ^ 2) := by
  calc
    _ ≤ ∑ j ∈ Finset.range r, |productCouplingPairing
        (fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i))
        (productANOVATruncation μ (J.powersetCard (j + 1)) w)
        (productANOVATruncation ν (J.powersetCard (j + 1)) f)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range r, (κ * A ^ 2 * B ^ 2) ^ (j + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hle : j + 1 ≤ r := Finset.mem_range.mp hj
      have hb := productCouplingPairing_restricted_level_of_bounds μ ν K C hC hbound hK J hκ0 hκ1 hcap
        (j + 1) w f (hw (j + 1) (by omega) hle) (hf (j + 1) (by omega) hle)
      exact hb.trans_eq (by rw [mul_pow, mul_pow, pow_mul, pow_mul])
    _ ≤ _ := low_level_series_bound (by positivity) hsmall r

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productKernel_core_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (J : Finset ι) {r b : ℕ} (hrb : r ≤ b)
    {κ A B M N : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∈ J, C i ≤ κ ^ 2)
    (hsmall : κ * A ^ 2 * B ^ 2 ≤ 1 / 2)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) ≤ A ^ (2 * k))
    (hf : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) ≤ B ^ (2 * k))
    (hM : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b) w) ≤ M)
    (hN : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b) f) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    |productCouplingPairing c (productANOVATruncation μ (restrictedDegreeSupports J b) w)
      (productANOVATruncation ν (restrictedDegreeSupports J b) f) -
      (FiniteProbabilityWeights.pi μ).mean w * (FiniteProbabilityWeights.pi ν).mean f| ≤
      2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N := by
  dsimp only
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  have hlo := productCouplingPairing_restricted_low_levels_small μ ν K C hC hbound hK J
    hκ0 hκ1 hcap hsmall r w f hw hf
  have hsub : degreeTailSupports J r b ⊆ lowDegreeCoordinateSets ι b := by
    intro S hS
    exact (mem_lowDegreeCoordinateSets ι b S).mpr ((mem_degreeTailSupports J S r b).mp hS).2.2
  have hwm := (Real.sqrt_le_sqrt (productANOVAEnergy_mono μ hsub w)).trans hM
  have hfn := (Real.sqrt_le_sqrt (productANOVAEnergy_mono ν hsub f)).trans hN
  have ht := productCouplingPairing_restricted_tail_abs_le μ ν K C hC hbound hK J hκ0 hκ1 hcap r
    (degreeTailSupports J r b) (fun S hS => ((mem_degreeTailSupports J S r b).mp hS).1)
    (fun S hS => ((mem_degreeTailSupports J S r b).mp hS).2.1.le) w f
  have htail : |productCouplingPairing c (productANOVATruncation μ (degreeTailSupports J r b) w)
      (productANOVATruncation ν (degreeTailSupports J r b) f)| ≤ κ ^ r * M * N :=
    ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hwm (pow_nonneg hκ0 r)) hfn
      (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hκ0 r) ((Real.sqrt_nonneg _).trans hwm)))
  calc
    _ = |(∑ k ∈ Finset.range r, productCouplingPairing c
          (productANOVATruncation μ (J.powersetCard (k + 1)) w)
          (productANOVATruncation ν (J.powersetCard (k + 1)) f)) +
        productCouplingPairing c (productANOVATruncation μ (degreeTailSupports J r b) w)
          (productANOVATruncation ν (degreeTailSupports J r b) f)| := by
      rw [productCouplingPairing_core_split c J hrb]
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hlo htail)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ObservedUnitTruncation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productTruncatedGram_bound (r f : (∀ i, X i) → ℝ)
    (hr : ∀ x, 0 ≤ r x) {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset I)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
        |productConditionalMean μ S r x - 1| ≤ η) :
    productANOVAEnergy μ D (fun x => r x * f x) ≤
      2 * M * (FiniteProbabilityWeights.pi μ).mean (fun x => r x * f x) +
        2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  let p := FiniteProbabilityWeights.pi μ
  let h := fun x => r x * f x
  let P := productANOVATruncation μ D h
  let A := productANOVAEnergy μ D h
  let B := M * p.mean h
  let C := (2 : ℝ) ^ b * M * (1 + η)
  let E := η * (D.card : ℝ) ^ 2 * C ^ 2
  have hM : 0 ≤ M := (p.mean_nonneg (fun x => (hf x).1)).trans
    ((p.mean_mono (fun x => (hf x).2)).trans_eq (p.mean_const M))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap : ∀ S ∈ D, ∀ x, p.weight x ≠ 0 → |productANOVA μ S h x| ≤ C := by
    intro S hS x hx
    have hc := productANOVA_weighted_cap μ r f hr hM hf S
      (fun T hT => hclose T (by
        have := Finset.card_le_card hT
        have := hcard S hS
        omega)) x hx
    have hpw : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ b := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hcard S hS)
    exact hc.trans (by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hpw (mul_nonneg hM (by linarith : 0 ≤ 1 + η))])
  have herr := productFamily_square_comparison μ r D (fun S => productANOVA μ S h)
    hη hC hcard (fun S _ => productANOVA_depends μ S h) hcap hclose
  change |p.mean (fun x => r x * P x ^ 2) - p.mean (fun x => P x ^ 2)| ≤ E at herr
  have hsquare : p.mean (fun x => P x ^ 2) = A := productANOVAEnergy_square μ D h
  rw [hsquare] at herr
  have hpair : p.mean (fun x => r x * f x * P x) = A :=
    (productANOVAEnergy_pairing μ D h).symm
  have hA : 0 ≤ A := productANOVAEnergy_nonneg μ D h
  have hB : 0 ≤ B := mul_nonneg hM (p.mean_nonneg (fun x => mul_nonneg (hr x) (hf x).1))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hP : 0 ≤ p.mean (fun x => r x * P x ^ 2) :=
    p.mean_nonneg (fun x => mul_nonneg (hr x) (sq_nonneg _))
  have hquad : A ^ 2 ≤ B * (A + E) := by
    have hc := p.density_cauchy_schwarz r f P hr
    rw [hpair] at hc
    apply hc.trans
    apply mul_le_mul (p.density_square_le r f hr hf) _ hP hB
    have hh := (abs_le.mp herr).2
    linarith
  have hbound : A ≤ 2 * B + 2 * E := by
    by_contra hn
    have hpos : 0 < A := by linarith
    have h₁ := mul_nonneg (show 0 ≤ A - 2 * B by linarith) (show 0 ≤ A + E by linarith)
    have h₂ := mul_nonneg hpos.le (show 0 ≤ A - 2 * E by linarith)
    nlinarith [sq_pos_of_pos hpos]
  have htwo : ((2 : ℝ) ^ b) ^ 2 = (4 : ℝ) ^ b := by
    rw [← pow_mul, Nat.mul_comm b 2, pow_mul]
    norm_num
  have hEeq : E = η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
    dsimp [E, C]
    rw [mul_pow, mul_pow, htwo]
    ring
  calc
    _ ≤ 2 * B + 2 * E := hbound
    _ = _ := by rw [hEeq]; dsimp [B, h, p]; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productSection_truncatedGram_bound (T A : Finset ι) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (rho f : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x)
    {M η : ℝ} (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ rho η (2 * b + A.card)) :
    productANOVAEnergy μ D (productSectionAverage μ T A z (fun x => rho x * f x)) ≤
      2 * M * (FiniteProbabilityWeights.pi μ).mean
        (productSectionAverage μ T A z (fun x => rho x * f x)) +
      2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  have hc : ProductMarginalsClose μ (productSectionAverage μ T A z rho) η (2 * b) := by
    simpa only [Nat.add_sub_cancel] using
      ProductMarginalsClose.section μ hclose T A hAT (by omega) z hz
  have h := productTruncatedGram_bound μ (productSectionAverage μ T A z rho)
    (productSectionDensityWeight μ T A z rho f)
    (productSectionAverage_nonneg μ T A z rho hrho)
    (fun x => ⟨productSectionDensityWeight_nonneg μ T A z rho f hrho (fun y => (hf y).1) x,
      productSectionDensityWeight_le μ T A z rho f hrho hM hf x⟩) hη D hcard hc
  simpa only [productSectionDensityWeight_mul μ T A z rho f hrho hf] using h

theorem productNormalizedSection_truncatedGram_bound (T A : Finset ι) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (rho f : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x)
    {K M η : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hη : 0 ≤ η) (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ rho η (2 * b + A.card)) :
    productANOVAEnergy μ D (productNormalizedSection μ T A z K (fun x => rho x * f x)) ≤
      2 * M * (FiniteProbabilityWeights.pi μ).mean
        (productNormalizedSection μ T A z K (fun x => rho x * f x)) +
      2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  have hc : ProductMarginalsClose μ (productSectionAverage μ T A z rho) η (2 * b) := by
    simpa only [Nat.add_sub_cancel] using
      ProductMarginalsClose.section μ hclose T A hAT (by omega) z hz
  have h := productTruncatedGram_bound μ (productSectionAverage μ T A z rho)
    (productNormalizedSectionWeight μ T A z K rho f)
    (productSectionAverage_nonneg μ T A z rho hrho)
    (fun x => ⟨productNormalizedSectionWeight_nonneg μ T A z (zero_le_one.trans hK) rho f hrho
      (fun y => (hf y).1) x,
      productNormalizedSectionWeight_le μ T A z hK hM rho f hrho hf x⟩) hη D hcard hc
  simpa only [← productNormalizedSection_weighted_eq μ T A z K rho f hrho hf] using h

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem observedProductDensity_truncatedGram_bound (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (w : Ω → ℝ) {M η : ℝ} (hM : 0 ≤ M)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b)) :
    productANOVAEnergy μ D (observedProductDensity μ p F w) ≤
      2 * M * p.mean w + 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w M hM hw
  have h := productTruncatedGram_bound μ (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (by intro z; norm_num)) hf hη D hcard hclose
  rw [← he, observedProductDensity_mean μ p F hμ w base] at h
  exact h

theorem observedProductDensity_section_truncatedGram_bound
    (T A : Finset ι) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (w : Ω → ℝ) {M η : ℝ} (hM : 0 ≤ M)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b + A.card)) :
    productANOVAEnergy μ D (productSectionAverage μ T A z (observedProductDensity μ p F w)) ≤
      2 * M * (FiniteProbabilityWeights.pi μ).mean
        (productSectionAverage μ T A z (observedProductDensity μ p F w)) +
      2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w M hM hw
  rw [he]
  exact productSection_truncatedGram_bound μ T A hAT z hz
    (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (by intro x; norm_num)) hM hf hη D hcard hclose

theorem observedProductDensity_small_mass_energy (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (w : Ω → ℝ) {η τ : ℝ}
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hη : 0 ≤ η) (hmass : p.mean w ≤ τ)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ) :
    productANOVAEnergy μ D (observedProductDensity μ p F w) ≤ 3 * τ := by
  have h := observedProductDensity_truncatedGram_bound μ p F hμ base w zero_le_one hw hη D hcard hclose
  norm_num only [one_pow, mul_one] at h
  linarith

end Erdos3

end

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productSection_truncatedGram_uniform (T A : Finset ι) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (rho f : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x)
    {M η : ℝ} (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ rho η (2 * b + A.card)) :
    productANOVAEnergy μ D (productSectionAverage μ T A z (fun x => rho x * f x)) ≤
      2 * M ^ 2 * (1 + η) +
        2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  have hc := ProductMarginalsClose.section μ hclose T A hAT (by omega) z hz
  have hmean := hc ∅ (by simp) z hz
  rw [productConditionalMean_empty] at hmean
  have hmass : (FiniteProbabilityWeights.pi μ).mean
      (productSectionAverage μ T A z (fun x => rho x * f x)) ≤ M * (1 + η) := by
    calc
      _ ≤ (FiniteProbabilityWeights.pi μ).mean (fun x => M * productSectionAverage μ T A z rho x) :=
        (FiniteProbabilityWeights.pi μ).mean_mono
          (fun x => (productSectionAverage_weighted_cap μ T A z rho f hrho hf x).2)
      _ = M * (FiniteProbabilityWeights.pi μ).mean (productSectionAverage μ T A z rho) :=
        (FiniteProbabilityWeights.pi μ).mean_const_mul M _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hmean).2]) hM
  have h := productSection_truncatedGram_bound μ T A hAT z hz rho f hrho hM hf hη D hcard hclose
  nlinarith [mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)]

theorem observedProductDensity_section_norm_uniform {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)
    (T A : Finset ι) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (w : Ω → ℝ) {M η : ℝ} (hM : 0 ≤ M)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hη : 0 ≤ η)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b + A.card)) :
    Real.sqrt (productANOVAEnergy μ D (productSectionAverage μ T A z (observedProductDensity μ p F w))) ≤
      Real.sqrt (2 * M ^ 2 * (1 + η) +
        2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2) := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w M hM hw
  rw [he]
  apply Real.sqrt_le_sqrt
  exact productSection_truncatedGram_uniform μ T A hAT z hz
    (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (by intro x; norm_num)) hM hf hη D hcard hclose

end Erdos3

end

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_truncation_sqrt_le (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    |productCouplingPairing c (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
      Real.sqrt (productANOVAEnergy μ D w) * Real.sqrt (productANOVAEnergy ν D f) := by
  calc
    _ = Real.sqrt (productCouplingPairing c (productANOVATruncation μ D w)
        (productANOVATruncation ν D f) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (productANOVAEnergy μ D w * productANOVAEnergy ν D f) :=
      Real.sqrt_le_sqrt (productCouplingPairing_truncation_sq_le c D w f)
    _ = _ := Real.sqrt_mul (productANOVAEnergy_nonneg μ D w) _

theorem productCouplingPairing_truncation_small_energy (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) {τ N : ℝ}
    (hw : productANOVAEnergy μ D w ≤ 3 * τ)
    (hf : Real.sqrt (productANOVAEnergy ν D f) ≤ N) :
    |productCouplingPairing c (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
      Real.sqrt (3 * τ) * N := by
  apply (productCouplingPairing_truncation_sqrt_le c D w f).trans
  exact mul_le_mul (Real.sqrt_le_sqrt hw) hf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem observedProductDensity_small_mass_pairing {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)
    (hμ : ∀ i x, 0 < (μ i).weight x) (base : ∀ i, X i) (w : Ω → ℝ)
    {η τ N : ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hη : 0 ≤ η) (hmass : p.mean w ≤ τ)
    (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (f : (∀ i, Y i) → ℝ) (hf : Real.sqrt (productANOVAEnergy ν D f) ≤ N) :
    |productCouplingPairing c (productANOVATruncation μ D (observedProductDensity μ p F w))
      (productANOVATruncation ν D f)| ≤ Real.sqrt (3 * τ) * N :=
  productCouplingPairing_truncation_small_energy c D _ f
    (observedProductDensity_small_mass_energy μ p F hμ base w hw hη hmass D hcard hclose herr) hf

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem observedProductDensity_section_norm_le_three (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (T A : Finset ι) (hAT : A ⊆ T) (z : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : Finset (Finset ι)) {b : ℕ}
    (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b + A.card))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    Real.sqrt (productANOVAEnergy μ D
      (productSectionAverage μ T A z (observedProductDensity μ p F w))) ≤ 3 := by
  have h := observedProductDensity_section_norm_uniform μ p F T A hAT z hz w
    zero_le_one hw hη0 D hcard hclose
  simp only [one_pow, mul_one] at h
  apply h.trans
  calc
    _ ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith)
    _ = 3 := by norm_num

theorem observedProductDensity_scaled_section_norm (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) {scale cap : ℝ}
    (hscale : 0 < scale) (hcap : scale⁻¹ ≤ cap)
    (T A : Finset ι) (hAT : A ⊆ T) (z : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : Finset (Finset ι)) {b : ℕ}
    (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b + A.card))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    Real.sqrt (productANOVAEnergy μ D
      (fun y => scale⁻¹ * productSectionAverage μ T A z (observedProductDensity μ p F w) y)) ≤ 3 * cap := by
  rw [sqrt_productANOVAEnergy_smul, abs_of_nonneg (inv_nonneg.mpr hscale.le)]
  have h := observedProductDensity_section_norm_le_three μ p F w hw T A hAT z hz
    hη0 hη1 D hcard hclose herr
  calc
    _ ≤ scale⁻¹ * 3 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hscale.le)
    _ ≤ 3 * cap := by nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem observed_unit_truncation_control {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (hμ : ∀ i x, 0 < (μ i).weight x) (base : ∀ i, X i)
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (D : Finset (Finset ι))
    {b : ℕ} {eta : ℝ} (heta : 0 ≤ eta) (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) eta (2 * b)) :
    let P := productANOVATruncation μ D (observedProductDensity μ p F w)
    let cap := (D.card : ℝ) * (2 : ℝ) ^ b * (1 + eta)
    p.mean (fun z => P (F z) ^ 2) ≤ 2 + 3 * eta * cap ^ 2 ∧
    p.mean (fun z => (w z - P (F z)) ^ 2) ≤ 1 + eta * cap ^ 2 ∧
    ∀ (I : Finset ι), I.card ≤ b → (∀ S ⊆ I, S ∈ D) →
      ∀ a : (∀ i, X i) → ℝ, ProductDependsOn I a →
        |p.mean (fun z => (w z - P (F z)) * a (F z))| ≤
          eta * cap * (FiniteProbabilityWeights.pi μ).mean (fun x => |a x|) := by
  intro P cap
  let C := (2 : ℝ) ^ b * (1 + eta)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcap (S) (hS : S ∈ D) (x) (_hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
      |productANOVA μ S (observedProductDensity μ p F w) x| ≤ C := by
    have h := observedProductDensity_component_cap μ p F hμ w zero_le_one heta hw
      (ProductMarginalsClose.mono μ hclose (by omega : b ≤ 2 * b)) S (hcard S hS) x
    simpa only [mul_one] using h
  have hsquare := observed_truncation_square_error μ p F hμ w D heta hC hcard hcap hclose
  have hres := observed_truncation_residual_square μ p F hμ w D heta hC hcard hcap hclose
  have hgram := observedProductDensity_truncatedGram_bound μ p F hμ base w zero_le_one hw heta D hcard hclose
  norm_num only [one_pow, mul_one, mul_one] at hgram
  have hpow : ((2 : ℝ) ^ b) ^ 2 = (4 : ℝ) ^ b := by
    rw [← pow_mul, Nat.mul_comm b 2, pow_mul]
    norm_num
  have heq : eta * (D.card : ℝ) ^ 2 * C ^ 2 = eta * cap ^ 2 := by
    dsimp only [C, cap]
    ring
  have heqGram : 2 * eta * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + eta) ^ 2 = 2 * eta * cap ^ 2 := by
    dsimp only [cap]
    simp only [mul_pow, hpow]
    ring
  rw [heq] at hsquare hres
  rw [heqGram] at hgram
  have hwmean : p.mean w ≤ 1 := (p.mean_mono (fun z => (hw z).2)).trans_eq (p.mean_const 1)
  have hwsq : p.mean (fun z => w z ^ 2) ≤ 1 := by
    apply (p.mean_mono (g := fun _ => 1) ?_).trans_eq (p.mean_const 1)
    intro z
    have h := hw z
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have he := (abs_le.mp hsquare).2
    change p.mean (fun z => P (F z) ^ 2) ≤ _
    change p.mean (fun z => P (F z) ^ 2) - _ ≤ _ at he
    linarith
  · linarith
  · intro I hI hDI a ha
    have ht := observed_truncation_local_test_error μ p F hμ w D heta hcard hcap hclose I hI hDI a ha
    apply ht.trans_eq
    dsimp only [cap, C]
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVAWeightedLp
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_moment_comparison (rho F : (∀ i, X i) → ℝ)
    (hrho : ∀ x, 0 ≤ rho x) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (k q : ℕ) (hq : 0 < q)
    (hclose : ProductMarginalsClose μ rho eta (q * k)) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => rho x *
        productANOVATruncation μ (Finset.univ.powersetCard k) (fun y => rho y * F y) x ^ q) -
      (FiniteProbabilityWeights.pi μ).mean (fun x =>
        productANOVATruncation μ (Finset.univ.powersetCard k) (fun y => rho y * F y) x ^ q)| ≤
      eta * ((2 : ℝ) ^ k * (Fintype.card I : ℝ) ^ k * M * (1 + eta)) ^ q := by
  classical
  let D : Finset (Finset I) := Finset.univ.powersetCard k
  let C := (2 : ℝ) ^ k * (M * (1 + eta))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd (j : ↥D) : j.1.card = k := (Finset.mem_powersetCard.mp j.2).2
  have hcap : ∀ (j : ↥D) x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productANOVA μ j.1 (fun y => rho y * F y) x| ≤ C := by
    intro j x hx
    have h := productANOVA_weighted_cap μ rho F hrho hM hF j.1 (by
      intro T hT
      apply hclose T
      have ht := Finset.card_le_card hT
      rw [hd j] at ht
      nlinarith) x hx
    simpa only [hd j] using h
  have h := productFamily_moment_comparison μ rho (fun j : ↥D => j.1)
    (fun j => productANOVA μ j.1 (fun y => rho y * F y)) k q heta hC
    (fun j => (hd j).le) (fun j => productANOVA_depends μ j.1 _) hcap hclose
  simp only [Fintype.card_coe] at h
  have hsum (x : ∀ i, X i) :
      (∑ j : ↥D, productANOVA μ j.1 (fun y => rho y * F y) x) =
        productANOVATruncation μ D (fun y => rho y * F y) x :=
    Finset.sum_coe_sort D (fun S => productANOVA μ S (fun y => rho y * F y) x)
  simp_rw [hsum] at h
  have hcard : (D.card : ℝ) ≤ (Fintype.card I : ℝ) ^ k := by
    dsimp [D]
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_le_pow (Fintype.card I) k
  calc
    _ ≤ eta * (D.card : ℝ) ^ q * C ^ q := h
    _ ≤ eta * ((Fintype.card I : ℝ) ^ k) ^ q * C ^ q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard q) heta)
        (pow_nonneg hC _)
    _ = _ := by simp only [C, mul_pow]; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_moment_bound_of_sections (k q : ℕ) (base : ∀ i, X i) (x₀ : Sigma X)
    (f : (∀ i, X i) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsection : ∀ t z, finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k t
      (productANOVATensor μ k base f) z ≤ B) :
    |(FiniteProbabilityWeights.pi μ).mean
      (fun x => (∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ^ q)| ≤
        ((q * k) ^ (q * k) : ℕ) * B ^ q := by
  apply (productANOVATensor_abs_moment_le μ k q base f).trans
  have h := productTensor_grouped_bound μ base x₀ (productANOVATensorChoices k q)
    (fun a ha j => (((mem_productANOVATensorChoices k q a).mp ha).1 j).injective)
    (fun a ha s => by
      have hn := ((mem_productANOVATensorChoices k q a).mp ha).2 (a s)
      have hp : 0 < (Finset.univ.filter (fun j => ∃ l, a (j, l) = a s)).card :=
        Finset.card_pos.mpr ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s.2, rfl⟩⟩⟩
      omega)
    (fun _ => productANOVATensor μ k base f) (fun _ => B) (fun _ => hB) (fun _ => hsection)
  simpa only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] using h

theorem productANOVA_lp_bound_of_sections (k q : ℕ) (hq : 0 < q) (heven : Even q)
    (base : ∀ i, X i) (x₀ : Sigma X) (f : (∀ i, X i) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsection : ∀ t z, finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k t
      (productANOVATensor μ k base f) z ≤ B) :
    finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight (q : ℝ)
      (fun x => ∑ S ∈ Finset.univ.powersetCard k, productANOVA μ S f x) ≤
        ((q * k : ℕ) : ℝ) ^ k * B := by
  apply (FiniteProbabilityWeights.pi μ).even_moment_lp_le q hq heven _ _
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hB)
  apply (productANOVA_moment_bound_of_sections μ k q base x₀ f B hB hsection).trans_eq
  rw [Nat.cast_pow, mul_pow (((q * k : ℕ) : ℝ) ^ k) B q, ← pow_mul, Nat.mul_comm k q]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_weighted_lp_of_sections (rho F : (∀ i, X i) → ℝ)
    (hrho : ∀ x, 0 ≤ rho x) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (k q : ℕ) (hq : 0 < q) (heven : Even q)
    (base : ∀ i, X i) (x₀ : Sigma X) (C : ℝ) (hC : 0 ≤ C)
    (hclose : ProductMarginalsClose μ rho eta (q * k))
    (herr : eta * ((2 : ℝ) ^ k * (Fintype.card I : ℝ) ^ k * M * (1 + eta)) ^ q ≤ 1)
    (hsection : ∀ t z, finiteSectionL2Norm (fun _ => coordinateUnionWeight μ) k t
      (productANOVATensor μ k base (fun x => rho x * F x)) z ≤ C) :
    finiteWeightedLp (fun x => (FiniteProbabilityWeights.pi μ).weight x * rho x) (q : ℝ)
      (productANOVATruncation μ (Finset.univ.powersetCard k) (fun x => rho x * F x)) ≤
        ((q * k : ℕ) : ℝ) ^ k * C + 1 := by
  let P := productANOVATruncation μ (Finset.univ.powersetCard k) (fun x => rho x * F x)
  have hm : |∑ x, (FiniteProbabilityWeights.pi μ).weight x * P x ^ q| ≤
      (((q * k : ℕ) : ℝ) ^ k * C) ^ q := by
    apply (productANOVA_moment_bound_of_sections μ k q base x₀ _ C hC hsection).trans_eq
    rw [Nat.cast_pow, mul_pow (((q * k : ℕ) : ℝ) ^ k) C q, ← pow_mul, Nat.mul_comm k q]
  have hc := (productANOVA_moment_comparison μ rho F hrho hM heta hF k q hq hclose).trans herr
  apply finiteWeightedLp_transfer_even _ (FiniteProbabilityWeights.pi μ).weight
    (fun x => mul_nonneg ((FiniteProbabilityWeights.pi μ).nonneg x) (hrho x))
    q hq heven P _ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC) hm
  simpa only [FiniteProbabilityWeights.mean, mul_assoc] using hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteMarginalProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteWeightDensity_mean_le {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    p.mean (finiteWeightDensity p w) ≤ ∑ x, w x := by
  unfold FiniteProbabilityWeights.mean
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p.weight x = 0
  · simpa only [hx, zero_mul] using hw x
  · apply le_of_eq
    unfold finiteWeightDensity
    field_simp

theorem zeroLevelGram_bound {s M η : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hcap : s ≤ M * (1 + η)) :
    s ^ 2 ≤ 2 * M * s + 2 * η * M ^ 2 * (1 + η) ^ 2 := by
  by_cases he : η ≤ 1
  · have h2 : s ≤ 2 * M := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 hs
    have herr : 0 ≤ 2 * η * M ^ 2 * (1 + η) ^ 2 := by positivity
    nlinarith
  · have hsq := pow_le_pow_left₀ hs hcap 2
    have hfactor : 1 ≤ 2 * η := by linarith
    have hscaled := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (M * (1 + η)))
    nlinarith [mul_nonneg hM hs]

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem finiteLaw_zero_projection (w f : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η)
    (hclose : ∀ x,
      |productFiberMass w ∅ x - productFiberMass (FiniteProbabilityWeights.pi μ).weight ∅ x| ≤
        η * productFiberMass (FiniteProbabilityWeights.pi μ).weight ∅ x) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I 0)
      (finiteWeightDensity (FiniteProbabilityWeights.pi μ) (fun x => w x * f x)) ≤
        2 * M * (∑ x, w x * f x) + 2 * η * M ^ 2 * (1 + η) ^ 2 := by
  let p := FiniteProbabilityWeights.pi μ
  let s := ∑ x, w x * f x
  have hs : 0 ≤ s := Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (hf x).1)
  have hM : 0 ≤ M := (p.mean_nonneg (fun x => (hf x).1)).trans
    ((p.mean_mono (fun x => (hf x).2)).trans_eq (p.mean_const M))
  obtain ⟨x₀, _hx₀⟩ : ∃ x, 0 < p.weight x := by
    by_contra hn
    push Not at hn
    have hsum : (∑ x, p.weight x) ≤ 0 := Finset.sum_nonpos (fun x _ => hn x)
    rw [p.total] at hsum
    norm_num at hsum
  have hmass := hclose x₀
  simp only [productFiberMass_empty, (FiniteProbabilityWeights.pi μ).total, mul_one] at hmass
  have hW : (∑ x, w x) ≤ 1 + η := by
    have hh := (abs_le.mp hmass).2
    linarith
  have hcap : s ≤ M * (1 + η) := by
    calc
      _ ≤ ∑ x, w x * M := Finset.sum_le_sum
        (fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (hw x))
      _ = (∑ x, w x) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + η) * M := mul_le_mul_of_nonneg_right hW hM
      _ = _ := mul_comm _ _
  have hnonneg : 0 ≤ p.mean (finiteWeightDensity p (fun x => w x * f x)) :=
    p.mean_nonneg (finiteWeightDensity_nonneg p _ (fun x => mul_nonneg (hw x) (hf x).1))
  have hmean := finiteWeightDensity_mean_le p (fun x => w x * f x)
    (fun x => mul_nonneg (hw x) (hf x).1)
  rw [productANOVAEnergy_zero]
  exact (pow_le_pow_left₀ hnonneg hmean 2).trans (zeroLevelGram_bound hs hM hη hcap)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem approxProduct_projection_bound (r f : (∀ i, X i) → ℝ)
    (hr : ∀ x, 0 ≤ r x) {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η)
    (b : ℕ)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
        |productConditionalMean μ S r x - 1| ≤ η) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I b) (fun x => r x * f x) ≤
      2 * M * (FiniteProbabilityWeights.pi μ).mean (fun x => r x * f x) +
        2 * η * ((∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  have h := productTruncatedGram_bound μ r f hr hf hη (lowDegreeCoordinateSets I b)
    (fun S hS => (mem_lowDegreeCoordinateSets I b S).mp hS) hclose
  rwa [lowDegreeCoordinateSets_card] at h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem finiteLaw_projection_positive (w f : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η) (b : ℕ) (hb : 0 < b)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      |productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x| ≤
        η * productFiberMass (FiniteProbabilityWeights.pi μ).weight S x) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I b)
      (finiteWeightDensity (FiniteProbabilityWeights.pi μ) (fun x => w x * f x)) ≤
        2 * M * (∑ x, w x * f x) +
          2 * η * ((∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j : ℕ) : ℝ) ^ 2 *
            (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  let p := FiniteProbabilityWeights.pi μ
  let r := finiteWeightDensity p w
  have hs : ∀ x, p.weight x = 0 → w x = 0 :=
    productLaw_supported_of_singleton_marginals μ w hw
      (fun i => hclose {i} (by simp only [Finset.card_singleton]; omega))
  have hr : ∀ x, p.weight x * r x = w x := finiteWeightDensity_mul p w hs
  have hsf : ∀ x, p.weight x = 0 → w x * f x = 0 := by
    intro x hx
    rw [hs x hx, zero_mul]
  have he : ∀ x, p.weight x * finiteWeightDensity p (fun y => w y * f y) x =
      p.weight x * (r x * f x) := by
    intro x
    rw [finiteWeightDensity_mul p _ hsf, ← mul_assoc, hr]
  rw [productANOVAEnergy_of_weighted_eq μ _ _ he]
  have h := approxProduct_projection_bound μ r f (finiteWeightDensity_nonneg p w hw) hf hη b
    (fun S hS => productConditionalMean_close_of_marginal μ S r w hr (hclose S hS))
  have hmean : (FiniteProbabilityWeights.pi μ).mean (fun x => r x * f x) = ∑ x, w x * f x :=
    mean_finiteWeightDensity p w f hs
  rw [hmean] at h
  exact h

theorem finiteLaw_projection_bound (w f : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η) (b : ℕ)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      |productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x| ≤
        η * productFiberMass (FiniteProbabilityWeights.pi μ).weight S x) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I b)
      (finiteWeightDensity (FiniteProbabilityWeights.pi μ) (fun x => w x * f x)) ≤
        2 * M * (∑ x, w x * f x) +
          2 * η * ((∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j : ℕ) : ℝ) ^ 2 *
            (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst b
    simpa using finiteLaw_zero_projection μ w f hw hf hη (hclose ∅ (by simp))
  · exact finiteLaw_projection_positive μ w f hw hf hη b hb hclose

theorem finiteLaw_projection_of_density (w f h : (∀ i, X i) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η) (b : ℕ)
    (hdensity : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * h x = w x * f x)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      |productFiberMass w S x - productFiberMass (FiniteProbabilityWeights.pi μ).weight S x| ≤
        η * productFiberMass (FiniteProbabilityWeights.pi μ).weight S x) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I b) h ≤
      2 * M * (∑ x, w x * f x) +
        2 * η * ((∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  let p := FiniteProbabilityWeights.pi μ
  have hs : ∀ x, p.weight x = 0 → w x * f x = 0 := by
    intro x hx
    have h := hdensity x
    rw [hx, zero_mul] at h
    exact h.symm
  have he : ∀ x, p.weight x * h x = p.weight x * finiteWeightDensity p (fun y => w y * f y) x := by
    intro x
    calc
      _ = w x * f x := hdensity x
      _ = _ := (finiteWeightDensity_mul p _ hs x).symm
  rw [productANOVAEnergy_of_weighted_eq μ _ _ he]
  exact finiteLaw_projection_bound μ w f hw hf hη b hclose

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem marginal_mass_error_of_density {a b η : ℝ} (hb : 0 ≤ b)
    (hzero : b = 0 → a = 0) (hclose : 0 < b → |a / b - 1| ≤ η) :
    |a - b| ≤ η * b := by
  by_cases hz : b = 0
  · rw [hz, hzero hz]
    simp
  · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    have h := hclose hp
    have he : a / b - 1 = (a - b) / b := by field_simp
    rw [he, abs_div, abs_of_pos hp] at h
    exact (div_le_iff₀ hp).mp h

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem finiteProbability_truncated_projection
    (ν : FiniteProbabilityWeights (∀ i, X i)) (f h : (∀ i, X i) → ℝ)
    {M η : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hη : 0 ≤ η) (b : ℕ)
    (hdensity : ∀ x, (FiniteProbabilityWeights.pi μ).weight x * h x = ν.weight x * f x)
    (hzero : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      productFiberMass (FiniteProbabilityWeights.pi μ).weight S x = 0 →
        productFiberMass ν.weight S x = 0)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      0 < productFiberMass (FiniteProbabilityWeights.pi μ).weight S x →
        |productFiberMass ν.weight S x /
          productFiberMass (FiniteProbabilityWeights.pi μ).weight S x - 1| ≤ η) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I b) h ≤
      2 * M * ν.mean f +
        2 * η * ((∑ j ∈ Finset.range (b + 1), (Fintype.card I).choose j : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ b * M ^ 2 * (1 + η) ^ 2 := by
  have h := finiteLaw_projection_of_density μ ν.weight f h ν.nonneg hf hη b hdensity
    (fun S hS x => marginal_mass_error_of_density
      (productFiberMass_nonneg _ (FiniteProbabilityWeights.pi μ).nonneg S x)
      (hzero S hS x) (hclose S hS x))
  simpa only [FiniteProbabilityWeights.mean] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedCoefficientBounds
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

theorem continuousPolynomialDensity_coefficient_bound {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0) (j : J) :
    |a j| * monomialScale T (e j) ≤ 3 * R / 4 := by
  have hb := scaledCoefficientDensity_coefficient_bound e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ) ha j
  exact hb.trans (allocatedProfile_term_bound P j₀ hj₀ hR hσ hσ1 j)

theorem continuousPolynomialDensity_coefficient_le_radius {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0) (j : J) :
    |a j| * monomialScale T (e j) ≤ R :=
  (continuousPolynomialDensity_coefficient_bound e T hT P j₀ hj₀ hR hσ hσ1 ha j).trans
    (by linarith)

theorem continuousPolynomialDensity_ae_coefficient_le_radius {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∀ᵐ a ∂realDensityMeasure volume (continuousPolynomialDensity e T P j₀ R σ),
      ∀ j, |a j| * monomialScale T (e j) ≤ R :=
  realDensityMeasure_ae_of_support volume _ (scaledCoefficientDensity_measurable e T _ _) _
    (fun _ ha => continuousPolynomialDensity_coefficient_le_radius e T hT P j₀ hj₀ hR hσ hσ1 ha)

theorem allocatedIntegerCoefficient_le_radius {J V : Type*} [Fintype J]
    (P : Finset J) (j₀ : J) (h K L s : ℕ) (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
    (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
    (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
    (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hgap : L ^ h < K → (principalSamplingGapRatio (principalProfileSize R P.card) * L) ^ h ≤ K)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)
    (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) =
      (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ) ^ h)
    (j : J) {k : ℤ}
    (hk : k ∈ (allocatedIntegerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
      R σ hR hσ hgap hεL j).support) :
    |(k : ℝ) / K| * monomialScale T (e j) ≤ R :=
  (allocatedIntegerCoefficient_bound P j₀ h K L s hh hK hL T hT hTL e he R σ hR hσ hσ1
    hgap hεL hj₀ he₀ hprincipal j hk).trans (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProductEmbeddingConditional
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : I → Type*} [∀ i, Fintype (X i)]

omit [Fintype I] [Fintype J] [∀ i, Fintype (X i)] in
theorem productCoordinateMix_embedding (e : J ↪ I) (S : Finset J) (x y : ∀ i, X i) :
    (fun j => productCoordinateMix (S.map e) x y (e j)) =
      productCoordinateMix S (fun j => x (e j)) (fun j => y (e j)) := by
  funext j
  by_cases hj : j ∈ S <;> simp [productCoordinateMix, hj]

theorem productConditionalMean_embedding (μ : ∀ i, FiniteProbabilityWeights (X i))
    (e : J ↪ I) (base : ∀ i, X i) (S : Finset J)
    (f : (∀ j, X (e j)) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ (S.map e) (fun y => f (fun j => y (e j))) x =
      productConditionalMean (fun j => μ (e j)) S f (fun j => x (e j)) := by
  simp only [productConditionalMean, productCoordinateMix_embedding]
  exact productMean_pullback μ e e.injective base
    (fun y => f (productCoordinateMix S (fun j => x (e j)) y))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductEmbeddingANOVA
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (e : J ↪ I) (base : ∀ i, X i)

include base

theorem productANOVA_embedding (S : Finset J) (f : (∀ j, X (e j)) → ℝ) (x : ∀ i, X i) :
    productANOVA μ (S.map e) (fun y => f (fun j => y (e j))) x =
      productANOVA (fun j => μ (e j)) S f (fun j => x (e j)) := by
  have happ (U : Finset J) : (Finset.mapEmbedding e).toEmbedding U = U.map e := rfl
  have hp : (S.map e).powerset = S.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    simp only [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    funext U
    exact (Finset.map_eq_image e U).symm
  unfold productANOVA
  rw [hp, Finset.sum_map]
  simp only [happ, Finset.card_map,
    ← Finset.map_sdiff, productConditionalMean_embedding μ e base]

theorem productANOVATruncation_embedding (D : Finset (Finset J)) (f : (∀ j, X (e j)) → ℝ)
    (x : ∀ i, X i) :
    productANOVATruncation μ (D.map (Finset.mapEmbedding e).toEmbedding) (fun y => f (fun j => y (e j))) x =
      productANOVATruncation (fun j => μ (e j)) D f (fun j => x (e j)) := by
  have happ (U : Finset J) : (Finset.mapEmbedding e).toEmbedding U = U.map e := rfl
  unfold productANOVATruncation
  rw [Finset.sum_map]
  simp only [happ, productANOVA_embedding μ e base]

theorem productANOVAEnergy_embedding (D : Finset (Finset J)) (f : (∀ j, X (e j)) → ℝ) :
    productANOVAEnergy μ (D.map (Finset.mapEmbedding e).toEmbedding) (fun y => f (fun j => y (e j))) =
      productANOVAEnergy (fun j => μ (e j)) D f := by
  have happ (U : Finset J) : (Finset.mapEmbedding e).toEmbedding U = U.map e := rfl
  unfold productANOVAEnergy
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro S _
  simp only [happ, productANOVA_embedding μ e base]
  exact productMean_pullback μ e e.injective base (fun y => productANOVA (fun j => μ (e j)) S f y ^ 2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScaledConditionedComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem productANOVA_sum (μ : ∀ i, FiniteProbabilityWeights (X i))
    {α : Type*} (s : Finset α) (f : α → (∀ i, X i) → ℝ) (S : Finset ι) (x : ∀ i, X i) :
    productANOVA μ S (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, productANOVA μ S (f a) x := by
  simp only [productANOVA, productConditionalMean, FiniteProbabilityWeights.mean_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem productANOVATruncation_sum (μ : ∀ i, FiniteProbabilityWeights (X i))
    {α : Type*} (s : Finset α) (f : α → (∀ i, X i) → ℝ) (D : Finset (Finset ι)) (x : ∀ i, X i) :
    productANOVATruncation μ D (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, productANOVATruncation μ D (f a) x := by
  simp only [productANOVATruncation, productANOVA_sum]
  rw [Finset.sum_comm]

theorem productANOVATruncation_smul (μ : ∀ i, FiniteProbabilityWeights (X i))
    (D : Finset (Finset ι)) (a : ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVATruncation μ D (fun y => a * f y) x = a * productANOVATruncation μ D f x := by
  simp only [productANOVATruncation, productANOVA_smul, Finset.mul_sum]

variable {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_smul (a b : ℝ) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (fun x => a * w x) (fun y => b * f y) = a * b * productCouplingPairing c w f := by
  unfold productCouplingPairing
  rw [← FiniteProbabilityWeights.mean_const_mul]
  congr 1
  funext z
  ring

theorem productCouplingPairing_truncation_smul (D : Finset (Finset ι)) (a b : ℝ)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c (productANOVATruncation μ D (fun x => a * w x))
      (productANOVATruncation ν D (fun y => b * f y)) =
      a * b * productCouplingPairing c (productANOVATruncation μ D w) (productANOVATruncation ν D f) := by
  simp only [show productANOVATruncation μ D (fun x => a * w x) =
      (fun x => a * productANOVATruncation μ D w x) from funext (productANOVATruncation_smul μ D a w),
    show productANOVATruncation ν D (fun y => b * f y) =
      (fun y => b * productANOVATruncation ν D f y) from funext (productANOVATruncation_smul ν D b f),
    productCouplingPairing_smul]

end Erdos3

end

section

namespace Erdos3

theorem normalized_pairing_error_scale {P u v q m s E : ℝ} (hm : 0 < m) (hs : 0 < s)
    (h : |m⁻¹ * s⁻¹ * P - q * ((m⁻¹ * u) * (s⁻¹ * v))| ≤ E) :
    |P - q * (u * v)| ≤ m * s * E := by
  calc
    _ = |(m * s) * (m⁻¹ * s⁻¹ * P - q * ((m⁻¹ * u) * (s⁻¹ * v)))| := by
      congr 1
      field_simp
    _ = m * s * |m⁻¹ * s⁻¹ * P - q * ((m⁻¹ * u) * (s⁻¹ * v))| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hm.le hs.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg hm.le hs.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

noncomputable def productAtomTruncatedPairing (D : Finset (Finset ι)) (I : Finset ι)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) : ℝ :=
  productCouplingPairing c (productANOVATruncation μ D (fun z => productFiberIndicator I x z * w z))
    (productANOVATruncation ν D (fun z => productFiberIndicator I y z * f z))

theorem productAtomTruncatedPairing_smul (D : Finset (Finset ι)) (I : Finset ι)
    (x : ∀ i, X i) (y : ∀ i, Y i) (a b : ℝ) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productAtomTruncatedPairing c D I x y (fun z => a * w z) (fun z => b * f z) =
      a * b * productAtomTruncatedPairing c D I x y w f := by
  have hw : (fun z => productFiberIndicator I x z * (a * w z)) =
      (fun z => a * (productFiberIndicator I x z * w z)) := by funext z; ring
  have hf : (fun z => productFiberIndicator I y z * (b * f z)) =
      (fun z => b * (productFiberIndicator I y z * f z)) := by funext z; ring
  unfold productAtomTruncatedPairing
  rw [hw, hf, productCouplingPairing_truncation_smul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem productANOVA_add (μ : ∀ i, FiniteProbabilityWeights (X i)) (S : Finset ι)
    (f g : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ S (fun y => f y + g y) x = productANOVA μ S f x + productANOVA μ S g x := by
  simp only [productANOVA, productConditionalMean, FiniteProbabilityWeights.mean_add,
    mul_add, Finset.sum_add_distrib]

theorem productANOVATruncation_add (μ : ∀ i, FiniteProbabilityWeights (X i)) (D : Finset (Finset ι))
    (f g : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVATruncation μ D (fun y => f y + g y) x =
      productANOVATruncation μ D f x + productANOVATruncation μ D g x := by
  simp only [productANOVATruncation, productANOVA_add, Finset.sum_add_distrib]

variable {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

noncomputable def productTruncatedPairing (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) : ℝ :=
  productCouplingPairing c (productANOVATruncation μ D w) (productANOVATruncation ν D f)

theorem productTruncatedPairing_add_left (D : Finset (Finset ι))
    (u w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D (fun x => u x + w x) f =
      productTruncatedPairing c D u f + productTruncatedPairing c D w f := by
  simp only [productTruncatedPairing, productCouplingPairing, productANOVATruncation_add,
    add_mul, FiniteProbabilityWeights.mean_add]

theorem productTruncatedPairing_add_right (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w (fun x => f x + g x) =
      productTruncatedPairing c D w f + productTruncatedPairing c D w g := by
  simp only [productTruncatedPairing, productCouplingPairing, productANOVATruncation_add,
    mul_add, FiniteProbabilityWeights.mean_add]

theorem productTruncatedPairing_smul (D : Finset (Finset ι)) (a b : ℝ)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D (fun x => a * w x) (fun y => b * f y) =
      a * b * productTruncatedPairing c D w f := productCouplingPairing_truncation_smul c D a b w f

theorem productTruncatedPairing_sub_smul_right (D : Finset (Finset ι)) (a : ℝ)
    (w : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w (fun y => f y - a * g y) =
      productTruncatedPairing c D w f - a * productTruncatedPairing c D w g := by
  have he : (fun y => f y - a * g y) = (fun y => f y + (-a) * g y) := by funext y; ring
  have hs := productTruncatedPairing_smul c D 1 (-a) w g
  simp only [one_mul] at hs
  rw [he, productTruncatedPairing_add_right, hs]
  ring

theorem productTruncatedPairing_sum_right {α : Type*} (s : Finset α) (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f : α → (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D w (fun y => ∑ a ∈ s, f a y) =
      ∑ a ∈ s, productTruncatedPairing c D w (f a) := by
  simp only [productTruncatedPairing, productCouplingPairing, productANOVATruncation_sum,
    Finset.mul_sum, FiniteProbabilityWeights.mean_sum]

theorem productAtomTruncatedPairing_sub_smul_right (D : Finset (Finset ι)) (I : Finset ι)
    (x : ∀ i, X i) (y : ∀ i, Y i) (a : ℝ) (w : (∀ i, X i) → ℝ) (f g : (∀ i, Y i) → ℝ) :
    productAtomTruncatedPairing c D I x y w (fun z => f z - a * g z) =
      productAtomTruncatedPairing c D I x y w f - a * productAtomTruncatedPairing c D I x y w g := by
  have he : (fun z => productFiberIndicator I y z * (f z - a * g z)) =
      (fun z => productFiberIndicator I y z * f z - a * (productFiberIndicator I y z * g z)) := by
    funext z
    ring
  change productTruncatedPairing c D (fun z => productFiberIndicator I x z * w z) _ = _
  rw [he, productTruncatedPairing_sub_smul_right]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productTruncatedPairing_atom_sum_right (D : Finset (Finset ι)) (I : Finset ι)
    (x : ∀ i, X i) (baseY : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    (∑ a : ∀ i : I, Y i, productAtomTruncatedPairing c D I x (productSubtypePoint I a baseY) w f) =
      productTruncatedPairing c D (fun z => productFiberIndicator I x z * w z) f := by
  change (∑ a : ∀ i : I, Y i, productTruncatedPairing c D
    (fun z => productFiberIndicator I x z * w z)
    (fun z => productFiberIndicator I (productSubtypePoint I a baseY) z * f z)) = _
  rw [← productTruncatedPairing_sum_right]
  congr 1
  funext z
  exact productFiberIndicator_partition I baseY f z

variable {Ω : Type*} [Fintype Ω] [∀ i, DecidableEq (X i)]

omit c in
theorem ProductCylinder.indicator_density_cut (d : ProductCylinder X)
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) :
    (fun z => productFiberIndicator d.1 (d.assignment base) z * observedProductDensity μ p F (d.cut F w) z) =
      observedProductDensity μ p F (d.cut F w) := by
  funext z
  by_cases hz : d.Contains z
  · have hi := (d.contains_iff base z).mp hz
    have he : productFiberIndicator d.1 (d.assignment base) z = 1 := by
      unfold productFiberIndicator
      exact ite_eq_left hi
    rw [he, one_mul]
  · simp only [d.density_cut, ite_eq_right hz, mul_zero]

theorem ProductCylinder.truncated_pairing_atoms (d : ProductCylinder X)
    (D : Finset (Finset ι)) (base : ∀ i, X i) (baseY : ∀ i, Y i)
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D (observedProductDensity μ p F (d.cut F w)) f =
      ∑ a : ∀ i : d.1, Y i, productAtomTruncatedPairing c D d.1 (d.assignment base)
        (productSubtypePoint d.1 a baseY) (observedProductDensity μ p F (d.cut F w)) f := by
  rw [productTruncatedPairing_atom_sum_right, d.indicator_density_cut μ base p F w]

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem observedProductDensity_residual_difference
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)
    (hμ : ∀ i x, 0 < (μ i).weight x) (base : ∀ i, X i) (v : Ω → ℝ)
    {η τ H G a : ℝ} (ha : 0 ≤ a) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (hη : 0 ≤ η)
    (hmass : p.mean v ≤ τ) (D : Finset (Finset ι)) {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (h g : (∀ i, Y i) → ℝ)
    (hh : Real.sqrt (productANOVAEnergy ν D h) ≤ H)
    (hg : Real.sqrt (productANOVAEnergy ν D g) ≤ G) :
    |productTruncatedPairing c D (observedProductDensity μ p F v) (fun y => h y - a * g y)| ≤
      Real.sqrt (3 * τ) * (H + a * G) := by
  have hH := observedProductDensity_small_mass_pairing c p F hμ base v hv hη hmass D hcard hclose herr h hh
  have hG := observedProductDensity_small_mass_pairing c p F hμ base v hv hη hmass D hcard hclose herr g hg
  rw [productTruncatedPairing_sub_smul_right, sub_eq_add_neg]
  calc
    _ ≤ |productTruncatedPairing c D (observedProductDensity μ p F v) h| +
        |-(a * productTruncatedPairing c D (observedProductDensity μ p F v) g)| := abs_add_le _ _
    _ = |productTruncatedPairing c D (observedProductDensity μ p F v) h| +
        a * |productTruncatedPairing c D (observedProductDensity μ p F v) g| := by
      rw [abs_neg, abs_mul, abs_of_nonneg ha]
    _ ≤ Real.sqrt (3 * τ) * H + a * (Real.sqrt (3 * τ) * G) :=
      add_le_add hH (mul_le_mul_of_nonneg_left hG ha)
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem CylinderRemovalChain.retained_pairing_sum_le
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (D : Finset (Finset ι)) (baseY : ∀ i, Y i)
    (hw : ∀ z, w z ≤ 1) (hv : ∀ z, 0 ≤ v z) {C : ℝ} (hC : 0 ≤ C)
    (E : (d : ProductCylinder X) → (Ω → ℝ) → (∀ i : d.1, Y i) → ℝ)
    (f : (∀ i, Y i) → ℝ)
    (hret : ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), ∀ a : ∀ i : cf.1.1, Y i,
      productAtomTruncatedPairing c D cf.1.1 (cf.1.assignment base)
        (productSubtypePoint cf.1.1 a baseY) (observedProductDensity μ p F cf.2) f ≤
      C * (productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 a baseY) *
        cf.1.mass μ base (observedProductDensity μ p F cf.2)) + E cf.1 cf.2 a) :
    ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => ∑ a : ∀ i : cf.1.1, Y i, productAtomTruncatedPairing c D cf.1.1 (cf.1.assignment base)
        (productSubtypePoint cf.1.1 a baseY) (observedProductDensity μ p F cf.2) f)).sum ≤
      C + ((cs.zip (removedCylinderWeights F w cs)).map
        (fun cf => ∑ a : ∀ i : cf.1.1, Y i, E cf.1 cf.2 a)).sum := by
  apply list_weighted_error_sum_le _ _
    (fun cf => ∑ a : ∀ i : cf.1.1, Y i,
      productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 a baseY) *
        cf.1.mass μ base (observedProductDensity μ p F cf.2)) _ hC
  · exact CylinderRemovalChain.joint_mass_sum_le_one c hchain hμ baseY hw hv
  · intro cf hcf
    have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (∀ i : cf.1.1, Y i))) => hret cf hcf a)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X Y : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
    (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i)) (e : J ↪ I)
    (baseX : ∀ i, X i) (baseY : ∀ i, Y i)

include baseX baseY

theorem productCouplingPairing_embedding (f : (∀ j, X (e j)) → ℝ) (g : (∀ j, Y (e j)) → ℝ) :
    productCouplingPairing c (fun x => f (fun j => x (e j))) (fun y => g (fun j => y (e j))) =
      productCouplingPairing (fun j => c (e j)) f g := by
  exact productMean_pullback (fun i => (c i).law) e e.injective (fun i => (baseX i, baseY i))
    (fun z => f (fun j => (z j).1) * g (fun j => (z j).2))

theorem productTruncatedPairing_embedding (D : Finset (Finset J))
    (f : (∀ j, X (e j)) → ℝ) (g : (∀ j, Y (e j)) → ℝ) :
    productTruncatedPairing c (D.map (Finset.mapEmbedding e).toEmbedding)
      (fun x => f (fun j => x (e j))) (fun y => g (fun j => y (e j))) =
      productTruncatedPairing (fun j => c (e j)) D f g := by
  have hleft : productANOVATruncation μ (D.map (Finset.mapEmbedding e).toEmbedding)
      (fun x => f (fun j => x (e j))) =
      (fun x => productANOVATruncation (fun j => μ (e j)) D f (fun j => x (e j))) :=
    funext (productANOVATruncation_embedding μ e baseX D f)
  have hright : productANOVATruncation ν (D.map (Finset.mapEmbedding e).toEmbedding)
      (fun y => g (fun j => y (e j))) =
      (fun y => productANOVATruncation (fun j => ν (e j)) D g (fun j => y (e j))) :=
    funext (productANOVATruncation_embedding ν e baseY D g)
  unfold productTruncatedPairing
  rw [hleft, hright]
  exact productCouplingPairing_embedding c e baseX baseY _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem CylinderRemovalChain.truncated_pairing_decomposition
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (D : Finset (Finset ι)) (baseY : ∀ i, Y i) (f : (∀ i, Y i) → ℝ) :
    productTruncatedPairing c D (observedProductDensity μ p F w) f =
      ((cs.zip (removedCylinderWeights F w cs)).map
        (fun cf => ∑ a : ∀ i : cf.1.1, Y i,
          productAtomTruncatedPairing c D cf.1.1 (cf.1.assignment base)
            (productSubtypePoint cf.1.1 a baseY) (observedProductDensity μ p F cf.2) f)).sum +
      productTruncatedPairing c D (observedProductDensity μ p F v) f := by
  induction hchain with
  | nil => simp only [removedCylinderWeights, List.zip_nil_left, List.map_nil, List.sum_nil, zero_add]
  | @cons w v cs d hsize hmass hbounded rest ih =>
    have he : observedProductDensity μ p F w =
        (fun z => observedProductDensity μ p F (d.cut F w) z + observedProductDensity μ p F (d.erase F w) z) := by
      funext z
      have h := observedProductDensity_add μ p F (d.cut F w) (d.erase F w) z
      rw [show (fun z => d.cut F w z + d.erase F w z) = w from funext (d.cut_add_erase F w)] at h
      exact h
    rw [he, productTruncatedPairing_add_left, d.truncated_pairing_atoms c D base baseY p F w f, ih]
    simp only [removedCylinderWeights, List.zip_cons_cons, List.map_cons, List.sum_cons, add_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem CylinderRemovalChain.total_pairing_le
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (D : Finset (Finset ι)) (baseY : ∀ i, Y i)
    (hw : ∀ z, w z ≤ 1) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (hmass : p.mean v ≤ τ)
    {η C H G a : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (ha : 0 ≤ a)
    {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (h g : (∀ i, Y i) → ℝ)
    (hh : Real.sqrt (productANOVAEnergy ν D h) ≤ H)
    (hg : Real.sqrt (productANOVAEnergy ν D g) ≤ G)
    (E : (d : ProductCylinder X) → (Ω → ℝ) → (∀ i : d.1, Y i) → ℝ)
    (hret : ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), ∀ z : ∀ i : cf.1.1, Y i,
      productAtomTruncatedPairing c D cf.1.1 (cf.1.assignment base)
        (productSubtypePoint cf.1.1 z baseY) (observedProductDensity μ p F cf.2) (fun y => h y - a * g y) ≤
      C * (productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 z baseY) *
        cf.1.mass μ base (observedProductDensity μ p F cf.2)) + E cf.1 cf.2 z) :
    productTruncatedPairing c D (observedProductDensity μ p F w) (fun y => h y - a * g y) ≤
      C + ((cs.zip (removedCylinderWeights F w cs)).map
        (fun cf => ∑ z : ∀ i : cf.1.1, Y i, E cf.1 cf.2 z)).sum +
      Real.sqrt (3 * τ) * (H + a * G) := by
  have hretained := CylinderRemovalChain.retained_pairing_sum_le c hchain hμ D baseY hw
    (fun z => (hv z).1) hC E (fun y => h y - a * g y) hret
  have hresidual := observedProductDensity_residual_difference c p F hμ base v ha hv hη hmass
    D hcard hclose herr h g hh hg
  rw [CylinderRemovalChain.truncated_pairing_decomposition c hchain D baseY]
  exact add_le_add hretained ((le_abs_self _).trans hresidual)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem CylinderRemovalChain.total_pairing_with_shell_budget
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (D : Finset (Finset ι)) (baseY : ∀ i, Y i)
    (hw : ∀ z, w z ≤ 1) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (hmass : p.mean v ≤ τ)
    {η C H G a κ ε P : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hε : 0 < ε)
    {b : ℕ} (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (h g : (∀ i, Y i) → ℝ)
    (hh : Real.sqrt (productANOVAEnergy ν D h) ≤ H)
    (hg : Real.sqrt (productANOVAEnergy ν D g) ≤ G)
    (B : (d : ProductCylinder X) → (Ω → ℝ) → (∀ i : d.1, Y i) → ℝ)
    (hB : ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), ∀ z, 0 ≤ B cf.1 cf.2 z)
    (hbudget : ((cs.zip (removedCylinderWeights F w cs)).map
      (fun cf => ∑ z : ∀ i : cf.1.1, Y i, B cf.1 cf.2 z)).sum ≤ Real.exp P)
    (hb : j + CyclicCrootSisask.spectralIterations ε P ≤ b)
    (hret : ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), ∀ z : ∀ i : cf.1.1, Y i,
      productAtomTruncatedPairing c D cf.1.1 (cf.1.assignment base)
        (productSubtypePoint cf.1.1 z baseY) (observedProductDensity μ p F cf.2) (fun y => h y - a * g y) ≤
      C * (productCouplingAtomMass c cf.1.1 (cf.1.assignment base) (productSubtypePoint cf.1.1 z baseY) *
        cf.1.mass μ base (observedProductDensity μ p F cf.2)) +
      κ ^ (b - cf.1.1.card) * B cf.1 cf.2 z) :
    productTruncatedPairing c D (observedProductDensity μ p F w) (fun y => h y - a * g y) ≤
      C + ε / 16 + Real.sqrt (3 * τ) * (H + a * G) := by
  let E := fun (d : ProductCylinder X) (f : Ω → ℝ) (z : ∀ i : d.1, Y i) =>
    κ ^ (b - d.1.card) * B d f z
  have ht := CylinderRemovalChain.total_pairing_le c hchain hμ D baseY hw hv hmass
    hη hC ha hcard hclose herr h g hh hg E hret
  have hs := list_dependent_shell_sum_after_cutoff (cs.zip (removedCylinderWeights F w cs))
    (fun cf => ∀ i : cf.1.1, Y i) (fun cf => cf.1.1.card)
    (fun cf z => E cf.1 cf.2 z) (fun cf z => B cf.1 cf.2 z)
    hε hκ0 hκhalf (fun cf hcf => (hchain.removed_size_mass cf hcf).1)
    hB (fun _ _ _ => le_rfl) hbudget hb
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem weighted_pairing_error_compose {P Q R m E F : ℝ} (hm : 0 ≤ m)
    (hP : |P - m * Q| ≤ E) (hQ : |Q - R| ≤ F) : |P - m * R| ≤ E + m * F := by
  calc
    _ = |(P - m * Q) + m * (Q - R)| := by congr 1; ring
    _ ≤ |P - m * Q| + |m * (Q - R)| := abs_add_le _ _
    _ = |P - m * Q| + m * |Q - R| := by rw [abs_mul, abs_of_nonneg hm]
    _ ≤ _ := add_le_add hP (mul_le_mul_of_nonneg_left hQ hm)

theorem productKernel_conditioned_mean_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (I : Finset ι) {r b : ℕ} (hIb : I.card ≤ b) (hr : r ≤ b - I.card)
    {κ A B M N : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∉ I, C i ≤ κ ^ 2)
    (hsmall : κ * A ^ 2 * B ^ 2 ≤ 1 / 2)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (productSectionAverage μ I I x w)) ≤ A ^ (2 * k))
    (hf : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
      (productSectionAverage ν I I y f)) ≤ B ^ (2 * k))
    (hM : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b) (productSectionAverage μ I I x w)) ≤ M)
    (hN : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b) (productSectionAverage ν I I y f)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    |productCouplingPairing c
      (productANOVATruncation μ (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I x z * w z))
      (productANOVATruncation ν (lowDegreeCoordinateSets ι b) (fun z => productFiberIndicator I y z * f z)) -
      productCouplingAtomMass c I x y *
        ((FiniteProbabilityWeights.pi μ).mean (productSectionAverage μ I I x w) *
         (FiniteProbabilityWeights.pi ν).mean (productSectionAverage ν I I y f))| ≤
      (2 : ℝ) ^ I.card * (κ ^ (b - I.card) * M * N) +
        productCouplingAtomMass c I x y * (2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N) := by
  dsimp only
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  have hsub : lowDegreeCoordinateSets ι (b - I.card) ⊆ lowDegreeCoordinateSets ι b := by
    intro S hS
    exact (mem_lowDegreeCoordinateSets ι b S).mpr
      (((mem_lowDegreeCoordinateSets ι (b - I.card) S).mp hS).trans (Nat.sub_le b I.card))
  have hcore := productKernel_core_comparison μ ν K C hC hbound hK Iᶜ hr hκ0 hκ1
    (fun i hi => hcap i (Finset.mem_compl.mp hi)) hsmall
    (productSectionAverage μ I I x w) (productSectionAverage ν I I y f) hw hf
    ((Real.sqrt_le_sqrt (productANOVAEnergy_mono μ hsub _)).trans hM)
    ((Real.sqrt_le_sqrt (productANOVAEnergy_mono ν hsub _)).trans hN)
  have hshell := productKernel_conditioning_shell_of_truncated μ ν K C hC hbound hK I b hIb
    hκ0 hκ1 hcap x y w f hM hN
  exact weighted_pairing_error_compose (productCouplingAtomMass_nonneg c I x y) hshell hcore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productKernel_scaled_conditioned_mean_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (I : Finset ι) {r b : ℕ} (hIb : I.card ≤ b) (hr : r ≤ b - I.card)
    {κ A B M N m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hcap : ∀ i ∉ I, C i ≤ κ ^ 2)
    (hsmall : κ * A ^ 2 * B ^ 2 ≤ 1 / 2)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (fun z => m⁻¹ * productSectionAverage μ I I x w z)) ≤ A ^ (2 * k))
    (hf : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
      (fun z => s⁻¹ * productSectionAverage ν I I y f z)) ≤ B ^ (2 * k))
    (hM : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b)
      (fun z => m⁻¹ * productSectionAverage μ I I x w z)) ≤ M)
    (hN : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b)
      (fun z => s⁻¹ * productSectionAverage ν I I y f z)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι b) I x y w f -
      productCouplingAtomMass c I x y *
        (productConditionalMean μ I w x * productConditionalMean ν I f y)| ≤
      m * s * ((2 : ℝ) ^ I.card * (κ ^ (b - I.card) * M * N) +
        productCouplingAtomMass c I x y * (2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N)) := by
  dsimp only
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  have hw_eq : productSectionAverage μ I I x (fun z => m⁻¹ * w z) =
      (fun z => m⁻¹ * productSectionAverage μ I I x w z) :=
    funext (productSectionAverage_smul μ I I x m⁻¹ w)
  have hf_eq : productSectionAverage ν I I y (fun z => s⁻¹ * f z) =
      (fun z => s⁻¹ * productSectionAverage ν I I y f z) :=
    funext (productSectionAverage_smul ν I I y s⁻¹ f)
  have h := productKernel_conditioned_mean_comparison μ ν K C hC hbound hK I hIb hr
    hκ0 hκ1 hcap hsmall x y (fun z => m⁻¹ * w z) (fun z => s⁻¹ * f z)
    (by simpa only [hw_eq] using hw) (by simpa only [hf_eq] using hf)
    (by simpa only [hw_eq] using hM) (by simpa only [hf_eq] using hN)
  change |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι b) I x y
      (fun z => m⁻¹ * w z) (fun z => s⁻¹ * f z) - productCouplingAtomMass c I x y *
      ((FiniteProbabilityWeights.pi μ).mean (productSectionAverage μ I I x (fun z => m⁻¹ * w z)) *
       (FiniteProbabilityWeights.pi ν).mean (productSectionAverage ν I I y (fun z => s⁻¹ * f z)))| ≤ _ at h
  rw [productAtomTruncatedPairing_smul, productSectionAverage_self_mean, productSectionAverage_self_mean,
    productConditionalMean_smul, productConditionalMean_smul] at h
  exact normalized_pairing_error_scale hm hs h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelCylinderTotal
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem scaled_conditioned_error_rearrange {P a m s H E U : ℝ}
    (h : |P - a * (m * H)| ≤ m * s * (E + a * U)) :
    |P - (a * m) * H| ≤ m * s * E + a * m * s * U := by
  calc
    _ = |P - a * (m * H)| := by congr 1; ring
    _ ≤ _ := h
    _ = _ := by ring

theorem productKernel_retained_atom_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    (I : Finset ι) {r b : ℕ} (hIb : I.card ≤ b) (hr : r ≤ b - I.card)
    {κ A B M N m v τ lam ε ξ P : ℝ} (hm : 0 < m) (hv : 0 ≤ v) (hτ : 0 < τ)
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsmall : ξ * (2 + ε) ≤ ε)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hcap : ∀ i ∉ I, C i ≤ κ ^ 2)
    (hlow : κ * A ^ 2 * B ^ 2 ≤ ξ / 16) (hMN : M * N ≤ Real.exp P)
    (hrtail : CyclicCrootSisask.spectralIterations ξ P ≤ r)
    (x : ∀ i, X i) (y : ∀ i, Y i) (w : (∀ i, X i) → ℝ) (h g : (∀ i, Y i) → ℝ)
    (hmean : productConditionalMean μ I w x = m)
    (hHmean : productConditionalMean ν I h y ≤ lam * productConditionalMean ν I g y + lam * τ)
    (hGmean : v - τ ≤ productConditionalMean ν I g y)
    (hw : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
      (fun z => m⁻¹ * productSectionAverage μ I I x w z)) ≤ A ^ (2 * k))
    (hh : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
      (fun z => (4 * lam * (v + τ))⁻¹ * productSectionAverage ν I I y h z)) ≤ B ^ (2 * k))
    (hg : ∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
      (fun z => (2 * (v + τ))⁻¹ * productSectionAverage ν I I y g z)) ≤ B ^ (2 * k))
    (hM : Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b)
      (fun z => m⁻¹ * productSectionAverage μ I I x w z)) ≤ M)
    (hNH : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b)
      (fun z => (4 * lam * (v + τ))⁻¹ * productSectionAverage ν I I y h z)) ≤ N)
    (hNG : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b)
      (fun z => (2 * (v + τ))⁻¹ * productSectionAverage ν I I y g z)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    productAtomTruncatedPairing c (lowDegreeCoordinateSets ι b) I x y w
      (fun z => h z - (1 + ε) * lam * g z) ≤
      (productCouplingAtomMass c I x y * m) * lam * (1 + 2 * ε) * τ +
        m * lam * (v + τ) * (6 + 2 * ε) * (2 : ℝ) ^ I.card * κ ^ (b - I.card) * M * N := by
  dsimp only
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  let U := 2 * (κ * A ^ 2 * B ^ 2) + κ ^ r * M * N
  let E := (2 : ℝ) ^ I.card * (κ ^ (b - I.card) * M * N)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hN0 : 0 ≤ N := (Real.sqrt_nonneg _).trans hNH
  have hcore := normalized_core_error_budget hξ hξ1 hκ0 hκhalf hM0 hN0 hMN hrtail hlow
  have hU : 4 * U ≤ ξ := hcore.2
  have hU' : 2 * U ≤ ξ := by linarith
  have hH := productKernel_scaled_conditioned_mean_comparison μ ν K C hC hbound hK I hIb hr
    hm (by positivity : 0 < 4 * lam * (v + τ)) hκ0 (by linarith) hcap hcore.1
    x y w h hw hh hM hNH
  have hG := productKernel_scaled_conditioned_mean_comparison μ ν K C hC hbound hK I hIb hr
    hm (by positivity : 0 < 2 * (v + τ)) hκ0 (by linarith) hcap hcore.1
    x y w g hw hg hM hNG
  change |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι b) I x y w h -
    productCouplingAtomMass c I x y * (productConditionalMean μ I w x * productConditionalMean ν I h y)| ≤
      m * (4 * lam * (v + τ)) * (E + productCouplingAtomMass c I x y * U) at hH
  change |productAtomTruncatedPairing c (lowDegreeCoordinateSets ι b) I x y w g -
    productCouplingAtomMass c I x y * (productConditionalMean μ I w x * productConditionalMean ν I g y)| ≤
      m * (2 * (v + τ)) * (E + productCouplingAtomMass c I x y * U) at hG
  rw [hmean] at hH hG
  have hret := retained_atom_from_normalized_errors
    (productCouplingAtomMass_nonneg c I x y) hm.le hlam.le hv hτ.le hε
    (scaled_conditioned_error_rearrange hH) (scaled_conditioned_error_rearrange hG)
    hU hU' hHmean hGmean hsmall
  rw [productAtomTruncatedPairing_sub_smul_right]
  exact hret.trans_eq (by dsimp only [E]; ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem CylinderRemovalChain.kernel_total_pairing_le {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (K : ∀ i, X i → FiniteProbabilityWeights (Y i)) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (f : Y i → ℝ), (ν i).mean f = 0 →
      (μ i).mean (fun x => (K i x).mean f ^ 2) ≤ C i * (ν i).mean (fun y => f y ^ 2))
    (hK : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => (K i x).mean f) = (ν i).mean f)
    {base : ∀ i, X i} {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {L τ : ℝ} {j r b : ℕ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F L τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (baseY : ∀ i, Y i)
    (hw : ∀ z, w z ≤ 1) (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1) (hmass : p.mean rem ≤ τ)
    {κ A B M N v lam ε ξ P Q η shell H G : ℝ}
    (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hv : 0 ≤ v) (hτ : 0 < τ) (hlam : 0 < lam)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hsmall : ξ * (2 + ε) ≤ ε)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hcap : ∀ i, C i ≤ κ ^ 2)
    (hlow : κ * A ^ 2 * B ^ 2 ≤ ξ / 16) (hMN : M * N ≤ Real.exp P)
    (hrtail : CyclicCrootSisask.spectralIterations ξ P ≤ r) (hrb : j + r ≤ b)
    (hη : 0 ≤ η)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * b))
    (herr : 2 * η * ((lowDegreeCoordinateSets ι b).card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (h g : (∀ i, Y i) → ℝ)
    (hh : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b) h) ≤ H)
    (hg : Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b) g) ≤ G)
    (hshell : 0 < shell) (hb : j + CyclicCrootSisask.spectralIterations shell Q ≤ b)
    (hbudget : ((cs.zip (removedCylinderWeights F w cs)).map (fun cf =>
      (Fintype.card (∀ i : cf.1.1, Y i) : ℝ) *
        (cf.1.mass μ base (observedProductDensity μ p F cf.2) * lam * (v + τ) * (6 + 2 * ε) *
          (2 : ℝ) ^ cf.1.1.card * M * N))).sum ≤ Real.exp Q)
    (hpieces : ∀ cf ∈ cs.zip (removedCylinderWeights F w cs),
      let m := cf.1.mass μ base (observedProductDensity μ p F cf.2)
      let x := cf.1.assignment base
      let W := observedProductDensity μ p F cf.2
      (∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
        (fun z => m⁻¹ * productSectionAverage μ cf.1.1 cf.1.1 x W z)) ≤ A ^ (2 * k)) ∧
      Real.sqrt (productANOVAEnergy μ (lowDegreeCoordinateSets ι b)
        (fun z => m⁻¹ * productSectionAverage μ cf.1.1 cf.1.1 x W z)) ≤ M ∧
      ∀ z : ∀ i : cf.1.1, Y i,
        let y := productSubtypePoint cf.1.1 z baseY
        productConditionalMean ν cf.1.1 h y ≤ lam * productConditionalMean ν cf.1.1 g y + lam * τ ∧
        v - τ ≤ productConditionalMean ν cf.1.1 g y ∧
        (∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
          (fun a => (4 * lam * (v + τ))⁻¹ * productSectionAverage ν cf.1.1 cf.1.1 y h a)) ≤ B ^ (2 * k)) ∧
        (∀ k, 1 ≤ k → k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
          (fun a => (2 * (v + τ))⁻¹ * productSectionAverage ν cf.1.1 cf.1.1 y g a)) ≤ B ^ (2 * k)) ∧
        Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b)
          (fun a => (4 * lam * (v + τ))⁻¹ * productSectionAverage ν cf.1.1 cf.1.1 y h a)) ≤ N ∧
        Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets ι b)
          (fun a => (2 * (v + τ))⁻¹ * productSectionAverage ν cf.1.1 cf.1.1 y g a)) ≤ N) :
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
    productTruncatedPairing c (lowDegreeCoordinateSets ι b) (observedProductDensity μ p F w)
      (fun z => h z - (1 + ε) * lam * g z) ≤
      lam * (1 + 2 * ε) * τ + shell / 16 + Real.sqrt (3 * τ) * (H + (1 + ε) * lam * G) := by
  dsimp only
  let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (K i) (hK i)
  let pref := fun (d : ProductCylinder X) (f : Ω → ℝ) (_z : ∀ i : d.1, Y i) =>
    d.mass μ base (observedProductDensity μ p F f) * lam * (v + τ) * (6 + 2 * ε) *
      (2 : ℝ) ^ d.1.card * M * N
  apply CylinderRemovalChain.total_pairing_with_shell_budget c hchain hμ _ baseY hw hrem hmass
    hη (by positivity) (by positivity) hκ0 hκhalf hshell
    (fun S hS => (mem_lowDegreeCoordinateSets ι b S).mp hS) hclose herr h g hh hg pref
  · intro cf hcf z
    have hm := hτ.trans (hchain.removed_size_mass cf hcf).2
    dsimp only [pref]
    positivity
  · simpa only [pref, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hbudget
  · exact hb
  · intro cf hcf z
    obtain ⟨hsize, hmass'⟩ := hchain.removed_size_mass cf hcf
    obtain ⟨hwl, hwm, hsite⟩ := hpieces cf hcf
    obtain ⟨hHm, hGm, hhl, hgl, hhn, hgn⟩ := hsite z
    have hp := productKernel_retained_atom_comparison μ ν K C hC hbound hK cf.1.1
      (by omega) (by omega) (hτ.trans hmass') hv hτ hlam hε hξ hξ1 hsmall hκ0 hκhalf
      (fun i _ => hcap i) hlow hMN hrtail (cf.1.assignment base)
      (productSubtypePoint cf.1.1 z baseY) (observedProductDensity μ p F cf.2) h g rfl
      hHm hGm hwl hhl hgl hwm hhn hgn
    exact hp.trans_eq (by dsimp only [pref]; ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CouplingOneSidedTruncation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {ν : ∀ i, FiniteProbabilityWeights (Y i)}
  (c : ∀ i, FiniteProbabilityCoupling (μ i) (ν i))

theorem productCouplingPairing_ANOVA_right (S : Finset ι)
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c w (productANOVA ν S f) =
      productCouplingPairing c (productANOVA μ S w) (productANOVA ν S f) := by
  have hw : w = fun x => ∑ T ∈ (Finset.univ : Finset ι).powerset, productANOVA μ T w x := by
    funext x
    rw [productANOVA_reconstruct, productConditionalMean_univ]
  calc
    _ = productCouplingPairing c
        (fun x => ∑ T ∈ (Finset.univ : Finset ι).powerset, productANOVA μ T w x)
        (productANOVA ν S f) := congrArg (fun u => productCouplingPairing c u (productANOVA ν S f)) hw
    _ = ∑ T ∈ (Finset.univ : Finset ι).powerset,
        productCouplingPairing c (productANOVA μ T w) (productANOVA ν S f) := by
      simp only [productCouplingPairing, Finset.sum_mul, FiniteProbabilityWeights.mean_sum]
    _ = _ := by
      apply Finset.sum_eq_single S
      · intro T _ hTS
        exact productCouplingPairing_ANOVA_ne c T S hTS w f
      · intro hS
        exact False.elim (hS (Finset.mem_powerset.mpr (Finset.subset_univ S)))

theorem productCouplingPairing_truncation_right (D : Finset (Finset ι))
    (w : (∀ i, X i) → ℝ) (f : (∀ i, Y i) → ℝ) :
    productCouplingPairing c w (productANOVATruncation ν D f) =
      productTruncatedPairing c D w f := by
  rw [productTruncatedPairing, productCouplingPairing_truncation]
  change productCouplingPairing c w (fun y => ∑ S ∈ D, productANOVA ν S f y) = _
  simp only [productCouplingPairing, Finset.mul_sum, FiniteProbabilityWeights.mean_sum]
  apply Finset.sum_congr rfl
  intro S _
  exact productCouplingPairing_ANOVA_right c S w f

end Erdos3

end

end OAI
end

