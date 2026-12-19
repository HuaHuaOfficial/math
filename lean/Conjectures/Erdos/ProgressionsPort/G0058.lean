import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0054

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerAffinePullbackHom
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

structure NativeIntegerModelFamily {σ I : Type*} (w : σ → ℕ)
    (degree : ℕ) (p : ℝ) (f : I → (σ → ℤ) → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : I → model.Niltest w
  norm : ∀ i, (test i).normBound ≤ 1
  complexity : ∀ i, (test i).ComplexityLE p
  normalized : ∀ i, model.filtration.realification.polynomialOrbitEval w 0 (test i).orbit = 1
  eval : ∀ i x, (test i).eval x = f i x

attribute [local instance] NativeIntegerModelFamily.lie NativeIntegerModelFamily.algebra
  NativeIntegerModelFamily.topology NativeIntegerModelFamily.topologicalAdd
  NativeIntegerModelFamily.continuousSMul NativeIntegerModelFamily.hausdorff

namespace NativeIntegerModelFamily

variable {σ I : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ} {f : I → (σ → ℤ) → ℂ}

noncomputable def mono (R : NativeIntegerModelFamily w s p f) (hpq : p ≤ q) :
    NativeIntegerModelFamily w s q f :=
  { R with complexity := fun i => (R.complexity i).mono hpq }

@[simp] theorem mono_dim (R : NativeIntegerModelFamily w s p f) (hpq : p ≤ q) :
    (R.mono hpq).dim = R.dim := rfl

end NativeIntegerModelFamily

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeIntegerExpansion {σ : Type*} (w : σ → ℕ)
    (s : ℕ) (p : ℝ) (f : (σ → ℤ) → ℂ) where
  count : ℕ
  count_bound : (count : ℝ) ≤ Real.exp p
  L : Fin count → Type
  [lie : ∀ i, LieRing (L i)]
  [algebra : ∀ i, LieAlgebra ℚ (L i)]
  dim : Fin count → ℕ
  [topology : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
  [topologicalAdd : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [continuousSMul : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)]
  [hausdorff : ∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  model : ∀ i, RationalFilteredNilmanifold (L i) s (dim i)
  test : ∀ i, (model i).Niltest w
  complexity : ∀ i, (test i).ComplexityLE p
  coefficient : Fin count → ℂ
  cost : (∑ i, ‖coefficient i‖) ≤ Real.exp p
  eval : ∀ x, f x = ∑ i, coefficient i * (test i).eval x

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeIntegerModelFamily.lie NativeIntegerModelFamily.algebra
  NativeIntegerModelFamily.topology NativeIntegerModelFamily.topologicalAdd
  NativeIntegerModelFamily.continuousSMul NativeIntegerModelFamily.hausdorff

namespace NativeIntegerExpansion

variable {σ : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ} {f : (σ → ℤ) → ℂ}

noncomputable def mono (E : NativeIntegerExpansion w s p f) (hpq : p ≤ q) :
    NativeIntegerExpansion w s q f :=
  { E with
    count_bound := E.count_bound.trans (Real.exp_le_exp.mpr hpq)
    complexity := fun i => (E.complexity i).mono hpq
    cost := E.cost.trans (Real.exp_le_exp.mpr hpq) }

noncomputable def conjugate (E : NativeIntegerExpansion w s p f) :
    NativeIntegerExpansion w s p (fun x => star (f x)) :=
  { E with
    test := fun i => (E.test i).conjugate
    complexity := E.complexity
    coefficient := fun i => star (E.coefficient i)
    cost := by simpa only [norm_star] using E.cost
    eval := by
      intro x
      have h := congrArg star (E.eval x)
      simpa only [star_sum, star_mul, mul_comm,
        RationalFilteredNilmanifold.Niltest.eval_conjugate] using h }

noncomputable def ofTest {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} {D : RationalFilteredNilmanifold L s d}
    (T : D.Niltest w) (hT : T.ComplexityLE p) (hf : ∀ x, f x = T.eval x) :
    NativeIntegerExpansion w s p f := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  exact {
    count := 1
    count_bound := by simpa only [Nat.cast_one] using Real.one_le_exp hp
    L := fun _ => L
    dim := fun _ => d
    model := fun _ => D
    test := fun _ => T
    complexity := fun _ => hT
    coefficient := fun _ => 1
    cost := by simpa using Real.one_le_exp hp
    eval := fun x => by simpa using hf x }

noncomputable def ofModelFamily {I : Type*} {g : I → (σ → ℤ) → ℂ}
    (R : NativeIntegerModelFamily w s p g) (i : I) :
    NativeIntegerExpansion w s p (g i) :=
  ofTest (R.test i) (R.complexity i) (fun x => (R.eval i x).symm)

end NativeIntegerExpansion

end Erdos3

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem select_sample_correlation {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ}
    {eta : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion w s p eta)
    (S : Finset X) (sample : X → σ → ℤ) (f : X → ℂ)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star (eta (sample u))‖) :
    ∃ i : Fin E.count, Real.exp (-(q + p)) ≤
      ‖𝔼 u ∈ S, f u * star ((E.test i).eval (sample u))‖ := by
  have hpoint (u : X) : f u * star (eta (sample u)) =
      ∑ i, star (E.coefficient i) * (f u * star ((E.test i).eval (sample u))) := by
    rw [E.eval, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul]
    ring
  have hmean : (𝔼 u ∈ S, f u * star (eta (sample u))) =
      ∑ i, star (E.coefficient i) * (𝔼 u ∈ S, f u * star ((E.test i).eval (sample u))) := by
    calc
      _ = 𝔼 u ∈ S, ∑ i, star (E.coefficient i) *
          (f u * star ((E.test i).eval (sample u))) := Finset.expect_congr rfl (fun u _ => hpoint u)
      _ = _ := by simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  obtain ⟨i, hi⟩ := exists_large_weighted_term (fun i => star (E.coefficient i))
    (fun i => 𝔼 u ∈ S, f u * star ((E.test i).eval (sample u)))
    (Real.exp_pos (-q)) (Real.exp_pos p) (by simpa only [norm_star] using E.cost)
    (by rwa [← hmean])
  refine ⟨i, ?_⟩
  have heq : Real.exp (-q) / Real.exp p = Real.exp (-(q + p)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [heq] at hi

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem norm_eval_le {σ : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {f : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p f) (x : σ → ℤ) : ‖f x‖ ≤ Real.exp (2 * p) := by
  rw [E.eval x]
  calc
    ‖∑ i, E.coefficient i * (E.test i).eval x‖ ≤
        ∑ i, ‖E.coefficient i * (E.test i).eval x‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖E.coefficient i‖ * Real.exp p := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((E.test i).eval_budget (E.complexity i) x) (norm_nonneg _)
    _ = (∑ i, ‖E.coefficient i‖) * Real.exp p := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_right E.cost (Real.exp_nonneg _)
    _ = Real.exp (2 * p) := by rw [← Real.exp_add, two_mul]

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def ofFamily {I : Type*} [Fintype I] {L : I → Type}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {σ : Type*} {w : σ → ℕ} {s : ℕ} {d : I → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (T : ∀ i, (D i).Niltest w) (c : I → ℂ)
    {p : ℝ} {f : (σ → ℤ) → ℂ} (hcard : (Fintype.card I : ℝ) ≤ Real.exp p)
    (hT : ∀ i, (T i).ComplexityLE p) (hc : (∑ i, ‖c i‖) ≤ Real.exp p)
    (hf : ∀ x, f x = ∑ i, c i * (T i).eval x) :
    NativeIntegerExpansion w s p f := by
  let e := (Fintype.equivFin I).symm
  exact {
    count := Fintype.card I
    count_bound := hcard
    L := fun i => L (e i)
    dim := fun i => d (e i)
    model := fun i => D (e i)
    test := fun i => T (e i)
    complexity := fun i => hT (e i)
    coefficient := fun i => c (e i)
    cost := (e.sum_comp (fun i => ‖c i‖)).le.trans hc
    eval := fun x => (hf x).trans (e.sum_comp
      (fun i => c i * (T i).eval x)).symm
  }

noncomputable def weightedSum {I : Type*} [Fintype I] {σ : Type*} {w : σ → ℕ} {s : ℕ}
    {p q : ℝ} {f : I → (σ → ℤ) → ℂ} (E : ∀ i, NativeIntegerExpansion w s p (f i))
    (c : I → ℂ) (hq : 0 ≤ q) (hcard : (Fintype.card I : ℝ) ≤ Real.exp q)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp q) :
    NativeIntegerExpansion w s (p + q) (fun x => ∑ i, c i * f i x) := by
  classical
  let A := Σ i, Fin (E i).count
  refine ofFamily (I := A) (fun a => (E a.1).model a.2)
    (fun a => (E a.1).test a.2) (fun a => c a.1 * (E a.1).coefficient a.2) ?_
    (fun a => ((E a.1).complexity a.2).mono (by linarith)) ?_ ?_
  · change (Fintype.card (Σ i, Fin (E i).count) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, Real.exp p := Finset.sum_le_sum (fun i _ => by
        simpa only [Fintype.card_fin] using (E i).count_bound)
      _ = (Fintype.card I : ℝ) * Real.exp p := by simp
      _ ≤ Real.exp q * Real.exp p := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (p + q) := by rw [← Real.exp_add, add_comm]
  · exact (sum_pair_coefficient_norms_le c (fun i => (E i).coefficient)
      (Real.exp_nonneg p) hc (fun i => (E i).cost)).trans_eq
      (by rw [← Real.exp_add, add_comm])
  · intro x
    change (∑ i, c i * f i x) = ∑ a : Sigma (fun i => Fin (E i).count), _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [(E i).eval x, Finset.mul_sum]
    simp only [mul_assoc]

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def affinePullback {σ τ : Type*} [Fintype τ] {s : ℕ} {p : ℝ}
    {f : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion (fun _ : σ => 1) s p f)
    (A : σ → τ → ℤ) (b : σ → ℤ) :
    NativeIntegerExpansion (fun _ : τ => 1) s p (fun x => f (integerAffineMap A b x)) :=
  { E with
    test := fun i => (E.test i).affinePullback A b
    complexity := E.complexity
    eval := fun x => by
      simpa only [RationalFilteredNilmanifold.Niltest.eval_affinePullback] using
        E.eval (integerAffineMap A b x) }

noncomputable def toCyclic {s : ℕ} {p : ℝ} {f : (Unit → ℤ) → ℂ}
    (E : NativeIntegerExpansion (fun _ : Unit => 1) s p f) (N : ℕ) [NeZero N] :
    NativeNilsequenceExpansion s N p (fun x => f (fun _ => (x.val : ℤ))) where
  count := E.count
  count_bound := E.count_bound
  L := E.L
  dim := E.dim
  model := E.model
  test := E.test
  complexity := E.complexity
  coefficient := E.coefficient
  cost := E.cost
  eval x := E.eval (fun _ => (x.val : ℤ))

noncomputable def cyclicAffinePullback {σ : Type*} {s : ℕ} {p : ℝ}
    {f : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion (fun _ : σ => 1) s p f)
    (A : σ → Unit → ℤ) (b : σ → ℤ) (N : ℕ) [NeZero N] :
    NativeNilsequenceExpansion s N p
      (fun x => f (integerAffineMap A b (fun _ => (x.val : ℤ)))) :=
  (E.affinePullback A b).toCyclic N

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def scaleNormLeOne {σ : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ}
    {f : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion w s p f)
    (c : ℂ) (hc : ‖c‖ ≤ 1) :
    NativeIntegerExpansion w s p (fun x => c * f x) :=
  { E with
    coefficient := fun i => c * E.coefficient i
    cost := by
      simp only [norm_mul, ← Finset.mul_sum]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hc).trans E.cost
    eval := by
      intro x
      rw [E.eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (mul_assoc _ _ _).symm }

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {σ τ : Type*} {w : σ → ℕ} {v : τ → ℕ} {s : ℕ} {p : ℝ}
  {f : (σ → ℤ) → ℂ}

noncomputable def substitutedValue (E : NativeIntegerExpansion w s p f)
    (P : σ → MvPolynomial τ ℚ) (hP : ∀ i, P i ∈ weightedSupportLE v (w i))
    (x : τ → ℤ) : ℂ :=
  ∑ i, E.coefficient i * ((E.test i).substitute P hP).eval x

noncomputable def substituteExpansion (E : NativeIntegerExpansion w s p f)
    (P : σ → MvPolynomial τ ℚ) (hP : ∀ i, P i ∈ weightedSupportLE v (w i)) :
    NativeIntegerExpansion v s p (E.substitutedValue P hP) :=
  { E with
    test := fun i => (E.test i).substitute P hP
    complexity := E.complexity
    eval := fun _ => rfl }

theorem substitutedValue_eq (E : NativeIntegerExpansion w s p f)
    (P : σ → MvPolynomial τ ℚ) (hP : ∀ i, P i ∈ weightedSupportLE v (w i))
    (x : τ → ℤ) (y : σ → ℤ)
    (hxy : ∀ i, MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (P i) = (y i : ℚ)) :
    E.substitutedValue P hP x = f y := by
  rw [E.eval y]
  unfold substitutedValue
  apply Finset.sum_congr rfl
  intro i _
  rw [RationalFilteredNilmanifold.Niltest.eval_substitute _ _ _ x y hxy]

end Erdos3.NativeIntegerExpansion

namespace Erdos3

noncomputable def halvingPolynomial {σ : Type*} (r : σ → ℤ) (i : σ) : MvPolynomial σ ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X i - MvPolynomial.C (r i : ℚ))

theorem halvingPolynomial_support {σ : Type*} (r : σ → ℤ) (i : σ) :
    halvingPolynomial r i ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
  have hx : (MvPolynomial.X i : MvPolynomial σ ℚ) ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : σ => 1) (Finsupp.single i 1) (1 : ℚ)
  simpa only [halvingPolynomial, zero_add] using
    weightedSupportLE_mul (weightedSupportLE_C (fun _ : σ => 1) 0 (1 / 2 : ℚ))
      (Submodule.sub_mem _ hx (weightedSupportLE_C _ 1 (r i : ℚ)))

theorem halvingPolynomial_eval {σ : Type*} (r x : σ → ℤ)
    (hr : ∀ i, x i % 2 = r i) (i : σ) :
    MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (halvingPolynomial r i) =
      ((x i / 2 : ℤ) : ℚ) := by
  have hi : x i = 2 * (x i / 2) + r i := by
    have h := hr i
    omega
  have hiq : (x i : ℚ) = 2 * ((x i / 2 : ℤ) : ℚ) + (r i : ℚ) := by exact_mod_cast hi
  simp only [halvingPolynomial, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change (1 / 2 : ℚ) * ((x i : ℚ) - (r i : ℚ)) = ((x i / 2 : ℤ) : ℚ)
  linarith

end Erdos3

end

section

namespace Erdos3

structure NativeIntegerVectorEquivalence {σ J K : Type*} [Fintype J] [Fintype K]
    (s : ℕ) (p : ℝ) (chi : J → (σ → ℤ) → ℂ) (eta : K → (σ → ℤ) → ℂ) : Prop where
  left_dimension : (Fintype.card J : ℝ) ≤ Real.exp p
  right_dimension : (Fintype.card K : ℝ) ≤ Real.exp p
  expansion : ∀ j k, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p
    (fun x => chi j x * star (eta k x)))

namespace NativeIntegerVectorEquivalence

variable {σ J K : Type*} [Fintype J] [Fintype K] {s : ℕ} {p q : ℝ}
  {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ}

theorem mono (E : NativeIntegerVectorEquivalence s p chi eta) (hpq : p ≤ q) :
    NativeIntegerVectorEquivalence s q chi eta where
  left_dimension := E.left_dimension.trans (Real.exp_le_exp.mpr hpq)
  right_dimension := E.right_dimension.trans (Real.exp_le_exp.mpr hpq)
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    exact ⟨R.mono hpq⟩

theorem symm (E : NativeIntegerVectorEquivalence s p chi eta) :
    NativeIntegerVectorEquivalence s p eta chi where
  left_dimension := E.right_dimension
  right_dimension := E.left_dimension
  expansion k j := by
    obtain ⟨R⟩ := E.expansion j k
    have h : Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p
        (fun x => star (chi j x * star (eta k x)))) := ⟨R.conjugate⟩
    simpa only [star_mul, star_star, mul_comm] using h

theorem conjugate (E : NativeIntegerVectorEquivalence s p chi eta) :
    NativeIntegerVectorEquivalence s p (fun j x => star (chi j x))
      (fun k x => star (eta k x)) where
  left_dimension := E.left_dimension
  right_dimension := E.right_dimension
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    have h : Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p
        (fun x => star (chi j x * star (eta k x)))) := ⟨R.conjugate⟩
    simpa only [star_mul, star_star, mul_comm] using h

theorem affinePullback {τ : Type*} [Fintype τ]
    (E : NativeIntegerVectorEquivalence s p chi eta) (A : σ → τ → ℤ) (b : σ → ℤ) :
    NativeIntegerVectorEquivalence s p
      (fun j x => chi j (integerAffineMap A b x)) (fun k x => eta k (integerAffineMap A b x)) where
  left_dimension := E.left_dimension
  right_dimension := E.right_dimension
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    exact ⟨R.affinePullback A b⟩

theorem cyclicAffinePullback (E : NativeIntegerVectorEquivalence s p chi eta)
    (A : σ → Unit → ℤ) (b : σ → ℤ) (N : ℕ) [NeZero N] :
    NativeVectorEquivalence s N p
      (fun j x => chi j (integerAffineMap A b (fun _ => (x.val : ℤ))))
      (fun k x => eta k (integerAffineMap A b (fun _ => (x.val : ℤ)))) where
  left_dimension := E.left_dimension
  right_dimension := E.right_dimension
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    exact ⟨R.cyclicAffinePullback A b N⟩

end NativeIntegerVectorEquivalence

end Erdos3

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {σ J K : Type*} [Fintype J] [Fintype K] {s : ℕ} {p : ℝ}
  {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ}
  (E : NativeIntegerVectorEquivalence s p chi eta)

noncomputable def selectedExpansion (j : J) (k : K) :
    NativeIntegerExpansion (fun _ : σ => 1) s p
      (fun x => chi j x * star (eta k x)) :=
  Classical.choice (E.expansion j k)

theorem transfer_sample_correlation {X : Type*} (S : Finset X) (x : X → σ → ℤ)
    (j : J) (f : X → ℂ) {q : ℝ}
    (hunit : ∀ u ∈ S, ∑ k, ‖eta k (x u)‖ ^ 2 = 1)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star (chi j (x u))‖) :
    ∃ (k : K) (a : Fin (E.selectedExpansion j k).count),
      Real.exp (-(q + 2 * p)) ≤
        ‖𝔼 u ∈ S, f u * star (eta k (x u)) *
          star (((E.selectedExpansion j k).test a).eval (x u))‖ := by
  classical
  let R (k : K) := E.selectedExpansion j k
  have hexp (k : K) (u : X) (_hu : u ∈ S) :
      star (chi j (x u)) * star (star (eta k (x u))) =
        ∑ a, star ((R k).coefficient a) * star (((R k).test a).eval (x u)) := by
    have h := congrArg star ((R k).eval (x u))
    simpa only [star_sum, star_mul, star_star, mul_comm] using h
  obtain ⟨k, a, hka⟩ := exists_unit_expansion_correlation S f
    (fun u => star (chi j (x u))) (fun k u => star (eta k (x u)))
    (fun k a => star ((R k).coefficient a))
    (fun k a u => star (((R k).test a).eval (x u)))
    (fun u hu => by simpa only [norm_star] using hunit u hu) hexp
    (Real.exp_pos (-q)) (Real.exp_pos p) (Real.exp_pos p) E.right_dimension
    (fun k => by simpa only [norm_star] using (R k).cost) hcorr
  have hfrac : Real.exp (-q) / (Real.exp p * Real.exp p) =
      Real.exp (-(q + 2 * p)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [hfrac] at hka
  exact ⟨k, a, hka⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3

open scoped TensorProduct

namespace NativeIntegerExpansion

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def linearPullbackHom {σ τ : Type*} [Fintype τ] {s : ℕ} {p : ℝ}
    {f : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion (fun _ : σ => 1) s p f)
    (A : σ → ((τ → ℤ) →+ ℤ)) :
    NativeIntegerExpansion (fun _ : τ => 1) s p (fun x => f (fun i => A i x)) :=
  { E with
    test := fun i => (E.test i).linearPullbackHom A
    complexity := E.complexity
    eval := fun x => by
      simpa only [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom]
        using E.eval (fun i => A i x) }

end NativeIntegerExpansion

namespace NativeIntegerVectorEquivalence

theorem linearPullbackHom {σ τ J K : Type*} [Fintype τ] [Fintype J] [Fintype K]
    {s : ℕ} {p : ℝ} {f : J → (σ → ℤ) → ℂ} {g : K → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g) (A : σ → ((τ → ℤ) →+ ℤ)) :
    NativeIntegerVectorEquivalence s p
      (fun j x => f j (fun i => A i x)) (fun k x => g k (fun i => A i x)) where
  left_dimension := E.left_dimension
  right_dimension := E.right_dimension
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    exact ⟨R.linearPullbackHom A⟩

theorem coordinatePullback {σ τ J K : Type*} [Fintype τ] [Fintype J] [Fintype K]
    {s : ℕ} {p : ℝ} {f : J → (σ → ℤ) → ℂ} {g : K → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g) (a : σ → τ) :
    NativeIntegerVectorEquivalence s p (fun j x => f j (fun i => x (a i)))
      (fun k x => g k (fun i => x (a i))) :=
  E.linearPullbackHom (fun i => ⟨⟨fun x => x (a i), rfl⟩, fun _ _ => rfl⟩)

end NativeIntegerVectorEquivalence

end Erdos3

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem selectedChoice_card_bound {σ I J : Type*} [Fintype I] [Fintype J]
    {s : ℕ} {p : ℝ} {f : I → (σ → ℤ) → ℂ} {g : J → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g) (i : I) :
    (Fintype.card (Σ j : J, Fin (E.selectedExpansion i j).count) : ℝ) ≤ Real.exp (2 * p) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _j : J, Real.exp p := Finset.sum_le_sum (fun j _ => by
      simpa only [Fintype.card_fin] using (E.selectedExpansion i j).count_bound)
    _ = (Fintype.card J : ℝ) * Real.exp p := by simp
    _ ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_right E.right_dimension (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, two_mul]

theorem selectedChainedChoice_card_bound {σ I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {s : ℕ} {p q : ℝ} {f : I → (σ → ℤ) → ℂ} {g : J → (σ → ℤ) → ℂ}
    {h : K → (σ → ℤ) → ℂ} (E : NativeIntegerVectorEquivalence s p f g)
    (F : NativeIntegerVectorEquivalence s q g h) (i : I) :
    (Fintype.card (Σ j : J, Fin (E.selectedExpansion i j).count ×
      (Σ k : K, Fin (F.selectedExpansion j k).count)) : ℝ) ≤ Real.exp (2 * p + 2 * q) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _j : J, Real.exp p * Real.exp (2 * q) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul (E.selectedExpansion i j).count_bound (F.selectedChoice_card_bound j)
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = (Fintype.card J : ℝ) * (Real.exp p * Real.exp (2 * q)) := by simp
    _ ≤ Real.exp p * (Real.exp p * Real.exp (2 * q)) :=
      mul_le_mul_of_nonneg_right E.right_dimension (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

theorem affinePullbackHom {σ τ J K : Type*} [Fintype τ] [Fintype J] [Fintype K]
    {s : ℕ} {p : ℝ} {f : J → (σ → ℤ) → ℂ} {g : K → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g) (A : σ → ((τ → ℤ) →+ ℤ)) (b : σ → ℤ) :
    NativeIntegerVectorEquivalence s p
      (fun j x => f j (fun i => b i + A i x))
      (fun k x => g k (fun i => b i + A i x)) := by
  classical
  have hinput (x : τ → ℤ) :
      integerAffineMap (fun i j => A i (Pi.single j 1)) b x = fun i => b i + A i x := by
    funext i
    rw [integerAffineMap, ← integerLinearForm_eq_sum]
  simpa only [hinput] using E.affinePullback (fun i j => A i (Pi.single j 1)) b

end Erdos3.NativeIntegerVectorEquivalence

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueStrideRebase
noncomputable section
namespace OAI

section

namespace Erdos3

theorem residueTransitionNumerator_pos {M₀ M₁ : ℕ} (hM₁ : 0 < M₁) (hdiv : M₀ ∣ M₁) :
    0 < M₁ / M₀ := by
  apply Nat.pos_of_ne_zero
  intro hz
  have heq := Nat.mul_div_cancel' hdiv
  rw [hz, mul_zero] at heq
  exact hM₁.ne' heq.symm

theorem residueTransition_scale {M₀ M₁ d : ℕ} (hdiv : M₀ ∣ M₁) (hd : 0 < d) :
    ((M₀ : ℚ) * d) * (((M₁ / M₀ : ℕ) : ℚ) / d) = M₁ := by
  have heq : (M₀ : ℚ) * (M₁ / M₀ : ℕ) = M₁ := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    _ = (M₀ : ℚ) * (M₁ / M₀ : ℕ) := by
      field_simp [hdq]
    _ = M₁ := heq

theorem residueTransition_shift {M₀ d : ℕ} (hM₀ : 0 < M₀) (hd : 0 < d) (a₀ a₁ : ℚ) :
    ((M₀ : ℚ) * d) * ((a₁ - a₀) / ((M₀ : ℚ) * d)) + a₀ = a₁ := by
  have hstep : (M₀ : ℚ) * d ≠ 0 := by positivity
  field_simp [hstep]
  ring

theorem residueTransition_physical {M₀ M₁ d : ℕ}
    (hM₀ : 0 < M₀) (hd : 0 < d) (hdiv : M₀ ∣ M₁)
    {ρ W S A : ℝ} (hρ : 0 ≤ ρ)
    (hold : ρ * W ≤ ((M₀ : ℝ) * d) * S) (hcurrent : (M₁ : ℝ) * A ≤ W) :
    ρ * (|((((M₁ / M₀ : ℕ) : ℚ) / d : ℚ) : ℝ)| * A) ≤ S := by
  have hstep : 0 < (M₀ : ℝ) * d := by positivity
  have hscale : ((M₀ : ℝ) * d) * ((((M₁ / M₀ : ℕ) : ℚ) / d : ℚ) : ℝ) = M₁ := by
    exact_mod_cast residueTransition_scale hdiv hd
  have hr : 0 ≤ ((((M₁ / M₀ : ℕ) : ℚ) / d : ℚ) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hstep).mp
  calc
    ((M₀ : ℝ) * d) * (ρ * (|((((M₁ / M₀ : ℕ) : ℚ) / d : ℚ) : ℝ)| * A)) =
        ρ * ((((M₀ : ℝ) * d) * ((((M₁ / M₀ : ℕ) : ℚ) / d : ℚ) : ℝ)) * A) := by
          rw [abs_of_nonneg hr]
          ring
    _ = ρ * ((M₁ : ℝ) * A) := by rw [hscale]
    _ ≤ ρ * W := mul_le_mul_of_nonneg_left hcurrent hρ
    _ ≤ ((M₀ : ℝ) * d) * S := hold

theorem residueTransition_denominator_bound {n d : ℕ} {B : ℝ}
    (hn : (n : ℝ) ≤ Real.exp B) (hd : (d : ℝ) ≤ Real.exp B) (s : ℕ) :
    ((n * d ^ s : ℕ) : ℝ) ≤ Real.exp (((s : ℝ) + 1) * B) := by
  push_cast
  calc
    (n : ℝ) * (d : ℝ) ^ s ≤ Real.exp B * Real.exp B ^ s :=
      mul_le_mul hn (pow_le_pow_left₀ (Nat.cast_nonneg _) hd s)
        (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
    _ = Real.exp (((s : ℝ) + 1) * B) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

def residueBoxStrideValue {I : Type*} {a b r v : I → ℤ}
    (f : (I → ℤ) → ℂ) (u : I → ℤ) (M : ℕ) (x : IntegerResidueBox a b r v) : ℂ :=
  f (commonStrideIndex u M (fun i => (x i).val))

theorem integerInterval_abs_sub_le (a u x : ℤ) (N : ℕ)
    (hx : x ∈ Finset.Ico a (a + N)) :
    |(x : ℝ) - (u : ℝ)| ≤ |(a : ℝ) - (u : ℝ)| + (N : ℝ) := by
  have hlo : (a : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Ico.mp hx).1
  have hhi : (x : ℝ) < (a : ℝ) + N := by exact_mod_cast (Finset.mem_Ico.mp hx).2
  have htri := abs_sub_le (x : ℝ) a u
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at htri
  linarith

theorem residueBox_stride_bound {I : Type*} (a : I → ℤ) (N : I → ℕ)
    (M : ℕ) (hM : 0 < M) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M : ℤ)])
    (A : I → ℝ)
    (hphysical : ∀ i, (u i : ℝ) - (M : ℝ) * A i ≤ (a i : ℝ) ∧
      (a i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A i)
    (x : IntegerResidueBox a (fun i => a i + N i) r b) :
    ∀ i, |(commonStrideIndex u M (fun j => (x j).val) i : ℝ)| ≤ A i := by
  apply commonStrideIndex_bound u hM _
    (fun i => hbase i (x i).val (Finset.mem_filter.mp (x i).property).2) A
  intro i
  have hx := Finset.mem_Ico.mp (Finset.mem_filter.mp (x i).property).1
  have hlo : (a i : ℝ) ≤ (x i).val := by exact_mod_cast hx.1
  have hhi : ((x i).val : ℝ) < (a i : ℝ) + (N i : ℝ) := by exact_mod_cast hx.2
  exact abs_le.mpr ⟨by linarith [(hphysical i).1], by linarith [(hphysical i).2]⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

def residueStepMatrix {I : Type*} [DecidableEq I] (J : I → ℕ) : I → I → ℤ :=
  fun i j => if i = j then (J i : ℤ) else 0

theorem integerAffineMap_residueStepMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (J : I → ℕ) (x : I → ℤ) :
    integerAffineMap (residueStepMatrix J) a x = fun i => a i + (J i : ℤ) * x i :=
  integerAffineMap_diagonal a (fun i => (J i : ℤ)) x

theorem commonStrideIndex_residue_affine {I : Type*} (u v : I → ℤ) {M : ℕ} (hM : 0 < M)
    (J : I → ℕ) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (x : I → ℤ) :
    commonStrideIndex u M (fun i => v i + ((M * J i : ℕ) : ℤ) * x i) =
      fun i => commonStrideIndex u M v i + (J i : ℤ) * x i := by
  have heq : commonStridePoint u M (fun i => commonStrideIndex u M v i + (J i : ℤ) * x i) =
      (fun i => v i + ((M * J i : ℕ) : ℤ) * x i) := by
    funext i
    have hbase := congrFun (commonStridePoint_index_of_modEq u M v hv) i
    change u i + (M : ℤ) * commonStrideIndex u M v i = v i at hbase
    change u i + (M : ℤ) * (commonStrideIndex u M v i + (J i : ℤ) * x i) = _
    calc
      _ = (u i + (M : ℤ) * commonStrideIndex u M v i) + ((M * J i : ℕ) : ℤ) * x i := by
        push_cast
        ring
      _ = _ := by rw [hbase]
  rw [← heq, commonStrideIndex_point u hM]

theorem residueBoxStride_expect {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℤ) (M : ℕ) (hM : 0 < M) (u v : I → ℤ) (J : I → ℕ)
    (hJ : ∀ i, 0 < J i) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (f : (I → ℤ) → ℂ) :
    (𝔼 x : IntegerResidueBox a b (fun i => (M * J i : ℕ)) v, residueBoxStrideValue f u M x) =
      𝔼 x ∈ translatedIntegerBox
        (fun i => residueIndexLower (a i) (M * J i : ℕ) (v i))
        (fun i => residueIndexLength (a i) (b i) (M * J i : ℕ) (v i)),
        f (fun i => commonStrideIndex u M v i + (J i : ℤ) * x i) := by
  change (𝔼 x : IntegerResidueBox a b (fun i => (M * J i : ℕ)) v,
    f (commonStrideIndex u M (fun i => (x i).val))) = _
  rw [integerResidueBox_expect a b (fun i => (M * J i : ℕ)) v
    (fun i => by exact_mod_cast Nat.mul_pos hM (hJ i)) (fun y => f (commonStrideIndex u M y))]
  apply Finset.expect_congr rfl
  intro x _
  exact congrArg f (commonStrideIndex_residue_affine u v hM J hv x)

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}

theorem residueBoxStride_mean (T : D.Niltest (fun _ : σ => 1))
    (a b : σ → ℤ) (M : ℕ) (hM : 0 < M) (u v : σ → ℤ) (J : σ → ℕ)
    (hJ : ∀ i, 0 < J i) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) :
    (𝔼 x : IntegerResidueBox a b (fun i => (M * J i : ℕ)) v, residueBoxStrideValue T.eval u M x) =
      𝔼 x ∈ translatedIntegerBox
        (fun i => residueIndexLower (a i) (M * J i : ℕ) (v i))
        (fun i => residueIndexLength (a i) (b i) (M * J i : ℕ) (v i)),
        (T.affinePullback (residueStepMatrix J) (commonStrideIndex u M v)).eval x := by
  rw [residueBoxStride_expect a b M hM u v J hJ hv]
  apply Finset.expect_congr rfl
  intro x _
  rw [eval_affinePullback, integerAffineMap_residueStepMatrix]

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3

theorem scalarAffinePolynomial_comp {σ : Type*} (r₀ r₁ : ℚ) (h₀ h₁ : σ → ℚ) (i : σ) :
    MvPolynomial.aeval (scalarAffinePolynomial r₁ h₁) (scalarAffinePolynomial r₀ h₀ i) =
      scalarAffinePolynomial (r₀ * r₁) (fun j => r₀ * h₁ j + h₀ j) i := by
  simp only [scalarAffinePolynomial, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  ring

namespace RationalFilteredNilmanifold.Niltest

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem scalarAffinePullback_comp_orbit (T : D.Niltest (fun _ : σ => 1))
    (r₀ r₁ : ℚ) (h₀ h₁ : σ → ℚ) :
    ((T.scalarAffinePullback r₀ h₀).scalarAffinePullback r₁ h₁).orbit =
      (T.scalarAffinePullback (r₀ * r₁) (fun i => r₀ * h₁ i + h₀ i)).orbit := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.substitute (scalarAffinePolynomial r₁ h₁)
      (VectorPolynomial.substitute (scalarAffinePolynomial r₀ h₀) T.orbit.log) =
    VectorPolynomial.substitute (scalarAffinePolynomial (r₀ * r₁) (fun i => r₀ * h₁ i + h₀ i))
      T.orbit.log
  rw [VectorPolynomial.substitute_comp]
  simp only [scalarAffinePolynomial_comp]

theorem scalarAffinePullback_comp_orbit_of_eq (T : D.Niltest (fun _ : σ => 1))
    (r₀ r₁ a : ℚ) (h₀ h₁ shift : σ → ℚ) (hr : r₀ * a = r₁)
    (hh : ∀ i, r₀ * shift i + h₀ i = h₁ i) :
    ((T.scalarAffinePullback r₀ h₀).scalarAffinePullback a shift).orbit =
      (T.scalarAffinePullback r₁ h₁).orbit := by
  rw [T.scalarAffinePullback_comp_orbit, hr, funext hh]

theorem scalarAffinePullback_transition_orbit (T : D.Niltest (fun _ : σ => 1))
    (r₀ r₁ : ℚ) (h₀ h₁ : σ → ℚ) (hr₀ : r₀ ≠ 0) :
    ((T.scalarAffinePullback r₀ h₀).scalarAffinePullback (r₁ / r₀)
      (fun i => (h₁ i - h₀ i) / r₀)).orbit = (T.scalarAffinePullback r₁ h₁).orbit := by
  apply T.scalarAffinePullback_comp_orbit_of_eq
  · field_simp
  · intro i
    field_simp
    ring

theorem scalarAffinePullback_transition_factorization (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (r₀ r₁ : ℚ) (h₀ h₁ shift : σ → ℚ) {S H : σ → ℝ} {p q : ℝ} {M : ℕ}
    {U : LieSubalgebra ℚ D.filtration.AssociatedGraded}
    (h : D.filtration.SymbolFactorizationIn b ω hF S
      ((T.scalarAffinePullback r₀ h₀).symbol b ω hF) p M U)
    (a : ℤ) (m : ℕ) (ha : a ≠ 0) (hm : 0 < m)
    (hr : r₀ * ((a : ℚ) / m) = r₁) (hh : ∀ i, r₀ * shift i + h₀ i = h₁ i)
    (hS : ∀ i, 0 < S i) (hH : ∀ i, 0 < H i) (hq : 0 ≤ q)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / m : ℚ) : ℝ)| * H i) ≤ S i) :
    D.filtration.SymbolFactorizationIn b ω hF H
      ((T.scalarAffinePullback r₁ h₁).symbol b ω hF) (p + (s : ℝ) * q) (M * m ^ s) U := by
  have htransport := (T.scalarAffinePullback r₀ h₀).scalarAffinePullback_factorization
    b ω hF h a m ha hm shift hS hH hq hphysical
  have horbit := T.scalarAffinePullback_comp_orbit_of_eq r₀ r₁ ((a : ℚ) / m) h₀ h₁ shift hr hh
  have hsymbol :=
    ((T.scalarAffinePullback r₀ h₀).scalarAffinePullback ((a : ℚ) / m) shift).symbol_eq_of_orbit_eq
      (T.scalarAffinePullback r₁ h₁) horbit b ω hF
  rwa [hsymbol] at htransport

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem residue_refinement_offset_identity {σ : Type*}
    (u v : σ → ℤ) (M : ℕ) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (i : σ) :
    (M : ℚ) * (commonStrideIndex u M v i : ℚ) + (u i : ℚ) = (v i : ℚ) := by
  have h := congrFun (commonStridePoint_index_of_modEq u M v hv) i
  change u i + (M : ℤ) * commonStrideIndex u M v i = v i at h
  exact_mod_cast (show (M : ℤ) * commonStrideIndex u M v i + u i = v i by omega)

theorem commonStrideIndex_of_refinement {σ : Type*}
    (u v : σ → ℤ) {M N : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (x : σ → ℤ) :
    commonStrideIndex u M (commonStridePoint v N x) =
      fun i => ((N / M : ℕ) : ℤ) * x i + commonStrideIndex u M v i := by
  change commonStrideIndex u M (fun i => v i + (N : ℤ) * x i) = _
  have h := commonStrideIndex_residue_affine u v hM (fun _ : σ => N / M) hv x
  simpa only [Nat.mul_div_cancel' hMN, add_comm] using h

theorem residue_refinement_parameter_bounds {σ : Type*}
    (u v : σ → ℤ) {M N : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (A B : σ → ℝ)
    (hoffset : ∀ i, |(v i : ℝ) - (u i : ℝ)| ≤ (M : ℝ) * A i)
    (hspan : ∀ i, (N : ℝ) * B i ≤ (M : ℝ) * A i) :
    (∀ i, |(commonStrideIndex u M v i : ℝ)| ≤ A i) ∧
    (∀ i, |((N / M : ℕ) : ℝ)| * B i ≤ A i) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hscale : (M : ℝ) * (N / M : ℕ) = N := by exact_mod_cast Nat.mul_div_cancel' hMN
  constructor
  · intro i
    have hshift : (M : ℝ) * (commonStrideIndex u M v i : ℝ) = (v i : ℝ) - (u i : ℝ) := by
      have h := residue_refinement_offset_identity u v M hv i
      have hh : (M : ℝ) * (commonStrideIndex u M v i : ℝ) + (u i : ℝ) = (v i : ℝ) := by
        exact_mod_cast h
      linarith
    apply (mul_le_mul_iff_right₀ hMr).mp
    calc
      (M : ℝ) * |(commonStrideIndex u M v i : ℝ)| =
          |(M : ℝ) * (commonStrideIndex u M v i : ℝ)| := by rw [abs_mul, abs_of_pos hMr]
      _ = |(v i : ℝ) - (u i : ℝ)| := by rw [hshift]
      _ ≤ (M : ℝ) * A i := hoffset i
  · intro i
    apply (mul_le_mul_iff_right₀ hMr).mp
    calc
      (M : ℝ) * (|((N / M : ℕ) : ℝ)| * B i) = ((M : ℝ) * (N / M : ℕ)) * B i := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; ring
      _ = (N : ℝ) * B i := by rw [hscale]
      _ ≤ (M : ℝ) * A i := hspan i

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem scalarAffinePullback_refinement_orbit (T : D.Niltest (fun _ : σ => 1))
    (u v : σ → ℤ) {M N : ℕ} (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) :
    ((T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).scalarAffinePullback
      (N / M : ℕ) (fun i => (commonStrideIndex u M v i : ℚ))).orbit =
      (T.scalarAffinePullback (N : ℚ) (fun i => (v i : ℚ))).orbit := by
  apply T.scalarAffinePullback_comp_orbit_of_eq
  · exact_mod_cast Nat.mul_div_cancel' hMN
  · exact residue_refinement_offset_identity u v M hv

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem integerAffinePolynomial_residue_scalar {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : ℕ) (shift : σ → ℤ) :
    integerAffinePolynomial (residueStepMatrix (fun _ : σ => J)) shift =
      scalarAffinePolynomial (J : ℚ) (fun i => (shift i : ℚ)) := by
  funext i
  simp [integerAffinePolynomial, residueStepMatrix, scalarAffinePolynomial, apply_ite, ite_mul]

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}

theorem residue_scalar_affine_orbit (T : D.Niltest (fun _ : σ => 1))
    (J : ℕ) (shift : σ → ℤ) :
    (T.affinePullback (residueStepMatrix (fun _ : σ => J)) shift).orbit =
      (T.scalarAffinePullback (J : ℚ) (fun i => (shift i : ℚ))).orbit := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.substitute (integerAffinePolynomial (residueStepMatrix (fun _ : σ => J)) shift)
      T.orbit.log = VectorPolynomial.substitute (scalarAffinePolynomial (J : ℚ)
        (fun i => (shift i : ℚ))) T.orbit.log
  rw [integerAffinePolynomial_residue_scalar]

theorem residue_scalar_affine_symbol (T : D.Niltest (fun _ : σ => 1))
    (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (J : ℕ) (shift : σ → ℤ) :
    (T.affinePullback (residueStepMatrix (fun _ : σ => J)) shift).symbol D.basis ω hF =
      (T.scalarAffinePullback (J : ℚ) (fun i => (shift i : ℚ))).symbol D.basis ω hF :=
  (T.affinePullback (residueStepMatrix (fun _ : σ => J)) shift).symbol_eq_of_orbit_eq
    (T.scalarAffinePullback (J : ℚ) (fun i => (shift i : ℚ)))
    (T.residue_scalar_affine_orbit J shift) D.basis ω hF

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s e}

theorem scalarAffinePullback_residue_factorization (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {M₀ M₁ d n : ℕ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hd : 0 < d) (hdiv : M₀ ∣ M₁)
    (h₀ h₁ : σ → ℚ) {S A W : σ → ℝ} {p q : ℝ}
    {U : LieSubalgebra ℚ D.filtration.AssociatedGraded}
    (h : D.filtration.SymbolFactorizationIn b ω hF S
      ((T.scalarAffinePullback ((M₀ : ℚ) * d) h₀).symbol b ω hF) p n U)
    (hS : ∀ i, 0 < S i) (hA : ∀ i, 0 < A i) (hq : 0 ≤ q)
    (hold : ∀ i, Real.exp (-q) * W i ≤ ((M₀ : ℝ) * d) * S i)
    (hcurrent : ∀ i, (M₁ : ℝ) * A i ≤ W i) :
    D.filtration.SymbolFactorizationIn b ω hF A
      ((T.scalarAffinePullback (M₁ : ℚ) h₁).symbol b ω hF)
      (p + (s : ℝ) * q) (n * d ^ s) U := by
  let a : ℤ := (M₁ / M₀ : ℕ)
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact_mod_cast (residueTransitionNumerator_pos hM₁ hdiv).ne'
  apply T.scalarAffinePullback_transition_factorization b ω hF
    ((M₀ : ℚ) * d) (M₁ : ℚ) h₀ h₁ (fun i => (h₁ i - h₀ i) / ((M₀ : ℚ) * d))
    h a d ha hd
  · simpa only [a, Int.cast_natCast] using residueTransition_scale hdiv hd
  · intro i
    exact residueTransition_shift hM₀ hd (h₀ i) (h₁ i)
  · exact hS
  · exact hA
  · exact hq
  · intro i
    simpa only [a, Int.cast_natCast] using
      residueTransition_physical hM₀ hd hdiv (Real.exp_nonneg (-q)) (hold i) (hcurrent i)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

theorem physical_box_anchor_bounds {σ : Type*}
    (lo lo' u v : σ → ℤ) (N N' : σ → ℕ)
    (hu : ∀ i, lo i ≤ u i ∧ u i < lo i + N i)
    (hsub : ∀ i, lo i ≤ lo' i ∧ lo' i + N' i ≤ lo i + N i)
    (hv : ∀ i, lo' i ≤ v i ∧ v i < lo' i + N' i) :
    (∀ i, |(v i : ℝ) - (u i : ℝ)| ≤ (N i : ℝ)) ∧
    (∀ i, N' i ≤ N i) := by
  constructor
  · intro i
    have hleft : -(N i : ℤ) ≤ v i - u i := by
      have := hu i
      have := hsub i
      have := hv i
      omega
    have hright : v i - u i ≤ (N i : ℤ) := by
      have := hu i
      have := hsub i
      have := hv i
      omega
    exact abs_le.mpr ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩
  · intro i
    have := hsub i
    omega

theorem anchored_residue_refinement_bounds {σ : Type*}
    (lo lo' u v : σ → ℤ) (N N' : σ → ℕ) {M M' : ℕ}
    (hM : 0 < M) (hM' : 0 < M') (hdiv : M ∣ M')
    (hcompat : ∀ i, v i ≡ u i [ZMOD (M : ℤ)])
    (hu : ∀ i, lo i ≤ u i ∧ u i < lo i + N i)
    (hsub : ∀ i, lo i ≤ lo' i ∧ lo' i + N' i ≤ lo i + N i)
    (hv : ∀ i, lo' i ≤ v i ∧ v i < lo' i + N' i)
    (hN' : ∀ i, 0 < N' i) :
    let A : σ → ℝ := fun i => (N i : ℝ) / M
    let B : σ → ℝ := fun i => (N' i : ℝ) / M'
    (∀ i, 0 < B i) ∧
    (∀ i, |(commonStrideIndex u M v i : ℝ)| ≤ A i) ∧
    (∀ i, |((M' / M : ℕ) : ℝ)| * B i ≤ A i) ∧
    (∀ i, (v i : ℝ) - (M' : ℝ) * B i ≤ (lo' i : ℝ) ∧
      (lo' i : ℝ) + (N' i : ℝ) ≤ (v i : ℝ) + (M' : ℝ) * B i) := by
  intro A B
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM'r : (0 : ℝ) < M' := by exact_mod_cast hM'
  have hmul : ∀ i, (M : ℝ) * A i = (N i : ℝ) := by
    intro i
    dsimp only [A]
    field_simp
  have hmul' : ∀ i, (M' : ℝ) * B i = (N' i : ℝ) := by
    intro i
    dsimp only [B]
    field_simp
  obtain ⟨hoffset, hlength⟩ := physical_box_anchor_bounds lo lo' u v N N' hu hsub hv
  have hparams := residue_refinement_parameter_bounds u v hM hdiv hcompat A B
    (fun i => by simpa only [hmul] using hoffset i)
    (fun i => by simpa only [hmul, hmul'] using (show (N' i : ℝ) ≤ (N i : ℝ) by exact_mod_cast hlength i))
  refine ⟨fun i => div_pos (by exact_mod_cast hN' i) hM'r, hparams.1, hparams.2, ?_⟩
  intro i
  rw [hmul']
  have hlow : (lo' i : ℝ) ≤ (v i : ℝ) := by exact_mod_cast (hv i).1
  have hhigh : (v i : ℝ) < (lo' i : ℝ) + (N' i : ℝ) := by exact_mod_cast (hv i).2
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem eval_commonStride_rebase (T : D.Niltest (fun _ : σ => 1))
    (u v : σ → ℤ) {M N : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (x : σ → ℤ)
    (hx : ∀ i, x i ≡ v i [ZMOD (N : ℤ)]) :
    T.eval (commonStrideIndex u M x) =
      (T.scalarAffinePullback (N / M : ℕ) (fun i => (commonStrideIndex u M v i : ℚ))).eval
        (commonStrideIndex v N x) := by
  have hindex := commonStrideIndex_of_refinement u v hM hMN hv (commonStrideIndex v N x)
  rw [commonStridePoint_index_of_modEq v N x hx] at hindex
  have heval := T.scalarAffinePullback_eval_integer ((N / M : ℕ) : ℤ)
    (commonStrideIndex u M v) (commonStrideIndex v N x)
  calc
    T.eval (commonStrideIndex u M x) =
        T.eval (fun i => ((N / M : ℕ) : ℤ) * commonStrideIndex v N x i + commonStrideIndex u M v i) :=
      congrArg T.eval hindex
    _ = _ := by simpa only [Int.cast_natCast] using heval.symm

theorem residueBoxStride_rebase [Fintype σ] [DecidableEq σ]
    (T : D.Niltest (fun _ : σ => 1)) (lo hi r z u v : σ → ℤ)
    {M N : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)])
    (hz : ∀ i (x : ℤ), x ≡ z i [ZMOD r i] → x ≡ v i [ZMOD (N : ℤ)]) :
    (𝔼 x : IntegerResidueBox lo hi r z, residueBoxStrideValue T.eval u M x) =
      𝔼 x : IntegerResidueBox lo hi r z,
        residueBoxStrideValue
          (T.scalarAffinePullback (N / M : ℕ) (fun i => (commonStrideIndex u M v i : ℚ))).eval v N x := by
  apply Finset.expect_congr rfl
  intro x _
  exact T.eval_commonStride_rebase u v hM hMN hv (fun i => (x i).val)
    (fun i => hz i (x i).val (Finset.mem_filter.mp (x i).property).2)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealFirstCoefficientBasis
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realShiftedCoefficient_eq_span (w : σ → ℕ) (k : ℕ) :
    F.realShiftedCoefficientSubmodule w k = Submodule.span ℝ
      ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ ''
        {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}) := by
  change (F.shiftedPolynomialIdeal w k).toSubmodule.baseChange ℝ = _
  rw [F.shiftedPolynomialIdeal_eq_span_monomialBasis b ω hF,
    Submodule.baseChange_span, Set.image_image]
  congr 2
  funext z
  exact (Basis.baseChange_apply ℝ (F.adaptedMonomialBasis b ω hF w) z).symm

noncomputable def realShiftedMonomialBasis (w : σ → ℕ) (k : ℕ) :
    Basis (ShiftedMonomialIndex w ω k) ℝ (F.realShiftedCoefficientSubmodule w k) :=
  supportedSubmoduleBasis ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ)
    (F.realShiftedCoefficientSubmodule w k)
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    (F.realShiftedCoefficient_eq_span b ω hF w k)

@[simp] theorem realShiftedMonomialBasis_coe (w : σ → ℕ) (k : ℕ) (z : ShiftedMonomialIndex w ω k) :
    (F.realShiftedMonomialBasis b ω hF w k z : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) =
      (F.adaptedMonomialBasis b ω hF w).baseChange ℝ z.val :=
  supportedSubmoduleBasis_coe ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ)
    (F.realShiftedCoefficientSubmodule w k)
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    (F.realShiftedCoefficient_eq_span b ω hF w k) z

theorem realShiftedMonomialBasis_repr (w : σ → ℕ) (k : ℕ)
    (x : F.realShiftedCoefficientSubmodule w k) (z : ShiftedMonomialIndex w ω k) :
    (F.realShiftedMonomialBasis b ω hF w k).repr x z =
      ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr x.val z.val :=
  supportedSubmoduleBasis_repr ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ)
    (F.realShiftedCoefficientSubmodule w k)
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    (F.realShiftedCoefficient_eq_span b ω hF w k) x z

theorem realShiftedCoefficient_next_eq_span (w : σ → ℕ) (k : ℕ) :
    (F.realShiftedCoefficientSubmodule w (k + 1)).comap (F.realShiftedCoefficientSubmodule w k).subtype =
      Submodule.span ℝ (F.realShiftedMonomialBasis b ω hF w k ''
        {z | Finsupp.weight w z.val.val.1 + (k + 1) ≤ ω z.val.val.2}) := by
  have hP := F.realShiftedCoefficient_eq_span b ω hF w k
  have hQ := F.realShiftedCoefficient_eq_span b ω hF w (k + 1)
  have hdata := supportedSubmoduleBasis_comap_span
    ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ)
    (F.realShiftedCoefficientSubmodule w k) (F.realShiftedCoefficientSubmodule w (k + 1))
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    {z | Finsupp.weight w z.val.1 + (k + 1) ≤ ω z.val.2} hP hQ
  exact hdata

noncomputable def realFirstCoefficientBasis (w : σ → ℕ) :
    Basis (FirstCoefficientIndex w ω) ℝ (F.RealFirstCoefficientModule w) :=
  (supportedQuotientBasis (F.realShiftedMonomialBasis b ω hF w 1)
    ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype)
    {z | Finsupp.weight w z.val.val.1 + 2 ≤ ω z.val.val.2}
    (F.realShiftedCoefficient_next_eq_span b ω hF w 1)).reindex (firstCoefficientSurvivorEquiv w ω)

@[simp] theorem realFirstCoefficientBasis_apply (w : σ → ℕ) (z : FirstCoefficientIndex w ω) :
    F.realFirstCoefficientBasis b ω hF w z =
      F.realFirstCoefficientMap w
        (F.realShiftedMonomialBasis b ω hF w 1 ((firstCoefficientSurvivorEquiv w ω).symm z).val) := by
  rw [realFirstCoefficientBasis, Basis.reindex_apply, supportedQuotientBasis_apply]
  rfl

theorem realFirstCoefficientBasis_repr_map (w : σ → ℕ)
    (x : F.realShiftedCoefficientSubmodule w 1) (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientMap w x) z =
      ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr x.val
        ((firstCoefficientSurvivorEquiv w ω).symm z).val.val := by
  rw [realFirstCoefficientBasis, Basis.repr_reindex_apply]
  change (supportedQuotientBasis _ _ _ _).repr
    (((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype).mkQ x) _ = _
  rw [supportedQuotientBasis_repr_mk, F.realShiftedMonomialBasis_repr]

theorem realFirstCoefficientBasis_polynomial_coordinate (w : σ → ℕ)
    (x : F.realShiftedCoefficientSubmodule w 1) (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientMap w x) z =
      (b.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap w x.val) z.val.1) z.val.2 := by
  rw [F.realFirstCoefficientBasis_repr_map]
  exact (F.realAdaptedPolynomialTensor_coordinates w b ω hF x.val
    ((firstCoefficientSurvivorEquiv w ω).symm z).val.val).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateDerivativeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]

theorem directionalDerivative_single_coordinate (f : L →ₗ[ℚ] ℝ)
    (p : VectorPolynomial σ ℚ L) (i : σ) (α : σ →₀ ℕ) :
    f (coefficients (directionalDerivative (Pi.single i 1) p) α) =
      (α i + 1 : ℝ) * f (coefficients p (α + Finsupp.single i 1)) := by
  rw [directionalDerivative_coordinate]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem directionalDerivative_single_scaled_bound
    (f : L →ₗ[ℚ] ℝ) (p : VectorPolynomial σ ℚ L)
    (d : ℕ) (hdegree : ∀ (β : σ →₀ ℕ) (i : σ), d < β i → f (coefficients p β) = 0)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ β, |f (coefficients p β)| ≤ M / monomialScale T β) (i : σ) (α : σ →₀ ℕ) :
    |f (coefficients (directionalDerivative (Pi.single i 1) p) α)| ≤
      ((d : ℝ) * M / T i) / monomialScale T α := by
  rw [directionalDerivative_single_coordinate]
  by_cases hd : d < α i + 1
  · rw [hdegree _ i (by simpa using hd), mul_zero, abs_zero]
    exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hM) (hT i).le)
      (monomialScale_pos T hT α).le
  · have hdi : (α i + 1 : ℝ) ≤ d := by exact_mod_cast Nat.le_of_not_gt hd
    have hscale : monomialScale T (α + Finsupp.single i 1) = monomialScale T α * T i := by
      rw [monomialScale_add]
      simp [monomialScale]
    have hcoef := hp (α + Finsupp.single i 1)
    rw [hscale] at hcoef
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α i + 1)]
    calc
      _ ≤ (d : ℝ) * (M / (monomialScale T α * T i)) :=
        mul_le_mul hdi hcoef (abs_nonneg _) (Nat.cast_nonneg d)
      _ = _ := by ring

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem realAdaptedDirectionalDerivative_single_bound
    {σ ι L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T M x) (i : σ) :
    F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T ((s : ℝ) * M / T i)
      (F.realAdaptedDirectionalDerivative (Pi.single i 1) x) := by
  have hp := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1) T hT hM
    (⟨x⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp hx
  intro z
  rw [← F.realAdaptedPolynomialTensor_coordinates (fun _ => 1) b ω hF,
    F.realAdaptedDirectionalDerivative_polynomial]
  let f := ((b.baseChange ℝ).coord z.val.2).restrictScalars ℚ
  have hdegree : ∀ (β : σ →₀ ℕ) (j : σ), s < β j →
      f (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) β) = 0 := by
    intro β j hj
    have hβ := Finsupp.le_weight (fun _ : σ => 1) (s := j) (by decide) β
    have hi := F.adaptedBasis_weight_le_step b ω hF z.val.2
    have hni : ¬Finsupp.weight (fun _ : σ => 1) β ≤ ω z.val.2 := by omega
    exact (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp
      ((F.realification.adapted_iff_coefficients (fun _ => 1) _).mp
        (F.realAdaptedPolynomialMap_adapted (fun _ => 1) x) β) z.val.2 hni
  exact directionalDerivative_single_scaled_bound f
    (F.realAdaptedPolynomialMap (fun _ => 1) x) s hdegree T hT M hM
    (fun β => hp β z.val.2) i z.val.1

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedNativeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

theorem normalizedRelativeSubmodule_lie_mem (a p : F.adaptedLieSubalgebra w)
    (hp : p ∈ F.normalizedRelativeSubmodule w) :
    ⁅a, p⁆ ∈ F.normalizedRelativeSubmodule w := by
  refine ⟨(F.shiftedAdaptedIdeal w).lie_mem hp.1, ?_⟩
  change coefficients ⁅a.val, p.val⁆ 0 ∈ F.layer 2
  rw [← eval_zero_eq_coefficient]
  change evalLie (0 : σ → ℚ) ⁅a.val, p.val⁆ ∈ F.layer 2
  rw [LieHom.map_lie]
  apply (F.layerIdeal 2).lie_mem
  change eval (fun _ : σ => 0) p.val ∈ F.layer 2
  rw [eval_zero_eq_coefficient]
  exact hp.2

noncomputable def normalizedRelativeIdeal : LieIdeal ℚ (F.adaptedLieSubalgebra w) :=
  { F.normalizedRelativeSubmodule w with
    lie_mem := fun {a p} hp => F.normalizedRelativeSubmodule_lie_mem w a p hp }

theorem normalizedRelativeSubmodule_adjoint_mem (g : (F.adaptedPolynomialFiltration w).Group)
    (p : F.normalizedRelativeSubmodule w) :
    dualAdjoint g p.val ∈ F.normalizedRelativeSubmodule w :=
  dualAdjoint_mem_ideal (F.normalizedRelativeIdeal w) g p.val p.property

theorem relativeSquareLift_lie (hw : ∀ i, 0 < w i)
    (a : F.adaptedLieSubalgebra w) (p : F.normalizedRelativeSubmodule w) :
    F.relativeSquareLift w hw ⟨⁅a, p.val⁆, F.normalizedRelativeSubmodule_lie_mem w a p.val p.property⟩ =
      ⁅F.squareDiagonalPolynomialMap w a, F.relativeSquareLift w hw p⁆ := by
  apply F.square_polynomial_ext w
  · rw [F.squareFstPolynomialMap_relative, LieHom.map_lie,
      F.squareFstPolynomialMap_diagonal, F.squareFstPolynomialMap_relative]
  · rw [F.squareSndPolynomialMap_relative, LieHom.map_lie,
      F.squareSndPolynomialMap_relative, lie_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

noncomputable def realLinearCoordinateLift (σ : M →ₗ[ℚ] L)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM)) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) :=
  ⟨σ.baseChange ℝ g.coord⟩

@[simp] theorem realLinearCoordinateLift_coord (σ : M →ₗ[ℚ] L)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM)) :
    (realLinearCoordinateLift (hL := hL) (hM := hM) σ g).coord = σ.baseChange ℝ g.coord := rfl

theorem exists_controlled_fast_lift {ι κ μ δ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hM : LieModule.lowerCentralSeries ℚ M M t = ⊥)
    (e : Basis ι ℚ L) (f : Basis μ ℚ M) (c : ι → δ) (r : μ → δ)
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    (hU : BasisBlockInvariant e c U.toSubmodule)
    (φ : L →ₗ⁅ℚ⁆ M) (hblock : ∀ i j, r i ≠ c j → f.repr (φ (e j)) i = 0)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ j i, RationalHeightLE (e.repr (v j) i) H)
    (hφ : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (ι ⊕ μ) : ℝ) ≤ p)
    (hcols : ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := (p + 2) ^ 10
    ∃ (σ : M →ₗ[ℚ] L) (m : ℕ),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((q + 2) ^ 36) ∧ l ∣ m ∧
      (∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM),
        g ∈ realificationSubgroup (hnil := hM) (U.map φ) →
          realLinearCoordinateLift (hL := hL) (hM := hM) σ g ∈ realificationSubgroup (hnil := hL) U ∧
          realificationMap (hnil := hL) (hM := hM) φ (realLinearCoordinateLift (hL := hL) (hM := hM) σ g) = g) ∧
      (∀ (W : δ → ℝ), (∀ d, 0 < W d) → ∀ (B : ℝ), 0 ≤ B →
        ∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM),
          (∀ i, |(f.baseChange ℝ).equivFun g.coord i| ≤ B / W (r i)) →
            ∀ i, |(e.baseChange ℝ).equivFun (realLinearCoordinateLift (hL := hL) (hM := hM) σ g).coord i| ≤
              Real.exp ((q + 2) ^ 18) * B / W (c i)) ∧
      (∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM),
        (f.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (realLinearCoordinateLift (hL := hL) (hM := hM) σ g).coord ∈
            realDenominatorGrid m) := by
  obtain ⟨σ, m, hm, hmp, hlm, _, hsolve, hslow, hgrid⟩ :=
    exists_controlled_linear_subspace_lift e f c r U.toSubmodule v hspan hU φ.toLinearMap hblock
      hH hl hv hφ hp hrows hcols hHp hlp
  refine ⟨σ, m, hm, hmp, hlm, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨hmem, hproj⟩ := hsolve g.coord hg
    exact ⟨hmem, NilpotentLieBCHGroup.ext hproj⟩
  · intro W hW B hB g hg
    exact hslow W hW B hB g.coord hg
  · intro g hg
    exact hgrid g.coord hg

theorem synchronize_with_linear_fast_lift (U : LieSubalgebra ℚ L) (φ : L →ₗ⁅ℚ⁆ M)
    (σ : M →ₗ[ℚ] L)
    (hσ : ∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM),
      g ∈ realificationSubgroup (hnil := hM) (U.map φ) →
        realLinearCoordinateLift (hL := hL) (hM := hM) σ g ∈ realificationSubgroup (hnil := hL) U ∧
        realificationMap (hnil := hL) (hM := hM) φ (realLinearCoordinateLift (hL := hL) (hM := hM) σ g) = g)
    (E P R : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL))
    (A D : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM))
    (hP : P ∈ realificationSubgroup (hnil := hL) U)
    (hleft : A⁻¹ * realificationMap (hnil := hL) (hM := hM) φ E ∈ realificationSubgroup (hnil := hM) (U.map φ))
    (hright : realificationMap (hnil := hL) (hM := hM) φ R * D⁻¹ ∈ realificationSubgroup (hnil := hM) (U.map φ)) :
    let a := realLinearCoordinateLift (hL := hL) (hM := hM) σ (A⁻¹ * realificationMap (hnil := hL) (hM := hM) φ E)
    let d := realLinearCoordinateLift (hL := hL) (hM := hM) σ (realificationMap (hnil := hL) (hM := hM) φ R * D⁻¹)
    (E * a⁻¹) * (a * P * d) * (d⁻¹ * R) = E * P * R ∧
      a * P * d ∈ realificationSubgroup (hnil := hL) U ∧
      realificationMap (hnil := hL) (hM := hM) φ (E * a⁻¹) = A ∧ realificationMap (hnil := hL) (hM := hM) φ (d⁻¹ * R) = D ∧
      realificationMap (hnil := hL) (hM := hM) φ (a * P * d) = A⁻¹ * realificationMap (hnil := hL) (hM := hM) φ (E * P * R) * D⁻¹ := by
  obtain ⟨ha, haq⟩ := hσ _ hleft
  obtain ⟨hd, hdq⟩ := hσ _ hright
  exact synchronize_splitting_projection (realificationMap (hnil := hL) (hM := hM) φ) (realificationSubgroup (hnil := hL) U)
    E P R _ _ A D hP ha hd haq hdq

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def reducedSquareRealSymbolHom :
    F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w →*
      F.quotientTop.RealPolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := F.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w) (F.reducedSquareSndSymbolMap w)

noncomputable def reducedSquareRealLinearLift
    (S : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
    (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w := ⟨S.baseChange ℝ g.coord⟩

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]

theorem exists_controlled_reduced_fast_lift {κ : Type*} [Fintype κ]
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U.toSubmodule)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ j i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hrows : (Fintype.card (ReducedSquareSymbolIndex s w ω ⊕ QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hcols : ((Fintype.card (ReducedSquareSymbolIndex s w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    let q := (p + 2) ^ 10
    ∃ (S : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
      (m : ℕ), 0 < m ∧ (m : ℝ) ≤ Real.exp ((q + 2) ^ 36) ∧ l ∣ m ∧
      (∀ g : F.quotientTop.RealPolynomialSymbolGroup w,
        g.coord ∈ realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
          (F.reducedSquareRealLinearLift w S g).coord ∈ realificationLieSubalgebra U ∧
          F.reducedSquareRealSymbolHom w (F.reducedSquareRealLinearLift w S g) = g) ∧
      (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ (B : ℝ), 0 ≤ B →
        ∀ g : F.quotientTop.RealPolynomialSymbolGroup w,
          F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
            (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T B g →
          F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
            (Real.exp ((q + 2) ^ 18) * B) (F.reducedSquareRealLinearLift w S g)) ∧
      (∀ g : F.quotientTop.RealPolynomialSymbolGroup w,
        F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l g →
        F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w m
          (F.reducedSquareRealLinearLift w S g)) := by
  obtain ⟨S, m, hm, hmp, hlm, hsolve, hslow, hgrid⟩ :=
    NilpotentLieBCHGroup.exists_controlled_fast_lift
      (F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.reducedSquareSymbolBasis e ω hF w) (F.quotientTopSymbolBasis e ω hF w)
      (fun z => z.val.1) (fun z => z.val.1) U v hspan hU (F.reducedSquareSndSymbolMap w)
      (fun i j hij => F.reducedSquareSndSymbolMap_monomial_blocks e ω hF w j i hij)
      hH hl hv (fun i j => (F.reducedSquareSndSymbolMap_basis_height e ω hF w j i).mono hH)
      hp hrows hcols hHp hlp
  refine ⟨S, m, hm, hmp, hlm, ?_, ?_, ?_⟩
  · intro g hg
    exact hsolve g hg
  · intro T hT B hB g hg
    exact hslow (monomialScale T) (monomialScale_pos T hT) B hB g hg
  · intro g hg
    exact hgrid g hg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

theorem reducedSquareRealSymbolKernel_eq :
    (F.reducedSquareSndSymbolMap w).ker.toSubmodule.baseChange ℝ =
      LinearMap.ker ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ) :=
  realification_ker (F.reducedSquareSndSymbolMap w).toLinearMap

theorem reducedSquareRealSymbolKernel_lie_eq_zero (hw : ∀ i, 0 < w i)
    {x y : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hx : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ x = 0)
    (hy : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ y = 0) :
    ⁅x, y⁆ = 0 := by
  have hx' : x ∈ (F.reducedSquareSndSymbolMap w).ker.toSubmodule.baseChange ℝ := by
    rw [F.reducedSquareRealSymbolKernel_eq]
    exact hx
  have hy' : y ∈ (F.reducedSquareSndSymbolMap w).ker.toSubmodule.baseChange ℝ := by
    rw [F.reducedSquareRealSymbolKernel_eq]
    exact hy
  have hh := lie_mem_real_baseChange (F.reducedSquareSndSymbolMap w).ker.toSubmodule
    (F.reducedSquareSndSymbolMap w).ker.toSubmodule ⊥
    (fun a ha b hb => (Submodule.mem_bot ℚ).mpr
      (F.reducedSquareSndSymbolKernel_lie_eq_zero w hw ha hb)) hx' hy'
  simpa only [Submodule.baseChange_bot, Submodule.mem_bot] using hh

theorem reducedSquareRealSymbolKernel_bch (hw : ∀ i, 0 < w i)
    {x y : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hx : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ x = 0)
    (hy : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ y = 0) :
    lieBCH s x y = x + y :=
  lieBCH_eq_add_of_lie_eq_zero
    (realification_lowerCentralSeries_eq_bot
      (F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w))
    (F.reducedSquareRealSymbolKernel_lie_eq_zero w hw hx hy)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def reducedSquareRealDiagonalHom :
    F.quotientTop.RealPolynomialSymbolGroup w →*
      F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w :=
  realificationMap
    (hnil := F.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.reducedSquareDiagonalSymbolMap w)

@[simp] theorem reducedSquareRealSymbolHom_diagonal (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    F.reducedSquareRealSymbolHom w (F.reducedSquareRealDiagonalHom w g) = g := by
  have h : (F.reducedSquareSndSymbolMap w).toLinearMap.comp
      (F.reducedSquareDiagonalSymbolMap w).toLinearMap = LinearMap.id := by
    ext x
    exact F.reducedSquareSndSymbolMap_diagonal w x
  have hr := congrArg (fun f : F.quotientTop.PolynomialSymbol w →ₗ[ℚ]
    F.quotientTop.PolynomialSymbol w => f.baseChange ℝ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hr
  apply NilpotentLieBCHGroup.ext
  exact DFunLike.congr_fun hr g.coord

noncomputable def reducedSquareRealRelativePart
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w :=
  splitRelativePart (F.reducedSquareRealSymbolHom w) (F.reducedSquareRealDiagonalHom w) g

@[simp] theorem reducedSquareRealRelativePart_projection
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.reducedSquareRealSymbolHom w (F.reducedSquareRealRelativePart w g) = 1 :=
  splitRelativePart_projection _ _ (F.reducedSquareRealSymbolHom_diagonal w) g

theorem reducedSquareRealRelativePart_coord_kernel
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
      (F.reducedSquareRealRelativePart w g).coord = 0 :=
  congrArg NilpotentLieBCHGroup.coord (F.reducedSquareRealRelativePart_projection w g)

theorem reducedSquareRealRelativePart_factorization
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.reducedSquareRealRelativePart w g *
      F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g) = g :=
  splitRelativePart_factorization _ _ g

theorem reducedSquareRealRelativePart_mul
    (g h : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.reducedSquareRealRelativePart w (g * h) = F.reducedSquareRealRelativePart w g *
      (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g) *
        F.reducedSquareRealRelativePart w h *
        (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g))⁻¹) :=
  splitRelativePart_mul _ _ g h

theorem reducedSquareRealRelativePart_mul_coord (hw : ∀ i, 0 < w i)
    (g h : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    (F.reducedSquareRealRelativePart w (g * h)).coord =
      (F.reducedSquareRealRelativePart w g).coord +
      (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g) *
        F.reducedSquareRealRelativePart w h *
        (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g))⁻¹).coord := by
  have hk : F.reducedSquareRealSymbolHom w
      (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g) *
        F.reducedSquareRealRelativePart w h *
        (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w g))⁻¹) = 1 := by
    simp only [map_mul, map_inv, F.reducedSquareRealSymbolHom_diagonal,
      F.reducedSquareRealRelativePart_projection, mul_one, mul_inv_cancel]
  rw [F.reducedSquareRealRelativePart_mul, coord_mul]
  exact F.reducedSquareRealSymbolKernel_bch w hw
    (F.reducedSquareRealRelativePart_coord_kernel w g) (congrArg NilpotentLieBCHGroup.coord hk)

theorem reducedSquareRealRelative_same_diagonal_mod_kernel (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    {g h : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w}
    (hg : g.coord ∈ realificationLieSubalgebra U) (hh : h.coord ∈ realificationLieSubalgebra U)
    (hproj : F.reducedSquareRealSymbolHom w g = F.reducedSquareRealSymbolHom w h) :
    (F.reducedSquareRealRelativePart w g).coord - (F.reducedSquareRealRelativePart w h).coord ∈
      (F.reducedSquareFastRelativeSubmodule w U).baseChange ℝ := by
  have hpair := splitRelativePart_pair_mem (F.reducedSquareRealSymbolHom w)
    (F.reducedSquareRealDiagonalHom w) (F.reducedSquareRealSymbolHom_diagonal w)
    (realificationSubgroup
      (hnil := F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w) U)
    hg hh hproj
  have hneg : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
      (-(F.reducedSquareRealRelativePart w h).coord) = 0 := by
    rw [map_neg, F.reducedSquareRealRelativePart_coord_kernel, neg_zero]
  have he : (F.reducedSquareRealRelativePart w g * (F.reducedSquareRealRelativePart w h)⁻¹).coord =
      (F.reducedSquareRealRelativePart w g).coord - (F.reducedSquareRealRelativePart w h).coord := by
    rw [coord_mul, coord_inv, F.reducedSquareRealSymbolKernel_bch w hw
      (F.reducedSquareRealRelativePart_coord_kernel w g) hneg, sub_eq_add_neg]
  change _ ∈ (U.toSubmodule ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule).baseChange ℝ
  rw [realification_inf, F.reducedSquareRealSymbolKernel_eq]
  constructor
  · have hm : (F.reducedSquareRealRelativePart w g * (F.reducedSquareRealRelativePart w h)⁻¹).coord ∈
        realificationLieSubalgebra U := hpair.1
    rwa [he] at hm
  · change (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
      ((F.reducedSquareRealRelativePart w g).coord - (F.reducedSquareRealRelativePart w h).coord) = 0
    rw [map_sub, F.reducedSquareRealRelativePart_coord_kernel,
      F.reducedSquareRealRelativePart_coord_kernel, sub_self]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

noncomputable def realReducedRelativeSquareSymbolMap :
    (ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) →ₗ[ℝ]
      (ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w) :=
  (F.reducedRelativeSquareSymbolMap w hw).baseChange ℝ

theorem realReducedRelativeSquareSymbolMap_range :
    LinearMap.range (F.realReducedRelativeSquareSymbolMap w hw) =
      LinearMap.ker ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ) := by
  have h := realification_map (⊤ : Submodule ℚ (F.normalizedRelativeSubmodule w))
    (F.reducedRelativeSquareSymbolMap w hw)
  simp only [Submodule.map_top, Submodule.baseChange_top] at h
  change LinearMap.range ((F.reducedRelativeSquareSymbolMap w hw).baseChange ℝ) = _
  rw [← h, F.reducedRelativeSquareSymbolMap_range, F.reducedSquareRealSymbolKernel_eq]

@[simp] theorem realReducedRelativeSquareSymbolMap_projection
    (p : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
      (F.realReducedRelativeSquareSymbolMap w hw p) = 0 := by
  have h : F.realReducedRelativeSquareSymbolMap w hw p ∈
      LinearMap.range (F.realReducedRelativeSquareSymbolMap w hw) := ⟨p, rfl⟩
  rw [F.realReducedRelativeSquareSymbolMap_range] at h
  exact h

theorem reducedSquareRealRelativePart_exists_preimage
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    ∃ p : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w,
      F.realReducedRelativeSquareSymbolMap w hw p = (F.reducedSquareRealRelativePart w g).coord := by
  change (F.reducedSquareRealRelativePart w g).coord ∈
    LinearMap.range (F.realReducedRelativeSquareSymbolMap w hw)
  rw [F.realReducedRelativeSquareSymbolMap_range]
  exact F.reducedSquareRealRelativePart_coord_kernel w g

theorem reducedSquareRealRelativePart_of_factors
    (k : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (x : F.quotientTop.RealPolynomialSymbolGroup w)
    (hk : F.reducedSquareRealSymbolHom w k = 1) :
    F.reducedSquareRealRelativePart w (k * F.reducedSquareRealDiagonalHom w x) = k := by
  change (k * F.reducedSquareRealDiagonalHom w x) *
    (F.reducedSquareRealDiagonalHom w
      (F.reducedSquareRealSymbolHom w (k * F.reducedSquareRealDiagonalHom w x)))⁻¹ = k
  rw [map_mul, F.reducedSquareRealSymbolHom_diagonal, hk, one_mul]
  group

include hw in
theorem reducedSquareRealRelativePart_triple_coord
    (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    (F.reducedSquareRealRelativePart w (E * P * R)).coord =
      (F.reducedSquareRealRelativePart w E).coord +
        (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w E) *
          F.reducedSquareRealRelativePart w P *
            (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w E))⁻¹).coord +
        (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w (E * P)) *
          F.reducedSquareRealRelativePart w R *
            (F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w (E * P)))⁻¹).coord := by
  rw [F.reducedSquareRealRelativePart_mul_coord w hw (E * P) R,
    F.reducedSquareRealRelativePart_mul_coord w hw E P]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem realNormalizedFirstCoefficientMap_ker :
    LinearMap.ker (F.realNormalizedFirstCoefficientMap w) =
      LinearMap.ker (F.realReducedRelativeSquareSymbolMap w hw) := by
  have hk : LinearMap.ker ((F.normalizedFirstCoefficientMap w).baseChange ℝ) =
      LinearMap.ker ((F.reducedRelativeSquareSymbolMap w hw).baseChange ℝ) := by
    rw [← realification_ker, ← realification_ker, F.normalizedFirstCoefficientMap_ker w hw]
  ext x
  change F.firstCoefficientRealEquiv w ((F.normalizedFirstCoefficientMap w).baseChange ℝ x) = 0 ↔
    (F.reducedRelativeSquareSymbolMap w hw).baseChange ℝ x = 0
  rw [LinearEquiv.map_eq_zero_iff]
  exact SetLike.ext_iff.mp hk x

noncomputable def realFirstCoefficientRelativeRangeEquiv :
    LinearMap.range (F.realNormalizedFirstCoefficientMap w) ≃ₗ[ℝ]
      LinearMap.range (F.realReducedRelativeSquareSymbolMap w hw) :=
  commonKernelRangeEquiv _ _ (F.realNormalizedFirstCoefficientMap_ker w hw)

theorem realFirstCoefficientRelativeRangeEquiv_apply (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    (F.realFirstCoefficientRelativeRangeEquiv w hw
      ⟨F.realNormalizedFirstCoefficientMap w x, ⟨x, rfl⟩⟩ :
        ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w) =
      F.realReducedRelativeSquareSymbolMap w hw x :=
  commonKernelRangeEquiv_apply _ _ _ x

noncomputable def realFirstCoefficientRelativeEquiv :
    LinearMap.ker (F.realFirstCoefficientHorizontal w) ≃ₗ[ℝ]
      LinearMap.ker ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ) :=
  commonKernelSubmoduleEquiv (F.realNormalizedFirstCoefficientMap w)
    (F.realReducedRelativeSquareSymbolMap w hw)
    (LinearMap.ker (F.realFirstCoefficientHorizontal w))
    (LinearMap.ker ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ))
    (F.realNormalizedFirstCoefficientMap_ker w hw)
    (F.realNormalizedFirstCoefficientMap_range w)
    (F.realReducedRelativeSquareSymbolMap_range w hw)

theorem realFirstCoefficientRelativeEquiv_apply (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hx : F.realNormalizedFirstCoefficientMap w x ∈ LinearMap.ker (F.realFirstCoefficientHorizontal w)) :
    (F.realFirstCoefficientRelativeEquiv w hw ⟨F.realNormalizedFirstCoefficientMap w x, hx⟩ :
      ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w) =
      F.realReducedRelativeSquareSymbolMap w hw x :=
  commonKernelSubmoduleEquiv_apply (F.realNormalizedFirstCoefficientMap w)
    (F.realReducedRelativeSquareSymbolMap w hw) _ _ _ _ _ x hx

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def adaptedReducedSymbolMap :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.quotientTop.PolynomialSymbol w :=
  (F.quotientTopSymbolMap w).comp (F.polynomialSymbolMap w)

noncomputable def adaptedReducedRealSymbolHom :
    F.RealAdaptedPolynomialGroup w →* F.quotientTop.RealPolynomialSymbolGroup w :=
  realificationMap
    (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := F.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.adaptedReducedSymbolMap w)

noncomputable def realNormalizedRelativeAdjoint (g : F.RealAdaptedPolynomialGroup w) :
    (ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) ≃ₗ[ℝ]
      (ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :=
  realIdealAdjoint (F.normalizedRelativeIdeal w)
    (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot g

theorem realNormalizedRelativeAdjoint_inclusion (g : F.RealAdaptedPolynomialGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    (F.normalizedRelativeSubmodule w).subtype.baseChange ℝ (F.realNormalizedRelativeAdjoint w g x) =
      dualAdjoint g ((F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x) :=
  realIdealAdjoint_inclusion (F.normalizedRelativeIdeal w)
    (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot g x

theorem reducedRelativeSquareSymbolMap_lie (hw : ∀ i, 0 < w i)
    (a : F.adaptedLieSubalgebra w) (p : F.normalizedRelativeSubmodule w) :
    F.reducedRelativeSquareSymbolMap w hw
        ⟨⁅a, p.val⁆, F.normalizedRelativeSubmodule_lie_mem w a p.val p.property⟩ =
      ⁅F.reducedSquareDiagonalSymbolMap w (F.adaptedReducedSymbolMap w a),
        F.reducedRelativeSquareSymbolMap w hw p⁆ := by
  change F.reducedSquareSymbolMap w
      (F.squareFiltration.polynomialSymbolMap w
        (F.relativeSquareLift w hw ⟨⁅a, p.val⁆, _⟩)) = _
  rw [F.relativeSquareLift_lie, LieHom.map_lie, LieHom.map_lie,
    ← F.squareDiagonalSymbolMap_symbol, ← F.reducedSquareDiagonalSymbolMap_quotient]
  rfl

theorem realReducedRelativeSquareSymbolMap_adjoint (hw : ∀ i, 0 < w i)
    (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realReducedRelativeSquareSymbolMap w hw (F.realNormalizedRelativeAdjoint w g x) =
      dualAdjoint (F.reducedSquareRealDiagonalHom w (F.adaptedReducedRealSymbolHom w g))
        (F.realReducedRelativeSquareSymbolMap w hw x) := by
  let B := (F.reducedSquareDiagonalSymbolMap w).comp (F.adaptedReducedSymbolMap w)
  have hb : realificationMap
      (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
      (hM := F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w) B g =
      F.reducedSquareRealDiagonalHom w (F.adaptedReducedRealSymbolHom w g) := by
    apply NilpotentLieBCHGroup.ext
    change ((F.reducedSquareDiagonalSymbolMap w).toLinearMap.comp
      (F.adaptedReducedSymbolMap w).toLinearMap).baseChange ℝ g.coord =
      (F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ
        ((F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ g.coord)
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have he := realIdealMap_adjoint (F.normalizedRelativeIdeal w)
    (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot
    (F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    B (F.reducedRelativeSquareSymbolMap w hw) (F.reducedRelativeSquareSymbolMap_lie w hw) g x
  rw [hb] at he
  exact he

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

noncomputable def realFirstCoefficientFastSubmodule : Submodule ℝ (F.RealFirstCoefficientModule w) :=
  ((F.firstCoefficientFastSubmodule w hw U).baseChange ℝ).map (F.firstCoefficientRealEquiv w).toLinearMap

theorem realFirstCoefficientFastSubmodule_le_horizontal_ker :
    F.realFirstCoefficientFastSubmodule w hw U ≤ LinearMap.ker (F.realFirstCoefficientHorizontal w) := by
  rintro x ⟨y, hy, rfl⟩
  change (F.firstCoefficientHorizontal w).baseChange ℝ
    ((F.firstCoefficientRealEquiv w).symm (F.firstCoefficientRealEquiv w y)) = 0
  rw [LinearEquiv.symm_apply_apply]
  have hm := Submodule.baseChange_mono ℝ (F.firstCoefficientFastSubmodule_le_horizontal_ker w hw U) hy
  rw [realification_ker] at hm
  exact hm

theorem realNormalizedFirstCoefficientMap_mem_fast_iff (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realNormalizedFirstCoefficientMap w x ∈ F.realFirstCoefficientFastSubmodule w hw U ↔
      F.realReducedRelativeSquareSymbolMap w hw x ∈ U.baseChange ℝ := by
  have hp : (F.firstCoefficientFastSubmodule w hw U).comap (F.normalizedFirstCoefficientMap w) =
      U.comap (F.reducedRelativeSquareSymbolMap w hw) := by
    ext p
    exact F.normalizedFirstCoefficientMap_mem_fast_iff w hw U p
  have hr := congrArg (fun P : Submodule ℚ (F.normalizedRelativeSubmodule w) => P.baseChange ℝ) hp
  rw [realification_comap, realification_comap] at hr
  have he : (F.normalizedFirstCoefficientMap w).baseChange ℝ x ∈
        (F.firstCoefficientFastSubmodule w hw U).baseChange ℝ ↔
      F.realReducedRelativeSquareSymbolMap w hw x ∈ U.baseChange ℝ := SetLike.ext_iff.mp hr x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = (F.normalizedFirstCoefficientMap w).baseChange ℝ x :=
      (F.firstCoefficientRealEquiv w).injective hxy
    rw [hyx] at hy
    exact he.mp hy
  · intro hx
    exact ⟨(F.normalizedFirstCoefficientMap w).baseChange ℝ x, he.mpr hx, rfl⟩

theorem realNormalizedFirstCoefficientMap_sub_mem_fast_iff
    (x y : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realNormalizedFirstCoefficientMap w x - F.realNormalizedFirstCoefficientMap w y ∈
        F.realFirstCoefficientFastSubmodule w hw U ↔
      F.realReducedRelativeSquareSymbolMap w hw x - F.realReducedRelativeSquareSymbolMap w hw y ∈
        U.baseChange ℝ := by
  rw [← map_sub, ← map_sub]
  exact F.realNormalizedFirstCoefficientMap_mem_fast_iff w hw U (x - y)

noncomputable def realFastCoefficientHorizontal :
    (F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) →ₗ[ℝ]
      (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :=
  (F.realFirstCoefficientFastSubmodule w hw U).liftQ (F.realFirstCoefficientHorizontal w)
    (F.realFirstCoefficientFastSubmodule_le_horizontal_ker w hw U)

noncomputable def realFastCoefficientHorizontalSection :
    (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) →ₗ[ℝ]
      (F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :=
  (F.realFirstCoefficientFastSubmodule w hw U).mkQ.comp (F.realFirstCoefficientHorizontalSection w)

theorem realFastCoefficientHorizontal_section (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    F.realFastCoefficientHorizontal w hw U (F.realFastCoefficientHorizontalSection w hw U x) = x :=
  F.realFirstCoefficientHorizontal_section w x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw in
theorem reducedSquareRealRelative_conjugation
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (x : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hx : (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ x = 0) :
    dualAdjoint g x =
      (g * (⟨x⟩ : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) * g⁻¹).coord := by
  let I := (realLieHomToRat (realificationLieHom (F.reducedSquareSndSymbolMap w))).ker
  apply dualAdjoint_eq_conjugation_of_abelian_ideal I _ g x hx
  intro a ha b hb
  exact F.reducedSquareRealSymbolKernel_lie_eq_zero w hw ha hb

theorem realReducedRelativeSquareSymbolMap_conjugation
    (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realReducedRelativeSquareSymbolMap w hw (F.realNormalizedRelativeAdjoint w g x) =
      (F.reducedSquareRealDiagonalHom w (F.adaptedReducedRealSymbolHom w g) *
        (⟨F.realReducedRelativeSquareSymbolMap w hw x⟩ :
          F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) *
        (F.reducedSquareRealDiagonalHom w (F.adaptedReducedRealSymbolHom w g))⁻¹).coord := by
  rw [F.realReducedRelativeSquareSymbolMap_adjoint]
  exact F.reducedSquareRealRelative_conjugation w hw _ _
    (F.realReducedRelativeSquareSymbolMap_projection w hw x)

theorem realReducedRelativeSquareSymbolMap_conjugation_of_eq
    (g : F.RealAdaptedPolynomialGroup w) (h : F.quotientTop.RealPolynomialSymbolGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (r : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.adaptedReducedRealSymbolHom w g = h)
    (hx : F.realReducedRelativeSquareSymbolMap w hw x = r.coord) :
    F.realReducedRelativeSquareSymbolMap w hw (F.realNormalizedRelativeAdjoint w g x) =
      (F.reducedSquareRealDiagonalHom w h * r * (F.reducedSquareRealDiagonalHom w h)⁻¹).coord := by
  rw [F.realReducedRelativeSquareSymbolMap_conjugation, hg, hx]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

def reducedNativeIndex (s : ℕ) (w : σ → ℕ) (ω : ι → ℕ)
    (z : SymbolBasisIndex w (fun i : QuotientTopBasisIndex s ω => ω i.val)) :
    AdaptedBasisIndex w ω :=
  ⟨(z.val.1, z.val.2.val), z.property.le⟩

theorem reducedNativeIndex_injective (s : ℕ) (w : σ → ℕ) (ω : ι → ℕ) :
    Function.Injective (reducedNativeIndex s w ω) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z : AdaptedBasisIndex w ω => z.val.1) h
  · apply Subtype.ext
    exact congrArg (fun z : AdaptedBasisIndex w ω => z.val.2) h

variable (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

local notation "bq" => F.quotientTopBasis b ω hF
local notation "ωq" => (fun i : QuotientTopBasisIndex s ω => ω (Subtype.val i))
local notation "hq" => F.quotientTopBasis_layers b ω hF
local notation "Bq" => F.quotientTop.polynomialSymbolBasis bq ωq hq w
local notation "Ba" => F.adaptedMonomialBasis b ω hF w

noncomputable def reducedNativeSection : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.adaptedLieSubalgebra w :=
  (Bq).constr ℚ (fun z => Ba (reducedNativeIndex s w ω z))

@[simp] theorem reducedNativeSection_basis (z : SymbolBasisIndex w ωq) :
    F.reducedNativeSection b ω hF w (Bq z) = Ba (reducedNativeIndex s w ω z) :=
  Basis.constr_basis _ _ _ z

theorem adaptedReducedSymbolMap_native_basis (z : SymbolBasisIndex w ωq) :
    F.adaptedReducedSymbolMap w (Ba (reducedNativeIndex s w ω z)) = Bq z := by
  classical
  change F.quotientTop.polynomialSymbolMap w
    (F.quotientTopPolynomialMap w (Ba (reducedNativeIndex s w ω z))) = Bq z
  rw [F.quotientTop.polynomialSymbolBasis_apply]
  congr 1
  apply Subtype.ext
  apply coefficients.injective
  ext α
  change coefficients (VectorPolynomial.map (lieQuotientMap (F.layerIdeal (s + 1))).toLinearMap
    (Ba (reducedNativeIndex s w ω z)).val) α = _
  rw [coefficients_map, F.adaptedMonomialBasis_coe,
    F.quotientTop.adaptedMonomialBasis_coe, coefficients_monomial, coefficients_monomial]
  by_cases h : α = z.val.1
  · subst α
    simp only [reducedNativeIndex, Finsupp.single_eq_same, F.quotientTopBasis_apply]
    rfl
  · simp only [reducedNativeIndex, Finsupp.single_eq_of_ne h, map_zero]

theorem reducedNativeSection_rightInverse (x : F.quotientTop.PolynomialSymbol w) :
    F.adaptedReducedSymbolMap w (F.reducedNativeSection b ω hF w x) = x := by
  have he : (F.adaptedReducedSymbolMap w).toLinearMap.comp (F.reducedNativeSection b ω hF w) =
      LinearMap.id := by
    apply (Bq).ext
    intro z
    exact (congrArg (F.adaptedReducedSymbolMap w) (F.reducedNativeSection_basis b ω hF w z)).trans
      (F.adaptedReducedSymbolMap_native_basis b ω hF w z)
  exact DFunLike.congr_fun he x

theorem reducedNativeSection_coordinate (x : F.quotientTop.PolynomialSymbol w)
    (z : SymbolBasisIndex w ωq) :
    (Ba).repr (F.reducedNativeSection b ω hF w x) (reducedNativeIndex s w ω z) = (Bq).repr x z := by
  classical
  have he : ((Ba).coord (reducedNativeIndex s w ω z)).comp (F.reducedNativeSection b ω hF w) =
      (Bq).coord z := by
    apply (Bq).ext
    intro j
    change (Ba).repr (F.reducedNativeSection b ω hF w (Bq j)) (reducedNativeIndex s w ω z) =
      (Bq).repr (Bq j) z
    rw [F.reducedNativeSection_basis, Basis.repr_self, Basis.repr_self]
    simp only [Finsupp.single_apply, (reducedNativeIndex_injective s w ω).eq_iff]
  exact DFunLike.congr_fun he x

theorem reducedNativeSection_coordinate_zero (x : F.quotientTop.PolynomialSymbol w)
    (z : AdaptedBasisIndex w ω)
    (hz : ∀ j, reducedNativeIndex s w ω j ≠ z) :
    (Ba).repr (F.reducedNativeSection b ω hF w x) z = 0 := by
  classical
  have he : ((Ba).coord z).comp (F.reducedNativeSection b ω hF w) = 0 := by
    apply (Bq).ext
    intro j
    change (Ba).repr (F.reducedNativeSection b ω hF w (Bq j)) z = 0
    rw [F.reducedNativeSection_basis, Basis.repr_self]
    exact Finsupp.single_eq_of_ne (hz j).symm
  exact DFunLike.congr_fun he x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

noncomputable def realReducedRelativeCoefficient
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.RealFirstCoefficientModule w :=
  ((F.realFirstCoefficientRelativeEquiv w hw).symm
    ⟨(F.reducedSquareRealRelativePart w g).coord, F.reducedSquareRealRelativePart_coord_kernel w g⟩).val

theorem realReducedRelativeCoefficient_horizontal
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.realFirstCoefficientHorizontal w (F.realReducedRelativeCoefficient w hw g) = 0 :=
  ((F.realFirstCoefficientRelativeEquiv w hw).symm
    ⟨(F.reducedSquareRealRelativePart w g).coord, F.reducedSquareRealRelativePart_coord_kernel w g⟩).property

theorem realReducedRelativeCoefficient_of_preimage
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hx : F.realReducedRelativeSquareSymbolMap w hw x = (F.reducedSquareRealRelativePart w g).coord) :
    F.realNormalizedFirstCoefficientMap w x = F.realReducedRelativeCoefficient w hw g :=
  commonKernelSubmoduleEquiv_symm_apply (F.realNormalizedFirstCoefficientMap w)
    (F.realReducedRelativeSquareSymbolMap w hw)
    (LinearMap.ker (F.realFirstCoefficientHorizontal w))
    (LinearMap.ker ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ))
    (F.realNormalizedFirstCoefficientMap_ker w hw)
    (F.realNormalizedFirstCoefficientMap_range w)
    (F.realReducedRelativeSquareSymbolMap_range w hw) x
    ⟨(F.reducedSquareRealRelativePart w g).coord, F.reducedSquareRealRelativePart_coord_kernel w g⟩ hx

theorem realReducedRelativeCoefficient_same_diagonal
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    {g h : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w}
    (hg : g.coord ∈ realificationLieSubalgebra U) (hh : h.coord ∈ realificationLieSubalgebra U)
    (hproj : F.reducedSquareRealSymbolHom w g = F.reducedSquareRealSymbolHom w h) :
    F.realReducedRelativeCoefficient w hw g - F.realReducedRelativeCoefficient w hw h ∈
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U) := by
  obtain ⟨x, hx⟩ := F.reducedSquareRealRelativePart_exists_preimage w hw g
  obtain ⟨y, hy⟩ := F.reducedSquareRealRelativePart_exists_preimage w hw h
  rw [← F.realReducedRelativeCoefficient_of_preimage w hw g x hx,
    ← F.realReducedRelativeCoefficient_of_preimage w hw h y hy,
    F.realNormalizedFirstCoefficientMap_sub_mem_fast_iff w hw]
  rw [hx, hy]
  exact F.reducedSquareRealRelative_same_diagonal_mod_kernel w hw U hg hh hproj

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

local notation "bq" => F.quotientTopBasis b ω hF
local notation "ωq" => (fun i : QuotientTopBasisIndex s ω => ω (Subtype.val i))
local notation "hq" => F.quotientTopBasis_layers b ω hF
local notation "Bq" => F.quotientTop.polynomialSymbolBasis bq ωq hq w
local notation "Ba" => F.adaptedMonomialBasis b ω hF w

theorem reducedNativeSection_real_coordinate (x : F.quotientTop.RealPolynomialSymbol w)
    (z : SymbolBasisIndex w ωq) :
    ((Ba).baseChange ℝ).repr ((F.reducedNativeSection b ω hF w).baseChange ℝ x)
      (reducedNativeIndex s w ω z) = ((Bq).baseChange ℝ).repr x z := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      F.reducedNativeSection_coordinate]

theorem reducedNativeSection_real_coordinate_zero (x : F.quotientTop.RealPolynomialSymbol w)
    (z : AdaptedBasisIndex w ω) (hz : ∀ j, reducedNativeIndex s w ω j ≠ z) :
    ((Ba).baseChange ℝ).repr ((F.reducedNativeSection b ω hF w).baseChange ℝ x) z = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      F.reducedNativeSection_coordinate_zero b ω hF w x z hz]
    simp

noncomputable def realReducedNativeLift (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    F.RealAdaptedPolynomialGroup w :=
  ⟨(F.reducedNativeSection b ω hF w).baseChange ℝ g.coord⟩

@[simp] theorem adaptedReducedRealSymbolHom_lift (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    F.adaptedReducedRealSymbolHom w (F.realReducedNativeLift b ω hF w g) = g := by
  apply NilpotentLieBCHGroup.ext
  change (F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ
    ((F.reducedNativeSection b ω hF w).baseChange ℝ g.coord) = g.coord
  have he : ∀ x : F.quotientTop.RealPolynomialSymbol w,
      (F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ
        ((F.reducedNativeSection b ω hF w).baseChange ℝ x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun y => a ⊗ₜ[ℚ] y) (F.reducedNativeSection_rightInverse b ω hF w x)
  exact he g.coord

theorem realReducedNativeLift_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (g : F.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.quotientTop.SymbolSlowBound bq ωq hq w T M g) :
    F.RealAdaptedCoefficientBound b ω hF w T M (F.realReducedNativeLift b ω hF w g).coord := by
  intro z
  by_cases hz : ∃ j, reducedNativeIndex s w ω j = z
  · obtain ⟨j, rfl⟩ := hz
    change |((Ba).baseChange ℝ).repr ((F.reducedNativeSection b ω hF w).baseChange ℝ g.coord)
      (reducedNativeIndex s w ω j)| ≤ _
    rw [F.reducedNativeSection_real_coordinate]
    exact hg j
  · change |((Ba).baseChange ℝ).repr ((F.reducedNativeSection b ω hF w).baseChange ℝ g.coord) z| ≤ _
    rw [F.reducedNativeSection_real_coordinate_zero b ω hF w g.coord z (fun j hj => hz ⟨j, hj⟩), abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT z.val.1).le

theorem realReducedNativeLift_grid (l : ℕ) (g : F.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.quotientTop.SymbolRationalGrid bq ωq hq w l g) :
    F.RealAdaptedCoefficientGrid b ω hF w l (F.realReducedNativeLift b ω hF w g).coord := by
  classical
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => if hz : ∃ j, reducedNativeIndex s w ω j = z then a hz.choose else 0, ?_⟩
  funext z
  change ((if hz : ∃ j, reducedNativeIndex s w ω j = z then a hz.choose else 0 : ℤ) : ℝ) =
    (l : ℝ) * ((Ba).baseChange ℝ).repr ((F.reducedNativeSection b ω hF w).baseChange ℝ g.coord) z
  by_cases hz : ∃ j, reducedNativeIndex s w ω j = z
  · rw [dite_eq_left hz]
    have hc := F.reducedNativeSection_real_coordinate b ω hF w g.coord hz.choose
    have he := congrArg (fun t => ((Ba).baseChange ℝ).repr
      ((F.reducedNativeSection b ω hF w).baseChange ℝ g.coord) t) hz.choose_spec
    rw [he.symm.trans hc]
    exact congrFun ha hz.choose
  · rw [dite_eq_right hz, Int.cast_zero,
      F.reducedNativeSection_real_coordinate_zero b ω hF w g.coord z (fun j hj => hz ⟨j, hj⟩), mul_zero]

theorem realReducedNativeLift_constant (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    coefficients (F.realAdaptedPolynomialMap w (F.realReducedNativeLift b ω hF w g).coord) 0 = 0 := by
  apply (b.baseChange ℝ).repr.injective
  ext i
  change (b.baseChange ℝ).repr
    (coefficients (F.realAdaptedPolynomialMap w (F.realReducedNativeLift b ω hF w g).coord) 0) i = 0
  let z : AdaptedBasisIndex w ω := ⟨(0, i), by simp⟩
  have hz : ∀ j, reducedNativeIndex s w ω j ≠ z := by
    intro j hj
    have hmono := congrArg (fun t : AdaptedBasisIndex w ω => Finsupp.weight w t.val.1) hj
    change Finsupp.weight w j.val.1 = Finsupp.weight w 0 at hmono
    rw [map_zero] at hmono
    exact (F.adaptedBasis_weight_pos b ω hF j.val.2.val).ne' (j.property.symm.trans hmono)
  exact (F.realAdaptedPolynomialTensor_coordinates w b ω hF _ z).trans
    (F.reducedNativeSection_real_coordinate_zero b ω hF w g.coord z hz)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

local notation "bq" => F.quotientTopBasis b ω hF
local notation "ωq" => (fun i : QuotientTopBasisIndex s ω => ω (Subtype.val i))
local notation "hq" => F.quotientTopBasis_layers b ω hF

theorem exists_reduced_native_factorization (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (l : ℕ) (g : F.RealAdaptedPolynomialGroup w)
    (A P R : F.quotientTop.RealPolynomialSymbolGroup w)
    (hprod : A * P * R = F.adaptedReducedRealSymbolHom w g)
    (hA : F.quotientTop.SymbolSlowBound bq ωq hq w T M A)
    (hR : F.quotientTop.SymbolRationalGrid bq ωq hq w l R) :
    ∃ a p r : F.RealAdaptedPolynomialGroup w,
      a * p * r = g ∧ F.adaptedReducedRealSymbolHom w a = A ∧
      F.adaptedReducedRealSymbolHom w p = P ∧ F.adaptedReducedRealSymbolHom w r = R ∧
      F.RealAdaptedCoefficientBound b ω hF w T M a.coord ∧
      F.RealAdaptedCoefficientGrid b ω hF w l r.coord ∧
      coefficients (F.realAdaptedPolynomialMap w a.coord) 0 = 0 ∧
      coefficients (F.realAdaptedPolynomialMap w r.coord) 0 = 0 ∧
      coefficients (F.realAdaptedPolynomialMap w p.coord) 0 =
        coefficients (F.realAdaptedPolynomialMap w g.coord) 0 := by
  let a := F.realReducedNativeLift b ω hF w A
  let r := F.realReducedNativeLift b ω hF w R
  let p := a⁻¹ * g * r⁻¹
  have hapr : a * p * r = g := by simp [p, mul_assoc]
  have ha : F.adaptedReducedRealSymbolHom w a = A := F.adaptedReducedRealSymbolHom_lift b ω hF w A
  have hr : F.adaptedReducedRealSymbolHom w r = R := F.adaptedReducedRealSymbolHom_lift b ω hF w R
  have hp : F.adaptedReducedRealSymbolHom w p = P := by
    change F.adaptedReducedRealSymbolHom w (a⁻¹ * g * r⁻¹) = P
    rw [map_mul, map_mul, map_inv, map_inv, ha, hr, ← hprod]
    simp [mul_assoc]
  have ha0 := F.realReducedNativeLift_constant b ω hF w A
  have hr0 := F.realReducedNativeLift_constant b ω hF w R
  refine ⟨a, p, r, hapr, ha, hp, hr, F.realReducedNativeLift_slow b ω hF w T hT hM A hA,
    F.realReducedNativeLift_grid b ω hF w l R hR, ha0, hr0, ?_⟩
  have hpoly : F.realAdaptedPolynomialGroupHom w a * F.realAdaptedPolynomialGroupHom w p *
      F.realAdaptedPolynomialGroupHom w r = F.realAdaptedPolynomialGroupHom w g := by
    rw [← map_mul, ← map_mul, hapr]
  exact F.realification.polynomial_factor_middle_constant w
    (F.realAdaptedPolynomialGroupHom w g) (F.realAdaptedPolynomialGroupHom w a)
    (F.realAdaptedPolynomialGroupHom w p) (F.realAdaptedPolynomialGroupHom w r) hpoly ha0 hr0

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealCoefficientPolynomialProjection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realFirstCoefficientOfPolynomial :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) →ₗ[ℚ] F.RealFirstCoefficientModule w :=
  ((F.realFirstCoefficientBasis b ω hF w).repr.symm.restrictScalars ℚ).toLinearMap.comp
    (supportedCoordinates (b.baseChange ℝ)
      {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 + 1 = ω z.2})

theorem realFirstCoefficientOfPolynomial_coordinate
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr
      (F.realFirstCoefficientOfPolynomial b ω hF w p) z =
      (b.baseChange ℝ).repr (coefficients p z.val.1) z.val.2 := by
  change ((F.realFirstCoefficientBasis b ω hF w).repr
    ((F.realFirstCoefficientBasis b ω hF w).repr.symm _)) z = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem realFirstCoefficientOfPolynomial_map (x : F.realShiftedCoefficientSubmodule w 1) :
    F.realFirstCoefficientOfPolynomial b ω hF w (F.realAdaptedPolynomialMap w x.val) =
      F.realFirstCoefficientMap w x := by
  apply (F.realFirstCoefficientBasis b ω hF w).repr.injective
  ext z
  rw [F.realFirstCoefficientOfPolynomial_coordinate, F.realFirstCoefficientBasis_polynomial_coordinate]

theorem realFirstCoefficientOfPolynomial_eq_of_firstJet
    (p q : F.realification.adaptedLieSubalgebra w)
    (hpq : F.realification.filteredFirstJetMap w p = F.realification.filteredFirstJetMap w q) :
    F.realFirstCoefficientOfPolynomial b ω hF w p.val =
      F.realFirstCoefficientOfPolynomial b ω hF w q.val := by
  have hdiff := (F.realification.filteredFirstJetMap_eq_iff w p q).mp hpq
  apply (F.realFirstCoefficientBasis b ω hF w).repr.injective
  ext z
  rw [F.realFirstCoefficientOfPolynomial_coordinate, F.realFirstCoefficientOfPolynomial_coordinate]
  have hc := (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp (hdiff z.val.1)
    z.val.2 (by have hz := z.property; omega)
  rw [map_sub, Finsupp.sub_apply, map_sub, Finsupp.sub_apply] at hc
  exact sub_eq_zero.mp hc

include b ω hF in
theorem realShiftedCoefficient_mem_iff_tensor (k : ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    x ∈ F.realShiftedCoefficientSubmodule w k ↔
      F.realAdaptedPolynomialTensor w x ∈ F.realification.shiftedPolynomialIdeal w k := by
  rw [F.realShiftedCoefficient_eq_span b ω hF, basis_mem_span_image_iff]
  constructor
  · intro hx α
    apply (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mpr
    intro i hi
    by_cases hai : Finsupp.weight w α ≤ ω i
    · change (b.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap w x) α) i = 0
      rw [F.realAdaptedPolynomialTensor_coordinates w b ω hF x ⟨(α, i), hai⟩]
      exact hx ⟨(α, i), hai⟩ hi
    · exact (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp
        ((F.realAdaptedPolynomialTensor w x).property α) i hai
  · intro hx z hz
    rw [← F.realAdaptedPolynomialTensor_coordinates w b ω hF x z]
    exact (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp (hx z.val.1) z.val.2 hz

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDerivativeDifferences
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_real_adapted_dual_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1),
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l x →
          ∀ h : σ → ℤ, F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) m
            (F.realAdaptedLogDerivative (fun i => (h i : ℚ)) x)) ∧
        (∀ (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
          (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)),
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l g.coord →
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l x →
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) m (dualAdjoint g x)) := by
  have hgridExists := exists_real_dual_operation_grid s
  obtain ⟨D, _, hgrid⟩ := hgridExists
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2)
  let B : Polynomial ℕ := (Q + Polynomial.C D) ^ D
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  let : Fintype (AdaptedBasisIndex (fun _ : σ => 1) ω) :=
    adaptedBasisIndexFintype (fun _ => 1) ω s (by simp) (F.adaptedBasis_weight_le_step b ω hF)
  let q := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (s + 2))).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (AdaptedBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (adaptedBasisIndex_card_le (fun _ : σ => 1) ω s (by simp)
      (F.adaptedBasis_weight_le_step b ω hF))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hfinal : (q + D) ^ D ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hbound p hp
  have hdata := hgrid (F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)) H q
    (F.adaptedPolynomialFiltration (fun _ : σ => 1)).lowerCentralSeries_eq_bot
    hH hq hdim (hHp.trans (Real.exp_le_exp.mpr hpq))
    (F.adaptedMonomialBasis_bracket_height b ω hF (fun _ => 1) hH hc)
    l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hdata
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hfinal), hlm, ?_, ?_⟩
  · intro x hx h
    have hout := hlog (F.realAdaptedPolynomialJet (fun i => (h i : ℚ)) x)
      (by simpa only [F.realAdaptedPolynomialJet_base, RealAdaptedCoefficientGrid,
        Basis.equivFun_apply] using hx)
      (by simpa only [F.realAdaptedPolynomialJet_tangent, RealAdaptedCoefficientGrid,
        Basis.equivFun_apply] using F.realAdaptedDirectionalDerivative_grid b ω hF l x hx h)
    simpa only [RealAdaptedCoefficientGrid, Basis.equivFun_apply, realAdaptedLogDerivative] using hout
  · intro g x hg hx
    have hout := had g x
      (by simpa only [RealAdaptedCoefficientGrid, Basis.equivFun_apply] using hg)
      (by simpa only [RealAdaptedCoefficientGrid, Basis.equivFun_apply] using hx)
    simpa only [RealAdaptedCoefficientGrid, Basis.equivFun_apply] using hout

theorem realAdaptedAdjoint_tensor {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedPolynomialTensor w (dualAdjoint g x) =
      dualAdjoint (F.realAdaptedPolynomialGroupHom w g) (F.realAdaptedPolynomialTensor w x) := by
  let φ := F.realAdaptedPolynomialTensor w
  exact dualLinearLift_adjoint (F.realification.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot
    (⊤ : LieIdeal ℚ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)) φ φ.toLinearMap
    (fun u v _ => φ.map_lie u v) g x (by trivial)

theorem exists_polynomial_dual_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
          F.PolynomialRationalGrid b (fun _ => 1) l g →
          ∀ h : σ → ℤ, F.PolynomialRationalGrid b (fun _ => 1) m
            ⟨F.realification.adaptedLogDerivative (fun i => (h i : ℚ)) g.coord⟩) ∧
        (∀ g r : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
          F.PolynomialRationalGrid b (fun _ => 1) l g →
          F.PolynomialRationalGrid b (fun _ => 1) l r →
          F.PolynomialRationalGrid b (fun _ => 1) m ⟨dualAdjoint g r.coord⟩) := by
  have hgridExists := exists_real_adapted_dual_grid s
  obtain ⟨C, hC, hgrid⟩ := hgridExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  have hdata := hgrid F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hdata
  refine ⟨m, hm, hmp, hlm, ?_, ?_⟩
  · intro g hg h
    let q := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF g
    have hqg := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF g
    have hq := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) l q).mpr
      (by simpa only [q, hqg] using hg)
    have hout := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) m
      (⟨F.realAdaptedLogDerivative (fun i => (h i : ℚ)) q.coord⟩ :
        F.RealAdaptedPolynomialGroup (fun _ => 1))).mp (hlog q.coord hq h)
    have heq : F.realAdaptedPolynomialGroupHom (fun _ => 1)
        (⟨F.realAdaptedLogDerivative (fun i => (h i : ℚ)) q.coord⟩ :
          F.RealAdaptedPolynomialGroup (fun _ => 1)) =
        ⟨F.realification.adaptedLogDerivative (fun i => (h i : ℚ)) g.coord⟩ := by
      apply NilpotentLieBCHGroup.ext
      change F.realAdaptedPolynomialTensor (fun _ => 1) (F.realAdaptedLogDerivative _ q.coord) = _
      rw [F.realAdaptedLogDerivative_tensor]
      exact congrArg (F.realification.adaptedLogDerivative (fun i => (h i : ℚ)))
        (congrArg NilpotentLieBCHGroup.coord hqg)
    rwa [heq] at hout
  · intro g r hg hr
    let q := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF g
    let t := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF r
    have hqg := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF g
    have htr := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF r
    have hq := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) l q).mpr
      (by simpa only [q, hqg] using hg)
    have ht := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) l t).mpr
      (by simpa only [t, htr] using hr)
    have hout := (F.realAdaptedCoefficientGrid_polynomial_iff b ω hF (fun _ => 1) m
      (⟨dualAdjoint q t.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp (had q t.coord hq ht)
    have heq : F.realAdaptedPolynomialGroupHom (fun _ => 1)
        (⟨dualAdjoint q t.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1)) = ⟨dualAdjoint g r.coord⟩ := by
      apply NilpotentLieBCHGroup.ext
      change F.realAdaptedPolynomialTensor (fun _ => 1) (dualAdjoint q t.coord) = _
      rw [F.realAdaptedAdjoint_tensor]
      change dualAdjoint (F.realAdaptedPolynomialGroupHom (fun _ => 1) q)
        (F.realAdaptedPolynomialGroupHom (fun _ => 1) t).coord = _
      rw [hqg, htr]
    rwa [heq] at hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_polynomial_operation_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
          A.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
          CoefficientGrid (b.baseChange ℝ) l A.coord →
          ∀ i : σ, CoefficientGrid (b.baseChange ℝ) m (formalLogDerivative i A)) ∧
        (∀ (A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
          (Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
          A.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
          Q ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
          CoefficientGrid (b.baseChange ℝ) l A.coord →
          CoefficientGrid (b.baseChange ℝ) l Q →
          CoefficientGrid (b.baseChange ℝ) m (dualAdjoint A Q)) := by
  obtain ⟨C, hC, hgrid⟩ := exists_real_adapted_dual_grid s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  classical
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hgrid F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_, ?_⟩
  · intro A hA hAgrid i
    obtain ⟨x, hx⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) A.coord hA
    have hxgrid : F.RealAdaptedCoefficientGrid b ω hF (fun _ : σ => 1) l x := by
      apply (F.realAdaptedCoefficientGrid_iff_formal b ω hF _ l x).mpr
      rwa [hx]
    have hout := (F.realAdaptedCoefficientGrid_iff_formal b ω hF _ m _).mp
      (hlog x hxgrid (Pi.single i 1))
    have hsingle : (fun j => ((Pi.single i 1 : σ → ℤ) j : ℚ)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hsingle, F.realAdaptedLogDerivative_eq_formal, hx] at hout
    exact hout
  · intro A Q hA hQ hAgrid hQgrid
    obtain ⟨x, hx⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) A.coord hA
    obtain ⟨y, hy⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) Q hQ
    let G : F.RealAdaptedPolynomialGroup (fun _ : σ => 1) := ⟨x⟩
    have hG : F.realFullPolynomialHom (fun _ : σ => 1) G = A := NilpotentLieBCHGroup.ext hx
    have hxgrid : F.RealAdaptedCoefficientGrid b ω hF (fun _ : σ => 1) l x := by
      apply (F.realAdaptedCoefficientGrid_iff_formal b ω hF _ l x).mpr
      rwa [hx]
    have hygrid : F.RealAdaptedCoefficientGrid b ω hF (fun _ : σ => 1) l y := by
      apply (F.realAdaptedCoefficientGrid_iff_formal b ω hF _ l y).mpr
      rwa [hy]
    have hout := (F.realAdaptedCoefficientGrid_iff_formal b ω hF _ m _).mp (had G y hxgrid hygrid)
    rw [F.realAdaptedAdjoint_eq_formal, hG, hy] at hout
    exact hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem polynomialRationalGrid_add_sub {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (w : σ → ℕ) (l : ℕ)
    (a b c : (F.realification.adaptedPolynomialFiltration w).Group)
    (ha : F.PolynomialRationalGrid e w l a) (hb : F.PolynomialRationalGrid e w l b)
    (hc : F.PolynomialRationalGrid e w l c) :
    F.PolynomialRationalGrid e w l ⟨a.coord + b.coord - c.coord⟩ := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zb, hzb⟩ := hb
  obtain ⟨zc, hzc⟩ := hc
  refine ⟨fun z => za z + zb z - zc z, ?_⟩
  funext z
  have hA := congrFun hza z
  have hB := congrFun hzb z
  have hC := congrFun hzc z
  change (za z : ℝ) = (l : ℝ) * (e.baseChange ℝ).repr
    (coefficients (a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2 at hA
  change (zb z : ℝ) = (l : ℝ) * (e.baseChange ℝ).repr
    (coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2 at hB
  change (zc z : ℝ) = (l : ℝ) * (e.baseChange ℝ).repr
    (coefficients (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2 at hC
  change ((za z + zb z - zc z : ℤ) : ℝ) = (l : ℝ) * (e.baseChange ℝ).repr
    (coefficients ((a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) +
      (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) -
      (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) z.1) z.2
  simp only [Int.cast_add, Int.cast_sub, map_sub, map_add, Finsupp.add_apply, Finsupp.sub_apply]
  rw [hA, hB, hC]
  ring

theorem exists_rational_derivative_correction_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ v D k : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
          F.PolynomialRationalGrid b (fun _ => 1) l v →
          F.PolynomialRationalGrid b (fun _ => 1) l D →
          F.PolynomialRationalGrid b (fun _ => 1) l k →
          ∀ h : σ → ℤ, F.PolynomialRationalGrid b (fun _ => 1) m
            ⟨v.coord + dualAdjoint D k.coord -
              F.realification.adaptedLogDerivative (fun i => (h i : ℚ)) D.coord⟩ := by
  have hgridExists := exists_polynomial_dual_grid s
  obtain ⟨C, hC, hgrid⟩ := hgridExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  have hdata := hgrid F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hdata
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro v D k hv hD hk h
  exact F.polynomialRationalGrid_add_sub b (fun _ => 1) m v
    ⟨dualAdjoint D k.coord⟩ ⟨F.realification.adaptedLogDerivative (fun i => (h i : ℚ)) D.coord⟩
    (F.polynomialRationalGrid_of_dvd b (fun _ => 1) hl hlm v hv) (had D k hD hk) (hlog D hD h)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

theorem exists_polynomial_log_derivative_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) g →
      ∀ h : σ → ℚ, (∀ i, |(h i : ℝ)| ≤ T i) →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + C) ^ C))
        ⟨F.realification.adaptedLogDerivative h g.coord⟩ := by
  have hboundExists := exists_real_adapted_log_derivative_bound s a
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT g hg h hh
  let q := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF g
  have hqg := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF g
  have hq := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1)
    T hT (Real.exp_nonneg _) q).mpr (by simpa only [q, hqg] using hg)
  have hout := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1)
    T hT (Real.exp_nonneg _)
    (⟨F.realAdaptedLogDerivative h q.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp
    (hbound F b ω hF H p hH hp hι hσ hHp hc T hT q.coord hq h hh)
  have heq : F.realAdaptedPolynomialGroupHom (fun _ => 1)
      (⟨F.realAdaptedLogDerivative h q.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1)) =
      ⟨F.realification.adaptedLogDerivative h g.coord⟩ := by
    apply NilpotentLieBCHGroup.ext
    change F.realAdaptedPolynomialTensor (fun _ => 1) (F.realAdaptedLogDerivative h q.coord) = _
    rw [F.realAdaptedLogDerivative_tensor]
    exact congrArg (F.realification.adaptedLogDerivative h) (congrArg NilpotentLieBCHGroup.coord hqg)
  rwa [heq] at hout

theorem exists_polynomial_adjoint_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ g r : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) g →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) r →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + C) ^ C)) ⟨dualAdjoint g r.coord⟩ := by
  have hboundExists := exists_scaled_polynomial_dual_bound s a
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT g r hg hr
  let q := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF g
  let t := F.realAdaptedPolynomialGroupLift (fun _ : σ => 1) b ω hF r
  have hqg := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF g
  have htr := F.realAdaptedPolynomialGroupHom_lift (fun _ : σ => 1) b ω hF r
  have hq := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1)
    T hT (Real.exp_nonneg _) q).mpr (by simpa only [q, hqg] using hg)
  have ht := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1)
    T hT (Real.exp_nonneg _) t).mpr (by simpa only [t, htr] using hr)
  have hh := (hbound F b ω hF (fun _ : σ => 1) (by simp) H p hH hp hι hσ hHp hc T hT).2
    q t.coord hq ht
  have hout := (F.realAdaptedCoefficientBound_polynomial_iff b ω hF (fun _ => 1)
    T hT (Real.exp_nonneg _)
    (⟨dualAdjoint q t.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1))).mp hh
  have heq : F.realAdaptedPolynomialGroupHom (fun _ => 1)
      (⟨dualAdjoint q t.coord⟩ : F.RealAdaptedPolynomialGroup (fun _ => 1)) = ⟨dualAdjoint g r.coord⟩ := by
    apply NilpotentLieBCHGroup.ext
    change F.realAdaptedPolynomialTensor (fun _ => 1) (dualAdjoint q t.coord) = _
    rw [F.realAdaptedAdjoint_tensor]
    change dualAdjoint (F.realAdaptedPolynomialGroupHom (fun _ => 1) q)
      (F.realAdaptedPolynomialGroupHom (fun _ => 1) t).coord = _
    rw [hqg, htr]
  rwa [heq] at hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem polynomialSlowBound_add_sub {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (w : σ → ℕ) (T : σ → ℝ)
    (M₁ M₂ M₃ : ℝ) (a b c : (F.realification.adaptedPolynomialFiltration w).Group)
    (ha : F.PolynomialSlowBound e w T M₁ a) (hb : F.PolynomialSlowBound e w T M₂ b)
    (hc : F.PolynomialSlowBound e w T M₃ c) :
    F.PolynomialSlowBound e w T (M₁ + M₂ + M₃) ⟨a.coord + b.coord - c.coord⟩ := by
  intro α i
  change |(e.baseChange ℝ).repr (coefficients
    ((a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) +
      (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) -
      (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) α) i| ≤ _
  simp only [map_sub, map_add, Finsupp.add_apply, Finsupp.sub_apply]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (ha α i) (hb α i)) (hc α i)).trans
  exact le_of_eq (by ring)

theorem exists_slow_derivative_correction_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ A e u : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) A →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) e →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) u →
      ∀ h : σ → ℚ, (∀ i, |(h i : ℝ)| ≤ T i) →
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + C) ^ C))
        ⟨dualAdjoint A⁻¹ (e.coord + u.coord - F.realification.adaptedLogDerivative h A.coord)⟩ := by
  have hlogExists := exists_polynomial_log_derivative_bound s a
  obtain ⟨cl, _, hlog⟩ := hlogExists
  have hadExists := exists_polynomial_adjoint_bound s 1
  obtain ⟨ca, _, had⟩ := hadExists
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ a +
    (Polynomial.X + Polynomial.C cl) ^ cl + Polynomial.X + 2
  let B : Polynomial ℕ := (Q + Polynomial.C ca) ^ ca
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT A e u hA he hu h hh
  let q := (p + 2) ^ a + (p + cl) ^ cl + p + 2
  have ha0 : 0 ≤ (p + 2) ^ a := by positivity
  have hl0 : 0 ≤ (p + cl) ^ cl := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have haq : (p + 2) ^ a ≤ q + 2 := by dsimp [q]; linarith
  have hfinal : (q + ca) ^ ca ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hbound p hp
  have hsum : Real.exp ((p + 2) ^ a) + Real.exp ((p + 2) ^ a) + Real.exp ((p + cl) ^ cl) ≤
      Real.exp (q + 2) := by
    have he₁ : Real.exp ((p + 2) ^ a) ≤ Real.exp ((p + 2) ^ a + (p + cl) ^ cl) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right hl0)
    have he₂ : Real.exp ((p + cl) ^ cl) ≤ Real.exp ((p + 2) ^ a + (p + cl) ^ cl) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_left ha0)
    calc
      _ ≤ 3 * Real.exp ((p + 2) ^ a + (p + cl) ^ cl) := by linarith
      _ ≤ Real.exp 2 * Real.exp ((p + 2) ^ a + (p + cl) ^ cl) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) (Real.exp_nonneg _)
      _ = Real.exp (2 + ((p + 2) ^ a + (p + cl) ^ cl)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [q]; linarith)
  let k : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
    ⟨e.coord + u.coord - F.realification.adaptedLogDerivative h A.coord⟩
  have hk := F.polynomialSlowBound_add_sub b (fun _ => 1) T _ _ _ e u
    ⟨F.realification.adaptedLogDerivative h A.coord⟩ he hu
    (hlog F b ω hF H p hH hp hι hσ hHp hc T hT A hA h hh)
  have hk' : F.PolynomialSlowBound b (fun _ => 1) T (Real.exp (q + 2)) k :=
    F.polynomialSlowBound_mono b (fun _ => 1) T hT hsum k hk
  have hAi : F.PolynomialSlowBound b (fun _ => 1) T (Real.exp (q + 2)) A⁻¹ :=
    F.polynomialSlowBound_mono b (fun _ => 1) T hT (Real.exp_le_exp.mpr haq) A⁻¹
      ((F.polynomialSlowBound_inv_iff b (fun _ => 1) T _ A).mpr hA)
  have hout := had F b ω hF H q hH hq (hι.trans hpq) (hσ.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hc T hT A⁻¹ k
    (by simpa only [pow_one] using hAi) (by simpa only [pow_one] using hk')
  exact F.polynomialSlowBound_mono b (fun _ => 1) T hT (Real.exp_le_exp.mpr hfinal) _ hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem polynomialSlowBound_sub (b : Basis ι ℚ L) (w : σ → ℕ) (T : σ → ℝ)
    (M N : ℝ) (a c : (F.realification.adaptedPolynomialFiltration w).Group)
    (ha : F.PolynomialSlowBound b w T M a) (hc : F.PolynomialSlowBound b w T N c) :
    F.PolynomialSlowBound b w T (M + N) ⟨a.coord - c.coord⟩ := by
  intro α i
  change |(b.baseChange ℝ).repr (coefficients
    ((a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) -
      (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) α) i| ≤ _
  simp only [map_sub, Finsupp.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (ha α i) (hc α i)).trans_eq (add_div M N _).symm)

theorem polynomialRationalGrid_sub (b : Basis ι ℚ L) (w : σ → ℕ) (l : ℕ)
    (a c : (F.realification.adaptedPolynomialFiltration w).Group)
    (ha : F.PolynomialRationalGrid b w l a) (hc : F.PolynomialRationalGrid b w l c) :
    F.PolynomialRationalGrid b w l ⟨a.coord - c.coord⟩ := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zc, hzc⟩ := hc
  refine ⟨za - zc, ?_⟩
  funext z
  have hA := congrFun hza z
  have hC := congrFun hzc z
  change (za z : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
    (coefficients (a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2 at hA
  change (zc z : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
    (coefficients (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2 at hC
  change ((za z - zc z : ℤ) : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
    (coefficients ((a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) -
      (c.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) z.1) z.2
  simp only [Int.cast_sub, map_sub, Finsupp.sub_apply, mul_sub, hA, hC]

theorem polynomial_common_derivative_difference [Fintype σ]
    (b : Basis ι ℚ L) (T : σ → ℝ) (M N : ℝ) (l : ℕ)
    (V : Submodule ℚ (F.realification.adaptedLieSubalgebra (fun _ : σ => 1)))
    (B S S₀ R R₀ : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h h₀ : σ → ℚ) (ZB : F.realification.adaptedLieSubalgebra (fun _ : σ => 1))
    (hh : F.realification.adaptedLogDerivative h B.coord -
      (S.coord + dualAdjoint B R.coord + ZB) ∈ V)
    (hh₀ : F.realification.adaptedLogDerivative h₀ B.coord -
      (S₀.coord + dualAdjoint B R₀.coord + ZB) ∈ V)
    (hS : F.PolynomialSlowBound b (fun _ => 1) T M S)
    (hS₀ : F.PolynomialSlowBound b (fun _ => 1) T N S₀)
    (hR : F.PolynomialRationalGrid b (fun _ => 1) l R)
    (hR₀ : F.PolynomialRationalGrid b (fun _ => 1) l R₀) :
    (F.realification.adaptedLogDerivative (h - h₀) B.coord -
      ((S.coord - S₀.coord) + dualAdjoint B (R.coord - R₀.coord)) ∈ V) ∧
      F.PolynomialSlowBound b (fun _ => 1) T (M + N) ⟨S.coord - S₀.coord⟩ ∧
      F.PolynomialRationalGrid b (fun _ => 1) l ⟨R.coord - R₀.coord⟩ :=
  ⟨F.realification.adapted_common_derivative_difference V B h h₀
      S.coord S₀.coord R.coord R₀.coord ZB hh hh₀,
    F.polynomialSlowBound_sub b (fun _ => 1) T M N S S₀ hS hS₀,
    F.polynomialRationalGrid_sub b (fun _ => 1) l R R₀ hR hR₀⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealFastCoefficientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup H] [Module K H] {a d : ℕ}

def extendInitialCoordinates : (Fin a → K) →ₗ[K] (Fin d → K) where
  toFun x j := if h : j.val < a then x ⟨j.val, h⟩ else 0
  map_add' x y := by funext j; by_cases h : j.val < a <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j.val < a <;> simp [h]

@[simp] theorem extendInitialCoordinates_castLE (ha : a ≤ d) (x : Fin a → K) (i : Fin a) :
    extendInitialCoordinates x (Fin.castLE ha i) = x i := by
  simp [extendInitialCoordinates, i.isLt]

noncomputable def initialHorizontalEquiv (ha : a ≤ d) (b : Basis (Fin d) K E)
    (P : E →ₗ[K] H) (S : H →ₗ[K] E)
    (hsection : ∀ x, P (S x) = x)
    (hproj : ∀ x j, b.equivFun (S (P x)) j =
      if j.val < a then b.equivFun x j else 0) : (Fin a → K) ≃ₗ[K] H where
  toFun y := P (b.equivFun.symm (extendInitialCoordinates y))
  invFun x i := b.equivFun (S x) (Fin.castLE ha i)
  left_inv y := by
    funext i
    change b.equivFun (S (P (b.equivFun.symm (extendInitialCoordinates y))))
      (Fin.castLE ha i) = y i
    rw [hproj]
    simp only [LinearEquiv.apply_symm_apply, Fin.val_castLE, i.isLt, ite_true,
      extendInitialCoordinates_castLE]
  right_inv x := by
    have he : b.equivFun.symm
        (extendInitialCoordinates (fun i => b.equivFun (S x) (Fin.castLE ha i))) = S x := by
      apply b.equivFun.injective
      funext j
      rw [LinearEquiv.apply_symm_apply]
      change (if h : j.val < a then
        b.equivFun (S x) (Fin.castLE ha ⟨j.val, h⟩) else 0) = b.equivFun (S x) j
      split_ifs with hj
      · rfl
      · have h := hproj (S x) j
        simpa only [hsection, hj, ite_false] using h.symm
    change P (b.equivFun.symm
      (extendInitialCoordinates (fun i => b.equivFun (S x) (Fin.castLE ha i)))) = x
    rw [he, hsection]
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]

theorem initialHorizontalEquiv_symm_projection (ha : a ≤ d) (b : Basis (Fin d) K E)
    (P : E →ₗ[K] H) (S : H →ₗ[K] E)
    (hsection : ∀ x, P (S x) = x)
    (hproj : ∀ x j, b.equivFun (S (P x)) j =
      if j.val < a then b.equivFun x j else 0) (x : E) :
    (initialHorizontalEquiv ha b P S hsection hproj).symm (P x) =
      fun i => b.equivFun x (Fin.castLE ha i) := by
  funext i
  change b.equivFun (S (P x)) (Fin.castLE ha i) = _
  rw [hproj]
  simp only [Fin.val_castLE, i.isLt, ite_true]

theorem initialHorizontalEquiv_projection (ha : a ≤ d) (b : Basis (Fin d) K E)
    (P : E →ₗ[K] H) (S : H →ₗ[K] E)
    (hsection : ∀ x, P (S x) = x)
    (hproj : ∀ x j, b.equivFun (S (P x)) j =
      if j.val < a then b.equivFun x j else 0) (x : E) :
    initialHorizontalEquiv ha b P S hsection hproj
      (fun i => b.equivFun x (Fin.castLE ha i)) = P x := by
  rw [← initialHorizontalEquiv_symm_projection ha b P S hsection hproj x,
    LinearEquiv.apply_symm_apply]

end Erdos3

end

section

namespace Erdos3

theorem realDenominatorGrid_single {ι : Type*} [DecidableEq ι] (l : ℕ) (i : ι) :
    Pi.single i (1 : ℝ) ∈ realDenominatorGrid l := by
  refine ⟨Pi.single i (l : ℤ), ?_⟩
  funext j
  change ((Pi.single i (l : ℤ) : ι → ℤ) j : ℝ) =
    (l : ℝ) * (Pi.single i (1 : ℝ) : ι → ℝ) j
  by_cases h : j = i <;> simp [h]

theorem extendInitialCoordinates_grid {a d : ℕ} (l : ℕ) (x : Fin a → ℝ)
    (hx : x ∈ realDenominatorGrid l) :
    (extendInitialCoordinates x : Fin d → ℝ) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => if hi : i.val < a then z ⟨i.val, hi⟩ else 0, ?_⟩
  funext i
  change ((if hi : i.val < a then z ⟨i.val, hi⟩ else 0 : ℤ) : ℝ) =
    (l : ℝ) * (if hi : i.val < a then x ⟨i.val, hi⟩ else 0)
  by_cases hi : i.val < a
  · simpa only [hi, dite_true, Pi.smul_apply, smul_eq_mul] using congrFun hz ⟨i.val, hi⟩
  · simp only [hi, dite_false, Int.cast_zero, mul_zero]

theorem norm_extendInitialCoordinates_le {a d : ℕ} (x : Fin a → ℝ) :
    ‖(extendInitialCoordinates x : Fin d → ℝ)‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  change ‖if hi : i.val < a then x ⟨i.val, hi⟩ else 0‖ ≤ ‖x‖
  split_ifs with hi
  · exact norm_le_pi_norm x ⟨i.val, hi⟩
  · simpa only [norm_zero] using norm_nonneg x

theorem norm_extendInitialCoordinates {a d : ℕ} (ha : a ≤ d) (x : Fin a → ℝ) :
    ‖(extendInitialCoordinates x : Fin d → ℝ)‖ = ‖x‖ := by
  apply le_antisymm (norm_extendInitialCoordinates_le x)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := norm_le_pi_norm (extendInitialCoordinates x : Fin d → ℝ) (Fin.castLE ha i)
  simpa only [extendInitialCoordinates_castLE] using h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem firstCoefficientHorizontal_projector_repr
    (x : F.FirstCoefficientModule w) (z : FirstCoefficientIndex w ω) :
    (F.firstCoefficientBasis b ω hF w).repr
        (F.firstCoefficientHorizontalSection w (F.firstCoefficientHorizontal w x)) z =
      if z.val.1 = 0 then (F.firstCoefficientBasis b ω hF w).repr x z else 0 := by
  classical
  obtain ⟨p, rfl⟩ := F.firstCoefficientMap_surjective w x
  rw [F.firstCoefficientHorizontal_map, F.firstCoefficientHorizontalSection_mk]
  change (F.firstCoefficientBasis b ω hF w).repr
      (F.firstCoefficientMap w ⟨F.adaptedConstant w (coefficients p.val.val 0), _⟩) z = _
  rw [F.firstCoefficientBasis_repr_map, F.firstCoefficientBasis_repr_map]
  change b.repr (coefficients (monomial 0 (coefficients p.val.val 0)) z.val.1) z.val.2 = _
  by_cases hz : z.val.1 = 0
  · simp [hz, coefficients_monomial]
  · simp [hz, coefficients_monomial, Finsupp.single_eq_of_ne hz]

theorem firstCoefficientHorizontal_projector (x : F.FirstCoefficientModule w) :
    F.firstCoefficientHorizontalSection w (F.firstCoefficientHorizontal w x) =
      basisCoordinateProjection (F.firstCoefficientBasis b ω hF w) {z | z.val.1 = 0} x := by
  classical
  apply (F.firstCoefficientBasis b ω hF w).repr.injective
  ext z
  rw [F.firstCoefficientHorizontal_projector_repr, basisCoordinateProjection_repr]
  rfl

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem firstCoefficientHorizontal_eq_zero_iff
    (x : F.FirstCoefficientModule w) :
    F.firstCoefficientHorizontal w x = 0 ↔
      ∀ z : FirstCoefficientIndex w ω, z.val.1 = 0 →
        (F.firstCoefficientBasis b ω hF w).repr x z = 0 := by
  classical
  constructor
  · intro hx z hz
    have h := F.firstCoefficientHorizontal_projector_repr b ω hF w x z
    simpa only [hx, map_zero, Finsupp.zero_apply, hz, ite_true] using h.symm
  · intro hx
    have hp : F.firstCoefficientHorizontalSection w (F.firstCoefficientHorizontal w x) = 0 := by
      apply (F.firstCoefficientBasis b ω hF w).repr.injective
      ext z
      rw [F.firstCoefficientHorizontal_projector_repr, map_zero, Finsupp.zero_apply]
      split_ifs with hz
      · exact hx z hz
      · rfl
    have h := congrArg (F.firstCoefficientHorizontal w) hp
    simpa only [F.firstCoefficientHorizontal_section, map_zero] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem firstCoefficientRealEquiv_coordinates (x : ℝ ⊗[ℚ] F.FirstCoefficientModule w)
    (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr (F.firstCoefficientRealEquiv w x) z =
      ((F.firstCoefficientBasis b ω hF w).baseChange ℝ).repr x z := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r x =>
    obtain ⟨p, rfl⟩ := F.firstCoefficientMap_surjective w x
    have ht : r ⊗ₜ[ℚ] F.firstCoefficientMap w p =
        (F.firstCoefficientMap w).baseChange ℝ (r ⊗ₜ[ℚ] p) := rfl
    rw [ht, F.firstCoefficientRealEquiv_map]
    let q : F.realShiftedCoefficientSubmodule w 1 :=
      ⟨r ⊗ₜ[ℚ] p.val, Submodule.tmul_mem_baseChange_of_mem r p.property⟩
    change (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientMap w q) z =
      ((F.firstCoefficientBasis b ω hF w).baseChange ℝ).repr (r ⊗ₜ[ℚ] F.firstCoefficientMap w p) z
    rw [F.realFirstCoefficientBasis_repr_map]
    change ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr (r ⊗ₜ[ℚ] p.val)
        ((firstCoefficientSurvivorEquiv w ω).symm z).val.val =
      ((F.firstCoefficientBasis b ω hF w).baseChange ℝ).repr (r ⊗ₜ[ℚ] F.firstCoefficientMap w p) z
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      F.adaptedMonomialBasis_repr, F.firstCoefficientBasis_repr_map]
    rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realFirstCoefficientHorizontal_projector_repr
    (x : F.RealFirstCoefficientModule w) (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr
        (F.realFirstCoefficientHorizontalSection w (F.realFirstCoefficientHorizontal w x)) z =
      if z.val.1 = 0 then (F.realFirstCoefficientBasis b ω hF w).repr x z else 0 := by
  classical
  obtain ⟨x, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  change (F.realFirstCoefficientBasis b ω hF w).repr
    (F.firstCoefficientRealEquiv w ((F.firstCoefficientHorizontalSection w).baseChange ℝ
      ((F.firstCoefficientHorizontal w).baseChange ℝ
        ((F.firstCoefficientRealEquiv w).symm (F.firstCoefficientRealEquiv w x))))) z = _
  rw [LinearEquiv.symm_apply_apply, F.firstCoefficientRealEquiv_coordinates,
    F.firstCoefficientRealEquiv_coordinates]
  exact baseChange_coordinate_projector_repr (F.firstCoefficientBasis b ω hF w)
    (F.firstCoefficientHorizontal w) (F.firstCoefficientHorizontalSection w)
    (fun z => z.val.1 = 0) (F.firstCoefficientHorizontal_projector_repr b ω hF w) x z

theorem realFirstCoefficientHorizontal_projector (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientHorizontalSection w (F.realFirstCoefficientHorizontal w x) =
      basisCoordinateProjection (F.realFirstCoefficientBasis b ω hF w) {z | z.val.1 = 0} x := by
  classical
  apply (F.realFirstCoefficientBasis b ω hF w).repr.injective
  ext z
  rw [F.realFirstCoefficientHorizontal_projector_repr, basisCoordinateProjection_repr]
  rfl

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem realFirstCoefficientHorizontal_eq_zero_iff
    (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientHorizontal w x = 0 ↔
      ∀ z : FirstCoefficientIndex w ω, z.val.1 = 0 →
        (F.realFirstCoefficientBasis b ω hF w).repr x z = 0 := by
  classical
  constructor
  · intro hx z hz
    have h := F.realFirstCoefficientHorizontal_projector_repr b ω hF w x z
    simpa only [hx, map_zero, Finsupp.zero_apply, hz, ite_true] using h.symm
  · intro hx
    have hp : F.realFirstCoefficientHorizontalSection w (F.realFirstCoefficientHorizontal w x) = 0 := by
      apply (F.realFirstCoefficientBasis b ω hF w).repr.injective
      ext z
      rw [F.realFirstCoefficientHorizontal_projector_repr, map_zero, Finsupp.zero_apply]
      split_ifs with hz
      · exact hx z hz
      · rfl
    have h := congrArg (F.realFirstCoefficientHorizontal w) hp
    simpa only [F.realFirstCoefficientHorizontal_section, map_zero] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
  (b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U))
  (rows : Fin d → FirstCoefficientIndex w ω)
  (hblock : ∀ i j, (rows j).val.1 ≠ i.val.1 →
    b.repr ((F.realFirstCoefficientFastSubmodule w hw U).mkQ
      (F.realFirstCoefficientBasis e ω hF w i)) j = 0)

include hblock

theorem realFastCoefficientHorizontal_projector
    (x : F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :
    F.realFastCoefficientHorizontalSection w hw U (F.realFastCoefficientHorizontal w hw U x) =
      basisCoordinateProjection b {j | (rows j).val.1 = 0} x := by
  classical
  obtain ⟨x, rfl⟩ := (F.realFirstCoefficientFastSubmodule w hw U).mkQ_surjective x
  change (F.realFirstCoefficientFastSubmodule w hw U).mkQ
    (F.realFirstCoefficientHorizontalSection w (F.realFirstCoefficientHorizontal w x)) = _
  rw [F.realFirstCoefficientHorizontal_projector e ω hF w]
  exact basisBlockMap_commutes (F.realFirstCoefficientBasis e ω hF w) b
    (fun i => i.val.1) (fun j => (rows j).val.1)
    (F.realFirstCoefficientFastSubmodule w hw U).mkQ hblock 0 x

theorem realFastCoefficientHorizontal_projector_repr
    (x : F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U)
    (j : Fin d) :
    b.repr (F.realFastCoefficientHorizontalSection w hw U
      (F.realFastCoefficientHorizontal w hw U x)) j =
      if (rows j).val.1 = 0 then b.repr x j else 0 := by
  rw [F.realFastCoefficientHorizontal_projector e ω hF w hw U b rows hblock]
  exact basisCoordinateProjection_repr b {j | (rows j).val.1 = 0} x j

noncomputable def realFastCoefficientHorizontalEquiv {a : ℕ} (ha : a ≤ d)
    (hprefix : ∀ j, j.val < a ↔ (rows j).val.1 = 0) :
    (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :=
  initialHorizontalEquiv ha b (F.realFastCoefficientHorizontal w hw U)
    (F.realFastCoefficientHorizontalSection w hw U)
    (F.realFastCoefficientHorizontal_section w hw U) (fun x j => by
      change b.repr (F.realFastCoefficientHorizontalSection w hw U
        (F.realFastCoefficientHorizontal w hw U x)) j = _
      rw [F.realFastCoefficientHorizontal_projector_repr e ω hF w hw U b rows hblock]
      simp only [← hprefix j, Basis.equivFun_apply])

theorem realFastCoefficientHorizontalEquiv_projection {a : ℕ} (ha : a ≤ d)
    (hprefix : ∀ j, j.val < a ↔ (rows j).val.1 = 0)
    (x : F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :
    F.realFastCoefficientHorizontalEquiv e ω hF w hw U b rows hblock ha hprefix
      (fun i => b.equivFun x (Fin.castLE ha i)) = F.realFastCoefficientHorizontal w hw U x :=
  initialHorizontalEquiv_projection ha b (F.realFastCoefficientHorizontal w hw U)
    (F.realFastCoefficientHorizontalSection w hw U)
    (F.realFastCoefficientHorizontal_section w hw U) _ x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct Matrix

section Ambient

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem firstCoefficientRealEquiv_basis (i : FirstCoefficientIndex w ω) :
    F.firstCoefficientRealEquiv w ((F.firstCoefficientBasis e ω hF w).baseChange ℝ i) =
      F.realFirstCoefficientBasis e ω hF w i := by
  apply (F.realFirstCoefficientBasis e ω hF w).repr.injective
  ext j
  rw [F.firstCoefficientRealEquiv_coordinates]
  simp only [Basis.repr_self]

end Ambient

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

noncomputable def fastCoefficientRealEquiv :
    (ℝ ⊗[ℚ] (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U)) ≃ₗ[ℝ]
      (F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :=
  realTransportedQuotientEquiv (F.firstCoefficientFastSubmodule w hw U)
    (F.firstCoefficientRealEquiv w)

theorem fastCoefficientRealEquiv_mk (x : ℝ ⊗[ℚ] F.FirstCoefficientModule w) :
    F.fastCoefficientRealEquiv w hw U
        ((F.firstCoefficientFastSubmodule w hw U).mkQ.baseChange ℝ x) =
      (F.realFirstCoefficientFastSubmodule w hw U).mkQ (F.firstCoefficientRealEquiv w x) :=
  realTransportedQuotientEquiv_mk _ _ x

noncomputable def realFastCoefficientBasis
    (b : Basis κ ℚ (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U)) :
    Basis κ ℝ (F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :=
  realTransportedQuotientBasis (F.firstCoefficientFastSubmodule w hw U)
    (F.firstCoefficientRealEquiv w) b

theorem realFastCoefficientBasis_repr_basis
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis κ ℚ (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U))
    (i : FirstCoefficientIndex w ω) (j : κ) :
    (F.realFastCoefficientBasis w hw U b).repr
        ((F.realFirstCoefficientFastSubmodule w hw U).mkQ
          (F.realFirstCoefficientBasis e ω hF w i)) j =
      (b.repr ((F.firstCoefficientFastSubmodule w hw U).mkQ
        (F.firstCoefficientBasis e ω hF w i)) j : ℝ) := by
  rw [← F.firstCoefficientRealEquiv_basis e ω hF w i]
  exact realTransportedQuotientBasis_repr_basis _ _ _ b i j

theorem realFastCoefficientBasis_matrix
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℚ (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U)) :
    LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w)
        (F.realFastCoefficientBasis w hw U b) (F.realFirstCoefficientFastSubmodule w hw U).mkQ =
      (LinearMap.toMatrix (F.firstCoefficientBasis e ω hF w) b
        (F.firstCoefficientFastSubmodule w hw U).mkQ).map (Rat.castHom ℝ) := by
  ext j i
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
  exact F.realFastCoefficientBasis_repr_basis w hw U e ω hF b i j

theorem realFastCoefficientBasis_symm
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℚ (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U))
    (D : Matrix κ (FirstCoefficientIndex w ω) ℚ)
    (S : Matrix (FirstCoefficientIndex w ω) κ ℚ)
    (hD : LinearMap.toMatrix (F.firstCoefficientBasis e ω hF w) b
      (F.firstCoefficientFastSubmodule w hw U).mkQ = D)
    (hDS : D * S = 1) (y : κ → ℝ) :
    (F.realFastCoefficientBasis w hw U b).equivFun.symm y =
      (F.realFirstCoefficientFastSubmodule w hw U).mkQ
        ((F.realFirstCoefficientBasis e ω hF w).equivFun.symm
          (S.map (Rat.castHom ℝ) *ᵥ y)) := by
  apply quotient_basis_representative (F.realFirstCoefficientBasis e ω hF w)
    (F.realFastCoefficientBasis w hw U b) _ (D.map (Rat.castHom ℝ)) _ ?_
    (real_matrix_right_inverse D S hDS) y
  rw [F.realFastCoefficientBasis_matrix, hD]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ReducedProjectionBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

def reducedSquareDiagonalIndex (s : ℕ) (ω : ι → ℕ)
    (i : QuotientTopBasisIndex s ω) : ReducedSquareBasisIndex s ω :=
  ⟨Sum.inl i.val, i.property⟩

def reducedSquareDiagonalSymbolIndex (s : ℕ) (w : σ → ℕ) (ω : ι → ℕ)
    (z : QuotientTopSymbolIndex s w ω) : ReducedSquareSymbolIndex s w ω :=
  ⟨(z.val.1, reducedSquareDiagonalIndex s ω z.val.2), z.property⟩

variable (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem reducedSquareSnd_basis_repr [DecidableEq ι]
    (a : ReducedSquareBasisIndex s ω) (b : QuotientTopBasisIndex s ω) :
    (F.quotientTopBasis e ω hF).repr
      (F.reducedSquareSnd (F.reducedSquareBasis e ω hF a)) b =
      if a = reducedSquareDiagonalIndex s ω b then 1 else 0 := by
  classical
  dsimp only [reducedSquareBasis]
  rw [F.squareFiltration.quotientTopBasis_apply, F.reducedSquareSnd_mk,
    F.quotientTopBasis_repr_mk]
  rcases a with ⟨a, ha⟩
  cases a with
  | inl i =>
    change e.repr ((F.adaptedSquareBasis e ω (hF 2) (Sum.inl i)).val.2) b.val = _
    rw [F.adaptedSquareBasis_inl]
    simp [reducedSquareDiagonalIndex, Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  | inr i =>
    change e.repr ((F.adaptedSquareBasis e ω (hF 2) (Sum.inr i)).val.2) b.val = _
    rw [F.adaptedSquareBasis_inr]
    simp [reducedSquareDiagonalIndex, Subtype.ext_iff]

theorem reducedSquareSndSymbolMap_basis_repr [DecidableEq σ] [DecidableEq ι] (w : σ → ℕ)
    (a : ReducedSquareSymbolIndex s w ω) (b : QuotientTopSymbolIndex s w ω) :
    (F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolBasis e ω hF w a)) b =
      if a = reducedSquareDiagonalSymbolIndex s w ω b then 1 else 0 := by
  classical
  change (F.quotientTop.polynomialSymbolBasis _ _ _ w).repr
    (F.squareFiltration.quotientTop.filteredPolynomialSymbolMap F.quotientTop
      F.reducedSquareSnd F.reducedSquareSnd_mem w
      (F.squareFiltration.quotientTop.polynomialSymbolBasis _ _ _ w a)) b = _
  rw [filteredPolynomialSymbolMap_basis_repr, F.reducedSquareSnd_basis_repr e ω hF]
  simp [reducedSquareDiagonalSymbolIndex, Subtype.ext_iff, Prod.ext_iff, ite_and]

theorem reducedSquareSndSymbolMap_repr (w : σ → ℕ)
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w)
    (b : QuotientTopSymbolIndex s w ω) :
    (F.quotientTopSymbolBasis e ω hF w).repr (F.reducedSquareSndSymbolMap w x) b =
      (F.reducedSquareSymbolBasis e ω hF w).repr x
        (reducedSquareDiagonalSymbolIndex s w ω b) := by
  classical
  have h : ((F.quotientTopSymbolBasis e ω hF w).coord b).comp
      (F.reducedSquareSndSymbolMap w).toLinearMap =
      (F.reducedSquareSymbolBasis e ω hF w).coord
        (reducedSquareDiagonalSymbolIndex s w ω b) := by
    apply (F.reducedSquareSymbolBasis e ω hF w).ext
    intro a
    change (F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolBasis e ω hF w a)) b = _
    rw [F.reducedSquareSndSymbolMap_basis_repr e ω hF]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact DFunLike.congr_fun h x

theorem reducedSquareRealSymbolHom_repr (w : σ → ℕ)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (b : QuotientTopSymbolIndex s w ω) :
    ((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ).repr
        (F.reducedSquareRealSymbolHom w g).coord b =
      ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ).repr g.coord
        (reducedSquareDiagonalSymbolIndex s w ω b) := by
  classical
  have h : (((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ).coord b).comp
      ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ) =
      ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ).coord
        (reducedSquareDiagonalSymbolIndex s w ω b) := by
    apply ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ).ext
    intro a
    change ((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ).repr
      ((F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
        (((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ) a)) b = _
    rw [linearMap_baseChange_basis]
    change ((F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolBasis e ω hF w a)) b : ℝ) = _
    rw [F.reducedSquareSndSymbolMap_basis_repr e ω hF]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  exact DFunLike.congr_fun h g.coord

theorem reducedSquareRealSymbolHom_slow (w : σ → ℕ) (T : σ → ℝ) (M : ℝ)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T M g) :
    F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T M
      (F.reducedSquareRealSymbolHom w g) := by
  intro b
  change |((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ).repr
    (F.reducedSquareRealSymbolHom w g).coord b| ≤ _
  rw [F.reducedSquareRealSymbolHom_repr e ω hF]
  exact hg (reducedSquareDiagonalSymbolIndex s w ω b)

theorem reducedSquareRealSymbolHom_grid (w : σ → ℕ) (l : ℕ)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l g) :
    F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l
      (F.reducedSquareRealSymbolHom w g) := by
  obtain ⟨z, hz⟩ := hg
  refine ⟨fun b => z (reducedSquareDiagonalSymbolIndex s w ω b), ?_⟩
  funext b
  change (z (reducedSquareDiagonalSymbolIndex s w ω b) : ℝ) =
    (l : ℝ) * ((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ).repr
      (F.reducedSquareRealSymbolHom w g).coord b
  rw [F.reducedSquareRealSymbolHom_repr e ω hF]
  exact congrFun hz (reducedSquareDiagonalSymbolIndex s w ω b)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FirstCoefficientDerivativeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

include e ω hF

theorem realAdaptedPolynomialTensor_injective (w : σ → ℕ) :
    Function.Injective (F.realAdaptedPolynomialTensor w) := by
  intro x y hxy
  apply ((F.adaptedMonomialBasis e ω hF w).baseChange ℝ).repr.injective
  apply Finsupp.ext
  intro z
  have hc := congrArg (fun p : F.realification.adaptedLieSubalgebra w =>
    (e.baseChange ℝ).repr (VectorPolynomial.coefficients p.val z.val.1) z.val.2) hxy
  exact (F.realAdaptedPolynomialTensor_coordinates w e ω hF x z).symm.trans
    (hc.trans (F.realAdaptedPolynomialTensor_coordinates w e ω hF y z))

variable [Fintype σ]

theorem realAdaptedLogDerivative_mul (h : σ → ℚ)
    (P Q : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realAdaptedLogDerivative h (P * Q).coord =
      F.realAdaptedLogDerivative h P.coord + dualAdjoint P (F.realAdaptedLogDerivative h Q.coord) := by
  apply F.realAdaptedPolynomialTensor_injective e ω hF (fun _ => 1)
  rw [map_add, F.realAdaptedLogDerivative_tensor, F.realAdaptedLogDerivative_tensor,
    F.realAdaptedAdjoint_tensor, F.realAdaptedLogDerivative_tensor]
  have hh := F.realification.adaptedLogDerivative_mul h
    (F.realAdaptedPolynomialGroupHom (fun _ => 1) P)
    (F.realAdaptedPolynomialGroupHom (fun _ => 1) Q)
  rw [← map_mul] at hh
  exact hh

theorem realFirstCoefficientDirectionMap_mul_rat (h : σ → ℚ)
    (P Q : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realFirstCoefficientDirectionMap (P * Q).coord (fun i => (h i : ℝ)) =
      F.realFirstCoefficientDirectionMap P.coord (fun i => (h i : ℝ)) +
        F.realFirstCoefficientAdjoint (fun _ => 1) P
          (F.realFirstCoefficientDirectionMap Q.coord (fun i => (h i : ℝ))) := by
  rw [F.realFirstCoefficientDirectionMap_rat, F.realFirstCoefficientDirectionMap_rat,
    F.realFirstCoefficientDirectionMap_rat, F.realFirstCoefficientAdjoint_map, ← map_add]
  apply congrArg (F.realFirstCoefficientMap (fun _ => 1))
  exact Subtype.ext (F.realAdaptedLogDerivative_mul e ω hF h P Q)

theorem realFirstCoefficientDirectionMap_triple_rat (h : σ → ℚ)
    (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realFirstCoefficientDirectionMap (A * B * D).coord (fun i => (h i : ℝ)) =
      F.realFirstCoefficientDirectionMap A.coord (fun i => (h i : ℝ)) +
        F.realFirstCoefficientAdjoint (fun _ => 1) A
          (F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ))) +
        F.realFirstCoefficientAdjoint (fun _ => 1) (A * B)
          (F.realFirstCoefficientDirectionMap D.coord (fun i => (h i : ℝ))) := by
  rw [F.realFirstCoefficientDirectionMap_mul_rat e ω hF,
    F.realFirstCoefficientDirectionMap_mul_rat e ω hF]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

theorem realLinearMap_eq_of_rat_directions {σ E : Type*} [Fintype σ]
    [AddCommGroup E] [Module ℝ E] (f g : (σ → ℝ) →ₗ[ℝ] E)
    (h : ∀ v : σ → ℚ, f (fun i => (v i : ℝ)) = g (fun i => (v i : ℝ))) : f = g := by
  classical
  apply (Pi.basisFun ℝ σ).ext
  intro i
  have he : (fun j => ((Pi.single i (1 : ℚ) : σ → ℚ) j : ℝ)) = Pi.basisFun ℝ σ i := by
    funext j
    by_cases hij : j = i <;> simp [Pi.basisFun_apply, hij]
  simpa only [he] using h (Pi.single i 1)

end Erdos3

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

include e ω hF

theorem realFirstCoefficientDirectionMap_mul
    (P Q : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (h : σ → ℝ) :
    F.realFirstCoefficientDirectionMap (P * Q).coord h =
      F.realFirstCoefficientDirectionMap P.coord h +
        F.realFirstCoefficientAdjoint (fun _ => 1) P
          (F.realFirstCoefficientDirectionMap Q.coord h) := by
  have he := realLinearMap_eq_of_rat_directions
    (F.realFirstCoefficientDirectionMap (P * Q).coord)
    (F.realFirstCoefficientDirectionMap P.coord +
      (F.realFirstCoefficientAdjoint (fun _ => 1) P).toLinearMap.comp
        (F.realFirstCoefficientDirectionMap Q.coord))
    (F.realFirstCoefficientDirectionMap_mul_rat e ω hF · P Q)
  exact DFunLike.congr_fun he h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

def FirstCoefficientSlowBound (w : σ → ℕ) (T : σ → ℝ) (M : ℝ)
    (x : F.RealFirstCoefficientModule w) : Prop :=
  ∀ z : FirstCoefficientIndex w ω,
    |(F.realFirstCoefficientBasis b ω hF w).repr x z| ≤ M / monomialScale T z.val.1

def FirstCoefficientGrid (w : σ → ℕ) (l : ℕ) (x : F.RealFirstCoefficientModule w) : Prop :=
  (fun z : FirstCoefficientIndex w ω => (F.realFirstCoefficientBasis b ω hF w).repr x z) ∈
    realDenominatorGrid l

theorem firstCoefficientSlowBound_map (w : σ → ℕ) (T : σ → ℝ) (M : ℝ)
    (x : F.realShiftedCoefficientSubmodule w 1)
    (hx : F.RealAdaptedCoefficientBound b ω hF w T M x.val) :
    F.FirstCoefficientSlowBound b ω hF w T M (F.realFirstCoefficientMap w x) := by
  intro z
  rw [F.realFirstCoefficientBasis_repr_map]
  exact hx ((firstCoefficientSurvivorEquiv w ω).symm z).val.val

theorem firstCoefficientGrid_map (w : σ → ℕ) (l : ℕ)
    (x : F.realShiftedCoefficientSubmodule w 1)
    (hx : F.RealAdaptedCoefficientGrid b ω hF w l x.val) :
    F.FirstCoefficientGrid b ω hF w l (F.realFirstCoefficientMap w x) := by
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun z => v ((firstCoefficientSurvivorEquiv w ω).symm z).val.val, ?_⟩
  funext z
  change (v ((firstCoefficientSurvivorEquiv w ω).symm z).val.val : ℝ) =
    (l : ℝ) * (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientMap w x) z
  rw [F.realFirstCoefficientBasis_repr_map]
  exact congrFun hv ((firstCoefficientSurvivorEquiv w ω).symm z).val.val

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realFirstCoefficientSection :
    F.RealFirstCoefficientModule w →ₗ[ℝ] F.realShiftedCoefficientSubmodule w 1 :=
  supportedQuotientSection (F.realShiftedMonomialBasis b ω hF w 1)
    ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype)
    {z | Finsupp.weight w z.val.val.1 + 2 ≤ ω z.val.val.2}
    (F.realShiftedCoefficient_next_eq_span b ω hF w 1)

theorem realFirstCoefficientSection_rightInverse (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientMap w (F.realFirstCoefficientSection b ω hF w x) = x :=
  supportedQuotientSection_rightInverse _ _ _ _ x

theorem realFirstCoefficientSection_surviving_coordinate (x : F.RealFirstCoefficientModule w)
    (z : FirstCoefficientIndex w ω) :
    ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr
      (F.realFirstCoefficientSection b ω hF w x).val
      ((firstCoefficientSurvivorEquiv w ω).symm z).val.val =
      (F.realFirstCoefficientBasis b ω hF w).repr x z := by
  have h := F.realFirstCoefficientBasis_repr_map b ω hF w
    (F.realFirstCoefficientSection b ω hF w x) z
  rw [F.realFirstCoefficientSection_rightInverse] at h
  exact h.symm

theorem realFirstCoefficientSection_coordinate_zero (x : F.RealFirstCoefficientModule w)
    (z : AdaptedBasisIndex w ω) (hz : Finsupp.weight w z.val.1 + 1 ≠ ω z.val.2) :
    ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr
      (F.realFirstCoefficientSection b ω hF w x).val z = 0 := by
  by_cases hshift : Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2
  · have hnext : Finsupp.weight w z.val.1 + 2 ≤ ω z.val.2 := by omega
    calc
      _ = (F.realShiftedMonomialBasis b ω hF w 1).repr
          (F.realFirstCoefficientSection b ω hF w x) ⟨z, hshift⟩ :=
        (F.realShiftedMonomialBasis_repr b ω hF w 1 _ ⟨z, hshift⟩).symm
      _ = 0 := supportedQuotientSection_coordinate_zero
        (F.realShiftedMonomialBasis b ω hF w 1)
        ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype)
        {z | Finsupp.weight w z.val.val.1 + 2 ≤ ω z.val.val.2}
        (F.realShiftedCoefficient_next_eq_span b ω hF w 1) x ⟨z, hshift⟩ hnext
  · have hx := (F.realFirstCoefficientSection b ω hF w x).property
    exact (basis_mem_span_image_iff ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ)
      {z | Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2} _).mp
        ((F.realShiftedCoefficient_eq_span b ω hF w 1).le hx) z hshift

theorem realFirstCoefficientSection_coordinate (x : F.RealFirstCoefficientModule w)
    (z : AdaptedBasisIndex w ω) :
    ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr
      (F.realFirstCoefficientSection b ω hF w x).val z =
      if hz : Finsupp.weight w z.val.1 + 1 = ω z.val.2 then
        (F.realFirstCoefficientBasis b ω hF w).repr x ⟨z.val, hz⟩ else 0 := by
  split_ifs with hz
  · exact F.realFirstCoefficientSection_surviving_coordinate b ω hF w x ⟨z.val, hz⟩
  · exact F.realFirstCoefficientSection_coordinate_zero b ω hF w x z hz

theorem realFirstCoefficientSection_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound b ω hF w T M x) :
    F.RealAdaptedCoefficientBound b ω hF w T M (F.realFirstCoefficientSection b ω hF w x).val := by
  intro z
  rw [F.realFirstCoefficientSection_coordinate]
  split_ifs with hz
  · exact hx ⟨z.val, hz⟩
  · rw [abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT _).le

theorem realFirstCoefficientSection_grid (l : ℕ) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientGrid b ω hF w l x) :
    F.RealAdaptedCoefficientGrid b ω hF w l (F.realFirstCoefficientSection b ω hF w x).val := by
  classical
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun z => if hz : Finsupp.weight w z.val.1 + 1 = ω z.val.2 then v ⟨z.val, hz⟩ else 0, ?_⟩
  funext z
  change ((if hz : Finsupp.weight w z.val.1 + 1 = ω z.val.2 then v ⟨z.val, hz⟩ else 0 : ℤ) : ℝ) =
    (l : ℝ) * ((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr
      (F.realFirstCoefficientSection b ω hF w x).val z
  rw [F.realFirstCoefficientSection_coordinate]
  split_ifs with hz
  · exact congrFun hv ⟨z.val, hz⟩
  · simp only [Int.cast_zero, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def realAdaptedConstant :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :=
  (F.adaptedConstantLieHom w).toLinearMap.baseChange ℝ

theorem realAdaptedConstant_mem_first (x : ℝ ⊗[ℚ] L) :
    F.realAdaptedConstant w x ∈ F.realShiftedCoefficientSubmodule w 1 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul r x =>
    exact Submodule.tmul_mem_baseChange_of_mem r (F.adaptedConstant_mem_shiftedIdeal w x)

theorem realAdaptedConstant_tensor (x : ℝ ⊗[ℚ] L) :
    F.realAdaptedPolynomialTensor w (F.realAdaptedConstant w x) =
      F.realification.adaptedConstant w x := by
  classical
  change F.realAdaptedPolynomialTensor w (F.realAdaptedConstant w x) =
    F.realification.adaptedConstantLieHom w x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    apply Subtype.ext
    apply coefficients.injective
    ext α
    change coefficients (F.realAdaptedPolynomialMap w (r ⊗ₜ[ℚ] F.adaptedConstant w x)) α =
      coefficients (monomial 0 (r ⊗ₜ[ℚ] x)) α
    rw [F.realAdaptedPolynomialMap_coefficient_tmul]
    change r ⊗ₜ[ℚ] coefficients (monomial 0 x) α = _
    simp only [coefficients_monomial, Finsupp.single_apply]
    split_ifs <;> simp

noncomputable def realFirstCoefficientConstant :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] F.RealFirstCoefficientModule w :=
  (F.realFirstCoefficientMap w).comp
    ((F.realAdaptedConstant w).codRestrict (F.realShiftedCoefficientSubmodule w 1)
      (F.realAdaptedConstant_mem_first w))

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realFirstCoefficientOfPolynomial_constant (x : ℝ ⊗[ℚ] L) :
    F.realFirstCoefficientOfPolynomial b ω hF w (monomial 0 x) =
      F.realFirstCoefficientConstant w x := by
  have hc := congrArg (fun p : F.realification.adaptedLieSubalgebra w => p.val)
    (F.realAdaptedConstant_tensor w x)
  change F.realAdaptedPolynomialMap w (F.realAdaptedConstant w x) = monomial 0 x at hc
  rw [← hc]
  exact F.realFirstCoefficientOfPolynomial_map b ω hF w
    ⟨F.realAdaptedConstant w x, F.realAdaptedConstant_mem_first w x⟩

theorem realFirstCoefficientConstant_coordinate [DecidableEq σ] (x : ℝ ⊗[ℚ] L)
    (z : FirstCoefficientIndex w ω) :
    (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientConstant w x) z =
      if z.val.1 = 0 then (b.baseChange ℝ).repr x z.val.2 else 0 := by
  classical
  rw [← F.realFirstCoefficientOfPolynomial_constant w b ω hF,
    F.realFirstCoefficientOfPolynomial_coordinate, coefficients_monomial]
  by_cases hz : z.val.1 = 0
  · simp only [hz, Finsupp.single_eq_same, ite_true]
  · rw [Finsupp.single_eq_of_ne hz, map_zero, Finsupp.zero_apply, ite_eq_right hz]

theorem realFirstCoefficientConstant_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (M : ℝ) (hM : 0 ≤ M) (x : ℝ ⊗[ℚ] L)
    (hx : ∀ i, |(b.baseChange ℝ).repr x i| ≤ M) :
    F.FirstCoefficientSlowBound b ω hF w T M (F.realFirstCoefficientConstant w x) := by
  classical
  intro z
  rw [F.realFirstCoefficientConstant_coordinate w b ω hF]
  split_ifs with hz
  · simpa only [hz, monomialScale_zero, div_one] using hx z.val.2
  · rw [abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT _).le

theorem realFirstCoefficientConstant_grid (l : ℕ) (x : ℝ ⊗[ℚ] L)
    (hx : (fun i => (b.baseChange ℝ).repr x i) ∈ realDenominatorGrid l) :
    F.FirstCoefficientGrid b ω hF w l (F.realFirstCoefficientConstant w x) := by
  classical
  obtain ⟨a, ha⟩ := hx
  refine ⟨fun z => if z.val.1 = 0 then a z.val.2 else 0, ?_⟩
  funext z
  change ((if z.val.1 = 0 then a z.val.2 else 0 : ℤ) : ℝ) =
    (l : ℝ) * (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientConstant w x) z
  rw [F.realFirstCoefficientConstant_coordinate w b ω hF]
  split_ifs
  · exact congrFun ha z.val.2
  · simp only [Int.cast_zero, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

section Transfer

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem firstCoefficientAdjoint_bound_of_polynomial_bound (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (g : F.RealAdaptedPolynomialGroup w) (C : ℝ)
    (hpoly : ∀ y, F.RealAdaptedCoefficientBound b ω hF w T 1 y →
      F.RealAdaptedCoefficientBound b ω hF w T C (dualAdjoint g y))
    {M : ℝ} (hM : 0 ≤ M) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound b ω hF w T M x) :
    F.FirstCoefficientSlowBound b ω hF w T (C * M) (F.realFirstCoefficientAdjoint w g x) := by
  refine weighted_linear_bound_of_unit (F.realFirstCoefficientBasis b ω hF w)
    (F.realFirstCoefficientBasis b ω hF w) (fun z => monomialScale T z.val.1)
    (fun z => monomialScale T z.val.1) (F.realFirstCoefficientAdjoint w g).toLinearMap C ?_ hM x hx
  intro y hy
  change F.FirstCoefficientSlowBound b ω hF w T C (F.realFirstCoefficientAdjoint w g y)
  rw [← F.realFirstCoefficientSection_rightInverse b ω hF w y, F.realFirstCoefficientAdjoint_map]
  apply F.firstCoefficientSlowBound_map
  exact hpoly _ (F.realFirstCoefficientSection_slow b ω hF w T hT zero_le_one y hy)

theorem firstCoefficientAdjoint_grid_of_polynomial_grid
    (g : F.RealAdaptedPolynomialGroup w) (l m : ℕ)
    (hpoly : ∀ y, F.RealAdaptedCoefficientGrid b ω hF w l y →
      F.RealAdaptedCoefficientGrid b ω hF w m (dualAdjoint g y))
    (x : F.RealFirstCoefficientModule w) (hx : F.FirstCoefficientGrid b ω hF w l x) :
    F.FirstCoefficientGrid b ω hF w m (F.realFirstCoefficientAdjoint w g x) := by
  rw [← F.realFirstCoefficientSection_rightInverse b ω hF w x, F.realFirstCoefficientAdjoint_map]
  apply F.firstCoefficientGrid_map
  exact hpoly _ (F.realFirstCoefficientSection_grid b ω hF w l x hx)

end Transfer

theorem exists_firstCoefficient_adjoint_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ g : F.RealAdaptedPolynomialGroup w,
      F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) g.coord →
      ∀ (M : ℝ), 0 ≤ M → ∀ x : F.RealFirstCoefficientModule w,
      F.FirstCoefficientSlowBound b ω hF w T M x →
      F.FirstCoefficientSlowBound b ω hF w T (Real.exp ((p + C) ^ C) * M)
        (F.realFirstCoefficientAdjoint w g x) := by
  have hex := exists_scaled_polynomial_dual_bound s a
  obtain ⟨C, hC, hbound⟩ := hex
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hc T hT g hg M hM x hx
  have had := (hbound F b ω hF w hw H p hH hp hι hσ hHp hc T hT).2
  apply F.firstCoefficientAdjoint_bound_of_polynomial_bound b ω hF w T hT g
    (Real.exp ((p + C) ^ C)) ?_ hM x hx
  intro y hy
  exact had g y hg (F.realAdaptedCoefficientBound_mono b ω hF w T hT
    (Real.one_le_exp (by positivity)) y hy)

theorem exists_firstCoefficient_operation_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
          (x : F.RealFirstCoefficientModule (fun _ : σ => 1)),
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l g.coord →
          F.FirstCoefficientGrid b ω hF (fun _ => 1) l x →
          F.FirstCoefficientGrid b ω hF (fun _ => 1) m (F.realFirstCoefficientAdjoint (fun _ => 1) g x)) ∧
        (∀ x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1),
          F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l x →
          ∀ h : σ → ℤ, F.FirstCoefficientGrid b ω hF (fun _ => 1) m
            (F.realFirstCoefficientDirectionMap x (fun i => (h i : ℝ)))) := by
  have hex := exists_real_adapted_dual_grid s
  obtain ⟨C, hC, hgrid⟩ := hex
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  have hdata := hgrid F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hdata
  refine ⟨m, hm, hmp, hlm, ?_, ?_⟩
  · intro g x hg hx
    exact F.firstCoefficientAdjoint_grid_of_polynomial_grid b ω hF (fun _ => 1)
      g l m (fun y hy => had g y hg hy) x hx
  · intro x hx h
    have he := F.realFirstCoefficientDirectionMap_rat x (fun i => (h i : ℚ))
    simp only [Rat.cast_intCast] at he
    rw [he]
    exact F.firstCoefficientGrid_map b ω hF (fun _ => 1) m _ (hlog x hx h)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realFirstCoefficientOfPolynomial_adjoint (w : σ → ℕ)
    (g : F.RealAdaptedPolynomialGroup w) (x : F.realShiftedCoefficientSubmodule w 1) :
    F.realFirstCoefficientOfPolynomial b ω hF w
      (dualAdjoint (F.realAdaptedPolynomialGroupHom w g) (F.realAdaptedPolynomialTensor w x.val)).val =
      F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientMap w x) := by
  rw [← F.realAdaptedAdjoint_tensor, F.realFirstCoefficientAdjoint_map]
  let y : F.realShiftedCoefficientSubmodule w 1 :=
    ⟨dualAdjoint g x.val, dualAdjoint_real_mem_of_invariant ⊤ _
      (fun a _ c hc => F.realShiftedCoefficient_lie_mem w 1 a c hc) g (by trivial) x.val x.property⟩
  change F.realFirstCoefficientOfPolynomial b ω hF w (F.realAdaptedPolynomialMap w y.val) =
    F.realFirstCoefficientMap w y
  exact F.realFirstCoefficientOfPolynomial_map b ω hF w y

theorem realFirstCoefficientOfPolynomial_adjoint_constant (w : σ → ℕ)
    (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] L) :
    F.realFirstCoefficientOfPolynomial b ω hF w
      (dualAdjoint (F.realAdaptedPolynomialGroupHom w g) (F.realification.adaptedConstant w x)).val =
      F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientConstant w x) := by
  rw [← F.realAdaptedConstant_tensor]
  exact F.realFirstCoefficientOfPolynomial_adjoint b ω hF w g
    ⟨F.realAdaptedConstant w x, F.realAdaptedConstant_mem_first w x⟩

variable [Fintype σ]

theorem realFirstCoefficientOfPolynomial_logDerivative (h : σ → ℚ)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realFirstCoefficientOfPolynomial b ω hF (fun _ => 1)
      (F.realification.adaptedLogDerivative h (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)).val =
      F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) := by
  rw [← F.realAdaptedLogDerivative_tensor, F.realFirstCoefficientDirectionMap_rat]
  let y : F.realShiftedCoefficientSubmodule (fun _ : σ => 1) 1 :=
    ⟨F.realAdaptedLogDerivative h g.coord, F.realAdaptedLogDerivative_mem_first h g.coord⟩
  change F.realFirstCoefficientOfPolynomial b ω hF (fun _ => 1)
    (F.realAdaptedPolynomialMap (fun _ => 1) y.val) = F.realFirstCoefficientMap (fun _ => 1) y
  exact F.realFirstCoefficientOfPolynomial_map b ω hF (fun _ => 1) y

theorem realFirstCoefficientOfPolynomial_normalizedRelativeLog (h : σ → ℚ)
    (e m : ℝ ⊗[ℚ] L) (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realFirstCoefficientOfPolynomial b ω hF (fun _ => 1)
      (F.realification.normalizedRelativeLog h e m
        (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)).val =
      F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
        F.realFirstCoefficientConstant (fun _ => 1) e -
        F.realFirstCoefficientAdjoint (fun _ => 1) g (F.realFirstCoefficientConstant (fun _ => 1) m) := by
  have he := F.realification.filteredFirstJet_normalizedRelativeLog h e m
    (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)
  rw [F.realFirstCoefficientOfPolynomial_eq_of_firstJet b ω hF (fun _ => 1) _ _ he]
  change F.realFirstCoefficientOfPolynomial b ω hF (fun _ => 1)
    ((F.realification.adaptedLogDerivative h
        (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)).val - monomial 0 e -
      (dualAdjoint (F.realAdaptedPolynomialGroupHom (fun _ => 1) g)
        (F.realification.adaptedConstant (fun _ => 1) m)).val) = _
  rw [map_sub, map_sub, F.realFirstCoefficientOfPolynomial_logDerivative,
    F.realFirstCoefficientOfPolynomial_constant, F.realFirstCoefficientOfPolynomial_adjoint_constant]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_firstCoefficient_coordinate_derivative_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1),
      F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp ((p + 2) ^ a)) x →
      ∀ i : σ, F.FirstCoefficientSlowBound b ω hF (fun _ => 1) T
        (Real.exp ((p + C) ^ C) * ((s : ℝ) * Real.exp ((p + 2) ^ a) / T i))
        (F.realFirstCoefficientDirectionMap x (Pi.single i 1)) := by
  have hex := exists_scaled_polynomial_dual_bound s a
  obtain ⟨C, hC, hbound⟩ := hex
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT x hx i
  let Φ := dualRealLogarithmicDifferential
    (hnil := (F.adaptedPolynomialFiltration (fun _ : σ => 1)).realification.lowerCentralSeries_eq_bot) x
  have hunit : ∀ y, F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T 1 y →
      F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C)) (Φ y) := by
    intro y hy
    have hy' := F.realAdaptedCoefficientBound_mono b ω hF (fun _ : σ => 1) T hT
      (Real.one_le_exp (by positivity : 0 ≤ (p + 2) ^ a)) y hy
    have hlog := (hbound F b ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
      H p hH hp hι hσ hHp hc T hT).1
    change F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
      (dualLogDerivative ⟨dualConstantLie x + dualInfinitesimal y⟩)
    apply hlog
    · simpa only [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero] using hx
    · simpa only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add] using hy'
  have hderiv := F.realAdaptedDirectionalDerivative_single_bound b ω hF T hT
    (Real.exp_nonneg _) x hx i
  have hout : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T
      (Real.exp ((p + C) ^ C) * ((s : ℝ) * Real.exp ((p + 2) ^ a) / T i))
      (F.realAdaptedLogDerivative (Pi.single i 1) x) := by
    change F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T
      (Real.exp ((p + C) ^ C) * ((s : ℝ) * Real.exp ((p + 2) ^ a) / T i))
      (Φ (F.realAdaptedDirectionalDerivative (Pi.single i 1) x))
    exact weighted_linear_bound_of_unit
      ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
      ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
      (fun z => monomialScale T z.val.1) (fun z => monomialScale T z.val.1)
      Φ (Real.exp ((p + C) ^ C)) hunit
      (div_nonneg (mul_nonneg (Nat.cast_nonneg s) (Real.exp_nonneg _)) (hT i).le) _ hderiv
  have hsingle : (fun j => ((Pi.single i (1 : ℚ) : σ → ℚ) j : ℝ)) = Pi.single i 1 := by
    ext j
    by_cases hji : j = i <;> simp [hji]
  rw [← hsingle, F.realFirstCoefficientDirectionMap_rat]
  exact F.firstCoefficientSlowBound_map b ω hF (fun _ => 1) T _ _ hout

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FirstCoefficientDimension
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι : Type*} (w : σ → ℕ) (ω : ι → ℕ)

def firstCoefficientIndexEmbedding : FirstCoefficientIndex w ω ↪ AdaptedBasisIndex w ω where
  toFun z := ⟨z.val, (Nat.le_add_right _ 1).trans z.property.le⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : AdaptedBasisIndex w ω => z.val) h

variable [Fintype σ] [Fintype ι] (s : ℕ) (hw : ∀ i, 0 < w i) (hω : ∀ i, ω i ≤ s)

@[instance_reducible] noncomputable def firstCoefficientIndexFintype :
    Fintype (FirstCoefficientIndex w ω) := by
  letI := adaptedBasisIndexFintype w ω s hw hω
  exact Fintype.ofInjective (firstCoefficientIndexEmbedding w ω) (firstCoefficientIndexEmbedding w ω).injective

include hw hω in
theorem firstCoefficientIndex_card_le [Fintype (FirstCoefficientIndex w ω)] :
    Fintype.card (FirstCoefficientIndex w ω) ≤ Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  let := adaptedBasisIndexFintype w ω s hw hω
  exact (Fintype.card_le_of_injective _ (firstCoefficientIndexEmbedding w ω).injective).trans
    (adaptedBasisIndex_card_le w ω s hw hω)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hw hF

theorem firstCoefficientModule_finiteDimensional : FiniteDimensional ℚ (F.FirstCoefficientModule w) := by
  let := firstCoefficientIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  exact (F.firstCoefficientBasis b ω hF w).finiteDimensional_of_finite

theorem realFirstCoefficientModule_finiteDimensional :
    FiniteDimensional ℝ (F.RealFirstCoefficientModule w) := by
  let := firstCoefficientIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  exact (F.realFirstCoefficientBasis b ω hF w).finiteDimensional_of_finite

theorem realFirstCoefficientModule_finrank_le :
    finrank ℝ (F.RealFirstCoefficientModule w) ≤ Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  let := firstCoefficientIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  rw [finrank_eq_card_basis (F.realFirstCoefficientBasis b ω hF w)]
  exact firstCoefficientIndex_card_le w ω s hw (F.adaptedBasis_weight_le_step b ω hF)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealReducedFastKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem reducedSquareRealFastRelative_lie_eq_zero (hw : ∀ i, 0 < w i)
    {v z : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hv : v ∈ (F.reducedSquareFastRelativeSubmodule w W).baseChange ℝ)
    (hz : z ∈ (F.reducedSquareFastRelativeSubmodule w W).baseChange ℝ) :
    ⁅v, z⁆ = 0 := by
  have h := lie_mem_real_baseChange (F.reducedSquareFastRelativeSubmodule w W)
    (F.reducedSquareFastRelativeSubmodule w W) ⊥
    (fun a ha b hb => (Submodule.mem_bot ℚ).mpr
      (F.reducedSquareFastRelative_lie_eq_zero w W hw ha hb)) hv hz
  simpa only [Submodule.baseChange_bot, Submodule.mem_bot] using h

theorem reducedSquareRealFastRelative_action_mem (hw : ∀ i, 0 < w i)
    {u : ℝ ⊗[ℚ] F.quotientTop.PolynomialSymbol w}
    (hu : u ∈ realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w W))
    {v : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hv : v ∈ (F.reducedSquareFastRelativeSubmodule w W).baseChange ℝ) :
    ⁅(F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ u, v⁆ ∈
      (F.reducedSquareFastRelativeSubmodule w W).baseChange ℝ := by
  let P := (F.reducedSquareFastDiagonalSubalgebra w W).toSubmodule
  let K := F.reducedSquareFastRelativeSubmodule w W
  let d := (F.reducedSquareDiagonalSymbolMap w).toLinearMap
  have hu' : d.baseChange ℝ u ∈ (P.map d).baseChange ℝ := by
    rw [realification_map]
    exact ⟨u, hu, rfl⟩
  have hclosed : ∀ x ∈ P.map d, ∀ y ∈ K, ⁅x, y⁆ ∈ K := by
    rintro x ⟨y, hy, rfl⟩ z hz
    exact F.reducedSquareFastRelative_action_mem w W hw hy hz
  exact lie_mem_real_baseChange (P.map d) K K hclosed hu' hv

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedDiagonalBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem reducedSquareDiagonal_basis (a : QuotientTopBasisIndex s ω) :
    F.reducedSquareDiagonal (F.quotientTopBasis e ω hF a) =
      F.reducedSquareBasis e ω hF (reducedSquareDiagonalIndex s ω a) := by
  rw [F.quotientTopBasis_apply, F.reducedSquareDiagonal_mk]
  change _ = F.squareFiltration.quotientTopBasis (F.adaptedSquareBasis e ω (hF 2))
    (squareBasisWeight ω) (F.adaptedSquareBasis_layers e ω hF) _
  rw [F.squareFiltration.quotientTopBasis_apply]
  congr 1
  apply Subtype.ext
  exact (F.adaptedSquareBasis_inl e ω (hF 2) a.val).symm

theorem reducedSquareDiagonal_basis_height
    (a : QuotientTopBasisIndex s ω) (b : ReducedSquareBasisIndex s ω) :
    RationalHeightLE ((F.reducedSquareBasis e ω hF).repr
      (F.reducedSquareDiagonal (F.quotientTopBasis e ω hF a)) b) 1 := by
  rw [F.reducedSquareDiagonal_basis]
  exact basis_repr_height_one (F.reducedSquareBasis e ω hF) _ _

theorem reducedSquareDiagonalSymbolMap_basis_height (w : σ → ℕ)
    (a : QuotientTopSymbolIndex s w ω) (b : ReducedSquareSymbolIndex s w ω) :
    RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr
      (F.reducedSquareDiagonalSymbolMap w (F.quotientTopSymbolBasis e ω hF w a)) b) 1 :=
  filteredPolynomialSymbolMap_basis_height F.quotientTop F.squareFiltration.quotientTop
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    (F.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
    (F.reducedSquareBasis_layers e ω hF) F.reducedSquareDiagonal F.reducedSquareDiagonal_mem
    w le_rfl (fun i j => F.reducedSquareDiagonal_basis_height e ω hF j i) a b

theorem reducedSquareDiagonalSymbolMap_monomial_blocks (w : σ → ℕ)
    (a : QuotientTopSymbolIndex s w ω) (b : ReducedSquareSymbolIndex s w ω)
    (hab : b.val.1 ≠ a.val.1) :
    (F.reducedSquareSymbolBasis e ω hF w).repr
      (F.reducedSquareDiagonalSymbolMap w (F.quotientTopSymbolBasis e ω hF w a)) b = 0 :=
  filteredPolynomialSymbolMap_monomial_blocks F.quotientTop F.squareFiltration.quotientTop
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    (F.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
    (F.reducedSquareBasis_layers e ω hF) F.reducedSquareDiagonal F.reducedSquareDiagonal_mem
    w a b hab

variable (w : σ → ℕ) [Fintype (QuotientTopSymbolIndex s w ω)]
  [Fintype (ReducedSquareSymbolIndex s w ω)]

theorem reducedSquareRealDiagonalHom_coord
    (g : F.quotientTop.RealPolynomialSymbolGroup w) :
    (F.reducedSquareRealDiagonalHom w g).coord =
      (F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ g.coord := rfl

theorem reducedSquareDiagonalSymbolMap_real_matrix
    [DecidableEq (QuotientTopSymbolIndex s w ω)] :
    LinearMap.toMatrix ((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ)
      ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ)
        ((F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ) =
      (LinearMap.toMatrix (F.quotientTopSymbolBasis e ω hF w)
        (F.reducedSquareSymbolBasis e ω hF w) (F.reducedSquareDiagonalSymbolMap w).toLinearMap).map
          (Rat.castHom ℝ) := by
  ext i j
  rw [LinearMap.toMatrix_apply, linearMap_baseChange_basis]
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Rat.coe_castHom]

theorem reducedSquareRealDiagonalHom_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (M : ℝ) (hM : 0 ≤ M) (g : F.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T M g) :
    F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
      (((Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) + 1) * 2 * M)
      (F.reducedSquareRealDiagonalHom w g) := by
  classical
  let D := LinearMap.toMatrix (F.quotientTopSymbolBasis e ω hF w)
    (F.reducedSquareSymbolBasis e ω hF w) (F.reducedSquareDiagonalSymbolMap w).toLinearMap
  intro i
  have h := rational_coordinate_map_weighted
    ((F.quotientTopSymbolBasis e ω hF w).baseChange ℝ)
    ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ)
    ((F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ)
    D (F.reducedSquareDiagonalSymbolMap_real_matrix e ω hF w)
    (fun j => j.val.1) (fun j => j.val.1)
    (fun i j hij => by
      dsimp only [D]
      rw [LinearMap.toMatrix_apply]
      exact F.reducedSquareDiagonalSymbolMap_monomial_blocks e ω hF w j i hij)
    1 (fun i j => by
      dsimp only [D]
      rw [LinearMap.toMatrix_apply]
      exact_mod_cast (F.reducedSquareDiagonalSymbolMap_basis_height e ω hF w j i).1)
    (monomialScale T) (monomialScale_pos T hT) hM g.coord hg i
  change |((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ).repr
    (F.reducedSquareRealDiagonalHom w g).coord i| ≤ _
  rw [F.reducedSquareRealDiagonalHom_coord]
  simpa only [Basis.equivFun_apply, NNReal.coe_one, one_add_one_eq_two] using h

theorem reducedSquareRealDiagonalHom_grid (l : ℕ)
    (g : F.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l g) :
    F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l
      (F.reducedSquareRealDiagonalHom w g) := by
  change (fun z => ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ).repr
    (F.reducedSquareRealDiagonalHom w g).coord z) ∈
      realDenominatorGrid l
  rw [F.reducedSquareRealDiagonalHom_coord]
  exact scalarExtension_grid_of_height_one (F.quotientTopSymbolBasis e ω hF w)
    (F.reducedSquareSymbolBasis e ω hF w) (F.reducedSquareDiagonalSymbolMap w).toLinearMap
    (fun i j => F.reducedSquareDiagonalSymbolMap_basis_height e ω hF w j i) l g.coord hg

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.LayerOneCoefficientBasis
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

abbrev LayerOneBasisIndex (ω : ι → ℕ) := {i : ι // ¬ 2 ≤ ω i}

noncomputable def layerOneBasis : Basis (LayerOneBasisIndex ω) ℚ (L ⧸ F.layer 2) :=
  supportedQuotientBasis e (F.layer 2) {i | 2 ≤ ω i} (hF 2)

theorem layerOneBasis_repr_mk (x : L) (i : LayerOneBasisIndex ω) :
    (F.layerOneBasis e ω hF).repr ((F.layer 2).mkQ x) i = e.repr x i :=
  supportedQuotientBasis_repr_mk e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x i

def horizontalCoefficientIndex (w : σ → ℕ) (i : LayerOneBasisIndex ω) :
    FirstCoefficientIndex w ω :=
  ⟨(0, i.val), by
    have hp := F.adaptedBasis_weight_pos e ω hF i.val
    have hi := i.property
    simp only [map_zero, Nat.zero_add]
    omega⟩

def layerOneIndexOfConstant (w : σ → ℕ) (z : FirstCoefficientIndex w ω)
    (hz : z.val.1 = 0) : LayerOneBasisIndex ω :=
  ⟨z.val.2, by
    have h := z.property
    rw [hz, map_zero] at h
    omega⟩

theorem horizontalCoefficientIndex_of_constant (w : σ → ℕ)
    (z : FirstCoefficientIndex w ω) (hz : z.val.1 = 0) :
    F.horizontalCoefficientIndex e ω hF w (layerOneIndexOfConstant ω w z hz) = z := by
  apply Subtype.ext
  exact Prod.ext hz.symm rfl

theorem firstCoefficientHorizontal_coordinates (w : σ → ℕ)
    (x : F.FirstCoefficientModule w) (i : LayerOneBasisIndex ω) :
    (F.layerOneBasis e ω hF).repr (F.firstCoefficientHorizontal w x) i =
      (F.firstCoefficientBasis e ω hF w).repr x (F.horizontalCoefficientIndex e ω hF w i) := by
  obtain ⟨x, rfl⟩ := F.firstCoefficientMap_surjective w x
  rw [F.firstCoefficientHorizontal_map, F.layerOneBasis_repr_mk,
    F.firstCoefficientBasis_repr_map]
  rfl

theorem realFirstCoefficientHorizontal_coordinates (w : σ → ℕ)
    (x : F.RealFirstCoefficientModule w) (i : LayerOneBasisIndex ω) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).repr (F.realFirstCoefficientHorizontal w x) i =
      (F.realFirstCoefficientBasis e ω hF w).repr x
        (F.horizontalCoefficientIndex e ω hF w i) := by
  obtain ⟨x, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  change ((F.layerOneBasis e ω hF).baseChange ℝ).repr
    ((F.firstCoefficientHorizontal w).baseChange ℝ
      ((F.firstCoefficientRealEquiv w).symm (F.firstCoefficientRealEquiv w x))) i = _
  rw [LinearEquiv.symm_apply_apply, F.firstCoefficientRealEquiv_coordinates]
  exact baseChange_coordinate_eq (F.firstCoefficientBasis e ω hF w)
    (F.layerOneBasis e ω hF) (F.firstCoefficientHorizontal w)
    (F.horizontalCoefficientIndex e ω hF w)
    (F.firstCoefficientHorizontal_coordinates e ω hF w) x i

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealReducedCoefficientMap
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def realReducedSquareCoefficientMap (w : σ → ℕ) :
    (ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w) →ₗ[ℝ]
      F.RealFirstCoefficientModule w :=
  (F.firstCoefficientRealEquiv w).toLinearMap.comp
    ((F.reducedSquareCoefficientMap w).baseChange ℝ)

theorem realReducedSquareCoefficientMap_relative (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realReducedSquareCoefficientMap w (F.realReducedRelativeSquareSymbolMap w hw x) =
      F.realNormalizedFirstCoefficientMap w x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    change F.firstCoefficientRealEquiv w
      (r ⊗ₜ[ℚ] F.reducedSquareCoefficientMap w (F.reducedRelativeSquareSymbolMap w hw x)) =
      F.firstCoefficientRealEquiv w (r ⊗ₜ[ℚ] F.normalizedFirstCoefficientMap w x)
    rw [F.reducedSquareCoefficientMap_relative]

theorem realReducedRelativeCoefficient_eq_map (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) :
    F.realReducedRelativeCoefficient w hw g =
      F.realReducedSquareCoefficientMap w (F.reducedSquareRealRelativePart w g).coord := by
  obtain ⟨x, hx⟩ := F.reducedSquareRealRelativePart_exists_preimage w hw g
  rw [← hx, F.realReducedSquareCoefficientMap_relative]
  exact (F.realReducedRelativeCoefficient_of_preimage w hw g x hx).symm

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
  [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (FirstCoefficientIndex w ω)]

theorem realReducedSquareCoefficientMap_matrix [DecidableEq (ReducedSquareSymbolIndex s w ω)] :
    LinearMap.toMatrix ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ)
      (F.realFirstCoefficientBasis e ω hF w) (F.realReducedSquareCoefficientMap w) =
      (LinearMap.toMatrix (F.reducedSquareSymbolBasis e ω hF w)
        (F.firstCoefficientBasis e ω hF w) (F.reducedSquareCoefficientMap w)).map
          (Rat.castHom ℝ) := by
  exact scalarExtension_equiv_matrix (F.reducedSquareSymbolBasis e ω hF w)
    (F.firstCoefficientBasis e ω hF w) (F.realFirstCoefficientBasis e ω hF w)
    (F.reducedSquareCoefficientMap w) (F.firstCoefficientRealEquiv w)
    (F.firstCoefficientRealEquiv_coordinates e ω hF w)

theorem realReducedSquareCoefficientMap_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (M : ℝ) (hM : 0 ≤ M) (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T M g) :
    F.FirstCoefficientSlowBound e ω hF w T
      (((Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) + 1) * 2 * M)
      (F.realReducedSquareCoefficientMap w g.coord) := by
  classical
  let D := LinearMap.toMatrix (F.reducedSquareSymbolBasis e ω hF w)
    (F.firstCoefficientBasis e ω hF w) (F.reducedSquareCoefficientMap w)
  intro i
  have h := rational_coordinate_map_weighted
    ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ)
    (F.realFirstCoefficientBasis e ω hF w) (F.realReducedSquareCoefficientMap w)
    D (F.realReducedSquareCoefficientMap_matrix e ω hF w)
    (fun j => j.val.1) (fun j => j.val.1)
    (fun i j hij => by simpa only [D, LinearMap.toMatrix_apply] using
      F.reducedSquareCoefficientMap_monomial_blocks e ω hF w j i hij)
    1 (fun i j => by
      dsimp only [D]
      rw [LinearMap.toMatrix_apply]
      exact_mod_cast (F.reducedSquareCoefficientMap_basis_height e ω hF w j i).1)
    (monomialScale T) (monomialScale_pos T hT) hM g.coord hg i
  simpa only [Basis.equivFun_apply, NNReal.coe_one, one_add_one_eq_two] using h

theorem realReducedSquareCoefficientMap_grid (l : ℕ)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l g) :
    F.FirstCoefficientGrid e ω hF w l (F.realReducedSquareCoefficientMap w g.coord) := by
  classical
  let D := LinearMap.toMatrix (F.reducedSquareSymbolBasis e ω hF w)
    (F.firstCoefficientBasis e ω hF w) (F.reducedSquareCoefficientMap w)
  have hden : matrixDenominator D = 1 := by
    apply Nat.le_antisymm
    · have hb : ∀ i j, RationalHeightLE (D i j) 1 := by
        intro i j
        simpa only [D, LinearMap.toMatrix_apply] using
          F.reducedSquareCoefficientMap_basis_height e ω hF w j i
      simpa using matrixDenominator_le D hb
    · exact matrixDenominator_pos D
  have h := rational_coordinate_map_grid
    ((F.reducedSquareSymbolBasis e ω hF w).baseChange ℝ)
    (F.realFirstCoefficientBasis e ω hF w) (F.realReducedSquareCoefficientMap w)
    D (F.realReducedSquareCoefficientMap_matrix e ω hF w) l g.coord hg
  simpa only [hden, one_mul, FirstCoefficientGrid, Basis.equivFun_apply] using h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedRelativeCoefficientBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realFirstCoefficientAdjoint_basis_coordinate (w : σ → ℕ)
    (g : F.RealAdaptedPolynomialGroup w) (i k : FirstCoefficientIndex w ω)
    (hki : ω k.val.2 ≤ ω i.val.2) :
    (F.realFirstCoefficientBasis b ω hF w).repr
      (F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientBasis b ω hF w i)) k =
      (F.realFirstCoefficientBasis b ω hF w).repr (F.realFirstCoefficientBasis b ω hF w i) k := by
  simp only [F.realFirstCoefficientBasis_apply, F.realFirstCoefficientAdjoint_map,
    F.realFirstCoefficientBasis_repr_map, F.realShiftedMonomialBasis_coe]
  exact (F.adaptedPolynomialFiltration w).dualAdjoint_realBasis_coordinate
    (F.adaptedMonomialBasis b ω hF w) (fun z => ω z.val.2)
    (F.adaptedPolynomialFiltration_layer b ω hF w) g
    ((firstCoefficientSurvivorEquiv w ω).symm i).val.val
    ((firstCoefficientSurvivorEquiv w ω).symm k).val.val hki

theorem realFirstCoefficientAdjoint_matrix_entry (w : σ → ℕ)
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (g : F.RealAdaptedPolynomialGroup w) (i k : FirstCoefficientIndex w ω)
    (hki : ω k.val.2 ≤ ω i.val.2) :
    LinearMap.toMatrix (F.realFirstCoefficientBasis b ω hF w) (F.realFirstCoefficientBasis b ω hF w)
      (F.realFirstCoefficientAdjoint w g).toLinearMap k i = if i = k then 1 else 0 := by
  rw [LinearMap.toMatrix_apply]
  change (F.realFirstCoefficientBasis b ω hF w).repr
    (F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientBasis b ω hF w i)) k = _
  rw [F.realFirstCoefficientAdjoint_basis_coordinate b ω hF w g i k hki]
  exact (F.realFirstCoefficientBasis b ω hF w).equivFun_self i k

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem reducedSquareRealFastRelative_adjoint_mem (hw : ∀ i, 0 < w i)
    (g : F.quotientTop.RealPolynomialSymbolGroup w)
    (hg : g.coord ∈ realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (x : ℝ ⊗[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hx : x ∈ (F.reducedSquareFastRelativeSubmodule w U).baseChange ℝ) :
    dualAdjoint (F.reducedSquareRealDiagonalHom w g) x ∈
      (F.reducedSquareFastRelativeSubmodule w U).baseChange ℝ := by
  let A := (realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U)).map
    (realificationLieHom (F.reducedSquareDiagonalSymbolMap w))
  have ha : (F.reducedSquareRealDiagonalHom w g).coord ∈ realLieSubalgebraOverRat A :=
    ⟨g.coord, hg, rfl⟩
  apply dualAdjoint_real_mem_of_invariant (realLieSubalgebraOverRat A)
    ((F.reducedSquareFastRelativeSubmodule w U).baseChange ℝ) _ _ ha _ hx
  rintro z ⟨u, hu, rfl⟩ y hy
  exact F.reducedSquareRealFastRelative_action_mem w U hw hu hy

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def normalizedRelativeInFirst :
    F.normalizedRelativeSubmodule w →ₗ[ℚ] F.shiftedPolynomialIdeal w 1 :=
  (F.normalizedRelativeSubmodule w).subtype.codRestrict
    (F.shiftedPolynomialIdeal w 1).toSubmodule (fun p => p.property.1)

noncomputable def realNormalizedRelativeInFirst :
    (ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) →ₗ[ℝ] F.realShiftedCoefficientSubmodule w 1 :=
  (realificationSubmoduleEquiv (F.shiftedPolynomialIdeal w 1).toSubmodule).toLinearMap.comp
    ((F.normalizedRelativeInFirst w).baseChange ℝ)

theorem realNormalizedRelativeInFirst_coe (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    (F.realNormalizedRelativeInFirst w x).val = (F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x := by
  change (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype.baseChange ℝ
    ((F.normalizedRelativeInFirst w).baseChange ℝ x) = _
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

theorem realNormalizedFirstCoefficientMap_eq (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realNormalizedFirstCoefficientMap w x =
      F.realFirstCoefficientMap w (F.realNormalizedRelativeInFirst w x) := by
  change F.firstCoefficientRealEquiv w
    (((F.firstCoefficientMap w).comp (F.normalizedRelativeInFirst w)).baseChange ℝ x) = _
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, F.firstCoefficientRealEquiv_map]
  rfl

theorem realNormalizedFirstCoefficientMap_adjoint (g : F.RealAdaptedPolynomialGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realNormalizedFirstCoefficientMap w (F.realNormalizedRelativeAdjoint w g x) =
      F.realFirstCoefficientAdjoint w g (F.realNormalizedFirstCoefficientMap w x) := by
  rw [F.realNormalizedFirstCoefficientMap_eq, F.realNormalizedFirstCoefficientMap_eq,
    F.realFirstCoefficientAdjoint_map]
  apply congrArg (F.realFirstCoefficientMap w)
  apply Subtype.ext
  rw [F.realNormalizedRelativeInFirst_coe, F.realNormalizedRelativeAdjoint_inclusion]
  exact congrArg (dualAdjoint g) (F.realNormalizedRelativeInFirst_coe w x).symm

theorem realFirstCoefficientAdjoint_fast_mem (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (y : F.RealFirstCoefficientModule w)
    (hy : y ∈ F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)) :
    F.realFirstCoefficientAdjoint w g y ∈
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U) := by
  have hr : y ∈ LinearMap.range (F.realNormalizedFirstCoefficientMap w) := by
    rw [F.realNormalizedFirstCoefficientMap_range]
    exact F.realFirstCoefficientFastSubmodule_le_horizontal_ker w hw _ hy
  obtain ⟨x, rfl⟩ := hr
  rw [← F.realNormalizedFirstCoefficientMap_adjoint, F.realNormalizedFirstCoefficientMap_mem_fast_iff]
  rw [F.realReducedRelativeSquareSymbolMap_adjoint]
  apply F.reducedSquareRealFastRelative_adjoint_mem w U hw _ hg
  exact (F.realNormalizedFirstCoefficientMap_mem_fast_iff w hw _ x).mp hy

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem realReducedRelativeSquareSymbolMap_triple_preimage
    (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (a b : F.RealAdaptedPolynomialGroup w)
    (ha : F.adaptedReducedRealSymbolHom w a = F.reducedSquareRealSymbolHom w E)
    (hb : F.adaptedReducedRealSymbolHom w b = F.reducedSquareRealSymbolHom w P)
    (x y z : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hx : F.realReducedRelativeSquareSymbolMap w hw x = (F.reducedSquareRealRelativePart w E).coord)
    (hy : F.realReducedRelativeSquareSymbolMap w hw y = (F.reducedSquareRealRelativePart w P).coord)
    (hz : F.realReducedRelativeSquareSymbolMap w hw z = (F.reducedSquareRealRelativePart w R).coord) :
    F.realReducedRelativeSquareSymbolMap w hw
      (x + F.realNormalizedRelativeAdjoint w a y + F.realNormalizedRelativeAdjoint w (a * b) z) =
      (F.reducedSquareRealRelativePart w (E * P * R)).coord := by
  have hab : F.adaptedReducedRealSymbolHom w (a * b) = F.reducedSquareRealSymbolHom w (E * P) := by
    rw [map_mul, map_mul, ha, hb]
  have hy' := F.realReducedRelativeSquareSymbolMap_conjugation_of_eq w hw a
    (F.reducedSquareRealSymbolHom w E) y (F.reducedSquareRealRelativePart w P) ha hy
  have hz' := F.realReducedRelativeSquareSymbolMap_conjugation_of_eq w hw (a * b)
    (F.reducedSquareRealSymbolHom w (E * P)) z (F.reducedSquareRealRelativePart w R) hab hz
  rw [map_add, map_add]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hx hy') hz').trans
    (F.reducedSquareRealRelativePart_triple_coord w hw E P R).symm

theorem realReducedRelativeCoefficient_triple
    (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (a b : F.RealAdaptedPolynomialGroup w)
    (ha : F.adaptedReducedRealSymbolHom w a = F.reducedSquareRealSymbolHom w E)
    (hb : F.adaptedReducedRealSymbolHom w b = F.reducedSquareRealSymbolHom w P) :
    F.realReducedRelativeCoefficient w hw (E * P * R) =
      F.realReducedRelativeCoefficient w hw E +
        F.realFirstCoefficientAdjoint w a (F.realReducedRelativeCoefficient w hw P) +
        F.realFirstCoefficientAdjoint w (a * b) (F.realReducedRelativeCoefficient w hw R) := by
  have hE := F.reducedSquareRealRelativePart_exists_preimage w hw E
  have hP := F.reducedSquareRealRelativePart_exists_preimage w hw P
  have hR := F.reducedSquareRealRelativePart_exists_preimage w hw R
  obtain ⟨x, hx⟩ := hE
  obtain ⟨y, hy⟩ := hP
  obtain ⟨z, hz⟩ := hR
  have hp := F.realReducedRelativeSquareSymbolMap_triple_preimage w hw E P R a b ha hb x y z hx hy hz
  have hc := F.realReducedRelativeCoefficient_of_preimage w hw (E * P * R) _ hp
  rw [map_add, map_add, F.realNormalizedFirstCoefficientMap_adjoint,
    F.realNormalizedFirstCoefficientMap_adjoint,
    F.realReducedRelativeCoefficient_of_preimage w hw E x hx,
    F.realReducedRelativeCoefficient_of_preimage w hw P y hy,
    F.realReducedRelativeCoefficient_of_preimage w hw R z hz] at hc
  exact hc.symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

theorem realFirstCoefficientAdjoint_mul (g h : F.RealAdaptedPolynomialGroup w)
    (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientAdjoint w (g * h) x =
      F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientAdjoint w h x) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective
    ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype) x
  change F.realFirstCoefficientAdjoint w (g * h) (F.realFirstCoefficientMap w y) =
    F.realFirstCoefficientAdjoint w g
      (F.realFirstCoefficientAdjoint w h (F.realFirstCoefficientMap w y))
  rw [F.realFirstCoefficientAdjoint_map, F.realFirstCoefficientAdjoint_map,
    F.realFirstCoefficientAdjoint_map]
  apply congrArg (F.realFirstCoefficientMap w)
  exact Subtype.ext (dualAdjoint_mul g h y.val)

theorem realFirstCoefficientAdjoint_cancel_inv (g : F.RealAdaptedPolynomialGroup w)
    (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientAdjoint w g⁻¹ x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective
    ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype) x
  change F.realFirstCoefficientAdjoint w g
    (F.realFirstCoefficientAdjoint w g⁻¹ (F.realFirstCoefficientMap w y)) = F.realFirstCoefficientMap w y
  rw [F.realFirstCoefficientAdjoint_map, F.realFirstCoefficientAdjoint_map]
  apply congrArg (F.realFirstCoefficientMap w)
  exact Subtype.ext (dualAdjoint_cancel_inv g y.val)

theorem realFirstCoefficientAdjoint_fast_map (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U)) :
    (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).map
        (F.realFirstCoefficientAdjoint w g).toLinearMap =
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U) := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact F.realFirstCoefficientAdjoint_fast_mem w hw U g hg x hx
  · intro y hy
    have hgi : (F.adaptedReducedRealSymbolHom w g⁻¹).coord ∈
        realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U) := by
      rw [map_inv, coord_inv]
      exact (realificationLieSubalgebra _).neg_mem hg
    exact ⟨F.realFirstCoefficientAdjoint w g⁻¹ y,
      F.realFirstCoefficientAdjoint_fast_mem w hw U g⁻¹ hgi y hy,
      F.realFirstCoefficientAdjoint_cancel_inv w g y⟩

noncomputable def realFastCoefficientAdjoint (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U)) :
    (F.RealFirstCoefficientModule w ⧸
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)) ≃ₗ[ℝ]
    (F.RealFirstCoefficientModule w ⧸
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)) :=
  Submodule.Quotient.equiv _ _ (F.realFirstCoefficientAdjoint w g)
    (F.realFirstCoefficientAdjoint_fast_map w hw U g hg)

theorem realFastCoefficientAdjoint_mk (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (x : F.RealFirstCoefficientModule w) :
    F.realFastCoefficientAdjoint w hw U g hg
        ((F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) =
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
        (F.realFirstCoefficientAdjoint w g x) := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem coefficient_common_derivative_identity (w : σ → ℕ)
    (A B D : F.RealAdaptedPolynomialGroup w)
    (YA YB YD YX ε μ u Z v : F.RealFirstCoefficientModule w)
    (hprod : YX = YA + F.realFirstCoefficientAdjoint w A YB +
      F.realFirstCoefficientAdjoint w (A * B) YD)
    (hsquare : YX - ε - F.realFirstCoefficientAdjoint w (A * B * D) μ =
      u + F.realFirstCoefficientAdjoint w A Z + F.realFirstCoefficientAdjoint w (A * B) v) :
    YB = F.realFirstCoefficientAdjoint w A⁻¹ (ε + u - YA) +
      F.realFirstCoefficientAdjoint w B (v + F.realFirstCoefficientAdjoint w D μ - YD) + Z := by
  apply (F.realFirstCoefficientAdjoint w A).injective
  simp only [map_add, map_sub, F.realFirstCoefficientAdjoint_cancel_inv,
    ← F.realFirstCoefficientAdjoint_mul, ← mul_assoc]
  calc
    F.realFirstCoefficientAdjoint w A YB =
        (YX - ε - F.realFirstCoefficientAdjoint w (A * B * D) μ) - YA -
          F.realFirstCoefficientAdjoint w (A * B) YD + ε +
          F.realFirstCoefficientAdjoint w (A * B * D) μ := by rw [hprod]; abel
    _ = (u + F.realFirstCoefficientAdjoint w A Z + F.realFirstCoefficientAdjoint w (A * B) v) -
        YA - F.realFirstCoefficientAdjoint w (A * B) YD + ε +
        F.realFirstCoefficientAdjoint w (A * B * D) μ := by rw [hsquare]
    _ = _ := by abel

variable [Fintype σ] {ι : Type*} (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

include e ω hF

theorem realFirstCoefficient_common_derivative (h : σ → ℚ)
    (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (ε μ u Z v : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hsquare : F.realFirstCoefficientDirectionMap (A * B * D).coord (fun i => (h i : ℝ)) - ε -
      F.realFirstCoefficientAdjoint (fun _ => 1) (A * B * D) μ =
        u + F.realFirstCoefficientAdjoint (fun _ => 1) A Z +
          F.realFirstCoefficientAdjoint (fun _ => 1) (A * B) v) :
    F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) =
      F.realFirstCoefficientAdjoint (fun _ => 1) A⁻¹
        (ε + u - F.realFirstCoefficientDirectionMap A.coord (fun i => (h i : ℝ))) +
      F.realFirstCoefficientAdjoint (fun _ => 1) B
        (v + F.realFirstCoefficientAdjoint (fun _ => 1) D μ -
          F.realFirstCoefficientDirectionMap D.coord (fun i => (h i : ℝ))) + Z :=
  F.coefficient_common_derivative_identity (fun _ => 1) A B D _ _ _ _ ε μ u Z v
    (F.realFirstCoefficientDirectionMap_triple_rat e ω hF h A B D) hsquare

theorem realFirstCoefficient_common_mod_fast (h : σ → ℚ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (ε μ u Z v ZB : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hsquare : F.realFirstCoefficientDirectionMap (A * B * D).coord (fun i => (h i : ℝ)) - ε -
      F.realFirstCoefficientAdjoint (fun _ => 1) (A * B * D) μ =
        u + F.realFirstCoefficientAdjoint (fun _ => 1) A Z +
          F.realFirstCoefficientAdjoint (fun _ => 1) (A * B) v)
    (hZ : Z - ZB ∈ F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)) :
    F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (F.realFirstCoefficientAdjoint (fun _ => 1) A⁻¹
        (ε + u - F.realFirstCoefficientDirectionMap A.coord (fun i => (h i : ℝ))) +
      F.realFirstCoefficientAdjoint (fun _ => 1) B
        (v + F.realFirstCoefficientAdjoint (fun _ => 1) D μ -
          F.realFirstCoefficientDirectionMap D.coord (fun i => (h i : ℝ))) + ZB) ∈
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U) := by
  rw [F.realFirstCoefficient_common_derivative e ω hF h A B D ε μ u Z v hsquare]
  convert hZ using 1; abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem firstCoefficientSlowBound_sub (w : σ → ℕ) (T : σ → ℝ) (M N : ℝ)
    (x y : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound e ω hF w T M x)
    (hy : F.FirstCoefficientSlowBound e ω hF w T N y) :
    F.FirstCoefficientSlowBound e ω hF w T (M + N) (x - y) := by
  intro i
  simp only [map_sub, Finsupp.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (hx i) (hy i)).trans_eq (add_div M N _).symm)

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem firstCoefficientGrid_sub (w : σ → ℕ) (l : ℕ) (x y : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientGrid e ω hF w l x)
    (hy : F.FirstCoefficientGrid e ω hF w l y) :
    F.FirstCoefficientGrid e ω hF w l (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  funext i
  have hai := congrFun ha i
  have hbi := congrFun hb i
  change ((a i - b i : ℤ) : ℝ) =
    (l : ℝ) * (F.realFirstCoefficientBasis e ω hF w).repr (x - y) i
  simp only [Int.cast_sub, map_sub, Finsupp.sub_apply, mul_sub]
  exact congrArg₂ (· - ·) hai hbi

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 660000 in
theorem coefficient_common_derivative_difference [Fintype σ]
    (V : Submodule ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1)))
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (h h₀ : σ → ℝ)
    (S S₀ R R₀ Z : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hh : F.realFirstCoefficientDirectionMap B.coord h -
      (S + F.realFirstCoefficientAdjoint (fun _ => 1) B R + Z) ∈ V)
    (hh₀ : F.realFirstCoefficientDirectionMap B.coord h₀ -
      (S₀ + F.realFirstCoefficientAdjoint (fun _ => 1) B R₀ + Z) ∈ V) :
    F.realFirstCoefficientDirectionMap B.coord (h - h₀) -
      ((S - S₀) + F.realFirstCoefficientAdjoint (fun _ => 1) B (R - R₀)) ∈ V := by
  have hd := V.sub_mem hh hh₀
  rw [map_sub, map_sub]
  convert hd using 1; abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

include e ω hF

theorem realFirstCoefficientHorizontal_adjoint
    (g : F.RealAdaptedPolynomialGroup w) (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientHorizontal w (F.realFirstCoefficientAdjoint w g x) =
      F.realFirstCoefficientHorizontal w x := by
  have he : (F.realFirstCoefficientHorizontal w).comp
      (F.realFirstCoefficientAdjoint w g).toLinearMap = F.realFirstCoefficientHorizontal w := by
    apply (F.realFirstCoefficientBasis e ω hF w).ext
    intro i
    apply ((F.layerOneBasis e ω hF).baseChange ℝ).repr.injective
    ext j
    change ((F.layerOneBasis e ω hF).baseChange ℝ).repr
      (F.realFirstCoefficientHorizontal w
        (F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientBasis e ω hF w i))) j = _
    rw [F.realFirstCoefficientHorizontal_coordinates, F.realFirstCoefficientHorizontal_coordinates]
    apply F.realFirstCoefficientAdjoint_basis_coordinate e ω hF w g i
    have hi := i.property
    have hj := (F.horizontalCoefficientIndex e ω hF w j).property
    change Finsupp.weight w 0 + 1 = ω j.val at hj
    simp only [map_zero, Nat.zero_add] at hj
    change ω j.val ≤ ω i.val.2
    omega
  exact DFunLike.congr_fun he x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def coefficientSlowCorrection
    (A : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (h : σ → ℝ)
    (ε u : F.RealFirstCoefficientModule (fun _ : σ => 1)) :
    F.RealFirstCoefficientModule (fun _ : σ => 1) :=
  F.realFirstCoefficientAdjoint (fun _ => 1) A⁻¹
    (ε + u - F.realFirstCoefficientDirectionMap A.coord h)

noncomputable def coefficientGridCorrection
    (D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (h : σ → ℝ)
    (μ v : F.RealFirstCoefficientModule (fun _ : σ => 1)) :
    F.RealFirstCoefficientModule (fun _ : σ => 1) :=
  v + F.realFirstCoefficientAdjoint (fun _ => 1) D μ - F.realFirstCoefficientDirectionMap D.coord h

theorem synchronized_coefficient_common_derivative {ι : Type*}
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (h : σ → ℚ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (E P R P₀ : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (ε μ : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hA : F.adaptedReducedRealSymbolHom (fun _ => 1) A = F.reducedSquareRealSymbolHom (fun _ => 1) E)
    (hB : F.adaptedReducedRealSymbolHom (fun _ => 1) B = F.reducedSquareRealSymbolHom (fun _ => 1) P)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hP₀ : P₀.coord ∈ realificationLieSubalgebra U)
    (hdiag : F.reducedSquareRealSymbolHom (fun _ => 1) P = F.reducedSquareRealSymbolHom (fun _ => 1) P₀)
    (hrelative : F.realFirstCoefficientDirectionMap (A * B * D).coord (fun i => (h i : ℝ)) - ε -
      F.realFirstCoefficientAdjoint (fun _ => 1) (A * B * D) μ =
        F.realReducedRelativeCoefficient (fun _ => 1) (by simp) (E * P * R)) :
    F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (F.coefficientSlowCorrection A (fun i => (h i : ℝ)) ε
          (F.realReducedRelativeCoefficient (fun _ => 1) (by simp) E) +
        F.realFirstCoefficientAdjoint (fun _ => 1) B
          (F.coefficientGridCorrection D (fun i => (h i : ℝ)) μ
            (F.realReducedRelativeCoefficient (fun _ => 1) (by simp) R)) +
        F.realReducedRelativeCoefficient (fun _ => 1) (by simp) P₀) ∈
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U) := by
  exact F.realFirstCoefficient_common_mod_fast e ω hF h U A B D ε μ _ _ _ _
    (hrelative.trans (F.realReducedRelativeCoefficient_triple (fun _ => 1) (by simp) E P R A B hA hB))
    (F.realReducedRelativeCoefficient_same_diagonal (fun _ => 1) (by simp) U hP hP₀ hdiag)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

abbrev RealFastCoefficientModule := F.RealFirstCoefficientModule w ⧸
  F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)

noncomputable def realFastDiagonalSubgroup : Subgroup (F.RealAdaptedPolynomialGroup w) :=
  (show Subgroup (F.quotientTop.RealPolynomialSymbolGroup w) from
    realLieSubgroup (realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))).comap
      (F.adaptedReducedRealSymbolHom w)

@[simp] theorem mem_realFastDiagonalSubgroup (g : F.RealAdaptedPolynomialGroup w) :
    g ∈ F.realFastDiagonalSubgroup w U ↔ (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U) := Iff.rfl

theorem realFastCoefficientAdjoint_one
    (h1 : (F.adaptedReducedRealSymbolHom w 1).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (x : F.RealFastCoefficientModule w hw U) :
    F.realFastCoefficientAdjoint w hw U 1 h1 x = x := by
  obtain ⟨x, rfl⟩ := (F.realFirstCoefficientFastSubmodule w hw
    (F.reducedSquareFastRelativeSubmodule w U)).mkQ_surjective x
  rw [F.realFastCoefficientAdjoint_mk]
  congr 1
  apply (F.realFirstCoefficientAdjoint w 1).injective
  have h := F.realFirstCoefficientAdjoint_mul w 1 1 x
  simpa only [one_mul] using h.symm

theorem realFastCoefficientAdjoint_mul
    (g h : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (hh : (F.adaptedReducedRealSymbolHom w h).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (hgh : (F.adaptedReducedRealSymbolHom w (g * h)).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (x : F.RealFastCoefficientModule w hw U) :
    F.realFastCoefficientAdjoint w hw U (g * h) hgh x =
      F.realFastCoefficientAdjoint w hw U g hg (F.realFastCoefficientAdjoint w hw U h hh x) := by
  obtain ⟨x, rfl⟩ := (F.realFirstCoefficientFastSubmodule w hw
    (F.reducedSquareFastRelativeSubmodule w U)).mkQ_surjective x
  change (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
    (F.realFirstCoefficientAdjoint w (g * h) x) =
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
        (F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientAdjoint w h x))
  exact congrArg (F.realFirstCoefficientFastSubmodule w hw
    (F.reducedSquareFastRelativeSubmodule w U)).mkQ (F.realFirstCoefficientAdjoint_mul w g h x)

noncomputable def realFastCoefficientAction :
    F.realFastDiagonalSubgroup w U →*
      (F.RealFastCoefficientModule w hw U ≃ₗ[ℝ] F.RealFastCoefficientModule w hw U) where
  toFun g := F.realFastCoefficientAdjoint w hw U g.val g.property
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact F.realFastCoefficientAdjoint_one w hw U _ x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    exact F.realFastCoefficientAdjoint_mul w hw U g.val h.val g.property h.property _ x

theorem realFastCoefficientAction_mk (g : F.realFastDiagonalSubgroup w U)
    (x : F.RealFirstCoefficientModule w) :
    F.realFastCoefficientAction w hw U g
      ((F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) =
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
        (F.realFirstCoefficientAdjoint w g.val x) := rfl

theorem realFastCoefficientAction_horizontal {ι : Type*}
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (g : F.realFastDiagonalSubgroup w U) (x : F.RealFastCoefficientModule w hw U) :
    F.realFastCoefficientHorizontal w hw (F.reducedSquareFastRelativeSubmodule w U)
      (F.realFastCoefficientAction w hw U g x) =
      F.realFastCoefficientHorizontal w hw (F.reducedSquareFastRelativeSubmodule w U) x := by
  obtain ⟨x, rfl⟩ := (F.realFirstCoefficientFastSubmodule w hw
    (F.reducedSquareFastRelativeSubmodule w U)).mkQ_surjective x
  rw [F.realFastCoefficientAction_mk]
  exact F.realFirstCoefficientHorizontal_adjoint e ω hF w g.val x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

section Elementary

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem firstCoefficientSlowBound_add (w : σ → ℕ) (T : σ → ℝ) (M N : ℝ)
    (x y : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound e ω hF w T M x)
    (hy : F.FirstCoefficientSlowBound e ω hF w T N y) :
    F.FirstCoefficientSlowBound e ω hF w T (M + N) (x + y) := by
  intro i
  simp only [map_add, Finsupp.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (hx i) (hy i)).trans_eq (add_div M N _).symm)

theorem firstCoefficientSlowBound_mono (w : σ → ℕ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M N : ℝ} (hMN : M ≤ N) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound e ω hF w T M x) :
    F.FirstCoefficientSlowBound e ω hF w T N x := by
  intro i
  exact (hx i).trans (div_le_div_of_nonneg_right hMN (monomialScale_pos T hT _).le)

theorem firstCoefficientGrid_add (w : σ → ℕ) (l : ℕ) (x y : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientGrid e ω hF w l x) (hy : F.FirstCoefficientGrid e ω hF w l y) :
    F.FirstCoefficientGrid e ω hF w l (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  funext i
  change ((a i + b i : ℤ) : ℝ) =
    (l : ℝ) * (F.realFirstCoefficientBasis e ω hF w).repr (x + y) i
  simp only [Int.cast_add, map_add, Finsupp.add_apply, mul_add]
  exact congrArg₂ (· + ·) (congrFun ha i) (congrFun hb i)

theorem firstCoefficientGrid_mono (w : σ → ℕ) {l m : ℕ} (hl : 0 < l) (hlm : l ∣ m)
    (x : F.RealFirstCoefficientModule w) (hx : F.FirstCoefficientGrid e ω hF w l x) :
    F.FirstCoefficientGrid e ω hF w m x := realDenominatorGrid_subset_of_dvd hl hlm hx

end Elementary

theorem exists_firstCoefficient_direction_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
      F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T (Real.exp ((p + 2) ^ a)) g.coord →
      ∀ h : σ → ℤ, (∀ i, |(h i : ℝ)| ≤ T i) →
      F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
        (F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_real_adapted_log_derivative_bound s a
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF H p hH hp hι hσ hHp hstructure T hT g hg h hh
  have hd := hbound F e ω hF H p hH hp hι hσ hHp hstructure T hT g.coord hg
    (fun i => (h i : ℚ)) (by simpa only [Rat.cast_intCast] using hh)
  have he := F.realFirstCoefficientDirectionMap_rat g.coord (fun i => (h i : ℚ))
  simp only [Rat.cast_intCast] at he
  rw [he]
  exact F.firstCoefficientSlowBound_map e ω hF (fun _ => 1) T _ _ hd

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

universe uσ uι uL

def ReducedRelativeCoefficientSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
        (E R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
        (_hE : F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF)
          (fun _ => 1) T (Real.exp p) E)
        (_hR : F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF)
          (fun _ => 1) l R),
        F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
          (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) E) ∧
        F.FirstCoefficientGrid e ω hF (fun _ => 1) m
          (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) R)

theorem exists_reducedRelativeCoefficient_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ReducedRelativeCoefficientSpec.{uσ, uι, uL} s C := by
  obtain ⟨a, _, hslow⟩ := exists_symbol_slow_mul_inv_bound.{uσ, uι, uL} s
  obtain ⟨b, _, hgrid⟩ := exists_symbol_rational_product_bound.{uσ, uι, uL} s 2
  obtain ⟨C, hC, hbudget⟩ := exists_reducedRelative_budget s a b
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  classical
  let w : σ → ℕ := fun _ => 1
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  let : Finite (ReducedSquareSymbolIndex s w ω) := F.reducedSquareSymbolIndex_finite e ω hF w hw
  let : Fintype (ReducedSquareSymbolIndex s w ω) := Fintype.ofFinite _
  let : Finite (QuotientTopSymbolIndex s w ω) := F.quotientTopSymbolIndex_finite e ω hF w hw
  let : Fintype (QuotientTopSymbolIndex s w ω) := Fintype.ofFinite _
  let : Fintype (FirstCoefficientIndex w ω) :=
    firstCoefficientIndexFintype w ω (s + 1) hw (F.adaptedBasis_weight_le_step e ω hF)
  let G := F.squareFiltration.quotientTop
  let f := F.reducedSquareBasis e ω hF
  let ν : ReducedSquareBasisIndex s ω → ℕ := fun i => squareBasisWeight ω i.val
  have hG := F.reducedSquareBasis_layers e ω hF
  have hc := F.reducedSquareBasis_structure_height e ω hF hH hstructure
  let d : ℝ := (p + (s + 2)) ^ (s + 2)
  let q := reducedRelativeParameter s p
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hq := (reducedRelativeParameter_controls s hp).1
  have hpq := (reducedRelativeParameter_controls s hp).2.1
  have hdim : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ q := by
    have hcard : Fintype.card (ReducedSquareBasisIndex s ω) ≤ 2 * Fintype.card ι :=
      (Fintype.card_subtype_le _).trans (card_squareBasis_index_le ω)
    have hh := Nat.cast_le (α := ℝ).mpr hcard
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hι (by norm_num)).trans
      (reducedRelativeParameter_controls s hp).2.2.1)
  have hquot : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ d :=
    (Nat.cast_le.mpr (F.quotientTopSymbolIndex_card_le e ω hF w hw)).trans
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hsquare : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ 2 * d := by
    have hh := Nat.cast_le (α := ℝ).mpr (F.reducedSquareSymbolIndex_card_le e ω hF w hw)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ) (by norm_num))
  have hHpq := hHp.trans (Real.exp_le_exp.mpr hpq)
  obtain ⟨m, hm, hmp, hlm, hproducts⟩ := hgrid G f ν hG w hw H q hH hq hdim
    (hσ.trans hpq) hHpq hc l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr (hbudget p hp).2), hlm, ?_⟩
  intro T hT E R hE hR
  constructor
  · have hdiag := F.reducedSquareRealDiagonalHom_slow e ω hF w T hT (Real.exp p)
      (Real.exp_nonneg _) _ (F.reducedSquareRealSymbolHom_slow e ω hF w T (Real.exp p) E hE)
    have hdiagSize : ((Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) + 1) * 2 * Real.exp p ≤
        Real.exp (q + 2) := by
      have hexp : 2 * d + 2 ≤ Real.exp (2 * d + 2) := by linarith [Real.add_one_le_exp (2 * d + 2)]
      calc
        _ ≤ Real.exp (2 * d + 2) * Real.exp p :=
          mul_le_mul_of_nonneg_right ((by linarith :
            ((Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) + 1) * 2 ≤ 2 * d + 2).trans hexp)
            (Real.exp_nonneg _)
        _ = Real.exp (p + 2 * d + 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (reducedRelativeParameter_controls s hp).2.2.2
    have hE' := G.symbolSlowBound_mono f ν hG w T hT
      (Real.exp_le_exp.mpr (show p ≤ q + 2 by linarith)) E hE
    have hdiag' := G.symbolSlowBound_mono f ν hG w T hT hdiagSize _ hdiag
    have hrelative := hslow G f ν hG w hw H q hH hq hdim (hσ.trans hpq) hHpq hc T hT E _ hE' hdiag'
    have hextract := F.realReducedSquareCoefficientMap_slow e ω hF w T hT
      (Real.exp ((q + a) ^ a)) (Real.exp_nonneg _) (F.reducedSquareRealRelativePart w E) hrelative
    have hsize : ((Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) + 1) * 2 *
        Real.exp ((q + a) ^ a) ≤ Real.exp ((p + C) ^ C) := by
      have hexp : 4 * d + 2 ≤ Real.exp (4 * d + 2) := by linarith [Real.add_one_le_exp (4 * d + 2)]
      calc
        _ ≤ Real.exp (4 * d + 2) * Real.exp ((q + a) ^ a) :=
          mul_le_mul_of_nonneg_right ((by linarith :
            ((Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) + 1) * 2 ≤ 4 * d + 2).trans hexp)
            (Real.exp_nonneg _)
        _ = Real.exp (4 * d + 2 + (q + a) ^ a) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hbudget p hp).1
    rw [F.realReducedRelativeCoefficient_eq_map]
    exact F.firstCoefficientSlowBound_mono e ω hF w T hT hsize _ hextract
  · let D := F.reducedSquareRealDiagonalHom w (F.reducedSquareRealSymbolHom w R)
    have hD := F.reducedSquareRealDiagonalHom_grid e ω hF w l _
      (F.reducedSquareRealSymbolHom_grid e ω hF w l R hR)
    have hinputs : ∀ x ∈ [R, D⁻¹], G.SymbolRationalGrid f ν hG w l x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hR
      · exact G.symbolRationalGrid_inv f ν hG w l hD
    have hrelative : G.SymbolRationalGrid f ν hG w m (F.reducedSquareRealRelativePart w R) := by
      change G.SymbolRationalGrid f ν hG w m (R * D⁻¹)
      simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts [R, D⁻¹] (by simp) hinputs
    rw [F.realReducedRelativeCoefficient_eq_map]
    exact F.realReducedSquareCoefficientMap_grid e ω hF w m _ hrelative

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FastCoefficientRelativeKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem firstCoefficientFastSubmodule_relative :
    F.firstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U) =
      F.firstCoefficientFastSubmodule w hw U.toSubmodule := by
  rw [F.firstCoefficientFastSubmodule_eq_image, F.firstCoefficientFastSubmodule_eq_image]
  simp only [reducedSquareFastRelativeSubmodule, inf_assoc, inf_idem]

theorem realFirstCoefficientFastSubmodule_relative :
    F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U) =
      F.realFirstCoefficientFastSubmodule w hw U.toSubmodule := by
  unfold realFirstCoefficientFastSubmodule
  rw [F.firstCoefficientFastSubmodule_relative]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealFastCoefficientQuotientBasis
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_fast_coefficient_quotient_projection
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 420) ∧
    ∃ Q : Matrix (FirstCoefficientIndex w ω) (FirstCoefficientIndex w ω) ℚ,
      Q * Q = Q ∧
      LinearMap.ker Q.mulVecLin = (F.firstCoefficientFastSubmodule w hw U).map
        (F.firstCoefficientBasis e ω hF w).equivFun.toLinearMap ∧
      (∀ i j, i.val.1 ≠ j.val.1 → Q i j = 0) ∧
      ∀ i j, RationalHeightLE (Q i j) H' := by
  have hg := F.exists_fast_coefficient_generators_exp e ω hF w hw U v hspan hH hv hp hn hm hq hHp
  obtain ⟨K, hK, hKp, z, hz, hzK⟩ := hg
  have hblocks := F.firstCoefficientFastSubmodule_monomial_blocks e ω hF w hw U hU
  have he := exists_submodule_block_quotient_projection (F.firstCoefficientBasis e ω hF w)
    (fun i => i.val.1) (F.firstCoefficientFastSubmodule w hw U) z hz hblocks hK hzK
  obtain ⟨Q, hQQ, hker, hblock, hQ⟩ := he
  have hcost : (imageDefiningHeight
      (Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ)
      (Fintype.card (FirstCoefficientIndex w ω)) K : ℝ) ≤ Real.exp ((p + 2) ^ 420) := by
    have h := imageDefiningHeight_le_exp _ _ K (by positivity : 0 ≤ (p + 2) ^ 40)
      (hdm.trans (le_power_budget hp (by decide : 1 ≤ 40)))
      (hd.trans (le_power_budget hp (by decide : 1 ≤ 40))) hKp
    exact exponential_budget_comp hp (by positivity) 40 10 le_rfl h
  exact ⟨_, imageDefiningHeight_pos _ _ _ hK, hcost, Q, hQQ, hker, hblock, hQ⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem exists_fast_coefficient_quotient_basis
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card (FirstCoefficientIndex w ω) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℚ (F.FirstCoefficientModule w ⧸ F.firstCoefficientFastSubmodule w hw U),
      ∃ D : Matrix (Fin d) (FirstCoefficientIndex w ω) ℚ,
      ∃ S : Matrix (FirstCoefficientIndex w ω) (Fin d) ℚ,
        LinearMap.toMatrix (F.firstCoefficientBasis e ω hF w) b
          (F.firstCoefficientFastSubmodule w hw U).mkQ = D ∧
        D * S = 1 ∧
        (∀ i j, (rows i).val.1 ≠ j.val.1 → D i j = 0) ∧
        (∀ i j, i.val.1 ≠ (rows j).val.1 → S i j = 0) ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 420) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 420)) ∧
        (∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 2954) ∧
          ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 2954)) ∧
        ∀ y : Fin d → ℚ, b.equivFun.symm y =
          (F.firstCoefficientFastSubmodule w hw U).mkQ
            ((F.firstCoefficientBasis e ω hF w).equivFun.symm (S *ᵥ y)) := by
  classical
  have he := F.exists_fast_coefficient_quotient_projection e ω hF w hw U hU v hspan hH hv
    hp hn hm hq hd hdm hHp
  obtain ⟨K, hK, hKp, Q, _, hkerQ, hQb, hQ⟩ := he
  have hr := exists_block_quotient_rows (fun i : FirstCoefficientIndex w ω => i.val.1) Q hQb hK hQ
  obtain ⟨d, hd', rows, hinj, hsurj, hker, S, hDS, hSb, hS⟩ := hr
  let D := Q.submatrix rows id
  have hkerD : LinearMap.ker D.mulVecLin = (F.firstCoefficientFastSubmodule w hw U).map
      (F.firstCoefficientBasis e ω hF w).equivFun.toLinearMap := hker.trans hkerQ
  let b := submoduleQuotientCoordinateBasis (F.firstCoefficientBasis e ω hF w)
    (F.firstCoefficientFastSubmodule w hw U) D hkerD hsurj
  have hSbudget : (rationalKernelHeight d K : ℝ) ≤ Real.exp ((p + 2) ^ 2954) := by
    have h := rationalKernelHeight_le_budget d K (by positivity : 0 ≤ (p + 2) ^ 420)
      (((Nat.cast_le.mpr hd').trans hd).trans (le_power_budget hp (by decide : 1 ≤ 420))) hKp
    exact exponential_budget_comp hp (by positivity) 420 7 le_rfl h
  refine ⟨d, hd', rows, hinj, b, D, S,
    submoduleQuotientCoordinateBasis_matrix _ _ _ _ _, hDS,
    (fun i j h => hQb (rows i) j h), hSb, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨(Nat.cast_le.mpr (hQ (rows i) j).1).trans hKp,
      (Nat.cast_le.mpr (hQ (rows i) j).2).trans hKp⟩
  · intro i j
    exact ⟨(Nat.cast_le.mpr (hS i j).1).trans hSbudget,
      (Nat.cast_le.mpr (hS i j).2).trans hSbudget⟩
  · intro y
    exact submoduleQuotientCoordinateEquiv_symm _ _ _ _ _ S hDS y

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem exists_real_fast_coefficient_quotient_basis
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card (FirstCoefficientIndex w ω) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw U),
      ∃ D : Matrix (Fin d) (FirstCoefficientIndex w ω) ℚ,
      ∃ S : Matrix (FirstCoefficientIndex w ω) (Fin d) ℚ,
        LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w) b
          (F.realFirstCoefficientFastSubmodule w hw U).mkQ = D.map (Rat.castHom ℝ) ∧
        D * S = 1 ∧
        (∀ i j, (rows i).val.1 ≠ j.val.1 → D i j = 0) ∧
        (∀ i j, i.val.1 ≠ (rows j).val.1 → S i j = 0) ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 420) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 420)) ∧
        (∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 2954) ∧
          ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 2954)) ∧
        ∀ y : Fin d → ℝ, b.equivFun.symm y =
          (F.realFirstCoefficientFastSubmodule w hw U).mkQ
            ((F.realFirstCoefficientBasis e ω hF w).equivFun.symm
              (S.map (Rat.castHom ℝ) *ᵥ y)) := by
  have h := F.exists_fast_coefficient_quotient_basis e ω hF w hw U hU v hspan hH hv
    hp hn hm hq hd hdm hHp
  obtain ⟨d, hdim, rows, hinj, b, D, S, hD, hDS, hDb, hSb, hDh, hSh, _⟩ := h
  refine ⟨d, hdim, rows, hinj, F.realFastCoefficientBasis w hw U b, D, S,
    ?_, hDS, hDb, hSb, hDh, hSh, ?_⟩
  · rw [F.realFastCoefficientBasis_matrix, hD]
  · exact F.realFastCoefficientBasis_symm w hw U e ω hF b D S hD hDS

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FastCoefficientOperationBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι κ L : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
  (b : Basis κ ℝ (F.RealFastCoefficientModule w hw U))
  (R : (κ → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)

local notation "π" => Submodule.mkQ
  (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U))

variable (hR : ∀ y,
  (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) =
    b.equivFun.symm y)

include hR

theorem fastCoefficientAdjoint_weighted_bound
    (rows : κ → FirstCoefficientIndex w ω) (T : σ → ℝ)
    (Cproj Clift D : ℝ) (hClift : 0 ≤ Clift) (hD : 0 ≤ D)
    (hproj : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF w T M x →
      ∀ i, |b.equivFun (π x) i| ≤ Cproj * M / monomialScale T (rows i).val.1)
    (hlift : ∀ M, 0 ≤ M → ∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
      F.FirstCoefficientSlowBound e ω hF w T (Clift * M) (R y))
    (g : F.realFastDiagonalSubgroup w U)
    (had : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF w T M x →
      F.FirstCoefficientSlowBound e ω hF w T (D * M) (F.realFirstCoefficientAdjoint w g.val x))
    {M : ℝ} (hM : 0 ≤ M) (y : F.RealFastCoefficientModule w hw U)
    (hy : ∀ i, |b.equivFun y i| ≤ M / monomialScale T (rows i).val.1) :
    ∀ i, |b.equivFun (F.realFastCoefficientAction w hw U g y) i| ≤
      Cproj * D * Clift * M / monomialScale T (rows i).val.1 := by
  let x := R (b.equivFun y)
  have hx : π x = y := (hR (b.equivFun y)).trans (b.equivFun.symm_apply_apply y)
  have hbound := hproj (D * (Clift * M)) (mul_nonneg hD (mul_nonneg hClift hM))
    (F.realFirstCoefficientAdjoint w g.val x)
    (had (Clift * M) (mul_nonneg hClift hM) x (hlift M hM (b.equivFun y) hy))
  have he : F.realFastCoefficientAction w hw U g y = π (F.realFirstCoefficientAdjoint w g.val x) := by
    calc
      _ = F.realFastCoefficientAction w hw U g (π x) := congrArg _ hx.symm
      _ = _ := F.realFastCoefficientAction_mk w hw U g x
  intro i
  rw [he]
  convert hbound i using 1
  ring

theorem fastCoefficientAdjoint_grid (g : F.realFastDiagonalSubgroup w U) (l m n q : ℕ)
    (hlift : ∀ y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w m (R y))
    (had : ∀ x, F.FirstCoefficientGrid e ω hF w m x →
      F.FirstCoefficientGrid e ω hF w n (F.realFirstCoefficientAdjoint w g.val x))
    (hproj : ∀ x, F.FirstCoefficientGrid e ω hF w n x → b.equivFun (π x) ∈ realDenominatorGrid q)
    (y : F.RealFastCoefficientModule w hw U) (hy : b.equivFun y ∈ realDenominatorGrid l) :
    b.equivFun (F.realFastCoefficientAction w hw U g y) ∈ realDenominatorGrid q := by
  let x := R (b.equivFun y)
  have hx : π x = y := (hR (b.equivFun y)).trans (b.equivFun.symm_apply_apply y)
  have hout := hproj _ (had x (hlift _ hy))
  have he : F.realFastCoefficientAction w hw U g y = π (F.realFirstCoefficientAdjoint w g.val x) := by
    calc
      _ = F.realFastCoefficientAction w hw U g (π x) := congrArg _ hx.symm
      _ = _ := F.realFastCoefficientAction_mk w hw U g x
  rw [he]
  exact hout

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealFastCoefficientMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

namespace NilpotentLieFiltration

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
  [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
  [Fintype κ] [DecidableEq κ] (hw : ∀ i, 0 < w i)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem realFastCoefficientAdjoint_matrix
    (b : Basis κ ℝ (F.RealFirstCoefficientModule w ⧸
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)))
    (D : Matrix κ (FirstCoefficientIndex w ω) ℚ)
    (S : Matrix (FirstCoefficientIndex w ω) κ ℚ)
    (hD : LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w) b
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ =
      D.map (Rat.castHom ℝ))
    (hDS : D * S = 1)
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U)) :
    LinearMap.toMatrix b b
        (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap =
      D.map (Rat.castHom ℝ) *
        LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w)
          (F.realFirstCoefficientBasis e ω hF w) (F.realFirstCoefficientAdjoint w g).toLinearMap *
        S.map (Rat.castHom ℝ) := by
  have hsection : LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w) b
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ *
      S.map (Rat.castHom ℝ) = 1 := by
    rw [hD]
    exact real_matrix_right_inverse D S hDS
  have h := quotient_action_matrix (F.realFirstCoefficientBasis e ω hF w) b
    (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
    (F.realFirstCoefficientAdjoint w g).toLinearMap
    (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap
    (fun x => (F.realFastCoefficientAdjoint_mk w hw U g hg x).symm)
    (S.map (Rat.castHom ℝ)) hsection
  exact h.trans (congrArg (fun P : Matrix κ (FirstCoefficientIndex w ω) ℝ =>
    P * LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w)
      (F.realFirstCoefficientBasis e ω hF w) (F.realFirstCoefficientAdjoint w g).toLinearMap *
      S.map (Rat.castHom ℝ)) hD)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FastCoefficientDimensionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

def fastCoefficientMatrixParameter (s : ℕ) (p : ℝ) : ℝ :=
  reducedMatrixParameter s p + (p + (s + 3)) ^ (s + 3) * (p + 1) + p + 2

theorem fastCoefficientMatrixParameter_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ fastCoefficientMatrixParameter s p := by
  have hr := reducedMatrixParameter_nonneg s hp
  unfold fastCoefficientMatrixParameter
  positivity

theorem le_fastCoefficientMatrixParameter (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ fastCoefficientMatrixParameter s p := by
  have hr := reducedMatrixParameter_nonneg s hp
  have hd : 0 ≤ (p + (s + 3)) ^ (s + 3) * (p + 1) := by positivity
  unfold fastCoefficientMatrixParameter
  linarith

theorem fastCoefficient_matrix_dimensions
    {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)]
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p) :
    (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ fastCoefficientMatrixParameter s p ∧
    (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ fastCoefficientMatrixParameter s p ∧
    (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ fastCoefficientMatrixParameter s p ∧
    ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤
      fastCoefficientMatrixParameter s p := by
  have hr := (F.reduced_lift_matrix_dimensions e ω hF w hw hp hι hσ hκ).2.1
  rw [Fintype.card_sum, Nat.cast_add] at hr
  have hr0 := reducedMatrixParameter_nonneg s hp
  have hd0 : 0 ≤ (p + (s + 3)) ^ (s + 3) := by positivity
  have hfac0 : 0 ≤ (p + (s + 3)) ^ (s + 3) * (p + 1) := by positivity
  have hrq : reducedMatrixParameter s p ≤ fastCoefficientMatrixParameter s p := by
    unfold fastCoefficientMatrixParameter
    linarith
  have hdf : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ (p + (s + 3)) ^ (s + 3) := by
    have h := (Nat.cast_le (α := ℝ).mpr
      (firstCoefficientIndex_card_le w ω (s + 1) hw (F.adaptedBasis_weight_le_step e ω hF))).trans
      (symbol_dimension_bound_le_power (s + 1) (Fintype.card ι) (Fintype.card σ) hp hι hσ)
    simpa [Nat.cast_add, Nat.add_assoc, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using h
  have hdq : (p + (s + 3)) ^ (s + 3) * (p + 1) ≤ fastCoefficientMatrixParameter s p := by
    unfold fastCoefficientMatrixParameter
    linarith
  refine ⟨((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hr).trans hrq,
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hr).trans hrq, ?_, ?_⟩
  · exact hdf.trans ((by nlinarith : (p + (s + 3)) ^ (s + 3) ≤
      (p + (s + 3)) ^ (s + 3) * (p + 1)).trans hdq)
  · rw [Nat.cast_mul]
    exact (mul_le_mul hdf (hκ.trans (by linarith)) (Nat.cast_nonneg _) hd0).trans hdq

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledRealFastCoefficientAction
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem firstCoefficientIndex_grade_eq_of_monomial_eq {σ ι : Type*}
    (w : σ → ℕ) (ω : ι → ℕ) (i j : FirstCoefficientIndex w ω)
    (h : i.val.1 = j.val.1) : ω i.val.2 = ω j.val.2 :=
  i.property.symm.trans ((congrArg (fun α => Finsupp.weight w α + 1) h).trans j.property)

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
  [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
  [Fintype κ] [DecidableEq κ] (hw : ∀ i, 0 < w i)
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem realFastCoefficientAdjoint_unitriangular
    (rows : κ → FirstCoefficientIndex w ω)
    (b : Basis κ ℝ (F.RealFirstCoefficientModule w ⧸
      F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)))
    (D : Matrix κ (FirstCoefficientIndex w ω) ℚ)
    (S : Matrix (FirstCoefficientIndex w ω) κ ℚ)
    (hD : LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w) b
      (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ =
      D.map (Rat.castHom ℝ))
    (hDS : D * S = 1)
    (hDb : ∀ a i, (rows a).val.1 ≠ i.val.1 → D a i = 0)
    (hSb : ∀ i a, i.val.1 ≠ (rows a).val.1 → S i a = 0)
    (g : F.RealAdaptedPolynomialGroup w)
    (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
    (a c : κ) (hac : ω (rows a).val.2 ≤ ω (rows c).val.2) :
    LinearMap.toMatrix b b
        (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
      (1 : Matrix κ κ ℝ) a c := by
  rw [F.realFastCoefficientAdjoint_matrix e ω hF w hw U b D S hD hDS g hg]
  apply block_quotient_unitriangular (fun i : FirstCoefficientIndex w ω => ω i.val.2)
    (fun a => ω (rows a).val.2) _ _ _ ?_ ?_ (real_matrix_right_inverse D S hDS) ?_ a c hac
  · intro a i hai
    change (D a i : ℝ) = 0
    have h := hDb a i (fun he => hai (firstCoefficientIndex_grade_eq_of_monomial_eq w ω _ _ he))
    rw [h, Rat.cast_zero]
  · intro i a hia
    change (S i a : ℝ) = 0
    have h := hSb i a (fun he => hia (firstCoefficientIndex_grade_eq_of_monomial_eq w ω _ _ he))
    rw [h, Rat.cast_zero]
  · intro i j hij
    rw [F.realFirstCoefficientAdjoint_matrix_entry e ω hF w g j i hij]
    simp only [Matrix.one_apply, eq_comm]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem exists_real_fast_coefficient_unitriangular_basis
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card (FirstCoefficientIndex w ω) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)),
      ∃ D : Matrix (Fin d) (FirstCoefficientIndex w ω) ℚ,
      ∃ S : Matrix (FirstCoefficientIndex w ω) (Fin d) ℚ,
        LinearMap.toMatrix (F.realFirstCoefficientBasis e ω hF w) b
          (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ = D.map (Rat.castHom ℝ) ∧
        D * S = 1 ∧
        (∀ i j, (rows i).val.1 ≠ j.val.1 → D i j = 0) ∧
        (∀ i j, i.val.1 ≠ (rows j).val.1 → S i j = 0) ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 420) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 420)) ∧
        (∀ i j, ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 2954) ∧
          ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 2954)) ∧
        (∀ y : Fin d → ℝ, b.equivFun.symm y =
          (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
            ((F.realFirstCoefficientBasis e ω hF w).equivFun.symm
              (S.map (Rat.castHom ℝ) *ᵥ y))) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c := by
  have h := F.exists_real_fast_coefficient_quotient_basis e ω hF w hw U.toSubmodule hU
    v hspan hH hv hp hn hm hq hd hdm hHp
  rw [← F.realFirstCoefficientFastSubmodule_relative w hw U] at h
  obtain ⟨d, hdim, rows, hinj, b, D, S, hD, hDS, hDb, hSb, hDh, hSh, hrep⟩ := h
  refine ⟨d, hdim, rows, hinj, b, D, S, hD, hDS, hDb, hSb, hDh, hSh, hrep, ?_⟩
  intro g hg a c hac
  exact F.realFastCoefficientAdjoint_unitriangular e ω hF w hw U rows b D S hD hDS
    hDb hSb g hg a c hac

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeEquivalenceCoordinateMaps
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerVectorEquivalence

theorem of_coordinate_maps {σ I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {s : ℕ} {p r : ℝ} {f : I → (σ → ℤ) → ℂ} {g : J → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g)
    (f' : K → (σ → ℤ) → ℂ) (g' : L → (σ → ℤ) → ℂ)
    (a : K → I) (b : L → J)
    (hf : ∀ k x, f' k x = f (a k) x) (hg : ∀ l x, g' l x = g (b l) x)
    (hK : (Fintype.card K : ℝ) ≤ Real.exp r) (hL : (Fintype.card L : ℝ) ≤ Real.exp r)
    (hpr : p ≤ r) : NativeIntegerVectorEquivalence s r f' g' := by
  refine ⟨hK, hL, fun k l => ?_⟩
  obtain ⟨R⟩ := E.expansion (a k) (b l)
  have heq : (fun x => f (a k) x * star (g (b l) x)) =
      (fun x => f' k x * star (g' l x)) := by
    funext x
    rw [hf, hg]
  exact ⟨heq ▸ R.mono hpr⟩

end Erdos3.NativeIntegerVectorEquivalence

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FastCoefficientDerivativeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem exists_controlled_real_fast_coefficient_coordinates
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card (FirstCoefficientIndex w ω) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)),
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 2958) ∧ l ∣ m ∧
        (∀ x, F.FirstCoefficientGrid e ω hF w l x →
          b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) ∈ realDenominatorGrid m) ∧
        (∀ y : Fin d → ℝ, y ∈ realDenominatorGrid l →
          F.FirstCoefficientGrid e ω hF w m (R y)) ∧
        (∀ y : Fin d → ℝ, (F.realFirstCoefficientFastSubmodule w hw
          (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) = b.equivFun.symm y) ∧
        (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
          (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
            |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
              (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) i| ≤
                Real.exp ((p + 2) ^ 2958) * M / monomialScale T (rows i).val.1) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
            F.FirstCoefficientSlowBound e ω hF w T (Real.exp ((p + 2) ^ 2958) * M) (R y))) ∧
        (∀ i j, (rows j).val.1 ≠ i.val.1 →
          b.repr ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ
              (F.realFirstCoefficientBasis e ω hF w i)) j = 0) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c := by
  have hb := F.exists_real_fast_coefficient_unitriangular_basis e ω hF w hw U hU
    v hspan hH hv hp hn hm hq hd hdm hHp
  obtain ⟨d, hdim, rows, hinj, b, D, S, hD, hDS, hDb, hSb, hDh, hSh, _, haction⟩ := hb
  have hDh' : ∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 2954) ∧
      ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 2954) := by
    have hpow : Real.exp ((p + 2) ^ 420) ≤ Real.exp ((p + 2) ^ 2954) :=
      Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by decide))
    exact fun i j => ⟨(hDh i j).1.trans hpow, (hDh i j).2.trans hpow⟩
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hdim).trans hd
  have hc := controlled_weighted_quotient_coordinates (F.realFirstCoefficientBasis e ω hF w) b
    (F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)).mkQ
    (fun i => i.val.1) (fun i => (rows i).val.1) D S hD hDS hDb hSb hp hd hd'
    2954 (by decide) hDh' hSh l hl hlp
  obtain ⟨m, hmpos, hmbound, hlm, hgrid, hRgrid, hR, hweighted⟩ := hc
  refine ⟨d, hdim, rows, hinj, b, rationalCoordinateSection (F.realFirstCoefficientBasis e ω hF w) S,
    m, hmpos, hmbound, hlm, hgrid, hRgrid, hR, ?_, ?_, haction⟩
  · intro T hT M hM
    exact hweighted (monomialScale T) (monomialScale_pos T hT) M hM
  · intro i j hij
    have h := congrArg (fun A => A j i) hD
    simpa only [LinearMap.toMatrix_apply, Matrix.map_apply, hDb j i hij, map_zero] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

def FastCoefficientCoordinateSpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (_hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (_hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {H : ℕ} (_hH : 1 ≤ H)
    (_hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p),
    ∃ d : ℕ, d ≤ Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)),
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ x, F.FirstCoefficientGrid e ω hF w l x →
          b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) ∈ realDenominatorGrid m) ∧
        (∀ y : Fin d → ℝ, y ∈ realDenominatorGrid l →
          F.FirstCoefficientGrid e ω hF w m (R y)) ∧
        (∀ y : Fin d → ℝ, (F.realFirstCoefficientFastSubmodule w hw
          (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) = b.equivFun.symm y) ∧
        (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
          (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
            |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
              (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) i| ≤
                Real.exp ((p + C) ^ C) * M / monomialScale T (rows i).val.1) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
            F.FirstCoefficientSlowBound e ω hF w T (Real.exp ((p + C) ^ C) * M) (R y))) ∧
        (∀ i j, (rows j).val.1 ≠ i.val.1 →
          b.repr ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ
              (F.realFirstCoefficientBasis e ω hF w i)) j = 0) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c

theorem exists_fast_coefficient_coordinate_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ FastCoefficientCoordinateSpec s C := by
  let Q : Polynomial ℕ :=
    3 * (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) * (Polynomial.X + 1) +
    2 * Polynomial.X + 2 +
    (Polynomial.X + Polynomial.C (s + 3)) ^ (s + 3) * (Polynomial.X + 1) + Polynomial.X + 2
  let B : Polynomial ℕ := (Q + 2) ^ 2958
  have hexists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hexists
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw U hU v hspan H hH hv p hp hι hσ hκ hHp l hl hlp
  classical
  let : Finite (ReducedSquareSymbolIndex s w ω) := F.reducedSquareSymbolIndex_finite e ω hF w hw
  let : Fintype (ReducedSquareSymbolIndex s w ω) := Fintype.ofFinite _
  let : Finite (QuotientTopSymbolIndex s w ω) := F.quotientTopSymbolIndex_finite e ω hF w hw
  let : Fintype (QuotientTopSymbolIndex s w ω) := Fintype.ofFinite _
  let : Fintype (FirstCoefficientIndex w ω) :=
    firstCoefficientIndexFintype w ω (s + 1) hw (F.adaptedBasis_weight_le_step e ω hF)
  let q := fastCoefficientMatrixParameter s p
  have hq : 0 ≤ q := fastCoefficientMatrixParameter_nonneg s hp
  have hpq : p ≤ q := le_fastCoefficientMatrixParameter s hp
  have hdims := F.fastCoefficient_matrix_dimensions e ω hF w hw hp hι hσ hκ
  have hfinal : (q + 2) ^ 2958 ≤ (p + C) ^ C := by
    simpa [B, Q, q, fastCoefficientMatrixParameter, reducedMatrixParameter, Polynomial.eval₂_pow]
      using hbound p hp
  have hraw := F.exists_controlled_real_fast_coefficient_coordinates e ω hF w hw U hU
    v hspan hH hv hq hdims.1 (hκ.trans hpq) hdims.2.1 hdims.2.2.1 hdims.2.2.2
    (hHp.trans (Real.exp_le_exp.mpr hpq)) l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  obtain ⟨d, hdim, rows, hinj, b, R, m, hm, hmp, hlm, hgrid, hRgrid, hR, hweighted, hblock, haction⟩ := hraw
  have hdim' : d ≤ Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1) := by
    exact hdim.trans (firstCoefficientIndex_card_le w ω (s + 1) hw
      (F.adaptedBasis_weight_le_step e ω hF))
  have hbudget : Real.exp ((q + 2) ^ 2958) ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hfinal
  refine ⟨d, hdim', rows, hinj, b, R, m, hm, hmp.trans hbudget, hlm,
    hgrid, hRgrid, hR, ?_, hblock, haction⟩
  intro T hT M hM
  obtain ⟨hproj, hlift⟩ := hweighted T hT M hM
  constructor
  · intro x hx i
    exact (hproj x hx i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget hM) (monomialScale_pos T hT _).le)
  · intro y hy i
    exact (hlift y hy i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget hM) (monomialScale_pos T hT _).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem exists_uniform_real_fast_coefficient_coordinates
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    [Fintype (FirstCoefficientIndex w ω)] [DecidableEq (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hd : (Fintype.card (FirstCoefficientIndex w ω) : ℝ) ≤ p)
    (hdm : ((Fintype.card (FirstCoefficientIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card (FirstCoefficientIndex w ω) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)),
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ Real.exp ((p + 2) ^ 2958) ∧
        (∀ l : ℕ, ∀ x, F.FirstCoefficientGrid e ω hF w l x →
          b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) ∈ realDenominatorGrid (δ * l)) ∧
        (∀ l : ℕ, ∀ y : Fin d → ℝ, y ∈ realDenominatorGrid l →
          F.FirstCoefficientGrid e ω hF w (δ * l) (R y)) ∧
        (∀ y : Fin d → ℝ, (F.realFirstCoefficientFastSubmodule w hw
          (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) = b.equivFun.symm y) ∧
        (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
          (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
            |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
              (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) i| ≤
                Real.exp ((p + 2) ^ 2958) * M / monomialScale T (rows i).val.1) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
            F.FirstCoefficientSlowBound e ω hF w T (Real.exp ((p + 2) ^ 2958) * M) (R y))) ∧
        (∀ i j, (rows j).val.1 ≠ i.val.1 →
          b.repr ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ
              (F.realFirstCoefficientBasis e ω hF w i)) j = 0) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c := by
  have hOne : ((1 : ℕ) : ℝ) ≤ Real.exp p := by simpa only [Nat.cast_one] using Real.one_le_exp hp
  have hraw := F.exists_controlled_real_fast_coefficient_coordinates e ω hF w hw U hU
      v hspan hH hv hp hn hm hq hd hdm hHp 1 (by decide) hOne
  obtain ⟨d, hdim, rows, hinj, b, R, δ, hδ, hδp, _, hproj, hlift, hright, hweighted, hblock, haction⟩ := hraw
  refine ⟨d, hdim, rows, hinj, b, R, δ, hδ, hδp, ?_, ?_, hright, hweighted, hblock, haction⟩
  · intro l x hx
    exact linearMap_grid_of_integer (F.realFirstCoefficientBasis e ω hF w).equivFun.toLinearMap
      (b.equivFun.toLinearMap.comp (F.realFirstCoefficientFastSubmodule w hw
        (F.reducedSquareFastRelativeSubmodule w U)).mkQ) δ hproj l x hx
  · intro l y hy
    exact linearMap_grid_of_integer (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      ((F.realFirstCoefficientBasis e ω hF w).equivFun.toLinearMap.comp R) δ hlift l y hy

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

variable {σ κ L : Type*} [Fintype σ] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
  (b : Basis κ ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1) ⧸
    F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)))

noncomputable def fastCoefficientDirectionCoordinates
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) : (σ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  b.equivFun.toLinearMap.comp
    ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ.comp
        (F.realFirstCoefficientDirectionMap B.coord))

theorem fastCoefficientDirectionCoordinates_apply
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (h : σ → ℝ) :
    F.fastCoefficientDirectionCoordinates U b B h =
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
          (F.realFirstCoefficientDirectionMap B.coord h)) := rfl

omit [Fintype σ] in
theorem fastCoefficientAdjoint_coordinates [DecidableEq κ]
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (x : F.RealFirstCoefficientModule (fun _ : σ => 1)) :
    b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
        (F.realFirstCoefficientAdjoint (fun _ => 1) B x)) =
      LinearMap.toMatrix b b (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap *ᵥ
        b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) := by
  have h := LinearMap.toMatrix_mulVec_repr b b
    (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap
    ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x)
  exact (congrArg b.equivFun (F.realFastCoefficientAdjoint_mk (fun _ => 1) (by simp) U B hB x)).symm.trans
    h.symm

theorem fastCoefficientDerivative_coordinates [DecidableEq κ]
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (h : σ → ℝ) (S R : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (heq : F.realFirstCoefficientDirectionMap B.coord h -
      (S + F.realFirstCoefficientAdjoint (fun _ => 1) B R) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)) :
    F.fastCoefficientDirectionCoordinates U b B h =
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ S) +
      LinearMap.toMatrix b b (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap *ᵥ
        b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ R) := by
  have hq := (Submodule.Quotient.eq
    (F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))).mpr heq
  let q := (F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
  have hadd := (b.equivFun.toLinearMap.comp q).map_add S (F.realFirstCoefficientAdjoint (fun _ => 1) B R)
  have hadj := F.fastCoefficientAdjoint_coordinates U b B hB R
  exact (congrArg b.equivFun hq).trans (hadd.trans (congrArg₂ (· + ·) rfl hadj))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialLiftArrays
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

namespace VectorPolynomial

noncomputable def assembleFamily {σ κ R V : Type*} [Fintype κ] [CommRing R]
    [AddCommGroup V] [Module R V] (P : κ → VectorPolynomial σ R V) :
    VectorPolynomial σ R (κ → V) := by
  classical
  exact ∑ k, map (LinearMap.single R (fun _ : κ => V) k) (P k)

@[simp] theorem coefficients_assembleFamily {σ κ R V : Type*} [Fintype κ] [CommRing R]
    [AddCommGroup V] [Module R V] (P : κ → VectorPolynomial σ R V) (α : σ →₀ ℕ) (k : κ) :
    coefficients (assembleFamily P) α k = coefficients (P k) α := by
  classical
  simp [assembleFamily, LinearMap.single_apply, Pi.single_apply]

end VectorPolynomial

open VectorPolynomial

variable {σ κ ι L : Type*} [Fintype κ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {V : Submodule ℚ L}

noncomputable def liftQuotientArray (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) : VectorPolynomial σ ℚ (κ × ι → ℝ) :=
  assembleFamily (fun bi : κ × ι => map
    (((LinearMap.proj bi.2).comp (realQuotientCoordinateMap f)).restrictScalars ℚ) (S bi.1))

@[simp] theorem coefficients_liftQuotientArray (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (α : σ →₀ ℕ) (bi : κ × ι) :
    coefficients (liftQuotientArray f S) α bi = realQuotientCoordinateMap f (coefficients (S bi.1) α) bi.2 := by
  rw [liftQuotientArray, coefficients_assembleFamily, coefficients_map]
  rfl

theorem liftQuotientArray_coefficient_eq_zero (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (α : σ →₀ ℕ)
    (hS : ∀ t, coefficients (S t) α = 0) : coefficients (liftQuotientArray f S) α = 0 := by
  funext bi
  rw [coefficients_liftQuotientArray, hS, map_zero]
  rfl

theorem bracket_system_matches_lift_array (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (A : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (h : map ((realBracketSystem f k).restrictScalars ℚ) A = liftQuotientArray f S) :
    ∀ t α, coefficients (S t - ⁅A, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆) α ∈ V.baseChange ℝ := by
  intro t α
  apply (realQuotientCoordinateMap_eq_zero_iff f _).mp
  funext i
  have hi := congrArg (fun P : VectorPolynomial σ ℚ (κ × ι → ℝ) => coefficients P α (t, i)) h
  simp only [coefficients_map, LinearMap.restrictScalars_apply,
    coefficients_liftQuotientArray, realBracketSystem_apply] at hi
  rw [map_sub, Finsupp.sub_apply, coefficients_lie_constant, map_sub, Pi.sub_apply]
  exact sub_eq_zero.mpr hi.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ScalarFunctionalCoefficientGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

theorem scalarFunctionalDenominator_pos (b : Basis ι ℚ V) (θ : V →ₗ[ℚ] ℚ) :
    0 < matrixDenominator (fun (_ : Unit) i => θ (b i)) :=
  matrixDenominator_pos _

theorem scalarFunctionalDenominator_le (b : Basis ι ℚ V) (θ : V →ₗ[ℚ] ℚ)
    {H : ℕ} (hθ : ∀ i, RationalHeightLE (θ (b i)) H) :
    matrixDenominator (fun (_ : Unit) i => θ (b i)) ≤ H ^ Fintype.card ι := by
  simpa using matrixDenominator_le (fun (_ : Unit) i => θ (b i)) (fun _ i => hθ i)

theorem realifyFunctional_denominator_grid (b : Basis ι ℚ V) (θ : V →ₗ[ℚ] ℚ)
    (m : ℕ) (x : ℝ ⊗[ℚ] V)
    (hx : (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid m) :
    ∃ z : ℤ,
      ((matrixDenominator (fun (_ : Unit) i => θ (b i)) * m : ℕ) : ℝ) *
        realifyFunctional θ x = (z : ℝ) := by
  let ℓ : V →ₗ[ℚ] (Unit → ℚ) := LinearMap.pi (fun _ => θ)
  obtain ⟨z, hz⟩ := realifyCoordinateMap_grid b ℓ m x hx
  refine ⟨z (), ?_⟩
  exact (congrFun hz ()).symm

end Erdos3

end

end OAI
end

