import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PartialProductDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem product_piecewise_split (S : Finset ι) (a b : ι → ℝ) :
    (∏ i, if i ∈ S then a i else b i) = (∏ i ∈ S, a i) * ∏ i ∈ Finset.univ \ S, b i := by
  rw [Finset.prod_ite]
  have h₁ : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
  have h₂ : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext i; simp
  rw [h₁, h₂]

theorem partial_product_difference (S : Finset ι) (a b : ι → ℝ) :
    (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * (∏ i, if i ∈ S \ U then a i else b i)) =
      ∏ i, if i ∈ S then a i - b i else b i := by
  calc
    _ = (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * (∏ i ∈ S \ U, a i) * ∏ i ∈ U, b i) *
        ∏ i ∈ Finset.univ \ S, b i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U hU
      have hUS := Finset.mem_powerset.mp hU
      have he : Finset.univ \ (S \ U) = (Finset.univ \ S) ∪ U := by
        ext i
        by_cases hi : i ∈ S <;> by_cases hu : i ∈ U <;> simp_all
      have hd : Disjoint (Finset.univ \ S) U := by
        apply Finset.disjoint_left.mpr
        intro i hi hu
        exact (Finset.mem_sdiff.mp hi).2 (hUS hu)
      rw [product_piecewise_split, he, Finset.prod_union hd]
      ring
    _ = (∏ i ∈ S, (a i - b i)) * ∏ i ∈ Finset.univ \ S, b i := by
      rw [← Finset.prod_sub]
    _ = _ := (product_piecewise_split S (fun i => a i - b i) b).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PrimitiveCorrectionRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def primitiveCorrectionRadius (s u b i : ℕ) (L M : ℝ) : ℝ :=
  (((u + b : ℕ) : ℝ) + 1) ^ s * M * (max 1 ((i : ℝ) * L)) ^ s

theorem primitiveCorrectionRadius_nonneg (s u b i : ℕ) (L : ℝ) {M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ primitiveCorrectionRadius s u b i L M := by
  unfold primitiveCorrectionRadius
  positivity

theorem primitiveCorrectionRadius_le_exp (s u b i : ℕ) {p t L M : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hu : (u : ℝ) ≤ p) (hb : (b : ℝ) ≤ p) (hi : (i : ℝ) ≤ p)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp t) (hLcap : L ≤ Real.exp t) :
    primitiveCorrectionRadius s u b i L M ≤
      Real.exp ((s : ℝ) * (3 * p + 1) + (s + 1) * t) := by
  have hbase : ((u + b : ℕ) : ℝ) + 1 ≤ Real.exp (2 * p + 1) := by
    rw [Nat.cast_add]
    linarith [Real.add_one_le_exp (2 * p + 1)]
  have hie : (i : ℝ) ≤ Real.exp p :=
    hi.trans (by linarith [Real.add_one_le_exp p])
  have hmax : max 1 ((i : ℝ) * L) ≤ Real.exp (p + t) := by
    apply max_le
    · exact Real.one_le_exp (add_nonneg hp ht)
    · calc
        _ ≤ (i : ℝ) * Real.exp t := mul_le_mul_of_nonneg_left hLcap (Nat.cast_nonneg _)
        _ ≤ Real.exp p * Real.exp t :=
          mul_le_mul_of_nonneg_right hie (Real.exp_nonneg _)
        _ = Real.exp (p + t) := (Real.exp_add _ _).symm
  calc
    primitiveCorrectionRadius s u b i L M ≤
        (Real.exp (2 * p + 1)) ^ s * Real.exp t * (Real.exp (p + t)) ^ s := by
      unfold primitiveCorrectionRadius
      apply mul_le_mul
      · exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase s) hMcap hM
          (by positivity)
      · exact pow_le_pow_left₀ (by positivity) hmax s
      · positivity
      · positivity
    _ = Real.exp ((s : ℝ) * (3 * p + 1) + (s + 1) * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem primitive_correction_radius_bound (s u b i : ℕ) {p t L M : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hu : (u : ℝ) ≤ p) (hb : (b : ℝ) ≤ p) (hi : (i : ℝ) ≤ p)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp t) (hLcap : L ≤ Real.exp t) :
    let Rcap := (((u + b : ℕ) : ℝ) + 1) ^ s * M * (max 1 ((i : ℝ) * L)) ^ s
    0 ≤ Rcap ∧ Rcap ≤ Real.exp ((s : ℝ) * (3 * p + 1) + (s + 1) * t) :=
  ⟨primitiveCorrectionRadius_nonneg s u b i L hM,
    primitiveCorrectionRadius_le_exp s u b i hp ht hu hb hi hM hMcap hLcap⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarBadSublevelRamp
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

noncomputable def scalarBadSublevelRamp (κ t : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * |t| / κ))

theorem scalarBadSublevelRamp_range (κ t : ℝ) :
    scalarBadSublevelRamp κ t ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem scalarBadSublevelRamp_eq_one {κ t : ℝ} (hκ : 0 < κ) (ht : |t| ≤ κ / 2) :
    scalarBadSublevelRamp κ t = 1 := by
  have hr : 2 * |t| / κ ≤ 1 := (div_le_one hκ).mpr (by linarith)
  rw [scalarBadSublevelRamp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem scalarBadSublevelRamp_eq_zero {κ t : ℝ} (hκ : 0 < κ) (ht : κ ≤ |t|) :
    scalarBadSublevelRamp κ t = 0 := by
  have hr : 2 ≤ 2 * |t| / κ := (le_div_iff₀ hκ).mpr (by linarith)
  rw [scalarBadSublevelRamp, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem scalarBadSublevelRamp_lipschitz {κ : ℝ} (hκ : 0 < κ) :
    LipschitzWith ⟨2 / κ, by positivity⟩ (scalarBadSublevelRamp κ) := by
  have hraw : LipschitzWith ⟨2 / κ, by positivity⟩ (fun t : ℝ => 2 - 2 * |t| / κ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have he : (2 - 2 * |x| / κ) - (2 - 2 * |y| / κ) = -(2 / κ) * (|x| - |y|) := by ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / κ)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity)
  exact (hraw.const_min 1).const_max 0

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitBoundProductDifference
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem norm_finset_prod_sub_prod_le_sum {ι A : Type*}
    [NormedCommRing A] [NormOneClass A]
    (s : Finset ι) (f g : ι → A)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hprod : ‖∏ i ∈ s, f i‖ ≤ 1 :=
      (s.norm_prod_le f).trans (Finset.prod_le_one₀ (fun i _ => norm_nonneg (f i)) hfs)
    have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      ‖f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)‖ =
          ‖(f a - g a) * (∏ i ∈ s, f i) +
            g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := by congr 1; ring
      _ ≤ ‖(f a - g a) * (∏ i ∈ s, f i)‖ +
          ‖g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ +
          ‖g a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖f a - g a‖ * 1 + 1 * (∑ i ∈ s, ‖f i - g i‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
          (mul_le_mul hga (ih hfs hgs) (norm_nonneg _) (by norm_num))
      _ = ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := by simp

theorem norm_prod_sub_prod_le_sum {ι A : Type*} [Fintype ι]
    [NormedCommRing A] [NormOneClass A]
    (f g : ι → A) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i, f i) - ∏ i, g i‖ ≤ ∑ i, ‖f i - g i‖ :=
  norm_finset_prod_sub_prod_le_sum Finset.univ f g (fun i _ => hf i) (fun i _ => hg i)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFiberRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_finite_fiber_representatives {α β : Type*} {n : ℕ}
    (f : α → β) (P : α → Prop) (c : Fin n → β)
    (hc : ∀ a, P a → ∃ i, c i = f a) :
    ∃ m : ℕ, m ≤ n ∧ ∃ d : Fin m → α,
      (∀ j, P (d j)) ∧
      ∀ a, P a → ∃ j, f (d j) = f a := by
  classical
  let I := {i : Fin n // ∃ a, P a ∧ f a = c i}
  let choose : I → α := fun i => Classical.choose i.property
  have hchoose (i : I) : P (choose i) ∧ f (choose i) = c i.val :=
    Classical.choose_spec i.property
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, ?_, fun j => choose (e.symm j), ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      Fintype.card_subtype_le (fun i : Fin n => ∃ a, P a ∧ f a = c i)
  · intro j
    exact (hchoose _).1
  · intro a ha
    obtain ⟨i, hi⟩ := hc a ha
    let i' : I := ⟨i, a, ha, hi.symm⟩
    refine ⟨e i', ?_⟩
    change f (choose (e.symm (e i'))) = f a
    rw [Equiv.symm_apply_apply]
    exact (hchoose i').2.trans hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateTreeTrace
noncomputable section
namespace OAI

section

namespace Erdos3

universe u v

inductive CoordinateDecisionTree (ι : Type u) (Value : ι → Type v) : Type (max u v)
  | leaf : CoordinateDecisionTree ι Value
  | split (i : ι) (children : Value i → CoordinateDecisionTree ι Value) : CoordinateDecisionTree ι Value

namespace CoordinateDecisionTree

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

inductive Valid (Good : Finset ι → (∀ i, Value i) → Prop) :
    Finset ι → (∀ i, Value i) → CoordinateDecisionTree ι Value → ℕ → Prop
  | leaf {I : Finset ι} {x : ∀ i, Value i} {d : ℕ} (good : Good I x) : Valid Good I x .leaf d
  | split {I : Finset ι} {x : ∀ i, Value i} {i : ι}
      {children : Value i → CoordinateDecisionTree ι Value} {d : ℕ}
      (fresh : i ∉ I)
      (branches : ∀ value, Valid Good (insert i I) (Function.update x i value) (children value) d) :
      Valid Good I x (.split i children) (d + 1)

theorem Valid.weaken {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (extra : ℕ) : Valid Good I x tree (d + extra) := by
  induction h with
  | leaf good => exact .leaf good
  | @split I x i children d fresh branches ih =>
    have hsum : d + 1 + extra = d + extra + 1 := by omega
    rw [hsum]
    exact .split fresh ih

theorem Valid.mono {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d e : ℕ}
    (h : Valid Good I x tree d) (hde : d ≤ e) : Valid Good I x tree e := by
  have he : d + (e - d) = e := Nat.add_sub_of_le hde
  simpa only [he] using h.weaken (e - d)

end CoordinateDecisionTree

end Erdos3

end

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem Valid.congr_assignment {Good : Finset ι → (∀ i, Value i) → Prop}
    (hlocal : ∀ I x y, (∀ i ∈ I, x i = y i) → Good I x → Good I y)
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (y : ∀ i, Value i) (hxy : ∀ i ∈ I, x i = y i) :
    Valid Good I y tree d := by
  induction h generalizing y with
  | leaf good => exact .leaf (hlocal _ _ _ hxy good)
  | @split I x i children d fresh branches ih =>
    apply Valid.split fresh
    intro value
    apply ih value (Function.update y i value)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Function.update_self]
    · have hji : j ≠ i := by intro heq; subst j; exact fresh hj
      simpa only [Function.update_of_ne hji] using hxy j hj

end Erdos3.CoordinateDecisionTree

end

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem Valid.preserve_subset {Good : Finset ι → (∀ i, Value i) → Prop}
    {I M : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (hMI : M ⊆ I) :
    Valid (fun J y => M ⊆ J ∧ Good J y) I x tree d := by
  revert hMI
  induction h with
  | leaf good => intro hMI; exact .leaf ⟨hMI, good⟩
  | @split I x i children d fresh branches ih =>
    intro hMI
    exact .split fresh (fun value => ih value (hMI.trans (Finset.subset_insert i I)))

end Erdos3.CoordinateDecisionTree

end

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

def trace : CoordinateDecisionTree ι Value → Finset ι → (∀ i, Value i) → (∀ i, Value i) →
    Finset ι × (∀ i, Value i)
  | .leaf, I, x, _ => (I, x)
  | .split i children, I, x, input =>
    trace (children (input i)) (insert i I) (Function.update x i (input i)) input

theorem trace_contains (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (x input : ∀ i, Value i) : I ⊆ (trace tree I x input).1 := by
  induction tree generalizing I x with
  | leaf => exact Finset.Subset.refl I
  | split i children ih =>
    exact (Finset.subset_insert i I).trans (ih (input i) (insert i I) (Function.update x i (input i)))

theorem trace_agrees (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (x input : ∀ i, Value i) (hagree : ∀ i ∈ I, x i = input i) :
    ∀ i ∈ (trace tree I x input).1, (trace tree I x input).2 i = input i := by
  induction tree generalizing I x with
  | leaf => exact hagree
  | split i children ih =>
    apply ih (input i) (insert i I) (Function.update x i (input i))
    intro j hj
    by_cases hji : j = i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hji]
      exact hagree j (Finset.mem_of_mem_insert_of_ne hj hji)

theorem Valid.trace_good {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (input : ∀ i, Value i) :
    Good (trace tree I x input).1 (trace tree I x input).2 := by
  induction h generalizing input with
  | leaf good => exact good
  | @split I x i children d fresh branches ih => exact ih (input i) input

theorem Valid.trace_card_le {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (input : ∀ i, Value i) :
    (trace tree I x input).1.card ≤ I.card + d := by
  induction h generalizing input with
  | leaf good => simp only [trace]; omega
  | @split I x i children d fresh branches ih =>
    have hchild := ih (input i) input
    have hcard := Finset.card_insert_of_notMem fresh
    change (trace (children (input i)) (insert i I) (Function.update x i (input i)) input).1.card ≤ _
    omega

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankedCoordinateDecisionTree
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v w

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem Valid.map {Good Better : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (hmap : ∀ J y, Good J y → Better J y) : Valid Better I x tree d := by
  induction h with
  | leaf good => exact .leaf (hmap _ _ good)
  | split fresh branches ih => exact .split fresh ih

theorem Valid.substitute {Good Better : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d e : ℕ}
    (h : Valid Good I x tree d)
    (replace : ∀ J y, Good J y → ∃ next : CoordinateDecisionTree ι Value, Valid Better J y next e) :
    ∃ next : CoordinateDecisionTree ι Value, Valid Better I x next (d + e) := by
  classical
  induction h with
  | @leaf I x d good =>
    obtain ⟨next, hnext⟩ := replace I x good
    exact ⟨next, hnext.mono (by omega)⟩
  | @split I x i children d fresh branches ih =>
    choose next hnext using ih
    have hsum : d + 1 + e = (d + e) + 1 := by omega
    rw [hsum]
    exact ⟨.split i next, .split fresh hnext⟩

theorem exists_of_rank_decreasing_step
    (State : Finset ι → (∀ i, Value i) → Type w)
    (rank : ∀ I x, State I x → ℕ) (Good : Finset ι → (∀ i, Value i) → Prop) (cost : ℕ)
    (step : ∀ I x (state : State I x), ∃ tree : CoordinateDecisionTree ι Value,
      Valid (fun J y => Good J y ∨ ∃ next : State J y, rank J y next < rank I x state) I x tree cost)
    (I : Finset ι) (x : ∀ i, Value i) (state : State I x) :
    ∃ tree : CoordinateDecisionTree ι Value, Valid Good I x tree (cost * (rank I x state + 1)) := by
  have build : ∀ n : ℕ, ∀ I x (state : State I x), rank I x state = n →
      ∃ tree : CoordinateDecisionTree ι Value, Valid Good I x tree (cost * (n + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I x state hn
      obtain ⟨tree, htree⟩ := step I x state
      have replace : ∀ J y, (Good J y ∨ ∃ next : State J y, rank J y next < rank I x state) →
          ∃ nextTree : CoordinateDecisionTree ι Value, Valid Good J y nextTree (cost * n) := by
        intro J y hleaf
        rcases hleaf with hgood | ⟨next, hlt⟩
        · exact ⟨.leaf, .leaf hgood⟩
        · have hlt' : rank J y next < n := by simpa only [hn] using hlt
          obtain ⟨nextTree, hnext⟩ := ih (rank J y next) hlt' J y next rfl
          exact ⟨nextTree, hnext.mono (Nat.mul_le_mul_left cost (by omega))⟩
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using htree.substitute replace
  exact build (rank I x state) I x state rfl

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateTreeBatch
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem exists_query_batch
    (Good : Finset ι → (∀ i, Value i) → Prop) (batch : Finset ι) (d : ℕ) :
    ∀ (I : Finset ι) (x : ∀ i, Value i), Disjoint I batch →
    (∀ y : ∀ i, Value i, (∀ i ∈ I, y i = x i) →
      ∃ tree : CoordinateDecisionTree ι Value, Valid Good (I ∪ batch) y tree d) →
    ∃ tree : CoordinateDecisionTree ι Value, Valid Good I x tree (batch.card + d) := by
  classical
  induction batch using Finset.induction_on with
  | empty =>
    intro I x hdisjoint continuation
    simpa only [Finset.union_empty, Finset.card_empty, Nat.zero_add] using
      continuation x (fun _ _ => rfl)
  | @insert i batch fresh ih =>
    intro I x hdisjoint continuation
    have hi : i ∉ I := by
      intro hi
      exact Finset.disjoint_left.mp hdisjoint hi (Finset.mem_insert_self _ _)
    have hIB : Disjoint (insert i I) batch := by
      apply Finset.disjoint_left.mpr
      intro j hj hbatch
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact fresh hbatch
      · exact Finset.disjoint_left.mp hdisjoint hj (Finset.mem_insert_of_mem hbatch)
    have hchildren : ∀ value : Value i, ∃ tree : CoordinateDecisionTree ι Value,
        Valid Good (insert i I) (Function.update x i value) tree (batch.card + d) := by
      intro value
      apply ih (insert i I) (Function.update x i value) hIB
      intro y hy
      have hbase : ∀ j ∈ I, y j = x j := by
        intro j hj
        have hji : j ≠ i := by intro h; subst j; exact hi hj
        have h := hy j (Finset.mem_insert_of_mem hj)
        simpa only [Function.update_of_ne hji] using h
      have hunion : insert i I ∪ batch = I ∪ insert i batch := by ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      simpa only [hunion] using continuation y hbase
    choose children hchildren using hchildren
    have hcard : (insert i batch).card + d = (batch.card + d) + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    rw [hcard]
    exact ⟨.split i children, .split hi hchildren⟩

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastShortGridEquiv
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def forecastShortGridEquiv (A : Type*) :
    (A → ℤ) ≃ (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) where
  toFun k a _ := k a
  invFun k a := k a ⟨∅, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv k := by
    funext a row
    exact congrArg (k a) (Subsingleton.elim _ _)

theorem forecastShortGrid_tsum {A : Type*}
    (f : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) → ℂ) :
    (∑' k : A → ℤ, f (fun a _ => k a)) = ∑' grid, f grid :=
  (forecastShortGridEquiv A).tsum_eq f

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineResidueCoordinateEquiv
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineResidueCoordinateEquiv {σ : Type*} (M q : ℕ) (a : σ → ℤ)
    (hcop : M.Coprime q) : (σ → ZMod q) ≃ (σ → ZMod q) :=
  Equiv.piCongrRight fun j =>
    (ZMod.unitOfCoprime M hcop).mulLeft.trans (Equiv.addLeft (a j : ZMod q))

theorem affineResidueCoordinateEquiv_apply {σ : Type*} (M q : ℕ) (a : σ → ℤ)
    (hcop : M.Coprime q) (x : σ → ZMod q) (j : σ) :
    affineResidueCoordinateEquiv M q a hcop x j = (a j : ZMod q) + (M : ZMod q) * x j := rfl

theorem affineResidueCoordinateEquiv_intCast {σ : Type*} (M q : ℕ) (a : σ → ℤ)
    (hcop : M.Coprime q) (z : σ → ℤ) :
    affineResidueCoordinateEquiv M q a hcop (fun j => (z j : ZMod q)) =
      (fun j => ((a j + (M : ℤ) * z j : ℤ) : ZMod q)) := by
  funext j
  simp only [affineResidueCoordinateEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateTreeRelabel
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v w

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v} {Other : ι → Type w}

def relabelAssignment (e : ∀ i, Value i ≃ Other i) (x : ∀ i, Value i) : ∀ i, Other i :=
  fun i => e i (x i)

theorem relabelAssignment_update (e : ∀ i, Value i ≃ Other i)
    (x : ∀ i, Value i) (i : ι) (v : Value i) :
    relabelAssignment e (Function.update x i v) =
      Function.update (relabelAssignment e x) i (e i v) := by
  funext j
  by_cases h : j = i
  · subst j; simp only [relabelAssignment, Function.update_self]
  · simp only [relabelAssignment, Function.update_of_ne h]

omit [DecidableEq ι] in
theorem relabelAssignment_inverse (e : ∀ i, Value i ≃ Other i) (x : ∀ i, Value i) :
    relabelAssignment (fun i => (e i).symm) (relabelAssignment e x) = x := by
  funext i
  exact (e i).symm_apply_apply (x i)

def relabel (e : ∀ i, Value i ≃ Other i) :
    CoordinateDecisionTree ι Value → CoordinateDecisionTree ι Other
  | .leaf => .leaf
  | .split i children => .split i (fun v => relabel e (children ((e i).symm v)))

theorem Valid.relabel {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (e : ∀ i, Value i ≃ Other i) :
    Valid (fun J y => Good J (relabelAssignment (fun i => (e i).symm) y))
      I (relabelAssignment e x) (tree.relabel e) d := by
  induction h with
  | leaf good =>
    exact .leaf (by simpa only [relabelAssignment_inverse] using good)
  | @split I x i children d fresh branches ih =>
    apply Valid.split fresh
    intro v
    simpa only [relabelAssignment_update, Equiv.apply_symm_apply] using ih ((e i).symm v)

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineIntervalNormalizedBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affineInterval_normalized_bounds
    {L H step : ℕ} {start : ℤ}
    (hL : 0 < L) (hH : 2 ≤ H) (hstep : 0 < step)
    (hinside : ∀ t : Fin H, 0 ≤ start + step * (t.val : ℤ) ∧
      start + step * (t.val : ℤ) < L) :
    0 ≤ (start : ℝ) / L ∧
      0 < (step : ℝ) * ((H - 1 : ℕ) : ℝ) / L ∧
      (start : ℝ) / L + (step : ℝ) * ((H - 1 : ℕ) : ℝ) / L < 1 ∧
      (step : ℝ) * ((H - 1 : ℕ) : ℝ) / L ≤ 1 := by
  have hHpos : 0 < H := by omega
  have hlast : H - 1 < H := Nat.sub_lt hHpos (by norm_num)
  have hstartZ : 0 ≤ start := by
    simpa only [Nat.cast_zero, mul_zero, add_zero] using (hinside ⟨0, hHpos⟩).1
  have hendZ := (hinside ⟨H - 1, hlast⟩).2
  have hstart : (0 : ℝ) ≤ start := by exact_mod_cast hstartZ
  have hend : (start : ℝ) + (step : ℝ) * ((H - 1 : ℕ) : ℝ) < L := by
    exact_mod_cast hendZ
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hstepreal : (0 : ℝ) < step := by exact_mod_cast hstep
  have hHreal : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < H - 1 by omega)
  have hlower := div_nonneg hstart hLreal.le
  have hwidth := div_pos (mul_pos hstepreal hHreal) hLreal
  have hsum : (start : ℝ) / L + (step : ℝ) * ((H - 1 : ℕ) : ℝ) / L < 1 := by
    rw [← add_div]
    exact (div_lt_one hLreal).mpr hend
  exact ⟨hlower, hwidth, hsum, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateTreeOutside
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

def outsideAssignment (K : Finset ι) (base : ∀ i, Value i)
    (x : ∀ i : {i // i ∉ K}, Value i.val) : ∀ i, Value i :=
  fun i => if h : i ∈ K then base i else x ⟨i, h⟩

theorem outsideAssignment_update (K : Finset ι) (base : ∀ i, Value i)
    (x : ∀ i : {i // i ∉ K}, Value i.val) (i : {i // i ∉ K}) (v : Value i.val) :
    outsideAssignment K base (Function.update x i v) =
      Function.update (outsideAssignment K base x) i.val v := by
  funext j
  by_cases h : j = i.val
  · subst j
    simp only [outsideAssignment, i.property, dite_false, Function.update_self]
  · by_cases hj : j ∈ K
    · simp only [outsideAssignment, hj, dite_true, Function.update_of_ne h]
    · have hji : (⟨j, hj⟩ : {i // i ∉ K}) ≠ i := fun heq => h (congrArg Subtype.val heq)
      simp only [outsideAssignment, hj, dite_false, Function.update_of_ne h, Function.update_of_ne hji]

def liftOutside (K : Finset ι) :
    CoordinateDecisionTree {i // i ∉ K} (fun i => Value i.val) → CoordinateDecisionTree ι Value
  | .leaf => .leaf
  | .split i children => .split i.val (fun v => liftOutside K (children v))

theorem Valid.liftOutside (K : Finset ι) (base : ∀ i, Value i)
    {Good : Finset {i // i ∉ K} → (∀ i : {i // i ∉ K}, Value i.val) → Prop}
    {Better : Finset ι → (∀ i, Value i) → Prop}
    (transfer : ∀ J y, Good J y → Better (K ∪ J.image Subtype.val) (outsideAssignment K base y))
    {I : Finset {i // i ∉ K}} {x : ∀ i : {i // i ∉ K}, Value i.val}
    {tree : CoordinateDecisionTree {i // i ∉ K} (fun i => Value i.val)} {d : ℕ}
    (h : Valid Good I x tree d) :
    Valid Better (K ∪ I.image Subtype.val) (outsideAssignment K base x) (tree.liftOutside K) d := by
  classical
  induction h with
  | leaf good => exact .leaf (transfer _ _ good)
  | @split I x i children d fresh branches ih =>
    have hfresh : i.val ∉ K ∪ I.image Subtype.val := by
      simp only [Finset.mem_union, Finset.mem_image]
      rintro (hK | ⟨j, hj, heq⟩)
      · exact i.property hK
      · exact fresh ((Subtype.ext heq : j = i) ▸ hj)
    apply Valid.split hfresh
    intro v
    have hsets : K ∪ (insert i I).image Subtype.val = insert i.val (K ∪ I.image Subtype.val) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert]
      aesop
    simpa only [hsets, outsideAssignment_update] using ih v

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FixedPathSlicedSourceErrorScalar
noncomputable section
namespace OAI

section

namespace Erdos3

def fixedPathSlicedSourceError (rP rG C K Kφ ε η ξ : ℝ) : ℝ :=
  rP + (2 * ((2 * C + 2 * K) * rP + K * ε) + 2 * η) +
    (1 + 4 * C + 3 * Kφ) * rG + Kφ * ξ

theorem fixedPathSlicedSourceError_eq (rP rG C K Kφ ε η ξ : ℝ) :
    fixedPathSlicedSourceError rP rG C K Kφ ε η ξ =
      (1 + 4 * C + 4 * K) * rP + (1 + 4 * C + 3 * Kφ) * rG +
        (2 * K) * ε + 2 * η + Kφ * ξ := by
  unfold fixedPathSlicedSourceError
  ring

theorem fixedPathSlicedSourceError_le_prefactor {P rP rG C K Kφ ε η ξ : ℝ}
    (hP : 0 ≤ P) (hC : C ≤ Real.exp P) (hK : K ≤ Real.exp P) (hφ : Kφ ≤ Real.exp P)
    (hrP : 0 ≤ rP) (hrG : 0 ≤ rG) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    fixedPathSlicedSourceError rP rG C K Kφ ε η ξ ≤
      Real.exp (P + 4) * (rP + rG + ε + η + ξ) := by
  have hone : (1 : ℝ) ≤ Real.exp P := Real.one_le_exp hP
  have hnine : (9 : ℝ) ≤ Real.exp 4 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    norm_num at h
    linarith
  have hbudget : 9 * Real.exp P ≤ Real.exp (P + 4) := by
    rw [Real.exp_add]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hnine (Real.exp_nonneg P)
  have hp : 1 + 4 * C + 4 * K ≤ Real.exp (P + 4) :=
    (show 1 + 4 * C + 4 * K ≤ 9 * Real.exp P by linarith).trans hbudget
  have hg : 1 + 4 * C + 3 * Kφ ≤ Real.exp (P + 4) :=
    (show 1 + 4 * C + 3 * Kφ ≤ 9 * Real.exp P by linarith).trans hbudget
  have he : 2 * K ≤ Real.exp (P + 4) :=
    (show 2 * K ≤ 9 * Real.exp P by linarith).trans hbudget
  have hh : (2 : ℝ) ≤ Real.exp (P + 4) :=
    (show (2 : ℝ) ≤ 9 * Real.exp P by linarith).trans hbudget
  have hx : Kφ ≤ Real.exp (P + 4) :=
    (show Kφ ≤ 9 * Real.exp P by linarith).trans hbudget
  rw [fixedPathSlicedSourceError_eq]
  calc
    _ ≤ Real.exp (P + 4) * rP + Real.exp (P + 4) * rG +
        Real.exp (P + 4) * ε + Real.exp (P + 4) * η + Real.exp (P + 4) * ξ :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hp hrP) (mul_le_mul_of_nonneg_right hg hrG))
        (mul_le_mul_of_nonneg_right he hε)) (mul_le_mul_of_nonneg_right hh hη))
        (mul_le_mul_of_nonneg_right hx hξ)
    _ = _ := by ring

theorem fixedPathSlicedSourceError_absorb_sharp {P E rP rG C K Kφ ε η ξ : ℝ}
    (hP : 0 ≤ P) (hC : C ≤ Real.exp P) (hK : K ≤ Real.exp P) (hφ : Kφ ≤ Real.exp P)
    (hrP : 0 ≤ rP) (hrG : 0 ≤ rG) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (hrPs : rP ≤ Real.exp (-(P + E + 7)))
    (hrGs : rG ≤ Real.exp (-(P + E + 7)))
    (hεs : ε ≤ Real.exp (-(P + E + 7)))
    (hηs : η ≤ Real.exp (-(P + E + 7)))
    (hξs : ξ ≤ Real.exp (-(P + E + 7))) :
    fixedPathSlicedSourceError rP rG C K Kφ ε η ξ ≤ Real.exp (-E) := by
  have hpre := fixedPathSlicedSourceError_le_prefactor hP hC hK hφ hrP hrG hε hη hξ
  have hsum : rP + rG + ε + η + ξ ≤ 5 * Real.exp (-(P + E + 7)) := by linarith
  have hfive : (5 : ℝ) ≤ Real.exp 3 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at h
    linarith
  calc
    _ ≤ Real.exp (P + 4) * (5 * Real.exp (-(P + E + 7))) :=
      hpre.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))
    _ = 5 * Real.exp (-(E + 3)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp 3 * Real.exp (-(E + 3)) :=
      mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem fixedPathSlicedSourceError_absorb {P E rP rG C K Kφ ε η ξ : ℝ}
    (hP : 0 ≤ P) (_hE : 0 ≤ E) (_hC0 : 0 ≤ C) (_hK0 : 0 ≤ K) (_hKφ0 : 0 ≤ Kφ)
    (hCP : C ≤ Real.exp P) (hKP : K ≤ Real.exp P) (hKφP : Kφ ≤ Real.exp P)
    (hrP : 0 ≤ rP) (hrG : 0 ≤ rG) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (hrPs : rP ≤ Real.exp (-(P + E + 12)))
    (hrGs : rG ≤ Real.exp (-(P + E + 12)))
    (hεs : ε ≤ Real.exp (-(P + E + 12)))
    (hηs : η ≤ Real.exp (-(P + E + 12)))
    (hξs : ξ ≤ Real.exp (-(P + E + 12))) :
    fixedPathSlicedSourceError rP rG C K Kφ ε η ξ ≤ Real.exp (-E) := by
  have hbudget : Real.exp (-(P + E + 12)) ≤ Real.exp (-(P + E + 7)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact fixedPathSlicedSourceError_absorb_sharp hP hCP hKP hKφP hrP hrG hε hη hξ
    (hrPs.trans hbudget) (hrGs.trans hbudget) (hεs.trans hbudget)
    (hηs.trans hbudget) (hξs.trans hbudget)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BoundedPrimeDepthBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def boundedPrimes (Q : ℕ) : Finset ℕ := (Finset.range (Q + 1)).filter Nat.Prime

abbrev BoundedPrime (Q : ℕ) := {p // p ∈ boundedPrimes Q}

def boundedPrime (Q : ℕ) (p : BoundedPrime Q) : ℕ := p.val

def boundedPrimeExponent (Q : ℕ) (p : BoundedPrime Q) : ℕ := Nat.log p.val Q

def boundedPrimePower (Q : ℕ) (p : BoundedPrime Q) : ℕ := p.val ^ boundedPrimeExponent Q p

theorem mem_boundedPrimes (Q p : ℕ) : p ∈ boundedPrimes Q ↔ p.Prime ∧ p ≤ Q := by
  simp only [boundedPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

theorem boundedPrime_prime (Q : ℕ) (p : BoundedPrime Q) : (boundedPrime Q p).Prime :=
  ((mem_boundedPrimes Q p.val).mp p.property).1

theorem boundedPrime_le (Q : ℕ) (p : BoundedPrime Q) : boundedPrime Q p ≤ Q :=
  ((mem_boundedPrimes Q p.val).mp p.property).2

theorem boundedPrime_injective (Q : ℕ) : Function.Injective (boundedPrime Q) := Subtype.val_injective

theorem boundedPrimeExponent_pos (Q : ℕ) (p : BoundedPrime Q) : 0 < boundedPrimeExponent Q p :=
  Nat.log_pos (boundedPrime_prime Q p).one_lt (boundedPrime_le Q p)

theorem boundedPrimePower_pos (Q : ℕ) (p : BoundedPrime Q) : 0 < boundedPrimePower Q p :=
  pow_pos (boundedPrime_prime Q p).pos _

instance boundedPrimePower_neZero (Q : ℕ) (p : BoundedPrime Q) : NeZero (boundedPrimePower Q p) :=
  ⟨(boundedPrimePower_pos Q p).ne'⟩

theorem boundedPrimePower_le (Q : ℕ) (p : BoundedPrime Q) : boundedPrimePower Q p ≤ Q := by
  have hQ : 0 < Q := (boundedPrime_prime Q p).pos.trans_le (boundedPrime_le Q p)
  exact Nat.pow_log_le_self p.val hQ.ne'

theorem boundedPrimePower_maximal (Q : ℕ) (p : BoundedPrime Q) :
    Q < p.val ^ (boundedPrimeExponent Q p + 1) :=
  Nat.lt_pow_succ_log_self (boundedPrime_prime Q p).one_lt Q

theorem boundedPrime_card_le (Q : ℕ) : Fintype.card (BoundedPrime Q) ≤ Q := by
  have hsub : boundedPrimes Q ⊆ (Finset.range (Q + 1)).erase 0 := by
    intro p hp
    have h := (mem_boundedPrimes Q p).mp hp
    exact Finset.mem_erase.mpr ⟨h.1.ne_zero, Finset.mem_range.mpr (by omega)⟩
  calc
    _ = (boundedPrimes Q).card := Fintype.card_coe _
    _ ≤ ((Finset.range (Q + 1)).erase 0).card := Finset.card_le_card hsub
    _ = Q := by simp

theorem boundedPrimePower_pairwise (Q : ℕ) :
    Pairwise (fun p r : BoundedPrime Q => (boundedPrimePower Q p).Coprime (boundedPrimePower Q r)) := by
  intro p r hpr
  apply Nat.Coprime.pow
  exact (Nat.coprime_primes (boundedPrime_prime Q p) (boundedPrime_prime Q r)).mpr
    (fun h => hpr (Subtype.ext h))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def boundedPrimeProduct (Q : ℕ) : ℕ := ∏ p : BoundedPrime Q, boundedPrimePower Q p

theorem boundedPrimeProduct_pos (Q : ℕ) : 0 < boundedPrimeProduct Q :=
  Finset.prod_pos (fun p _ => boundedPrimePower_pos Q p)

theorem boundedPrimeProduct_captures {Q m : ℕ} (hm : 0 < m) (hmQ : m ≤ Q) :
    m ∣ boundedPrimeProduct Q := by
  have hQ : Q ≠ 0 := (hm.trans_le hmQ).ne'
  have hsub : m.primeFactors ⊆ boundedPrimes Q := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact (mem_boundedPrimes Q p).mpr ⟨h.1, (Nat.le_of_dvd hm h.2.1).trans hmQ⟩
  have hpow (p : ℕ) (hp : p ∈ m.primeFactors) :
      p ^ m.factorization p ∣ p ^ Nat.log p Q := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    apply Nat.pow_dvd_pow
    apply (Nat.le_log_iff_pow_le hprime.one_lt hQ).mpr
    exact (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)).trans hmQ
  have hsmall : m ∣ ∏ p ∈ m.primeFactors, p ^ Nat.log p Q := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hm.ne']
    exact Finset.prod_dvd_prod_of_dvd _ _ hpow
  have hlarge := Finset.prod_dvd_prod_of_subset m.primeFactors (boundedPrimes Q)
    (fun p => p ^ Nat.log p Q) hsub
  have h := hsmall.trans hlarge
  have he : boundedPrimeProduct Q = ∏ p ∈ boundedPrimes Q, p ^ Nat.log p Q :=
    Finset.prod_coe_sort (boundedPrimes Q) (fun p => p ^ Nat.log p Q)
  rwa [he]

end Erdos3

end

section

namespace Erdos3

theorem natLog_ceil_exp_le_linear {p : ℕ} (hp : 2 ≤ p)
    {B : ℝ} (hB : 0 ≤ B) :
    (Nat.log p ⌈Real.exp B⌉₊ : ℝ) ≤ 2 * B + 2 := by
  let Q : ℕ := ⌈Real.exp B⌉₊
  let n : ℕ := Nat.log p Q
  have hQ : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos B)
  have hpowNat : 2 ^ n ≤ Q :=
    (Nat.pow_le_pow_left hp n).trans (Nat.pow_log_le_self p hQ.ne')
  have hpow : (2 : ℝ) ^ n ≤ Q := by exact_mod_cast hpowNat
  have hceil : (Q : ℝ) ≤ 2 * Real.exp B := by
    have hc := Nat.ceil_lt_add_one (Real.exp_pos B).le
    have he : 1 ≤ Real.exp B := Real.one_le_exp_iff.mpr hB
    dsimp [Q]
    linarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n)
    (hpow.trans hceil)
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (Real.exp_ne_zero B), Real.log_exp] at hlog
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hone : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp [n, Q] at hlog hn ⊢
  nlinarith

theorem prime_natLog_tested_depth_le {p : ℕ} (hp : p.Prime)
    {Ptest : ℝ} (hPtest : 0 ≤ Ptest) :
    (Nat.log p ⌈Real.exp (2 * Ptest)⌉₊ : ℝ) ≤ 4 * Ptest + 2 := by
  have h := natLog_ceil_exp_le_linear hp.two_le
    (B := 2 * Ptest) (mul_nonneg (by norm_num) hPtest)
  nlinarith

theorem exists_testedPrimeDepth {Ptest : ℝ} (hPtest : 0 ≤ Ptest) :
    ∃ depth : ℕ, (depth : ℝ) ≤ 4 * Ptest + 2 ∧
      ∀ p : ℕ, p.Prime → Nat.log p ⌈Real.exp (2 * Ptest)⌉₊ ≤ depth := by
  have hnonneg : 0 ≤ 4 * Ptest + 2 := by positivity
  refine ⟨⌊4 * Ptest + 2⌋₊, Nat.floor_le hnonneg, ?_⟩
  intro p hp
  exact Nat.le_floor (prime_natLog_tested_depth_le hp hPtest)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.IntegerPolynomialTorusPeriod
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem integerPolynomial_eval_zmod_eq {K : Type*} (P : MvPolynomial K ℤ)
    (q : ℕ) (x y : K → ℤ) (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q)) :
    ((eval x P : ℤ) : ZMod q) = ((eval y P : ℤ) : ZMod q) := by
  change (Int.castRingHom (ZMod q)) (eval x P) = (Int.castRingHom (ZMod q)) (eval y P)
  rw [MvPolynomial.map_eval, MvPolynomial.map_eval]
  exact congrArg (fun z => eval z (MvPolynomial.map (Int.castRingHom (ZMod q)) P)) (funext hxy)

theorem integerPolynomial_eval_sub_dvd {K : Type*} (P : MvPolynomial K ℤ)
    (q : ℕ) (x y : K → ℤ) (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q)) :
    (q : ℤ) ∣ eval x P - eval y P := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  rw [Int.cast_sub, integerPolynomial_eval_zmod_eq P q x y hxy, sub_self]

theorem addCircle_int_div_eq_of_dvd_sub (q : ℕ) (a b : ℤ)
    (h : (q : ℤ) ∣ a - b) :
    (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      (((b : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
  by_cases hq : q = 0
  · simp [hq]
  · let : NeZero q := ⟨hq⟩
    have hab : (a : ZMod q) = (b : ZMod q) := by
      apply sub_eq_zero.mp
      rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    simpa only [ZMod.toAddCircle_intCast] using congrArg ZMod.toAddCircle hab

theorem integerPolynomial_eval_addCircle_div_eq {K : Type*} (P : MvPolynomial K ℤ)
    (q : ℕ) (x y : K → ℤ) (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q)) :
    ((((eval x P : ℤ) : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      ((((eval y P : ℤ) : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) :=
  addCircle_int_div_eq_of_dvd_sub q _ _ (integerPolynomial_eval_sub_dvd P q x y hxy)

theorem integerPolynomial_eval_addCircle_div_eq_of_cover {K : Type*}
    (P : MvPolynomial K ℤ) (q d : ℕ) (hd : d ∣ q)
    (x y : K → ℤ) (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q)) :
    ((((eval x P : ℤ) : ℝ) / d : ℝ) : AddCircle (1 : ℝ)) =
      ((((eval y P : ℤ) : ℝ) / d : ℝ) : AddCircle (1 : ℝ)) := by
  apply addCircle_int_div_eq_of_dvd_sub
  exact (Int.natCast_dvd_natCast.mpr hd).trans (integerPolynomial_eval_sub_dvd P q x y hxy)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.L1SamplingSurrogate
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

theorem l1_sampling_via_uniform_surrogate
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Y → X) (f ideal g : X → ℂ)
    (hf : Integrable f μ) (hi : Integrable ideal μ) (hg : Integrable g μ)
    (hfs : Integrable (fun y => f (s y)) ν)
    (his : Integrable (fun y => ideal (s y)) ν)
    (hgs : Integrable (fun y => g (s y)) ν)
    {E δ ε : ℝ} (happrox : ∀ x, ‖ideal x - g x‖ ≤ δ)
    (hmass : (∫ x, ‖f x - ideal x‖ ∂μ) ≤ E)
    (hsample : (∫ y, ‖f (s y) - g (s y)‖ ∂ν) ≤
      (∫ x, ‖f x - g x‖ ∂μ) + ε) :
    (∫ y, ‖f (s y) - ideal (s y)‖ ∂ν) ≤ E + 2 * δ + ε := by
  have hhaar : (∫ x, ‖f x - g x‖ ∂μ) ≤ E + δ := by
    calc
      _ ≤ ∫ x, ‖f x - ideal x‖ + δ ∂μ :=
        integral_mono (hf.sub hg).norm ((hf.sub hi).norm.add (integrable_const δ))
          (fun x => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add le_rfl (happrox x)))
      _ = (∫ x, ‖f x - ideal x‖ ∂μ) + δ := by
        simpa [Pi.sub_apply] using
          (integral_add (hf.sub hi).norm (integrable_const δ))
      _ ≤ E + δ := add_le_add hmass le_rfl
  calc
    _ ≤ ∫ y, ‖f (s y) - g (s y)‖ + δ ∂ν :=
      integral_mono (hfs.sub his).norm ((hfs.sub hgs).norm.add (integrable_const δ))
        (fun y => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add le_rfl (by simpa only [norm_sub_rev] using happrox (s y))))
    _ = (∫ y, ‖f (s y) - g (s y)‖ ∂ν) + δ := by
      simpa [Pi.sub_apply] using
        (integral_add (hfs.sub hgs).norm (integrable_const δ))
    _ ≤ ((E + δ) + ε) + δ :=
      add_le_add (hsample.trans (add_le_add hhaar le_rfl)) le_rfl
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReferenceMeanBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem reference_mean_error_budget {lam τ ε δ η : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hδ : δ ≤ τ / 8)
    (hε : ε ≤ lam * τ / 8) (hη : η ≤ τ / 8) (hηlam : η ≤ lam * τ / 8) :
    ε + 2 * lam * δ + (1 + lam) * η ≤ lam * τ ∧ δ + η ≤ τ := by
  have hld := mul_le_mul_of_nonneg_left hδ hlam
  have hle := mul_le_mul_of_nonneg_left hη hlam
  have hlt := mul_nonneg hlam hτ
  constructor <;> nlinarith

theorem reference_mean_comparison {H G v lam ε δ η : ℝ}
    (hlam : 0 ≤ lam) (hG : |G - v| ≤ δ + η)
    (hH : H ≤ lam * v + ε + lam * δ + η) :
    H ≤ lam * G + (ε + 2 * lam * δ + (1 + lam) * η) ∧ v - (δ + η) ≤ G := by
  have hlow := (abs_le.mp hG).1
  have hmul := mul_le_mul_of_nonneg_left hlow hlam
  constructor <;> nlinarith

theorem reference_mean_comparison_of_budget {H G v lam τ ε δ η : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hδ : δ ≤ τ / 8)
    (hε : ε ≤ lam * τ / 8) (hη : η ≤ τ / 8) (hηlam : η ≤ lam * τ / 8)
    (hG : |G - v| ≤ δ + η) (hH : H ≤ lam * v + ε + lam * δ + η) :
    H ≤ lam * G + lam * τ ∧ v - τ ≤ G := by
  obtain ⟨hupper, hlower⟩ := reference_mean_comparison hlam hG hH
  obtain ⟨he, hd⟩ := reference_mean_error_budget hlam hτ hδ hε hη hηlam
  constructor <;> linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RetainedShellComparison
noncomputable section
namespace OAI

section

namespace Erdos3

theorem retained_pairing_from_mean_comparison {PH PG m h g v τ lam ε δ : ℝ}
    (hm : 0 ≤ m) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hPH : |PH - m * h| ≤ δ * m * lam * (v + τ))
    (hPG : |PG - m * g| ≤ δ * m * (v + τ))
    (hh : h ≤ lam * g + lam * τ) (hg : v - τ ≤ g)
    (hsmall : δ * (2 + ε) ≤ ε) :
    PH - (1 + ε) * lam * PG ≤ m * lam * (1 + 2 * ε) * τ := by
  have hu := (abs_le.mp hPH).2
  have hl := (abs_le.mp hPG).1
  have hp := mul_le_mul_of_nonneg_left hl (mul_nonneg (by linarith : 0 ≤ 1 + ε) hlam)
  have hmh := mul_le_mul_of_nonneg_left hh hm
  have hc : PH - (1 + ε) * lam * PG ≤
      m * lam * (τ - ε * g + δ * (2 + ε) * (v + τ)) := by
    nlinarith
  have hi : τ - ε * g + δ * (2 + ε) * (v + τ) ≤ (1 + 2 * ε) * τ := by
    nlinarith [mul_le_mul_of_nonneg_left hg hε,
      mul_le_mul_of_nonneg_right hsmall (add_nonneg hv hτ)]
  exact hc.trans ((mul_le_mul_of_nonneg_left hi (mul_nonneg hm hlam)).trans_eq (by ring))

end Erdos3

end

section

namespace Erdos3

theorem retained_pairing_upper_with_shell {PH PG m h g v τ lam ε δ EH EG : ℝ}
    (hm : 0 ≤ m) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hPH : PH ≤ m * h + δ * m * lam * (v + τ) + EH)
    (hPG : m * g - δ * m * (v + τ) - EG ≤ PG)
    (hh : h ≤ lam * g + lam * τ) (hg : v - τ ≤ g) (hsmall : δ * (2 + ε) ≤ ε) :
    PH - (1 + ε) * lam * PG ≤ m * lam * (1 + 2 * ε) * τ + EH + (1 + ε) * lam * EG := by
  have hp := mul_le_mul_of_nonneg_left hPG (mul_nonneg (by linarith : 0 ≤ 1 + ε) hlam)
  have hmh := mul_le_mul_of_nonneg_left hh hm
  have hc : PH - (1 + ε) * lam * PG ≤
      m * lam * (τ - ε * g + δ * (2 + ε) * (v + τ)) + EH + (1 + ε) * lam * EG := by
    nlinarith
  have hi : τ - ε * g + δ * (2 + ε) * (v + τ) ≤ (1 + 2 * ε) * τ := by
    nlinarith [mul_le_mul_of_nonneg_left hg hε,
      mul_le_mul_of_nonneg_right hsmall (add_nonneg hv hτ)]
  have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg hm hlam)
  nlinarith

theorem retained_pairing_abs_with_shell {PH PG m h g v τ lam ε δ EH EG : ℝ}
    (hm : 0 ≤ m) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hPH : |PH - m * h| ≤ EH + δ * m * lam * (v + τ))
    (hPG : |PG - m * g| ≤ EG + δ * m * (v + τ))
    (hh : h ≤ lam * g + lam * τ) (hg : v - τ ≤ g) (hsmall : δ * (2 + ε) ≤ ε) :
    PH - (1 + ε) * lam * PG ≤ m * lam * (1 + 2 * ε) * τ + EH + (1 + ε) * lam * EG := by
  apply retained_pairing_upper_with_shell hm hlam hv hτ hε _ _ hh hg hsmall
  · linarith [(abs_le.mp hPH).2]
  · linarith [(abs_le.mp hPG).1]

theorem retained_atom_from_normalized_errors {PH PG a m h g v τ lam ε δ EH EG UH UG : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hPH : |PH - (a * m) * h| ≤ EH + a * m * (4 * lam * (v + τ)) * UH)
    (hPG : |PG - (a * m) * g| ≤ EG + a * m * (2 * (v + τ)) * UG)
    (hUH : 4 * UH ≤ δ) (hUG : 2 * UG ≤ δ)
    (hh : h ≤ lam * g + lam * τ) (hg : v - τ ≤ g) (hsmall : δ * (2 + ε) ≤ ε) :
    PH - (1 + ε) * lam * PG ≤ (a * m) * lam * (1 + 2 * ε) * τ + EH + (1 + ε) * lam * EG := by
  apply retained_pairing_abs_with_shell (mul_nonneg ha hm) hlam hv hτ hε _ _ hh hg hsmall
  · have hmul := mul_le_mul_of_nonneg_left hUH
      (mul_nonneg (mul_nonneg (mul_nonneg ha hm) hlam) (add_nonneg hv hτ))
    exact hPH.trans (by nlinarith)
  · have hmul := mul_le_mul_of_nonneg_left hUG
      (mul_nonneg (mul_nonneg ha hm) (add_nonneg hv hτ))
    exact hPG.trans (by nlinarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedListError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem list_weighted_error_sum {α : Type*} (xs : List α) (P m e : α → ℝ) (C : ℝ)
    (h : ∀ x ∈ xs, P x ≤ C * m x + e x) :
    (xs.map P).sum ≤ C * (xs.map m).sum + (xs.map e).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    nlinarith

theorem list_weighted_error_sum_le {α : Type*} (xs : List α) (P m e : α → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hm : (xs.map m).sum ≤ 1) (h : ∀ x ∈ xs, P x ≤ C * m x + e x) :
    (xs.map P).sum ≤ C + (xs.map e).sum := by
  have hs := list_weighted_error_sum xs P m e C h
  have hc := mul_le_mul_of_nonneg_left hm hC
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalSlicedSourcePositivity
noncomputable section
namespace OAI

section

namespace Erdos3

theorem slicedSource_transfer_gain {gain ε Z projected fine coarse model : ℝ}
    (hgain : 0 < gain) (hε : ε ≤ gain / 32) (hZ : 1 / 2 ≤ Z)
    (hprojected : gain / 2 - ε ≤ projected)
    (hfine : Z * (projected - ε) ≤ fine)
    (hcoarse : fine - ε ≤ coarse) (hmodel : coarse - ε ≤ model) :
    gain / 8 ≤ model := by
  have hnonneg : 0 ≤ projected - ε := by linarith only [hgain, hε, hprojected]
  have hhalf := (mul_le_mul_of_nonneg_right hZ hnonneg).trans hfine
  linarith only [hgain, hε, hprojected, hhalf, hcoarse, hmodel]

theorem slicedSource_transfer_exp {p E Z projected fine coarse model : ℝ}
    (hE : p + 32 ≤ E) (hZ : 1 / 2 ≤ Z)
    (hprojected : Real.exp (-p) / 2 - Real.exp (-E) ≤ projected)
    (hfine : Z * (projected - Real.exp (-E)) ≤ fine)
    (hcoarse : fine - Real.exp (-E) ≤ coarse)
    (hmodel : coarse - Real.exp (-E) ≤ model) :
    Real.exp (-(p + 8)) ≤ model := by
  have heps : Real.exp (-E) ≤ Real.exp (-p) / 32 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    calc
      _ ≤ Real.exp (-E) * Real.exp 32 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (32 : ℝ)] : (32 : ℝ) ≤ Real.exp 32) (Real.exp_pos _).le
      _ = Real.exp (-E + 32) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hE])
  have hsource := slicedSource_transfer_gain (Real.exp_pos (-p)) heps hZ hprojected hfine hcoarse hmodel
  apply le_trans _ hsource
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  calc
    _ ≤ Real.exp (-(p + 8)) * Real.exp 8 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8) (Real.exp_pos _).le
    _ = Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring

theorem slicedSource_transfer_combined_exp {p E Z model : ℝ}
    (hE : p + 32 ≤ E) (hZ : 1 / 2 ≤ Z)
    (hsource : Z * (Real.exp (-p) / 2 - Real.exp (-E) - Real.exp (-E)) -
      Real.exp (-E) - Real.exp (-E) ≤ model) :
    Real.exp (-(p + 8)) ≤ model := by
  exact slicedSource_transfer_exp hE hZ le_rfl le_rfl le_rfl hsource

theorem slicedSource_selected_gain_exp {p δ Cmodel Cspatial M S : ℝ}
    (hδ : Real.exp (-(p + 8)) ≤ δ) (hCmodel : 0 < Cmodel) (hCspatial : 0 < Cspatial)
    (hmodel : Cmodel ≤ Real.exp M) (hspatial : Cspatial ≤ Real.exp S) :
    Real.exp (-(p + 8 + M + S)) ≤ δ / (Cmodel * Cspatial) := by
  apply (le_div_iff₀ (mul_pos hCmodel hCspatial)).mpr
  calc
    _ ≤ Real.exp (-(p + 8 + M + S)) * (Real.exp M * Real.exp S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hmodel hspatial hCspatial.le (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = Real.exp (-(p + 8)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ δ := hδ

end Erdos3

end

section

namespace Erdos3

theorem canonicalSlicedSource_transfer_exp
    {p gain Z Pproj target Ecoarse lossTarget model : ℝ}
    (hgain : Real.exp (-p) / 2 ≤ gain) (hZ : 1 / 2 ≤ Z)
    (hPproj : p + 32 ≤ Pproj) (htarget : p + 32 ≤ target)
    (hEcoarse : p + 32 ≤ Ecoarse) (hlossTarget : p + 32 ≤ lossTarget)
    (hsource : Z * (gain - Real.exp (-Pproj) - Real.exp (-target)) -
      Real.exp (-Ecoarse) - Real.exp (-lossTarget) ≤ model) :
    Real.exp (-(p + 8)) ≤ model := by
  have hZnonneg : 0 ≤ Z := le_trans (by norm_num) hZ
  have hproj : Real.exp (-Pproj) ≤ Real.exp (-(p + 32)) :=
    Real.exp_le_exp.mpr (neg_le_neg hPproj)
  have ht : Real.exp (-target) ≤ Real.exp (-(p + 32)) :=
    Real.exp_le_exp.mpr (neg_le_neg htarget)
  have hc : Real.exp (-Ecoarse) ≤ Real.exp (-(p + 32)) :=
    Real.exp_le_exp.mpr (neg_le_neg hEcoarse)
  have hl : Real.exp (-lossTarget) ≤ Real.exp (-(p + 32)) :=
    Real.exp_le_exp.mpr (neg_le_neg hlossTarget)
  apply slicedSource_transfer_combined_exp (E := p + 32) le_rfl hZ
  exact (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hgain hproj) ht) hZnonneg)
    hc) hl).trans hsource

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityNormalizationScales
noncomputable section
namespace OAI

section

namespace Erdos3

theorem log_two_add_le_of_le_exp {x P : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P)
    (hbound : x ≤ Real.exp P) : Real.log (2 + x) ≤ P + 2 := by
  have he : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hh : 2 + x ≤ Real.exp (P + 2) := by
    rw [Real.exp_add]
    calc
      2 + x ≤ 3 * Real.exp P := by linarith
      _ ≤ Real.exp P * Real.exp 2 := by nlinarith [Real.exp_pos P]
  exact (Real.log_le_log (by positivity) hh).trans_eq (Real.log_exp _)

theorem baseline_scale_inv_le {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ) :
    (2 * (v + τ))⁻¹ ≤ τ⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le hτ (by linarith : τ ≤ 2 * (v + τ))

theorem weighted_scale_inv_le {v τ level : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ) (hl : 0 < level) :
    (4 * level * (v + τ))⁻¹ ≤ level⁻¹ * τ⁻¹ := by
  have h := one_div_le_one_div_of_le (mul_pos hl hτ)
    (show level * τ ≤ 4 * level * (v + τ) by nlinarith)
  simpa only [one_div, mul_inv_rev, mul_comm] using h

theorem site_normalization_caps {v τ level L T : ℝ}
    (hv : 0 ≤ v) (hτ : 0 < τ) (hl : 0 < level) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hlevel : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T) :
    0 < 2 * (v + τ) ∧ 0 < 4 * level * (v + τ) ∧
    (2 * (v + τ))⁻¹ ≤ Real.exp (L + T) ∧
    (4 * level * (v + τ))⁻¹ ≤ Real.exp (L + T) ∧
    Real.log (2 + Real.exp (L + T)) ≤ L + T + 2 := by
  have hlinv : level⁻¹ ≤ Real.exp L := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (-L)) hlevel
    simpa only [one_div, Real.exp_neg, inv_inv] using hh
  have hbase : (2 * (v + τ))⁻¹ ≤ Real.exp (L + T) :=
    (baseline_scale_inv_le hv hτ).trans (hτinv.trans (Real.exp_le_exp.mpr (by linarith)))
  have hweighted : (4 * level * (v + τ))⁻¹ ≤ Real.exp (L + T) := by
    rw [Real.exp_add]
    exact (weighted_scale_inv_le hv hτ hl).trans
      (mul_le_mul hlinv hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos L).le)
  exact ⟨by positivity, by positivity, hbase, hweighted,
    log_two_add_le_of_le_exp (Real.exp_pos _).le (add_nonneg hL hT) le_rfl⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedUniformDegreeTolerance
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def preparedUniformDegreeTolerance (t : ι → ℝ) (Qσ : ℝ) : ℝ :=
  min (∏ i, t i) (Real.exp (-Qσ))

noncomputable def preparedUniformDegreeScaleLog (pRadius : ℝ) (Ptail : ι → ℝ)
    (Qσ : ℝ) : ℝ :=
  pRadius + ∑ i, Ptail i + Qσ

theorem preparedUniformDegreeTolerance_bounds (t Ptail : ι → ℝ)
    {pRadius Qσ : ℝ} (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hPtail : ∀ i, 0 ≤ Ptail i) (hinv : ∀ i, (t i)⁻¹ ≤ Real.exp (Ptail i))
    (hQσ : 0 ≤ Qσ) (hpRadius : 0 ≤ pRadius) :
    let σ := preparedUniformDegreeTolerance t Qσ
    let Pscale := preparedUniformDegreeScaleLog pRadius Ptail Qσ
    0 < σ ∧ σ ≤ 1 ∧ (∀ i, σ ≤ t i) ∧ σ ≤ Real.exp (-Qσ) ∧
      σ⁻¹ ≤ Real.exp Pscale ∧ 0 ≤ Pscale ∧ (∀ i, Ptail i ≤ Pscale) := by
  classical
  dsimp only
  have hprod : 0 < ∏ i, t i := Finset.prod_pos (fun i _ => ht i)
  have hprod1 : ∏ i, t i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (ht i).le) (fun i _ => ht1 i)
  have hprodi (i : ι) : ∏ j, t j ≤ t i := by
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
        (fun j _ => (ht j).le) (fun j _ _ => ht1 j))
  have hsum : 0 ≤ ∑ i, Ptail i := Finset.sum_nonneg (fun i _ => hPtail i)
  have hsumScale : (∑ i, Ptail i) ≤ preparedUniformDegreeScaleLog pRadius Ptail Qσ := by
    unfold preparedUniformDegreeScaleLog
    linarith only [hpRadius, hQσ]
  have hQScale : Qσ ≤ preparedUniformDegreeScaleLog pRadius Ptail Qσ := by
    unfold preparedUniformDegreeScaleLog
    linarith only [hpRadius, hsum]
  have hprodInv : (∏ i, t i)⁻¹ ≤ Real.exp (∑ i, Ptail i) := by
    rw [← Finset.prod_inv_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (ht i).le) (fun i _ => hinv i)
  refine ⟨lt_min hprod (Real.exp_pos _), (min_le_left _ _).trans hprod1,
    fun i => (min_le_left _ _).trans (hprodi i), min_le_right _ _, ?_,
    hsum.trans hsumScale, ?_⟩
  · unfold preparedUniformDegreeTolerance
    rcases le_total (∏ i, t i) (Real.exp (-Qσ)) with h | h
    · rw [min_eq_left h]
      exact hprodInv.trans (Real.exp_le_exp.mpr hsumScale)
    · rw [min_eq_right h, ← Real.exp_neg, neg_neg]
      exact Real.exp_le_exp.mpr hQScale
  · intro i
    exact (Finset.single_le_sum (fun j _ => hPtail j) (Finset.mem_univ i)).trans hsumScale

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastResidualExponentialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem forecastResidualExponentialBudget
    {Bbranch gainLog E u gain : ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ Real.exp Bbranch)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hu : Bbranch + gainLog + E + 6 ≤ u) :
    (n : ℝ) * Real.exp (-u) / Real.exp (-E) ≤ gain / 32 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h32 : (32 : ℝ) ≤ Real.exp 6 := by
    calc
      32 ≤ (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) htwo 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    (n : ℝ) * Real.exp (-u) / Real.exp (-E) = (n : ℝ) * Real.exp (E - u) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    _ ≤ Real.exp Bbranch * Real.exp (E - u) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
    _ = Real.exp (Bbranch + E - u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-gainLog - 6) := Real.exp_le_exp.mpr (by linarith only [hu])
    _ = Real.exp (-gainLog) / Real.exp 6 := Real.exp_sub _ _
    _ ≤ Real.exp (-gainLog) / 32 :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) h32
    _ ≤ gain / 32 := div_le_div_of_nonneg_right hgain (by norm_num)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeMeasurableRepresentative
noncomputable section
namespace OAI

section

open MeasureTheory Module

namespace Erdos3

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem exists_measurable_representative_zspan (b : Basis I ℝ E) :
    ∃ r : E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup → E,
      Measurable r ∧ ∀ x,
        QuotientAddGroup.mk' (Submodule.span ℤ (Set.range b)).toAddSubgroup (r x) = x := by
  let e : E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup ≃
      ZSpan.fundamentalDomain b := ZSpan.quotientEquiv b
  have hsymm (x : ZSpan.fundamentalDomain b) :
      e.symm x = QuotientAddGroup.mk' (Submodule.span ℤ (Set.range b)).toAddSubgroup (x : E) := by
    exact ZSpan.quotientEquiv.symm_apply b x
  have hcont : Continuous (fun x : E =>
      (QuotientAddGroup.mk' (Submodule.span ℤ (Set.range b)).toAddSubgroup) x) :=
    QuotientAddGroup.continuous_mk
  have hinj : Set.InjOn
      (QuotientAddGroup.mk' (Submodule.span ℤ (Set.range b)).toAddSubgroup)
      (ZSpan.fundamentalDomain b) := by
    intro x hx y hy hxy
    have he : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := by
      simpa only [hsymm] using hxy
    exact congrArg Subtype.val (e.symm.injective he)
  have hfun : (e.symm : ZSpan.fundamentalDomain b → _) =
      (ZSpan.fundamentalDomain b).domRestrict
        (QuotientAddGroup.mk' (Submodule.span ℤ (Set.range b)).toAddSubgroup) :=
    funext hsymm
  have hem : MeasurableEmbedding (e.symm : ZSpan.fundamentalDomain b → _) := by
    rw [hfun]
    exact hcont.continuousOn.measurableEmbedding (ZSpan.fundamentalDomain_measurableSet b) hinj
  have he : Measurable e := hem.measurable_comp_iff.mp (by simpa using measurable_id)
  refine ⟨fun x => (e x : E), measurable_subtype_coe.comp he, ?_⟩
  intro x
  simpa only [hsymm] using e.symm_apply_apply x

theorem lattice_exists_measurable_representative (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis I ℤ Λ) :
    ∃ r : E ⧸ Λ.toAddSubgroup → E,
      Measurable r ∧ ∀ x, QuotientAddGroup.mk' Λ.toAddSubgroup (r x) = x := by
  have hspan : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ Λ : I → E)) = Λ :=
    b.ofZLatticeBasis_span ℝ Λ
  rw [← hspan]
  exact exists_measurable_representative_zspan (b.ofZLatticeBasis ℝ Λ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.InjectiveSmallPrimeProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem card_filter_le_cutoff_of_injective
    {L : Type*} [Fintype L] (p : L → ℕ) (hp : Function.Injective p)
    (cutoff : ℕ) :
    (Finset.univ.filter (fun l => p l ≤ cutoff)).card ≤ cutoff + 1 := by
  classical
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun l => p l ≤ cutoff))
    (t := Finset.range (cutoff + 1)) p
    (fun l hl => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hl).2))
    (fun _ _ _ _ heq => hp heq)
  simpa only [Finset.card_range] using hcard

theorem prod_filter_le_cutoff_pow_of_injective
    {L : Type*} [Fintype L] (p : L → ℕ) (hp : Function.Injective p)
    (cutoff : ℕ) :
    (∏ l ∈ Finset.univ.filter (fun l => p l ≤ cutoff), p l) ≤
      (cutoff + 1) ^ (cutoff + 1) := by
  classical
  calc
    _ ≤ (cutoff + 1) ^ (Finset.univ.filter (fun l => p l ≤ cutoff)).card :=
      Finset.prod_le_pow_card _ p (cutoff + 1)
        (fun l hl => (Finset.mem_filter.mp hl).2.trans (Nat.le_succ cutoff))
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos cutoff)
      (card_filter_le_cutoff_of_injective p hp cutoff)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastJacobianBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

theorem forecastJacobian_exp_error (κ : ℝ≥0) {Pκ E : ℝ}
    (hκ : (κ : ℝ) ≤ Real.exp Pκ) :
    (κ : ℝ) * Real.exp (-(E + Pκ)) ≤ Real.exp (-E) := by
  calc
    (κ : ℝ) * Real.exp (-(E + Pκ)) ≤
        Real.exp Pκ * Real.exp (-(E + Pκ)) :=
      mul_le_mul_of_nonneg_right hκ (Real.exp_nonneg _)
    _ = Real.exp (-E) := by
      rw [← Real.exp_add, neg_add, add_left_comm, add_neg_cancel, add_zero]

theorem forecastJacobian_exp_mass (κ : ℝ≥0) {Pκ M mass : ℝ}
    (hκ : (κ : ℝ) ≤ Real.exp Pκ) (hmass : mass ≤ Real.exp M) :
    (κ : ℝ) * mass ≤ Real.exp (Pκ + M) := by
  calc
    (κ : ℝ) * mass ≤ (κ : ℝ) * Real.exp M :=
      mul_le_mul_of_nonneg_left hmass κ.coe_nonneg
    _ ≤ Real.exp Pκ * Real.exp M :=
      mul_le_mul_of_nonneg_right hκ (Real.exp_nonneg _)
    _ = Real.exp (Pκ + M) := (Real.exp_add Pκ M).symm

theorem forecastJacobian_complex_norm (κ : ℝ≥0) :
    ‖((κ : ℝ) : ℂ)‖ = (κ : ℝ) := by
  rw [Complex.norm_real, Real.norm_of_nonneg κ.coe_nonneg]

end Erdos3.VectorPolynomial

namespace Erdos3

theorem forecastJacobian_error_exp_bound {κ Pκ E : ℝ}
    (hκbound : κ ≤ Real.exp Pκ) :
    κ * Real.exp (-(E + Pκ)) ≤ Real.exp (-E) := by
  calc
    κ * Real.exp (-(E + Pκ)) ≤ Real.exp Pκ * Real.exp (-(E + Pκ)) :=
      mul_le_mul_of_nonneg_right hκbound (Real.exp_nonneg _)
    _ = Real.exp (-E) := by
      rw [← Real.exp_add, neg_add, add_left_comm, add_neg_cancel, add_zero]

theorem forecastJacobian_mass_exp_bound {κ Pκ M mass : ℝ}
    (hκ : 0 ≤ κ) (hκbound : κ ≤ Real.exp Pκ) (hmass : mass ≤ Real.exp M) :
    κ * mass ≤ Real.exp (Pκ + M) := by
  calc
    κ * mass ≤ κ * Real.exp M := mul_le_mul_of_nonneg_left hmass hκ
    _ ≤ Real.exp Pκ * Real.exp M :=
      mul_le_mul_of_nonneg_right hκbound (Real.exp_nonneg _)
    _ = Real.exp (Pκ + M) := (Real.exp_add Pκ M).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateTreeCardBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem Valid.with_card_budget {Good : Finset ι → (∀ i, Value i) → Prop}
    {I : Finset ι} {x : ∀ i, Value i} {tree : CoordinateDecisionTree ι Value} {d : ℕ}
    (h : Valid Good I x tree d) (B : ℕ) (hB : I.card + d ≤ B) :
    Valid (fun J y => Good J y ∧ J.card ≤ B) I x tree d := by
  induction h with
  | leaf good => exact .leaf ⟨good, by omega⟩
  | @split I x i children d fresh branches ih =>
    apply Valid.split fresh
    intro value
    apply ih value
    rw [Finset.card_insert_of_notMem fresh]
    omega

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedRoundedRank
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def preparedRoundedRank (p : ℝ) (e : ℕ) : ℕ :=
  ⌈Real.exp ((p + 2)^e)⌉₊

theorem preparedRoundedRank_exp_le (p : ℝ) (e : ℕ) :
    Real.exp ((p + 2)^e) ≤ (preparedRoundedRank p e : ℝ) :=
  Nat.le_ceil _

theorem preparedRoundedRank_one_le (p : ℝ) (e : ℕ) :
    1 ≤ preparedRoundedRank p e := by
  have hpos := (Real.exp_pos ((p + 2)^e)).trans_le (preparedRoundedRank_exp_le p e)
  have : 0 < preparedRoundedRank p e := by exact_mod_cast hpos
  omega

theorem preparedRoundedRank_le_exp {p : ℝ} (hp : 2 ≤ p) (e : ℕ) :
    (preparedRoundedRank p e : ℝ) ≤ Real.exp ((p + 2)^(e + 1)) := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hu : 1 ≤ (p + 2)^e := one_le_pow₀ hbase
  have hexp : 1 ≤ Real.exp ((p + 2)^e) := Real.one_le_exp_iff.mpr (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnext : (p + 2)^e + 1 ≤ (p + 2)^(e + 1) := by
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ Real.exp ((p + 2)^e) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg ((p + 2)^e))).le
    _ ≤ Real.exp ((p + 2)^e) * 2 := by linarith
    _ ≤ Real.exp ((p + 2)^e) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
    _ = Real.exp ((p + 2)^e + 1) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hnext

theorem preparedRoundedRank_exp_requirement {p required : ℝ} {e : ℕ}
    (hrequired : required ≤ (p + 2)^e) :
    Real.exp required ≤ (preparedRoundedRank p e : ℝ) :=
  (Real.exp_le_exp.mpr hrequired).trans (preparedRoundedRank_exp_le p e)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseProductCardDeficit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem denseProductDeficit_le_sum {I : Type*} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ S, f i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, (1 - f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfi := hf i (Finset.mem_insert_self i S)
    have hfS : ∀ j ∈ S, f j ∈ Set.Icc (0 : ℝ) 1 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod : ∏ j ∈ S, f j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => (hfS j hj).1) (fun j hj => (hfS j hj).2)
    have hih := ih hfS
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hfi.2) (sub_nonneg.mpr hprod)]

theorem denseProductCardDeficit_le_sum {I : Type*} [Fintype I]
    (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ a i) :
    1 - (∏ i, (b i : ℝ)) / (∏ i, (a i : ℝ)) ≤
      ∑ i, ((a i - b i : ℕ) : ℝ) / (a i : ℝ) := by
  have hpos (i : I) : (0 : ℝ) < a i := by exact_mod_cast ha i
  have hle (i : I) : (b i : ℝ) ≤ a i := by exact_mod_cast hb i
  have hfrac (i : I) : (b i : ℝ) / a i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (hpos i).le, (div_le_one (hpos i)).mpr (hle i)⟩
  have h := denseProductDeficit_le_sum Finset.univ (fun i => (b i : ℝ) / a i)
    (fun i _ => hfrac i)
  rw [Finset.prod_div_distrib] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sub (hb i), sub_div, div_self (ne_of_gt (hpos i))]

theorem denseProductCardDeficit_le_card_mul {I : Type*} [Fintype I]
    (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ a i)
    (η : ℝ) (hdeficit : ∀ i, ((a i - b i : ℕ) : ℝ) / (a i : ℝ) ≤ η) :
    1 - (∏ i, (b i : ℝ)) / (∏ i, (a i : ℝ)) ≤ (Fintype.card I : ℝ) * η := by
  calc
    _ ≤ ∑ i, ((a i - b i : ℕ) : ℝ) / (a i : ℝ) :=
      denseProductCardDeficit_le_sum a b ha hb
    _ ≤ ∑ _i : I, η := Finset.sum_le_sum (fun i _ => hdeficit i)
    _ = _ := by simp

theorem denseProductNatCardDeficit_le_card_mul {I : Type*} [Fintype I]
    (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ a i)
    (η : ℝ) (hdeficit : ∀ i, ((a i - b i : ℕ) : ℝ) / (a i : ℝ) ≤ η) :
    1 - ((∏ i, b i : ℕ) : ℝ) / ((∏ i, a i : ℕ) : ℝ) ≤
      (Fintype.card I : ℝ) * η := by
  simpa only [Nat.cast_prod] using denseProductCardDeficit_le_card_mul a b ha hb η hdeficit

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.DenseResidueMeshExponentialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def denseResidueMeshCap (n : ℕ) (δ ε C : ℝ) : ℕ :=
  ⌈16 * ((n : ℝ) + 1) * C / (ε * δ)⌉₊ + 1

noncomputable def denseResidueMeshStep (n : ℕ) (δ ε L : ℝ) : ℕ :=
  ⌊ε * δ * L / (8 * ((n : ℝ) + 1))⌋₊

theorem denseResidueMesh_budget (n : ℕ) {δ ε C L : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 1 ≤ C)
    (hL : 16 * ((n : ℝ) + 1) / (ε * δ) ≤ L) :
    0 < denseResidueMeshStep n δ ε L ∧
    C * L ≤ ((denseResidueMeshCap n δ ε C * denseResidueMeshStep n δ ε L : ℕ) : ℝ) ∧
    4 * (n : ℝ) * denseResidueMeshStep n δ ε L / (δ * L) ≤ ε / 2 ∧
    2 * (denseResidueMeshStep n δ ε L : ℝ) < δ * L ∧
    4 * (denseResidueMeshStep n δ ε L : ℝ) ≤ δ * L := by
  let M := denseResidueMeshStep n δ ε L
  let K := denseResidueMeshCap n δ ε C
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < ε * δ := mul_pos hε hδ
  have hb : 0 < 8 * ((n : ℝ) + 1) := by positivity
  have hlarge : 16 * ((n : ℝ) + 1) ≤ L * (ε * δ) :=
    (div_le_iff₀ hd).mp hL
  have hLpos : 0 < L := by
    have : 0 < L * (ε * δ) := lt_of_lt_of_le (by positivity) hlarge
    exact (mul_pos_iff_of_pos_right hd).mp this
  have hδL : 0 < δ * L := mul_pos hδ hLpos
  have ht : 2 ≤ ε * δ * L / (8 * ((n : ℝ) + 1)) := by
    apply (le_div_iff₀ hb).mpr
    nlinarith only [hlarge]
  have hMpos : 0 < M := Nat.floor_pos.mpr (by linarith only [ht])
  have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hMnonneg : (0 : ℝ) ≤ M := by positivity
  have hMupper : (M : ℝ) * (8 * ((n : ℝ) + 1)) ≤ ε * δ * L := by
    apply (le_div_iff₀ hb).mp
    exact Nat.floor_le (by positivity)
  have hMlower : ε * δ * L ≤ 16 * ((n : ℝ) + 1) * M := by
    have hfloor := Nat.lt_floor_add_one (ε * δ * L / (8 * ((n : ℝ) + 1)))
    have hhalf : ε * δ * L / (8 * ((n : ℝ) + 1)) ≤ 2 * M := by
      change ε * δ * L / (8 * ((n : ℝ) + 1)) < (M : ℝ) + 1 at hfloor
      linarith only [hfloor, hMone]
    have := (div_le_iff₀ hb).mp hhalf
    nlinarith only [this]
  have hK : 16 * ((n : ℝ) + 1) * C ≤ (ε * δ) * K := by
    have hceil := Nat.le_ceil (16 * ((n : ℝ) + 1) * C / (ε * δ))
    have hbound : 16 * ((n : ℝ) + 1) * C / (ε * δ) ≤ (K : ℝ) := by
      dsimp [K, denseResidueMeshCap]
      push_cast
      linarith only [hceil]
    have := (div_le_iff₀ hd).mp hbound
    simpa [mul_comm] using this
  refine ⟨hMpos, ?_, ?_, ?_, ?_⟩
  · change C * L ≤ ((K * M : ℕ) : ℝ)
    rw [Nat.cast_mul]
    apply le_of_mul_le_mul_left _ hd
    calc
      (ε * δ) * (C * L) = C * (ε * δ * L) := by ring
      _ ≤ C * (16 * ((n : ℝ) + 1) * M) :=
        mul_le_mul_of_nonneg_left hMlower (by linarith only [hC])
      _ = (16 * ((n : ℝ) + 1) * C) * M := by ring
      _ ≤ ((ε * δ) * K) * M := mul_le_mul_of_nonneg_right hK hMnonneg
      _ = (ε * δ) * ((K : ℝ) * M) := by ring
  · apply (div_le_iff₀ hδL).mpr
    change 4 * (n : ℝ) * M ≤ ε / 2 * (δ * L)
    nlinarith only [hMupper, hMnonneg]
  · change 2 * (M : ℝ) < δ * L
    have hεL : ε * (δ * L) ≤ δ * L :=
      mul_le_of_le_one_left (le_of_lt hδL) hε₁
    nlinarith only [hMupper, hεL, hn, hMone]
  · change 4 * (M : ℝ) ≤ δ * L
    have hεL : ε * (δ * L) ≤ δ * L :=
      mul_le_of_le_one_left (le_of_lt hδL) hε₁
    nlinarith only [hMupper, hεL, hn, hMnonneg]

theorem exists_denseResidueMesh_budget (n : ℕ) {δ ε C : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 1 ≤ C) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℝ,
      16 * ((n : ℝ) + 1) / (ε * δ) ≤ L →
      ∃ M : ℕ, 0 < M ∧ C * L ≤ ((K * M : ℕ) : ℝ) ∧
        4 * (n : ℝ) * M / (δ * L) ≤ ε / 2 ∧
        2 * (M : ℝ) < δ * L ∧ 4 * (M : ℝ) ≤ δ * L := by
  refine ⟨denseResidueMeshCap n δ ε C, Nat.succ_pos _, ?_⟩
  intro L hL
  exact ⟨denseResidueMeshStep n δ ε L, denseResidueMesh_budget n hδ hε hε₁ hC hL⟩

theorem denseResidueMesh_side_budget (n : ℕ) {δ ε C L : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 1 ≤ C)
    (hL : 16 * ((n : ℝ) + 1) / (ε * δ) ≤ L)
    (N : ℕ) (hlo : δ * L ≤ (N : ℝ)) (hhi : (N : ℝ) ≤ C * L) :
    N ≤ denseResidueMeshCap n δ ε C * denseResidueMeshStep n δ ε L ∧
    2 * denseResidueMeshStep n δ ε L < N ∧
    4 * (n : ℝ) * denseResidueMeshStep n δ ε L / (N : ℝ) ≤ ε / 2 := by
  obtain ⟨hM, hcover, hboundary, htrim, _⟩ :=
    denseResidueMesh_budget n hδ hε hε₁ hC hL
  have hδL : 0 < δ * L := lt_of_le_of_lt (by positivity) htrim
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hhi.trans hcover
  · have h := htrim.trans_le hlo
    exact_mod_cast h
  · exact (div_le_div_of_nonneg_left (by positivity) hδL hlo).trans hboundary

end Erdos3

end

section

namespace Erdos3

theorem exists_denseResidueMesh_exponential_budget (n : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ (b δ ε : ℝ), 0 ≤ b →
      Real.exp (-b) ≤ δ → δ ≤ 1 → Real.exp (-b) ≤ ε → ε ≤ 1 →
      let Q := ⌈2 / δ⌉₊
      let K := denseResidueMeshCap n δ ε C
      ((Q + 1 : ℕ) : ℝ) ≤ Real.exp ((A : ℝ) + 2 * b) ∧
      ((K + 1 : ℕ) : ℝ) ≤ Real.exp ((A : ℝ) + 2 * b) ∧
      16 * ((n : ℝ) + 1) / (ε * δ) ≤ Real.exp ((A : ℝ) + 2 * b) := by
  let D : ℝ := 16 * ((n : ℝ) + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC0 : 0 ≤ C := by linarith
  have hDC : 0 ≤ D * C := mul_nonneg hD hC0
  obtain ⟨A, hA⟩ := exists_nat_ge (D * C + D + 8)
  have hAtwo : 2 ≤ A := by
    have : (2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hAexp : (A : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp (A : ℝ)]
  have hAfour : (4 : ℝ) ≤ Real.exp A := by linarith
  have hADC : D * C + 3 ≤ Real.exp A := by linarith
  have hAD : D ≤ Real.exp A := by linarith
  refine ⟨A, hAtwo, ?_⟩
  intro b δ ε hb hδ _hδ₁ hε _hε₁
  have hδ0 : 0 < δ := (Real.exp_pos _).trans_le hδ
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε
  have hδinv : δ⁻¹ ≤ Real.exp b := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (-b)) hδ
    simpa only [one_div, Real.exp_neg, inv_inv] using h
  have hεinv : ε⁻¹ ≤ Real.exp b := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (-b)) hε
    simpa only [one_div, Real.exp_neg, inv_inv] using h
  have hinv : (ε * δ)⁻¹ ≤ Real.exp (2 * b) := by
    calc
      _ = ε⁻¹ * δ⁻¹ := by simp only [mul_inv_rev, mul_comm]
      _ ≤ Real.exp b * Real.exp b :=
        mul_le_mul hεinv hδinv (inv_nonneg.mpr hδ0.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have heone : 1 ≤ Real.exp (2 * b) := Real.one_le_exp_iff.mpr (by positivity)
  have hδinv2 : δ⁻¹ ≤ Real.exp (2 * b) :=
    hδinv.trans (Real.exp_le_exp.mpr (by linarith))
  have hQceil : (⌈2 / δ⌉₊ : ℝ) ≤ 2 / δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / δ)).le
  have hKceil : (⌈D * C / (ε * δ)⌉₊ : ℝ) ≤ D * C / (ε * δ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ D * C / (ε * δ))).le
  have hquot : 2 / δ ≤ 2 * Real.exp (2 * b) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hδinv2 (by norm_num)
  have hmesh : D * C / (ε * δ) ≤ D * C * Real.exp (2 * b) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hDC
  refine ⟨?_, ?_, ?_⟩
  · calc
      ((⌈2 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * Real.exp (2 * b) := by
        push_cast
        linarith
      _ ≤ Real.exp A * Real.exp (2 * b) :=
        mul_le_mul_of_nonneg_right hAfour (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  · calc
      ((denseResidueMeshCap n δ ε C + 1 : ℕ) : ℝ) ≤
          (D * C + 3) * Real.exp (2 * b) := by
        unfold denseResidueMeshCap
        change (((⌈D * C / (ε * δ)⌉₊ + 1) + 1 : ℕ) : ℝ) ≤ _
        push_cast
        nlinarith
      _ ≤ Real.exp A * Real.exp (2 * b) :=
        mul_le_mul_of_nonneg_right hADC (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  · calc
      16 * ((n : ℝ) + 1) / (ε * δ) = D * (ε * δ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ D * Real.exp (2 * b) := mul_le_mul_of_nonneg_left hinv hD
      _ ≤ Real.exp A * Real.exp (2 * b) :=
        mul_le_mul_of_nonneg_right hAD (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteClassifiedRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_finite_indexed_representative_enumeration
    {Γ α : Type*} [Fintype Γ] (valid : Γ → α → Prop) (rel : Γ → α → α → Prop)
    {B : ℝ}
    (hbranch : ∀ i, ∃ n : ℕ, (n : ℝ) ≤ B ∧ ∃ candidate : Fin n → α,
      (∀ j, valid i (candidate j)) ∧
      ∀ x, valid i x → ∃ j, rel i (candidate j) x) :
    ∃ n : ℕ, (n : ℝ) ≤ Fintype.card Γ * B ∧
      ∃ candidate : Fin n → Γ × α,
        (∀ j, valid (candidate j).1 (candidate j).2) ∧
        ∀ i x, valid i x → ∃ j,
          (candidate j).1 = i ∧ rel i (candidate j).2 x := by
  classical
  choose n hn candidate hvalid hcover using hbranch
  let J := Σ i : Γ, Fin (n i)
  let e := Fintype.equivFin J
  let combined : Fin (Fintype.card J) → Γ × α :=
    fun j => ((e.symm j).1, candidate (e.symm j).1 (e.symm j).2)
  refine ⟨Fintype.card J, ?_, combined, ?_, ?_⟩
  · change ((Fintype.card (Σ i : Γ, Fin (n i)) : ℕ) : ℝ) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    calc
      (∑ i, (n i : ℝ)) ≤ ∑ _i : Γ, B := Finset.sum_le_sum (fun i _ => hn i)
      _ = Fintype.card Γ * B := by simp
  · intro j
    exact hvalid (e.symm j).1 (e.symm j).2
  · intro i x hx
    obtain ⟨j, hj⟩ := hcover i x hx
    have hpair : combined (e ⟨i, j⟩) = (i, candidate i j) :=
      congrArg (fun k : J => (k.1, candidate k.1 k.2)) (e.symm_apply_apply ⟨i, j⟩)
    refine ⟨e ⟨i, j⟩, congrArg Prod.fst hpair, ?_⟩
    rw [hpair]
    exact hj

theorem exists_finite_indexed_enumeration
    {Γ α : Type*} [Fintype Γ] (valid : Γ → α → Prop) {B : ℝ}
    (hbranch : ∀ i, ∃ n : ℕ, (n : ℝ) ≤ B ∧ ∃ candidate : Fin n → α,
      (∀ j, valid i (candidate j)) ∧
      ∀ x, valid i x → ∃ j, candidate j = x) :
    ∃ n : ℕ, (n : ℝ) ≤ Fintype.card Γ * B ∧
      ∃ candidate : Fin n → Γ × α,
        (∀ j, valid (candidate j).1 (candidate j).2) ∧
        ∀ i x, valid i x → ∃ j, candidate j = (i, x) := by
  obtain ⟨n, hn, candidate, hvalid, hcover⟩ :=
    exists_finite_indexed_representative_enumeration valid (fun _ => Eq) hbranch
  refine ⟨n, hn, candidate, hvalid, ?_⟩
  intro i x hx
  obtain ⟨j, hi, hj⟩ := hcover i x hx
  exact ⟨j, Prod.ext hi hj⟩

theorem exists_finite_indexed_finset_enumeration
    {Γ α : Type*} [Fintype Γ] (S : Γ → Finset α) {B : ℝ}
    (hcard : ∀ i, ((S i).card : ℝ) ≤ B) :
    ∃ n : ℕ, (n : ℝ) ≤ Fintype.card Γ * B ∧
      ∃ candidate : Fin n → Γ × α,
        (∀ j, (candidate j).2 ∈ S (candidate j).1) ∧
        ∀ i x, x ∈ S i → ∃ j, candidate j = (i, x) := by
  classical
  apply exists_finite_indexed_enumeration (fun i x => x ∈ S i)
  intro i
  let e := Fintype.equivFin (S i)
  refine ⟨Fintype.card (S i), ?_, fun j => (e.symm j).val,
    fun j => (e.symm j).property, ?_⟩
  · simpa only [Fintype.card_coe] using hcard i
  · intro x hx
    exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_finite_classified_representatives {Λ α : Type*} {n : ℕ}
    (labels : Fin n → Λ) (valid : Λ → α → Prop) (rel : Λ → α → α → Prop)
    (hlabels : ∀ l x, valid l x → ∃ i, labels i = l) {B : ℝ}
    (hbranch : ∀ i, ∃ c : ℕ, (c : ℝ) ≤ B ∧ ∃ candidate : Fin c → α,
      (∀ j, valid (labels i) (candidate j)) ∧
      ∀ x, valid (labels i) x → ∃ j, rel (labels i) (candidate j) x) :
    ∃ c : ℕ, (c : ℝ) ≤ (n : ℝ) * B ∧ ∃ candidate : Fin c → Λ × α,
      (∀ j, valid (candidate j).1 (candidate j).2) ∧
      ∀ l x, valid l x → ∃ j, (candidate j).1 = l ∧ rel l (candidate j).2 x := by
  obtain ⟨c, hc, family, hvalid, hcover⟩ :=
    exists_finite_indexed_representative_enumeration
      (fun i => valid (labels i)) (fun i => rel (labels i)) hbranch
  let candidate := fun j : Fin c => (labels (family j).1, (family j).2)
  refine ⟨c, by simpa only [Fintype.card_fin] using hc, candidate, hvalid, ?_⟩
  intro l x hx
  obtain ⟨i, hi⟩ := hlabels l x hx
  obtain ⟨j, hj, hr⟩ := hcover i x (hi ▸ hx)
  refine ⟨j, ?_, ?_⟩
  · change labels (family j).1 = l
    rw [hj, hi]
  · exact hi ▸ hr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteGradedBranchPrefixLog
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem prod_range_le_uniform_pow (K : ℕ → ℕ) (K0 n : ℕ)
    (hK : ∀ j < n, K j ≤ K0) :
    (∏ j ∈ Finset.range n, K j) ≤ K0 ^ n := by
  calc
    _ ≤ ∏ _j ∈ Finset.range n, K0 :=
      Finset.prod_le_prod (fun j hj => hK j (Finset.mem_range.mp hj))
    _ = K0 ^ n := by simp

theorem sum_graded_sizes_le (depth K0 : ℕ) (sizes : Fin (depth + 1) → ℕ)
    (hsizes : ∀ j, sizes j ≤ K0 ^ j.val) :
    (∑ j, sizes j) ≤ (depth + 1) * (max 1 K0) ^ depth := by
  calc
    _ ≤ ∑ _j : Fin (depth + 1), (max 1 K0) ^ depth := by
      apply Finset.sum_le_sum
      intro j _
      exact (hsizes j).trans
        ((pow_le_pow_left' (le_max_right 1 K0) j.val).trans
          (pow_le_pow_right' (le_max_left 1 K0) (Nat.le_of_lt_succ j.isLt)))
    _ = (depth + 1) * (max 1 K0) ^ depth := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def finiteGradedBranchLevel {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1))) :
    ∀ n, Finset (State n)
  | 0 => {initial}
  | n + 1 => (finiteGradedBranchLevel initial children n).biUnion (children n)

@[simp] theorem finiteGradedBranchLevel_mem_zero {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1))) (x : State 0) :
    x ∈ finiteGradedBranchLevel initial children 0 ↔ x = initial := by
  exact Finset.mem_singleton

theorem finiteGradedBranchLevel_mem_succ {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (n : ℕ) (x : State (n + 1)) :
    x ∈ finiteGradedBranchLevel initial children (n + 1) ↔
      ∃ y ∈ finiteGradedBranchLevel initial children n, x ∈ children n y :=
  Finset.mem_biUnion

theorem finiteGradedBranchLevel_child_mem {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    {n : ℕ} {y : State n} {x : State (n + 1)}
    (hy : y ∈ finiteGradedBranchLevel initial children n) (hx : x ∈ children n y) :
    x ∈ finiteGradedBranchLevel initial children (n + 1) :=
  (finiteGradedBranchLevel_mem_succ initial children n x).mpr ⟨y, hy, hx⟩

theorem finiteGradedBranchLevel_card_le_product {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (K : ℕ → ℕ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      (children n x).card ≤ K n) :
    ∀ n, n ≤ depth → (finiteGradedBranchLevel initial children n).card ≤
      ∏ j ∈ Finset.range n, K j := by
  intro n
  induction n with
  | zero =>
    intro _
    change ({initial} : Finset (State 0)).card ≤ ∏ j ∈ Finset.range 0, K j
    simp
  | succ n ih =>
    intro hn
    have hnd : n < depth := Nat.lt_of_succ_le hn
    change ((finiteGradedBranchLevel initial children n).biUnion (children n)).card ≤ _
    calc
      _ ≤ ∑ x ∈ finiteGradedBranchLevel initial children n, (children n x).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ finiteGradedBranchLevel initial children n, K n :=
        Finset.sum_le_sum (fun x hx => hcard n hnd x hx)
      _ = (finiteGradedBranchLevel initial children n).card * K n := by simp
      _ ≤ (∏ j ∈ Finset.range n, K j) * K n :=
        Nat.mul_le_mul_right _ (ih (Nat.le_of_lt hnd))
      _ = ∏ j ∈ Finset.range (n + 1), K j := (Finset.prod_range_succ K n).symm

theorem finiteGradedBranchLevel_all_valid {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (valid : ∀ n, State n → Prop) (hinit : valid 0 initial)
    (hstep : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      valid n x → ∀ y ∈ children n x, valid (n + 1) y) :
    ∀ n, n ≤ depth → ∀ x ∈ finiteGradedBranchLevel initial children n, valid n x := by
  intro n
  induction n with
  | zero =>
    intro _ x hx
    have he := (finiteGradedBranchLevel_mem_zero initial children x).mp hx
    simpa only [he] using hinit
  | succ n ih =>
    intro hn x hx
    obtain ⟨y, hy, hxy⟩ := (finiteGradedBranchLevel_mem_succ initial children n x).mp hx
    exact hstep n (Nat.lt_of_succ_le hn) y hy (ih (Nat.le_of_succ_le hn) y hy) x hxy

theorem finiteGradedBranchLevel_nonempty {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ)
    (hchild : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      (children n x).Nonempty) :
    (finiteGradedBranchLevel initial children depth).Nonempty := by
  have hall : ∀ n, n ≤ depth → (finiteGradedBranchLevel initial children n).Nonempty := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨initial, (finiteGradedBranchLevel_mem_zero initial children initial).mpr rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨y, hy⟩ := hchild n (Nat.lt_of_succ_le hn) x hx
      exact ⟨y, finiteGradedBranchLevel_child_mem initial children hx hy⟩
  exact hall depth le_rfl

theorem finiteGradedBranchLevel_exists_valid {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (valid : ∀ n, State n → Prop) (hinit : valid 0 initial)
    (hchild : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      valid n x → ∃ y ∈ children n x, valid (n + 1) y) :
    ∃ x ∈ finiteGradedBranchLevel initial children depth, valid depth x := by
  have hall : ∀ n, n ≤ depth → ∃ x ∈ finiteGradedBranchLevel initial children n, valid n x := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨initial, (finiteGradedBranchLevel_mem_zero initial children initial).mpr rfl, hinit⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx, hv⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨y, hy, hyv⟩ := hchild n (Nat.lt_of_succ_le hn) x hx hv
      exact ⟨y, finiteGradedBranchLevel_child_mem initial children hx hy, hyv⟩
  exact hall depth le_rfl

theorem finiteGradedBranchLevel_card_le_pow {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth K : ℕ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      (children n x).card ≤ K)
    (n : ℕ) (hn : n ≤ depth) :
    (finiteGradedBranchLevel initial children n).card ≤ K ^ n := by
  exact (finiteGradedBranchLevel_card_le_product initial children depth (fun _ => K)
    hcard n hn).trans (prod_range_le_uniform_pow (fun _ => K) K n (fun _ _ => le_rfl))

noncomputable def finiteGradedBranchVertices {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1))) (depth : ℕ) :
    Finset (Σ n : Fin (depth + 1), State n.val) :=
  Finset.univ.sigma (fun n => finiteGradedBranchLevel initial children n.val)

@[simp] theorem finiteGradedBranchVertices_mem_iff {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (v : Σ n : Fin (depth + 1), State n.val) :
    v ∈ finiteGradedBranchVertices initial children depth ↔
      v.2 ∈ finiteGradedBranchLevel initial children v.1.val := by
  change v ∈ Finset.univ.sigma (fun n : Fin (depth + 1) =>
    finiteGradedBranchLevel initial children n.val) ↔ _
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and]

theorem finiteGradedBranchVertices_card_le {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth K : ℕ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      (children n x).card ≤ K) :
    (finiteGradedBranchVertices initial children depth).card ≤
      (depth + 1) * (max 1 K) ^ depth := by
  rw [finiteGradedBranchVertices, Finset.card_sigma]
  apply sum_graded_sizes_le depth K
  intro n
  exact finiteGradedBranchLevel_card_le_pow initial children depth K hcard n.val
    (Nat.le_of_lt_succ n.isLt)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem finiteGradedBranchLevel_card_le_exp_sum {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (logCap : ℕ → ℝ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      ((children n x).card : ℝ) ≤ Real.exp (logCap n)) :
    ∀ n, n ≤ depth → ((finiteGradedBranchLevel initial children n).card : ℝ) ≤
      Real.exp (∑ j ∈ Finset.range n, logCap j) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [finiteGradedBranchLevel]
  | succ n ih =>
    intro hn
    have hnd : n < depth := Nat.lt_of_succ_le hn
    change (((finiteGradedBranchLevel initial children n).biUnion (children n)).card : ℝ) ≤ _
    calc
      _ ≤ ((∑ x ∈ finiteGradedBranchLevel initial children n, (children n x).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ = ∑ x ∈ finiteGradedBranchLevel initial children n, ((children n x).card : ℝ) := by
        simp only [Nat.cast_sum]
      _ ≤ ∑ _x ∈ finiteGradedBranchLevel initial children n, Real.exp (logCap n) :=
        Finset.sum_le_sum (fun x hx => hcard n hnd x hx)
      _ = ((finiteGradedBranchLevel initial children n).card : ℝ) * Real.exp (logCap n) := by
        simp [nsmul_eq_mul]
      _ ≤ Real.exp (∑ j ∈ Finset.range n, logCap j) * Real.exp (logCap n) :=
        mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hnd)) (Real.exp_nonneg _)
      _ = Real.exp (∑ j ∈ Finset.range (n + 1), logCap j) := by
        rw [Finset.sum_range_succ, Real.exp_add]

theorem finiteGradedBranchVertices_card_le_sum_exp_prefixes {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (logCap : ℕ → ℝ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      ((children n x).card : ℝ) ≤ Real.exp (logCap n))
    (n : ℕ) (hn : n ≤ depth) :
    ((finiteGradedBranchVertices initial children n).card : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), Real.exp (∑ k ∈ Finset.range j, logCap k) := by
  rw [finiteGradedBranchVertices, Finset.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ j : Fin (n + 1), Real.exp (∑ k ∈ Finset.range j.val, logCap k) := by
      apply Finset.sum_le_sum
      intro j _
      exact finiteGradedBranchLevel_card_le_exp_sum initial children depth logCap hcard
        j.val ((Nat.le_of_lt_succ j.isLt).trans hn)
    _ = ∑ j ∈ Finset.range (n + 1), Real.exp (∑ k ∈ Finset.range j, logCap k) :=
      Fin.sum_univ_eq_sum_range
        (fun j => Real.exp (∑ k ∈ Finset.range j, logCap k)) (n + 1)

theorem finiteGradedBranchVertices_card_le_mul_exp_sum {State : ℕ → Type*}
    (initial : State 0) (children : ∀ n, State n → Finset (State (n + 1)))
    (depth : ℕ) (logCap : ℕ → ℝ)
    (hcard : ∀ n, n < depth → ∀ x ∈ finiteGradedBranchLevel initial children n,
      ((children n x).card : ℝ) ≤ Real.exp (logCap n))
    (hnonneg : ∀ j, j < depth → 0 ≤ logCap j)
    (n : ℕ) (hn : n ≤ depth) :
    ((finiteGradedBranchVertices initial children n).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (∑ j ∈ Finset.range n, logCap j) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), Real.exp (∑ k ∈ Finset.range j, logCap k) :=
      finiteGradedBranchVertices_card_le_sum_exp_prefixes initial children depth logCap hcard n hn
    _ ≤ ∑ _j ∈ Finset.range (n + 1), Real.exp (∑ k ∈ Finset.range n, logCap k) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · intro k hk _
        exact hnonneg k ((Finset.mem_range.mp hk).trans_le hn)
    _ = ((n + 1 : ℕ) : ℝ) * Real.exp (∑ j ∈ Finset.range n, logCap j) := by
      simp [nsmul_eq_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PreparedReadyNormalizationMassBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem relativeReturnedNormalization_denominator_pos (D s : ℕ) :
    (0 : ℝ) < ((D + 1) * (s + 1) ^ D : ℕ) := by
  positivity

theorem relativeReturnedNormalization_denominator_le_exp (D s : ℕ)
    {cost : ℝ} (hD : (D : ℝ) ≤ cost) :
    (((D + 1) * (s + 1) ^ D : ℕ) : ℝ) ≤ Real.exp (((s : ℝ) + 1) * cost) := by
  have hD1 : ((D + 1 : ℕ) : ℝ) ≤ Real.exp cost := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith only [hD, Real.add_one_le_exp cost]
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (s : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.add_one_le_exp (s : ℝ)
  have hpower : (((s + 1) ^ D : ℕ) : ℝ) ≤ Real.exp ((s : ℝ) * cost) := by
    calc
      _ = ((s + 1 : ℕ) : ℝ) ^ D := Nat.cast_pow _ _
      _ ≤ (Real.exp (s : ℝ)) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hs1 D
      _ = Real.exp ((D : ℝ) * s) := (Real.exp_nat_mul (s : ℝ) D).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg s))
  calc
    _ = ((D + 1 : ℕ) : ℝ) * (((s + 1) ^ D : ℕ) : ℝ) := Nat.cast_mul _ _
    _ ≤ Real.exp cost * Real.exp ((s : ℝ) * cost) :=
      mul_le_mul hD1 hpower (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (((s : ℝ) + 1) * cost) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem relativeReturnedNormalization_mass_pos (D s : ℕ)
    {originalMass normBudget : ℝ} (hmass : 0 < originalMass) :
    0 < (originalMass / ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-normBudget) :=
  mul_pos (div_pos hmass (relativeReturnedNormalization_denominator_pos D s)) (Real.exp_pos _)

theorem relativeReturnedNormalization_mass_expression_lower (D s : ℕ)
    {cost massLog normBudget originalMass : ℝ}
    (hD : (D : ℝ) ≤ cost) (hmass : Real.exp (-massLog) ≤ originalMass) :
    Real.exp (-(massLog + ((s : ℝ) + 1) * cost + normBudget)) ≤
      (originalMass / ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-normBudget) := by
  have hden := relativeReturnedNormalization_denominator_pos D s
  have hbound := relativeReturnedNormalization_denominator_le_exp D s hD
  have hdiv : Real.exp (-massLog) / Real.exp (((s : ℝ) + 1) * cost) ≤
      originalMass / ((D + 1) * (s + 1) ^ D : ℕ) :=
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hbound).trans
      (div_le_div_of_nonneg_right hmass hden.le)
  calc
    _ = (Real.exp (-massLog) / Real.exp (((s : ℝ) + 1) * cost)) *
        Real.exp (-normBudget) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)

theorem relativeReturnedNormalization_mass_lower (D s : ℕ)
    {cost massLog normBudget originalMass normalizedMass : ℝ}
    (hD : (D : ℝ) ≤ cost) (hmass : Real.exp (-massLog) ≤ originalMass)
    (hnormalized : (originalMass / ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-normBudget) ≤
      normalizedMass) :
    Real.exp (-(massLog + ((s : ℝ) + 1) * cost + normBudget)) ≤ normalizedMass :=
  (relativeReturnedNormalization_mass_expression_lower D s hD hmass).trans hnormalized

end Erdos3

end

section

namespace Erdos3

theorem preparedReady_mass_lower {p gain originalMass : ℝ}
    (hgain : Real.exp (-p) ≤ gain) (hmass : gain / 16 < originalMass) :
    Real.exp (-(p + 16)) ≤ originalMass := by
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by
    linarith only [Real.add_one_le_exp (16 : ℝ)]
  have hexp : Real.exp (-(p + 16)) = Real.exp (-p) / Real.exp 16 := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp]
  exact ((div_le_div_of_nonneg_left (Real.exp_nonneg (-p)) (by norm_num) h16).trans
    (div_le_div_of_nonneg_right hgain (by norm_num))).trans hmass.le

theorem preparedReady_normalized_mass_lower (D s : ℕ)
    {p gain originalMass childCost normBudget : ℝ}
    (hD : (D : ℝ) ≤ childCost) (hgain : Real.exp (-p) ≤ gain)
    (hmass : gain / 16 < originalMass) :
    Real.exp (-(p + 16 + ((s : ℝ) + 1) * childCost + normBudget)) ≤
      (originalMass / ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-normBudget) :=
  relativeReturnedNormalization_mass_expression_lower D s hD
    (preparedReady_mass_lower hgain hmass)

theorem preparedReady_capped_normalized_mass_lower (rankBound s : ℕ)
    {p gain originalMass childCost normBudget : ℝ} (hcost : 0 ≤ childCost)
    (hgain : Real.exp (-p) ≤ gain) (hmass : gain / 16 < originalMass) :
    let D := min rankBound ⌊childCost⌋₊
    Real.exp (-(p + 16 + ((s : ℝ) + 1) * childCost + normBudget)) ≤
      (originalMass / ((D + 1) * (s + 1) ^ D : ℕ)) * Real.exp (-normBudget) := by
  apply preparedReady_normalized_mass_lower _ _ _ hgain hmass
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hcost)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PrecenterNativeSelectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

private theorem precenter_exp_add_le_div (q a : ℝ) (ha : 0 < a)
    (hlog : Real.log a ≤ a) :
    Real.exp (-(q + a)) ≤ Real.exp (-q) / a := by
  calc
    _ ≤ Real.exp (-q - Real.log a) := Real.exp_le_exp.mpr (by linarith only [hlog])
    _ = _ := by rw [Real.exp_sub, Real.exp_log ha]

theorem precenter_native_selection_mass_budget
    {Bin : Type*} [Fintype Bin] [Nonempty Bin] (rank : ℕ)
    {b t d mass : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hrank : (rank : ℝ) ≤ d)
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp b) (hmass : 0 ≤ mass) :
    Real.exp (-(d * (b + t))) * mass ≤
      mass / ((Fintype.card Bin : ℝ) ^ rank * (Real.exp t) ^ rank) := by
  have hcardpos : (0 : ℝ) < Fintype.card Bin := by
    exact_mod_cast Fintype.card_pos
  have hden : 0 < (Fintype.card Bin : ℝ) ^ rank * (Real.exp t) ^ rank := by positivity
  have hbound : (Fintype.card Bin : ℝ) ^ rank * (Real.exp t) ^ rank ≤
      Real.exp (d * (b + t)) := by
    calc
      _ ≤ (Real.exp b) ^ rank * (Real.exp t) ^ rank :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcardpos.le hcard rank) (by positivity)
      _ = Real.exp ((rank : ℝ) * (b + t)) := by
        rw [← mul_pow, ← Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrank (add_nonneg hb ht))
  calc
    _ = mass / Real.exp (d * (b + t)) := by rw [Real.exp_neg]; ring
    _ ≤ _ := div_le_div_of_nonneg_left hmass hden hbound

theorem precenter_native_selection_correlation_budget
    {Bin : Type*} [Fintype Bin] [Nonempty Bin] {rFreq b c : ℝ}
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp b) :
    Real.exp (-(rFreq + b + c + 4)) ≤
      (Real.exp (-rFreq) / (2 * (Fintype.card Bin : ℝ))) / (2 * Real.exp c) := by
  have hcardpos : (0 : ℝ) < Fintype.card Bin := by
    exact_mod_cast Fintype.card_pos
  have hfour : Real.log (4 : ℝ) ≤ 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
  calc
    _ ≤ Real.exp (-(rFreq + b + c)) / 4 :=
      precenter_exp_add_le_div (rFreq + b + c) 4 (by norm_num) hfour
    _ = (Real.exp (-rFreq) / (2 * Real.exp b)) / (2 * Real.exp c) := by
      rw [show -(rFreq + b + c) = -rFreq - b - c by ring,
        Real.exp_sub, Real.exp_sub]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (mul_le_mul_of_nonneg_left hcard (by norm_num))) (by positivity)

theorem precenter_native_selection_residual_budget
    {Bin : Type*} [Fintype Bin] [Nonempty Bin] {pLocal Eres rFreq b : ℝ}
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp b)
    (hres : pLocal + rFreq + b + 4 ≤ Eres) :
    Real.exp (pLocal - Eres) ≤
      (Real.exp (-rFreq) / (2 * (Fintype.card Bin : ℝ))) / 2 := by
  calc
    _ ≤ Real.exp (-(rFreq + b + 0 + 4)) := Real.exp_le_exp.mpr (by linarith only [hres])
    _ ≤ _ := by simpa using (precenter_native_selection_correlation_budget (c := 0) hcard)

theorem precenter_native_selection_model_error_budget (inputLog rFreq : ℝ) :
    Real.exp inputLog * Real.exp (-(inputLog + rFreq + 2)) ≤ Real.exp (-rFreq) / 2 := by
  have htwo : Real.log (2 : ℝ) ≤ 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  calc
    _ = Real.exp (-(rFreq + 2)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := precenter_exp_add_le_div rFreq 2 (by norm_num) htwo

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFreezingEarlyLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem preparedFreezingRadiusBudget_of_terms {m D : ℕ} {Lip gain δ : ℝ}
    (term : Fin m → ℝ) (hLip : 0 ≤ Lip) (hgain : 0 < gain) (hgain1 : gain ≤ 1)
    (hterm : ∀ j, term j ≤ gain / (128 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1)))
    (hδ : δ ≤ gain / (128 * ((D : ℝ) + 1) * (Lip + 1))) :
    (D : ℝ) * 2 * ((∑ j, term j) + δ) < 1 / 12 ∧
      Lip * ((D : ℝ) * 2 * ((∑ j, term j) + δ)) ≤ gain / 16 := by
  let b := gain / (128 * ((D : ℝ) + 1) * (Lip + 1))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : (∑ j, term j) ≤ b := by
    calc
      _ ≤ ∑ _j : Fin m, gain / (128 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = (m : ℝ) * (b / ((m : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b, div_div]
      _ ≤ ((m : ℝ) + 1) * (b / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hb (by positivity))
      _ = b := by field_simp
  have hoscb : (D : ℝ) * 2 * ((∑ j, term j) + δ) ≤ gain / (32 * (Lip + 1)) := by
    calc
      _ ≤ (D : ℝ) * 2 * (b + b) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum hδ) (by positivity)
      _ = 4 * (D : ℝ) * b := by ring
      _ ≤ 4 * ((D : ℝ) + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb
      _ = gain / (32 * (Lip + 1)) := by
        dsimp [b]
        field_simp
        ring
  have hLp : 0 < Lip + 1 := by positivity
  refine ⟨hoscb.trans_lt ?_, (mul_le_mul_of_nonneg_left hoscb hLip).trans ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 32 * (Lip + 1))).mpr
    nlinarith
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 32 * (Lip + 1))).mpr
    nlinarith [mul_nonneg hgain.le hLip]

theorem preparedFreezingRadiusBudget_of_inflated_chart {m D : ℕ} {Lip gain δ : ℝ}
    (N I : Fin m → ℕ) (C R : Fin m → ℝ)
    (hLip : 0 ≤ Lip) (hgain : 0 < gain) (hgain1 : gain ≤ 1)
    (hchart : ∀ j,
      ((32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain) * (N j : ℝ) * C j) *
        ((I j : ℝ) + 1) * R j ≤ 1 / 4)
    (hδ : δ ≤ gain / (128 * ((D : ℝ) + 1) * (Lip + 1))) :
    (D : ℝ) * 2 * ((∑ j, (N j : ℝ) * C j * ((I j : ℝ) + 1) * R j) + δ) < 1 / 12 ∧
      Lip * ((D : ℝ) * 2 * ((∑ j, (N j : ℝ) * C j * ((I j : ℝ) + 1) * R j) + δ)) ≤ gain / 16 := by
  apply preparedFreezingRadiusBudget_of_terms _ hLip hgain hgain1 _ hδ
  intro j
  have hf : 0 < 32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain := by positivity
  have hj : (32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain) *
      ((N j : ℝ) * C j * ((I j : ℝ) + 1) * R j) ≤ 1 / 4 := by
    convert hchart j using 1; ring
  have h : (N j : ℝ) * C j * ((I j : ℝ) + 1) * R j ≤
      (1 / 4) / (32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain) :=
    (le_div_iff₀ hf).mpr (by simpa only [mul_comm] using hj)
  refine h.trans_eq ?_
  field_simp
  ring

theorem preparedFreezingRadiusBudget_of_radius {m D maxN maxI : ℕ}
    {Lip gain δ maxC : ℝ} (N I : Fin m → ℕ) (C R : Fin m → ℝ)
    (hLip : 0 ≤ Lip) (hgain : 0 < gain) (hgain1 : gain ≤ 1) (hmaxC : 0 ≤ maxC)
    (hN : ∀ j, N j ≤ maxN) (hI : ∀ j, I j ≤ maxI)
    (hC0 : ∀ j, 0 ≤ C j) (hC : ∀ j, C j ≤ maxC) (hR0 : ∀ j, 0 ≤ R j)
    (hR : ∀ j, R j ≤ gain /
      (128 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) *
        ((maxN : ℝ) + 1) * (maxC + 1) * ((maxI : ℝ) + 1)))
    (hδ : δ ≤ gain / (128 * ((D : ℝ) + 1) * (Lip + 1))) :
    (D : ℝ) * 2 * ((∑ j, (N j : ℝ) * C j * ((I j : ℝ) + 1) * R j) + δ) < 1 / 12 ∧
      Lip * ((D : ℝ) * 2 * ((∑ j, (N j : ℝ) * C j * ((I j : ℝ) + 1) * R j) + δ)) ≤ gain / 16 := by
  apply preparedFreezingRadiusBudget_of_terms _ hLip hgain hgain1 _ hδ
  intro j
  have hn : (N j : ℝ) ≤ (maxN : ℝ) + 1 := by exact_mod_cast (Nat.le_succ_of_le (hN j))
  have hc : C j ≤ maxC + 1 := by linarith [hC j]
  have hi : (I j : ℝ) + 1 ≤ (maxI : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hI j) 1
  have hcoeff : (N j : ℝ) * C j * ((I j : ℝ) + 1) ≤
      ((maxN : ℝ) + 1) * (maxC + 1) * ((maxI : ℝ) + 1) :=
    mul_le_mul (mul_le_mul hn hc (hC0 j) (by positivity)) hi (by positivity) (by positivity)
  calc
    _ ≤ (((maxN : ℝ) + 1) * (maxC + 1) * ((maxI : ℝ) + 1)) * R j :=
      mul_le_mul_of_nonneg_right hcoeff (hR0 j)
    _ ≤ (((maxN : ℝ) + 1) * (maxC + 1) * ((maxI : ℝ) + 1)) *
        (gain / (128 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) *
          ((maxN : ℝ) + 1) * (maxC + 1) * ((maxI : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (hR j) (by positivity)
    _ = _ := by
      have hcpos : 0 < maxC + 1 := by positivity
      field_simp

theorem preparedFreezingInflation_exp_bound {F N C gF gN gC : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hFexp : F ≤ Real.exp gF) (hNexp : N ≤ Real.exp gN) (hCexp : C ≤ Real.exp gC) :
    F * N * C ≤ Real.exp (gF + gN + gC) := by
  rw [Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hFexp hNexp hN (Real.exp_nonneg _)) hCexp hC (by positivity)

end Erdos3

end

section

namespace Erdos3

private theorem exp_succ_bounds_add_one {x p : ℝ} (hp : 0 ≤ p)
    (hx : x ≤ Real.exp p) : x + 1 ≤ Real.exp (p + 1) := by
  have h1 : 1 ≤ Real.exp p := Real.one_le_exp hp
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos p]

theorem preparedFreezingEarlyLogBudget {D m N : ℕ} {Lip C gain δ p : ℝ}
    (hp : 0 ≤ p) (hLip : 0 ≤ Lip) (hC : 0 ≤ C)
    (hD : (D : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp p)
    (hL : Lip ≤ Real.exp p) (hN : (N : ℝ) ≤ Real.exp p)
    (hCexp : C ≤ Real.exp p) (hgain : Real.exp (-p) ≤ gain)
    (hδ : δ ≤ Real.exp (-(3 * p + 130))) :
    (32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain) *
      (N : ℝ) * C ≤ Real.exp (6 * p + 35) ∧
      δ ≤ gain / (128 * ((D : ℝ) + 1) * (Lip + 1)) := by
  have hgain0 : 0 < gain := (Real.exp_pos _).trans_le hgain
  have hD' := exp_succ_bounds_add_one hp hD
  have hm' := exp_succ_bounds_add_one hp hm
  have hL' := exp_succ_bounds_add_one hp hL
  have hi : gain⁻¹ ≤ Real.exp p := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (-p)) hgain
    simpa only [one_div, Real.exp_neg, inv_inv] using h
  have h32 : (32 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have h128 : (128 : ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp (128 : ℝ)]
  have hF : 32 * ((D : ℝ) + 1) * (Lip + 1) * ((m : ℝ) + 1) / gain ≤
      Real.exp (4 * p + 35) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 32 * Real.exp (p+1) * Real.exp (p+1) * Real.exp (p+1) * Real.exp p := by
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h32 hD'
          (by positivity) (Real.exp_nonneg _)) hL' (by positivity) (by positivity))
          hm' (by positivity) (by positivity)) hi (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have h := preparedFreezingInflation_exp_bound (Nat.cast_nonneg N) hC hF hN hCexp
    convert h using 1
    congr 1
    ring
  · have hden : (128 * ((D : ℝ) + 1) * (Lip + 1)) * gain⁻¹ ≤ Real.exp (3*p+130) := by
      calc
        _ ≤ Real.exp 128 * Real.exp (p+1) * Real.exp (p+1) * Real.exp p := by
          exact mul_le_mul (mul_le_mul (mul_le_mul h128 hD' (by positivity)
            (Real.exp_nonneg _)) hL' (by positivity) (by positivity)) hi
            (by positivity) (by positivity)
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hden0 : 0 < 128 * ((D : ℝ) + 1) * (Lip + 1) := by positivity
    apply hδ.trans
    have hinv := one_div_le_one_div_of_le (mul_pos hden0 (inv_pos.mpr hgain0)) hden
    simpa only [one_div, mul_inv_rev, inv_inv, Real.exp_neg, div_eq_mul_inv, one_mul] using hinv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ComparableScalarPrimeParameters
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

theorem exists_distinct_primes_dyadic (n t : ℕ) (ht : 0 < t) :
    ∃ N : Fin n → ℕ, StrictMono N ∧
      ∀ i, (N i).Prime ∧ 2 ^ i.val * t < N i ∧ N i ≤ 2 ^ (i.val + 1) * t := by
  have hp (i : Fin n) : ∃ p : ℕ, p.Prime ∧
      2 ^ i.val * t < p ∧ p ≤ 2 ^ (i.val + 1) * t := by
    obtain ⟨p, hprime, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul
      (2 ^ i.val * t) (by positivity)
    refine ⟨p, hprime, hlo, ?_⟩
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hhi
  choose N hN using hp
  refine ⟨N, ?_, hN⟩
  intro i j hij
  have he : i.val + 1 ≤ j.val := by exact hij
  exact ((hN i).2.2.trans (Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) he))).trans_lt (hN j).2.1

theorem exists_distinct_comparable_prime_sides (n L : ℕ) (hL : 0 < L)
    (hdiv : 2 ^ (n + 1) ∣ L) :
    ∃ N : Fin n → ℕ, (∀ i, (N i).Prime) ∧ Function.Injective N ∧
      ∀ i, (L : ℝ) / (2 : ℝ) ^ (n + 1) < (N i : ℝ) ∧ N i ≤ L := by
  let t := L / 2 ^ (n + 1)
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hL hdiv) (by positivity)
  have hprod : 2 ^ (n + 1) * t = L := Nat.mul_div_cancel' hdiv
  obtain ⟨N, hmono, hN⟩ := exists_distinct_primes_dyadic n t ht
  have htR : (L : ℝ) / (2 : ℝ) ^ (n + 1) = (t : ℝ) := by
    apply (div_eq_iff (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)).mpr
    have hh : (2 : ℝ) ^ (n + 1) * t = L := by exact_mod_cast hprod
    linarith
  refine ⟨N, fun i => (hN i).1, hmono.injective, ?_⟩
  intro i
  constructor
  · rw [htR]
    exact_mod_cast (show t < N i from
      (Nat.le_mul_of_pos_left t (by positivity : 0 < 2 ^ i.val)).trans_lt (hN i).2.1)
  · exact ((hN i).2.2.trans (Nat.mul_le_mul_right t
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : i.val + 1 ≤ n + 1)))).trans_eq hprod

theorem exists_distinct_comparable_prime_sides_above (n L : ℕ) (hL : 0 < L)
    (hdiv : 2 ^ (n + 1) ∣ L) (cutoff : ℝ)
    (hcutoff : cutoff ≤ (L : ℝ) / (2 : ℝ) ^ (n + 1)) :
    ∃ N : Fin n → ℕ, (∀ i, (N i).Prime) ∧ Function.Injective N ∧
      ∀ i, cutoff < (N i : ℝ) ∧ (L : ℝ) / (2 : ℝ) ^ (n + 1) < (N i : ℝ) ∧ N i ≤ L := by
  obtain ⟨N, hp, hi, hN⟩ := exists_distinct_comparable_prime_sides n L hL hdiv
  exact ⟨N, hp, hi, fun i => ⟨hcutoff.trans_lt (hN i).1, hN i⟩⟩

end Erdos3

end

section

namespace Erdos3
open scoped Classical

theorem exists_comparableScalarPrimeParameters (d : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ parameters : Fin d → ℕ, (∀ j, (parameters j).Prime) ∧
      Function.Injective parameters ∧
      (∀ j, L ≤ (parameters j : ℝ)) ∧
      ∀ j, (parameters j : ℝ) ≤ (2 : ℝ) ^ (d + 1) * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hceil : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil _
  have hceilp : 0 < ⌈L⌉₊ := by exact_mod_cast hLp.trans_le hceil
  have hceilupper : (⌈L⌉₊ : ℝ) ≤ 2 * L := by
    have h := Nat.ceil_lt_add_one hLp.le
    linarith
  obtain ⟨parameters, hmono, hparam⟩ := exists_distinct_primes_dyadic d ⌈L⌉₊ hceilp
  refine ⟨parameters, fun j => (hparam j).1, hmono.injective, ?_, ?_⟩
  · intro j
    have hlower : ⌈L⌉₊ ≤ parameters j :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ j.val)).trans (hparam j).2.1.le
    exact hceil.trans (by exact_mod_cast hlower)
  · intro j
    have hupper : parameters j ≤ 2 ^ d * ⌈L⌉₊ :=
      (hparam j).2.2.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j.val + 1 ≤ d)))
    calc
      (parameters j : ℝ) ≤ (2 : ℝ) ^ d * (⌈L⌉₊ : ℝ) := by exact_mod_cast hupper
      _ ≤ (2 : ℝ) ^ d * (2 * L) :=
        mul_le_mul_of_nonneg_left hceilupper (by positivity)
      _ = (2 : ℝ) ^ (d + 1) * L := by rw [pow_succ]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonSideExponentialAbsorption
noncomputable section
namespace OAI

section

namespace Erdos3

theorem commonSide_exp_absorption (n E : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((n : ℝ) + 1) * Real.exp ((t + 2) ^ E) ≤
      Real.exp ((t + 2) ^ (E + n + 3)) := by
  have hbase : (1 : ℝ) ≤ t + 2 := by linarith
  have hpower : (1 : ℝ) ≤ (t + 2) ^ E := one_le_pow₀ hbase
  have hlinear : (n : ℝ) + 2 ≤ (t + 2) ^ (n + 1) := by
    calc
      (n : ℝ) + 2 ≤ (2 : ℝ) ^ (n + 1) := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (n + 1)
        norm_num only [Nat.cast_add, Nat.cast_one, mul_one, one_add_one_eq_two] at h
        linarith
      _ ≤ (t + 2) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hexponent : (n : ℝ) + (t + 2) ^ E ≤ (t + 2) ^ (E + n + 3) := by
    calc
      (n : ℝ) + (t + 2) ^ E ≤ ((n : ℝ) + 2) * (t + 2) ^ E := by
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hpower)]
      _ ≤ (t + 2) ^ (n + 1) * (t + 2) ^ E :=
        mul_le_mul_of_nonneg_right hlinear (by positivity)
      _ = (t + 2) ^ (E + n + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (t + 2) ^ (E + n + 3) := pow_le_pow_right₀ hbase (by omega)
  calc
    ((n : ℝ) + 1) * Real.exp ((t + 2) ^ E) ≤
        Real.exp (n : ℝ) * Real.exp ((t + 2) ^ E) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (n : ℝ)) (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) + (t + 2) ^ E) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((t + 2) ^ (E + n + 3)) := Real.exp_le_exp.mpr hexponent

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedZeroLayerInitializationMassLoss
noncomputable section
namespace OAI

section

namespace Erdos3

theorem allocatedZeroLayerInitialization_denominator_bound (s D : ℕ) {r : ℝ}
    (hD : (D : ℝ) ≤ r) :
    4 * (((D + 1) * (s + 1) ^ D : ℕ) : ℝ) ≤
      Real.exp (r + 5 + r * (s + 1)) := by
  have hs : (s + 1 : ℝ) ≤ Real.exp (s + 1) :=
    (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans
      (Real.add_one_le_exp (s + 1))
  have hpow : ((s + 1 : ℕ) : ℝ) ^ D ≤ Real.exp (r * (s + 1)) := by
    calc
      _ ≤ (Real.exp (s + 1)) ^ D :=
        pow_le_pow_left₀ (by positivity)
          (by simpa only [Nat.cast_add, Nat.cast_one] using hs) D
      _ = Real.exp ((D : ℝ) * (s + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD (by positivity))
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hdim : (D + 1 : ℝ) ≤ Real.exp (r + 1) := by
    linarith [Real.add_one_le_exp (r + 1)]
  calc
    _ = (4 * (D + 1 : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ D := by push_cast; ring
    _ ≤ (Real.exp 4 * Real.exp (r + 1)) * Real.exp (r * (s + 1)) :=
      mul_le_mul (mul_le_mul hfour hdim (by positivity) (Real.exp_nonneg _))
        hpow (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem allocatedZeroLayerInitialization_mass_loss (s D : ℕ) (p r L : ℝ)
    (hD : (D : ℝ) ≤ r) :
    Real.exp (-(L + p + r + 5 + r * (s + 1))) ≤
      ((Real.exp (-p) / 4) / (((D + 1) * (s + 1) ^ D : ℕ) : ℝ)) *
        Real.exp (-L) := by
  let denominator : ℝ := (((D + 1) * (s + 1) ^ D : ℕ) : ℝ)
  have hd0 : 0 < denominator := by dsimp only [denominator]; positivity
  have hden : 4 * denominator ≤ Real.exp (r + 5 + r * (s + 1)) :=
    allocatedZeroLayerInitialization_denominator_bound s D hD
  change Real.exp (-(L + p + r + 5 + r * (s + 1))) ≤
    (Real.exp (-p) / 4 / denominator) * Real.exp (-L)
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * denominator)]
  calc
    _ ≤ Real.exp (-(L + p + r + 5 + r * (s + 1))) *
        Real.exp (r + 5 + r * (s + 1)) :=
      mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
    _ = Real.exp (-p) * Real.exp (-L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RetainedPatchCutoffChoice
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def retainedPatchCutoff (ε : ℝ) : ℕ := ⌈16 / ε⌉₊

noncomputable def retainedPatchRelativeError (ε : ℝ) : ℝ := ε / 4

theorem retainedPatchCutoffChoice_bounds {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    retainedPatchRelativeError ε ∈ Set.Icc (0 : ℝ) 1 ∧
    0 < retainedPatchCutoff ε ∧
    2 / (retainedPatchCutoff ε : ℝ) ≤ 1 / 2 ∧
    4 / (retainedPatchCutoff ε : ℝ) ≤ retainedPatchRelativeError ε ∧
    (1 + retainedPatchRelativeError ε) * (1 - ε) ≤ 1 - retainedPatchRelativeError ε ∧
    (retainedPatchCutoff ε : ℝ) ≤ 16 / ε + 1 ∧
    (retainedPatchCutoff ε : ℝ) ≤ 17 / ε := by
  have hlo : 16 / ε ≤ (retainedPatchCutoff ε : ℝ) := Nat.le_ceil _
  have hpos : 0 < retainedPatchCutoff ε := Nat.ceil_pos.mpr (by positivity)
  have hposr : (0 : ℝ) < retainedPatchCutoff ε := Nat.cast_pos.mpr hpos
  have hprod : 16 ≤ (retainedPatchCutoff ε : ℝ) * ε := (div_le_iff₀ hε).mp hlo
  have hsixteen : (16 : ℝ) ≤ retainedPatchCutoff ε :=
    ((le_div_iff₀ hε).mpr (by nlinarith)).trans hlo
  have hupp : (retainedPatchCutoff ε : ℝ) ≤ 16 / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 16 / ε)).le
  refine ⟨⟨by unfold retainedPatchRelativeError; positivity,
    by unfold retainedPatchRelativeError; linarith⟩, hpos, ?_, ?_, ?_, hupp, ?_⟩
  · apply (div_le_iff₀ hposr).mpr
    linarith
  · apply (div_le_iff₀ hposr).mpr
    unfold retainedPatchRelativeError
    nlinarith only [hprod]
  · unfold retainedPatchRelativeError
    nlinarith [sq_nonneg ε]
  · apply hupp.trans
    apply (le_div_iff₀ hε).mpr
    have hcancel : (16 / ε : ℝ) * ε = 16 := div_mul_cancel₀ _ hε.ne'
    nlinarith only [hcancel, hεone]

private theorem seventeen_le_exp_four : (17 : ℝ) ≤ Real.exp 4 := by
  have hbase : (9 / 5 : ℝ) ≤ Real.exp (4 / 5) := by
    linarith only [Real.add_one_le_exp (4 / 5 : ℝ)]
  have hpower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 5) hbase 5
  have hexp : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpower
  norm_num at hpower
  linarith

theorem retainedPatchCutoff_le_exp {ε B : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) (hinv : ε⁻¹ ≤ Real.exp B) :
    (retainedPatchCutoff ε : ℝ) ≤ Real.exp (B + 4) := by
  have hcut := (retainedPatchCutoffChoice_bounds hε hεone).2.2.2.2.2.2
  calc
    _ ≤ 17 / ε := hcut
    _ = (17 : ℝ) * ε⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp 4 * Real.exp B :=
      mul_le_mul seventeen_le_exp_four hinv (inv_nonneg.mpr hε.le) (Real.exp_nonneg _)
    _ = Real.exp (B + 4) := by rw [← Real.exp_add, add_comm]

end Erdos3

end

end OAI
end

