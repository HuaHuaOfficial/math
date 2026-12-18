import Conjectures.Erdos.ProgressionsPort.G0019
import Conjectures.Erdos.ProgressionsPort.G0020
import Conjectures.Erdos.ProgressionsPort.G0021
import Conjectures.Erdos.ProgressionsPort.G0022

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.BoxCornerMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def MissesBoxCoordinate {n : ℕ} {X : Type*} (U : (Fin n → X) → ℂ) (i : Fin n) : Prop :=
  ∀ x a, U (Function.update x i a) = U x

theorem missesBoxCoordinate_head {n : ℕ} {X : Type*}
    {U : (Fin (n + 1) → X) → ℂ} (hU : MissesBoxCoordinate U 0)
    (a b : X) (x : Fin n → X) : U (Fin.cons a x) = U (Fin.cons b x) := by
  simpa only [Fin.update_cons_zero] using hU (Fin.cons b x) a

noncomputable def boxTailPhase {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (a b : X) (x : Fin n → X) : ℂ :=
  F (Fin.cons a x) * star (F (Fin.cons b x))

noncomputable def boxTailTests {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ) (a b : X)
    (i : Fin n) (x : Fin n → X) : ℂ :=
  U i.succ (Fin.cons a x) * star (U i.succ (Fin.cons b x))

theorem boxTailTests_misses {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ i, MissesBoxCoordinate (U i) i) (a b : X) (i : Fin n) :
    MissesBoxCoordinate (boxTailTests U a b i) i := by
  intro x c
  simp only [boxTailTests, Fin.cons_update]
  rw [hU i.succ (Fin.cons a x) c, hU i.succ (Fin.cons b x) c]

theorem boxTailTests_norm {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (a b : X) (i : Fin n) (x : Fin n → X) :
    ‖boxTailTests U a b i x‖ ≤ 1 := by
  rw [boxTailTests, norm_mul, norm_star]
  exact (mul_le_mul (hU _ _) (hU _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

noncomputable def boxTestCorrelation {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin n → X) → ℂ) (U : Fin n → (Fin n → X) → ℂ) : ℂ :=
  𝔼 x, F x * ∏ i, U i x

theorem boxTestCorrelation_zero {X : Type*} [Fintype X]
    (F : (Fin 0 → X) → ℂ) (U : Fin 0 → (Fin 0 → X) → ℂ) :
    boxTestCorrelation F U = F (fun i => Fin.elim0 i) := by
  simp only [boxTestCorrelation, Fin.prod_univ_zero, mul_one, expect_empty_tuple]

noncomputable def boxPhaseMoment {X : Type*} [Fintype X] (n : ℕ)
    (F : (Fin n → X) → ℂ) : ℂ :=
  𝔼 u, 𝔼 v, iteratedBoxDifference n (fun x (_ : Unit) => F x) u v ()

theorem boxPhaseMoment_zero {X : Type*} [Fintype X] (F : (Fin 0 → X) → ℂ) :
    boxPhaseMoment 0 F = F (fun i => Fin.elim0 i) := by
  simp only [boxPhaseMoment, iteratedBoxDifference, Fintype.expect_const]

theorem boxPhaseMoment_succ {X : Type*} [Fintype X] (n : ℕ)
    (F : (Fin (n + 1) → X) → ℂ) :
    boxPhaseMoment (n + 1) F = 𝔼 a, 𝔼 b, boxPhaseMoment n (boxTailPhase F a b) := by
  rw [boxPhaseMoment, expect_two_dependent_fin_cons]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def boxCorner {n : ℕ} {X : Type*} (u v : Fin n → X) (ω : Fin n → Bool) : Fin n → X :=
  fun i => if ω i then v i else u i

def boxCornerProduct {n : ℕ} {X : Type*} (F : (Fin n → X) → ℂ) (u v : Fin n → X) : ℂ :=
  ∏ ω : Fin n → Bool, conjugationPower (booleanWeight ω) (F (boxCorner u v ω))

theorem conjugationPower_eq_if_mod (n : ℕ) (z : ℂ) :
    conjugationPower n z = if n % 2 = 0 then z else star z := by
  induction n with
  | zero => simp [conjugationPower]
  | succ n ih =>
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;>
      simp [conjugationPower, ih, Nat.add_mod, hn]

theorem boxCorner_cons_false {n : ℕ} {X : Type*} (u v : Fin (n + 1) → X) (ω : Fin n → Bool) :
    boxCorner u v (Fin.cons false ω) = Fin.cons (u 0) (boxCorner (Fin.tail u) (Fin.tail v) ω) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem boxCorner_cons_true {n : ℕ} {X : Type*} (u v : Fin (n + 1) → X) (ω : Fin n → Bool) :
    boxCorner u v (Fin.cons true ω) = Fin.cons (v 0) (boxCorner (Fin.tail u) (Fin.tail v) ω) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem boxCornerProduct_mul {n : ℕ} {X : Type*} (F G : (Fin n → X) → ℂ) (u v : Fin n → X) :
    boxCornerProduct (fun x => F x * G x) u v = boxCornerProduct F u v * boxCornerProduct G u v := by
  simp only [boxCornerProduct, map_mul, Finset.prod_mul_distrib]

theorem boxCornerProduct_star {n : ℕ} {X : Type*} (F : (Fin n → X) → ℂ) (u v : Fin n → X) :
    boxCornerProduct (fun x => star (F x)) u v = star (boxCornerProduct F u v) := by
  simp only [boxCornerProduct, conjugationPower_star, star_prod]

theorem boxCornerProduct_succ {n : ℕ} {X : Type*} (F : (Fin (n + 1) → X) → ℂ)
    (u v : Fin (n + 1) → X) :
    boxCornerProduct F u v =
      boxCornerProduct (fun x => F (Fin.cons (u 0) x)) (Fin.tail u) (Fin.tail v) *
        star (boxCornerProduct (fun x => F (Fin.cons (v 0) x)) (Fin.tail u) (Fin.tail v)) := by
  simp only [boxCornerProduct]
  rw [prod_bool_tuple_succ]
  simp only [booleanWeight_cons_false, booleanWeight_cons_true, boxCorner_cons_false,
    boxCorner_cons_true, conjugationPower, RingHom.comp_apply, starRingEnd_apply, star_prod]

theorem iteratedBoxDifference_eq_cornerProduct {X Z : Type*} (n : ℕ)
    (F : (Fin n → X) → Z → ℂ) (u v : Fin n → X) (z : Z) :
    iteratedBoxDifference n F u v z = boxCornerProduct (fun x => F x z) u v := by
  induction n with
  | zero =>
    rw [boxCornerProduct, Fintype.prod_subsingleton _ (default : Fin 0 → Bool)]
    simp only [booleanWeight, Fin.sum_univ_zero, conjugationPower, RingHom.id_apply, iteratedBoxDifference]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [iteratedBoxDifference, ih, boxCornerProduct_mul, boxCornerProduct_star, boxCornerProduct_succ]

theorem boxPhaseMoment_eq_expect_cornerProduct {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin n → X) → ℂ) :
    boxPhaseMoment n F = 𝔼 u, 𝔼 v, boxCornerProduct F u v := by
  simp only [boxPhaseMoment, iteratedBoxDifference_eq_cornerProduct]

theorem boxCorner_pair {n : ℕ} {X : Type*} (x : (Fin n × Bool) → X) (ω : Fin n → Bool) :
    boxCorner (fun i => x (i, false)) (fun i => x (i, true)) ω = fun i => x (i, ω i) := by
  funext i
  cases h : ω i <;> simp [boxCorner, h]

theorem boxCornerProduct_map {n : ℕ} {X Y : Type*} (φ : X → Y)
    (F : (Fin n → Y) → ℂ) (u v : Fin n → X) :
    boxCornerProduct (fun x => F (fun i => φ (x i))) u v =
      boxCornerProduct F (fun i => φ (u i)) (fun i => φ (v i)) := by
  unfold boxCornerProduct
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugationPower (booleanWeight ω))
  change F (fun i => φ (boxCorner u v ω i)) =
    F (boxCorner (fun i => φ (u i)) (fun i => φ (v i)) ω)
  apply congrArg F
  funext i
  cases h : ω i <;> simp [boxCorner, h]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def boxTailAmplitude {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (a : X) (x : Fin n → X) : ℂ :=
  F (Fin.cons a x) * ∏ i : Fin n, U i.succ (Fin.cons a x)

theorem boxTailAmplitude_cross {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (a b : X) (x : Fin n → X) :
    boxTailAmplitude F U a x * star (boxTailAmplitude F U b x) =
      boxTailPhase F a b x * ∏ i, boxTailTests U a b i x := by
  simp only [boxTailAmplitude, boxTailPhase, boxTailTests, star_mul, star_prod,
    Finset.prod_mul_distrib]
  ring

theorem boxTestCorrelation_head {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : MissesBoxCoordinate (U 0) 0) (base : X) :
    boxTestCorrelation F U =
      𝔼 x : Fin n → X, U 0 (Fin.cons base x) * (𝔼 a, boxTailAmplitude F U a x) := by
  rw [boxTestCorrelation, expect_dependent_fin_cons, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro a _
  rw [Fin.prod_univ_succ, missesBoxCoordinate_head hU a base x]
  unfold boxTailAmplitude
  ring

theorem boxTestCorrelation_square_le {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ x, ‖U 0 x‖ ≤ 1) (hmiss : MissesBoxCoordinate (U 0) 0) :
    ‖boxTestCorrelation F U‖ ^ 2 ≤
      (𝔼 a, 𝔼 b, boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)).re := by
  let base : X := Classical.choice inferInstance
  have h := finite_family_cauchy_schwarz_re
    (fun x : Fin n → X => U 0 (Fin.cons base x)) (boxTailAmplitude F U)
    (fun x => hU (Fin.cons base x))
  rw [← boxTestCorrelation_head F U hmiss base] at h
  simp only [one_pow, one_mul] at h
  simp_rw [boxTailAmplitude_cross] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def boxCornerAnchor {n : ℕ} {X : Type*}
    (F : (Fin n → X) → ℂ) (a z : Fin n → X) : ℂ := by
  classical
  exact ∏ ω ∈ (Finset.univ.erase (fun _ : Fin n => false)),
    conjugationPower (booleanWeight ω) (F (boxCorner z a ω))

theorem boxCornerProduct_eq_mul_anchor {n : ℕ} {X : Type*}
    (F : (Fin n → X) → ℂ) (z a : Fin n → X) :
    boxCornerProduct F z a = F z * boxCornerAnchor F a z := by
  classical
  have h := (Finset.mul_prod_erase Finset.univ
    (fun ω => conjugationPower (booleanWeight ω) (F (boxCorner z a ω)))
    (Finset.mem_univ (fun _ : Fin n => false))).symm
  have hz : boxCorner z a (fun _ => false) = z := rfl
  simpa [boxCornerProduct, boxCornerAnchor, booleanWeight, hz, conjugationPower] using h

theorem boxCornerAnchor_norm_le_one {n : ℕ} {X : Type*}
    (F : (Fin n → X) → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (a z : Fin n → X) :
    ‖boxCornerAnchor F a z‖ ≤ 1 := by
  classical
  unfold boxCornerAnchor
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro ω _
  rw [conjugationPower_eq_if_mod]
  split_ifs <;> simpa only [norm_star] using hF (boxCorner z a ω)

theorem boxCornerAnchor_map {n : ℕ} {X Y : Type*} (φ : X → Y)
    (F : (Fin n → Y) → ℂ) (a z : Fin n → X) :
    boxCornerAnchor (fun x => F (fun i => φ (x i))) a z =
      boxCornerAnchor F (fun i => φ (a i)) (fun i => φ (z i)) := by
  classical
  unfold boxCornerAnchor
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugationPower (booleanWeight ω))
  apply congrArg F
  funext i
  cases h : ω i <;> simp [boxCorner, h]

theorem boxCornerAnchor_prod_equiv {n m : ℕ} {X : Type*}
    (e : Fin m ≃ (Finset.univ.erase (fun _ : Fin n => false)))
    (F : (Fin n → X) → ℂ) (a z : Fin n → X) :
    (∏ l, conjugationPower (booleanWeight (e l).val) (F (boxCorner z a (e l).val))) =
      boxCornerAnchor F a z := by
  classical
  calc
    _ = ∏ ω : (Finset.univ.erase (fun _ : Fin n => false)),
        conjugationPower (booleanWeight ω.val) (F (boxCorner z a ω.val)) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      unfold boxCornerAnchor
      exact Finset.prod_coe_sort (Finset.univ.erase (fun _ : Fin n => false))
        (fun ω : Fin n → Bool => conjugationPower (booleanWeight ω) (F (boxCorner z a ω)))

theorem exists_box_corner_anchor_correlation {n : ℕ} {X : Type*}
    [Fintype X] [Nonempty X] (F : (Fin n → X) → ℂ) :
    ∃ a : Fin n → X, (boxPhaseMoment n F).re ≤
      ‖𝔼 z : Fin n → X, F z * boxCornerAnchor F a z‖ := by
  have hm : boxPhaseMoment n F =
      𝔼 a : Fin n → X, 𝔼 z : Fin n → X, F z * boxCornerAnchor F a z := by
    rw [boxPhaseMoment_eq_expect_cornerProduct, Finset.expect_comm]
    simp_rw [boxCornerProduct_eq_mul_anchor]
  have hmean : (boxPhaseMoment n F).re =
      𝔼 a : Fin n → X, (𝔼 z : Fin n → X, F z * boxCornerAnchor F a z).re := by
    rw [hm, expect_re]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean.le
  exact ⟨a, ha.trans (Complex.re_le_norm _)⟩

theorem exists_true_of_ne_false {n : ℕ} {ω : Fin n → Bool}
    (h : ω ≠ fun _ => false) : ∃ k, ω k = true := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine ⟨k, ?_⟩
  cases he : ω k <;> simp_all

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem boxTest_cauchySchwarz {X : Type*} [Fintype X] [Nonempty X] (n : ℕ) :
    ∀ (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ),
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i, MissesBoxCoordinate (U i) i) →
      ‖boxTestCorrelation F U‖ ^ (2 ^ (n + 1)) ≤ (boxPhaseMoment (n + 1) F).re := by
  induction n with
  | zero =>
    intro F U hU hmiss
    simpa only [Nat.zero_add, pow_one, boxPhaseMoment_succ,
      boxPhaseMoment_zero, boxTestCorrelation_zero] using
      boxTestCorrelation_square_le F U (hU 0) (hmiss 0)
  | succ n ih =>
    intro F U hU hmiss
    have hr : (𝔼 a, 𝔼 b, boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)).re ≤
        𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖ := by
      simp only [expect_re]
      apply Finset.expect_le_expect
      intro a _
      apply Finset.expect_le_expect
      intro b _
      exact Complex.re_le_norm _
    have hcs := (boxTestCorrelation_square_le F U (hU 0) (hmiss 0)).trans hr
    calc
      _ = (‖boxTestCorrelation F U‖ ^ 2) ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega
      _ ≤ (𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖) ^
          (2 ^ (n + 1)) := pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ 𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖ ^
          (2 ^ (n + 1)) := expect_double_pow_two_pow_le (n + 1) _ (fun _ _ => norm_nonneg _)
      _ ≤ 𝔼 a, 𝔼 b, (boxPhaseMoment (n + 1) (boxTailPhase F a b)).re := by
        apply Finset.expect_le_expect
        intro a _
        apply Finset.expect_le_expect
        intro b _
        exact ih _ _ (boxTailTests_norm U hU a b) (boxTailTests_misses U hmiss a b)
      _ = _ := by rw [boxPhaseMoment_succ]; simp only [expect_re]

theorem boxTest_cauchySchwarz_of_pos {X : Type*} [Fintype X] [Nonempty X] {h : ℕ}
    (hh : 0 < h) (F : (Fin h → X) → ℂ) (U : Fin h → (Fin h → X) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (U i) i) :
    ‖boxTestCorrelation F U‖ ^ (2 ^ h) ≤ (boxPhaseMoment h F).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  exact boxTest_cauchySchwarz n F U hU hmiss

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def assignedBoxTest {n : ℕ} {S X : Type*} [Fintype S]
    (assignment : S → Fin n) (U : S → (Fin n → X) → ℂ)
    (i : Fin n) (x : Fin n → X) : ℂ :=
  ∏ s, if assignment s = i then U s x else 1

theorem assignedBoxTest_prod {n : ℕ} {S X : Type*} [Fintype S]
    (assignment : S → Fin n) (U : S → (Fin n → X) → ℂ) (x : Fin n → X) :
    (∏ i, assignedBoxTest assignment U i x) = ∏ s, U s x := by
  unfold assignedBoxTest
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s _
  simp

theorem assignedBoxTest_norm {n : ℕ} {S X : Type*} [Fintype S]
    (assignment : S → Fin n) (U : S → (Fin n → X) → ℂ)
    (hU : ∀ s x, ‖U s x‖ ≤ 1) (i : Fin n) (x : Fin n → X) :
    ‖assignedBoxTest assignment U i x‖ ≤ 1 := by
  rw [assignedBoxTest, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro s _
  split_ifs
  · exact hU s x
  · simp only [norm_one, le_refl]

theorem assignedBoxTest_misses {n : ℕ} {S X : Type*} [Fintype S]
    (assignment : S → Fin n) (U : S → (Fin n → X) → ℂ)
    (hU : ∀ s, MissesBoxCoordinate (U s) (assignment s)) (i : Fin n) :
    MissesBoxCoordinate (assignedBoxTest assignment U i) i := by
  intro x a
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : assignment s = i
  · simp only [hs, ite_true]
    simpa only [hs] using hU s x a
  · simp only [hs, ite_false]

theorem assigned_site_cauchySchwarz {h : ℕ} {S X : Type*}
    [Fintype S] [Fintype X] [Nonempty X] (hh : 0 < h)
    (F : (Fin h → X) → ℂ) (assignment : S → Fin h)
    (U : S → (Fin h → X) → ℂ) (hU : ∀ s x, ‖U s x‖ ≤ 1)
    (hmiss : ∀ s, MissesBoxCoordinate (U s) (assignment s)) :
    ‖𝔼 x, F x * ∏ s, U s x‖ ^ (2 ^ h) ≤ (boxPhaseMoment h F).re := by
  have hc := boxTest_cauchySchwarz_of_pos hh F (assignedBoxTest assignment U)
    (assignedBoxTest_norm assignment U hU) (assignedBoxTest_misses assignment U hmiss)
  simpa only [boxTestCorrelation, assignedBoxTest_prod] using hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def boxPairEquiv (n : ℕ) (X : Type*) :
    ((Fin n × Bool) → X) ≃ ((Fin n → X) × (Fin n → X)) where
  toFun x := (fun i => x (i, false), fun i => x (i, true))
  invFun u := fun p => if p.2 then u.2 p.1 else u.1 p.1
  left_inv x := by
    funext p
    rcases p with ⟨i, b⟩
    cases b <;> rfl
  right_inv u := by
    rcases u with ⟨u, v⟩
    rfl

theorem integerBox_cornerProduct_mean (n N : ℕ) [NeZero N] (F : (Fin n → ℤ) → ℂ) :
    (𝔼 x ∈ integerBox (fun _ : Fin n × Bool => N),
      boxCornerProduct F (fun i => x (i, false)) (fun i => x (i, true))) =
      boxPhaseMoment n (fun x : Fin n → ZMod N => F (fun i => (x i).val)) := by
  rw [integerBox_expect_eq_zmod, boxPhaseMoment_eq_expect_cornerProduct]
  have hmap (u v : Fin n → ZMod N) :
      boxCornerProduct (fun x => F (fun i => ((x i).val : ℤ))) u v =
        boxCornerProduct F (fun i => ((u i).val : ℤ)) (fun i => ((v i).val : ℤ)) :=
    boxCornerProduct_map (fun z : ZMod N => (z.val : ℤ)) F u v
  simp_rw [hmap]
  calc
    _ = 𝔼 u : (Fin n → ZMod N) × (Fin n → ZMod N),
        boxCornerProduct F (fun i => (u.1 i).val) (fun i => (u.2 i).val) := by
      apply Fintype.expect_equiv (boxPairEquiv n (ZMod N))
      intro x
      rfl
    _ = _ := expect_prod_split _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxDifferenceSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

theorem additiveBoxDifference_map {X Y Z R : Type*} [AddGroup R] (n : ℕ) :
    ∀ (f : Fin n → X → Y) (F : (Fin n → Y) → Z → R)
      (u v : Fin n → X) (z : Z),
      additiveBoxDifference n (fun x t => F (fun i => f i (x i)) t) u v z =
        additiveBoxDifference n F (fun i => f i (u i)) (fun i => f i (v i)) z := by
  induction n with
  | zero =>
    intro f F u v z
    simp only [additiveBoxDifference]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro f F u v z
    have hcons (a : X) (x : Fin n → X) :
        (fun i => f i ((Fin.cons a x : Fin (n + 1) → X) i)) =
          (Fin.cons (f 0 a) (fun i : Fin n => f i.succ (x i)) : Fin (n + 1) → Y) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [additiveBoxDifference]
    simp_rw [hcons]
    exact ih (fun i => f i.succ)
      (fun y t => F (Fin.cons (f 0 (u 0)) y) t - F (Fin.cons (f 0 (v 0)) y) t)
      (Fin.tail u) (Fin.tail v) z

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DiagonalTensorPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def tensorDiagonalPolynomial {I R : Type*} [Fintype I] [CommSemiring R]
    {h : ℕ} (θ : (Fin h → I) → R) : MvPolynomial I R :=
  ∑ j : Fin h → I, MvPolynomial.C (θ j) * ∏ i, MvPolynomial.X (j i)

theorem tensorDiagonalPolynomial_eval {I R : Type*} [Fintype I] [CommSemiring R]
    {h : ℕ} (θ : (Fin h → I) → R) (w : I → R) :
    MvPolynomial.eval w (tensorDiagonalPolynomial θ) = ∑ j, θ j * ∏ i, w (j i) := by
  simp [tensorDiagonalPolynomial]

theorem tensorDiagonalPolynomial_add {I R : Type*} [Fintype I] [CommSemiring R]
    {h : ℕ} (θ ψ : (Fin h → I) → R) :
    tensorDiagonalPolynomial (fun j => θ j + ψ j) =
      tensorDiagonalPolynomial θ + tensorDiagonalPolynomial ψ := by
  simp [tensorDiagonalPolynomial, add_mul, Finset.sum_add_distrib]

theorem tensorDiagonalPolynomial_mul {I R : Type*} [Fintype I] [CommSemiring R]
    {h : ℕ} (c : R) (θ : (Fin h → I) → R) :
    tensorDiagonalPolynomial (fun j => c * θ j) = MvPolynomial.C c * tensorDiagonalPolynomial θ := by
  simp [tensorDiagonalPolynomial, Finset.mul_sum, mul_assoc]

theorem tensorDiagonalPolynomial_map {I R S : Type*} [Fintype I]
    [CommSemiring R] [CommSemiring S] {h : ℕ} (f : R →+* S) (θ : (Fin h → I) → R) :
    MvPolynomial.map f (tensorDiagonalPolynomial θ) = tensorDiagonalPolynomial (fun j => f (θ j)) := by
  simp [tensorDiagonalPolynomial]

theorem tensorDiagonalPolynomial_eq_sum_monomial {I : Type*} [Fintype I]
    {h : ℕ} (θ : (Fin h → I) → ℝ) :
    tensorDiagonalPolynomial θ = ∑ j, MvPolynomial.monomial (productBlockExponent j) (θ j) := by
  simp only [tensorDiagonalPolynomial, productBlockExponent_monomial]

theorem tensorDiagonalPolynomial_multilinear_eval {I R : Type*} [Fintype I]
    [DecidableEq I] [CommRing R] {h : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin h => I → R) R) (w : I → R) :
    MvPolynomial.eval w
      (tensorDiagonalPolynomial (fun j => F (fun i => Pi.single (j i) (1 : R)))) = F (fun _ => w) := by
  rw [tensorDiagonalPolynomial_eval]
  exact (multilinear_diagonal_expansion F w).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RawPolynomialReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem rawProductArrayPolynomial_of_coefficients {D K : Type*}
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (p : D → MvPolynomial K ℝ) (principal : ∀ d, B d → Fin (h d) → K)
    (hinj : ∀ d, Function.Injective (fun b => productBlockExponent (principal d b)))
    (hzero : ∀ d b, productBlockExponent (principal d b) ≠ 0) (d : D) :
    rawProductArrayPolynomial h
      (fun e => nonprincipalSupport (p e) (fun b => productBlockExponent (principal e b)))
      (fun _ n => n) principal
      (fun e b => (p e).coeff (productBlockExponent (principal e b)))
      (fun e n => (p e).coeff n) (fun e => (p e).coeff 0) d = p d := by
  simpa only [rawProductArrayPolynomial, productBlockExponent_monomial] using
    (polynomial_coefficient_split_principal (p d)
      (fun b => productBlockExponent (principal d b)) (hinj d) (hzero d)).symm

theorem canonicalRawPolynomial_of_coefficients {D G : Type*}
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (p : D → MvPolynomial (SamplerTupleIndex G B h) ℝ) (d : D) :
    rawProductArrayPolynomial h
      (fun e => nonprincipalSupport (p e) (canonicalPrincipalExponent h e))
      (fun _ n => n) (fun e b v => .inr ⟨e, b, v⟩)
      (fun e b => (p e).coeff (canonicalPrincipalExponent h e b))
      (fun e n => (p e).coeff n) (fun e => (p e).coeff 0) d = p d :=
  rawProductArrayPolynomial_of_coefficients h p _
    (fun e => canonicalPrincipalExponent_injective h e (hh e))
    (fun e => canonicalPrincipalExponent_ne_zero h e (hh e)) d

theorem canonicalRawJet_of_coefficients {D G α : Type*} [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (p : D → MvPolynomial (SamplerTupleIndex G B h) ℝ) (sets : ∀ d, O d → Finset α)
    (Q : D → ℝ) (tuple : Finset α → SamplerTupleIndex G B h → ℝ) (o : Σ d, O d) :
    rawProductArrayJet h sets
      (fun e => nonprincipalSupport (p e) (canonicalPrincipalExponent h e))
      (fun _ n => n) (fun e b v => .inr ⟨e, b, v⟩)
      (fun e b => (p e).coeff (canonicalPrincipalExponent h e b))
      (fun e n => (p e).coeff n) (fun e => (p e).coeff 0) Q tuple o =
      booleanCoefficient (fun vertex => MvPolynomial.eval (tuple vertex) (p o.1))
        (sets o.1 o.2) / Q o.1 := by
  rw [rawProductArrayJet_polynomial, canonicalRawPolynomial_of_coefficients h hh]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.InactivePrincipalLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def inactivePrincipalPMF (K q : ℕ) : PMF ℤ :=
  PMF.pure (inactivePrincipalCoefficient K q)

theorem inactivePrincipalPMF_support {K q : ℕ} {k : ℤ}
    (hk : k ∈ (inactivePrincipalPMF K q).support) : k = inactivePrincipalCoefficient K q := by
  simpa only [inactivePrincipalPMF, PMF.support_pure, Set.mem_singleton_iff] using hk

theorem inactivePrincipal_scaled_upper {h K q : ℕ} (hh : 0 < h) (hK : 0 < K) (hq : 0 < q) :
    |(inactivePrincipalCoefficient K q : ℝ)| * (inactiveSideLength h K q : ℝ) ^ h / K ≤ 1 / (q : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hlarge : 2 * q ≤ K
  · rw [inactivePrincipal_large hlarge, Int.cast_one, abs_one, one_mul]
    have hb : q * inactiveSideLength h K q ^ h ≤ K := by
      calc
        _ ≤ q * (K / q) := Nat.mul_le_mul_left q (inactiveSideLength_power hh hlarge)
        _ ≤ K := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self K q
    have hbr : (q : ℝ) * (inactiveSideLength h K q : ℝ) ^ h ≤ K := by exact_mod_cast hb
    apply (div_le_div_iff₀ hKr hqr).mpr
    nlinarith
  · rw [inactivePrincipal_small (lt_of_not_ge hlarge), Int.cast_zero, abs_zero, zero_mul, zero_div]
    positivity

theorem inactivePrincipal_scaled_lower {h K q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (hlarge : 2 * q ≤ K) :
    1 / ((q : ℝ) * 2 ^ h) <
      |(inactivePrincipalCoefficient K q : ℝ)| * (inactiveSideLength h K q : ℝ) ^ h / K := by
  have hK : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [inactivePrincipal_large hlarge, Int.cast_one, abs_one, one_mul]
  have hb : (K : ℝ) < (q : ℝ) * 2 ^ h * (inactiveSideLength h K q : ℝ) ^ h := by
    exact_mod_cast inactiveSideLength_lower_power hh hq hlarge
  apply (div_lt_div_iff₀ (by positivity) hKr).mpr
  nlinarith

theorem inactivePrincipal_block_bound {V : Type*} {h K q : ℕ}
    (hh : 0 < h) (hK : 0 < K) (hq : 0 < q) (principal : Fin h → V) (T : V → ℝ)
    (hT : ∀ j, T (principal j) = (inactiveSideLength h K q : ℝ)) {k : ℤ}
    (hk : k ∈ (inactivePrincipalPMF K q).support) :
    |(k : ℝ) / K| * monomialScale T (productBlockExponent principal) ≤ 1 / (q : ℝ) := by
  rw [inactivePrincipalPMF_support hk, monomialScale_productBlockExponent]
  simp_rw [hT]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_div,
    abs_of_pos (show (0 : ℝ) < K by exact_mod_cast hK)]
  have hb := inactivePrincipal_scaled_upper hh hK hq
  convert hb using 1
  ring

noncomputable def inactiveDenominator (γ : ℝ) : ℕ := max 1 ⌈γ⁻¹⌉₊

theorem inactiveDenominator_pos (γ : ℝ) : 0 < inactiveDenominator γ :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem inactiveDenominator_bound {γ : ℝ} (hγ : 0 < γ) : 1 / (inactiveDenominator γ : ℝ) ≤ γ := by
  have hq : (0 : ℝ) < inactiveDenominator γ := by exact_mod_cast inactiveDenominator_pos γ
  have hceil : γ⁻¹ ≤ (inactiveDenominator γ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈γ⁻¹⌉₊))
  have hb := mul_le_mul_of_nonneg_left hceil hγ.le
  rw [mul_inv_cancel₀ hγ.ne'] at hb
  exact (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hb)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FixedSupportRawArray
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def fixedNonprincipalExponents {K J : Type*} [Fintype J]
    (S : Finset (K →₀ ℕ)) (principal : J → K →₀ ℕ) : Finset (K →₀ ℕ) := by
  classical
  exact S \ insert 0 (Finset.univ.image principal)

theorem monomialArrayPolynomial_support_subset {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) :
    ∀ ⦃m⦄, m ∈ (monomialArrayPolynomial e a).support → m ∈ Set.range e := by
  intro m hm
  by_contra hn
  have hz := monomialArrayPolynomial_coeff_zero_of_not_mem e a m
    (fun j hj => hn ⟨j, hj⟩)
  exact (MvPolynomial.mem_support_iff.mp hm) hz

theorem polynomial_coefficient_split_principal_on {K J : Type*} [Fintype J]
    (p : MvPolynomial K ℝ) (S : Finset (K →₀ ℕ)) (hS : p.support ⊆ S)
    (principal : J → K →₀ ℕ) (hinj : Function.Injective principal) (hzero : ∀ j, principal j ≠ 0) :
    p = MvPolynomial.C (p.coeff 0) +
      (∑ j, MvPolynomial.monomial (principal j) (p.coeff (principal j))) +
      ∑ n ∈ fixedNonprincipalExponents S principal, MvPolynomial.monomial n (p.coeff n) := by
  classical
  unfold fixedNonprincipalExponents
  have hsub : nonprincipalSupport p principal ⊆ S \ insert 0 (Finset.univ.image principal) :=
    Finset.sdiff_subset_sdiff hS (Finset.Subset.refl _)
  have hsum : (∑ n ∈ nonprincipalSupport p principal, MvPolynomial.monomial n (p.coeff n)) =
      ∑ n ∈ S \ insert 0 (Finset.univ.image principal), MvPolynomial.monomial n (p.coeff n) := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hns : n ∉ p.support := by
      intro hp
      exact hnot (Finset.mem_sdiff.mpr ⟨hp, (Finset.mem_sdiff.mp hn).2⟩)
    simp only [MvPolynomial.notMem_support_iff.mp hns, map_zero]
  rw [← hsum]
  exact polynomial_coefficient_split_principal p principal hinj hzero

theorem rawProductArrayPolynomial_of_support {D K : Type*}
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (p : D → MvPolynomial K ℝ) (S : D → Finset (K →₀ ℕ)) (hS : ∀ d, (p d).support ⊆ S d)
    (principal : ∀ d, B d → Fin (h d) → K)
    (hinj : ∀ d, Function.Injective (fun b => productBlockExponent (principal d b)))
    (hzero : ∀ d b, productBlockExponent (principal d b) ≠ 0) (d : D) :
    rawProductArrayPolynomial h
      (fun d => fixedNonprincipalExponents (S d) (fun b => productBlockExponent (principal d b)))
      (fun _ n => n) principal
      (fun d b => (p d).coeff (productBlockExponent (principal d b)))
      (fun d n => (p d).coeff n) (fun d => (p d).coeff 0) d = p d := by
  classical
  simpa only [rawProductArrayPolynomial, productBlockExponent_monomial] using
    (polynomial_coefficient_split_principal_on (p d) (S d) (hS d)
      (fun b => productBlockExponent (principal d b)) (hinj d) (hzero d)).symm

theorem canonicalRawJet_of_support {D G α : Type*} [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (p : D → MvPolynomial (SamplerTupleIndex G B h) ℝ)
    (S : D → Finset (SamplerTupleIndex G B h →₀ ℕ)) (hS : ∀ d, (p d).support ⊆ S d)
    (sets : ∀ d, O d → Finset α) (Q : D → ℝ)
    (tuple : Finset α → SamplerTupleIndex G B h → ℝ) (o : Σ d, O d) :
    rawProductArrayJet h sets
      (fun d => fixedNonprincipalExponents (S d) (canonicalPrincipalExponent h d))
      (fun _ n => n) (fun d b v => .inr ⟨d, b, v⟩)
      (fun d b => (p d).coeff (canonicalPrincipalExponent h d b))
      (fun d n => (p d).coeff n) (fun d => (p d).coeff 0) Q tuple o =
      booleanCoefficient (fun vertex => MvPolynomial.eval (tuple vertex) (p o.1)) (sets o.1 o.2)/Q o.1 := by
  rw [rawProductArrayJet_polynomial]
  exact congrArg (fun f => booleanCoefficient (fun vertex => MvPolynomial.eval (tuple vertex) f)
    (sets o.1 o.2)/Q o.1) (rawProductArrayPolynomial_of_support h p S hS _
    (fun d => canonicalPrincipalExponent_injective h d (hh d))
    (fun d => canonicalPrincipalExponent_ne_zero h d (hh d)) o.1)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteKernelRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Topology
open scoped BigOperators

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (C : G →+ H) [Fintype C.ker]

noncomputable def finiteFiberAverage (f : G → ℝ) (x : G) : ℝ :=
  (Fintype.card C.ker : ℝ)⁻¹ * ∑ k : C.ker, f (x + k.val)

theorem finiteFiberAverage_eq_of_map_eq (f : G → ℝ) {x y : G} (hxy : C x = C y) :
    finiteFiberAverage C f x = finiteFiberAverage C f y := by
  classical
  have hk : x - y ∈ C.ker := by
    change C (x - y) = 0
    rw [map_sub, hxy, sub_self]
  unfold finiteFiberAverage
  congr 1
  apply Fintype.sum_equiv (Equiv.addLeft (⟨x - y, hk⟩ : C.ker))
  intro k
  congr 1
  change x + k.val = y + (x - y + k.val)
  abel

theorem finiteFiberAverage_integral_uniform
    [MeasurableSpace C.ker] [MeasurableSingletonClass C.ker] (f : G → ℝ) (x : G) :
    (∫ k : C.ker, f (x + k.val) ∂(PMF.uniformOnFinite C.ker).toMeasure) =
      finiteFiberAverage C f x := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOnFinite_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum, finiteFiberAverage]

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem finiteFiberAverage_continuous {f : G → ℝ} (hf : Continuous f) :
    Continuous (finiteFiberAverage C f) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro k _
  exact hf.comp (continuous_id.add continuous_const)

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
theorem finiteFiberAverage_norm_le (f : G → ℝ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : G) :
    ‖finiteFiberAverage C f x‖ ≤ B := by
  have hn : (0 : ℝ) < Fintype.card C.ker := by exact_mod_cast Fintype.card_pos
  rw [finiteFiberAverage, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (Fintype.card C.ker : ℝ)⁻¹ * ∑ _k : C.ker, B :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hf _)))
        (inv_nonneg.mpr hn.le)
    _ = B := by simp [hn.ne']

theorem finiteFiberAverage_factor [CompactSpace G] [TopologicalSpace H] [T2Space H]
    (hC : Continuous C) (hCs : Function.Surjective C) {f : G → ℝ} (hf : Continuous f) :
    ∃ g : H → ℝ, Continuous g ∧ ∀ x, g (C x) = finiteFiberAverage C f x := by
  let e : ContinuousMap G H := ⟨C, hC⟩
  have hq : IsQuotientMap e := IsQuotientMap.of_surjective_continuous hCs hC
  let a : ContinuousMap G ℝ := ⟨finiteFiberAverage C f, finiteFiberAverage_continuous C hf⟩
  have hfac : Function.FactorsThrough a e :=
    fun _ _ hxy => finiteFiberAverage_eq_of_map_eq C f hxy
  let g := hq.lift a hfac
  refine ⟨g, g.continuous, ?_⟩
  intro x
  exact DFunLike.congr_fun (hq.lift_comp a hfac) x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {G H X : Type*} [AddCommGroup G] [AddCommGroup H]
variable [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
variable (C : G →+ H) [Fintype C.ker]

theorem finiteFiberAverage_integral_of_invariant
    (μ : Measure G) [IsFiniteMeasure μ]
    (hμ : ∀ k : C.ker, μ.map (fun x => x + k.val) = μ)
    (f : G → ℝ) (hf : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, finiteFiberAverage C f x ∂μ) = ∫ x, f x ∂μ := by
  have hi (k : C.ker) : Integrable (fun x => f (x + k.val)) μ :=
    Integrable.of_bound (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      B (ae_of_all μ (fun x => hB _))
  have he (k : C.ker) : (∫ x, f (x + k.val) ∂μ) = ∫ x, f x ∂μ := by
    have hm : Measurable (fun x : G => x + k.val) :=
      (continuous_id.add continuous_const).measurable
    have h := integral_map hm.aemeasurable
      (hf.aestronglyMeasurable (μ := μ.map (fun x => x + k.val)))
    rw [hμ k] at h
    exact h.symm
  unfold finiteFiberAverage
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi k)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card C.ker : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

variable [T2Space G] [MeasurableSpace X] [MeasurableAdd₂ G]

noncomputable def finiteKernelLiftLaw (ρ : Measure X) (s : X → G) : Measure G :=
  (ρ.prod (PMF.uniformOnFinite C.ker).toMeasure).map (fun p => s p.1 + p.2.val)

omit [IsTopologicalAddGroup G] in
theorem finiteKernelLiftLaw_integral (ρ : Measure X) [IsFiniteMeasure ρ]
    (s : X → G) (hs : Measurable s) (f : G → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ y, f y ∂finiteKernelLiftLaw C ρ s) = ∫ x, finiteFiberAverage C f (s x) ∂ρ := by
  have hL : Measurable (fun p : X × C.ker => s p.1 + p.2.val) :=
    (hs.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd)
  have hi : Integrable (fun p : X × C.ker => f (s p.1 + p.2.val))
      (ρ.prod (PMF.uniformOnFinite C.ker).toMeasure) :=
    Integrable.of_bound (hf.comp hL).aestronglyMeasurable B (ae_of_all _ (fun p => hB _))
  rw [finiteKernelLiftLaw, integral_map hL.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi]
  exact integral_congr_ae (ae_of_all ρ (fun x => finiteFiberAverage_integral_uniform C f (s x)))

theorem finiteKernelLiftLaw_eq [CompactSpace G] [HasOuterApproxClosed G]
    [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (hC : Continuous C) (hCs : Function.Surjective C)
    (μ : Measure G) [IsFiniteMeasure μ]
    (hμ : ∀ k : C.ker, μ.map (fun x => x + k.val) = μ)
    (ρ : Measure X) [IsFiniteMeasure ρ] (s : X → G) (hs : Measurable s)
    (hbase : ρ.map (C ∘ s) = μ.map C) :
    finiteKernelLiftLaw C ρ s = μ := by
  let _ : IsFiniteMeasure (finiteKernelLiftLaw C ρ s) := by
    unfold finiteKernelLiftLaw
    infer_instance
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  obtain ⟨g, hgc, hg⟩ := finiteFiberAverage_factor C hC hCs φ.continuous
  calc
    (∫ y, φ y ∂finiteKernelLiftLaw C ρ s) =
        ∫ x, finiteFiberAverage C φ (s x) ∂ρ :=
      finiteKernelLiftLaw_integral C ρ s hs φ φ.continuous.measurable φ.norm_coe_le_norm
    _ = ∫ x, g (C (s x)) ∂ρ := by simp_rw [hg]
    _ = ∫ y, g y ∂ρ.map (C ∘ s) :=
      (integral_map (hC.measurable.comp hs).aemeasurable hgc.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂μ.map C := by rw [hbase]
    _ = ∫ x, g (C x) ∂μ := integral_map hC.measurable.aemeasurable hgc.aestronglyMeasurable
    _ = ∫ x, finiteFiberAverage C φ x ∂μ := by simp_rw [hg]
    _ = ∫ x, φ x ∂μ :=
      finiteFiberAverage_integral_of_invariant C μ hμ φ φ.continuous φ.norm_coe_le_norm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Classical

theorem uniformPMF_map_equiv {R S : Type*} [Fintype R] [Fintype S]
    [Nonempty R] [Nonempty S] (e : R ≃ S) :
    (PMF.uniformOnFinite R).map e = PMF.uniformOnFinite S := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [pmf_map_injective_at _ e e.injective, PMF.uniformOnFinite_apply,
    PMF.uniformOnFinite_apply, Fintype.card_congr e]

theorem finiteKernelLiftLaw_relabel {G H X R : Type*}
    [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] [MeasurableSpace X]
    (C : G →+ H) [Fintype C.ker] [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (e : R ≃ C.ker) (ρ : Measure X) [SFinite ρ]
    (s : X → G) (hs : Measurable s) :
    (ρ.prod (PMF.uniformOnFinite R).toMeasure).map
        (fun p => s p.1 + (e p.2).val) = finiteKernelLiftLaw C ρ s := by
  have he : Measurable e := measurable_of_finite _
  have hm : (PMF.uniformOnFinite R).toMeasure.map e =
      (PMF.uniformOnFinite C.ker).toMeasure := by
    rw [PMF.toMeasure_map e _ he, uniformPMF_map_equiv]
  have hp : ρ.prod (PMF.uniformOnFinite C.ker).toMeasure =
      (ρ.prod (PMF.uniformOnFinite R).toMeasure).map (Prod.map id e) := by
    rw [← hm, ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id]
  rw [finiteKernelLiftLaw, hp, Measure.map_map]
  · rfl
  · exact (hs.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd)
  · exact measurable_id.prodMap he

theorem finiteKernelLiftLaw_basisResidues {E I X : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype I]
    (Γ : AddSubgroup E) (b : Module.Basis I ℤ Γ)
    [TopologicalSpace (E ⧸ Γ)] [T2Space (E ⧸ Γ)]
    [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [MeasurableAdd₂ (E ⧸ Γ)]
    [MeasurableSpace X] (d : ℕ) [NeZero d]
    [Fintype (quotientIntegerCover Γ d).ker]
    (ρ : Measure X) [SFinite ρ] (s : X → E ⧸ Γ) (hs : Measurable s) :
    (ρ.prod (PMF.uniformOnFinite (I → ZMod d)).toMeasure).map
        (fun p => s p.1 + (coverKernelBasisEquiv Γ b d (Nat.pos_of_ne_zero (NeZero.ne d)) p.2).val) =
      finiteKernelLiftLaw (quotientIntegerCover Γ d) ρ s :=
  finiteKernelLiftLaw_relabel _ (coverKernelBasisEquiv Γ b d _).toEquiv ρ s hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {G H X : Type*} [AddCommGroup G] [AddCommGroup H]
variable [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [CompactSpace G] [HasOuterApproxClosed G]
variable [MeasurableAdd₂ G]
variable [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
variable [MeasurableSpace X] (C : G →+ H) [Fintype C.ker]

theorem finiteKernelLift_density (hC : Continuous C) (hCs : Function.Surjective C)
    (μ : Measure G) [μ.IsAddLeftInvariant] (ν : Measure H)
    (hmp : MeasurePreserving C μ ν)
    (D : H → ℝ) (hD : Measurable D) (hi : Integrable D ν) (h0 : ∀ y, 0 ≤ D y)
    (ρ : Measure X) [IsFiniteMeasure ρ] (s : X → G) (hs : Measurable s)
    (hbase : ρ.map (C ∘ s) = realDensityMeasure ν D) :
    finiteKernelLiftLaw C ρ s = realDensityMeasure μ (fun x => D (C x)) := by
  have hci : Integrable (fun x => D (C x)) μ := hmp.integrable_comp_of_integrable hi
  let _ := realDensityMeasure_finite μ (fun x => D (C x)) hci (fun x => h0 _)
  refine finiteKernelLiftLaw_eq C hC hCs (realDensityMeasure μ (fun x => D (C x)))
    ?_ ρ s hs ?_
  · intro k
    rw [realDensityMeasure_map_add_right]
    congr 1
    funext x
    rw [map_sub, show C k.val = 0 from k.property, sub_zero]
  · rw [measurePreserving_realDensity_map μ ν C hmp D hD hi h0]
    exact hbase

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem realDensityMeasure_indicator_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) :
    realDensityMeasure μ (S.indicator (fun _ => (1 : ℝ))) = μ.restrict S := by
  have he : (fun x => ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x)) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [realDensityMeasure, he]
  exact withDensity_indicator_one hS

theorem finiteKernelLift_restrict {G H X : Type*}
    [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [CompactSpace G] [HasOuterApproxClosed G] [MeasurableAdd₂ G]
    [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace X] (C : G →+ H) [Fintype C.ker]
    (hC : Continuous C) (hCs : Function.Surjective C)
    (μ : Measure G) [μ.IsAddLeftInvariant] (ν : Measure H) [IsFiniteMeasure ν]
    (hmp : MeasurePreserving C μ ν) {S : Set H} (hS : MeasurableSet S)
    (ρ : Measure X) [IsFiniteMeasure ρ] (s : X → G) (hs : Measurable s)
    (hbase : ρ.map (C ∘ s) = ν.restrict S) :
    finiteKernelLiftLaw C ρ s = μ.restrict (C ⁻¹' S) := by
  have hb : ρ.map (C ∘ s) = realDensityMeasure ν (S.indicator (fun _ => (1 : ℝ))) := by
    rw [realDensityMeasure_indicator_one ν hS]
    exact hbase
  have he : (fun x => S.indicator (fun _ => (1 : ℝ)) (C x)) =
      (C ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : C x ∈ S <;> simp [hx]
  rw [finiteKernelLift_density C hC hCs μ ν hmp _ (measurable_const.indicator hS)
    ((integrable_const (1 : ℝ)).indicator hS)
    (fun x => by by_cases hx : x ∈ S <;> simp [hx]) ρ s hs hb,
    he, realDensityMeasure_indicator_one μ (hS.preimage hC.measurable)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HaarShiftImage
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem haarShiftDensity_map_eq {T G Y : Type*} [MeasurableSpace T] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Y]
    (μ : Measure G) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] (z : T → G) (hz : Measurable z)
    (f : G → ℝ) (hfm : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (π : G → Y) (hπ : Measurable π) (hinv : ∀ t x, π (x + z t) = π x) :
    (realDensityMeasure μ (haarShiftDensity ν z f)).map π = (realDensityMeasure μ f).map π := by
  let _ := realDensityMeasure_probability μ f hfi hf0 hmass
  have hU : Measurable (fun p : T × G => p.2 + z p.1) :=
    measurable_snd.add (hz.comp measurable_fst)
  rw [← haarShiftDensity_image_law μ ν hz hfm hfi hf0 hmass,
    Measure.map_map hπ hU]
  have he : (π ∘ fun p : T × G => p.2 + z p.1) = π ∘ Prod.snd := by
    funext p
    exact hinv p.1 p.2
  rw [he, ← Measure.map_map hπ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BlockCubeDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

def blockCubeDomain (B F α : Type*) [Fintype B] [Fintype F] [Fintype α] [DecidableEq α] :
    Set (BlockParameter B F α → ℝ) :=
  (blockCubeFlatten B F α).symm ⁻¹' scalarCubeProductDomain (B × F) α

theorem blockCubeDomain_measurable (B F α : Type*) [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] : MeasurableSet (blockCubeDomain B F α) :=
  (MeasurableSet.univ_pi (fun _ => (scalarCubeDomain_isOpen α).measurableSet)).preimage
    (blockCubeFlatten B F α).symm.continuous.measurable

theorem blockCubeDomain_box {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] {a : BlockParameter B F α → ℝ} (ha : a ∈ blockCubeDomain B F α)
    (z : BlockParameter B F α) : |a z| ≤ 1 := by
  have h := blockCubeFlatten_box ha z
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

theorem blockCubeDomain_volume_ne_top (B F α : Type*) [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] : volume (blockCubeDomain B F α) ≠ ⊤ := by
  have hb : blockCubeDomain B F α ⊆ Metric.closedBall (0 : BlockParameter B F α → ℝ) 1 := by
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro z
    simpa only [Real.norm_eq_abs] using blockCubeDomain_box ha z
  exact ne_of_lt ((measure_mono hb).trans_lt (isCompact_closedBall _ _).measure_lt_top)

theorem scalarCubeProductMeasure_real_apply {I α : Type*} [Fintype I] [Fintype α]
    [DecidableEq α] (s : Set (I → Option α → ℝ)) (hs : MeasurableSet s) :
    (scalarCubeProductMeasure I α).real s = scalarCubeDomainDensity α ^ Fintype.card I *
      volume.real (scalarCubeProductDomain I α ∩ s) := by
  rw [scalarCubeProductMeasure_eq_smul_restrict, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply hs, ENNReal.toReal_pow, ENNReal.toReal_inv, Set.inter_comm]
  rfl

theorem blockCubeMeasure_real_apply_domain {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α]
    (s : Set (BlockParameter B F α → ℝ)) (hs : MeasurableSet s) :
    (blockCubeMeasure B F α).real s =
      scalarCubeDomainDensity α ^ Fintype.card (B × F) * volume.real (blockCubeDomain B F α ∩ s) := by
  rw [blockCubeMeasure_real_apply s hs, scalarCubeProductMeasure_real_apply _
    (hs.preimage (blockCubeFlatten B F α).continuous.measurable)]
  have he : scalarCubeProductDomain (B × F) α ∩ blockCubeFlatten B F α ⁻¹' s =
      blockCubeFlatten B F α ⁻¹' (blockCubeDomain B F α ∩ s) := by
    ext x
    simp only [blockCubeDomain, Set.mem_inter_iff, Set.mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [he, (blockCubeFlatten_measurePreserving B F α).measureReal_preimage
    ((blockCubeDomain_measurable B F α).inter hs).nullMeasurableSet]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReindexedCubeDomain
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem coordinateReindex_measurePreserving {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) : MeasurePreserving (fun x : J → ℝ => x ∘ e) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e.symm
  convert h using 1
  funext x i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

def reindexedBlockCubeDomain {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] {N : ℕ} (e : BlockParameter B F α ≃ Fin N) : Set (Fin N → ℝ) :=
  (fun x => x ∘ e) ⁻¹' blockCubeDomain B F α

theorem reindexedBlockCubeDomain_measurable {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] {N : ℕ} (e : BlockParameter B F α ≃ Fin N) :
    MeasurableSet (reindexedBlockCubeDomain e) :=
  (blockCubeDomain_measurable B F α).preimage (coordinateReindex_measurePreserving e).measurable

theorem reindexedBlockCubeDomain_box {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] {N : ℕ} (e : BlockParameter B F α ≃ Fin N)
    {x : Fin N → ℝ} (hx : x ∈ reindexedBlockCubeDomain e) (j : Fin N) : |x j| ≤ 1 := by
  have h := blockCubeDomain_box hx (e.symm j)
  simpa only [Function.comp_apply, e.apply_symm_apply] using h

theorem blockCubeMeasure_real_reindex {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] {N : ℕ} (e : BlockParameter B F α ≃ Fin N)
    (s : Set (BlockParameter B F α → ℝ)) (hs : MeasurableSet s) :
    (blockCubeMeasure B F α).real s = scalarCubeDomainDensity α ^ Fintype.card (B × F) *
      volume.real (reindexedBlockCubeDomain e ∩ {x | x ∘ e ∈ s}) := by
  rw [blockCubeMeasure_real_apply_domain s hs]
  have hm := (coordinateReindex_measurePreserving e).measureReal_preimage
    ((blockCubeDomain_measurable B F α).inter hs).nullMeasurableSet
  rw [← hm]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BooleanCubeGoodMass
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

theorem booleanCubeGoodWeight_mass_error {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (κ : J → ℝ) (hκ : ∀ i, 0 < κ i) {η : ℝ} (hη : 0 < η)
    (hprob : (∑ j, (blockCubeMeasure B (Fin h) α).real
      {a | |booleanMinorDeterminant (c j) sets (block j) v (sel j) a| < 2 * κ j}) ≤ η / 2) :
    1 - η ≤ ∫ a, booleanCubeGoodWeight c sets block v sel ψ
      (fun _ => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2)) κ a := by
  have hhalf : 0 < η / 2 := half_pos hη
  have hr := scalarCubeProductBoundaryRadius_pos (B × Fin h) α hhalf
  have hweight := booleanCubeGoodWeight_mass_lower c sets block v sel ψ hψ hrange hone
    (fun _ => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2)) (fun _ => hr) κ hκ
  have hb := scalarCubeProductBoundaryRadius_loss (B × Fin h) α hhalf
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CubeMinorProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem exists_cube_minor_probability_bound {O α : Type*}
    [Fintype O] [Fintype α] [DecidableEq O] [DecidableEq α]
    (c : O → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c o|) :
    ∃ r : O → Option α, ∀ d : ℕ, 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ u : ℝ, 0 < u →
      (blockCubeMeasure O (Fin h) α).real
        {a | |booleanMinorDeterminant c sets id (⟨0, hh⟩ : Fin h) r a| ≤ u} ≤
        scalarCubeDomainDensity α ^ Fintype.card (O × Fin h) * multivariateSublevelConstant N d *
          (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨r, hr⟩ := exists_boolean_minor_sublevel_bound c sets hsets h hh hcard e hN hc₀ hc
  refine ⟨r, ?_⟩
  intro d hd hdeg u hu
  have hsm : MeasurableSet {a | |booleanMinorDeterminant c sets id (⟨0, hh⟩ : Fin h) r a| ≤ u} :=
    measurableSet_le (booleanMinorDeterminant_contDiff c sets id (⟨0, hh⟩ : Fin h) r).continuous.measurable.abs
      measurable_const
  rw [blockCubeMeasure_real_reindex e _ hsm]
  have hvol := hr d hd hdeg (reindexedBlockCubeDomain e) 1 u le_rfl
    (fun x hx j => reindexedBlockCubeDomain_box e hx j) hu
  simp only [one_pow, one_mul] at hvol
  have hmul := mul_le_mul_of_nonneg_left hvol
    (pow_nonneg (scalarCubeDomainDensity_pos α).le (Fintype.card (O × Fin h)))
  exact hmul.trans_eq (by ring)

theorem exists_allocated_cube_minor_probability_bound {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : O → B) (hblock : Function.Injective block)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c (block o)|) :
    ∃ r : O → Option α, ∀ d : ℕ, 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ u : ℝ, 0 < u →
      (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant c sets block (⟨0, hh⟩ : Fin h) r a| ≤ u} ≤
        scalarCubeDomainDensity α ^ Fintype.card (O × Fin h) * multivariateSublevelConstant N d *
          (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨r, hr⟩ := exists_cube_minor_probability_bound (c ∘ block) sets hsets h hh hcard e hN hc₀ hc
  refine ⟨r, ?_⟩
  intro d hd hdeg u hu
  rw [booleanMinorDeterminant_sublevel_marginal c sets block hblock]
  exact hr d hd hdeg u hu

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BooleanCubeGoodTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

theorem booleanCubeGoodWeight_integral_test {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ)
    (f : (BlockParameter B (Fin h) α → ℝ) → ℝ) :
    (∫ a, booleanCubeGoodWeight c sets block v sel ψ r κ a * f a) =
      ∫ x, goodDomainCutoff ψ κ
        (fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j))
        (scalarCubeProductCutoff α r) x * f (blockCubeFlatten B (Fin h) α x)
        ∂scalarCubeProductMeasure (B × Fin h) α := by
  unfold booleanCubeGoodWeight
  rw [blockCubeWeight_integral_test]
  exact scalarCubeGoodWeight_integral_test ψ r hr κ _ _

theorem booleanCubeGoodWeight_test_error {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (f : (BlockParameter B (Fin h) α → ℝ) → ℝ) (hf : Measurable f)
    (hbound : ∀ a, ‖f a‖ ≤ 1) :
    |(∫ a, f a ∂blockCubeMeasure B (Fin h) α) -
        ∫ a, booleanCubeGoodWeight c sets block v sel ψ r κ a * f a| ≤
      scalarCubeBoundaryConstant α * ∑ i, r i +
        ∑ j, (blockCubeMeasure B (Fin h) α).real
          {a | |booleanMinorDeterminant (c j) sets (block j) v (sel j) a| < 2 * κ j} := by
  let μ := scalarCubeProductMeasure (B × Fin h) α
  let d := fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j)
  let b := scalarCubeProductCutoff α r
  let χ := goodDomainCutoff ψ κ d b
  have hd := fun j => booleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j)
  have hb : ContDiff ℝ ∞ b := scalarCubeProductCutoff_smooth r
  have hbr : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1 := scalarCubeProductCutoff_range r
  have hχm : Measurable χ := (goodDomainCutoff_smooth ψ hψ κ d hd b hb).continuous.measurable
  have hχr : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := goodDomainCutoff_range ψ hrange κ d b hbr
  have htest := mappedTest_cutoff_error μ χ hχm hχr (blockCubeFlatten B (Fin h) α)
    (blockCubeFlatten B (Fin h) α).continuous.measurable f hf hbound
  change |(∫ x, f (blockCubeFlatten B (Fin h) α x) ∂μ) -
    ∫ x, f (blockCubeFlatten B (Fin h) α x) ∂realDensityMeasure μ χ| ≤ _ at htest
  rw [realDensityMeasure_integral μ χ hχm (fun x => (hχr x).1)] at htest
  rw [blockCubeMeasure_integral, booleanCubeGoodWeight_integral_test c sets block v sel ψ r hr]
  apply htest.trans
  have hloss := goodDomainCutoff_integral_loss_le μ ψ hψ.continuous.measurable hrange hone
    κ hκ d (fun j => (hd j).continuous.measurable) b hb.continuous.measurable hbr
  have hboundary := scalarCubeProductCutoff_mass_loss (α := α) r hr
  have htotal := hloss.trans (add_le_add hboundary le_rfl)
  change (∫ x, 1 - χ x ∂μ) ≤ scalarCubeBoundaryConstant α * ∑ i, r i +
    ∑ j, (scalarCubeProductMeasure (B × Fin h) α).real
      {x | |booleanCubeDeterminant (c j) sets (block j) v (sel j) x| < 2 * κ j} at htotal
  simp_rw [booleanCubeDeterminant_sublevel_probability] at htotal
  exact htotal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalCubeMinorThreshold
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def cubeMinorProbabilityConstant (O α : Type*) [Fintype O] [Fintype α]
    [DecidableEq α] (h N d : ℕ) : ℝ :=
  scalarCubeDomainDensity α ^ Fintype.card (O × Fin h) * multivariateSublevelConstant N d

noncomputable def cubeMinorProbabilityScale (O : Type*) [Fintype O] (N d : ℕ) (c₀ : ℝ) : ℝ :=
  (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O

theorem cubeMinorProbabilityConstant_pos (O α : Type*) [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ) :
    0 < cubeMinorProbabilityConstant O α h N d :=
  mul_pos (pow_pos (scalarCubeDomainDensity_pos α) _) (multivariateSublevelConstant_pos hN d)

theorem cubeMinorProbabilityScale_pos (O : Type*) [Fintype O] (N d : ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < cubeMinorProbabilityScale O N d c₀ := by
  unfold cubeMinorProbabilityScale
  positivity

noncomputable def cubeMinorThreshold (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h N d : ℕ) (c₀ η : ℝ) : ℝ :=
  polynomialSublevelThreshold (N * d) (Fintype.card J)
    (cubeMinorProbabilityConstant O α h N d) (cubeMinorProbabilityScale O N d c₀) η

theorem cubeMinorThreshold_pos (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    0 < cubeMinorThreshold J O α h N d c₀ η :=
  polynomialSublevelThreshold_pos _ _ (cubeMinorProbabilityConstant_pos O α h hN d).le
    (cubeMinorProbabilityScale_pos O N d hc₀).le hη

theorem cubeMinorThreshold_le_half (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    cubeMinorThreshold J O α h N d c₀ η ≤ 1 / 2 :=
  polynomialSublevelThreshold_le_half _ _ (cubeMinorProbabilityConstant_pos O α h hN d).le
    (cubeMinorProbabilityScale_pos O N d hc₀).le hη

theorem cubeMinorThreshold_log_inv (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    Real.log (cubeMinorThreshold J O α h N d c₀ η)⁻¹ =
      Real.log 2 + Real.log (1 + cubeMinorProbabilityScale O N d c₀) +
        (N * d : ℕ) * Real.log (1 + 2 * cubeMinorProbabilityConstant O α h N d *
          (Fintype.card J + 1 : ℝ) / η) :=
  polynomialSublevelThreshold_log_inv _ _ (cubeMinorProbabilityConstant_pos O α h hN d).le
    (cubeMinorProbabilityScale_pos O N d hc₀).le hη

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem exists_cube_minor_thresholds {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : J → O → B) (hblock : ∀ j, Function.Injective (block j))
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    (d : ℕ) (hd : 0 < d) (hdeg : Fintype.card O * (h - 1) ≤ d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ j o, c₀ ≤ |c j (block j o)|) :
    ∃ sel : J → O → Option α, ∀ η : ℝ, 0 < η →
      (∑ j, (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| <
          2 * cubeMinorThreshold J O α h N d c₀ η}) ≤ η / 2 := by
  choose sel hsel using (fun j => exists_allocated_cube_minor_probability_bound
    (c j) sets hsets h hh hcard (block j) (hblock j) e hN hc₀ (hc j))
  refine ⟨sel, ?_⟩
  intro η hη
  let K := cubeMinorProbabilityConstant O α h N d
  let scale := cubeMinorProbabilityScale O N d c₀
  let κ := cubeMinorThreshold J O α h N d c₀ η
  have hK : 0 < K := cubeMinorProbabilityConstant_pos O α h hN d
  have hscale : 0 < scale := cubeMinorProbabilityScale_pos O N d hc₀
  have hκ : 0 < κ := cubeMinorThreshold_pos J O α h hN d hc₀ hη
  have hp (j : J) : (blockCubeMeasure B (Fin h) α).real
      {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| < 2 * κ} ≤
        K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
    have hm : (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| < 2 * κ} ≤
      (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| ≤ 2 * κ} := by
      apply measureReal_mono
      · intro a ha
        change |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| ≤ 2 * κ
        exact le_of_lt ha
      · exact measure_ne_top _ _
    apply hm.trans
    have hb := hsel j d hd hdeg (2 * κ) (by positivity)
    simpa only [K, scale, cubeMinorProbabilityConstant, cubeMinorProbabilityScale, mul_div_assoc] using hb
  calc
    _ ≤ ∑ _j : J, K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun j _ => hp j)
    _ = (Fintype.card J : ℝ) * K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ η / 2 := polynomialSublevelThreshold_total_bound (Nat.mul_pos hN hd) hK.le hscale.le hη

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

def cubeMinorVariableCount (O α : Type*) [Fintype O] [Fintype α] (h : ℕ) : ℕ :=
  Fintype.card O * (h * (Fintype.card α + 1))

def cubeMinorDegree (O : Type*) [Fintype O] (h : ℕ) : ℕ :=
  max 1 (Fintype.card O * (h - 1))

noncomputable def canonicalCubeMinorThreshold (J O α : Type*)
    [Fintype J] [Fintype O] [Fintype α] [DecidableEq α] (h : ℕ) (c₀ η : ℝ) : ℝ :=
  cubeMinorThreshold J O α h (cubeMinorVariableCount O α h) (cubeMinorDegree O h) c₀ η

theorem canonicalCubeMinorThreshold_pos (J O α : Type*)
    [Fintype J] [Fintype O] [Nonempty O] [Fintype α] [DecidableEq α]
    {h : ℕ} (hh : 0 < h) {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    0 < canonicalCubeMinorThreshold J O α h c₀ η :=
  cubeMinorThreshold_pos J O α h (boolean_minor_parameter_count_pos O α hh) _ hc₀ hη

theorem canonicalCubeMinorThreshold_le_half (J O α : Type*)
    [Fintype J] [Fintype O] [Nonempty O] [Fintype α] [DecidableEq α]
    {h : ℕ} (hh : 0 < h) {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    canonicalCubeMinorThreshold J O α h c₀ η ≤ 1 / 2 :=
  cubeMinorThreshold_le_half J O α h (boolean_minor_parameter_count_pos O α hh) _ hc₀ hη

theorem exists_canonical_cube_minor_thresholds {B O J α : Type*}
    [Fintype B] [Fintype O] [Nonempty O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : J → O → B) (hblock : ∀ j, Function.Injective (block j))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ j o, c₀ ≤ |c j (block j o)|) :
    ∃ sel : J → O → Option α, ∀ η : ℝ, 0 < η →
      (∑ j, (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a| <
          2 * canonicalCubeMinorThreshold J O α h c₀ η}) ≤ η / 2 := by
  apply exists_cube_minor_thresholds c sets hsets h hh hcard block hblock
    (booleanBlockParameterEquiv O α h) (boolean_minor_parameter_count_pos O α hh)
    (cubeMinorDegree O h) _ _ hc₀ hc
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  · exact le_max_right _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.BudgetedOpenImageComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_divergence_pointwise
    (w : (ι → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (V : ι → (ι → ℝ) → ℝ)
    (hV : ∀ i x, x ∈ tsupport w → ContDiffAt ℝ 1 (V i) x)
    (K L : ℝ≥0) (hK : ∀ i x, x ∈ tsupport w → |V i x| ≤ K)
    (hL : ∀ i x, x ∈ tsupport w → |fderiv ℝ (V i) x (Pi.single i 1)| ≤ L)
    (x : ι → ℝ) :
    |coordinateDivergence (fun i x => w x * V i x) x| ≤
      (K : ℝ) * (∑ i, |fderiv ℝ w x (Pi.single i 1)|) +
        (Fintype.card ι : ℝ) * L * |w x| := by
  by_cases hx : x ∈ tsupport w
  · have hp (i : ι) : |fderiv ℝ (fun x => w x * V i x) x (Pi.single i 1)| ≤
        (K : ℝ) * |fderiv ℝ w x (Pi.single i 1)| + L * |w x| := by
      rw [fderiv_fun_mul (hw.differentiable (by norm_num) x)
        ((hV i x hx).differentiableAt (by norm_num))]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have h := abs_add_le (w x * fderiv ℝ (V i) x (Pi.single i 1))
        (V i x * fderiv ℝ w x (Pi.single i 1))
      simp only [abs_mul] at h
      have ha := mul_le_mul_of_nonneg_left (hL i x hx) (abs_nonneg (w x))
      have hb := mul_le_mul_of_nonneg_right (hK i x hx) (abs_nonneg (fderiv ℝ w x (Pi.single i 1)))
      linarith
    calc
      |coordinateDivergence (fun i x => w x * V i x) x| ≤
          ∑ i, |fderiv ℝ (fun x => w x * V i x) x (Pi.single i 1)| := by
        have h := norm_sum_le Finset.univ
          (fun i : ι => fderiv ℝ (fun x => w x * V i x) x (Pi.single i 1))
        simp only [Real.norm_eq_abs] at h
        exact h
      _ ≤ ∑ i, ((K : ℝ) * |fderiv ℝ w x (Pi.single i 1)| + L * |w x|) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = (K : ℝ) * (∑ i, |fderiv ℝ w x (Pi.single i 1)|) +
          (Fintype.card ι : ℝ) * L * |w x| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · have hs : tsupport (coordinateDivergence (fun i x => w x * V i x)) ⊆ tsupport w :=
      coordinateDivergence_tsupport_subset _ (isClosed_tsupport w)
        (fun i => tsupport_smul_subset_left w (V i))
    rw [image_eq_zero_of_notMem_tsupport (f := coordinateDivergence (fun i x => w x * V i x))
      (fun h => hx (hs h)), abs_zero]
    positivity

theorem coordinate_derivative_integrable
    (w : (ι → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) (i : ι) :
    Integrable (fun x => |fderiv ℝ w x (Pi.single i 1)|) := by
  have hi : Integrable (fun x => fderiv ℝ w x (Pi.single i 1)) volume :=
    ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (Pi.single i 1))
  simpa only [Real.norm_eq_abs] using hi.norm

theorem weighted_divergence_integral_bound
    (w : (ι → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (V : ι → (ι → ℝ) → ℝ) (hV : ∀ i x, x ∈ tsupport w → ContDiffAt ℝ 1 (V i) x)
    (K L : ℝ≥0) (hK : ∀ i x, x ∈ tsupport w → |V i x| ≤ K)
    (hL : ∀ i x, x ∈ tsupport w → |fderiv ℝ (V i) x (Pi.single i 1)| ≤ L) :
    (∫ x, |coordinateDivergence (fun i x => w x * V i x) x|) ≤
      (K : ℝ) * (∑ i, ∫ x, |fderiv ℝ w x (Pi.single i 1)|) +
        (Fintype.card ι : ℝ) * L * ∫ x, |w x| := by
  have hQi (i : ι) : ContDiff ℝ 1 (fun x => w x * V i x) :=
    contDiff_mul_of_local_right hw (hV i)
  have hdi : Integrable (coordinateDivergence (fun i x => w x * V i x)) volume :=
    (coordinateDivergence_continuous _ hQi).integrable_of_hasCompactSupport
      (coordinateDivergence_hasCompactSupport _ (fun _ => hs.mul_right))
  have hleft : Integrable (fun x => |coordinateDivergence (fun i x => w x * V i x) x|) := by
    simpa only [Real.norm_eq_abs] using hdi.norm
  have hgrad : Integrable (fun x => ∑ i, |fderiv ℝ w x (Pi.single i 1)|) :=
    integrable_finsetSum _ (fun i _ => coordinate_derivative_integrable w hw hs i)
  have hwi : Integrable (fun x => |w x|) volume := by
    have hi : Integrable w volume := hw.continuous.integrable_of_hasCompactSupport hs
    simpa only [Real.norm_eq_abs] using hi.norm
  have h := integral_mono hleft ((hgrad.const_mul (K : ℝ)).add
    (hwi.const_mul ((Fintype.card ι : ℝ) * L))) (weighted_divergence_pointwise w hw V hV K L hK hL)
  simp only [Pi.add_apply] at h
  rw [integral_add (hgrad.const_mul (K : ℝ)) (hwi.const_mul ((Fintype.card ι : ℝ) * L)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => coordinate_derivative_integrable w hw hs i)] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

theorem selectedInverseField_norm_le (U : (κ → ℝ) → (ι → ℝ))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (i : ι) (j : κ) (x : κ → ℝ) :
    |selectedInverseField U J i j x| ≤ ‖J‖ * ‖(selectedDerivative U J x).inverse‖ := by
  calc
    |selectedInverseField U J i j x| ≤ ‖J ((selectedDerivative U J x).inverse (Pi.single i 1))‖ :=
      by
        have h := norm_le_pi_norm (J ((selectedDerivative U J x).inverse (Pi.single i 1))) j
        simp only [Real.norm_eq_abs] at h
        exact h
    _ ≤ ‖J‖ * ‖(selectedDerivative U J x).inverse (Pi.single i 1)‖ := J.le_opNorm _
    _ ≤ ‖J‖ * (‖(selectedDerivative U J x).inverse‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) :=
      mul_le_mul_of_nonneg_left ((selectedDerivative U J x).inverse.le_opNorm _) (norm_nonneg _)
    _ = ‖J‖ * ‖(selectedDerivative U J x).inverse‖ := by simp only [Pi.norm_single, norm_one, mul_one]

theorem selectedInverseField_derivative_norm_le (U : (κ → ℝ) → (ι → ℝ))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) {x : κ → ℝ} (hU : ContDiffAt ℝ 2 U x)
    (hinv : (selectedDerivative U J x).IsInvertible) (i : ι) (j : κ) (v : κ → ℝ) :
    |fderiv ℝ (selectedInverseField U J i j) x v| ≤
      ‖J‖ * ‖(selectedDerivative U J x).inverse‖ ^ 2 * ‖fderiv ℝ (selectedDerivative U J) x v‖ := by
  let A := selectedDerivative U J
  let W := fun y => J ((A y).inverse (Pi.single i 1))
  have hA : ContDiffAt ℝ 1 A x := (hU.fderiv_right (by norm_num)).clm_comp contDiffAt_const
  have hi : DifferentiableAt ℝ (fun y => (A y).inverse) x :=
    (hinv.contDiffAt_map_inverse.comp x hA).differentiableAt (by norm_num)
  have hinner : DifferentiableAt ℝ (fun y => (A y).inverse (Pi.single i 1)) x :=
    hi.clm_apply (differentiableAt_const _)
  have hW : DifferentiableAt ℝ W x := J.differentiableAt.comp x hinner
  have hcoord : fderiv ℝ (selectedInverseField U J i j) x v = (fderiv ℝ W x v) j := by
    change fderiv ℝ (fun y => W y j) x v = _
    rw [fderiv_apply hW j]
    rfl
  have hvec : fderiv ℝ W x v = J ((fderiv ℝ (fun y => (A y).inverse) x v) (Pi.single i 1)) := by
    change fderiv ℝ (J ∘ (fun y => (A y).inverse (Pi.single i 1))) x v = _
    rw [fderiv_comp x J.differentiableAt hinner, J.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_clm_apply hi (differentiableAt_const _)]
    simp
  rw [hcoord]
  calc
    |(fderiv ℝ W x v) j| ≤ ‖fderiv ℝ W x v‖ := by
      have h := norm_le_pi_norm (fderiv ℝ W x v) j
      simp only [Real.norm_eq_abs] at h
      exact h
    _ = ‖J ((fderiv ℝ (fun y => (A y).inverse) x v) (Pi.single i 1))‖ := by rw [hvec]
    _ ≤ ‖J‖ * ‖(fderiv ℝ (fun y => (A y).inverse) x v) (Pi.single i 1)‖ := J.le_opNorm _
    _ ≤ ‖J‖ * (‖fderiv ℝ (fun y => (A y).inverse) x v‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (fun y => (A y).inverse) x v).le_opNorm _) (norm_nonneg _)
    _ = ‖J‖ * ‖fderiv ℝ (fun y => (A y).inverse) x v‖ := by
      simp only [Pi.norm_single, norm_one, mul_one]
    _ ≤ ‖J‖ * (‖(A x).inverse‖ ^ 2 * ‖fderiv ℝ A x v‖) :=
      mul_le_mul_of_nonneg_left (inverseMap_fderiv_norm_le A (hA.differentiableAt (by norm_num)) hinv v)
        (norm_nonneg _)
    _ = _ := by ring

theorem selected_inverse_divergence_bound [DecidableEq κ]
    (U : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 2 U x)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible)
    (K H : ℝ≥0) (hK : ∀ x ∈ tsupport w, ‖(selectedDerivative U J x).inverse‖ ≤ K)
    (hH : ∀ x ∈ tsupport w, ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H) (i : ι) :
    (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField U J i j x) x|) ≤
      (‖J‖ * K) * (∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)|) +
        (Fintype.card κ : ℝ) * (‖J‖ * K ^ 2 * H) * ∫ x, |w x| := by
  have hval (j : κ) (x : κ → ℝ) (hx : x ∈ tsupport w) :
      |selectedInverseField U J i j x| ≤ (‖J‖₊ * K : ℝ≥0) := by
    exact (selectedInverseField_norm_le U J i j x).trans
      (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg _))
  have hder (j : κ) (x : κ → ℝ) (hx : x ∈ tsupport w) :
      |fderiv ℝ (selectedInverseField U J i j) x (Pi.single j 1)| ≤ (‖J‖₊ * K ^ 2 * H : ℝ≥0) := by
    have hA : ‖fderiv ℝ (selectedDerivative U J) x (Pi.single j 1)‖ ≤ (H : ℝ) := by
      have h := (fderiv ℝ (selectedDerivative U J) x).le_opNorm (Pi.single j 1)
      simp only [Pi.norm_single, norm_one, mul_one] at h
      exact h.trans (hH x hx)
    have hpow : ‖(selectedDerivative U J x).inverse‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
      gcongr
      exact hK x hx
    apply (selectedInverseField_derivative_norm_le U J (hU x hx) (hinv x hx) i j (Pi.single j 1)).trans
    change _ ≤ ‖J‖ * (K : ℝ) ^ 2 * (H : ℝ)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg J)) hA (norm_nonneg _)
      (mul_nonneg (norm_nonneg J) (sq_nonneg (K : ℝ)))
  exact weighted_divergence_integral_bound w hw hs (selectedInverseField U J i)
    (fun j x hx => selectedInverseField_contDiffAt_of_local U J (hU x hx) (hinv x hx) i j)
    (‖J‖₊ * K) (‖J‖₊ * K ^ 2 * H) hval hder

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem imageTranslationBound_of_inverse_budget
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 2 U)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (hJ : ‖J‖ ≤ 1)
    (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hw0 : ∀ x, 0 ≤ w x) (hmass : (∫ x, |w x|) ≤ 1)
    (K H S B : ℝ≥0)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible)
    (hK : ∀ x ∈ tsupport w, ‖(selectedDerivative U J x).inverse‖ ≤ K)
    (hH : ∀ x ∈ tsupport w, ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H)
    (hS : (∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)|) ≤ S)
    (hB : (K : ℝ) * S + (Fintype.card κ : ℝ) * ((K : ℝ) ^ 2 * H) ≤ B) :
    ImageTranslationBound (realDensityMeasure volume w) U ((Fintype.card ι : ℝ≥0) * B) := by
  have hsum : (∑ _ : ι, B) = (Fintype.card ι : ℝ≥0) * B := by simp
  rw [← hsum]
  apply imageTranslationBound_of_selected_inverse U hU J w hw hs hw0 hinv (fun _ => B)
  intro i
  apply (selected_inverse_divergence_bound U J w hw hs (fun _ _ => hU.contDiffAt)
    hinv K H hK hH i).trans
  apply le_trans _ hB
  have hJK : ‖J‖ * (K : ℝ) ≤ K := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ K.coe_nonneg
  have hJH : ‖J‖ * (K : ℝ) ^ 2 * H ≤ (K : ℝ) ^ 2 * H := by
    have ht := mul_le_mul_of_nonneg_right hJ (sq_nonneg (K : ℝ))
    rw [one_mul] at ht
    exact mul_le_mul_of_nonneg_right ht H.coe_nonneg
  have hsum0 : 0 ≤ ∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)| :=
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
  refine add_le_add (mul_le_mul hJK hS hsum0 K.coe_nonneg) ?_
  calc
    _ ≤ (Fintype.card κ : ℝ) * ((K : ℝ) ^ 2 * H) * ∫ x, |w x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJH (Nat.cast_nonneg _))
        (integral_nonneg (fun _ => abs_nonneg _))
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hmass

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem open_domain_image_comparison_of_inverse_bounds
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Ω : Set (κ → ℝ)) (hΩ : IsOpen Ω) (ρ χ : (κ → ℝ) → ℝ)
    (hρ : Measurable ρ) (hρi : IntegrableOn ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρmass : (∫ x in Ω, ρ x) = 1) (hχ : Measurable χ)
    (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 (fun x => Ω.indicator ρ x * χ x))
    (hws : HasCompactSupport (fun x => Ω.indicator ρ x * χ x))
    (hwsΩ : tsupport (fun x => Ω.indicator ρ x * χ x) ⊆ Ω)
    (F : Fin 2 → (κ → ℝ) → (ι → ℝ)) (hF : ∀ t, ContDiffOn ℝ 2 (F t) Ω)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hinv : ∀ t x, x ∈ tsupport (fun x => Ω.indicator ρ x * χ x) →
      (selectedDerivative (F t) J x).IsInvertible)
    (K H : ℝ≥0)
    (hK : ∀ t x, x ∈ tsupport (fun x => Ω.indicator ρ x * χ x) →
      ‖(selectedDerivative (F t) J x).inverse‖ ≤ K)
    (hH : ∀ t x, x ∈ tsupport (fun x => Ω.indicator ρ x * χ x) →
      ‖fderiv ℝ (selectedDerivative (F t) J) x‖ ≤ H)
    (B : ℝ≥0) (hB : 0 < (B : ℝ))
    (hbudget : (‖J‖ * K) * (∑ j, ∫ x, |fderiv ℝ (fun x => Ω.indicator ρ x * χ x) x (Pi.single j 1)|) +
      (Fintype.card κ : ℝ) * (‖J‖ * K ^ 2 * H) * (∫ x, |Ω.indicator ρ x * χ x|) ≤ B)
    {ε η : ℝ} (hε : 0 < ε) (hcut : (∫ x in Ω, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, Ω.indicator ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x in Ω, ρ x * φ (F 0 x)) - ∫ x in Ω, ρ x * φ (F 1 x)| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by
  let w := fun x => Ω.indicator ρ x * χ x
  have hdiv (t : Fin 2) (i : ι) : (∫ x in Ω,
      |coordinateDivergence (fun j x => w x * selectedInverseField (F t) J i j x) x|) ≤ B := by
    have h := selected_inverse_divergence_bound (F t) J w hw hws
      (fun x hx => (hF t).contDiffAt (hΩ.mem_nhds (hwsΩ hx))) (hinv t) K H (hK t) (hH t) i
    rw [integral_abs_divergence_eq_setIntegral
      (fun j x => w x * selectedInverseField (F t) J i j x) w
      (fun j => tsupport_smul_subset_left w (selectedInverseField (F t) J i j)) hwsΩ] at h
    exact h.trans hbudget
  exact open_domain_image_comparison_sqrt Ω hΩ ρ χ hρ hρi hρ0 hρmass hχ hχ01 hw hws hwsΩ F hF J
    hinv B hB hdiv hε hcut hclose φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.JointBooleanWeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem booleanCubeGoodWeight_derivative_budget {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j o, |c j (block j o)| ≤ C)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i) :
    let G := productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
      (Fintype.card O) (Fintype.card α) h C 1
    (∑ z : BlockParameter B (Fin h) α,
      ∫ a, |fderiv ℝ (booleanCubeGoodWeight c sets block v sel ψ r κ) a (Pi.single z 1)|) ≤
      (∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * T / r i) +
        (Fintype.card (BlockParameter B (Fin h) α) : ℝ) * ∑ j, ((A : ℝ) / κ j) * G := by
  let G : ℝ≥0 := ⟨productMinorDeterminantDerivativeBound
    (Fintype.card (BlockParameter B (Fin h) α)) (Fintype.card O) (Fintype.card α) h C 1,
    productMinorDeterminantDerivativeBound_nonneg _ _ _ _ hC zero_le_one⟩
  let d := fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j)
  have hd := fun j => booleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j)
  have hder (j) (x) (hx : x ∈ scalarCubeProductDomain (B × Fin h) α) :
      ‖fderiv ℝ (d j) x‖ ≤ G :=
    booleanCubeDeterminant_fderiv_norm_le (c j) sets (block j) v (sel j) hcard hC (hc j) x hx
  have hbudget := scalarCubeGoodWeight_derivative_budget ψ hψ hrange A T hLip hTransition
    r hr κ hκ d hd (fun _ => G) hder
  have hwn : ContDiff ℝ 1 (scalarCubeGoodWeight α ψ r κ d) :=
    (scalarCubeProductWeight_spec (α := α) r hr).1.mul
      ((sublevelCutoffProduct_smooth ψ hψ κ d hd).of_le (by norm_num))
  change (∑ z, ∫ a, |fderiv ℝ (blockCubeWeight (scalarCubeGoodWeight α ψ r κ d)) a (Pi.single z 1)|) ≤ _
  rw [blockCubeWeight_derivative_sum _ hwn]
  have hdim : (Fintype.card (B × Fin h) : ℝ) * ((Fintype.card α : ℝ) + 1) =
      (Fintype.card (BlockParameter B (Fin h) α) : ℝ) := by
    simp only [BlockParameter, Fintype.card_prod, Fintype.card_option, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hdim] at hbudget
  exact hbudget

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBooleanGoodWeight_derivative_budget {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) :
    let n := fun d => Fintype.card (BlockParameter (B d) (Fin (h d)) α)
    let G := fun d => productMinorDeterminantDerivativeBound (n d) (Fintype.card (O d))
      (Fintype.card α) (h d) (C d) 1
    (∑ s : JointBlockParameter B h α, ∫ x,
      |fderiv ℝ (jointBooleanGoodWeight c sets block v sel ψ r κ) x (Pi.single s 1)|) ≤
      ∑ d, ((∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * T / r d i) +
        (n d : ℝ) * ((A : ℝ) / κ d * G d)) := by
  have hs (d : D) := booleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ hψ hrange hzero (r d) (hr d)
    (fun _ => κ d) (fun _ => hκ d)
  apply (sigmaAxisWeight_derivative_sum_le _ (fun d => (hs d).1)
    (fun d => (hs d).2.2.2.1)).trans
  apply Finset.sum_le_sum
  intro d _
  have hb := booleanCubeGoodWeight_derivative_budget (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) (hcard d) (hC d) (fun _ => hc d)
    ψ hψ hrange A T hLip hTransition (r d) (hr d) (fun _ => κ d) (fun _ => hκ d)
  simpa only [Fintype.sum_unique] using hb

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointBooleanWeightBudget (h : D → ℕ) (C : D → ℝ) (A T : ℝ≥0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) : ℝ :=
  ∑ d, ((∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) *
    ((Fintype.card α : ℝ) + 1) ^ 2 * T / r d i) +
    (Fintype.card (BlockParameter (B d) (Fin (h d)) α) : ℝ) * ((A : ℝ) / κ d *
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1))

theorem jointBooleanWeightBudget_nonneg (h : D → ℕ) (C : D → ℝ) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 ≤ r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 ≤ κ d) :
    0 ≤ jointBooleanWeightBudget (O := O) (α := α) h C A T r κ := by
  apply Finset.sum_nonneg
  intro d _
  exact add_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (by positivity) (hr d i)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (div_nonneg A.coe_nonneg (hκ d))
      (productMinorDeterminantDerivativeBound_nonneg _ _ _ _ (hC d) zero_le_one)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.JointBooleanCutoffLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem cutoff_loss_of_density_mass {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] (χ w : X → ℝ)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hwi : Integrable w ν) (hw0 : ∀ x, 0 ≤ w x)
    (hlaw : realDensityMeasure ν w = realDensityMeasure μ χ)
    {η : ℝ} (hmass : 1 - η ≤ ∫ x, w x ∂ν) : (∫ x, 1 - χ x ∂μ) ≤ η := by
  have hi := cutoff_integrable μ χ hχ hχ01
  have hm : (∫ x, χ x ∂μ) = ∫ x, w x ∂ν := by
    rw [← realDensityMeasure_real_univ μ χ hi (fun x => (hχ01 x).1),
      ← hlaw, realDensityMeasure_real_univ ν w hwi hw0]
  rw [integral_sub (integrable_const (1 : ℝ)) hi, hm]
  simpa only [integral_const, probReal_univ, one_smul] using sub_le_iff_le_add.mpr
    (show (1 : ℝ) ≤ η + ∫ x, w x ∂ν by linarith)

theorem density_cutoff_test_error {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] (χ w : X → ℝ)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : Measurable w) (hwi : Integrable w ν) (hw0 : ∀ x, 0 ≤ w x)
    (hlaw : realDensityMeasure ν w = realDensityMeasure μ χ)
    {η : ℝ} (hmass : 1 - η ≤ ∫ x, w x ∂ν)
    (f : X → ℝ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, w x * f x ∂ν| ≤ η := by
  have ht := (mappedTest_cutoff_error μ χ hχ hχ01 id measurable_id f hf hbound).trans
    (cutoff_loss_of_density_mass μ ν χ w hχ hχ01 hwi hw0 hlaw hmass)
  change |(∫ x, f x ∂μ) - ∫ x, f x ∂realDensityMeasure μ χ| ≤ η at ht
  rw [← hlaw, realDensityMeasure_integral ν w hw hw0] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

variable {B O J α : Type*} [Fintype B] [Fintype O] [Fintype J] [Fintype α]
  [DecidableEq B] [DecidableEq O] [DecidableEq α]

noncomputable def booleanCubeCutoff (c : J → B → ℝ) (sets : O → Finset α)
    (block : J → O → B) {h : ℕ} (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ)
    (r : B × Fin h → ℝ) (κ : J → ℝ) (a : BlockParameter B (Fin h) α → ℝ) : ℝ :=
  goodDomainCutoff ψ κ (fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j))
    (scalarCubeProductCutoff α r) ((blockCubeFlatten B (Fin h) α).symm a)

theorem booleanCubeCutoff_contDiff (c : J → B → ℝ) (sets : O → Finset α)
    (block : J → O → B) {h : ℕ} (v : Fin h) (sel : J → O → Option α)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (r : B × Fin h → ℝ) (κ : J → ℝ) :
    ContDiff ℝ ∞ (booleanCubeCutoff c sets block v sel ψ r κ) :=
  (goodDomainCutoff_smooth ψ hψ κ _
    (fun j => booleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j)) _
    (scalarCubeProductCutoff_smooth r)).comp (blockCubeFlatten B (Fin h) α).symm.contDiff

theorem booleanCubeCutoff_range (c : J → B → ℝ) (sets : O → Finset α)
    (block : J → O → B) {h : ℕ} (v : Fin h) (sel : J → O → Option α)
    (ψ : ℝ → ℝ) (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (r : B × Fin h → ℝ) (κ : J → ℝ) (a : BlockParameter B (Fin h) α → ℝ) :
    booleanCubeCutoff c sets block v sel ψ r κ a ∈ Set.Icc (0 : ℝ) 1 :=
  goodDomainCutoff_range ψ hψ κ _ _ (scalarCubeProductCutoff_range r) _

theorem booleanCubeGoodWeight_measure (c : J → B → ℝ) (sets : O → Finset α)
    (block : J → O → B) {h : ℕ} (v : Fin h) (sel : J → O → Option α)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i)
    (κ : J → ℝ) (hκ : ∀ j, 0 < κ j) :
    realDensityMeasure volume (booleanCubeGoodWeight c sets block v sel ψ r κ) =
      realDensityMeasure (blockCubeMeasure B (Fin h) α) (booleanCubeCutoff c sets block v sel ψ r κ) := by
  let w := booleanCubeGoodWeight c sets block v sel ψ r κ
  let χ := booleanCubeCutoff c sets block v sel ψ r κ
  have hw := booleanCubeGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have hm : Measurable χ := (booleanCubeCutoff_contDiff c sets block v sel ψ hψ r κ).continuous.measurable
  have h01 := booleanCubeCutoff_range c sets block v sel ψ hrange r κ
  let : IsFiniteMeasure (realDensityMeasure volume w) :=
    realDensityMeasure_finite volume w (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1) hw.2.2.1
  let : IsFiniteMeasure (realDensityMeasure (blockCubeMeasure B (Fin h) α) χ) :=
    realDensityMeasure_finite _ χ (cutoff_integrable _ χ hm h01) (fun a => (h01 a).1)
  apply finiteMeasure_eq_of_integrals
  intro f _
  rw [realDensityMeasure_integral volume w hw.1.continuous.measurable hw.2.2.1,
    realDensityMeasure_integral _ χ hm (fun a => (h01 a).1), blockCubeMeasure_integral]
  have ht := booleanCubeGoodWeight_integral_test c sets block v sel ψ r hr κ f
  simpa only [χ, booleanCubeCutoff, ContinuousLinearEquiv.symm_apply_apply] using ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

noncomputable def jointBooleanCutoff {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) : (JointBlockParameter B h α → ℝ) → ℝ :=
  sigmaAxisWeight (fun d => booleanCubeCutoff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ (r d) (fun _ => κ d))

theorem jointBooleanCutoff_contDiff {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) :
    ContDiff ℝ 1 (jointBooleanCutoff c sets block v sel ψ r κ) :=
  sigmaAxisWeight_contDiff _ (fun d => (booleanCubeCutoff_contDiff (fun _ : Unit => c d)
    (sets d) (fun _ => block d) (v d) (fun _ => sel d) ψ hψ (r d) (fun _ => κ d)).of_le (by norm_num))

theorem jointBooleanCutoff_range {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (ψ : ℝ → ℝ) (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) (x : JointBlockParameter B h α → ℝ) :
    jointBooleanCutoff c sets block v sel ψ r κ x ∈ Set.Icc (0 : ℝ) 1 :=
  product_cutoff_range _ (fun d => booleanCubeCutoff_range (fun _ : Unit => c d)
    (sets d) (fun _ => block d) (v d) (fun _ => sel d) ψ hψ (r d) (fun _ => κ d) _)

theorem jointBooleanGoodWeight_measure {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) :
    realDensityMeasure volume (jointBooleanGoodWeight c sets block v sel ψ r κ) =
      realDensityMeasure (jointBooleanSource h) (jointBooleanCutoff c sets block v sel ψ r κ) := by
  let w := fun d => booleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ (r d) (fun _ => κ d)
  let χ := fun d => booleanCubeCutoff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ (r d) (fun _ => κ d)
  have hw (d) := booleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ hψ hrange hzero (r d) (hr d) (fun _ => κ d) (fun _ => hκ d)
  have hm (d) : Measurable (χ d) := (booleanCubeCutoff_contDiff (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ hψ (r d) (fun _ => κ d)).continuous.measurable
  have h01 (d) := booleanCubeCutoff_range (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ hrange (r d) (fun _ => κ d)
  change realDensityMeasure volume (sigmaAxisWeight w) =
    realDensityMeasure (sigmaAxisMeasure _) (sigmaAxisWeight χ)
  rw [← sigmaAxisMeasure_density w (fun d =>
    (hw d).1.continuous.integrable_of_hasCompactSupport (hw d).2.1) (fun d => (hw d).2.2.1)]
  have hlaw (d) : realDensityMeasure volume (w d) =
      realDensityMeasure (blockCubeMeasure (B d) (Fin (h d)) α) (χ d) :=
    booleanCubeGoodWeight_measure (fun _ : Unit => c d) (sets d) (fun _ => block d)
      (v d) (fun _ => sel d) ψ hψ hrange hzero (r d) (hr d) (fun _ => κ d) (fun _ => hκ d)
  simp_rw [hlaw]
  exact sigmaAxisMeasure_withDensity _ χ (fun d => cutoff_integrable _ _ (hm d) (h01 d))
    (fun d x => (h01 d x).1)

theorem jointBooleanGoodWeight_test_error {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) {η : ℝ}
    (hmass : 1 - η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x)
    (f : (JointBlockParameter B h α → ℝ) → ℝ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    |(∫ x, f x ∂jointBooleanSource h) - ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x * f x| ≤ η := by
  have hs := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  exact density_cutoff_test_error _ volume _ _
    (jointBooleanCutoff_contDiff c sets block v sel ψ hψ r κ).continuous.measurable
    (jointBooleanCutoff_range c sets block v sel ψ hrange r κ) hs.1.continuous.measurable
    (hs.1.continuous.integrable_of_hasCompactSupport hs.2.1) hs.2.2.1
    (jointBooleanGoodWeight_measure c sets block v sel ψ hψ hrange hzero r hr κ hκ) hmass f hf hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedPrincipalInverse
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators ContDiff NNReal

variable {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]

omit [DecidableEq B] [DecidableEq F] in
theorem principalSliceValue_contDiff (c : B → ℝ) (lower width : B × F → ℝ) :
    ContDiff ℝ ∞ (principalSliceValue c lower width) := by
  unfold principalSliceValue
  fun_prop

noncomputable def principalSliceSlope (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) (b : B) (i : F) : ℝ :=
  c b * width (b, i) * ∏ j ∈ Finset.univ.erase i,
    (lower (b, j) + width (b, j) * x (b, j))

theorem principalSliceValue_fderiv_single (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) (b : B) (i : F) :
    fderiv ℝ (principalSliceValue c lower width) x (Pi.single (b, i) 1) =
      principalSliceSlope c lower width x b i := by
  let g := fun b j (y : B × F → ℝ) => lower (b, j) + width (b, j) * y (b, j)
  have hd (b : B) (j : F) : HasFDerivAt (g b j)
      (width (b, j) • (ContinuousLinearMap.proj (b, j) : (B × F → ℝ) →L[ℝ] ℝ)) x := by
    have he : HasFDerivAt (fun y : B × F → ℝ => y (b, j))
        (ContinuousLinearMap.proj (b, j) : (B × F → ℝ) →L[ℝ] ℝ) x :=
      hasFDerivAt_apply (b, j) x
    simpa only [g] using (he.const_mul (width (b, j))).const_add (lower (b, j))
  have hp (b : B) := HasFDerivAt.finsetProd (u := Finset.univ) (fun j _ => hd b j)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hp b).const_mul (c b))
  change fderiv ℝ (fun y => ∑ b, c b * ∏ j, g b j y) x (Pi.single (b, i) 1) = _
  rw [hs.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one, principalSliceSlope, g]
      ring
    · intro j _ hji
      simp [hji]
    · simp
  · intro b' _ hbb
    simp [hbb]
  · simp

omit [Fintype B] [DecidableEq B] in
theorem principalSliceSlope_lower (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) (b : B) (i : F) {a δ r : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hc : a ≤ |c b|)
    (hw : ∀ j, δ ≤ width (b, j))
    (hlower : ∀ j ≠ i, 0 ≤ lower (b, j)) (hx : ∀ j ≠ i, r ≤ x (b, j)) :
    a * δ * (δ * r) ^ (Fintype.card F - 1) ≤ |principalSliceSlope c lower width x b i| := by
  have hfactor (j) (hj : j ∈ Finset.univ.erase i) :
      δ * r ≤ lower (b, j) + width (b, j) * x (b, j) := by
    have hji := Finset.ne_of_mem_erase hj
    exact (mul_le_mul (hw j) (hx j hji) hr (hδ.trans (hw j))).trans
      (le_add_of_nonneg_left (hlower j hji))
  have hprod : (δ * r) ^ (Fintype.card F - 1) ≤
      ∏ j ∈ Finset.univ.erase i, (lower (b, j) + width (b, j) * x (b, j)) := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
      (fun _ _ => mul_nonneg hδ hr) hfactor
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ] using h
  have hp0 := (pow_nonneg (mul_nonneg hδ hr) (Fintype.card F - 1)).trans hprod
  rw [principalSliceSlope, abs_mul, abs_mul, abs_of_nonneg (hδ.trans (hw i)),
    abs_of_nonneg hp0]
  exact mul_le_mul (mul_le_mul hc (hw i) hδ (ha.trans hc)) hprod
    (pow_nonneg (mul_nonneg hδ hr) _) (mul_nonneg (abs_nonneg _) (hδ.trans (hw i)))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ContDiff BigOperators

theorem scalar_identity_inverse_abs_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : a ≠ 0) :
    (a • ContinuousLinearMap.id ℝ E).IsInvertible ∧
      ‖(a • ContinuousLinearMap.id ℝ E).inverse‖ ≤ |a|⁻¹ := by
  let A := a • ContinuousLinearMap.id ℝ E
  let B := a⁻¹ • ContinuousLinearMap.id ℝ E
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := by
    ext x
    simp [A, B, smul_smul, ha]
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E := by
    ext x
    simp [A, B, smul_smul, ha]
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hAB hBA, ?_⟩
  change ‖A.inverse‖ ≤ _
  rw [ContinuousLinearMap.inverse_eq hAB hBA]
  calc
    ‖B‖ = |a|⁻¹ * ‖ContinuousLinearMap.id ℝ E‖ := by
      simp only [B, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |a|⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg _))
      ContinuousLinearMap.norm_id_le

variable {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]

noncomputable def principalSliceSingleton (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) : Unit → ℝ := fun _ => principalSliceValue c lower width x

omit [DecidableEq B] [DecidableEq F] in
theorem principalSliceSingleton_contDiff (c : B → ℝ) (lower width : B × F → ℝ) :
    ContDiff ℝ ∞ (principalSliceSingleton c lower width) :=
  contDiff_pi.mpr (fun _ => principalSliceValue_contDiff c lower width)

theorem principalSliceSingleton_selectedDerivative (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) (b : B) (i : F) :
    selectedDerivative (principalSliceSingleton c lower width)
      (coordinateInjection (fun _ : Unit => (b, i))) x =
      principalSliceSlope c lower width x b i • ContinuousLinearMap.id ℝ (Unit → ℝ) := by
  have hd := (principalSliceSingleton_contDiff c lower width).differentiable (by norm_num)
  have hh := principalSliceValue_fderiv_single c lower width x b i
  change fderiv ℝ (fun y => principalSliceSingleton c lower width y ()) x
    (Pi.single (b, i) 1) = _ at hh
  rw [fderiv_apply (hd x) ()] at hh
  change (fderiv ℝ (principalSliceSingleton c lower width) x (Pi.single (b, i) 1)) () =
    principalSliceSlope c lower width x b i at hh
  ext y u
  cases u
  have hJ : coordinateInjection (fun _ : Unit => (b, i)) y =
      y () • (Pi.single (b, i) 1 : B × F → ℝ) := by
    simp only [coordinateInjection_apply, Fintype.sum_unique, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [selectedDerivative, ContinuousLinearMap.comp_apply, hJ, map_smul,
    smul_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply, hh]
  ring

theorem principalSliceSingleton_inverse_bound (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) (b : B) (i : F) {κ : ℝ} (hκ : 0 < κ)
    (hbound : κ ≤ |principalSliceSlope c lower width x b i|) :
    (selectedDerivative (principalSliceSingleton c lower width)
      (coordinateInjection (fun _ : Unit => (b, i))) x).IsInvertible ∧
      ‖(selectedDerivative (principalSliceSingleton c lower width)
        (coordinateInjection (fun _ : Unit => (b, i))) x).inverse‖ ≤ κ⁻¹ := by
  rw [principalSliceSingleton_selectedDerivative]
  have h := scalar_identity_inverse_abs_bound
    (E := Unit → ℝ) (abs_pos.mp (hκ.trans_le hbound))
  exact ⟨h.1, h.2.trans (inv_anti₀ hκ hbound)⟩

section Joint

variable {D : Type*} [Fintype D]
variable {B F : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
variable [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]

noncomputable def jointSlicedPrincipal (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) :=
  sigmaAxisSampler (fun d => principalSliceSingleton (c d) (lower d) (width d))

noncomputable def jointSlicedInjection (b : ∀ d, B d) (i : ∀ d, F d) :=
  sigmaAxisOperator (fun d => coordinateInjection (fun _ : Unit => (b d, i d)))

theorem jointSlicedInjection_norm_le (b : ∀ d, B d) (i : ∀ d, F d) :
    ‖jointSlicedInjection b i‖ ≤ 1 :=
  sigmaAxisOperator_norm_le _ zero_le_one
    (fun _ => coordinateInjection_norm_le _ (Function.injective_of_subsingleton _))

omit [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)] in
theorem jointSlicedPrincipal_contDiff (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) :
    ContDiff ℝ ∞ (jointSlicedPrincipal c lower width) :=
  sigmaAxisSampler_contDiff _ (fun d => principalSliceSingleton_contDiff (c d) (lower d) (width d))

theorem jointSlicedPrincipal_inverse_bound (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) (b : ∀ d, B d) (i : ∀ d, F d)
    (x : (Σ d, B d × F d) → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ d, κ ≤ |principalSliceSlope (c d) (lower d) (width d)
      (sigmaAxisProjection (fun d => B d × F d) d x) (b d) (i d)|) :
    (selectedDerivative (jointSlicedPrincipal c lower width) (jointSlicedInjection b i) x).IsInvertible ∧
      ‖(selectedDerivative (jointSlicedPrincipal c lower width) (jointSlicedInjection b i) x).inverse‖ ≤ κ⁻¹ := by
  have hi (d) := principalSliceSingleton_inverse_bound (c d) (lower d) (width d)
    (sigmaAxisProjection (fun d => B d × F d) d x) (b d) (i d) hκ (hbound d)
  exact sigmaAxisSampler_inverse_bound _ _ x
    (fun d => (principalSliceSingleton_contDiff (c d) (lower d) (width d)).differentiable
      (by norm_num) _) (fun d => (hi d).1) (inv_nonneg.mpr hκ.le) (fun d => (hi d).2)

theorem jointSlicedPrincipal_perturbed_inverse (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) (b : ∀ d, B d) (i : ∀ d, F d)
    (x : (Σ d, B d × F d) → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ d, κ ≤ |principalSliceSlope (c d) (lower d) (width d)
      (sigmaAxisProjection (fun d => B d × F d) d x) (b d) (i d)|)
    (V : ((Σ d, B d × F d) → ℝ) → ((Σ _d : D, Unit) → ℝ))
    (hsmall : κ⁻¹ * ‖fderiv ℝ V x - fderiv ℝ (jointSlicedPrincipal c lower width) x‖ ≤ 1 / 2) :
    (selectedDerivative V (jointSlicedInjection b i) x).IsInvertible ∧
      ‖(selectedDerivative V (jointSlicedInjection b i) x).inverse‖ ≤ 2 * κ⁻¹ := by
  have hi := jointSlicedPrincipal_inverse_bound c lower width b i x hκ hbound
  apply selected_inverse_perturbation _ V (jointSlicedInjection b i) x hi.1
    ⟨κ⁻¹, inv_nonneg.mpr hκ.le⟩ hi.2
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) (jointSlicedInjection_norm_le b i))
      (inv_nonneg.mpr hκ.le)).trans hsmall

end Joint

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CubeSamplerGoodRegion
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

theorem exists_cube_sampler_good_region {B O J α : Type*}
    [Fintype B] [Fintype O] [Nonempty O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : J → O → B) (hblock : ∀ j, Function.Injective (block j))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ j o, c₀ ≤ |c j (block j o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : J → O → Option α, ∀ η : ℝ, 0 < η →
      let κ := canonicalCubeMinorThreshold J O α h c₀ η
      let r := fun _ : B × Fin h => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2)
      let w := booleanCubeGoodWeight c sets block (⟨0, hh⟩ : Fin h) sel ψ r (fun _ => κ)
      0 < κ ∧ κ ≤ 1 / 2 ∧ ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        (∀ a, 0 ≤ w a) ∧ 1 - η ≤ (∫ a, w a) ∧ (∫ a, |w a|) ≤ 1 ∧
        (∀ a ∈ tsupport w, (∀ z, |a z| ≤ 1) ∧
          ∀ j, κ ≤ |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) a|) ∧
        ∀ f : (BlockParameter B (Fin h) α → ℝ) → ℝ, Measurable f → (∀ a, ‖f a‖ ≤ 1) →
          |(∫ a, f a ∂blockCubeMeasure B (Fin h) α) - ∫ a, w a * f a| ≤ η := by
  obtain ⟨sel, hsel⟩ := exists_canonical_cube_minor_thresholds c sets hsets h hh hcard block hblock hc₀ hc
  refine ⟨sel, ?_⟩
  intro η hη
  let κ := canonicalCubeMinorThreshold J O α h c₀ η
  let r := fun _ : B × Fin h => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2)
  have hκ : 0 < κ := canonicalCubeMinorThreshold_pos J O α hh hc₀ hη
  have hκhalf : κ ≤ 1 / 2 := canonicalCubeMinorThreshold_le_half J O α hh hc₀ hη
  have hr : ∀ i, 0 < r i := fun _ => scalarCubeProductBoundaryRadius_pos (B × Fin h) α (half_pos hη)
  have hs := booleanCubeGoodWeight_spec c sets block (⟨0, hh⟩ : Fin h) sel ψ hψ hrange hzero
    r hr (fun _ => κ) (fun _ => hκ)
  have hmass := booleanCubeGoodWeight_mass_error c sets block (⟨0, hh⟩ : Fin h) sel ψ hψ hrange hone
    (fun _ => κ) (fun _ => hκ) hη (hsel η hη)
  refine ⟨hκ, hκhalf, hs.1, hs.2.1, hs.2.2.1, hmass, hs.2.2.2.1, hs.2.2.2.2, ?_⟩
  intro f hf hbound
  have ht := booleanCubeGoodWeight_test_error c sets block (⟨0, hh⟩ : Fin h) sel ψ hψ hrange hone
    r hr (fun _ => κ) (fun _ => hκ) f hf hbound
  have hb := scalarCubeProductBoundaryRadius_loss (B × Fin h) α (half_pos hη)
  have hp := hsel η hη
  exact ht.trans (by dsimp only [r, κ] at ht ⊢; linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SlicedPrincipalPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators ContDiff

variable {B F : Type*} [Fintype B] [Fintype F]

noncomputable def principalSlicePolynomial (c : B → ℝ) (lower width : B × F → ℝ) :
    MvPolynomial (B × F) ℝ :=
  ∑ b, MvPolynomial.C (c b) * ∏ i,
    (MvPolynomial.C (lower (b, i)) + MvPolynomial.C (width (b, i)) * MvPolynomial.X (b, i))

theorem principalSlicePolynomial_eval [DecidableEq B] [DecidableEq F]
    (c : B → ℝ) (lower width : B × F → ℝ) (x : B × F → ℝ) :
    MvPolynomial.eval x (principalSlicePolynomial c lower width) = principalSliceValue c lower width x := by
  simp [principalSlicePolynomial, principalSliceValue]

theorem principalSlicePolynomial_degree (c : B → ℝ) (lower width : B × F → ℝ) :
    (principalSlicePolynomial c lower width).totalDegree ≤ Fintype.card F := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro b _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : F, 1 := Finset.sum_le_sum (fun i _ => by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (by simp)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp))
    _ = _ := by simp

theorem principalSlicePolynomial_mass (c : B → ℝ) (lower width : B × F → ℝ)
    (hwidth : ∀ p, |lower p| + |width p| ≤ 1) :
    realPolynomialMass (principalSlicePolynomial c lower width) ≤ ∑ b, |c b| := by
  classical
  apply (realPolynomialMass_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  apply (realPolynomialMass_C_mul_le _ _).trans
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (realPolynomialMass_prod_le _ _).trans
  apply Finset.prod_le_one₀ (fun _ _ => realPolynomialMass_nonneg _)
  intro i _
  apply (realPolynomialMass_add_le _ _).trans
  calc
    _ ≤ |lower (b, i)| + |width (b, i)| := by
      rw [realPolynomialMass_C]
      apply add_le_add le_rfl
      simpa only [realPolynomialMass_X, mul_one] using
        realPolynomialMass_C_mul_le (width (b, i)) (MvPolynomial.X (b, i))
    _ ≤ 1 := hwidth (b, i)

section Joint

variable {D : Type*} [Fintype D] {B F : D → Type*}
variable [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
variable [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]

noncomputable def jointSlicedPolynomial (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) (o : Σ _d : D, Unit) :
    MvPolynomial (Σ d, B d × F d) ℝ :=
  MvPolynomial.rename (Sigma.mk o.1) (principalSlicePolynomial (c o.1) (lower o.1) (width o.1))

omit [Fintype D] in
theorem jointSlicedPolynomial_map (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) :
    polynomialVectorMap (jointSlicedPolynomial c lower width) = jointSlicedPrincipal c lower width := by
  funext x o
  change MvPolynomial.eval x (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.eval_rename, principalSlicePolynomial_eval]
  rfl

theorem jointSlicedPrincipal_c2_bounds (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) {m : ℕ}
    (hdegree : ∀ d, Fintype.card (F d) ≤ m)
    (hwidth : ∀ d p, |lower d p| + |width d p| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ d, (∑ b, |c d b|) ≤ C)
    (x : (Σ d, B d × F d) → ℝ) (hx : ∀ p, |x p| ≤ 1) :
    let N := Fintype.card (Σ d, B d × F d)
    ‖jointSlicedPrincipal c lower width x‖ ≤ C ∧
      ‖fderiv ℝ (jointSlicedPrincipal c lower width) x‖ ≤ N * ((m : ℝ) * C) ∧
      ‖fderiv ℝ (fderiv ℝ (jointSlicedPrincipal c lower width)) x‖ ≤
        N * (N * ((m : ℝ) * ((m : ℝ) * C))) := by
  classical
  have hd (o : Σ _d : D, Unit) (p : Σ d, B d × F d) :
      (jointSlicedPolynomial c lower width o).degreeOf p ≤ m :=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans
        ((principalSlicePolynomial_degree _ _ _).trans (hdegree o.1)))
  have hm (o : Σ _d : D, Unit) : realPolynomialMass (jointSlicedPolynomial c lower width o) ≤ C :=
    (realPolynomialMass_rename_le _ _).trans
      ((principalSlicePolynomial_mass _ _ _ (hwidth o.1)).trans (hc o.1))
  have h := polynomialVectorMap_mass_c2_bounds (jointSlicedPolynomial c lower width) hd hC hm x hx
  rwa [jointSlicedPolynomial_map] at h

end Joint

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonStrideCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def commonStrideBox {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) (m : ℕ) (H : I → ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset (fun i => integerProgressionSupport (c i) m (H i))

theorem commonStrideBox_card {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) {m : ℕ} (hm : 0 < m) (H : I → ℕ) :
    (commonStrideBox c m H).card = ∏ i, H i := by
  simp only [commonStrideBox, Fintype.card_piFinset, card_integerProgressionSupport _ _ _ hm]

theorem commonStrideBox_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) {m : ℕ} (hm : 0 < m) (H : I → ℕ) (hH : ∀ i, 0 < H i) :
    (commonStrideBox c m H).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  apply Finset.card_pos.mp
  simpa only [card_integerProgressionSupport _ _ _ hm] using hH i

theorem affine_interval_eq_progression (r m a b : ℕ) :
    (Finset.Ico (a : ℤ) (b : ℤ)).image (fun x => (r : ℤ) + m * x) =
      integerProgressionSupport ((r : ℤ) + m * a) m (b - a) := by
  by_cases hab : a ≤ b
  · have he : (a : ℤ) + (b - a : ℕ) = b := by omega
    rw [integerProgressionSupport_reindex, he]
  · have hi : Finset.Ico (a : ℤ) (b : ℤ) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [Nat.sub_eq_zero_of_le (by omega : b ≤ a), hi, integerProgressionSupport, translateSupport]

theorem commonStrideBox_eq_image {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) (m : ℕ) (H : I → ℕ) :
    commonStrideBox c m H = (integerBox H).image (fun x i => c i + (m : ℤ) * x i) := by
  simp only [commonStrideBox, integerProgressionSupport, translateSupport, Finset.image_image]
  exact Fintype.piFinset_image (fun i x => c i + (m : ℤ) * x) (fun i => Finset.Ico (0 : ℤ) (H i))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def commonStridePoint {I : Type*} (c : I → ℤ) (m : ℕ) (x : I → ℤ) : I → ℤ :=
  fun i => c i + (m : ℤ) * x i

def commonStrideIndex {I : Type*} (c : I → ℤ) (m : ℕ) (y : I → ℤ) : I → ℤ :=
  fun i => (y i - c i) / (m : ℤ)

theorem commonStrideIndex_point {I : Type*} (c : I → ℤ) {m : ℕ} (hm : 0 < m) (x : I → ℤ) :
    commonStrideIndex c m (commonStridePoint c m x) = x := by
  funext i
  simp only [commonStrideIndex, commonStridePoint, add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)

theorem commonStridePoint_injective {I : Type*} (c : I → ℤ) {m : ℕ} (hm : 0 < m) :
    Function.Injective (commonStridePoint c m) :=
  Function.LeftInverse.injective (commonStrideIndex_point c hm)

theorem commonStridePoint_mem {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) (m : ℕ) (H : I → ℕ) {x : I → ℤ} (hx : x ∈ integerBox H) :
    commonStridePoint c m x ∈ commonStrideBox c m H := by
  rw [commonStrideBox_eq_image]
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem integerAffineMap_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a s x : I → ℤ) :
    integerAffineMap (fun i j => if i = j then s i else 0) a x = fun i => a i + s i * x i := by
  funext i
  simp [integerAffineMap, ite_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NestedProgressionReindex
noncomputable section
namespace OAI

section

namespace Erdos3

theorem mem_integerProgressionSupport_iff_parameter (c m x : ℤ) (H : ℕ) :
    x ∈ integerProgressionSupport c m H ↔
      ∃ j : ℤ, 0 ≤ j ∧ j < H ∧ x = c + m * j := by
  rw [integerProgressionSupport, mem_translateSupport, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    have hb := Finset.mem_Ico.mp hj
    change m * j = x - c at he
    exact ⟨j, hb.1, hb.2, by omega⟩
  · rintro ⟨j, hj0, hjH, rfl⟩
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj0, hjH⟩, by simp [integerStrideHom]⟩

theorem exists_nested_progression_affine (c b : ℤ) {m d H L : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hL : 0 < L)
    (hsub : integerProgressionSupport b d L ⊆ integerProgressionSupport c m H) :
    ∃ a s : ℤ, ∀ x : ℤ, 0 ≤ x → x < L →
      0 ≤ a + s * x ∧ a + s * x < H ∧ b + (d : ℤ) * x = c + m * (a + s * x) := by
  have hb := hsub (integerProgressionSupport_point b d L hd 0 hL)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hb
  obtain ⟨a, ha0, haH, hba⟩ := (mem_integerProgressionSupport_iff_parameter c m b H).mp hb
  by_cases hsingle : L = 1
  · refine ⟨a, 0, fun x hx0 hxL => ?_⟩
    have hx : x = 0 := by rw [hsingle] at hxL; omega
    simpa only [hx, mul_zero, add_zero] using And.intro ha0 (And.intro haH hba)
  · have hb1 := hsub (integerProgressionSupport_point b d L hd 1 (by omega))
    simp only [Nat.cast_one, mul_one] at hb1
    obtain ⟨a₁, _, _, hba₁⟩ := (mem_integerProgressionSupport_iff_parameter c m (b + d) H).mp hb1
    let s := a₁ - a
    have hs : (d : ℤ) = m * s := by dsimp [s]; nlinarith [hba, hba₁]
    refine ⟨a, s, fun x hx0 hxL => ?_⟩
    have hinner : b + (d : ℤ) * x ∈ integerProgressionSupport b d L :=
      (mem_integerProgressionSupport_iff_parameter b d _ L).mpr ⟨x, hx0, hxL, rfl⟩
    obtain ⟨j, hj0, hjH, hj⟩ := (mem_integerProgressionSupport_iff_parameter c m _ H).mp (hsub hinner)
    have hpoint : b + (d : ℤ) * x = c + m * (a + s * x) := by rw [hba, hs]; ring
    have hj' : j = a + s * x :=
      mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) (add_left_cancel (hj.symm.trans hpoint))
    exact ⟨hj' ▸ hj0, hj' ▸ hjH, hpoint⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveCyclicCorrelation
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

def intervalCutUpper (S : Finset ℕ) (N a : ℕ) : ℕ :=
  (insert N (S.filter (a < ·))).min' (Finset.insert_nonempty _ _)

theorem intervalCutUpper_le_end (S : Finset ℕ) (N a : ℕ) :
    intervalCutUpper S N a ≤ N :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem intervalCutUpper_le_cut (S : Finset ℕ) (N : ℕ) {a b : ℕ}
    (hb : b ∈ S) (hab : a < b) : intervalCutUpper S N a ≤ b :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, hab⟩))

theorem le_intervalCutUpper (S : Finset ℕ) (N : ℕ) {a : ℕ} (ha : a ≤ N) :
    a ≤ intervalCutUpper S N a := by
  apply Finset.le_min'
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ha
  · exact (Finset.mem_filter.mp hb).2.le

theorem lt_intervalCutUpper (S : Finset ℕ) (N : ℕ) {a : ℕ} (ha : a < N) :
    a < intervalCutUpper S N a := by
  apply (Finset.lt_min'_iff _ _).mpr
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ha
  · exact (Finset.mem_filter.mp hb).2

theorem exists_intervalCut (S : Finset ℕ) (N : ℕ) (hzero : 0 ∈ S)
    {x : ℕ} (hx : x < N) :
    ∃ a ∈ S, a ≤ x ∧ x < intervalCutUpper S N a := by
  let A := S.filter (· ≤ x)
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hzero, Nat.zero_le _⟩⟩
  let a := A.max' hA
  have ha := Finset.mem_filter.mp (Finset.max'_mem A hA)
  refine ⟨a, ha.1, ha.2, ?_⟩
  apply (Finset.lt_min'_iff _ _).mpr
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact hx
  · obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb
    by_contra hxb
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨hbS, by omega⟩
    have hba : b ≤ a := Finset.le_max' A b hbA
    omega

theorem intervalCut_unique (S : Finset ℕ) (N : ℕ) {a b x : ℕ}
    (ha : a ∈ S) (hb : b ∈ S)
    (hax : a ≤ x) (hxa : x < intervalCutUpper S N a)
    (hbx : b ≤ x) (hxb : x < intervalCutUpper S N b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · have hh := intervalCutUpper_le_cut S N hb hab
    omega
  · exact hab
  · have hh := intervalCutUpper_le_cut S N ha hba
    omega

def cyclicCutCell (S : Finset ℕ) (N a : ℕ) : Finset (ZMod N) :=
  cyclicInterval (a : ZMod N) (intervalCutUpper S N a - a)

theorem mem_cyclicCutCell {N : ℕ} [NeZero N] (S : Finset ℕ) {a : ℕ} (ha : a ≤ N)
    (x : ZMod N) : x ∈ cyclicCutCell S N a ↔ a ≤ x.val ∧ x.val < intervalCutUpper S N a :=
  mem_cyclicInterval_representatives a _ (le_intervalCutUpper S N ha)
    (intervalCutUpper_le_end S N a) x

theorem sum_cyclicCutCell_indicator {N : ℕ} [NeZero N] (S : Finset ℕ)
    (hzero : 0 ∈ S) (hbound : ∀ a ∈ S, a ≤ N) (x : ZMod N) :
    (∑ a : S, finiteIndicator (cyclicCutCell S N a) x) = 1 := by
  obtain ⟨a, ha, hax, hxa⟩ := exists_intervalCut S N hzero x.val_lt
  have hmem : x ∈ cyclicCutCell S N a := (mem_cyclicCutCell S (hbound a ha) x).mpr ⟨hax, hxa⟩
  rw [Finset.sum_eq_single (⟨a, ha⟩ : S)]
  · simp only [finiteIndicator, hmem, ite_true]
  · intro b _ hba
    have hnot : x ∉ cyclicCutCell S N b := by
      intro hx
      have hb := (mem_cyclicCutCell S (hbound b b.property) x).mp hx
      have he := intervalCut_unique S N b.property ha hb.1 hb.2 hax hxa
      exact hba (Subtype.ext he)
    simp only [finiteIndicator, hnot, ite_false]
  · simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def cubeRepresentativeSum {d N : ℕ} (k : Fin d → ZMod N) (ω : Fin d → Bool) : ℕ :=
  ∑ i, if ω i then (k i).val else 0

theorem cubeRepresentativeSum_intCast {d N : ℕ} (k : Fin d → ZMod N) (ω : Fin d → Bool) :
    (cubeRepresentativeSum k ω : ℤ) = cubeShift (fun i => ((k i).val : ℤ)) ω := by
  simp [cubeRepresentativeSum, cubeShift]

theorem cubeRepresentativeSum_zmodCast {d N : ℕ} [NeZero N] (k : Fin d → ZMod N) (ω : Fin d → Bool) :
    (cubeRepresentativeSum k ω : ZMod N) = cubeShift k ω := by
  simp [cubeRepresentativeSum, cubeShift]

theorem cubeRepresentativeSum_le {d N : ℕ} [NeZero N]
    (k : Fin d → ZMod N) (ω : Fin d → Bool) : cubeRepresentativeSum k ω ≤ d * N := by
  calc
    _ ≤ ∑ _i : Fin d, N := Finset.sum_le_sum (fun i _ => by
      split_ifs <;> [exact (k i).val_lt.le; exact Nat.zero_le _])
    _ = _ := by simp

def cubeCarryShift (d N : ℕ) (b : (Fin d → Bool) → Fin (d + 1)) : (Fin d → Bool) → ℤ :=
  fun ω => -((b ω).val : ℤ) * N

theorem exists_cube_carry_code {d N : ℕ} [NeZero N]
    (k : Fin d → ZMod N) {a : ℕ} (ha : a < N) :
    ∃ b : (Fin d → Bool) → Fin (d + 1), ∀ ω,
      cyclicTranslationOffset (cubeShift k ω) a =
        cubeShift (fun i => ((k i).val : ℤ)) ω + cubeCarryShift d N b ω := by
  let b (ω : Fin d → Bool) : Fin (d + 1) :=
    ⟨(a + cubeRepresentativeSum k ω) / N, (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by
      have hs := cubeRepresentativeSum_le k ω
      nlinarith)⟩
  refine ⟨b, ?_⟩
  intro ω
  have ha' : (a : ZMod N).val = a := by simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  have hadd := cyclic_representative_add (cubeShift k ω) (a : ZMod N)
  rw [ha'] at hadd
  have hcast : ((a + cubeRepresentativeSum k ω : ℕ) : ZMod N) = cubeShift k ω + (a : ZMod N) := by
    rw [Nat.cast_add, cubeRepresentativeSum_zmodCast, add_comm]
  have hval := congrArg (fun x : ZMod N => (x.val : ℤ)) hcast
  rw [ZMod.val_natCast] at hval
  have hdiv := Nat.mod_add_div (a + cubeRepresentativeSum k ω) N
  have hdiv' := congrArg (fun x : ℕ => (x : ℤ)) hdiv
  simp only [Nat.cast_add, Nat.cast_mul] at hdiv'
  rw [hval, hadd] at hdiv'
  rw [← cubeRepresentativeSum_intCast]
  change (cubeShift k ω).val - (if N - (cubeShift k ω).val ≤ a then (N : ℤ) else 0) =
    (cubeRepresentativeSum k ω : ℤ) + -(((a + cubeRepresentativeSum k ω) / N : ℕ) : ℤ) * N
  nlinarith

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] {N : ℕ}

def commonCyclicCuts (h : ι → ZMod N) : Finset ℕ :=
  (Finset.univ.image (quarterLower N)) ∪ (Finset.univ.image (quarterUpper N)) ∪
    (Finset.univ.image (fun i => N - (h i).val))

theorem quarterLower_mem_commonCyclicCuts (h : ι → ZMod N) (i : Fin 4) :
    quarterLower N i ∈ commonCyclicCuts h := by
  simp only [commonCyclicCuts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨i, rfl⟩)

theorem quarterUpper_mem_commonCyclicCuts (h : ι → ZMod N) (i : Fin 4) :
    quarterUpper N i ∈ commonCyclicCuts h := by
  simp only [commonCyclicCuts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

theorem wrap_mem_commonCyclicCuts (h : ι → ZMod N) (i : ι) :
    N - (h i).val ∈ commonCyclicCuts h := by
  simp only [commonCyclicCuts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, rfl⟩

theorem zero_mem_commonCyclicCuts (h : ι → ZMod N) : 0 ∈ commonCyclicCuts h := by
  simpa only [quarterLower, Fin.val_zero, zero_mul, Nat.zero_div] using
    quarterLower_mem_commonCyclicCuts h 0

theorem commonCyclicCuts_le (h : ι → ZMod N) {a : ℕ} (ha : a ∈ commonCyclicCuts h) : a ≤ N := by
  simp only [commonCyclicCuts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact (quarter_bounds N i).1.trans (quarter_bounds N i).2
  · exact (quarter_bounds N i).2
  · exact Nat.sub_le _ _

theorem commonCyclicCuts_card_le (h : ι → ZMod N) :
    (commonCyclicCuts h).card ≤ Fintype.card ι + 8 := by
  have hL := Finset.card_image_le (s := Finset.univ) (f := quarterLower N)
  have hU := Finset.card_image_le (s := Finset.univ) (f := quarterUpper N)
  have hW := Finset.card_image_le (s := Finset.univ) (f := fun i => N - (h i).val)
  have hLU := Finset.card_union_le (Finset.univ.image (quarterLower N)) (Finset.univ.image (quarterUpper N))
  have hAll := Finset.card_union_le
    ((Finset.univ.image (quarterLower N)) ∪ (Finset.univ.image (quarterUpper N)))
    (Finset.univ.image (fun i => N - (h i).val))
  simp only [Finset.card_univ, Fintype.card_fin] at hL hU hW
  unfold commonCyclicCuts
  omega

theorem exists_mem_cyclicQuarter [NeZero N] (x : ZMod N) : ∃ i, x ∈ cyclicQuarter N i := by
  by_contra hn
  push Not at hn
  have hz (i : Fin 4) : finiteIndicator (cyclicQuarter N i) x = 0 := by
    simp only [finiteIndicator, hn i, ite_false]
  have hs := sum_cyclicQuarter_indicator x
  simp only [hz, Finset.sum_const_zero] at hs
  norm_num at hs

theorem commonCyclicCut_short [NeZero N] (h : ι → ZMod N) {a : ℕ}
    (ha : a ∈ commonCyclicCuts h) :
    2 * (((intervalCutUpper (commonCyclicCuts h) N a - a : ℕ) : ℤ) - 1) < N ∧
    3 * (((intervalCutUpper (commonCyclicCuts h) N a - a : ℕ) : ℤ) - 1) < N := by
  have haN := commonCyclicCuts_le h ha
  have huN := intervalCutUpper_le_end (commonCyclicCuts h) N a
  by_cases he : a = N
  · have hN := NeZero.pos N
    constructor <;> omega
  · have haN' : a < N := by omega
    obtain ⟨i, hi⟩ := exists_mem_cyclicQuarter (a : ZMod N)
    rw [mem_cyclicQuarter, ZMod.val_natCast_of_lt haN'] at hi
    have hub := intervalCutUpper_le_cut (commonCyclicCuts h) N
      (quarterUpper_mem_commonCyclicCuts h i) hi.2
    have h2 := quarter_short N (NeZero.pos N) i
    have h3 := quarter_diameter_lt_third N (NeZero.pos N) i
    constructor <;> omega

theorem sum_commonCyclicCut_indicator [NeZero N] (h : ι → ZMod N) (x : ZMod N) :
    (∑ a : commonCyclicCuts h, finiteIndicator (cyclicCutCell (commonCyclicCuts h) N a) x) = 1 :=
  sum_cyclicCutCell_indicator _ (zero_mem_commonCyclicCuts h)
    (fun _ ha => commonCyclicCuts_le h ha) x

theorem commonCyclicCut_representative [NeZero N] (h : ι → ZMod N) {a : ℕ}
    (ha : a ∈ commonCyclicCuts h) (i : ι) {x : ZMod N}
    (hx : x ∈ cyclicCutCell (commonCyclicCuts h) N a) :
    (((h i + x).val : ℕ) : ℤ) = (x.val : ℤ) + cyclicTranslationOffset (h i) a := by
  have hxi := (mem_cyclicCutCell _ (commonCyclicCuts_le h ha) x).mp hx
  have hw : (N - (h i).val ≤ x.val) ↔ (N - (h i).val ≤ a) := by
    constructor
    · intro hwx
      by_contra hwa
      have hu := intervalCutUpper_le_cut (commonCyclicCuts h) N
        (wrap_mem_commonCyclicCuts h i) (by omega : a < N - (h i).val)
      omega
    · intro hwa
      omega
  rw [cyclic_representative_add, cyclicTranslationOffset]
  simp only [hw]
  ring

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem exists_correlating_commonCyclicCut {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (h : ι → ZMod N) (f u : ZMod N → ℂ) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ B)
    (hc : ρ ≤ ‖finiteCorrelation Finset.univ f u‖) :
    ∃ a : commonCyclicCuts h, (cyclicCutCell (commonCyclicCuts h) N a).Nonempty ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8)) ≤
        ‖finiteCorrelation (cyclicCutCell (commonCyclicCuts h) N a) f u‖ ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8) * B) ≤
        ((cyclicCutCell (commonCyclicCuts h) N a).card : ℝ) / N := by
  have hsum (x : ZMod N) :
      (∑ a : commonCyclicCuts h, u x * finiteIndicator (cyclicCutCell (commonCyclicCuts h) N a) x) = u x := by
    rw [← Finset.mul_sum, sum_commonCyclicCut_indicator, mul_one]
  have hcard : (Fintype.card (commonCyclicCuts h) : ℝ) ≤ (Fintype.card ι : ℝ) + 8 := by
    rw [Fintype.card_coe]
    exact_mod_cast commonCyclicCuts_card_le h
  obtain ⟨a, ha⟩ := exists_correlating_summand Finset.univ_nonempty f u
    (fun a : commonCyclicCuts h => fun x => u x * finiteIndicator (cyclicCutCell (commonCyclicCuts h) N a) x)
    hρ (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 8) hcard (fun x _ => hf x)
    (fun x _ => by rw [hsum, sub_self, norm_zero]; positivity) hc
  have hh := retained_restricted_correlation (cyclicCutCell (commonCyclicCuts h) N a) f u
    (ρ := ρ / (2 * ((Fintype.card ι : ℝ) + 8))) (by positivity) hB
    (fun x _ => hf x) (fun x _ => hu x) ha
  refine ⟨a, hh.1, hh.2.1, ?_⟩
  simpa only [div_div, ZMod.card] using hh.2.2

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

noncomputable def translatedCyclicProduct (h : ι → ZMod N) (u : ι → ℤ → ℂ) (x : ZMod N) : ℂ :=
  ∏ i, u i ((h i + x).val : ℤ)

theorem translatedCyclicProduct_on_cut (h : ι → ZMod N) (u : ι → ℤ → ℂ) {a : ℕ}
    (ha : a ∈ commonCyclicCuts h) {x : ZMod N}
    (hx : x ∈ cyclicCutCell (commonCyclicCuts h) N a) :
    translatedCyclicProduct h u x = ∏ i, u i ((x.val : ℤ) + cyclicTranslationOffset (h i) a) := by
  unfold translatedCyclicProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [commonCyclicCut_representative h ha i hx]

omit [NeZero N] in
theorem translatedCyclicProduct_norm_bound (h : ι → ZMod N) (u : ι → ℤ → ℂ)
    {p : ℝ} (hu : ∀ i x, ‖u i x‖ ≤ Real.exp p) (x : ZMod N) :
    ‖translatedCyclicProduct h u x‖ ≤ Real.exp ((Fintype.card ι : ℝ) * p) := by
  unfold translatedCyclicProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : ι, Real.exp p := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]

theorem translatedCyclicProduct_cut_correlation (h : ι → ZMod N) (u : ι → ℤ → ℂ)
    (f : ZMod N → ℂ) {a : ℕ} (ha : a ∈ commonCyclicCuts h) :
    finiteCorrelation (cyclicCutCell (commonCyclicCuts h) N a) f (translatedCyclicProduct h u) =
      finiteCorrelation (Finset.Ico (a : ℤ) (a + (intervalCutUpper (commonCyclicCuts h) N a - a : ℕ)))
        (fun x => f (x : ZMod N)) (fun x => ∏ i, u i (x + cyclicTranslationOffset (h i) a)) := by
  have haN := commonCyclicCuts_le h ha
  have hupper := intervalCutUpper_le_end (commonCyclicCuts h) N a
  have hle := le_intervalCutUpper (commonCyclicCuts h) N haN
  calc
    _ = finiteCorrelation (cyclicCutCell (commonCyclicCuts h) N a) f
        (fun x => ∏ i, u i ((x.val : ℤ) + cyclicTranslationOffset (h i) a)) := by
      unfold finiteCorrelation
      apply Finset.expect_congr rfl
      intro x hx
      rw [translatedCyclicProduct_on_cut h u ha hx]
    _ = _ := cyclicInterval_representative_correlation (N := N) a
      (intervalCutUpper (commonCyclicCuts h) N a - a) (by omega)
      (commonCyclicCut_short h ha).1 f (fun x => ∏ i, u i (x + cyclicTranslationOffset (h i) a))

theorem exists_correlating_integer_product_interval (h : ι → ZMod N) (u : ι → ℤ → ℂ)
    (f : ZMod N → ℂ) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖translatedCyclicProduct h u x‖ ≤ B)
    (hc : ρ ≤ ‖finiteCorrelation Finset.univ f (translatedCyclicProduct h u)‖) :
    ∃ a : commonCyclicCuts h,
      let len := intervalCutUpper (commonCyclicCuts h) N a - a
      0 < len ∧ a.val + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8)) ≤
        ‖finiteCorrelation (Finset.Ico (a.val : ℤ) (a.val + len)) (fun x => f (x : ZMod N))
          (fun x => ∏ i, u i (x + cyclicTranslationOffset (h i) a))‖ ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8) * B) ≤ (len : ℝ) / N := by
  obtain ⟨a, ha, hcorr, hvol⟩ := exists_correlating_commonCyclicCut h f
    (translatedCyclicProduct h u) hρ hB hf hu hc
  have huN := intervalCutUpper_le_end (commonCyclicCuts h) N a
  have hlen : intervalCutUpper (commonCyclicCuts h) N a - a.val ≤ N := by omega
  have hcard : (cyclicCutCell (commonCyclicCuts h) N a).card =
      intervalCutUpper (commonCyclicCuts h) N a - a.val := cyclicInterval_card _ hlen
  refine ⟨a, ?_, ?_, (commonCyclicCut_short h a.property).1, ?_, ?_⟩
  · rw [← hcard]
    exact ha.card_pos
  · have haN := commonCyclicCuts_le h a.property
    have hal := le_intervalCutUpper (commonCyclicCuts h) N haN
    omega
  · rwa [translatedCyclicProduct_cut_correlation h u f a.property] at hcorr
  · rwa [hcard] at hvol

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def integerCubeProductWithShift {d : ℕ} (R : ℤ → ℂ) (k : Fin d → ℤ)
    (c : (Fin d → Bool) → ℤ) (n : ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (R (n + cubeShift k ω + c ω))

theorem exists_cyclic_cube_product_interval {d N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (R : ℤ → ℂ) (k : Fin d → ZMod N)
    {ρ : ℝ} (hρ : 0 < ρ) (hf : ∀ x, ‖f x‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hcorr : ρ ≤ ‖finiteCorrelation Finset.univ f (cubeProduct (fun n : ZMod N => R n.val) (List.ofFn k))‖) :
    ∃ (b : (Fin d → Bool) → Fin (d + 1)) (a len : ℕ),
      0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      ρ / (2 * ((2 : ℝ) ^ d + 8)) ≤
        ‖finiteCorrelation (Finset.Ico (a : ℤ) (a + len)) (fun n => f (n : ZMod N))
          (integerCubeProductWithShift R (fun i => ((k i).val : ℤ)) (cubeCarryShift d N b))‖ ∧
      ρ / (2 * ((2 : ℝ) ^ d + 8)) ≤ (len : ℝ) / N := by
  classical
  let shifts (ω : Fin d → Bool) := cubeShift k ω
  let u (ω : Fin d → Bool) (n : ℤ) := conjugationPower (booleanWeight ω) (R n)
  have heval (n : ZMod N) : translatedCyclicProduct shifts u n =
      cubeProduct (fun n : ZMod N => R n.val) (List.ofFn k) n := by
    rw [cubeProduct_eq_boolean_product]
    unfold translatedCyclicProduct
    apply Finset.prod_congr rfl
    intro ω _
    simp only [shifts, u, add_comm]
  have hcap (n : ZMod N) : ‖translatedCyclicProduct shifts u n‖ ≤ 1 := by
    rw [heval]
    exact cubeProduct_norm_le_one _ (fun x => hR x.val) _ n
  have hc : ρ ≤ ‖finiteCorrelation Finset.univ f (translatedCyclicProduct shifts u)‖ := by
    simpa only [finiteCorrelation, heval] using hcorr
  obtain ⟨a, hlen, hend, hshort, hcor, hvol⟩ := exists_correlating_integer_product_interval
    shifts u f hρ (by norm_num : (0 : ℝ) < 1) hf hcap hc
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, mul_one] at hcor hvol
  let len := intervalCutUpper (commonCyclicCuts shifts) N a.val - a.val
  have haN : a.val < N := by omega
  obtain ⟨b, hb⟩ := exists_cube_carry_code k haN
  have hprod (n : ℤ) : (∏ ω, u ω (n + cyclicTranslationOffset (shifts ω) a.val)) =
      integerCubeProductWithShift R (fun i => ((k i).val : ℤ)) (cubeCarryShift d N b) n := by
    unfold integerCubeProductWithShift
    apply Finset.prod_congr rfl
    intro ω _
    simp only [u, shifts, hb, add_assoc]
  refine ⟨b, a.val, len, hlen, hend, hshort, ?_, hvol⟩
  simpa only [finiteCorrelation, hprod] using hcor

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def doubleDifferenceCarryShift (N : ℕ) (b : Fin 3 → Fin 3) : Fin 4 → ℤ :=
  ![0, -(b 0).val * (N : ℤ), -(b 1).val * (N : ℤ), -(b 2).val * (N : ℤ)]

def integerDoubleDifferenceWithShift (R : ℤ → ℂ) (k l : ℤ) (c : Fin 4 → ℤ) (n : ℤ) : ℂ :=
  (R (n + c 0) * star (R (n + k + c 1))) *
    star (R (n + l + c 2) * star (R (n + k + l + c 3)))

theorem exists_double_difference_carry_code {N : ℕ} [NeZero N]
    (k l : ZMod N) (a : ℕ) :
    ∃ b : Fin 3 → Fin 3,
      cyclicTranslationOffset k a = k.val + doubleDifferenceCarryShift N b 1 ∧
      cyclicTranslationOffset l a = l.val + doubleDifferenceCarryShift N b 2 ∧
      cyclicTranslationOffset (k + l) a = k.val + l.val + doubleDifferenceCarryShift N b 3 := by
  classical
  let b : Fin 3 → Fin 3 :=
    ![if N - k.val ≤ a then 1 else 0,
      if N - l.val ≤ a then 1 else 0,
      if N - k.val ≤ l.val then (if N - (k + l).val ≤ a then 2 else 1)
        else (if N - (k + l).val ≤ a then 1 else 0)]
  refine ⟨b, ?_, ?_, ?_⟩
  · by_cases hk : N - k.val ≤ a <;>
      simp [cyclicTranslationOffset, doubleDifferenceCarryShift, b, hk, sub_eq_add_neg]
  · by_cases hl : N - l.val ≤ a <;>
      simp [cyclicTranslationOffset, doubleDifferenceCarryShift, b, hl, sub_eq_add_neg]
  · rw [cyclicTranslationOffset, cyclic_representative_add]
    by_cases hkl : N - k.val ≤ l.val <;> by_cases ha : N - (k + l).val ≤ a <;>
      simp [doubleDifferenceCarryShift, b, hkl, ha] <;> ring

set_option maxHeartbeats 580000 in
theorem exists_cyclic_double_difference_interval {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (R : ℤ → ℂ) (k l : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hcorr : ρ ≤ ‖finiteCorrelation Finset.univ f
      (multiplicativeDerivative (multiplicativeDerivative (fun n : ZMod N => R n.val) k) l)‖) :
    ∃ (b : Fin 3 → Fin 3) (a len : ℕ), 0 < len ∧ a + len ≤ N ∧
      2 * ((len : ℤ) - 1) < N ∧
      ρ / 24 ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), f (n : ZMod N) *
        star (integerDoubleDifferenceWithShift R k.val l.val (doubleDifferenceCarryShift N b) n)‖ ∧
      ρ / 24 ≤ (len : ℝ) / N := by
  let shifts : Fin 4 → ZMod N := ![0, k, l, k + l]
  let u : Fin 4 → ℤ → ℂ := ![R, fun n => star (R n), fun n => star (R n), R]
  have heval (n : ZMod N) : translatedCyclicProduct shifts u n =
      multiplicativeDerivative (multiplicativeDerivative (fun n : ZMod N => R n.val) k) l n := by
    simp only [translatedCyclicProduct, shifts, u, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, zero_add,
      multiplicativeDerivative, star_mul, star_star]
    simp only [add_comm k n, add_comm l n, add_assoc, add_comm l k]
    ring_nf
  have hcap (n : ZMod N) : ‖translatedCyclicProduct shifts u n‖ ≤ 1 := by
    rw [heval]
    exact multiplicativeDerivative_norm_le_one
      (multiplicativeDerivative (fun n : ZMod N => R n.val) k)
      (multiplicativeDerivative_norm_le_one (fun n : ZMod N => R n.val)
        (fun x => hR x.val) k) l n
  have hc : ρ ≤ ‖finiteCorrelation Finset.univ f (translatedCyclicProduct shifts u)‖ := by
    simpa only [finiteCorrelation, heval] using hcorr
  obtain ⟨a, hlen, hend, hshort, hcor, hvol⟩ := exists_correlating_integer_product_interval
    shifts u f hρ (by norm_num : (0 : ℝ) < 1) hf hcap hc
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, mul_one] at hcor hvol
  let len := intervalCutUpper (commonCyclicCuts shifts) N a.val - a.val
  have haN : a.val < N := by omega
  have hoff : cyclicTranslationOffset (0 : ZMod N) a.val = 0 := by
    simp [cyclicTranslationOffset, Nat.not_le.mpr haN]
  obtain ⟨b, hk, hl, hkl⟩ := exists_double_difference_carry_code k l a.val
  have hprod (n : ℤ) : (∏ i, u i (n + cyclicTranslationOffset (shifts i) a.val)) =
      integerDoubleDifferenceWithShift R k.val l.val (doubleDifferenceCarryShift N b) n := by
    simp only [Fin.prod_univ_four, shifts, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hoff, hk, hl, hkl,
      integerDoubleDifferenceWithShift, doubleDifferenceCarryShift, star_mul, star_star,
      add_zero, add_assoc]
    ring
  refine ⟨b, a.val, len, hlen, hend, hshort, ?_, hvol⟩
  simpa only [finiteCorrelation, hprod] using hcor

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem re_finiteCorrelation_mul_indicator {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (I : Finset H) (f u : H → ℂ) :
    (finiteCorrelation Finset.univ f (fun x => u x * finiteIndicator I x)).re =
      ((I.card : ℝ) / Fintype.card H) * (finiteCorrelation I f u).re := by
  rw [finiteCorrelation_mul_indicator]
  simp [Complex.mul_re]

theorem retained_restricted_correlation_re {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (I : Finset H) (f u : H → ℂ)
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hf : ∀ x ∈ I, ‖f x‖ ≤ 1) (hu : ∀ x ∈ I, ‖u x‖ ≤ B)
    (hc : ρ ≤ (finiteCorrelation Finset.univ f (fun x => u x * finiteIndicator I x)).re) :
    I.Nonempty ∧ ρ ≤ (finiteCorrelation I f u).re ∧
      ρ / B ≤ (I.card : ℝ) / Fintype.card H := by
  obtain ⟨hI, _, hvol⟩ := retained_restricted_correlation I f u hρ hB hf hu
    (hc.trans (Complex.re_le_norm _))
  rw [re_finiteCorrelation_mul_indicator] at hc
  have hv0 : 0 ≤ (I.card : ℝ) / Fintype.card H := by positivity
  have hv1 : (I.card : ℝ) / Fintype.card H ≤ 1 := by
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast Finset.card_le_univ I
  have hpos : 0 ≤ (finiteCorrelation I f u).re := by
    by_contra hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hv0 (le_of_not_ge hn)
    linarith
  refine ⟨hI, hc.trans ?_, hvol⟩
  exact (mul_le_mul_of_nonneg_right hv1 hpos).trans_eq (one_mul _)

theorem exists_re_correlating_commonCyclicCut {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (h : ι → ZMod N) (f u : ZMod N → ℂ) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ B)
    (hc : ρ ≤ (finiteCorrelation Finset.univ f u).re) :
    ∃ a : commonCyclicCuts h, (cyclicCutCell (commonCyclicCuts h) N a).Nonempty ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8)) ≤
        (finiteCorrelation (cyclicCutCell (commonCyclicCuts h) N a) f u).re ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8) * B) ≤
        ((cyclicCutCell (commonCyclicCuts h) N a).card : ℝ) / N := by
  classical
  let v (a : commonCyclicCuts h) (x : ZMod N) :=
    u x * finiteIndicator (cyclicCutCell (commonCyclicCuts h) N a) x
  have hsum : (fun x => ∑ a : commonCyclicCuts h, v a x) = u := by
    funext x
    change (∑ a : commonCyclicCuts h,
      u x * finiteIndicator (cyclicCutCell (commonCyclicCuts h) N a) x) = u x
    rw [← Finset.mul_sum, sum_commonCyclicCut_indicator, mul_one]
  have hcard : (Fintype.card (commonCyclicCuts h) : ℝ) ≤ (Fintype.card ι : ℝ) + 8 := by
    rw [Fintype.card_coe]
    exact_mod_cast commonCyclicCuts_card_le h
  have hsumre : ρ ≤ ∑ a : commonCyclicCuts h, (finiteCorrelation Finset.univ f (v a)).re := by
    rw [← Complex.re_sum, ← finiteCorrelation_sum_right, hsum]
    exact hc
  have hne : (Finset.univ : Finset (commonCyclicCuts h)).Nonempty :=
    ⟨⟨0, zero_mem_commonCyclicCuts h⟩, Finset.mem_univ _⟩
  have hconstants : (∑ _a : commonCyclicCuts h, ρ / (2 * ((Fintype.card ι : ℝ) + 8))) ≤ ρ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ ((Fintype.card ι : ℝ) + 8) * (ρ / (2 * ((Fintype.card ι : ℝ) + 8))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ρ / 2 := by field_simp
      _ ≤ ρ := by linarith
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le hne (hconstants.trans hsumre)
  obtain ⟨hcell, hcor, hvol⟩ := retained_restricted_correlation_re
    (cyclicCutCell (commonCyclicCuts h) N a) f u
    (ρ := ρ / (2 * ((Fintype.card ι : ℝ) + 8))) (by positivity) hB
    (fun x _ => hf x) (fun x _ => hu x) ha
  refine ⟨a, hcell, hcor, ?_⟩
  simpa only [div_div, ZMod.card] using hvol

theorem exists_re_correlating_integer_product_interval {ι : Type*} [Fintype ι]
    {N : ℕ} [NeZero N] (h : ι → ZMod N) (u : ι → ℤ → ℂ)
    (f : ZMod N → ℂ) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖translatedCyclicProduct h u x‖ ≤ B)
    (hc : ρ ≤ (finiteCorrelation Finset.univ f (translatedCyclicProduct h u)).re) :
    ∃ a : commonCyclicCuts h,
      let len := intervalCutUpper (commonCyclicCuts h) N a - a
      0 < len ∧ a.val + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8)) ≤
        (finiteCorrelation (Finset.Ico (a.val : ℤ) (a.val + len)) (fun x => f (x : ZMod N))
          (fun x => ∏ i, u i (x + cyclicTranslationOffset (h i) a))).re ∧
      ρ / (2 * ((Fintype.card ι : ℝ) + 8) * B) ≤ (len : ℝ) / N := by
  obtain ⟨a, ha, hcorr, hvol⟩ := exists_re_correlating_commonCyclicCut h f
    (translatedCyclicProduct h u) hρ hB hf hu hc
  have huN := intervalCutUpper_le_end (commonCyclicCuts h) N a
  have hlen : intervalCutUpper (commonCyclicCuts h) N a - a.val ≤ N := by omega
  have hcard : (cyclicCutCell (commonCyclicCuts h) N a).card =
      intervalCutUpper (commonCyclicCuts h) N a - a.val := cyclicInterval_card _ hlen
  refine ⟨a, ?_, ?_, (commonCyclicCut_short h a.property).1, ?_, ?_⟩
  · rw [← hcard]
    exact ha.card_pos
  · have haN := commonCyclicCuts_le h a.property
    have hal := le_intervalCutUpper (commonCyclicCuts h) N haN
    omega
  · rwa [translatedCyclicProduct_cut_correlation h u f a.property] at hcorr
  · rwa [hcard] at hvol

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NestedBoxReindex
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_nested_box_affine {I : Type*} [Fintype I] [DecidableEq I]
    (c b : I → ℤ) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (H L : I → ℕ) (hL : ∀ i, 0 < L i)
    (hsub : commonStrideBox b d L ⊆ commonStrideBox c m H) :
    ∃ (A : I → I → ℤ) (a : I → ℤ), ∀ x ∈ integerBox L,
      integerAffineMap A a x ∈ integerBox H ∧
      commonStridePoint b d x = commonStridePoint c m (integerAffineMap A a x) := by
  have haxis (i : I) : (integerProgressionSupport (b i) d (L i)).Nonempty :=
    Finset.card_pos.mp (by simpa only [card_integerProgressionSupport _ _ _ hd] using hL i)
  have hcoord (i : I) := piFinset_axis_subset _ _ haxis hsub i
  choose a s ha using fun i => exists_nested_progression_affine (c i) (b i) hm hd (hL i) (hcoord i)
  refine ⟨(fun i j => if i = j then s i else 0), a, fun x hx => ?_⟩
  rw [integerAffineMap_diagonal]
  have hb (i : I) := ha i (x i) ((mem_integerBox L x).mp hx i).1 ((mem_integerBox L x).mp hx i).2
  refine ⟨(mem_integerBox H _).mpr (fun i => ⟨(hb i).1, (hb i).2.1⟩), ?_⟩
  funext i
  exact (hb i).2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonStrideGowersTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem integerProgression_image_zmod {m M : ℕ} (hm : 0 < m) (hmM : m ∣ M)
    (c : ℤ) (H : ℕ) (y : ZMod M) :
    y ∈ (integerProgressionSupport c m H).image (fun x : ℤ => (x : ZMod M)) ↔
      y ∈ cyclicInterval (c : ZMod M) (m * H) ∧
        ZMod.castHom hmM (ZMod m) y = (c : ZMod m) := by
  constructor
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi, hr⟩ := (mem_integerProgressionSupport_iff c m H hm x).mp hx
    refine ⟨?_, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨(x - c).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · have he : ((x - c).toNat : ℤ) = x - c := Int.toNat_of_nonneg (by omega)
        omega
      · have he : ((x - c).toNat : ℤ) = x - c := Int.toNat_of_nonneg (by omega)
        have hc := congrArg (fun z : ℤ => (z : ZMod M)) he
        push_cast at hc
        rw [hc]
        ring
    · simpa only [map_intCast] using hr
  · rintro ⟨hy, hr⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have hnlt := Finset.mem_range.mp hn
    have hz : (n : ZMod m) = 0 := by
      simpa only [map_add, map_intCast, map_natCast, add_eq_left] using hr
    apply Finset.mem_image.mpr
    refine ⟨c + n, (mem_integerProgressionSupport_iff c m H hm _).mpr ?_, by push_cast; rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    simp only [Int.cast_add, Int.cast_natCast, hz, add_zero]

variable {I : Type*} [Fintype I] [DecidableEq I]

def productResidueHom (N : I → ℕ) (m : ℕ) (hmN : ∀ i, m ∣ N i) :
    (∀ i, ZMod (N i)) →+ (I → ZMod m) where
  toFun x i := ZMod.castHom (hmN i) (ZMod m) (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ _ _

def productZmodReduction (N : I → ℕ) : (I → ℤ) →+ (∀ i, ZMod (N i)) where
  toFun x i := x i
  map_zero' := by funext i; exact Int.cast_zero
  map_add' x y := by funext i; exact Int.cast_add _ _

theorem commonStrideBox_image_zmod (N : I → ℕ) (c : I → ℤ) (m : ℕ) (H : I → ℕ)
    (hm : 0 < m) (hmN : ∀ i, m ∣ N i) (y : ∀ i, ZMod (N i)) :
    y ∈ (commonStrideBox c m H).image (productZmodReduction N) ↔
      y ∈ cyclicProductBox N (fun i => (c i : ZMod (N i))) (fun i => m * H i) ∧
        productResidueHom N m hmN y = fun i => (c i : ZMod m) := by
  have he : (commonStrideBox c m H).image (productZmodReduction N) =
      Fintype.piFinset (fun i => (integerProgressionSupport (c i) m (H i)).image
        (fun x : ℤ => (x : ZMod (N i)))) := by
    exact (Fintype.piFinset_image (fun i (x : ℤ) => (x : ZMod (N i))) _).symm
  rw [he, Fintype.mem_piFinset]
  simp only [integerProgression_image_zmod hm (hmN _), cyclicProductBox, Fintype.mem_piFinset,
    productResidueHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff, forall_and]

end Erdos3

end

section

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [DecidableEq B]

theorem finiteSupportGowersNorm_image_map (j : ℕ) (φ : A →+ B) (Q : Finset A)
    (hφ : ReflectsPairSums φ (Q : Set A)) (f : B → ℂ) :
    finiteSupportGowersNorm j (Q.image φ) f =
      finiteSupportGowersNorm j Q (fun x => f (φ x)) := by
  calc
    _ = finiteSupportGowersNorm j (Q.image φ)
        (imageExtension φ Q (fun x => f (φ x))) := by
      apply finiteSupportGowersNorm_congr_on
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (imageExtension_apply hφ.injOn (fun x => f (φ x)) hx).symm
    _ = _ := finiteSupportGowersNorm_imageExtension hφ j _

variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateStrideHom (d : ℤ) : (I → ℤ) →+ (I → ℤ) where
  toFun x i := d * x i
  map_zero' := by funext i; exact mul_zero d
  map_add' x y := by funext i; exact mul_add _ _ _

omit [Fintype I] [DecidableEq I] in
theorem coordinateStrideHom_injective {d : ℤ} (hd : d ≠ 0) :
    Function.Injective (coordinateStrideHom (I := I) d) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ hd (congrFun h i)

omit [Fintype I] [DecidableEq I] in
theorem coordinateStrideHom_reflectsPairSums {d : ℤ} (hd : d ≠ 0) (Q : Set (I → ℤ)) :
    ReflectsPairSums (coordinateStrideHom d) Q := by
  intro a _ b _ c _ e _ h
  apply coordinateStrideHom_injective hd
  simpa only [map_add] using h

theorem finiteSupportGowersNorm_commonStride (q : ℕ) (c : I → ℤ)
    {d : ℕ} (hd : 0 < d) (H : I → ℕ) (f : (I → ℤ) → ℂ) :
    finiteSupportGowersNorm q (commonStrideBox c d H) f =
      finiteSupportGowersNorm q (integerBox H) (fun x => f (commonStridePoint c d x)) := by
  have he : commonStrideBox c d H =
      translateSupport c ((integerBox H).image (coordinateStrideHom (d : ℤ))) := by
    rw [commonStrideBox_eq_image]
    simp only [translateSupport, Finset.image_image]
    rfl
  rw [he, finiteSupportGowersNorm_translate]
  exact finiteSupportGowersNorm_image_map q (coordinateStrideHom (d : ℤ)) (integerBox H)
    (coordinateStrideHom_reflectsPairSums (by exact_mod_cast hd.ne') _) _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem commonStride_gowers_transfer (j : ℕ) (N H : I → ℕ) [∀ i, NeZero (N i)]
    (c : I → ℤ) {d : ℕ} (hd : 0 < d) (hH : ∀ i, 0 < H i)
    (hsub : ∀ i, integerProgressionSupport (c i) d (H i) ⊆ Finset.Ico (0 : ℤ) (N i))
    (f : (I → ℤ) → ℂ) (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hlarge : η ≤ ((∏ i, H i : ℕ) : ℝ) / ((∏ i, 4 * (d * N i) : ℕ) : ℝ) *
      finiteSupportGowersNorm (j + 2) (integerBox H)
        (fun x => f (commonStridePoint c d x))) :
    (η / 2) ^ (2 ^ (j + 2) * Fintype.card I + 1) /
      (4 * (Fintype.card I + 1)) ^ Fintype.card I ≤
        finiteSupportGowersNorm (j + 2) (integerBox N) f := by
  let M : I → ℕ := fun i => 4 * (d * N i)
  let : NeZero d := ⟨hd.ne'⟩
  let : ∀ i, NeZero (M i) := fun i => inferInstanceAs (NeZero (4 * (d * N i)))
  have hdiv (i) : d ∣ M i := ⟨4 * N i, by dsimp only [M]; ring⟩
  have hQP : commonStrideBox c d H ⊆ integerBox N := by
    intro x hx
    exact (mem_integerBox N x).mpr (fun i => Finset.mem_Ico.mp
      (hsub i ((Fintype.mem_piFinset.mp hx) i)))
  have hembed : ReflectsPairSums (productZmodReduction M) (integerBox N : Set (I → ℤ)) := by
    change ReflectsPairSums (boxReduction (fun i => d * N i)) _
    apply (boxReduction_reflectsPairSums (fun i => d * N i)).mono
    intro x hx
    apply (mem_integerBox _ x).mpr
    intro i
    have hi := (mem_integerBox N x).mp hx i
    have hN : N i ≤ d * N i := by nlinarith
    exact ⟨hi.1, hi.2.trans_le (by exact_mod_cast hN)⟩
  apply finiteSupport_product_fiber_transfer M j (productZmodReduction M) (integerBox N)
    (commonStrideBox c d H) (commonStrideBox_nonempty c hd H hH) hQP hembed
    (productResidueHom M d hdiv) (fun i => (c i : ZMod d))
    (fun i => (c i : ZMod (M i))) (fun i => d * H i)
    (commonStrideBox_image_zmod M c d H hd hdiv) f hf hη hη1
  simpa only [commonStrideBox_card c hd H, Fintype.card_pi, ZMod.card,
    finiteSupportGowersNorm_commonStride (j + 2) c hd H f] using hlarge

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteCommonStrideFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def finiteCommonStrideFamily {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (C : I → Finset (Finset ℤ)) : Finset (Finset (I → ℤ)) :=
  (Finset.univ : Finset (Fin M × (I → Fin M))).biUnion (fun q =>
    (Fintype.piFinset C).image (fun S => Fintype.piFinset (fun i =>
      (S i).image (fun x => ((q.2 i).val : ℤ) + (q.1.val + 1 : ℕ) * x))))

theorem finiteCommonStrideFamily_card {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (C : I → Finset (Finset ℤ)) :
    (finiteCommonStrideFamily M C).card ≤ M ^ (Fintype.card I + 1) * ∏ i, (C i).card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _q : Fin M × (I → Fin M), (Fintype.piFinset C).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp [Fintype.card_piFinset, pow_succ, mul_assoc, mul_comm]

theorem mem_finiteCommonStrideFamily {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (C : I → Finset (Finset ℤ)) {m : ℕ} (hm : 0 < m) (hmM : m ≤ M)
    (r : I → ℕ) (hr : ∀ i, r i < M) (S : I → Finset ℤ) (hS : ∀ i, S i ∈ C i) :
    Fintype.piFinset (fun i => (S i).image (fun x => (r i : ℤ) + m * x)) ∈
      finiteCommonStrideFamily M C := by
  apply Finset.mem_biUnion.mpr
  refine ⟨(⟨m - 1, by omega⟩, fun i => ⟨r i, hr i⟩), Finset.mem_univ _, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨S, Fintype.mem_piFinset.mpr hS, by simp only [Nat.sub_add_cancel hm]⟩

theorem finiteCommonStrideFamily_shape {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (C : I → Finset (Finset ℤ))
    (hshape : ∀ i S, S ∈ C i → ∃ a b : ℕ, S = Finset.Ico (a : ℤ) (b : ℤ))
    {A : Finset (I → ℤ)} (hA : A ∈ finiteCommonStrideFamily M C) :
    ∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ), 0 < m ∧ m ≤ M ∧ A = commonStrideBox c m H := by
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hA
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
  choose a b hab using fun i => hshape i (S i) (Fintype.mem_piFinset.mp hS i)
  refine ⟨(fun i => ((q.2 i).val : ℤ) + (q.1.val + 1 : ℕ) * a i), q.1.val + 1,
    (fun i => b i - a i), by omega, by omega, ?_⟩
  congr 1
  funext i
  rw [hab i, affine_interval_eq_progression]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CommonStrideResidueGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

theorem commonStridePoint_index_of_modEq {I : Type*} (c : I → ℤ) (m : ℕ) (y : I → ℤ)
    (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) :
    commonStridePoint c m (commonStrideIndex c m y) = y := by
  funext i
  have hd := Int.modEq_iff_dvd.mp (hy i).symm
  change c i + (m : ℤ) * ((y i - c i) / (m : ℤ)) = y i
  rw [mul_comm, Int.ediv_mul_cancel hd]
  omega

theorem commonStrideIndex_difference {I : Type*} (c : I → ℤ) (m : ℕ) (y z : I → ℤ)
    (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) (hz : ∀ i, z i ≡ c i [ZMOD (m : ℤ)]) (i : I) :
    (m : ℤ) * (commonStrideIndex c m y i - commonStrideIndex c m z i) = y i - z i := by
  have hye := congrFun (commonStridePoint_index_of_modEq c m y hy) i
  have hze := congrFun (commonStridePoint_index_of_modEq c m z hz) i
  change c i + (m : ℤ) * commonStrideIndex c m y i = y i at hye
  change c i + (m : ℤ) * commonStrideIndex c m z i = z i at hze
  calc
    _ = (c i + (m : ℤ) * commonStrideIndex c m y i) -
        (c i + (m : ℤ) * commonStrideIndex c m z i) := by ring
    _ = _ := by rw [hye, hze]

theorem commonStrideIndex_period {I : Type*} (c : I → ℤ) {m : ℕ} (hm : 0 < m)
    (q : ℕ) (y z : I → ℤ)
    (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) (hz : ∀ i, z i ≡ c i [ZMOD (m : ℤ)])
    (hperiod : ∀ i, ((m * q : ℕ) : ℤ) ∣ (y i - z i)) :
    ∀ i, (q : ℤ) ∣ commonStrideIndex c m y i - commonStrideIndex c m z i := by
  intro i
  apply (mul_dvd_mul_iff_left (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)).mp
  rw [commonStrideIndex_difference c m y z hy hz i]
  simpa only [Nat.cast_mul] using hperiod i

theorem commonStrideIndex_abs_difference {I : Type*} (c : I → ℤ) (m : ℕ) (y z : I → ℤ)
    (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) (hz : ∀ i, z i ≡ c i [ZMOD (m : ℤ)]) (i : I) :
    (m : ℝ) * |(commonStrideIndex c m y i : ℝ) - (commonStrideIndex c m z i : ℝ)| =
      |(y i : ℝ) - (z i : ℝ)| := by
  have he : (m : ℝ) * ((commonStrideIndex c m y i : ℝ) - (commonStrideIndex c m z i : ℝ)) =
      (y i : ℝ) - (z i : ℝ) := by
    exact_mod_cast commonStrideIndex_difference c m y z hy hz i
  calc
    _ = |(m : ℝ) * ((commonStrideIndex c m y i : ℝ) - (commonStrideIndex c m z i : ℝ))| := by
      rw [abs_mul, (show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m))]
    _ = _ := congrArg abs he

theorem commonStrideIndex_distance_le {I : Type*} (c : I → ℤ) {m : ℕ} (hm : 0 < m)
    (y z : I → ℤ) (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) (hz : ∀ i, z i ≡ c i [ZMOD (m : ℤ)])
    (A : I → ℝ) (δ : ℝ) (hdist : ∀ i, |(y i : ℝ) - (z i : ℝ)| ≤ (m : ℝ) * A i * δ) :
    ∀ i, |(commonStrideIndex c m y i : ℝ) - (commonStrideIndex c m z i : ℝ)| ≤ A i * δ := by
  intro i
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp
  rw [commonStrideIndex_abs_difference c m y z hy hz i]
  simpa only [mul_assoc] using hdist i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AuxiliaryStrideGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

theorem mem_boxAuxiliaryCell_iff {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b : I → ℤ)
    (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (k : AuxiliaryBoxLabels P M d u) (x : IntegerResidueBox a (fun i => a i + N i) r b) :
    x ∈ partitionCell (boxAuxiliaryCell a N P M d hd u r b hbase) k ↔
      ∀ i, (intervalCellLower (a i) (P i) (k i).1 ≤ (x i).val ∧
        (x i).val < intervalCellUpper (a i) (P i) (k i).1) ∧
        (x i).val ≡ ((k i).2.val.val : ℤ) [ZMOD (d i : ℤ)] := by
  simp only [mem_partitionCell, boxAuxiliaryCell, funext_iff]
  apply forall_congr'
  intro i
  exact intervalAuxiliaryCell_eq_iff (a i) (P i) (hstep i) (M i) (d i) (hd i)
    (u i) (r i) (b i) (hbase i) (x i) (k i)

theorem boxAuxiliaryCell_same_piece {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1)
    (M d : I → ℕ) (hd : ∀ i, 0 < d i) (u r b s c : I → ℤ)
    (hbaseR : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M i : ℤ)])
    (hbaseS : ∀ i (x : ℤ), x ≡ c i [ZMOD s i] → x ≡ u i [ZMOD (M i : ℤ)])
    (k : AuxiliaryBoxLabels P M d u)
    (x : IntegerResidueBox a (fun i => a i + N i) r b)
    (y : IntegerResidueBox a (fun i => a i + N i) s c)
    (hx : x ∈ partitionCell (boxAuxiliaryCell a N P M d hd u r b hbaseR) k)
    (hy : y ∈ partitionCell (boxAuxiliaryCell a N P M d hd u s c hbaseS) k) :
    ∀ i, (d i : ℤ) ∣ (x i).val - (y i).val ∧
      |((x i).val : ℝ) - ((y i).val : ℝ)| < ((P i).length (k i).1 : ℝ) := by
  have hx' := (mem_boxAuxiliaryCell_iff a N P hstep M d hd u r b hbaseR k x).mp hx
  have hy' := (mem_boxAuxiliaryCell_iff a N P hstep M d hd u s c hbaseS k y).mp hy
  intro i
  refine ⟨Int.modEq_iff_dvd.mp ((hy' i).2.trans (hx' i).2.symm), ?_⟩
  have hxi := (hx' i).1
  have hyi := (hy' i).1
  have hw := intervalCell_width (a i) (P i) (k i).1
  have hdiff : |(x i).val - (y i).val| < ((P i).length (k i).1 : ℤ) :=
    abs_lt.mpr ⟨by omega, by omega⟩
  exact_mod_cast hdiff

end Erdos3

end

section

namespace Erdos3

theorem commonStrideIndex_bound {I : Type*} (c : I → ℤ) {m : ℕ} (hm : 0 < m)
    (y : I → ℤ) (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) (A : I → ℝ)
    (hbound : ∀ i, |(y i : ℝ) - (c i : ℝ)| ≤ (m : ℝ) * A i) :
    ∀ i, |(commonStrideIndex c m y i : ℝ)| ≤ A i := by
  have h := commonStrideIndex_distance_le c hm y c hy (fun i => Int.ModEq.refl (c i)) A 1
    (by simpa only [mul_one] using hbound)
  simpa only [commonStrideIndex, sub_self, Int.zero_ediv, Int.cast_zero, sub_zero, mul_one] using h

theorem auxiliaryPiece_stride_geometry {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (Q : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (Q i).step k = 1) (M q : ℕ) (hM : 0 < M) (hq : 0 < q)
    (u r b : I → ℤ) (hbase : ∀ i (x : ℤ), x ≡ b i [ZMOD r i] → x ≡ u i [ZMOD (M : ℤ)])
    (k : AuxiliaryBoxLabels Q (fun _ => M) (fun _ => M * q) u)
    (y : IntegerResidueBox a (fun i => a i + N i) r b)
    (z : IntegerResidueBox a (fun i => a i + N i) (fun _ => (M : ℤ)) u)
    (hy : y ∈ partitionCell (boxAuxiliaryCell a N Q (fun _ => M) (fun _ => M * q)
      (fun _ => Nat.mul_pos hM hq) u r b hbase) k)
    (hz : z ∈ partitionCell (baseAuxiliaryBoxCell a N Q (fun _ => M) (fun _ => M * q)
      (fun _ => Nat.mul_pos hM hq) u) k)
    (A : I → ℝ) (δ : ℝ)
    (hwidth : ∀ i, ((Q i).length (k i).1 : ℝ) ≤ (M : ℝ) * A i * δ) :
    (∀ i, (q : ℤ) ∣ commonStrideIndex u M (fun j => (y j).val) i -
      commonStrideIndex u M (fun j => (z j).val) i) ∧
    (∀ i, |(commonStrideIndex u M (fun j => (y j).val) i : ℝ) -
      (commonStrideIndex u M (fun j => (z j).val) i : ℝ)| ≤ A i * δ) := by
  have hgeom := boxAuxiliaryCell_same_piece a N Q hstep (fun _ => M) (fun _ => M * q)
    (fun _ => Nat.mul_pos hM hq) u r b (fun _ => (M : ℤ)) u hbase (fun _ _ hx => hx) k y z hy hz
  have hmy : ∀ i, (y i).val ≡ u i [ZMOD (M : ℤ)] :=
    fun i => hbase i (y i).val (Finset.mem_filter.mp (y i).property).2
  have hmz : ∀ i, (z i).val ≡ u i [ZMOD (M : ℤ)] :=
    fun i => (Finset.mem_filter.mp (z i).property).2
  exact ⟨commonStrideIndex_period u hM q _ _ hmy hmz (fun i => (hgeom i).1),
    commonStrideIndex_distance_le u hM _ _ hmy hmz A δ (fun i => (hgeom i).2.le.trans (hwidth i))⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AuxiliaryResidueLocalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_auxiliary_residue_piece {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N H : I → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i)
    (M d J : I → ℕ) (hM : ∀ i, 0 < M i) (hd : ∀ i, 0 < d i) (hJ : ∀ i, 0 < J i)
    (u w : I → ℤ) (hw : ∀ i, w i ≡ u i [ZMOD (M i : ℤ)])
    (hcop : ∀ i, (M i * d i).Coprime (J i)) {ε : ℝ} (hε : ε < 1 / 2)
    (hsmall : (∑ i, (Nat.lcm (M i) (d i) * J i : ℕ) / (H i : ℝ)) ≤ ε)
    (f : IntegerResidueBox a (fun i => a i + N i) (fun i => (M i : ℤ)) u → ℂ)
    (g : IntegerResidueBox a (fun i => a i + N i) (fun i => (M i * J i : ℕ)) w → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    let P := comparableBoxPartitions N H hH hHN
    ∃ k : AuxiliaryBoxLabels P M d u,
      0 < (partitionCell (baseAuxiliaryBoxCell a N P M d hd u) k).card ∧
      0 < (partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k).card ∧
      ‖(𝔼 x, f x) - (𝔼 x, g x)‖ - 8 * ε ≤
        ‖(𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell a N P M d hd u) k, f x) -
          (𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k, g x)‖ := by
  intro P
  let := auxiliaryBoxLabels_nonempty P (comparableBoxPartitions_nonempty N H hH hHN) M d hd u
  have hstep : ∀ i k, (P i).step k = 1 := comparableBoxPartitions_step N H hH hHN
  have hpos : ∀ i k, 0 < (P i).length k := fun i k =>
    (hH i).trans_le (comparableBoxPartitions_length N H hH hHN i k).1
  let lo : AuxiliaryBoxLabels P M d u → I → ℤ :=
    fun k i => intervalCellLower (a i) (P i) (k i).1
  let hi : AuxiliaryBoxLabels P M d u → I → ℤ :=
    fun k i => intervalCellUpper (a i) (P i) (k i).1
  let R : I → ℤ := fun i => Nat.lcm (M i) (d i)
  let S : I → ℤ := fun i => (Nat.lcm (M i) (d i) * J i : ℕ)
  let v : AuxiliaryBoxLabels P M d u → I → ℤ := fun k i => (k i).2.baseValue
  let z : AuxiliaryBoxLabels P M d u → I → ℤ := fun k i => (k i).2.refinedValue (hcop i) (w i)
  have hL : ∀ i, 0 < Nat.lcm (M i) (d i) := fun i =>
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hM i).ne' (hd i).ne')
  have hRpos : ∀ i, 0 < R i := by
    intro i
    dsimp only [R]
    exact_mod_cast hL i
  have hSpos : ∀ i, 0 < S i := by
    intro i
    dsimp only [S]
    exact_mod_cast Nat.mul_pos (hL i) (hJ i)
  have hsmallS : (∑ i, (S i : ℝ) / (H i : ℝ)) ≤ ε := by
    simpa only [S, Int.cast_natCast] using hsmall
  have hsmallR : (∑ i, (R i : ℝ) / (H i : ℝ)) ≤ ε := by
    apply le_trans (Finset.sum_le_sum fun i _ => ?_) hsmallS
    apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hle : Nat.lcm (M i) (d i) ≤ Nat.lcm (M i) (d i) * J i := by
      nlinarith [hJ i]
    dsimp only [R, S]
    exact_mod_cast hle
  have hbox : ∀ k i, lo k i < hi k i := by
    intro k i
    apply sub_pos.mp
    change 0 < intervalCellUpper (a i) (P i) (k i).1 - intervalCellLower (a i) (P i) (k i).1
    rw [intervalCell_width]
    exact_mod_cast hpos i (k i).1
  have hR : ∀ k, (∑ i, (R i : ℝ) / ((hi k i - lo k i : ℤ) : ℝ)) ≤ ε :=
    fun k => (comparableBoxPartitions_ratio_le a N H hH hHN R (fun i => (hRpos i).le)
      (fun i => (k i).1)).trans hsmallR
  have hS : ∀ k, (∑ i, (S i : ℝ) / ((hi k i - lo k i : ℤ) : ℝ)) ≤ ε :=
    fun k => (comparableBoxPartitions_ratio_le a N H hH hHN S (fun i => (hSpos i).le)
      (fun i => (k i).1)).trans hsmallS
  let F : AuxiliaryBoxLabels P M d u → ℂ := fun k =>
    𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell a N P M d hd u) k, f x
  let G : AuxiliaryBoxLabels P M d u → ℂ := fun k =>
    𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k, g x
  have hG : ∀ k, ‖G k‖ ≤ 1 := by
    intro k
    let A := partitionCell (refinedAuxiliaryBoxCell a N P M d J hd u w hw) k
    change ‖𝔼 x ∈ A, g x‖ ≤ 1
    by_cases hA : A.Nonempty
    · apply (RCLike.norm_expect_le (K := ℂ)).trans
      exact (Finset.expect_le_expect (fun x _ => hg x)).trans_eq (Finset.expect_const hA 1)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hA
      simp only [he, Finset.expect_empty, norm_zero, zero_le_one]
  obtain ⟨k, hkr, hks, hgap⟩ := exists_rectangular_residue_piece_discrepancy
    lo hi R S v z hbox hRpos hSpos hε hR hS F G hG
  have hmR := boxAuxiliaryCell_mixture a N P hstep hpos M d hd u (fun i => (M i : ℤ)) u
    (fun _ _ hx => hx) R v (fun k i => (k i).2.baseConstraint_iff) f
  have hmS := boxAuxiliaryCell_mixture a N P hstep hpos M d hd u (fun i => (M i * J i : ℕ)) w
    (fun i => refinedResidue_implies_base (M i) (J i) (u i) (w i) (hw i)) S z
    (fun k i => (k i).2.refinedConstraint_iff (hcop i) (w i) (hw i)) g
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hmR hmS
  dsimp only [F, G, lo, hi, baseAuxiliaryBoxCell, refinedAuxiliaryBoxCell] at hgap
  rw [← hmR, ← hmS] at hgap
  refine ⟨k, ?_, ?_, hgap⟩
  · rw [baseAuxiliaryBoxCell_card a N P hstep hpos M d hd u]
    exact Nat.cast_pos.mp hkr
  · rw [refinedAuxiliaryBoxCell_card a N P hstep hpos M d J hd u w hw hcop]
    exact Nat.cast_pos.mp hks

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TailReflectionInduction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_family_reflected_correlation
    {T G : Type*} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
    (F : T → G → G → ℂ) (b₁ b₂ b₃ : T → G → ℂ)
    (hb₁ : ∀ t x, ‖b₁ t x‖ ≤ 1) (hb₂ : ∀ t y, ‖b₂ t y‖ ≤ 1)
    (hb₃ : ∀ t z, ‖b₃ t z‖ ≤ 1) :
    ∃ (z : G) (b : T → G → ℂ), (∀ t y, ‖b t y‖ ≤ 1) ∧
      ‖𝔼 t, 𝔼 x, 𝔼 y, F t y x * b₁ t x * b₂ t y * b₃ t (x + y)‖ ^ 2 ≤
        (𝔼 t, 𝔼 y, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
          b t y * star (b t y')).re := by
  let B (z : G) (t : T) (y : G) := b₂ t y * star (b₃ t (z - y))
  let v (y : G) (u : T × G) := F u.1 y u.2 * b₂ u.1 y * b₃ u.1 (u.2 + y)
  have hleft : (𝔼 u : T × G, b₁ u.1 u.2 * (𝔼 y, v y u)) =
      𝔼 t, 𝔼 x, 𝔼 y, F t y x * b₁ t x * b₂ t y * b₃ t (x + y) := by
    simp_rw [expect_prod_split, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    dsimp only [v]
    ring
  have hchange (t : T) : (𝔼 y, 𝔼 y', 𝔼 x,
      v y (t, x) * star (v y' (t, x))) =
      𝔼 z, 𝔼 y, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
        B z t y * star (B z t y') := by
    calc
      _ = 𝔼 y, 𝔼 y', 𝔼 z, F t y (z - y - y') * star (F t y' (z - y - y')) *
          B z t y * star (B z t y') := by
        apply Finset.expect_congr rfl
        intro y _
        apply Finset.expect_congr rfl
        intro y' _
        apply Fintype.expect_equiv (Equiv.addRight (y + y'))
        intro x
        have h₁ : x + (y + y') - y = x + y' := by abel
        have h₂ : x + (y + y') - y' = x + y := by abel
        simp only [Equiv.coe_addRight, v, B, h₁, h₂, add_sub_cancel_right,
          star_mul, star_star]
        ring
      _ = 𝔼 y, 𝔼 z, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
          B z t y * star (B z t y') := by
        apply Finset.expect_congr rfl
        intro y _
        exact Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  have hright : (𝔼 y, 𝔼 y', 𝔼 u : T × G, v y u * star (v y' u)) =
      𝔼 z, 𝔼 t, 𝔼 y, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
        B z t y * star (B z t y') := by
    simp_rw [expect_prod_split]
    calc
      _ = 𝔼 y, 𝔼 t, 𝔼 y', 𝔼 x, v y (t, x) * star (v y' (t, x)) := by
        apply Finset.expect_congr rfl
        intro y _
        exact Finset.expect_comm _ _ _
      _ = 𝔼 t, 𝔼 y, 𝔼 y', 𝔼 x, v y (t, x) * star (v y' (t, x)) :=
        Finset.expect_comm _ _ _
      _ = _ := by simp_rw [hchange]; exact Finset.expect_comm _ _ _
  have hcs := finite_family_cauchy_schwarz_re (fun u : T × G => b₁ u.1 u.2)
    v (fun u => hb₁ u.1 u.2)
  simp only [one_pow, one_mul, hleft, hright] at hcs
  rw [expect_re, Fintype.expect_eq_sum_div_card (fun z : G =>
    (𝔼 t, 𝔼 y, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
      B z t y * star (B z t y')).re)] at hcs
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ _z : G,
      ‖𝔼 t, 𝔼 x, 𝔼 y, F t y x * b₁ t x * b₂ t y * b₃ t (x + y)‖ ^ 2) ≤
      ∑ z : G, (𝔼 t, 𝔼 y, 𝔼 y', F t y (z - y - y') * star (F t y' (z - y - y')) *
        B z t y * star (B z t y')).re := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ hcard).mp hcs
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨z, B z, ?_, hz⟩
  intro t y
  simp only [B, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb₂ t y)).trans (hb₃ t _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cubic_reflected_correlation {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → G → G → ℂ) (f : G → ℂ) (A B D : G → G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hA : ∀ h n, ‖A h n‖ ≤ 1)
    (hB : ∀ n k, ‖B n k‖ ≤ 1) (hD : ∀ h k, ‖D h k‖ ≤ 1) :
    ∃ (z : G) (b : (G × G) → G → ℂ), (∀ t h, ‖b t h‖ ≤ 1) ∧
      ‖𝔼 k, 𝔼 h, 𝔼 n, f (n + h + k) * K h n k * A h n * B n k * D h k‖ ^ 4 ≤
        (𝔼 t : G × G, 𝔼 h, 𝔼 h',
          (K h (z - h - h') t.1 * star (K h (z - h - h') t.2)) *
            star (K h' (z - h - h') t.1 * star (K h' (z - h - h') t.2)) *
              b t h * star (b t h')).re := by
  let v (k : G) (u : G × G) :=
    f (u.2 + u.1 + k) * K u.1 u.2 k * B u.2 k * D u.1 k
  let F (t : G × G) (h n : G) := K h n t.1 * star (K h n t.2)
  let b₁ (t : G × G) (n : G) := B n t.1 * star (B n t.2)
  let b₂ (t : G × G) (h : G) := D h t.1 * star (D h t.2)
  let b₃ (t : G × G) (w : G) := f (w + t.1) * star (f (w + t.2))
  let m := 𝔼 t, 𝔼 n, 𝔼 h, F t h n * b₁ t n * b₂ t h * b₃ t (n + h)
  have hleft : (𝔼 u : G × G, A u.1 u.2 * (𝔼 k, v k u)) =
      𝔼 k, 𝔼 h, 𝔼 n, f (n + h + k) * K h n k * A h n * B n k * D h k := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro h _
    apply Finset.expect_congr rfl
    intro n _
    dsimp only [v]
    ring
  have hright : (𝔼 k, 𝔼 k', 𝔼 u : G × G, v k u * star (v k' u)) = m := by
    dsimp only [m]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro k' _
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro n _
    apply Finset.expect_congr rfl
    intro h _
    simp only [v, F, b₁, b₂, b₃, star_mul]
    ring
  have hfirst := finite_family_cauchy_schwarz_re (fun u : G × G => A u.1 u.2)
    v (fun u => hA u.1 u.2)
  simp only [hleft, hright, one_pow, one_mul] at hfirst
  obtain ⟨z, b, hb, hsecond⟩ := exists_family_reflected_correlation F b₁ b₂ b₃
    (fun t n => by
      simp only [b₁, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hB n _)).trans (hB n _))
    (fun t h => by
      simp only [b₂, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hD h _)).trans (hD h _))
    (fun t w => by
      simp only [b₃, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _))
  refine ⟨z, b, hb, ?_⟩
  calc
    _ = (‖𝔼 k, 𝔼 h, 𝔼 n,
        f (n + h + k) * K h n k * A h n * B n k * D h k‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hfirst.trans (Complex.re_le_norm m)) 2
    _ ≤ _ := hsecond

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_family_cubic_reflected_correlation
    {T G : Type*} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
    (K : T → G → G → G → ℂ) (f : T → G → ℂ) (A B D : T → G → G → ℂ)
    (hf : ∀ t x, ‖f t x‖ ≤ 1) (hA : ∀ t h n, ‖A t h n‖ ≤ 1)
    (hB : ∀ t n k, ‖B t n k‖ ≤ 1) (hD : ∀ t h k, ‖D t h k‖ ≤ 1) :
    ∃ (z : G) (b : (T × (G × G)) → G → ℂ), (∀ t h, ‖b t h‖ ≤ 1) ∧
      ‖𝔼 t, 𝔼 k, 𝔼 h, 𝔼 n,
        f t (n + h + k) * K t h n k * A t h n * B t n k * D t h k‖ ^ 4 ≤
        (𝔼 t : T × (G × G), 𝔼 h, 𝔼 h',
          (K t.1 h (z - h - h') t.2.1 * star (K t.1 h (z - h - h') t.2.2)) *
            star (K t.1 h' (z - h - h') t.2.1 * star (K t.1 h' (z - h - h') t.2.2)) *
              b t h * star (b t h')).re := by
  let v (k : G) (u : T × (G × G)) :=
    f u.1 (u.2.2 + u.2.1 + k) * K u.1 u.2.1 u.2.2 k * B u.1 u.2.2 k * D u.1 u.2.1 k
  let F (t : T × (G × G)) (h n : G) := K t.1 h n t.2.1 * star (K t.1 h n t.2.2)
  let b₁ (t : T × (G × G)) (n : G) := B t.1 n t.2.1 * star (B t.1 n t.2.2)
  let b₂ (t : T × (G × G)) (h : G) := D t.1 h t.2.1 * star (D t.1 h t.2.2)
  let b₃ (t : T × (G × G)) (w : G) := f t.1 (w + t.2.1) * star (f t.1 (w + t.2.2))
  let m := 𝔼 t, 𝔼 n, 𝔼 h, F t h n * b₁ t n * b₂ t h * b₃ t (n + h)
  have hleft : (𝔼 u : T × (G × G), A u.1 u.2.1 u.2.2 * (𝔼 k, v k u)) =
      𝔼 t, 𝔼 k, 𝔼 h, 𝔼 n,
        f t (n + h + k) * K t h n k * A t h n * B t n k * D t h k := by
    simp_rw [Finset.mul_expect, expect_prod_split]
    apply Finset.expect_congr rfl
    intro t _
    calc
      _ = 𝔼 h, 𝔼 k, 𝔼 n, A t h n * v k (t, h, n) := by
        apply Finset.expect_congr rfl
        intro h _
        exact Finset.expect_comm _ _ _
      _ = 𝔼 k, 𝔼 h, 𝔼 n, A t h n * v k (t, h, n) := Finset.expect_comm _ _ _
      _ = _ := by
        apply Finset.expect_congr rfl
        intro k _
        apply Finset.expect_congr rfl
        intro h _
        apply Finset.expect_congr rfl
        intro n _
        dsimp only [v]
        ring
  have hright : (𝔼 k, 𝔼 k', 𝔼 u : T × (G × G), v k u * star (v k' u)) = m := by
    dsimp only [m]
    simp_rw [expect_prod_split]
    calc
      _ = 𝔼 k, 𝔼 t, 𝔼 k', 𝔼 h, 𝔼 n, v k (t, h, n) * star (v k' (t, h, n)) := by
        apply Finset.expect_congr rfl
        intro k _
        exact Finset.expect_comm _ _ _
      _ = 𝔼 t, 𝔼 k, 𝔼 k', 𝔼 h, 𝔼 n, v k (t, h, n) * star (v k' (t, h, n)) :=
        Finset.expect_comm _ _ _
      _ = _ := by
        apply Finset.expect_congr rfl
        intro t _
        apply Finset.expect_congr rfl
        intro k _
        apply Finset.expect_congr rfl
        intro k' _
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro n _
        apply Finset.expect_congr rfl
        intro h _
        simp only [v, F, b₁, b₂, b₃, star_mul]
        ring
  have hfirst := finite_family_cauchy_schwarz_re
    (fun u : T × (G × G) => A u.1 u.2.1 u.2.2) v (fun u => hA u.1 u.2.1 u.2.2)
  simp only [hleft, hright, one_pow, one_mul] at hfirst
  obtain ⟨z, b, hb, hsecond⟩ := exists_family_reflected_correlation F b₁ b₂ b₃
    (fun t n => by
      simp only [b₁, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hB _ _ _)).trans (hB _ _ _))
    (fun t h => by
      simp only [b₂, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hD _ _ _)).trans (hD _ _ _))
    (fun t w => by
      simp only [b₃, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ _)).trans (hf _ _))
  refine ⟨z, b, hb, ?_⟩
  calc
    _ = (‖𝔼 t, 𝔼 k, 𝔼 h, 𝔼 n,
        f t (n + h + k) * K t h n k * A t h n * B t n k * D t h k‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hfirst.trans (Complex.re_le_norm m)) 2
    _ ≤ _ := hsecond

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticReflectionKernel {G : Type*} (K : G → G → G → G → ℂ)
    (t : (G × G) × (G × G)) (h n : G) : ℂ :=
  (K h n t.2.1 t.1.1 * star (K h n t.2.1 t.1.2)) *
    star (K h n t.2.2 t.1.1 * star (K h n t.2.2 t.1.2))

theorem exists_quartic_reflected_correlation {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → G → G → G → ℂ) (f : G → ℂ) (A₀ A₁ A₂ A₃ : G → G → G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hA₀ : ∀ n k l, ‖A₀ n k l‖ ≤ 1)
    (hA₁ : ∀ h k l, ‖A₁ h k l‖ ≤ 1) (hA₂ : ∀ h n l, ‖A₂ h n l‖ ≤ 1)
    (hA₃ : ∀ h n k, ‖A₃ h n k‖ ≤ 1) :
    ∃ (z : G) (b : ((G × G) × (G × G)) → G → ℂ), (∀ t h, ‖b t h‖ ≤ 1) ∧
      ‖𝔼 l, 𝔼 k, 𝔼 h, 𝔼 n,
        f (n + h + k + l) * K h n k l * A₀ n k l * A₁ h k l * A₂ h n l * A₃ h n k‖ ^ 8 ≤
        (𝔼 t : (G × G) × (G × G), 𝔼 h, 𝔼 h',
          quarticReflectionKernel K t h (z - h - h') *
            star (quarticReflectionKernel K t h' (z - h - h')) * b t h * star (b t h')).re := by
  let v (l : G) (u : G × (G × G)) :=
    f (u.2.2 + u.2.1 + u.1 + l) * K u.2.1 u.2.2 u.1 l *
      A₀ u.2.2 u.1 l * A₁ u.2.1 u.1 l * A₂ u.2.1 u.2.2 l
  let K' (t : G × G) (h n k : G) := K h n k t.1 * star (K h n k t.2)
  let f' (t : G × G) (w : G) := f (w + t.1) * star (f (w + t.2))
  let A (t : G × G) (h n : G) := A₂ h n t.1 * star (A₂ h n t.2)
  let B (t : G × G) (n k : G) := A₀ n k t.1 * star (A₀ n k t.2)
  let D (t : G × G) (h k : G) := A₁ h k t.1 * star (A₁ h k t.2)
  let m := 𝔼 t, 𝔼 k, 𝔼 h, 𝔼 n,
    f' t (n + h + k) * K' t h n k * A t h n * B t n k * D t h k
  have hleft : (𝔼 u : G × (G × G), A₃ u.2.1 u.2.2 u.1 * (𝔼 l, v l u)) =
      𝔼 l, 𝔼 k, 𝔼 h, 𝔼 n,
        f (n + h + k + l) * K h n k l * A₀ n k l * A₁ h k l * A₂ h n l * A₃ h n k := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro l _
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro h _
    apply Finset.expect_congr rfl
    intro n _
    dsimp only [v]
    ring
  have hright : (𝔼 l, 𝔼 l', 𝔼 u : G × (G × G), v l u * star (v l' u)) = m := by
    dsimp only [m]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro l _
    apply Finset.expect_congr rfl
    intro l' _
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro h _
    apply Finset.expect_congr rfl
    intro n _
    simp only [v, K', f', A, B, D, star_mul]
    ring
  have hfirst := finite_family_cauchy_schwarz_re
    (fun u : G × (G × G) => A₃ u.2.1 u.2.2 u.1) v (fun u => hA₃ u.2.1 u.2.2 u.1)
  simp only [hleft, hright, one_pow, one_mul] at hfirst
  obtain ⟨z, b, hb, hsecond⟩ := exists_family_cubic_reflected_correlation K' f' A B D
    (fun t w => by
      simp only [f', norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _))
    (fun t h n => by
      simp only [A, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA₂ _ _ _)).trans (hA₂ _ _ _))
    (fun t n k => by
      simp only [B, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA₀ _ _ _)).trans (hA₀ _ _ _))
    (fun t h k => by
      simp only [D, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA₁ _ _ _)).trans (hA₁ _ _ _))
  refine ⟨z, b, hb, ?_⟩
  calc
    _ = (‖𝔼 l, 𝔼 k, 𝔼 h, 𝔼 n,
        f (n + h + k + l) * K h n k l * A₀ n k l * A₁ h k l * A₂ h n l * A₃ h n k‖ ^ 2) ^ 4 := by ring
    _ ≤ ‖m‖ ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (hfirst.trans (Complex.re_le_norm m)) 4
    _ ≤ _ := hsecond

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

structure TailReflectionData (n : ℕ) (T G : Type*) where
  kernel : T → G → G → (Fin n → G) → ℂ
  signal : T → G → ℂ
  leftWeight : T → G → (Fin n → G) → ℂ
  rightWeight : T → G → (Fin n → G) → ℂ
  tailWeight : T → Fin n → G → G → (Fin n → G) → ℂ
  signal_norm : ∀ t x, ‖signal t x‖ ≤ 1
  left_norm : ∀ t x v, ‖leftWeight t x v‖ ≤ 1
  right_norm : ∀ t x v, ‖rightWeight t x v‖ ≤ 1
  tail_norm : ∀ t i h m v, ‖tailWeight t i h m v‖ ≤ 1
  tail_misses : ∀ t i h m, MissesBoxCoordinate (tailWeight t i h m) i

namespace TailReflectionData

noncomputable def correlation {n : ℕ} {T G : Type*} [Fintype T]
    [AddCommGroup G] [Fintype G] (D : TailReflectionData n T G) : ℂ :=
  𝔼 t, 𝔼 v : Fin n → G, 𝔼 m, 𝔼 h,
    D.signal t (m + h + ∑ i, v i) * D.kernel t h m v *
      D.leftWeight t m v * D.rightWeight t h v * ∏ i, D.tailWeight t i h m v

noncomputable def pair {n : ℕ} {T G : Type*} [AddCommGroup G]
    (D : TailReflectionData (n + 1) T G) : TailReflectionData n (T × (G × G)) G where
  kernel t h m v := D.kernel t.1 h m (Fin.cons t.2.1 v) *
    star (D.kernel t.1 h m (Fin.cons t.2.2 v))
  signal t w := D.signal t.1 (w + t.2.1) * star (D.signal t.1 (w + t.2.2))
  leftWeight t m v := D.leftWeight t.1 m (Fin.cons t.2.1 v) *
    star (D.leftWeight t.1 m (Fin.cons t.2.2 v))
  rightWeight t h v := D.rightWeight t.1 h (Fin.cons t.2.1 v) *
    star (D.rightWeight t.1 h (Fin.cons t.2.2 v))
  tailWeight t i h m v := boxTailTests (fun j => D.tailWeight t.1 j h m) t.2.1 t.2.2 i v
  signal_norm t w := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.signal_norm _ _)).trans (D.signal_norm _ _)
  left_norm t m v := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.left_norm _ _ _)).trans (D.left_norm _ _ _)
  right_norm t h v := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.right_norm _ _ _)).trans (D.right_norm _ _ _)
  tail_norm t i h m v := boxTailTests_norm (fun j => D.tailWeight t.1 j h m)
    (fun j x => D.tail_norm t.1 j h m x) t.2.1 t.2.2 i v
  tail_misses t i h m := boxTailTests_misses (fun j => D.tailWeight t.1 j h m)
    (fun j => D.tail_misses t.1 j h m) t.2.1 t.2.2 i

noncomputable def reflectedKernel {n : ℕ} {T G : Type*} (D : TailReflectionData n T G)
    (t : T) (u v : Fin n → G) (h m : G) : ℂ :=
  iteratedBoxDifference n (fun x (a : G × G) => D.kernel t a.1 a.2 x) u v (h, m)

theorem reflectedKernel_cons {n : ℕ} {T G : Type*} [AddCommGroup G]
    (D : TailReflectionData (n + 1) T G) (t : T) (a b : G)
    (u v : Fin n → G) (h m : G) :
    D.reflectedKernel t (Fin.cons a u) (Fin.cons b v) h m =
      D.pair.reflectedKernel (t, (a, b)) u v h m := by
  simp only [reflectedKernel, iteratedBoxDifference, Fin.cons_zero, Fin.tail_cons, pair]

end TailReflectionData

end Erdos3

end

section

namespace Erdos3.TailReflectionData

open scoped BigOperators Classical

theorem correlation_square_le_pair {n : ℕ} {T G : Type*} [Fintype T] [Nonempty T]
    [AddCommGroup G] [Fintype G] (D : TailReflectionData (n + 1) T G) :
    ‖D.correlation‖ ^ 2 ≤ D.pair.correlation.re := by
  let C (q : T × ((Fin n → G) × (G × G))) : ℂ :=
    D.tailWeight q.1 0 q.2.2.2 q.2.2.1 (Fin.cons 0 q.2.1)
  let V (a : G) (q : T × ((Fin n → G) × (G × G))) : ℂ :=
    D.signal q.1 (q.2.2.1 + q.2.2.2 + ∑ i, (Fin.cons a q.2.1) i) *
      D.kernel q.1 q.2.2.2 q.2.2.1 (Fin.cons a q.2.1) *
      D.leftWeight q.1 q.2.2.1 (Fin.cons a q.2.1) *
      D.rightWeight q.1 q.2.2.2 (Fin.cons a q.2.1) *
      ∏ i : Fin n, D.tailWeight q.1 i.succ q.2.2.2 q.2.2.1 (Fin.cons a q.2.1)
  have hleft : (𝔼 q, C q * (𝔼 a, V a q)) = D.correlation := by
    unfold correlation
    simp_rw [expect_dependent_fin_cons, Finset.mul_expect]
    rw [Finset.expect_comm]
    simp_rw [expect_prod_split]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro v _
    apply Finset.expect_congr rfl
    intro m _
    apply Finset.expect_congr rfl
    intro h _
    dsimp only [C, V]
    rw [Fin.prod_univ_succ,
      missesBoxCoordinate_head (D.tail_misses t 0 h m) a 0 v]
    ring
  have hright : (𝔼 a, 𝔼 b, 𝔼 q, V a q * star (V b q)) = D.pair.correlation := by
    unfold correlation
    simp_rw [expect_prod_split]
    calc
      _ = 𝔼 a, 𝔼 t, 𝔼 b, 𝔼 v : Fin n → G, 𝔼 m, 𝔼 h,
          V a (t, (v, (m, h))) * star (V b (t, (v, (m, h)))) := by
        apply Finset.expect_congr rfl
        intro a _
        exact Finset.expect_comm _ _ _
      _ = 𝔼 t, 𝔼 a, 𝔼 b, 𝔼 v : Fin n → G, 𝔼 m, 𝔼 h,
          V a (t, (v, (m, h))) * star (V b (t, (v, (m, h)))) :=
        Finset.expect_comm _ _ _
      _ = _ := by
        apply Finset.expect_congr rfl
        intro t _
        apply Finset.expect_congr rfl
        intro a _
        apply Finset.expect_congr rfl
        intro b _
        apply Finset.expect_congr rfl
        intro v _
        apply Finset.expect_congr rfl
        intro m _
        apply Finset.expect_congr rfl
        intro h _
        dsimp only [V, pair]
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, boxTailTests,
          star_mul, star_prod, Finset.prod_mul_distrib]
        have ha : m + h + (a + ∑ i, v i) = (m + h + ∑ i, v i) + a := by abel
        have hb : m + h + (b + ∑ i, v i) = (m + h + ∑ i, v i) + b := by abel
        rw [ha, hb]
        ring
  have hcs := finite_family_cauchy_schwarz_re C V
    (fun q => D.tail_norm q.1 0 q.2.2.2 q.2.2.1 (Fin.cons 0 q.2.1))
  simpa only [hleft, hright, one_pow, one_mul] using hcs

end Erdos3.TailReflectionData

end

section

namespace Erdos3.TailReflectionData

open scoped BigOperators Classical

universe u

theorem exists_reflected_correlation (n : ℕ) :
    ∀ {T G : Type u} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
      (D : TailReflectionData n T G),
      ∃ (z : G) (b : T → (Fin n → G) → (Fin n → G) → G → ℂ),
        (∀ t u v h, ‖b t u v h‖ ≤ 1) ∧
        ‖D.correlation‖ ^ (2 ^ (n + 1)) ≤
          (𝔼 t, 𝔼 u : Fin n → G, 𝔼 v : Fin n → G, 𝔼 h, 𝔼 h',
            D.reflectedKernel t u v h (z - h - h') *
              star (D.reflectedKernel t u v h' (z - h - h')) *
                b t u v h * star (b t u v h')).re := by
  induction n with
  | zero =>
      intro T G _ _ _ _ D
      let e : Fin 0 → G := fun i => Fin.elim0 i
      obtain ⟨z, b, hb, hcorr⟩ := exists_family_reflected_correlation
        (fun t h m => D.kernel t h m e)
        (fun t m => D.leftWeight t m e) (fun t h => D.rightWeight t h e) D.signal
        (fun t m => D.left_norm t m e) (fun t h => D.right_norm t h e) D.signal_norm
      refine ⟨z, (fun t _ _ h => b t h), (fun t _ _ h => hb t h), ?_⟩
      simpa only [correlation, reflectedKernel, iteratedBoxDifference, expect_empty_tuple,
        Fin.sum_univ_zero, Fin.prod_univ_zero, add_zero, mul_one, one_mul, Nat.zero_add, pow_one,
        e, mul_comm, mul_left_comm, mul_assoc] using hcorr
  | succ n ih =>
      intro T G _ _ _ _ D
      obtain ⟨z, b, hb, hcorr⟩ := ih D.pair
      let B (t : T) (u v : Fin (n + 1) → G) (h : G) :=
        b (t, (u 0, v 0)) (Fin.tail u) (Fin.tail v) h
      refine ⟨z, B, (fun t u v h => hb _ _ _ _), ?_⟩
      have hmean :
          (𝔼 t, 𝔼 u : Fin (n + 1) → G, 𝔼 v : Fin (n + 1) → G, 𝔼 h, 𝔼 h',
            D.reflectedKernel t u v h (z - h - h') *
              star (D.reflectedKernel t u v h' (z - h - h')) *
                B t u v h * star (B t u v h')) =
          𝔼 t : T × (G × G), 𝔼 u : Fin n → G, 𝔼 v : Fin n → G, 𝔼 h, 𝔼 h',
            D.pair.reflectedKernel t u v h (z - h - h') *
              star (D.pair.reflectedKernel t u v h' (z - h - h')) *
                b t u v h * star (b t u v h') := by
        simp_rw [expect_prod_split]
        apply Finset.expect_congr rfl
        intro t _
        rw [expect_two_dependent_fin_cons]
        simp only [B, Fin.cons_zero, Fin.tail_cons, reflectedKernel_cons]
      rw [hmean]
      calc
        _ = (‖D.correlation‖ ^ 2) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, pow_succ]
          congr 1
          omega
        _ ≤ ‖D.pair.correlation‖ ^ (2 ^ (n + 1)) :=
          pow_le_pow_left₀ (sq_nonneg _)
            (D.correlation_square_le_pair.trans (Complex.re_le_norm _)) _
        _ ≤ _ := hcorr

end Erdos3.TailReflectionData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredReflectedFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

universe u

noncomputable def mixedTailDifference {n : ℕ} {G : Type*}
    (K : G → G → (Fin n → G) → ℂ) (u v : Fin n → G) (h m : G) : ℂ :=
  iteratedBoxDifference n (fun x (a : G × G) => K a.1 a.2 x) u v (h, m)

theorem exists_mixed_reflected_correlation (n : ℕ)
    {T G : Type u} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
    (K : T → G → G → (Fin n → G) → ℂ) (f : T → G → ℂ)
    (A : T → Fin (n + 2) → (Fin (n + 2) → G) → ℂ)
    (hf : ∀ t x, ‖f t x‖ ≤ 1) (hA : ∀ t i x, ‖A t i x‖ ≤ 1)
    (hmiss : ∀ t i, MissesBoxCoordinate (A t i) i) :
    ∃ (z : G) (b : T → (Fin n → G) → (Fin n → G) → G → ℂ),
      (∀ t u v h, ‖b t u v h‖ ≤ 1) ∧
      ‖𝔼 t, 𝔼 x : Fin n → G, 𝔼 m, 𝔼 h,
        f t (m + h + ∑ i, x i) * K t h m x * ∏ i, A t i (Fin.cons h (Fin.cons m x))‖ ^
          (2 ^ (n + 1)) ≤
        (𝔼 t, 𝔼 u : Fin n → G, 𝔼 v : Fin n → G, 𝔼 h, 𝔼 h',
          mixedTailDifference (K t) u v h (z - h - h') *
            star (mixedTailDifference (K t) u v h' (z - h - h')) *
              b t u v h * star (b t u v h')).re := by
  let D : TailReflectionData n T G := {
    kernel := K
    signal := f
    leftWeight := fun t m x => A t 0 (Fin.cons 0 (Fin.cons m x))
    rightWeight := fun t h x => A t 1 (Fin.cons h (Fin.cons 0 x))
    tailWeight := fun t i h m x => A t i.succ.succ (Fin.cons h (Fin.cons m x))
    signal_norm := hf
    left_norm := fun t m x => hA t 0 _
    right_norm := fun t h x => hA t 1 _
    tail_norm := fun t i h m x => hA t i.succ.succ _
    tail_misses := by
      intro t i h m x a
      simp only [Fin.cons_update]
      exact hmiss t i.succ.succ _ a }
  have hleft (t : T) (h m : G) (x : Fin n → G) :
      A t 0 (Fin.cons h (Fin.cons m x)) = A t 0 (Fin.cons 0 (Fin.cons m x)) :=
    missesBoxCoordinate_head (hmiss t 0) h 0 (Fin.cons m x)
  have hright (t : T) (h m : G) (x : Fin n → G) :
      A t 1 (Fin.cons h (Fin.cons m x)) = A t 1 (Fin.cons h (Fin.cons 0 x)) := by
    have H := hmiss t 1 (Fin.cons h (Fin.cons m x)) 0
    change A t 1 (Function.update (Fin.cons h (Fin.cons m x))
      (0 : Fin (n + 1)).succ 0) = _ at H
    rw [← Fin.cons_update, Fin.update_cons_zero] at H
    exact H.symm
  have hcorr_eq : D.correlation =
      𝔼 t, 𝔼 x : Fin n → G, 𝔼 m, 𝔼 h,
        f t (m + h + ∑ i, x i) * K t h m x * ∏ i, A t i (Fin.cons h (Fin.cons m x)) := by
    unfold TailReflectionData.correlation
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro m _
    apply Finset.expect_congr rfl
    intro h _
    dsimp only [D]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change _ = _ * (A t 0 (Fin.cons h (Fin.cons m x)) *
      (A t 1 (Fin.cons h (Fin.cons m x)) *
        ∏ i : Fin n, A t i.succ.succ (Fin.cons h (Fin.cons m x))))
    simp only [hleft, hright]
    ring
  obtain ⟨z, b, hb, hcorr⟩ := TailReflectionData.exists_reflected_correlation n D
  refine ⟨z, b, hb, ?_⟩
  simpa only [hcorr_eq, TailReflectionData.reflectedKernel, mixedTailDifference, D] using hcorr

theorem exists_mixed_reflected_exp_correlation (n : ℕ)
    {T G : Type u} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
    (K : T → G → G → (Fin n → G) → ℂ) (f : T → G → ℂ)
    (A : T → Fin (n + 2) → (Fin (n + 2) → G) → ℂ)
    (hf : ∀ t x, ‖f t x‖ ≤ 1) (hA : ∀ t i x, ‖A t i x‖ ≤ 1)
    (hmiss : ∀ t i, MissesBoxCoordinate (A t i) i) {p : ℝ}
    (hcorr : Real.exp (-p) ≤
      ‖𝔼 t, 𝔼 x : Fin n → G, 𝔼 m, 𝔼 h,
        f t (m + h + ∑ i, x i) * K t h m x * ∏ i, A t i (Fin.cons h (Fin.cons m x))‖) :
    ∃ (z : G) (b : T → (Fin n → G) → (Fin n → G) → G → ℂ),
      (∀ t u v h, ‖b t u v h‖ ≤ 1) ∧
      Real.exp (-((2 ^ (n + 1) : ℕ) : ℝ) * p) ≤
        (𝔼 t, 𝔼 u : Fin n → G, 𝔼 v : Fin n → G, 𝔼 h, 𝔼 h',
          mixedTailDifference (K t) u v h (z - h - h') *
            star (mixedTailDifference (K t) u v h' (z - h - h')) *
              b t u v h * star (b t u v h')).re := by
  obtain ⟨z, b, hb, hbound⟩ := exists_mixed_reflected_correlation n K f A hf hA hmiss
  refine ⟨z, b, hb, ?_⟩
  have hpower : Real.exp (-((2 ^ (n + 1) : ℕ) : ℝ) * p) =
      Real.exp (-p) ^ (2 ^ (n + 1)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpower]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) hcorr _).trans hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mixedTailDifference_eq_anchor {n : ℕ} {G : Type*}
    (K : G → G → (Fin n → G) → ℂ) (u a : Fin n → G) (h m : G) :
    mixedTailDifference K u a h m =
      K h m u * boxCornerAnchor (fun x => K h m x) a u := by
  rw [mixedTailDifference, iteratedBoxDifference_eq_cornerProduct, boxCornerProduct_eq_mul_anchor]

theorem mixedTailDifference_norm {n : ℕ} {G : Type*}
    (K : G → G → (Fin n → G) → ℂ) (hK : ∀ h m x, ‖K h m x‖ ≤ 1)
    (u a : Fin n → G) (h m : G) : ‖mixedTailDifference K u a h m‖ ≤ 1 := by
  rw [mixedTailDifference_eq_anchor, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hK h m u)).trans
    (boxCornerAnchor_norm_le_one (fun x => K h m x) (hK h m) a u)

theorem mixedTailDifference_map {n : ℕ} {X G : Type*} (φ : X → G)
    (K : G → G → (Fin n → G) → ℂ) (u v : Fin n → X) (h m : X) :
    mixedTailDifference (fun h m x => K (φ h) (φ m) (fun i => φ (x i))) u v h m =
      mixedTailDifference K (fun i => φ (u i)) (fun i => φ (v i)) (φ h) (φ m) := by
  simp only [mixedTailDifference, iteratedBoxDifference_eq_cornerProduct]
  exact boxCornerProduct_map φ (fun x => K (φ h) (φ m) x) u v

noncomputable def mixedReflectedCorner {n : ℕ} {G : Type*} [AddCommGroup G]
    (K : G → G → (Fin n → G) → ℂ) (c : G) (a : Fin n → G) (ω : Fin n → Bool)
    (x : Fin (n + 2) → G) : ℂ :=
  conjugationPower (booleanWeight ω)
      (K (x 0) (c - x 0 - x 1) (boxCorner (fun i => x i.succ.succ) a ω)) *
    star (conjugationPower (booleanWeight ω)
      (K (x 1) (c - x 0 - x 1) (boxCorner (fun i => x i.succ.succ) a ω)))

theorem mixedReflectedCorner_norm {n : ℕ} {G : Type*} [AddCommGroup G]
    (K : G → G → (Fin n → G) → ℂ) (hK : ∀ h m x, ‖K h m x‖ ≤ 1)
    (c : G) (a : Fin n → G) (ω : Fin n → Bool) (x : Fin (n + 2) → G) :
    ‖mixedReflectedCorner K c a ω x‖ ≤ 1 := by
  have hc (h m : G) (v : Fin n → G) :
      ‖conjugationPower (booleanWeight ω) (K h m v)‖ ≤ 1 := by
    rw [conjugationPower_eq_if_mod]
    split_ifs <;> simpa only [norm_star] using hK h m v
  rw [mixedReflectedCorner, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc _ _ _)).trans (hc _ _ _)

theorem mixedReflectedCorner_independent {n : ℕ} {G : Type*} [AddCommGroup G]
    (K : G → G → (Fin n → G) → ℂ) (c : G) (a : Fin n → G) (ω : Fin n → Bool)
    (j : Fin n) (hj : ω j = true) (x y : Fin (n + 2) → G)
    (hxy : ∀ k, k ≠ j.succ.succ → x k = y k) :
    mixedReflectedCorner K c a ω x = mixedReflectedCorner K c a ω y := by
  have h0 : x 0 = y 0 := hxy 0 (Fin.succ_ne_zero j.succ).symm
  have hne : j.succ.succ ≠ (1 : Fin (n + 2)) := by
    intro heq
    exact Fin.succ_ne_zero j (Fin.succ_injective (n + 1) heq)
  have h1 : x 1 = y 1 := hxy 1 hne.symm
  have hcorner : boxCorner (fun i => x i.succ.succ) a ω =
      boxCorner (fun i => y i.succ.succ) a ω := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp [boxCorner, hj]
    · have hk : k.succ.succ ≠ j.succ.succ := by
        intro heq
        exact hkj (Fin.succ_injective n (Fin.succ_injective (n + 1) heq))
      simp only [boxCorner, hxy k.succ.succ hk]
  simp only [mixedReflectedCorner, h0, h1, hcorner]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_mixed_anchor_weights {n : ℕ} {G : Type*} [AddCommGroup G]
    (K : G → G → (Fin n → G) → ℂ) (hK : ∀ h m x, ‖K h m x‖ ≤ 1)
    (c : G) (a : Fin n → G) (b d : (Fin n → G) → G → ℂ)
    (hb : ∀ u h, ‖b u h‖ ≤ 1) (hd : ∀ u h, ‖d u h‖ ≤ 1) :
    ∃ A : Fin (n + 2) → (Fin (n + 2) → G) → ℂ,
      (∀ i x, ‖A i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
      ∀ x, (mixedTailDifference K (fun i => x i.succ.succ) a (x 0) (c - x 0 - x 1) *
          star (mixedTailDifference K (fun i => x i.succ.succ) a (x 1) (c - x 0 - x 1)) *
          b (fun i => x i.succ.succ) (x 0) * d (fun i => x i.succ.succ) (x 1)) =
        (K (x 0) (c - x 0 - x 1) (fun i => x i.succ.succ) *
          star (K (x 1) (c - x 0 - x 1) (fun i => x i.succ.succ))) * ∏ i, A i x := by
  let S : Finset (Fin n → Bool) := Finset.univ.erase (fun _ => false)
  let F (ω : S) (x : Fin (n + 2) → G) := mixedReflectedCorner K c a ω.val x
  have hF : ∀ ω x, ‖F ω x‖ ≤ 1 := fun ω x => mixedReflectedCorner_norm K hK c a ω.val x
  have hFind : ∀ ω, ∃ i, ∀ x y, (∀ k, k ≠ i → x k = y k) → F ω x = F ω y := by
    intro ω
    have hne : ω.val ≠ fun _ => false := (Finset.mem_erase.mp ω.property).1
    obtain ⟨i, hi⟩ := exists_true_of_ne_false hne
    exact ⟨i.succ.succ, mixedReflectedCorner_independent K c a ω.val i hi⟩
  obtain ⟨D, hD, hDind, hDprod⟩ := exists_missing_coordinate_product_factors F hF hFind
  have hFprod (x : Fin (n + 2) → G) : (∏ ω : S, F ω x) =
      boxCornerAnchor (fun v => K (x 0) (c - x 0 - x 1) v) a (fun i => x i.succ.succ) *
        star (boxCornerAnchor (fun v => K (x 1) (c - x 0 - x 1) v) a (fun i => x i.succ.succ)) := by
    simp only [F, mixedReflectedCorner, Finset.prod_mul_distrib, ← star_prod]
    have he (h : G) :
        (∏ ω : S, conjugationPower (booleanWeight ω.val)
          (K h (c - x 0 - x 1) (boxCorner (fun i => x i.succ.succ) a ω.val))) =
          boxCornerAnchor (fun v => K h (c - x 0 - x 1) v) a (fun i => x i.succ.succ) :=
      Finset.prod_coe_sort S (fun ω => conjugationPower (booleanWeight ω)
        (K h (c - x 0 - x 1) (boxCorner (fun i => x i.succ.succ) a ω)))
    rw [he, he]
  let H (i : Fin (n + 2)) (x : Fin (n + 2) → G) : ℂ :=
    Fin.cases (d (fun j => x j.succ.succ) (x 1))
      (Fin.cases (b (fun j => x j.succ.succ) (x 0)) (fun _ => 1)) i
  have hH : ∀ i x, ‖H i x‖ ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro x
      exact hd _ _
    · refine Fin.cases ?_ (fun j => ?_) i
      · intro x
        exact hb _ _
      · intro x
        change ‖(1 : ℂ)‖ ≤ 1
        norm_num
  have hHind : ∀ i x y, (∀ k, k ≠ i → x k = y k) → H i x = H i y := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro x y hxy
      have ht : (fun j : Fin n => x j.succ.succ) = fun j => y j.succ.succ :=
        funext (fun j => hxy j.succ.succ (Fin.succ_ne_zero j.succ))
      change d (fun j => x j.succ.succ) (x 1) = d (fun j => y j.succ.succ) (y 1)
      rw [ht, hxy 1 (Fin.succ_ne_zero (0 : Fin (n + 1)))]
    · refine Fin.cases ?_ (fun j => ?_) i
      · intro x y hxy
        have hne (j : Fin n) : j.succ.succ ≠ (1 : Fin (n + 2)) := by
          intro heq
          exact Fin.succ_ne_zero j (Fin.succ_injective (n + 1) heq)
        have ht : (fun j : Fin n => x j.succ.succ) = fun j => y j.succ.succ :=
          funext (fun j => hxy j.succ.succ (hne j))
        change b (fun j => x j.succ.succ) (x 0) = b (fun j => y j.succ.succ) (y 0)
        rw [ht, hxy 0 (Fin.succ_ne_zero (0 : Fin (n + 1))).symm]
      · intro x y _
        rfl
  have hHprod (x : Fin (n + 2) → G) : (∏ i, H i x) =
      d (fun j => x j.succ.succ) (x 1) * b (fun j => x j.succ.succ) (x 0) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change _ * (_ * (∏ _j : Fin n, (1 : ℂ))) = _
    simp only [Finset.prod_const_one, mul_one]
    rfl
  refine ⟨(fun i x => H i x * D i x), ?_, ?_, ?_⟩
  · intro i x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hH i x)).trans (hD i x)
  · intro i x y hxy
    change H i x * D i x = H i y * D i y
    rw [hHind i x y hxy, hDind i x y hxy]
  · intro x
    rw [Finset.prod_mul_distrib, hHprod, hDprod, hFprod]
    simp only [mixedTailDifference_eq_anchor, star_mul]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_anchored_reflected_family {n : ℕ} {T X G : Type*}
    [Fintype T] [Nonempty T] [Fintype X] [Nonempty X] [AddCommGroup G]
    (φ : X → G) (ψ : G → X) (hψ : ∀ x, ψ (φ x) = x)
    (K : T → G → G → (Fin n → G) → ℂ) (hK : ∀ t h m u, ‖K t h m u‖ ≤ 1)
    (c : G) (B C : T → (Fin n → X) → (Fin n → X) → G → ℂ)
    (hB : ∀ t u v h, ‖B t u v h‖ ≤ 1) (hC : ∀ t u v h, ‖C t u v h‖ ≤ 1)
    {δ : ℝ} (hcorr : δ ≤ ‖𝔼 t, 𝔼 u : Fin n → X, 𝔼 v : Fin n → X, 𝔼 x, 𝔼 y,
      mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ x) (c - φ x - φ y) *
        star (mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ y)
          (c - φ x - φ y)) * B t u v (φ x) * C t u v (φ y)‖) :
    ∃ A : T → Fin (n + 2) → (Fin (n + 2) → G) → ℂ,
      (∀ t i x, ‖A t i x‖ ≤ 1) ∧
      (∀ t i x y, (∀ k, k ≠ i → x k = y k) → A t i x = A t i y) ∧
      δ ≤ ‖𝔼 t, 𝔼 u : Fin n → X, 𝔼 x, 𝔼 y,
        (K t (φ x) (c - φ x - φ y) (fun i => φ (u i)) *
          star (K t (φ y) (c - φ x - φ y) (fun i => φ (u i)))) *
            ∏ i, A t i (Fin.cons (φ x) (Fin.cons (φ y) (fun j => φ (u j))))‖ := by
  let F (t : T) (u v : Fin n → X) := 𝔼 x : X, 𝔼 y : X,
    mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ x) (c - φ x - φ y) *
      star (mixedTailDifference (K t) (fun i => φ (u i)) (fun i => φ (v i)) (φ y)
        (c - φ x - φ y)) * B t u v (φ x) * C t u v (φ y)
  have hcomm : (𝔼 t, 𝔼 u, 𝔼 v, F t u v) = 𝔼 v, 𝔼 t, 𝔼 u, F t u v := by
    calc
      _ = 𝔼 t, 𝔼 v, 𝔼 u, F t u v :=
        Finset.expect_congr rfl (fun _ _ => Finset.expect_comm _ _ _)
      _ = _ := Finset.expect_comm _ _ _
  change δ ≤ ‖𝔼 t, 𝔼 u, 𝔼 v, F t u v‖ at hcorr
  rw [hcomm] at hcorr
  have hmean : δ ≤ 𝔼 v, ‖𝔼 t, 𝔼 u, F t u v‖ :=
    hcorr.trans (RCLike.norm_expect_le (K := ℂ))
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  have hweights (t : T) := exists_mixed_anchor_weights (K t) (hK t) c (fun i => φ (a i))
    (fun u h => B t (fun i => ψ (u i)) a h) (fun u h => C t (fun i => ψ (u i)) a h)
    (fun u h => hB t _ a h) (fun u h => hC t _ a h)
  choose A hA hAind hpoint using hweights
  refine ⟨A, hA, hAind, ?_⟩
  have heq : (𝔼 t, 𝔼 u, F t u a) =
      𝔼 t, 𝔼 u : Fin n → X, 𝔼 x, 𝔼 y,
        (K t (φ x) (c - φ x - φ y) (fun i => φ (u i)) *
          star (K t (φ y) (c - φ x - φ y) (fun i => φ (u i)))) *
            ∏ i, A t i (Fin.cons (φ x) (Fin.cons (φ y) (fun j => φ (u j)))) := by
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro u _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    have H := hpoint t (Fin.cons (φ x) (Fin.cons (φ y) (fun j => φ (u j))))
    have h1 : (Fin.cons (φ x) (Fin.cons (φ y) (fun j => φ (u j))) :
        Fin (n + 2) → G) 1 = φ y := rfl
    simpa only [Fin.cons_zero, Fin.cons_succ, h1, hψ] using H
  rw [← heq]
  exact ha

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TripleBoxAnchorApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def tripleBoxSlice {X : Type*} (a z : Fin 3 → X) : Fin 6 → X :=
  ![z 0, a 0, z 1, a 1, z 2, a 2]

def tripleBoxSliceEquiv (X : Type*) : ((Fin 3 → X) × (Fin 3 → X)) ≃ (Fin 6 → X) where
  toFun p := tripleBoxSlice p.1 p.2
  invFun x := (![x 1, x 3, x 5], ![x 0, x 2, x 4])
  left_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

theorem expect_tripleBoxSlice {X M : Type*} [Fintype X] [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (Fin 6 → X) → M) :
    (𝔼 x, F x) = 𝔼 a : Fin 3 → X, 𝔼 z : Fin 3 → X, F (tripleBoxSlice a z) := by
  calc
    _ = 𝔼 p : (Fin 3 → X) × (Fin 3 → X), F (tripleBoxSlice p.1 p.2) :=
      (Fintype.expect_equiv (tripleBoxSliceEquiv X) _ F (fun _ => rfl)).symm
    _ = _ := by
      simpa using (Finset.expect_product' Finset.univ Finset.univ
        (fun a z => F (tripleBoxSlice a z)))

noncomputable def tripleBoxKernel {X : Type*} (K : X → X → X → ℂ) (x : Fin 6 → X) : ℂ :=
  let G := fun h y => K (x 0) h y * star (K (x 1) h y)
  G (x 2) (x 4) * star (G (x 3) (x 4)) * star (G (x 2) (x 5)) * G (x 3) (x 5)

noncomputable def tripleBoxAnchorFactor {X : Type*} (K : X → X → X → ℂ)
    (a z : Fin 3 → X) : ℂ :=
  ((star (K (a 0) (z 1) (z 2)) * star (K (z 0) (a 1) (z 2))) *
    (K (a 0) (a 1) (z 2) * star (K (z 0) (z 1) (a 2)))) *
      ((K (a 0) (z 1) (a 2) * K (z 0) (a 1) (a 2)) * star (K (a 0) (a 1) (a 2)))

theorem tripleBoxKernel_slice {X : Type*} (K : X → X → X → ℂ) (a z : Fin 3 → X) :
    tripleBoxKernel K (tripleBoxSlice a z) = K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z := by
  have hlast : (![z 0, a 0, z 1, a 1, z 2, a 2] : Fin 6 → X) 5 = a 2 := rfl
  simp only [tripleBoxKernel, tripleBoxSlice, tripleBoxAnchorFactor, star_mul, star_star,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, hlast]
  ring

theorem tripleBoxKernel_mean {X : Type*} [Fintype X] (K : X → X → X → ℂ) :
    (𝔼 x : Fin 6 → X, tripleBoxKernel K x) = finiteTripleBoxCorrelation K := by
  simp_rw [expect_fin_cons]
  unfold finiteTripleBoxCorrelation finiteBoxCorrelation
  apply Finset.expect_congr rfl
  intro k _
  apply Finset.expect_congr rfl
  intro k' _
  apply Finset.expect_congr rfl
  intro h _
  apply Finset.expect_congr rfl
  intro h' _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro y' _
  change (𝔼 _ : Fin 0 → X, (K k h y * star (K k' h y)) *
    star (K k h' y * star (K k' h' y)) * star (K k h y' * star (K k' h y')) *
      (K k h' y' * star (K k' h' y'))) = _
  rw [Fintype.expect_const]

theorem tripleBoxAnchorFactor_norm_le_one {X : Type*} (K : X → X → X → ℂ)
    (hK : ∀ k h y, ‖K k h y‖ ≤ 1) (a z : Fin 3 → X) : ‖tripleBoxAnchorFactor K a z‖ ≤ 1 := by
  simp only [tripleBoxAnchorFactor, norm_mul, norm_star]
  calc
    _ ≤ (((1 : ℝ) * 1) * (1 * 1)) * ((1 * 1) * 1) := by gcongr <;> apply hK
    _ = 1 := by norm_num

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_triple_box_anchor_approximation {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → X → ℂ) (hK : ∀ k x y, ‖K k x y‖ ≤ 1) (F : (Fin 6 → X) → ℂ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hbias : δ ≤ (finiteTripleBoxCorrelation K).re)
    (herr : (𝔼 x : Fin 6 → X, ‖tripleBoxKernel K x - F x‖) ≤ ε) :
    ∃ a : Fin 3 → X,
      δ ^ 2 / 2 ≤ (𝔼 z : Fin 3 → X, ‖tripleBoxAnchorFactor K a z‖ ^ 2) ∧
      δ ^ 2 / 2 ≤ (𝔼 z : Fin 3 → X, ‖K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z‖ ^ 2) ∧
      (𝔼 z : Fin 3 → X,
        ‖K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z - F (tripleBoxSlice a z)‖) ≤ 2 * ε / δ ^ 2 := by
  let A := fun a : Fin 3 → X =>
    𝔼 z : Fin 3 → X, ‖K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z‖ ^ 2
  let B := fun a : Fin 3 → X => 𝔼 z : Fin 3 → X, ‖tripleBoxKernel K (tripleBoxSlice a z) - F (tripleBoxSlice a z)‖
  have hA : ∀ a, A a ≤ 1 := by
    intro a
    have hnorm (z : Fin 3 → X) : ‖K (z 0) (z 1) (z 2) * tripleBoxAnchorFactor K a z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hK _ _ _)).trans
        (tripleBoxAnchorFactor_norm_le_one K hK a z)
    exact (Finset.expect_le_expect (fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hnorm z) 2)).trans_eq (by simp)
  have hB : ∀ a, 0 ≤ B a := fun a => Finset.expect_nonneg (fun z _ => norm_nonneg _)
  have hmass : δ ^ 2 ≤ 𝔼 a, A a := by
    calc
      _ ≤ ‖finiteTripleBoxCorrelation K‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (hbias.trans (Complex.re_le_norm _)) 2
      _ ≤ 𝔼 x : Fin 6 → X, ‖tripleBoxKernel K x‖ ^ 2 := by
        rw [← tripleBoxKernel_mean]
        exact norm_expect_sq_le_expect_norm_sq _
      _ = _ := by simpa only [A, tripleBoxKernel_slice] using expect_tripleBoxSlice (fun x => ‖tripleBoxKernel K x‖ ^ 2)
  have herror : (𝔼 a, B a) ≤ ε := by
    rw [expect_tripleBoxSlice] at herr
    exact herr
  obtain ⟨a, ha, he⟩ := exists_mass_error_point A B (sq_pos_of_pos hδ) hε hA hB hmass herror
  refine ⟨a, ha.trans ?_, ha, by simpa only [B, tripleBoxKernel_slice] using he⟩
  apply Finset.expect_le_expect
  intro z _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hK _ _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RestrictedChartReindex
noncomputable section
namespace OAI

section

namespace Erdos3
open Set

theorem restrictedChartDensity_reindex {X X' Y Y' : Type*}
    (e : X ≃ X') (E : Y ≃ Y') (q : X → Y) (q' : X' → Y')
    (S : Set X) (S' : Set X') (c : ℝ) (f : X → ℝ) (f' : X' → ℝ)
    (hq : Set.InjOn q S) (hq' : Set.InjOn q' S')
    (hcomm : ∀ x, q' (e x) = E (q x)) (hS : ∀ x, e x ∈ S' ↔ x ∈ S)
    (hf : ∀ x, f' (e x) = f x) (y : Y) :
    restrictedChartDensity q' S' c f' (E y) = restrictedChartDensity q S c f y := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [← hcomm, restrictedChartDensity_apply q' S' c f' hq' ((hS x).mpr hx),
      restrictedChartDensity_apply q S c f hq hx, hf]
  · rw [restrictedChartDensity_zero q S c f hy]
    apply restrictedChartDensity_zero
    rintro ⟨x', hx', he⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    apply hy
    exact ⟨x, (hS x).mp hx', E.injective ((hcomm x).symm.trans he)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicOrdinaryShiftBranches
noncomputable section
namespace OAI

section

namespace Erdos3

def ordinaryShiftBranch {N : ℕ} (h : ZMod N) (b : Fin 2) (x : ZMod N) : ℤ :=
  (if N - h.val ≤ x.val then 1 else 0) - b.val

theorem ordinaryShiftBranch_bound {N : ℕ} (h : ZMod N) (b : Fin 2) (x : ZMod N) :
    |ordinaryShiftBranch h b x| ≤ 1 := by
  have hb := b.isLt
  unfold ordinaryShiftBranch
  rw [abs_le]
  split_ifs <;> omega

theorem ordinary_shift_from_cyclic_representative {N : ℕ} [NeZero N]
    (h : ZMod N) (b : Fin 2) (x : ZMod N) :
    (x.val : ℤ) + h.val - (b.val : ℤ) * N =
      ((h + x).val : ℤ) + ordinaryShiftBranch h b x * N := by
  rw [cyclic_representative_add h x]
  unfold ordinaryShiftBranch
  split_ifs <;> ring

theorem ordinaryShiftBranch_eq_of_good_circle {N : ℕ} [NeZero N]
    (h : ZMod N) (b : Fin 2) (x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    ordinaryShiftBranch h b x = ordinaryShiftBranch h b y := by
  have hb := cyclic_wrap_branch_eq_of_good_circle h x y hρ hx hy hdist
  simp only [ordinaryShiftBranch, ← hb]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CyclicAlternativePathRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

theorem ordinary_shift_path_dist_le {X : Type*} [PseudoMetricSpace X]
    (P : ℤ → X) {N : ℕ} [NeZero N] (h : ZMod N) (b : Fin 2) (x y : ZMod N)
    {ρ δ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hcircle : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ)
    (hobs : ∀ t : ℤ, |t| ≤ 1 →
      dist (P (((h + x).val : ℤ) + t * N)) (P (((h + y).val : ℤ) + t * N)) ≤ δ) :
    dist (P ((x.val : ℤ) + h.val - (b.val : ℤ) * N))
      (P ((y.val : ℤ) + h.val - (b.val : ℤ) * N)) ≤ δ := by
  have hb := ordinaryShiftBranch_eq_of_good_circle h b x y hρ hx hy hcircle
  rw [ordinary_shift_from_cyclic_representative h b x,
    ordinary_shift_from_cyclic_representative h b y, ← hb]
  exact hobs _ (ordinaryShiftBranch_bound h b x)

theorem positive_cell_ordinary_shift_recovery {I J X : Type*} [PseudoMetricSpace X]
    {N : ℕ} [NeZero N] (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
    (P : ℤ → X) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ i x, 0 ≤ A i x)
    (hcircle : ∀ i x y, 0 < A i x → 0 < A i y →
      dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ)
    (hobs : ∀ j x y, 0 < B j x → 0 < B j y → ∀ t : ℤ, |t| ≤ 1 →
      dist (P ((x.val : ℤ) + t * N)) (P ((y.val : ℤ) + t * N)) ≤ δ)
    (h : ZMod N) (b : Fin 2) (i : I) (j : J) (x y : ZMod N)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hxy : 0 < A i x * B j (x + h)) (hyy : 0 < A i y * B j (y + h)) :
    dist (P ((x.val : ℤ) + h.val - (b.val : ℤ) * N))
      (P ((y.val : ℤ) + h.val - (b.val : ℤ) * N)) ≤ δ := by
  have hpos (z : ZMod N) (hz : 0 < A i z * B j (z + h)) : 0 < A i z ∧ 0 < B j (z + h) := by
    rcases mul_pos_iff.mp hz with h | h
    · exact h
    · linarith [hA i z]
  obtain ⟨hAx, hBx⟩ := hpos x hxy
  obtain ⟨hAy, hBy⟩ := hpos y hyy
  apply ordinary_shift_path_dist_le P h b x y hρ hx hy (hcircle i x y hAx hAy)
  intro t ht
  simpa only [add_comm h x, add_comm h y] using hobs j (x + h) (y + h) hBx hBy t ht

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerIntervalCyclicAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem cyclicInterval_zeroExtension_average {N : ℕ} [NeZero N]
    (a len : ℕ) (hbound : a + len ≤ N) (hshort : 2 * ((len : ℤ) - 1) < N)
    (f : ℤ → ℂ) :
    (𝔼 n : ZMod N, finiteIndicator (cyclicInterval (a : ZMod N) len) n * f (n.val : ℤ)) =
      (((len : ℝ) / N : ℝ) : ℂ) * (𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), f n) := by
  let I := cyclicInterval (a : ZMod N) len
  have hrep : (𝔼 n ∈ I, f (n.val : ℤ)) =
      𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), f n := by
    simpa only [finiteCorrelation, one_mul, star_star] using
      cyclicInterval_representative_correlation a len hbound hshort
        (fun _ : ZMod N => (1 : ℂ)) (fun n => star (f n))
  have hstar (n : ZMod N) : star (finiteIndicator I n) = finiteIndicator I n := by
    by_cases hn : n ∈ I <;> simp [finiteIndicator, hn]
  have h := finiteCorrelation_mul_indicator I (fun _ : ZMod N => (1 : ℂ))
    (fun n => star (f (n.val : ℤ)))
  simp only [finiteCorrelation, one_mul, star_mul, star_star, hstar, hrep] at h
  have hcard : I.card = len := cyclicInterval_card _ (by omega)
  simpa only [hcard, ZMod.card, Complex.ofReal_div, Complex.ofReal_natCast, mul_comm] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicCellAnchors
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_cyclic_cell_anchors {I : Type*} (N : ℕ) [NeZero N]
    (A : I → ZMod N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcircle : ∀ i x y, 0 < A i x → 0 < A i y →
      dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    ∃ anchor : I → ZMod N → ℝ,
      (∀ i h, |anchor i h| ≤ N) ∧
      ∀ i h x, x ∉ cyclicWrapExceptional h ρ → 0 < A i x →
        |(x.val : ℝ) - anchor i h| ≤ (N : ℝ) * ρ := by
  classical
  let pick (i : I) (h : ZMod N) : ZMod N :=
    if hx : ∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x then hx.choose else 0
  have hpick (i : I) (h : ZMod N)
      (hx : ∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x) :
      pick i h ∉ cyclicWrapExceptional h ρ ∧ 0 < A i (pick i h) := by
    simpa only [pick, dite_eq_left hx] using hx.choose_spec
  refine ⟨fun i h => ((pick i h).val : ℝ), ?_, ?_⟩
  · intro i h
    change |((pick i h).val : ℝ)| ≤ (N : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.le_of_lt (ZMod.val_lt (pick i h)))
  · intro i h x hx hAx
    obtain ⟨hy, hAy⟩ := hpick i h ⟨x, hx, hAx⟩
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hd := good_circle_observations_control_representatives h x (pick i h) hρ hx hy
      (hcircle i x (pick i h) hAx hAy)
    rw [← sub_div, abs_div, abs_of_pos hN] at hd
    simpa only [mul_comm ρ (N : ℝ)] using (div_le_iff₀ hN).mp hd

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RestrictedComplexChartSupport
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X Y : Type*}

theorem restrictedComplexChartDensity_norm_le (q : X → Y) (S : Set X)
    (hinj : Set.InjOn q S) (f : X → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) (y : Y) : ‖restrictedComplexChartDensity q S 1 f y‖ ≤ C := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply q S 1 f hinj hx, Complex.ofReal_one, one_mul]
    exact hf x
  · rw [restrictedComplexChartDensity_zero q S 1 f hy, norm_zero]
    exact hC

theorem restrictedComplexChartDensity_enlarge (q : X → Y) (S T : Set X)
    (hST : S ⊆ T) (hinj : Set.InjOn q T) (c : ℝ) (f : X → ℂ)
    (hsupport : Function.support f ⊆ S) :
    restrictedComplexChartDensity q S c f = restrictedComplexChartDensity q T c f := by
  funext y
  by_cases hy : y ∈ q '' T
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply q T c f hinj hx]
    by_cases hxs : x ∈ S
    · exact restrictedComplexChartDensity_apply q S c f (hinj.mono hST) hxs
    · have hzero : f x = 0 := by
        by_contra hf
        exact hxs (hsupport hf)
      have hout : q x ∉ q '' S := by
        rintro ⟨z, hz, he⟩
        exact hxs ((hinj (hST hz) hx he) ▸ hz)
      rw [restrictedComplexChartDensity_zero q S c f hout, hzero, mul_zero]
  · have hs : y ∉ q '' S := fun h => hy (Set.image_mono hST h)
    rw [restrictedComplexChartDensity_zero q S c f hs,
      restrictedComplexChartDensity_zero q T c f hy]

theorem restrictedComplexChartDensity_measurable [MeasurableSpace X] [MeasurableSpace Y]
    (q : X → Y) (S : Set X) (he : MeasurableEmbedding (fun x : S => q x.val))
    (c : ℝ) (f : X → ℂ) (hf : Measurable f) :
    Measurable (restrictedComplexChartDensity q S c f) :=
  measurable_const.mul (he.measurable_extend (hf.comp measurable_subtype_coe) measurable_const)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonStrideCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteCorrelation_commonStrideBox {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℤ) {d : ℕ} (hd : 0 < d) (K : I → ℕ) (f g : (I → ℤ) → ℂ) :
    finiteCorrelation (commonStrideBox b d K) f g =
      finiteCorrelation (integerBox K) (fun x => f (commonStridePoint b d x))
        (fun x => g (commonStridePoint b d x)) := by
  rw [commonStrideBox_eq_image]
  unfold finiteCorrelation
  exact Finset.expect_image (commonStridePoint_injective b hd).injOn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ScalarKernelDenseSliceStride
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarKernelCutoff_dense_slice_stride (s : ℕ) (G : Type*) [Fintype G]
    {p η : ℝ} (hη : 0 < η) {S step H : ℕ} (c : ℤ)
    (hcutoff : scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊ η ≤ S)
    (hstep : 0 < step)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (S : ℤ))
    (hdense : Real.exp (-(p + 1)) * S ≤ (H : ℝ)) :
    2 ≤ H ∧ (step : ℝ) ≤ 4 * Real.exp (p + 1) := by
  have hD : 0 < ⌈Real.exp (p + 1)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hc := ((scalarKernelCutoff_bounds (Fin (s + 1)) G (by norm_num : 0 < (1 : ℕ)) hD hη).2.2.1).trans hcutoff
  have hcR : (⌈Real.exp (p + 1)⌉₊ : ℝ) * ((s : ℝ) + 2) ≤ S := by
    simpa only [Fintype.card_fin, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hc)
  have hS : 2 * Real.exp (p + 1) ≤ S := by
    have hceil := Nat.le_ceil (Real.exp (p + 1))
    have hnonneg : 0 ≤ (⌈Real.exp (p + 1)⌉₊ : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hcR, hceil, hnonneg]
  have hSpos : 0 < S := by
    have h := (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (p + 1))).trans_le hS
    exact_mod_cast h
  have hH : 2 ≤ H := by
    have hmul := (mul_le_mul_of_nonneg_left hS (Real.exp_pos (-(p + 1))).le).trans hdense
    have he : Real.exp (-(p + 1)) * (2 * Real.exp (p + 1)) = 2 := by
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [he] at hmul
    exact_mod_cast hmul
  refine ⟨hH, ?_⟩
  have h := progression_slice_step_le_inverse_density c hSpos hstep hH (Real.exp_pos (-(p + 1)))
    hsubset (by simpa only [card_integerProgressionSupport c step H hstep] using hdense)
  simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_neg] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SlicedDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem slicedUniformCap_le_exp {ι : Type*} [Fintype ι] {a δ P : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (m : ℕ) (hm : Fintype.card ι ≤ m) :
    (SlicedProductBlock.uniformCap ι (a * δ ^ (Fintype.card ι + 1))
      (mul_pos ha (pow_pos hδ _)) : ℝ) ≤ Real.exp (P + (P + 2) * (m + 1)) := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  change (a * δ ^ (Fintype.card ι + 1))⁻¹ * 4 ^ Fintype.card ι ≤ _
  rw [mul_inv_rev, ← inv_pow]
  calc
    _ ≤ ((Real.exp P) ^ (Fintype.card ι + 1) * Real.exp P) *
        (Real.exp 2) ^ Fintype.card ι := by gcongr
    _ = Real.exp ((Fintype.card ι + 1) * P + P + Fintype.card ι * 2) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hm' : (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

theorem densityProductConstants_le_exp {D : Type*} [Fintype D]
    (K : D → ℝ≥0) {Q : ℝ} (hQ : 0 ≤ Q) (hK : ∀ d, (K d : ℝ) ≤ Real.exp Q)
    (O : ℕ) (hO : Fintype.card D ≤ O) :
    ((∏ d, K d : ℝ≥0) : ℝ) ≤ Real.exp ((O + 2) * (Q + 1) + O + 1) ∧
    (((∏ d, (K d + 1)) * ∑ d, K d * (2 * K d) : ℝ≥0) : ℝ) ≤
      Real.exp ((O + 2) * (Q + 1) + O + 1) := by
  have hO' : (Fintype.card D : ℝ) ≤ O := by exact_mod_cast hO
  have hp : (∏ d, (K d : ℝ)) ≤ Real.exp ((O : ℝ) * Q) := by
    calc
      _ ≤ ∏ _d : D, Real.exp Q := Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) (fun d _ => hK d)
      _ = Real.exp ((Fintype.card D : ℝ) * Q) := by simp [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hO' hQ)
  have hp1 : (∏ d, ((K d : ℝ) + 1)) ≤ Real.exp ((O : ℝ) * (Q + 1)) := by
    calc
      _ ≤ ∏ _d : D, Real.exp (Q + 1) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun d _ => by simpa only [add_comm] using one_add_le_exp_succ hQ (hK d))
      _ = Real.exp ((Fintype.card D : ℝ) * (Q + 1)) := by simp [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hO' (by positivity))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : (∑ d, (K d : ℝ) * (2 * K d)) ≤ Real.exp ((O : ℝ) + 2 * Q + 1) := by
    calc
      _ ≤ ∑ _d : D, Real.exp Q * (Real.exp 1 * Real.exp Q) :=
        Finset.sum_le_sum (fun d _ => by gcongr; exact hK d; exact hK d)
      _ = (Fintype.card D : ℝ) * Real.exp (2 * Q + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (O : ℝ) * Real.exp (2 * Q + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (O : ℝ)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · simp only [NNReal.coe_prod]
    exact hp.trans (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) O]))
  · simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_sum, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_ofNat]
    calc
      _ ≤ Real.exp ((O : ℝ) * (Q + 1)) * Real.exp ((O : ℝ) + 2 * Q + 1) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FullScalarCubeWindowLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem scalarCubeWindowResidueSet_full_one (I : Type*) [Fintype I] (L : ℕ)
    (r : Option I → ZMod 1) :
    scalarCubeWindowResidueSet I L L (fun _ => 1) r = integerScalarCubeSet I L := by
  ext x
  rw [mem_scalarCubeWindowResidueSet, mem_integerScalarCubeSet]
  exact and_iff_left (fun i => Subsingleton.elim _ _)

theorem scalarCubeWindowWeights_full_one (I : Type*) [Fintype I] [DecidableEq I]
    (L M D : ℕ) (hL : 0 < L) (hD : L ≤ D * L) (hM : 1 ≤ M)
    (r : Option I → ZMod 1) (hsize : (Fintype.card I + 1) * M ≤ L) :
    scalarCubeWindowWeights I L L M D hL le_rfl hD (fun _ => 1) r
      (fun _ => Nat.zero_lt_one) (fun _ => hM) hsize = integerScalarCubeWeights I L hL := by
  unfold scalarCubeWindowWeights
  simp only [scalarCubeWindowResidueSet_full_one]
  unfold integerScalarCubeWeights
  rw [FiniteProbabilityWeights.condition_condition]
  simp only [Finset.inter_self]

theorem affineScalarCubeWindowWeights_full_one (I : Type*) [Fintype I] [DecidableEq I]
    (L M D : ℕ) (c : ℤ) (hL : 0 < L) (hD : L ≤ D * L) (hM : 1 ≤ M)
    (r : Option I → ZMod 1) (hsize : (Fintype.card I + 1) * M ≤ L) :
    affineScalarCubeWindowWeights I L L M D c hL le_rfl hD (fun _ => 1) r
      (fun _ => Nat.zero_lt_one) (fun _ => hM) hsize = integerScalarCubeWeights I L hL := by
  unfold affineScalarCubeWindowWeights
  exact scalarCubeWindowWeights_full_one I L M D hL hD hM _ hsize

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DescentPartitionLengths
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem roundedPartitionLength_bounds (N : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρone : ρ ≤ 1) (hlarge : 2 ≤ ρ * (N : ℝ)) :
    0 < ⌊ρ * (N : ℝ)⌋₊ ∧ ⌊ρ * (N : ℝ)⌋₊ ≤ N ∧
      ρ * (N : ℝ) / 2 ≤ (⌊ρ * (N : ℝ)⌋₊ : ℝ) ∧
      (⌊ρ * (N : ℝ)⌋₊ : ℝ) ≤ ρ * (N : ℝ) ∧
      ((N / ⌊ρ * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 / ρ := by
  let H := ⌊ρ * (N : ℝ)⌋₊
  have hH : 0 < H := Nat.floor_pos.mpr (by linarith)
  have hHN : H ≤ N := Nat.floor_le_of_le (by
    nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hupper : (H : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by linarith)
  have hnext : ρ * (N : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlower : ρ * (N : ℝ) / 2 ≤ (H : ℝ) := by linarith
  have hHreal : 0 < (H : ℝ) := by exact_mod_cast hH
  have hquot : ((N / H : ℕ) : ℝ) * (H : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N H
  have hcount : ((N / H : ℕ) : ℝ) ≤ 2 / ρ := by
    calc
      ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / (H : ℝ) :=
        (le_div_iff₀ hHreal).mpr hquot
      _ ≤ 2 / ρ := (div_le_div_iff₀ hHreal hρ).mpr (by nlinarith)
  exact ⟨hH, hHN, hlower, hupper, hcount⟩

theorem comparableBoxPartitions_relative_length {I : Type*}
    (N H : I → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i)
    (ρ : ℝ) (hlower : ∀ i, ρ * (N i : ℝ) / 2 ≤ (H i : ℝ))
    (hupper : ∀ i, (H i : ℝ) ≤ ρ * (N i : ℝ))
    (i : I) (k : (comparableBoxPartitions N H hH hHN i).Label) :
    ρ * (N i : ℝ) / 2 ≤ ((comparableBoxPartitions N H hH hHN i).length k : ℝ) ∧
      ((comparableBoxPartitions N H hH hHN i).length k : ℝ) < 2 * ρ * (N i : ℝ) := by
  obtain ⟨hlo, hhi⟩ := comparableBoxPartitions_length N H hH hHN i k
  have hlo' : (H i : ℝ) ≤ ((comparableBoxPartitions N H hH hHN i).length k : ℝ) := by
    exact_mod_cast hlo
  have hhi' : ((comparableBoxPartitions N H hH hHN i).length k : ℝ) < 2 * (H i : ℝ) := by
    exact_mod_cast hhi
  constructor
  · exact (hlower i).trans hlo'
  · nlinarith [hupper i]

theorem comparableBoxPartitions_relative_card {I : Type*} [Fintype I] [DecidableEq I]
    (N H : I → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i)
    (ρ : ℝ) (hcount : ∀ i, ((N i / H i : ℕ) : ℝ) ≤ 2 / ρ) :
    (Fintype.card (∀ i, (comparableBoxPartitions N H hH hHN i).Label) : ℝ) ≤
      (2 / ρ) ^ Fintype.card I := by
  rw [comparableBoxPartitions_card, Nat.cast_prod]
  calc
    (∏ i, ((N i / H i : ℕ) : ℝ)) ≤ ∏ _i : I, 2 / ρ :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcount i)
    _ = (2 / ρ) ^ Fintype.card I := by
      simp only [Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_descent_partition_lengths {I : Type*} [Fintype I]
    (N : I → ℕ) (M : ℕ) (A : I → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hsize : ∀ i, (N i : ℝ) ≤ 2 * (M : ℝ) * A i)
    (hlarge : ∀ i, 8 ≤ δ * (N i : ℝ))
    (R : I → ℝ) (hR : ∀ i, 0 ≤ R i) (ε : ℝ)
    (hcount : (∑ i, R i / (N i : ℝ)) ≤ δ * ε / 8) :
    ∃ H : I → ℕ, (∀ i, 0 < H i) ∧ (∀ i, H i ≤ N i) ∧
      (∀ i, δ * (N i : ℝ) / 8 ≤ (H i : ℝ)) ∧
      (∀ i, (H i : ℝ) ≤ δ * (N i : ℝ) / 4) ∧
      (∀ i, 2 * (H i : ℝ) ≤ (M : ℝ) * A i * δ) ∧
      (∑ i, R i / (H i : ℝ)) ≤ ε := by
  let H : I → ℕ := fun i => ⌊(δ / 4) * (N i : ℝ)⌋₊
  have hround (i : I) := roundedPartitionLength_bounds (N i) (δ / 4)
    (by positivity) (by linarith) (by nlinarith [hlarge i])
  have hH : ∀ i, 0 < H i := fun i => (hround i).1
  have hHN : ∀ i, H i ≤ N i := fun i => (hround i).2.1
  have hlo : ∀ i, δ * (N i : ℝ) / 8 ≤ (H i : ℝ) := by
    intro i
    have h := (hround i).2.2.1
    change (δ / 4) * (N i : ℝ) / 2 ≤ (H i : ℝ) at h
    nlinarith
  have hhi : ∀ i, (H i : ℝ) ≤ δ * (N i : ℝ) / 4 := by
    intro i
    have h := (hround i).2.2.2.1
    change (H i : ℝ) ≤ (δ / 4) * (N i : ℝ) at h
    nlinarith
  have hfreeze : ∀ i, 2 * (H i : ℝ) ≤ (M : ℝ) * A i * δ := by
    intro i
    calc
      2 * (H i : ℝ) ≤ δ * (N i : ℝ) / 2 := by nlinarith [hhi i]
      _ ≤ δ * (2 * (M : ℝ) * A i) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsize i) hδ.le) (by norm_num)
      _ = _ := by ring
  have hratio (i : I) : R i / (H i : ℝ) ≤ (8 / δ) * (R i / (N i : ℝ)) := by
    have hN : 0 < (N i : ℝ) := by nlinarith [hlarge i, Nat.cast_nonneg (α := ℝ) (N i)]
    calc
      R i / (H i : ℝ) ≤ R i / (δ * (N i : ℝ) / 8) :=
        div_le_div_of_nonneg_left (hR i) (by positivity) (hlo i)
      _ = _ := by field_simp
  refine ⟨H, hH, hHN, hlo, hhi, hfreeze, ?_⟩
  calc
    (∑ i, R i / (H i : ℝ)) ≤ ∑ i, (8 / δ) * (R i / (N i : ℝ)) :=
      Finset.sum_le_sum (fun i _ => hratio i)
    _ = (8 / δ) * ∑ i, R i / (N i : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (8 / δ) * (δ * ε / 8) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = ε := by field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCubeMinorGoodMass
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {I : Type*} [Fintype I]

theorem affine_preimage_volume_real (L : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (b : I → ℝ) (s : Set (I → ℝ)) :
    volume.real ((fun x => b + L x) ⁻¹' s) = inverseJacobian L * volume.real s := by
  change (volume (L ⁻¹' ((fun x => b + x) ⁻¹' s))).toReal = _
  rw [Measure.addHaar_preimage_continuousLinearEquiv volume L, measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem affine_sublevel_volume_real (L : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (b : I → ℝ) (Ω : Set (I → ℝ)) (g : (I → ℝ) → ℝ) (u : ℝ) :
    volume.real (Ω ∩ {x | |g (b + L x)| ≤ u}) = inverseJacobian L *
      volume.real (((fun x => b + L x) '' Ω) ∩ {x | |g x| ≤ u}) := by
  have he : Ω ∩ {x | |g (b + L x)| ≤ u} =
      (fun x => b + L x) ⁻¹' (((fun x => b + L x) '' Ω) ∩ {x | |g x| ≤ u}) := by
    ext x
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨⟨x, hx, rfl⟩, hg⟩
    · rintro ⟨⟨y, hy, he⟩, hg⟩
      have hyx : y = x := L.injective (add_left_cancel he)
      exact ⟨hyx ▸ hy, hg⟩
  rw [he, affine_preimage_volume_real]

theorem exists_affine_boolean_minor_sublevel_bound {O α : Type*}
    [Fintype O] [Fintype α] [DecidableEq O] [DecidableEq α]
    (c : O → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c o|) :
    ∃ r : O → Option α, ∀ (d : ℕ), 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) (b : Fin N → ℝ)
        (Ω : Set (Fin N → ℝ)) (R u : ℝ), 1 ≤ R →
      (∀ x ∈ Ω, ∀ j, |(b + L x) j| ≤ R) → 0 < u →
      volume.real (Ω ∩ {x | |((booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r).map
        (MvPolynomial.eval ((b + L x) ∘ e))).det| ≤ u}) ≤
        inverseJacobian L * (R ^ N * multivariateSublevelConstant N d *
          (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨r, hr⟩ := exists_boolean_minor_sublevel_bound c sets hsets h hh hcard e hN hc₀ hc
  refine ⟨r, ?_⟩
  intro d hd hdeg L b Ω R u hR hΩ hu
  rw [affine_sublevel_volume_real L b Ω
    (fun x => ((booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r).map
      (MvPolynomial.eval (x ∘ e))).det) u]
  apply mul_le_mul_of_nonneg_left _ (inverseJacobian_pos L).le
  apply hr d hd hdeg _ R u hR _ hu
  rintro y ⟨x, hx, rfl⟩ j
  exact hΩ x hx j

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def reindexedAffineSource {I : Type*} {N : ℕ} (e : I ≃ Fin N)
    (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) (b : Fin N → ℝ) (a : I → ℝ) : I → ℝ :=
  (b + L (a ∘ e.symm)) ∘ e

theorem reindexedAffineSource_continuous {I : Type*} [Fintype I] {N : ℕ}
    (e : I ≃ Fin N) (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) (b : Fin N → ℝ) :
    Continuous (reindexedAffineSource e L b) := by
  unfold reindexedAffineSource
  fun_prop

theorem reindexedAffineSource_apply {I : Type*} {N : ℕ} (e : I ≃ Fin N)
    (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) (b x : Fin N → ℝ) :
    reindexedAffineSource e L b (x ∘ e) = (b + L x) ∘ e := by
  have he : (x ∘ e) ∘ e.symm = x := by funext j; simp
  simp only [reindexedAffineSource, he]

theorem exists_affine_cube_minor_probability_bound {O α : Type*}
    [Fintype O] [Fintype α] [DecidableEq O] [DecidableEq α]
    (c : O → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c o|) :
    ∃ r : O → Option α, ∀ d : ℕ, 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) (b : Fin N → ℝ) (R u : ℝ),
      1 ≤ R → (∀ x ∈ reindexedBlockCubeDomain e, ∀ j, |(b + L x) j| ≤ R) → 0 < u →
      (blockCubeMeasure O (Fin h) α).real
        {a | |booleanMinorDeterminant c sets id (⟨0, hh⟩ : Fin h) r
          (reindexedAffineSource e L b a)| ≤ u} ≤
        scalarCubeDomainDensity α ^ Fintype.card (O × Fin h) * inverseJacobian L *
          (R ^ N * multivariateSublevelConstant N d *
            (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨r, hr⟩ := exists_affine_boolean_minor_sublevel_bound c sets hsets h hh hcard e hN hc₀ hc
  refine ⟨r, ?_⟩
  intro d hd hdeg L b R u hR hbox hu
  have hsm : MeasurableSet {a | |booleanMinorDeterminant c sets id (⟨0, hh⟩ : Fin h) r
      (reindexedAffineSource e L b a)| ≤ u} :=
    measurableSet_le (((booleanMinorDeterminant_contDiff c sets id (⟨0, hh⟩ : Fin h) r).continuous.comp
      (reindexedAffineSource_continuous e L b)).measurable.abs) measurable_const
  rw [blockCubeMeasure_real_reindex e _ hsm]
  simp only [Set.mem_ofPred_eq, reindexedAffineSource_apply]
  have hvol := hr d hd hdeg L b (reindexedBlockCubeDomain e) R u hR hbox hu
  exact (mul_le_mul_of_nonneg_left hvol
    (pow_nonneg (scalarCubeDomainDensity_pos α).le (Fintype.card (O × Fin h)))).trans_eq
      (mul_assoc _ _ _).symm

theorem booleanMinorDeterminant_affine_sublevel_marginal {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (hblock : Function.Injective block)
    (v : F) (r : O → Option α)
    (T : (BlockParameter B F α → ℝ) → (BlockParameter B F α → ℝ))
    (T₀ : (BlockParameter O F α → ℝ) → (BlockParameter O F α → ℝ))
    (hT₀ : Measurable T₀)
    (hrestrict : ∀ a, restrictBlockParameters block (T a) = T₀ (restrictBlockParameters block a)) (u : ℝ) :
    (blockCubeMeasure B F α).real {a | |booleanMinorDeterminant c sets block v r (T a)| ≤ u} =
      (blockCubeMeasure O F α).real {a | |booleanMinorDeterminant (c ∘ block) sets id v r (T₀ a)| ≤ u} := by
  have hs : MeasurableSet {a | |booleanMinorDeterminant (c ∘ block) sets id v r (T₀ a)| ≤ u} :=
    measurableSet_le (((booleanMinorDeterminant_contDiff (c ∘ block) sets id v r).continuous.measurable.comp
      hT₀).abs) measurable_const
  have hm := (restrictBlockParameters_cube_measurePreserving (F := F) (α := α) block hblock).measureReal_preimage
    hs.nullMeasurableSet
  have he : {a | |booleanMinorDeterminant c sets block v r (T a)| ≤ u} =
      restrictBlockParameters block ⁻¹'
        {a | |booleanMinorDeterminant (c ∘ block) sets id v r (T₀ a)| ≤ u} := by
    ext a
    change |booleanMinorDeterminant c sets block v r (T a)| ≤ u ↔ _
    rw [booleanMinorDeterminant_restrict c sets block v r (T a), hrestrict]
    rfl
  rw [he]
  exact hm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem inverseJacobian_coordinateScale_le {I : Type*} [Fintype I]
    (a : I → ℝ) (ha : ∀ i, a i ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hwidth : ∀ i, δ ≤ |a i|) :
    inverseJacobian (coordinateScaleEquiv a ha).toContinuousLinearEquiv ≤ δ⁻¹ ^ Fintype.card I := by
  rw [inverseJacobian_eq]
  change |LinearMap.det (coordinateScaleEquiv a ha).toLinearMap|⁻¹ ≤ _
  rw [diagonalDensityTransport_det, Finset.abs_prod, ← Finset.prod_inv_distrib]
  calc
    _ ≤ ∏ _i : I, δ⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact inv_nonneg.mpr (abs_nonneg _)
      · intro i _
        simpa only [one_div] using one_div_le_one_div_of_le hδ (hwidth i)
    _ = _ := by simp

theorem exists_allocated_affine_cube_minor_probability_bound {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : O → B) (hblock : Function.Injective block)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c (block o)|) :
    ∃ r : O → Option α, ∀ d : ℕ, 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ (center width : BlockParameter B (Fin h) α → ℝ) (δ u : ℝ), 0 < δ →
      (∀ z : BlockParameter O (Fin h) α, δ ≤ |restrictBlockParameters block width z|) →
      (∀ z : BlockParameter O (Fin h) α,
        |restrictBlockParameters block center z| + |restrictBlockParameters block width z| ≤ 1) →
      0 < u →
      (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant c sets block (⟨0, hh⟩ : Fin h) r
          (fun z => center z + width z * a z)| ≤ u} ≤
        scalarCubeDomainDensity α ^ Fintype.card (O × Fin h) * δ⁻¹ ^ N *
          (multivariateSublevelConstant N d *
            (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨r, hr⟩ := exists_affine_cube_minor_probability_bound
    (c ∘ block) sets hsets h hh hcard e hN hc₀ hc
  refine ⟨r, ?_⟩
  intro d hd hdeg center width δ u hδ hwidth hbox hu
  let w : Fin N → ℝ := restrictBlockParameters block width ∘ e.symm
  let b : Fin N → ℝ := restrictBlockParameters block center ∘ e.symm
  have hw (i) : δ ≤ |w i| := hwidth (e.symm i)
  have hwne (i) : w i ≠ 0 := abs_pos.mp (hδ.trans_le (hw i))
  let L := (coordinateScaleEquiv w hwne).toContinuousLinearEquiv
  let T := fun a : BlockParameter B (Fin h) α → ℝ => fun z => center z + width z * a z
  let T₀ := reindexedAffineSource e L b
  have hrestrict (a) : restrictBlockParameters block (T a) = T₀ (restrictBlockParameters block a) := by
    funext z
    change center (block z.1, z.2) + width (block z.1, z.2) * a (block z.1, z.2) =
      b (e z) + w (e z) * restrictBlockParameters block a (e.symm (e z))
    simp only [w, b, Function.comp_apply, e.symm_apply_apply, restrictBlockParameters]
  rw [booleanMinorDeterminant_affine_sublevel_marginal c sets block hblock (⟨0, hh⟩ : Fin h) r
    T T₀ (reindexedAffineSource_continuous e L b).measurable hrestrict u]
  have hbox' (x) (hx : x ∈ reindexedBlockCubeDomain e) (i) : |(b + L x) i| ≤ (1 : ℝ) := by
    change |b i + w i * x i| ≤ 1
    calc
      _ ≤ |b i| + |w i * x i| := abs_add_le _ _
      _ = |b i| + |w i| * |x i| := by rw [abs_mul]
      _ ≤ |b i| + |w i| := add_le_add le_rfl
        (mul_le_of_le_one_right (abs_nonneg _) (reindexedBlockCubeDomain_box e hx i))
      _ ≤ 1 := hbox (e.symm i)
  have hp := hr d hd hdeg L b 1 u le_rfl hbox' hu
  simp only [one_pow, one_mul] at hp
  apply hp.trans
  have hJ : inverseJacobian L ≤ δ⁻¹ ^ N := by
    simpa only [Fintype.card_fin] using inverseJacobian_coordinateScale_le w hwne hδ hw
  have hconst : 0 ≤ multivariateSublevelConstant N d := (multivariateSublevelConstant_pos hN d).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (pow_nonneg (scalarCubeDomainDensity_pos α).le _))
    (mul_nonneg hconst (Real.rpow_nonneg (by positivity) _))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def affineCubeMinorThreshold (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h N d : ℕ) (c₀ δ η : ℝ) : ℝ :=
  polynomialSublevelThreshold (N * d) (Fintype.card J)
    (cubeMinorProbabilityConstant O α h N d * δ⁻¹ ^ N)
    (cubeMinorProbabilityScale O N d c₀) η

theorem affineCubeMinorThreshold_pos (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ δ η : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) (hη : 0 < η) :
    0 < affineCubeMinorThreshold J O α h N d c₀ δ η :=
  polynomialSublevelThreshold_pos _ _
    (mul_nonneg (cubeMinorProbabilityConstant_pos O α h hN d).le (pow_nonneg (inv_nonneg.mpr hδ.le) _))
    (cubeMinorProbabilityScale_pos O N d hc₀).le hη

theorem affineCubeMinorThreshold_log_inv (J O α : Type*) [Fintype J] [Fintype O] [Fintype α]
    [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ δ η : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) (hη : 0 < η) :
    Real.log (affineCubeMinorThreshold J O α h N d c₀ δ η)⁻¹ =
      Real.log 2 + Real.log (1 + cubeMinorProbabilityScale O N d c₀) +
        (N * d : ℕ) * Real.log (1 + 2 * (cubeMinorProbabilityConstant O α h N d * δ⁻¹ ^ N) *
          (Fintype.card J + 1 : ℝ) / η) :=
  polynomialSublevelThreshold_log_inv _ _
    (mul_nonneg (cubeMinorProbabilityConstant_pos O α h hN d).le (pow_nonneg (inv_nonneg.mpr hδ.le) _))
    (cubeMinorProbabilityScale_pos O N d hc₀).le hη

theorem exists_affine_cube_minor_thresholds {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : J → O → B) (hblock : ∀ j, Function.Injective (block j))
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    (d : ℕ) (hd : 0 < d) (hdeg : Fintype.card O * (h - 1) ≤ d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ j o, c₀ ≤ |c j (block j o)|) :
    ∃ sel : J → O → Option α, ∀ δ η : ℝ, 0 < δ → 0 < η →
      ∀ center width : BlockParameter B (Fin h) α → ℝ,
      (∀ j z, δ ≤ |restrictBlockParameters (block j) width z|) →
      (∀ j z, |restrictBlockParameters (block j) center z| +
        |restrictBlockParameters (block j) width z| ≤ 1) →
      (∑ j, (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) (fun z => center z + width z * a z)| <
          2 * affineCubeMinorThreshold J O α h N d c₀ δ η}) ≤ η / 2 := by
  choose sel hsel using (fun j => exists_allocated_affine_cube_minor_probability_bound
    (c j) sets hsets h hh hcard (block j) (hblock j) e hN hc₀ (hc j))
  refine ⟨sel, ?_⟩
  intro δ η hδ hη center width hwidth hbox
  let K := cubeMinorProbabilityConstant O α h N d * δ⁻¹ ^ N
  let scale := cubeMinorProbabilityScale O N d c₀
  let κ := affineCubeMinorThreshold J O α h N d c₀ δ η
  have hK : 0 < K := mul_pos (cubeMinorProbabilityConstant_pos O α h hN d) (pow_pos (inv_pos.mpr hδ) _)
  have hscale : 0 < scale := cubeMinorProbabilityScale_pos O N d hc₀
  have hκ : 0 < κ := affineCubeMinorThreshold_pos J O α h hN d hc₀ hδ hη
  have hp (j : J) : (blockCubeMeasure B (Fin h) α).real
      {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) (fun z => center z + width z * a z)| < 2 * κ} ≤
        K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
    have hm : (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) (fun z => center z + width z * a z)| < 2 * κ} ≤
      (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) (fun z => center z + width z * a z)| ≤ 2 * κ} := by
      apply measureReal_mono
      · intro a ha
        change |booleanMinorDeterminant (c j) sets (block j) (⟨0, hh⟩ : Fin h) (sel j) (fun z => center z + width z * a z)| ≤ 2 * κ
        exact le_of_lt ha
      · exact measure_ne_top _ _
    apply hm.trans
    have hb := hsel j d hd hdeg center width δ (2 * κ) hδ (hwidth j) (hbox j) (by positivity)
    simpa only [K, scale, cubeMinorProbabilityConstant, cubeMinorProbabilityScale,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hb
  calc
    _ ≤ ∑ _j : J, K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun j _ => hp j)
    _ = (Fintype.card J : ℝ) * K * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ η / 2 := polynomialSublevelThreshold_total_bound (Nat.mul_pos hN hd) hK.le hscale.le hη

end Erdos3

end

section

namespace Erdos3

lemma log_one_add_inverse_width_pow {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (N : ℕ) :
    Real.log (1 + A * δ⁻¹ ^ N) ≤ Real.log (1 + A) + (N : ℝ) * Real.log δ⁻¹ := by
  have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδone
  have hp : 1 ≤ δ⁻¹ ^ N := one_le_pow₀ hi
  have hmul : 1 + A * δ⁻¹ ^ N ≤ (1 + A) * δ⁻¹ ^ N := by nlinarith
  have hlog := Real.log_le_log (show 0 < 1 + A * δ⁻¹ ^ N by positivity) hmul
  rw [Real.log_mul (by positivity : (1 + A : ℝ) ≠ 0) (by positivity : δ⁻¹ ^ N ≠ 0),
    Real.log_pow] at hlog
  exact hlog

theorem affineCubeMinorThreshold_log_inv_slice_bound (J O α : Type*) [Fintype J] [Fintype O]
    [Fintype α] [DecidableEq α] (h : ℕ) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {c₀ δ η : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    Real.log (affineCubeMinorThreshold J O α h N d c₀ δ η)⁻¹ ≤
      Real.log 2 + Real.log (1 + cubeMinorProbabilityScale O N d c₀) +
        (N * d : ℕ) * (Real.log (1 + 2 * cubeMinorProbabilityConstant O α h N d *
          (Fintype.card J + 1 : ℝ) / η) + (N : ℝ) * Real.log δ⁻¹) := by
  rw [affineCubeMinorThreshold_log_inv J O α h hN d hc₀ hδ hη]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (N * d))
  have hA : 0 ≤ 2 * cubeMinorProbabilityConstant O α h N d * (Fintype.card J + 1 : ℝ) / η :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cubeMinorProbabilityConstant_pos O α h hN d).le)
      (by positivity)) hη.le
  have hb := log_one_add_inverse_width_pow hA hδ hδone N
  convert hb using 1
  congr 1
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

variable {B O J α : Type*} [Fintype B] [Fintype O] [Fintype J] [Fintype α]
  [DecidableEq B] [DecidableEq O] [DecidableEq α] {h : ℕ}

noncomputable def affineBooleanCubeDeterminant
    (c : B → ℝ) (sets : O → Finset α) (block : O → B)
    (v : Fin h) (sel : O → Option α)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ) (x : (B × Fin h) → Option α → ℝ) : ℝ :=
  booleanMinorDeterminant c sets block v sel (b + L (blockCubeFlatten B (Fin h) α x))

theorem affineBooleanCubeDeterminant_contDiff
    (c : B → ℝ) (sets : O → Finset α) (block : O → B)
    (v : Fin h) (sel : O → Option α)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ) :
    ContDiff ℝ ∞ (affineBooleanCubeDeterminant c sets block v sel L b) :=
  (booleanMinorDeterminant_contDiff c sets block v sel).comp
    (contDiff_const.add (L.contDiff.comp (blockCubeFlatten B (Fin h) α).contDiff))

noncomputable def affineBooleanCubeGoodWeight
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B)
    (v : Fin h) (sel : J → O → Option α)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ)
    (ψ : ℝ → ℝ) (r : B × Fin h → ℝ) (κ : J → ℝ) :
    (BlockParameter B (Fin h) α → ℝ) → ℝ :=
  blockCubeWeight (scalarCubeGoodWeight α ψ r κ
    (fun j => affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b))

noncomputable def affineBooleanCubeCutoff
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B)
    (v : Fin h) (sel : J → O → Option α)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ)
    (ψ : ℝ → ℝ) (r : B × Fin h → ℝ) (κ : J → ℝ)
    (a : BlockParameter B (Fin h) α → ℝ) : ℝ :=
  goodDomainCutoff ψ κ
    (fun j => affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b)
    (scalarCubeProductCutoff α r) ((blockCubeFlatten B (Fin h) α).symm a)

variable (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B)
  (v : Fin h) (sel : J → O → Option α)
  (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
  (b : BlockParameter B (Fin h) α → ℝ)
  (ψ : ℝ → ℝ) (r : B × Fin h → ℝ) (κ : J → ℝ)

theorem affineBooleanCubeCutoff_contDiff (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (affineBooleanCubeCutoff c sets block v sel L b ψ r κ) :=
  (goodDomainCutoff_smooth ψ hψ κ _
    (fun j => affineBooleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j) L b) _
    (scalarCubeProductCutoff_smooth r)).comp (blockCubeFlatten B (Fin h) α).symm.contDiff

theorem affineBooleanCubeCutoff_range (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (x : BlockParameter B (Fin h) α → ℝ) :
    affineBooleanCubeCutoff c sets block v sel L b ψ r κ x ∈ Set.Icc (0 : ℝ) 1 :=
  goodDomainCutoff_range ψ hrange κ _ _ (scalarCubeProductCutoff_range r) _

theorem affineBooleanCubeGoodWeight_spec
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hr : ∀ i, 0 < r i) (hκ : ∀ j, 0 < κ j) :
    let w := affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ a, 0 ≤ w a) ∧ (∫ a, |w a|) ≤ 1 ∧
      ∀ a ∈ tsupport w, (∀ z, |a z| ≤ 1) ∧
        ∀ j, κ j ≤ |booleanMinorDeterminant (c j) sets (block j) v (sel j) (b + L a)| := by
  let d := fun j => affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b
  have hs := scalarCubeGoodWeight_spec ψ hψ hrange hzero r hr κ hκ d
    (fun j => affineBooleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j) L b)
  refine ⟨blockCubeWeight_contDiff _ hs.1, blockCubeWeight_compact _ hs.2.1,
    fun a => hs.2.2.2.1 _, ?_, ?_⟩
  · change (∫ a, |blockCubeWeight (scalarCubeGoodWeight α ψ r κ d) a|) ≤ 1
    rw [blockCubeWeight_abs_integral]
    exact hs.2.2.2.2
  · intro a ha
    refine ⟨blockCubeWeight_box _ (fun x hx => (hs.2.2.1 hx).1) ha, ?_⟩
    change a ∈ tsupport (blockCubeWeight (scalarCubeGoodWeight α ψ r κ d)) at ha
    rw [blockCubeWeight_tsupport] at ha
    intro j
    simpa only [d, affineBooleanCubeDeterminant, ContinuousLinearEquiv.apply_symm_apply] using
      (hs.2.2.1 ha).2 j

theorem affineBooleanCubeGoodWeight_integral_test (hr : ∀ i, 0 < r i)
    (f : (BlockParameter B (Fin h) α → ℝ) → ℝ) :
    (∫ a, affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ a * f a) =
      ∫ a, affineBooleanCubeCutoff c sets block v sel L b ψ r κ a * f a
        ∂blockCubeMeasure B (Fin h) α := by
  unfold affineBooleanCubeGoodWeight
  rw [blockCubeWeight_integral_test, blockCubeMeasure_integral]
  simp only [affineBooleanCubeCutoff, ContinuousLinearEquiv.symm_apply_apply]
  exact scalarCubeGoodWeight_integral_test ψ r hr κ _ _

theorem affineBooleanCubeGoodWeight_measure
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hr : ∀ i, 0 < r i) (hκ : ∀ j, 0 < κ j) :
    realDensityMeasure volume (affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ) =
      realDensityMeasure (blockCubeMeasure B (Fin h) α)
        (affineBooleanCubeCutoff c sets block v sel L b ψ r κ) := by
  let w := affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ
  let χ := affineBooleanCubeCutoff c sets block v sel L b ψ r κ
  have hw := affineBooleanCubeGoodWeight_spec c sets block v sel L b ψ r κ hψ hrange hzero hr hκ
  have hm : Measurable χ :=
    (affineBooleanCubeCutoff_contDiff c sets block v sel L b ψ r κ hψ).continuous.measurable
  have h01 := affineBooleanCubeCutoff_range c sets block v sel L b ψ r κ hrange
  let : IsFiniteMeasure (realDensityMeasure volume w) :=
    realDensityMeasure_finite volume w (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1) hw.2.2.1
  let : IsFiniteMeasure (realDensityMeasure (blockCubeMeasure B (Fin h) α) χ) :=
    realDensityMeasure_finite _ χ (cutoff_integrable _ χ hm h01) (fun a => (h01 a).1)
  apply finiteMeasure_eq_of_integrals
  intro f _
  rw [realDensityMeasure_integral volume w hw.1.continuous.measurable hw.2.2.1,
    realDensityMeasure_integral _ χ hm (fun a => (h01 a).1)]
  exact affineBooleanCubeGoodWeight_integral_test c sets block v sel L b ψ r κ hr f

theorem affineBooleanCubeGoodWeight_mass_lower
    (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, 2 ≤ |t| → ψ t = 1) (hr : ∀ i, 0 < r i) (hκ : ∀ j, 0 < κ j) :
    1 - scalarCubeBoundaryConstant α * ∑ i, r i -
        ∑ j, (blockCubeMeasure B (Fin h) α).real
          {a | |booleanMinorDeterminant (c j) sets (block j) v (sel j) (b + L a)| < 2 * κ j} ≤
      ∫ a, affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ a := by
  unfold affineBooleanCubeGoodWeight
  rw [blockCubeWeight_integral]
  have hs := scalarCubeGoodWeight_mass_lower ψ hψ hrange hone r hr κ hκ
    (fun j => affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b)
    (fun j => affineBooleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j) L b)
  have he (j : J) :
      (scalarCubeProductMeasure (B × Fin h) α).real
        {x | |affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b x| < 2 * κ j} =
      (blockCubeMeasure B (Fin h) α).real
        {a | |booleanMinorDeterminant (c j) sets (block j) v (sel j) (b + L a)| < 2 * κ j} := by
    symm
    exact blockCubeMeasure_real_apply _ (measurableSet_lt
      (((booleanMinorDeterminant_contDiff (c j) sets (block j) v (sel j)).comp
        (contDiff_const.add L.contDiff)).continuous.measurable.abs) measurable_const)
  simp_rw [he] at hs
  exact hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators NNReal

variable {B O J α : Type*} [Fintype B] [Fintype O] [Fintype J] [Fintype α]
  [DecidableEq B] [DecidableEq O] [DecidableEq α] {h : ℕ}

theorem affineBooleanCubeDeterminant_fderiv_norm_le
    (c : B → ℝ) (sets : O → Finset α) (block : O → B)
    (v : Fin h) (sel : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ) (hL : ‖L‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ o, |c (block o)| ≤ C)
    (x : (B × Fin h) → Option α → ℝ)
    (hx : ∀ z, |(b + L (blockCubeFlatten B (Fin h) α x)) z| ≤ 1) :
    ‖fderiv ℝ (affineBooleanCubeDeterminant c sets block v sel L b) x‖ ≤
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C 1 := by
  let e := (blockCubeFlatten B (Fin h) α).toContinuousLinearMap
  have hLe : ‖L.comp e‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le L e).trans
    exact (mul_le_mul hL (blockCubeFlatten_norm_le_one B (Fin h) α)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hF := (booleanMinorDeterminant_contDiff c sets block v sel).differentiable (by norm_num)
  have hd := affineSlice_fderiv (booleanMinorDeterminant c sets block v sel) b (L.comp e) x
    (hF (b + (L.comp e) x))
  change fderiv ℝ (affineBooleanCubeDeterminant c sets block v sel L b) x = _ at hd
  rw [hd]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hLe)).trans
      (booleanMinorDeterminant_fderiv_norm_le c sets block v sel hcard _ hC le_rfl hc hx)

theorem affineBooleanCubeGoodWeight_derivative_budget
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B)
    (v : Fin h) (sel : J → O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (L : (BlockParameter B (Fin h) α → ℝ) →L[ℝ] (BlockParameter B (Fin h) α → ℝ))
    (b : BlockParameter B (Fin h) α → ℝ) (hL : ‖L‖ ≤ 1)
    (hbox : ∀ x ∈ scalarCubeProductDomain (B × Fin h) α,
      ∀ z, |(b + L (blockCubeFlatten B (Fin h) α x)) z| ≤ 1)
    (C : J → ℝ) (hC : ∀ j, 0 ≤ C j) (hc : ∀ j o, |c j (block j o)| ≤ C j)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ j, 0 < κ j) :
    (∑ z : BlockParameter B (Fin h) α, ∫ a,
      |fderiv ℝ (affineBooleanCubeGoodWeight c sets block v sel L b ψ r κ) a (Pi.single z 1)|) ≤
      (∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * T / r i) +
        (Fintype.card (B × Fin h) : ℝ) * ((Fintype.card α : ℝ) + 1) *
          (∑ j, (A : ℝ) / κ j * productMinorDeterminantDerivativeBound
            (Fintype.card (BlockParameter B (Fin h) α)) (Fintype.card O) (Fintype.card α) h (C j) 1) := by
  let d := fun j => affineBooleanCubeDeterminant (c j) sets (block j) v (sel j) L b
  have hd := fun j => affineBooleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j) L b
  have hw : ContDiff ℝ 1 (scalarCubeGoodWeight α ψ r κ d) :=
    (scalarCubeProductWeight_spec (α := α) r hr).1.mul
      ((sublevelCutoffProduct_smooth ψ hψ κ d hd).of_le (by norm_num))
  unfold affineBooleanCubeGoodWeight
  rw [blockCubeWeight_derivative_sum _ hw]
  let D : J → ℝ≥0 := fun j => ⟨productMinorDeterminantDerivativeBound
    (Fintype.card (BlockParameter B (Fin h) α)) (Fintype.card O) (Fintype.card α) h (C j) 1,
      productMinorDeterminantDerivativeBound_nonneg _ _ _ _ (hC j) zero_le_one⟩
  exact scalarCubeGoodWeight_derivative_budget ψ hψ hrange A T hLip hTransition r hr κ hκ d hd D
    (fun j x hx => affineBooleanCubeDeterminant_fderiv_norm_le (c j) sets (block j) v (sel j)
      hcard L b hL (hC j) (hc j) x (hbox x hx))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff

theorem exists_affine_cube_good_mass {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : J → O → B) (hblock : ∀ j, Function.Injective (block j))
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    (d : ℕ) (hd : 0 < d) (hdeg : Fintype.card O * (h - 1) ≤ d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ j o, c₀ ≤ |c j (block j o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : J → O → Option α, ∀ δ η : ℝ, 0 < δ → 0 < η →
      ∀ (center width : BlockParameter B (Fin h) α → ℝ) (hw : ∀ z, width z ≠ 0),
      (∀ j z, δ ≤ |restrictBlockParameters (block j) width z|) →
      (∀ j z, |restrictBlockParameters (block j) center z| +
        |restrictBlockParameters (block j) width z| ≤ 1) →
      1 - η ≤ ∫ a, affineBooleanCubeGoodWeight c sets block (⟨0, hh⟩ : Fin h) sel
        (coordinateScaleEquiv width hw).toContinuousLinearEquiv.toContinuousLinearMap center ψ
        (fun _ => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2))
        (fun _ => affineCubeMinorThreshold J O α h N d c₀ δ η) a := by
  obtain ⟨sel, hs⟩ := exists_affine_cube_minor_thresholds c sets hsets h hh hcard
    block hblock e hN d hd hdeg hc₀ hc
  refine ⟨sel, ?_⟩
  intro δ η hδ hη center width hw hwidth hbox
  let κ := affineCubeMinorThreshold J O α h N d c₀ δ η
  have hκ : 0 < κ := affineCubeMinorThreshold_pos J O α h hN d hc₀ hδ hη
  have hr := scalarCubeProductBoundaryRadius_pos (B × Fin h) α (half_pos hη)
  have hm := affineBooleanCubeGoodWeight_mass_lower c sets block (⟨0, hh⟩ : Fin h) sel
    (coordinateScaleEquiv width hw).toContinuousLinearEquiv.toContinuousLinearMap center ψ
    (fun _ => scalarCubeProductBoundaryRadius (B × Fin h) α (η / 2)) (fun _ => κ)
    hψ hrange hone (fun _ => hr) (fun _ => hκ)
  have hp := hs δ η hδ hη center width hwidth hbox
  have he (a : BlockParameter B (Fin h) α → ℝ) :
      center + (coordinateScaleEquiv width hw).toContinuousLinearEquiv.toContinuousLinearMap a =
        fun z => center z + width z * a z := rfl
  simp only [he] at hm
  have hb := scalarCubeProductBoundaryRadius_loss (B × Fin h) α (half_pos hη)
  linarith only [hm, hp, hb]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProgressionEndpointUnitBox
noncomputable section
namespace OAI

section

namespace Erdos3

theorem progression_slice_endpoint_unit_box {S step H : ℕ} (c : ℤ)
    (hS : 0 < S) (hstep : 0 < step) (hH : 0 < H)
    (hcontained : integerProgressionSupport c (step : ℤ) H ⊆
      Finset.Ico (0 : ℤ) (S : ℤ)) :
    0 ≤ (c : ℝ) / S ∧
      0 ≤ (step : ℝ) * ((H - 1 : ℕ) : ℝ) / S ∧
      (c : ℝ) / S + (step : ℝ) * ((H - 1 : ℕ) : ℝ) / S ≤ 1 := by
  have hfirst := hcontained (integerProgressionSupport_point c step H hstep 0 hH)
  have hlast := hcontained (integerProgressionSupport_point c step H hstep
    (H - 1) (by omega))
  have hc : (0 : ℝ) ≤ c := by
    have he : (0 : ℤ) ≤ c := by simpa using (Finset.mem_Ico.mp hfirst).1
    exact_mod_cast he
  have hend : (c : ℝ) + (step : ℝ) * ((H - 1 : ℕ) : ℝ) < S := by
    exact_mod_cast (Finset.mem_Ico.mp hlast).2
  have hSreal : (0 : ℝ) < S := by exact_mod_cast hS
  refine ⟨div_nonneg hc hSreal.le, by positivity, ?_⟩
  rw [← add_div]
  exact (div_le_one hSreal).mpr hend.le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarWindowPartitions
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def scalarWindowLength (N : ℕ) (S : ℝ) : ℕ :=
  min N ⌊S / 4⌋₊

theorem scalarWindowLength_bounds {N : ℕ} {S K : ℝ}
    (hN : 0 < N) (hS : 4 ≤ S) (hK : 0 ≤ K) (hratio : S ≤ K * N) :
    0 < scalarWindowLength N S ∧ scalarWindowLength N S ≤ N ∧
      2 * (scalarWindowLength N S : ℝ) ≤ S / 2 ∧
      S ≤ (K + 8) * scalarWindowLength N S := by
  have hfloor : 1 ≤ ⌊S / 4⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ S / 4)).mpr (by norm_num; linarith)
  have hfloorle : (⌊S / 4⌋₊ : ℝ) ≤ S / 4 := Nat.floor_le (by positivity)
  have hgap : S / 4 < (⌊S / 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (S / 4)
  have hpositive : 0 < scalarWindowLength N S := lt_min hN (by omega)
  have hsmall : scalarWindowLength N S ≤ ⌊S / 4⌋₊ := min_le_right _ _
  have hsmallreal : (scalarWindowLength N S : ℝ) ≤ (⌊S / 4⌋₊ : ℝ) := by exact_mod_cast hsmall
  refine ⟨hpositive, min_le_left _ _, by linarith, ?_⟩
  by_cases hNF : N ≤ ⌊S / 4⌋₊
  · rw [scalarWindowLength, min_eq_left hNF]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · rw [scalarWindowLength, min_eq_right (le_of_not_ge hNF)]
    have hfloorreal : (1 : ℝ) ≤ ⌊S / 4⌋₊ := by exact_mod_cast hfloor
    nlinarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) ⌊S / 4⌋₊)]

theorem exists_scalarWindowPartitions {I : Type*} (N : I → ℕ) (S : I → ℝ) (K : ℝ)
    (hN : ∀ i, 0 < N i) (hS : ∀ i, 4 ≤ S i) (hK : 0 ≤ K)
    (hratio : ∀ i, S i ≤ K * N i) :
    ∃ P : ∀ i, FiniteProgressionPartition (N i),
      (∀ i c, (P i).step c = 1) ∧ (∀ i c, 0 < (P i).length c) ∧
      (∀ i c, ((P i).length c : ℝ) ≤ S i / 2) ∧
      (∀ i c, S i ≤ (K + 8) * (P i).length c) := by
  let H := fun i => scalarWindowLength (N i) (S i)
  have hbounds i := scalarWindowLength_bounds (hN i) (hS i) hK (hratio i)
  let P := comparableBoxPartitions N H (fun i => (hbounds i).1) (fun i => (hbounds i).2.1)
  have hlength i c := comparableBoxPartitions_length N H (fun i => (hbounds i).1)
    (fun i => (hbounds i).2.1) i c
  refine ⟨P, comparableBoxPartitions_step _ _ _ _, ?_, ?_, ?_⟩
  · intro i c
    exact (hbounds i).1.trans_le (hlength i c).1
  · intro i c
    have hlen : ((P i).length c : ℝ) < 2 * H i := by exact_mod_cast (hlength i c).2
    exact hlen.le.trans (hbounds i).2.2.1
  · intro i c
    exact (hbounds i).2.2.2.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (hlength i c).1) (by linarith))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.HypergraphBundleSourceGoodnessBridge
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace HypergraphBundle

variable {G : Type*} [Fintype G] [DecidableEq G]
  {k r : ℕ}

noncomputable def projectedEdgeOrderIso
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty) :
    Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) ≃
      {j : Fin k // j ∈ g.image B.projection} := by
  let t := g.image B.projection
  let e := B.orderedConfigurationBundleFace hg hne
  have hcard : t.card = e.lowerRank.1 + 1 := by
    have hedge :
        positiveOrderedFaceEdge e = t := by
      dsimp [e, orderedConfigurationBundleFace, t]
      exact positiveOrderedFaceEdge_ofEdge
        (g.image B.projection)
        (B.projectedEdge_nonempty hg hne)
        (B.projectedEdge_card_le hg)
    calc
      t.card = (positiveOrderedFaceEdge e).card :=
        congrArg Finset.card hedge.symm
      _ = e.rank := positiveOrderedFaceEdge_card e
      _ = e.lowerRank.1 + 1 := rfl
  exact (t.orderIsoOfFin hcard).toEquiv

@[simp]
theorem projectedEdgeOrderIso_apply_val
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty)
    (i : Fin ((B.orderedConfigurationBundleFace
      hg hne).lowerRank.1 + 1)) :
    ((B.projectedEdgeOrderIso hg hne) i).1 =
      (B.orderedConfigurationBundleFace hg hne).face i := by
  rfl

noncomputable def orderedConfigurationBundleFaceTupleEquiv
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty) :
    ({v : K // v ∈ g} → G) ≃
      (Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) → G) :=
  (Equiv.arrowCongr
      (B.projectionEquiv hg)
      (Equiv.refl G)).trans
    (Equiv.arrowCongr
      (B.projectedEdgeOrderIso hg hne).symm
      (Equiv.refl G))

omit [Fintype G] [DecidableEq G] in
@[simp]
theorem orderedConfigurationBundleFaceTupleEquiv_apply
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty)
    (y : {v : K // v ∈ g} → G) :
    B.orderedConfigurationBundleFaceTupleEquiv hg hne y =
      B.orderedConfigurationBundleFaceTuple hg hne y := by
  funext i
  unfold orderedConfigurationBundleFaceTupleEquiv
    orderedConfigurationBundleFaceTuple
    orderedConfigurationEdgeTuple projectedEdgeOrderIso
  rfl

def ambientPositiveFaceOfProperSubface
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    PositiveOrderedFace k r where
  lowerRank :=
    ⟨d.lowerRank.1,
      lt_trans d.lowerRank.2 e.lowerRank.2⟩
  face := orderedFullLowerAmbientFace e d

@[simp]
theorem ambientPositiveFaceOfProperSubface_rank
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    (ambientPositiveFaceOfProperSubface e d).rank = d.rank := by
  rfl

theorem ambientPositiveFaceOfProperSubface_edge_ssubset
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    positiveOrderedFaceEdge
        (ambientPositiveFaceOfProperSubface e d) ⊂
      positiveOrderedFaceEdge e := by
  constructor
  · intro v hv
    rw [mem_positiveOrderedFaceEdge] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    exact ⟨d.face i, rfl⟩
  · intro h
    have hcard :=
      Finset.card_le_card h
    rw [positiveOrderedFaceEdge_card,
      positiveOrderedFaceEdge_card] at hcard
    exact
      (Nat.not_le_of_gt
        (properPositiveOrderedSubface_rank_lt_upper d)) hcard

theorem exists_properPositiveOrderedSubface_of_edge_ssubset
    (e f : PositiveOrderedFace k r)
    (hfe :
      positiveOrderedFaceEdge f ⊂
        positiveOrderedFaceEdge e) :
    ∃ d : ProperPositiveOrderedSubface e.lowerRank.1,
      ambientPositiveFaceOfProperSubface e d = f := by
  have hrank : f.rank < e.rank := by
    rw [← positiveOrderedFaceEdge_card,
      ← positiveOrderedFaceEdge_card]
    exact Finset.card_lt_card hfe
  have hrange :
      Set.range f.face ⊆ Set.range e.face := by
    intro v hv
    rw [← mem_positiveOrderedFaceEdge] at hv ⊢
    exact hfe.1 hv
  choose q hq using fun i : Fin (f.lowerRank.1 + 1) =>
    hrange ⟨i, rfl⟩
  have hqmono : StrictMono q := by
    intro i j hij
    apply e.face.lt_iff_lt.mp
    rw [hq i, hq j]
    exact f.face.strictMono hij
  let dface : OrderedFace
      (e.lowerRank.1 + 1) (f.lowerRank.1 + 1) :=
    OrderEmbedding.ofStrictMono q hqmono
  have hdlt : f.lowerRank.1 < e.lowerRank.1 := by
    simpa [PositiveOrderedFace.rank] using hrank
  let d : ProperPositiveOrderedSubface e.lowerRank.1 :=
    ⟨⟨f.lowerRank.1, hdlt⟩, dface⟩
  refine ⟨d, ?_⟩
  apply positiveOrderedFaceEdge_injective
  apply Finset.Subset.antisymm
  · intro v hv
    rw [mem_positiveOrderedFaceEdge] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, (hq i).symm⟩
  · intro v hv
    rw [mem_positiveOrderedFaceEdge] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, hq i⟩

noncomputable def orderedConfigurationStrictFaceFamily
    (e : PositiveOrderedFace k r) :
    Finset (PositiveOrderedFace k r) :=
  Finset.univ.filter fun f =>
    positiveOrderedFaceEdge f ⊂ positiveOrderedFaceEdge e

@[simp]
theorem mem_orderedConfigurationStrictFaceFamily
    (e f : PositiveOrderedFace k r) :
    f ∈ orderedConfigurationStrictFaceFamily e ↔
      positiveOrderedFaceEdge f ⊂ positiveOrderedFaceEdge e := by
  simp [orderedConfigurationStrictFaceFamily]

theorem positiveOrderedFaceEdge_boundary_ssubset
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1)) :
    positiveOrderedFaceEdge (e.boundary hpos i) ⊂
      positiveOrderedFaceEdge e := by
  rcases e with ⟨⟨j, hjr⟩, eface⟩
  cases j with
  | zero =>
      simp at hpos
  | succ n =>
      constructor
      · intro v hv
        rw [mem_positiveOrderedFaceEdge] at hv ⊢
        obtain ⟨q, rfl⟩ := hv
        exact ⟨i.succAbove q, rfl⟩
      · intro h
        have hc := Finset.card_le_card h
        rw [positiveOrderedFaceEdge_card,
          positiveOrderedFaceEdge_card] at hc
        exact
          (Nat.not_le_of_gt
            ((⟨⟨n + 1, hjr⟩, eface⟩ :
                PositiveOrderedFace k r).boundary_rank_lt
              hpos i)) hc

noncomputable def extendConfigurationFaceTuple
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    Fin k → G :=
  (splitOrderedFaceEquiv e.face).symm
    (y, orderedFaceComplementTuple e.face A.witness)

@[simp]
theorem orderedFaceTuple_extendConfigurationFaceTuple
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFaceTuple e.face
        (extendConfigurationFaceTuple P A e y) = y := by
  exact orderedFaceTuple_splitOrderedFaceEquiv_symm _ _ _

@[simp]
theorem extendConfigurationFaceTuple_projection
    {K : Type*} [Fintype K] [DecidableEq K]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty)
    (y : {v : K // v ∈ g} → G)
    (v : {v : K // v ∈ g}) :
    extendConfigurationFaceTuple P A
        (B.orderedConfigurationBundleFace hg hne)
        (B.orderedConfigurationBundleFaceTuple hg hne y)
        (B.projection v.1) =
      y v := by
  let j := B.projectionEquiv hg v
  let i :=
    (B.projectedEdgeOrderIso hg hne).symm j
  have hi :
      B.projectedEdgeOrderIso hg hne i = j :=
    (B.projectedEdgeOrderIso hg hne).apply_symm_apply j
  have hface :
      (B.orderedConfigurationBundleFace hg hne).face i =
        B.projection v.1 := by
    calc
      (B.orderedConfigurationBundleFace hg hne).face i =
          ((B.projectedEdgeOrderIso hg hne) i).1 := by
        rw [B.projectedEdgeOrderIso_apply_val]
      _ = j.1 := congrArg Subtype.val hi
      _ = B.projection v.1 := by
        exact B.projectionEquiv_apply_val hg v
  rw [← hface]
  change
    orderedFaceTuple
        (B.orderedConfigurationBundleFace hg hne).face
        (extendConfigurationFaceTuple P A
          (B.orderedConfigurationBundleFace hg hne)
          (B.orderedConfigurationBundleFaceTuple hg hne y)) i =
      y v
  rw [orderedFaceTuple_extendConfigurationFaceTuple]
  change
    B.projectedEdgeTuple hg y
        ((B.projectedEdgeOrderIso hg hne) i) =
      y v
  rw [hi]
  exact congrArg y
    ((B.projectionEquiv hg).symm_apply_apply v)

theorem sourceFullMixedBoundaryWeight_eq_strictFaceProduct
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    sourceFullMixedBoundaryWeight P A e y =
      partialConfigurationWeight A
        (orderedConfigurationStrictFaceFamily e)
        (extendConfigurationFaceTuple P A e y) := by
  classical
  let x := extendConfigurationFaceTuple P A e y
  have hxe : orderedFaceTuple e.face x = y :=
    orderedFaceTuple_extendConfigurationFaceTuple P A e y
  by_cases hy :
      y ∈ (orderedFullLowerBoundaryPartition P.coarse e).part
        (orderedFaceTuple e.face A.witness)
  · rw [show sourceFullMixedBoundaryWeight P A e y = 1 by
          exact partitionAtomIndicator_of_mem _ _ hy]
    unfold partialConfigurationWeight
    symm
    apply Finset.prod_eq_one
    intro f hf
    have hfe :
      positiveOrderedFaceEdge f ⊂
          positiveOrderedFaceEdge e :=
      (mem_orderedConfigurationStrictFaceFamily e f).1
        hf
    obtain ⟨d, rfl⟩ :=
      exists_properPositiveOrderedSubface_of_edge_ssubset e f hfe
    unfold configurationFaceWeight
    apply partitionAtomIndicator_of_mem
    have hd :=
      (mem_orderedFullLowerBoundaryPartition_part_iff
        P.coarse e
        (orderedFaceTuple e.face A.witness) y).1 hy |>.2 d
    change
      orderedFaceTuple
          (orderedFullLowerAmbientFace e d) x ∈
        (A.atom
          (orderedFullLowerComplexRank e d)
          (orderedFullLowerAmbientFace e d)).1
    rw [A.atom_eq_partitionAtomAt]
    change
      orderedFaceTuple d.face
          (orderedFaceTuple e.face x) ∈
        (P.coarse.partition
          (orderedFullLowerComplexRank e d)
          (orderedFullLowerAmbientFace e d)).part
          (orderedFaceTuple d.face
            (orderedFaceTuple e.face A.witness))
    rw [hxe]
    exact hd
  · rw [show sourceFullMixedBoundaryWeight P A e y = 0 by
          exact partitionAtomIndicator_of_not_mem _ _ hy]
    by_contra hprod
    have hprod' :
        partialConfigurationWeight A
            (orderedConfigurationStrictFaceFamily e) x ≠ 0 :=
      fun hz => hprod hz.symm
    have hall :
        ∀ f ∈ orderedConfigurationStrictFaceFamily e,
          configurationFaceWeight A f
              (orderedFaceTuple f.face x) ≠ 0 := by
      intro f hf
      exact Finset.prod_ne_zero_iff.mp
        (by simpa [partialConfigurationWeight] using hprod') f hf
    exfalso
    apply hy
    apply
      (mem_orderedFullLowerBoundaryPartition_part_iff
        P.coarse e
        (orderedFaceTuple e.face A.witness) y).2
    constructor
    · rw [mem_orderedBoundaryPartition_part_iff]
      intro i
      by_cases he0 : e.lowerRank.1 = 0
      · have hsub :
            eraseBoundaryCoordinate i y =
              eraseBoundaryCoordinate i
                (orderedFaceTuple e.face A.witness) :=
          by
            funext q
            have hq : q.1 < 0 := by
              simpa [he0] using q.2
            omega
        rw [hsub]
        exact
          (positiveFaceLowerLayer P.coarse e
            (eraseBoundaryFace e.face i)).mem_part
            (Finset.mem_univ _)
      · have hepos : 0 < e.lowerRank.1 :=
          Nat.pos_of_ne_zero he0
        let f := e.boundary hepos i
        have hfstrict :
            positiveOrderedFaceEdge f ⊂
              positiveOrderedFaceEdge e := by
          exact positiveOrderedFaceEdge_boundary_ssubset
            e hepos i
        have hfmem :
            f ∈ orderedConfigurationStrictFaceFamily e :=
          (mem_orderedConfigurationStrictFaceFamily e f).2 hfstrict
        have hfweight := hall f hfmem
        rw [← hxe]
        exact
          coarse_boundary_mem_of_coarse_configuration_weight_ne_zero
            P A e hepos i x hfweight
    · intro d
      let f := ambientPositiveFaceOfProperSubface e d
      have hfmem :
          f ∈ orderedConfigurationStrictFaceFamily e :=
        (mem_orderedConfigurationStrictFaceFamily e f).2
          (ambientPositiveFaceOfProperSubface_edge_ssubset e d)
      have hfweight := hall f hfmem
      unfold configurationFaceWeight at hfweight
      have hfatom :
          orderedFaceTuple f.face x ∈
            (A.atom f.lowerRank.succ f.face).1 := by
        by_contra hnot
        exact hfweight
          (partitionAtomIndicator_of_not_mem _ _ hnot)
      rw [A.atom_eq_partitionAtomAt] at hfatom
      change
        orderedFaceTuple
            (orderedFullLowerAmbientFace e d) x ∈
          (P.coarse.partition
            (orderedFullLowerComplexRank e d)
            (orderedFullLowerAmbientFace e d)).part
            (orderedFaceTuple
              (orderedFullLowerAmbientFace e d) A.witness)
        at hfatom
      simp only [orderedFaceTuple_orderedFullLowerAmbientFace]
        at hfatom
      simpa only [hxe] using hfatom

def liftProjectedSubedge
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (g₀ : Finset K) (t : Finset (Fin k)) :
    Finset K :=
  g₀.filter fun v => B.projection v ∈ t

theorem liftProjectedSubedge_subset
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (g₀ : Finset K) (t : Finset (Fin k)) :
    B.liftProjectedSubedge g₀ t ⊆ g₀ := by
  exact Finset.filter_subset _ _

theorem image_liftProjectedSubedge
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (g₀ : Finset K) {t : Finset (Fin k)}
    (ht : t ⊆ g₀.image B.projection) :
    (B.liftProjectedSubedge g₀ t).image B.projection = t := by
  ext j
  constructor
  · intro hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hv).2
  · intro hj
    obtain ⟨v, hvg, hvj⟩ :=
      Finset.mem_image.mp (ht hj)
    apply Finset.mem_image.mpr
    refine ⟨v, Finset.mem_filter.mpr ⟨hvg, ?_⟩, hvj⟩
    exact hvj ▸ hj

theorem liftProjectedSubedge_image_eq
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ g : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hgg₀ : g ⊆ g₀) :
    B.liftProjectedSubedge g₀
        (g.image B.projection) = g := by
  ext v
  constructor
  · intro hv
    have hvg₀ := (Finset.mem_filter.mp hv).1
    obtain ⟨w, hwg, hwv⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp hv).2
    have hwg₀ : w ∈ g₀ := hgg₀ hwg
    have hwv' : w = v :=
      B.projection_injective_on_edge g₀ hg₀ hwg₀ hvg₀ hwv
    exact hwv' ▸ hwg
  · intro hv
    exact Finset.mem_filter.mpr
      ⟨hgg₀ hv,
        Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

theorem strictBoundaryLocalProduct_orderedConfiguration_eq_sourceFull
    {K : Type*} [Fintype K] [DecidableEq K]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (hclosed : B.IsClosedUnderInclusion)
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hne : g₀.Nonempty)
    (y : {v : K // v ∈ g₀} → G) :
    B.strictBoundaryLocalProduct g₀
        (B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A)) y =
      sourceFullMixedBoundaryWeight P A
        (B.orderedConfigurationBundleFace hg₀ hne)
        (B.orderedConfigurationBundleFaceTuple hg₀ hne y) := by
  classical
  let e := B.orderedConfigurationBundleFace hg₀ hne
  let u := B.orderedConfigurationBundleFaceTuple hg₀ hne y
  let x := extendConfigurationFaceTuple P A e u
  have heedge :
      positiveOrderedFaceEdge e =
        g₀.image B.projection := by
    dsimp [e, orderedConfigurationBundleFace]
    exact positiveOrderedFaceEdge_ofEdge
      (g₀.image B.projection)
      (B.projectedEdge_nonempty hg₀ hne)
      (B.projectedEdge_card_le hg₀)
  let z : EdgeComplement g₀ → G :=
    fun v => A.witness (B.projection v.1)
  let xK : K → G :=
    (splitEdgeEquiv g₀).symm (y, z)
  have hxK : edgeTuple g₀ xK = y := by
    exact edgeTuple_splitEdgeEquiv_symm g₀ y z
  have hlocalProduct :
      B.strictBoundaryLocalProduct g₀
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) y =
        (B.strictBoundary g₀).bundleProduct
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) xK := by
    calc
      B.strictBoundaryLocalProduct g₀
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) y =
        B.strictBoundaryLocalProduct g₀
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A))
          (edgeTuple g₀ xK) := by
            rw [hxK]
      _ =
        (B.strictBoundary g₀).bundleProduct
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) xK :=
        B.strictBoundaryLocalProduct_edgeTuple g₀
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) xK
  have hempty : ∅ ∈ (B.strictBoundary g₀).edges := by
    apply (B.mem_strictBoundary_edges g₀ ∅).2
    refine ⟨hclosed hg₀ (Finset.empty_subset g₀), ?_⟩
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.empty_subset _, hne.ne_empty.symm⟩
  have hemptyWeight :
      B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A) ∅
          (edgeTuple ∅ xK) = 1 := by
    rw [B.pullbackBaseEdgeWeight_of_mem
      (orderedConfigurationBaseWeight A)
      ((B.mem_strictBoundary_edges g₀ ∅).1 hempty).1]
    exact orderedConfigurationBaseWeight_empty A _
  rw [hlocalProduct]
  rw [sourceFullMixedBoundaryWeight_eq_strictFaceProduct P A e u]
  unfold bundleProduct partialConfigurationWeight
  rw [← Finset.prod_erase_mul _ _ hempty,
    hemptyWeight, mul_one]
  apply Finset.prod_bij
    (fun g _hg =>
      positiveOrderedFaceOfEdge
        (g.image B.projection)
        (Finset.image_nonempty.mpr
          (Finset.nonempty_iff_ne_empty.mpr
            (Finset.mem_erase.mp _hg).1))
        (B.projectedEdge_card_le
          (((B.mem_strictBoundary_edges g₀ g).1
            (Finset.mem_of_mem_erase _hg)).1)))
  · intro g hg
    simp only [Finset.mem_erase] at hg
    rw [mem_orderedConfigurationStrictFaceFamily]
    rw [positiveOrderedFaceEdge_ofEdge]
    rw [heedge]
    have hgstrict :=
      ((B.mem_strictBoundary_edges g₀ g).1 hg.2).2
    constructor
    · intro j hj
      obtain ⟨v, hvg, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr
        ⟨v, hgstrict.1 hvg, rfl⟩
    · intro hreverse
      apply hgstrict.2
      intro v hvg₀
      obtain ⟨w, hwg, hwv⟩ :=
        Finset.mem_image.mp
          (hreverse
            (Finset.mem_image.mpr
              ⟨v, hvg₀, rfl⟩))
      have hwg₀ : w ∈ g₀ := hgstrict.1 hwg
      have hwv' : w = v :=
        B.projection_injective_on_edge
          g₀ hg₀ hwg₀ hvg₀ hwv
      exact hwv' ▸ hwg
  · intro g₁ hg₁ g₂ hg₂ heq
    have himage :
        g₁.image B.projection =
          g₂.image B.projection := by
      simpa only [positiveOrderedFaceEdge_ofEdge] using
        congrArg positiveOrderedFaceEdge heq
    have hg₁sub :=
      ((B.mem_strictBoundary_edges g₀ g₁).1
        (Finset.mem_of_mem_erase hg₁)).2.1
    have hg₂sub :=
      ((B.mem_strictBoundary_edges g₀ g₂).1
        (Finset.mem_of_mem_erase hg₂)).2.1
    rw [← B.liftProjectedSubedge_image_eq hg₀ hg₁sub,
      ← B.liftProjectedSubedge_image_eq hg₀ hg₂sub,
      himage]
  · intro f hf
    have hfe :=
      (mem_orderedConfigurationStrictFaceFamily e f).1 hf
    let t := positiveOrderedFaceEdge f
    let g := B.liftProjectedSubedge g₀ t
    have ht : t ⊆ g₀.image B.projection := by
      simpa [e, orderedConfigurationBundleFace,
        positiveOrderedFaceEdge_ofEdge] using hfe.1
    have hgsub : g ⊆ g₀ :=
      B.liftProjectedSubedge_subset g₀ t
    have hgmem : g ∈ B.edges :=
      hclosed hg₀ hgsub
    have himage : g.image B.projection = t :=
      B.image_liftProjectedSubedge g₀ ht
    have hgne : g ≠ ∅ := by
      intro hzero
      have : t = ∅ := by simpa [hzero] using himage.symm
      have htne := positiveOrderedFaceEdge_nonempty f
      change t.Nonempty at htne
      rw [this] at htne
      exact Finset.not_nonempty_empty htne
    have hgproper : g ⊂ g₀ := by
      refine ⟨hgsub, ?_⟩
      intro hgg
      have hgeq : g = g₀ :=
        Finset.Subset.antisymm hgsub hgg
      have : t = g₀.image B.projection := by
        rw [← himage, hgeq]
      apply hfe.2
      rw [heedge, ← this]
    refine ⟨g, Finset.mem_erase.mpr
      ⟨hgne,
        (B.mem_strictBoundary_edges g₀ g).2
          ⟨hgmem, hgproper⟩⟩, ?_⟩
    apply positiveOrderedFaceEdge_injective
    simpa only [positiveOrderedFaceEdge_ofEdge] using himage
  · intro g hg
    simp only [Finset.mem_erase] at hg
    have hgB :=
      ((B.mem_strictBoundary_edges g₀ g).1 hg.2).1
    rw [B.pullbackBaseEdgeWeight_of_mem
      (orderedConfigurationBaseWeight A) hgB]
    unfold orderedConfigurationBaseWeight
    simp only [dite_eq_left (Finset.image_nonempty.mpr
      (Finset.nonempty_iff_ne_empty.mpr hg.1))]
    simp only [dite_eq_left (B.projectedEdge_card_le hgB)]
    congr 1
    have hgne : g.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hg.1
    change
      B.orderedConfigurationBundleFaceTuple
          hgB hgne (edgeTuple g xK) =
        orderedFaceTuple
          (B.orderedConfigurationBundleFace hgB hgne).face x
    funext i
    let v : {v : K // v ∈ g} :=
      (B.projectionEquiv hgB).symm
        (B.projectedEdgeOrderIso hgB hgne i)
    have hgsub :
        g ⊆ g₀ :=
      ((B.mem_strictBoundary_edges g₀ g).1 hg.2).2.1
    let v₀ : {v : K // v ∈ g₀} :=
      ⟨v.1, hgsub v.2⟩
    have hprojection :
        (B.orderedConfigurationBundleFace hgB hgne).face i =
          B.projection v₀.1 := by
      calc
        (B.orderedConfigurationBundleFace hgB hgne).face i =
            (B.projectedEdgeOrderIso hgB hgne i).1 := by
          rw [B.projectedEdgeOrderIso_apply_val]
        _ = ((B.projectionEquiv hgB) v).1 := by
          rw [Equiv.apply_symm_apply]
        _ = B.projection v.1 :=
          B.projectionEquiv_apply_val hgB v
        _ = B.projection v₀.1 := rfl
    calc
      B.orderedConfigurationBundleFaceTuple
          hgB hgne (edgeTuple g xK) i =
          xK v.1 := by
        rfl
      _ = y v₀ := by
        have hv := congrFun hxK v₀
        exact hv
      _ = x (B.projection v₀.1) := by
        symm
        exact
          B.extendConfigurationFaceTuple_projection
            P A hg₀ hne y v₀
      _ =
          orderedFaceTuple
            (B.orderedConfigurationBundleFace hgB hgne).face
            x i := by
        rw [orderedFaceTuple, hprojection]

theorem strictBoundary_bundleCount_orderedConfiguration_eq_sourceFullMass
    {K : Type*} [Fintype K] [DecidableEq K]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (hclosed : B.IsClosedUnderInclusion)
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hne : g₀.Nonempty) :
    (B.strictBoundary g₀).bundleCount
        ((B.strictBoundary g₀).pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A)) =
      mean (sourceFullMixedBoundaryWeight P A
        (B.orderedConfigurationBundleFace hg₀ hne)) := by
  classical
  rw [← B.bundleCount_pullback_eq_of_subset_of_projection_eq
    (B.strictBoundary g₀)
    (Finset.filter_subset _ _)
    rfl
    (orderedConfigurationBaseWeight A)]
  cases isEmpty_or_nonempty G with
  | inl hG =>
      let : IsEmpty G := hG
      have : Nonempty K := ⟨hne.choose⟩
      have :
          Nonempty
            (Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1)) :=
        ⟨⟨0, Nat.succ_pos _⟩⟩
      simp only [bundleCount, mean_empty]
  | inr hG =>
      let : Nonempty G := hG
      unfold bundleCount
      rw [mean_splitEdge g₀]
      unfold mean₂
      have hfiber :
          ∀ y : {v : K // v ∈ g₀} → G,
            mean (fun z : EdgeComplement g₀ → G =>
                (B.strictBoundary g₀).bundleProduct
                  (B.pullbackBaseEdgeWeight
                    (orderedConfigurationBaseWeight A))
                  ((splitEdgeEquiv g₀).symm (y, z))) =
              sourceFullMixedBoundaryWeight P A
                (B.orderedConfigurationBundleFace hg₀ hne)
                (B.orderedConfigurationBundleFaceTupleEquiv
                  hg₀ hne y) := by
        intro y
        calc
          mean (fun z : EdgeComplement g₀ → G =>
              (B.strictBoundary g₀).bundleProduct
                (B.pullbackBaseEdgeWeight
                  (orderedConfigurationBaseWeight A))
                ((splitEdgeEquiv g₀).symm (y, z))) =
              mean (fun _z : EdgeComplement g₀ → G =>
                B.strictBoundaryLocalProduct g₀
                  (B.pullbackBaseEdgeWeight
                    (orderedConfigurationBaseWeight A)) y) := by
            apply congrArg mean
            funext z
            rw [← B.strictBoundaryLocalProduct_edgeTuple g₀
              (B.pullbackBaseEdgeWeight
                (orderedConfigurationBaseWeight A))
              ((splitEdgeEquiv g₀).symm (y, z))]
            rw [edgeTuple_splitEdgeEquiv_symm]
          _ =
              B.strictBoundaryLocalProduct g₀
                (B.pullbackBaseEdgeWeight
                  (orderedConfigurationBaseWeight A)) y := by
            exact mean_const _
          _ =
              sourceFullMixedBoundaryWeight P A
                (B.orderedConfigurationBundleFace hg₀ hne)
                (B.orderedConfigurationBundleFaceTuple hg₀ hne y) :=
            B.strictBoundaryLocalProduct_orderedConfiguration_eq_sourceFull
              P A hclosed hg₀ hne y
          _ =
              sourceFullMixedBoundaryWeight P A
                (B.orderedConfigurationBundleFace hg₀ hne)
                (B.orderedConfigurationBundleFaceTupleEquiv hg₀ hne y) := by
            rw [orderedConfigurationBundleFaceTupleEquiv_apply]
      rw [show
        (fun y : {v : K // v ∈ g₀} → G =>
          mean (fun z : EdgeComplement g₀ → G =>
            (B.strictBoundary g₀).bundleProduct
              (B.pullbackBaseEdgeWeight
                (orderedConfigurationBaseWeight A))
              ((splitEdgeEquiv g₀).symm (y, z)))) =
          fun y =>
            sourceFullMixedBoundaryWeight P A
              (B.orderedConfigurationBundleFace hg₀ hne)
              (B.orderedConfigurationBundleFaceTupleEquiv
                hg₀ hne y) by
        funext y
        exact hfiber y]
      exact mean_equiv
        (B.orderedConfigurationBundleFaceTupleEquiv hg₀ hne)
        (fun y =>
          sourceFullMixedBoundaryWeight P A
            (B.orderedConfigurationBundleFace hg₀ hne)
            (B.orderedConfigurationBundleFaceTupleEquiv hg₀ hne y))
        (sourceFullMixedBoundaryWeight P A
          (B.orderedConfigurationBundleFace hg₀ hne))
        (fun _ => rfl)

theorem hasOrderedConfigurationBundleLocalizedDefect_of_sourceFullMixedGood
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsSourceFullMixedGood P α β) :
    HasOrderedConfigurationBundleLocalizedDefect P A β := by
  intro K _ _ B hclosed g₀ hg₀ hmax hne
  let e := B.orderedConfigurationBundleFace hg₀ hne
  have hrank : e.rank = g₀.card := by
    unfold e orderedConfigurationBundleFace
    rw [← positiveOrderedFaceEdge_card]
    rw [positiveOrderedFaceEdge_ofEdge]
    exact B.card_image_projection hg₀
  have hlocal := hgood.localized_defect P A α β e
  rw [← hrank]
  rw [B.strictBoundary_bundleCount_orderedConfiguration_eq_sourceFullMass
    P A hclosed hg₀ hne]
  calc
    mean (fun y =>
        B.orderedConfigurationBundleLocalizedDefect
            P A hg₀ hne y ^ 2) =
        sourceFullMixedLocalizedDefectSq P A e := by
      apply mean_equiv
        (B.orderedConfigurationBundleFaceTupleEquiv hg₀ hne)
      intro y
      unfold orderedConfigurationBundleLocalizedDefect
        orderedConfigurationBundleDefect
        sourceFullMixedDefect
      rw [B.strictBoundaryLocalProduct_orderedConfiguration_eq_sourceFull
        P A hclosed hg₀ hne y]
      rw [mul_pow, sourceFullMixedBoundaryWeight_sq]
      rw [orderedConfigurationBundleFaceTupleEquiv_apply]
    _ ≤
        β e.rank *
          mean (sourceFullMixedBoundaryWeight P A e) :=
      hlocal

end HypergraphBundle

end Erdos3.FixedDensity

end

end OAI
end

