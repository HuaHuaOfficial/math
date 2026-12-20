import Conjectures.Erdos.ProgressionsPort.G0032

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductCellMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteCellMean {X A : Type*} [Fintype X] [DecidableEq A]
    (p : FiniteProbabilityWeights X) (C : X → A) (f : X → ℝ) (a : A) : ℝ :=
  p.mean (fun x => if C x = a then f x else 0)

theorem finiteCellMean_sum {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FiniteProbabilityWeights X) (C : X → A) (f : X → ℝ) :
    (∑ a, finiteCellMean p C f a) = p.mean f := by
  unfold finiteCellMean
  rw [← p.mean_sum]
  congr 1
  funext x
  simp

noncomputable def finiteCellWeights {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FiniteProbabilityWeights X) (C : X → A) : FiniteProbabilityWeights A where
  weight a := finiteCellMean p C (fun _ => 1) a
  nonneg a := p.mean_nonneg (fun x => by split_ifs <;> norm_num)
  total := by rw [finiteCellMean_sum, p.mean_const]

noncomputable def finiteCellResidueMean {X A R : Type*}
    [Fintype X] [DecidableEq A] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (C : X → A) (F : X → R) (e : X → ℝ) (a : A) (r : R) : ℝ :=
  p.mean (fun x => if C x = a ∧ F x = r then e x else 0)

theorem finite_cell_energy_aggregate {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FiniteProbabilityWeights X) (C : X → A) (e : X → ℝ) {E : ℝ}
    (he : ∀ a, finiteCellMean p C (fun x => e x ^ 2) a ≤ E * (finiteCellWeights p C).weight a) :
    p.mean (fun x => e x ^ 2) ≤ E := by
  rw [← finiteCellMean_sum p C]
  calc
    _ ≤ ∑ a, E * (finiteCellWeights p C).weight a := Finset.sum_le_sum (fun a _ => he a)
    _ = E := by rw [← Finset.mul_sum, (finiteCellWeights p C).total, mul_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem uniform_subtype_mean {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (f : Ω → ℝ) :
    (FiniteProbabilityWeights.uniform Ω).mean (fun z => if P z then f z else 0) =
      (Fintype.card {z // P z} : ℝ) / Fintype.card Ω * (𝔼 z : {z // P z}, f z.val) := by
  classical
  rw [FiniteProbabilityWeights.uniform_mean, Fintype.expect_eq_sum_div_card]
  have hsum : (∑ z, if P z then f z else 0) = ∑ z : {z // P z}, f z.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) f
  rw [hsum, ← Fintype.card_mul_expect (fun z : {z // P z} => f z.val)]
  ring

theorem uniform_observedProductDensity_conditional {Ω ι : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i))
    (hμ : ∀ i x, 0 < (μ i).weight x) (F : Ω → ∀ i, X i) (f : Ω → ℝ)
    (S : Finset ι) (x : ∀ i, X i) :
    productConditionalMean μ S (observedProductDensity μ (FiniteProbabilityWeights.uniform Ω) F f) x =
      ((Fintype.card {z // ∀ i ∈ S, F z i = x i} : ℝ) / Fintype.card Ω /
        productFiberMass (FiniteProbabilityWeights.pi μ).weight S x) *
      (𝔼 z : {z // ∀ i ∈ S, F z i = x i}, f z.val) := by
  classical
  rw [observedProductDensity_conditional μ hμ]
  have hf : (fun z => f z * productFiberIndicator S x (F z)) =
      (fun z => if ∀ i ∈ S, F z i = x i then f z else 0) := by
    funext z
    unfold productFiberIndicator
    split_ifs <;> simp
  rw [hf, uniform_subtype_mean]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteCellMean_uniform {X A : Type*} [Fintype X] [Nonempty X] [DecidableEq A]
    (C : X → A) (f : X → ℝ) (a : A) :
    finiteCellMean (FiniteProbabilityWeights.uniform X) C f a =
      (Fintype.card {x // C x = a} : ℝ) / Fintype.card X *
        (𝔼 x : {x // C x = a}, f x.val) :=
  uniform_subtype_mean (fun x => C x = a) f

theorem finiteCellWeights_uniform {X A : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    (C : X → A) (a : A) :
    (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a =
      (Fintype.card {x // C x = a} : ℝ) / Fintype.card X := by
  change finiteCellMean (FiniteProbabilityWeights.uniform X) C (fun _ => 1) a = _
  rw [finiteCellMean_uniform]
  by_cases h : Nonempty {x // C x = a}
  · let : Nonempty {x // C x = a} := h
    simp
  · let : IsEmpty {x // C x = a} := not_nonempty_iff.mp h
    simp

theorem finiteCellMean_uniform_weighted {X A : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    (C : X → A) (f : X → ℝ) (a : A) :
    finiteCellMean (FiniteProbabilityWeights.uniform X) C f a =
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a *
        (𝔼 x : {x // C x = a}, f x.val) := by
  rw [finiteCellWeights_uniform, finiteCellMean_uniform]

theorem finiteCellResidueMean_uniform {X A R : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A] [DecidableEq R]
    (C : X → A) (F : X → R) (e : X → ℝ) (a : A) (r : R) :
    finiteCellResidueMean (FiniteProbabilityWeights.uniform X) C F e a r =
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a *
        (𝔼 x : {x // C x = a}, if F x.val = r then e x.val else 0) := by
  have h : finiteCellResidueMean (FiniteProbabilityWeights.uniform X) C F e a r =
      finiteCellMean (FiniteProbabilityWeights.uniform X) C (fun x => if F x = r then e x else 0) a := by
    unfold finiteCellResidueMean finiteCellMean
    apply congrArg (FiniteProbabilityWeights.uniform X).mean
    funext x
    by_cases hc : C x = a <;> by_cases hf : F x = r <;> simp [hc, hf]
  rw [h, finiteCellMean_uniform_weighted]

theorem uniform_cell_residue_bound {X A R : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A] [DecidableEq R]
    (C : X → A) (F : X → R) (e : X → ℝ) (a : A) (r : R) {delta : ℝ}
    (he : |𝔼 x : {x // C x = a}, if F x.val = r then e x.val else 0| ≤ delta) :
    |finiteCellResidueMean (FiniteProbabilityWeights.uniform X) C F e a r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a * delta := by
  rw [finiteCellResidueMean_uniform, abs_mul,
    abs_of_nonneg ((finiteCellWeights (FiniteProbabilityWeights.uniform X) C).nonneg a)]
  exact mul_le_mul_of_nonneg_left he ((finiteCellWeights (FiniteProbabilityWeights.uniform X) C).nonneg a)

theorem uniform_cell_energy_aggregate {X A : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    (C : X → A) (e : X → ℝ) {E : ℝ}
    (he : ∀ a, (𝔼 x : {x // C x = a}, e x.val ^ 2) ≤ E) :
    (FiniteProbabilityWeights.uniform X).mean (fun x => e x ^ 2) ≤ E := by
  apply finite_cell_energy_aggregate (FiniteProbabilityWeights.uniform X) C e
  intro a
  rw [finiteCellMean_uniform_weighted]
  exact (mul_le_mul_of_nonneg_left (he a)
    ((finiteCellWeights (FiniteProbabilityWeights.uniform X) C).nonneg a)).trans_eq (mul_comm _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {X T A B : Type*} [Fintype X] [Fintype T] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
theorem finiteCellMean_product (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights T)
    (C : X → A) (E : T → B) (f : X → T → ℝ) (a : A) (b : B) :
    finiteCellMean (q.prod p) (fun tx => (C tx.2, E tx.1)) (fun tx => f tx.2 tx.1) (a,b) =
      finiteCellMean p C (fun x => finiteCellMean q E (f x) b) a := by
  unfold finiteCellMean
  rw [FiniteProbabilityWeights.mean_prod, FiniteProbabilityWeights.mean_comm]
  congr 1
  funext x
  by_cases hx : C x = a
  · simp only [hx, Prod.mk.injEq, true_and, ite_true]
  · have he (t : T) : (if (C x, E t) = (a,b) then f x t else 0) = 0 := by
      simp [hx]
    simp only [he, q.mean_const, ite_eq_right hx]

theorem finiteCellWeights_product (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights T)
    (C : X → A) (E : T → B) (a : A) (b : B) :
    (finiteCellWeights (q.prod p) (fun tx => (C tx.2, E tx.1))).weight (a,b) =
      (finiteCellWeights p C).weight a * (finiteCellWeights q E).weight b := by
  change finiteCellMean (q.prod p) _ (fun _ => 1) (a,b) = _
  rw [finiteCellMean_product p q C E (fun _ _ => 1)]
  change p.mean (fun x => if C x = a then (finiteCellWeights q E).weight b else 0) = _
  have he : (fun x => if C x = a then (finiteCellWeights q E).weight b else 0) =
      (fun x => (if C x = a then 1 else 0) * (finiteCellWeights q E).weight b) := by
    funext x
    split_ifs <;> simp
  rw [he, p.mean_mul_const]
  rfl

theorem finiteCellMean_product_uniform [Nonempty X] [Nonempty T]
    (C : X → A) (E : T → B) (f : X → T → ℝ) (a : A) (b : B) :
    finiteCellMean ((FiniteProbabilityWeights.uniform T).prod (FiniteProbabilityWeights.uniform X))
      (fun tx => (C tx.2, E tx.1)) (fun tx => f tx.2 tx.1) (a,b) =
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight a *
        (finiteCellWeights (FiniteProbabilityWeights.uniform T) E).weight b *
        (𝔼 x : {x // C x = a}, 𝔼 t : {t // E t = b}, f x.val t.val) := by
  rw [finiteCellMean_product]
  simp only [finiteCellMean_uniform_weighted]
  rw [← Finset.mul_expect]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CellResidueCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_fiber_mean_square {Ω R : Type*} [Fintype Ω] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (F : Ω → R) (e : Ω → ℝ) (r : R) :
    (p.mean (fun x => if F x = r then e x else 0)) ^ 2 ≤
      p.eventProbability (fun x => F x = r) *
        p.mean (fun x => if F x = r then e x ^ 2 else 0) := by
  have h := p.mean_mul_sq_le (fun x => if F x = r then (1 : ℝ) else 0)
    (fun x => if F x = r then e x else 0)
  have h1 : (fun x => (if F x = r then (1 : ℝ) else 0) *
      (if F x = r then e x else 0)) = (fun x => if F x = r then e x else 0) := by
    funext x; split_ifs <;> simp
  have h2 : (fun x => (if F x = r then (1 : ℝ) else 0) ^ 2) =
      (fun x => if F x = r then (1 : ℝ) else 0) := by
    funext x; split_ifs <;> norm_num
  have h3 : (fun x => (if F x = r then e x else 0) ^ 2) =
      (fun x => if F x = r then e x ^ 2 else 0) := by
    funext x; split_ifs <;> norm_num
  rw [h1, h2, h3] at h
  have hmass : p.mean (fun x => if F x = r then (1 : ℝ) else 0) =
      p.eventProbability (fun x => F x = r) := by
    unfold FiniteProbabilityWeights.eventProbability
    apply congrArg p.mean
    funext x
    split_ifs <;> rfl
  rw [hmass] at h
  exact h

theorem finite_fiber_energy_sum {Ω R : Type*} [Fintype Ω] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (F : Ω → R) (e : Ω → ℝ) :
    (∑ r, p.mean (fun x => if F x = r then e x ^ 2 else 0)) =
      p.mean (fun x => e x ^ 2) := by
  rw [← p.mean_sum]
  congr 1
  funext x
  simp

theorem finite_fiber_square_sum_le {Ω R : Type*}
    [Fintype Ω] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (F : Ω → R) (e : Ω → ℝ) {c : ℝ}
    (hmass : ∀ r, p.eventProbability (fun x => F x = r) ≤ c) :
    (∑ r, (p.mean (fun x => if F x = r then e x else 0)) ^ 2) ≤
      c * p.mean (fun x => e x ^ 2) := by
  calc
    _ ≤ ∑ r, c * p.mean (fun x => if F x = r then e x ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro r _
      apply (finite_fiber_mean_square p F e r).trans
      exact mul_le_mul_of_nonneg_right (hmass r)
        (p.mean_nonneg (fun x => by split_ifs; exact sq_nonneg _; exact le_rfl))
    _ = _ := by rw [← Finset.mul_sum, finite_fiber_energy_sum]

theorem finite_residue_energy_bound {Ω R : Type*}
    [Fintype Ω] [Fintype R] [Nonempty R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (F : Ω → R) (e : Ω → ℝ) {K : ℝ}
    (hmass : ∀ r, p.eventProbability (fun x => F x = r) ≤ K / Fintype.card R) :
    (Fintype.card R : ℝ) *
        (∑ r, (p.mean (fun x => if F x = r then |e x| else 0)) ^ 2) ≤
      K * p.mean (fun x => e x ^ 2) := by
  have hcard : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h := finite_fiber_square_sum_le p F (fun x => |e x|) hmass
  simp only [sq_abs] at h
  calc
    _ ≤ (Fintype.card R : ℝ) * ((K / Fintype.card R) * p.mean (fun x => e x ^ 2)) :=
      mul_le_mul_of_nonneg_left h hcard.le
    _ = _ := by field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_matching_residue_mean {X Y R : Type*}
    [Fintype X] [Fintype Y] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → R) (G : Y → R) (e : X → ℝ) (d : Y → ℝ) :
    p.mean (fun x => q.mean (fun y => if F x = G y then |e x| * |d y| else 0)) =
      ∑ r, p.mean (fun x => if F x = r then |e x| else 0) *
        q.mean (fun y => if G y = r then |d y| else 0) := by
  have hpoint (x : X) (y : Y) :
      (if F x = G y then |e x| * |d y| else 0) =
        ∑ r, (if F x = r then |e x| else 0) * (if G y = r then |d y| else 0) := by
    symm
    rw [Finset.sum_eq_single (F x)]
    · by_cases h : F x = G y <;> simp [h, eq_comm]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  simp_rw [hpoint, q.mean_sum, p.mean_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [q.mean_const_mul, p.mean_mul_const]

theorem finite_matching_residue_energy {X Y R : Type*}
    [Fintype X] [Fintype Y] [Fintype R] [Nonempty R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → R) (G : Y → R) (e : X → ℝ) (d : Y → ℝ) {K : ℝ}
    (hp : ∀ r, p.eventProbability (fun x => F x = r) ≤ K / Fintype.card R)
    (hq : ∀ r, q.eventProbability (fun y => G y = r) ≤ K / Fintype.card R) :
    (Fintype.card R : ℝ) *
        p.mean (fun x => q.mean (fun y => if F x = G y then |e x| * |d y| else 0)) ≤
      K / 2 * (p.mean (fun x => e x ^ 2) + q.mean (fun y => d y ^ 2)) := by
  rw [finite_matching_residue_mean]
  have he := finite_residue_energy_bound p F e hp
  have hd := finite_residue_energy_bound q G d hq
  have hs : 2 * (∑ r, p.mean (fun x => if F x = r then |e x| else 0) *
      q.mean (fun y => if G y = r then |d y| else 0)) ≤
      (∑ r, (p.mean (fun x => if F x = r then |e x| else 0)) ^ 2) +
      (∑ r, (q.mean (fun y => if G y = r then |d y| else 0)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    nlinarith [sq_nonneg (p.mean (fun x => if F x = r then |e x| else 0) -
      q.mean (fun y => if G y = r then |d y| else 0))]
  have hscaled := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  nlinarith only [hscaled, he, hd]

theorem finite_matching_kernel_error {X Y R : Type*}
    [Fintype X] [Fintype Y] [Fintype R] [Nonempty R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → R) (G : Y → R) (e : X → ℝ) (d : Y → ℝ) (k : X → Y → ℝ)
    {K epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hp : ∀ r, p.eventProbability (fun x => F x = r) ≤ K / Fintype.card R)
    (hq : ∀ r, q.eventProbability (fun y => G y = r) ≤ K / Fintype.card R)
    (hk : ∀ x y, F x = G y → |k x y| ≤ epsilon) :
    (Fintype.card R : ℝ) *
        |p.mean (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0))| ≤
      epsilon * (K / 2 * (p.mean (fun x => e x ^ 2) + q.mean (fun y => d y ^ 2))) := by
  have ha : |p.mean (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0))| ≤
      epsilon * p.mean (fun x => q.mean (fun y => if F x = G y then |e x| * |d y| else 0)) := by
    apply (p.abs_mean_le_mean_abs _).trans
    rw [← p.mean_const_mul]
    apply p.mean_mono
    intro x
    apply (q.abs_mean_le_mean_abs _).trans
    rw [← q.mean_const_mul]
    apply q.mean_mono
    intro y
    by_cases h : F x = G y
    · simp only [h, ite_true, abs_mul]
      calc
        _ = |k x y| * (|e x| * |d y|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hk x y h) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · simp [h]
  calc
    _ ≤ (Fintype.card R : ℝ) * (epsilon *
        p.mean (fun x => q.mean (fun y => if F x = G y then |e x| * |d y| else 0))) :=
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ = epsilon * ((Fintype.card R : ℝ) *
        p.mean (fun x => q.mean (fun y => if F x = G y then |e x| * |d y| else 0))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_matching_residue_energy p q F G e d hp hq) hepsilon

theorem finite_matching_kernel_approximation {X Y R : Type*}
    [Fintype X] [Fintype Y] [Fintype R] [Nonempty R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → R) (G : Y → R) (e : X → ℝ) (d : Y → ℝ) (k l : X → Y → ℝ)
    {K epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hp : ∀ r, p.eventProbability (fun x => F x = r) ≤ K / Fintype.card R)
    (hq : ∀ r, q.eventProbability (fun y => G y = r) ≤ K / Fintype.card R)
    (hk : ∀ x y, F x = G y → |k x y - l x y| ≤ epsilon) :
    |(Fintype.card R : ℝ) *
        p.mean (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0)) -
      (Fintype.card R : ℝ) *
        p.mean (fun x => q.mean (fun y => if F x = G y then l x y * e x * d y else 0))| ≤
      epsilon * (K / 2 * (p.mean (fun x => e x ^ 2) + q.mean (fun y => d y ^ 2))) := by
  have hid : p.mean (fun x => q.mean (fun y =>
      if F x = G y then (k x y - l x y) * e x * d y else 0)) =
      p.mean (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0)) -
      p.mean (fun x => q.mean (fun y => if F x = G y then l x y * e x * d y else 0)) := by
    rw [← p.mean_sub]
    apply congrArg p.mean
    funext x
    rw [← q.mean_sub]
    apply congrArg q.mean
    funext y
    split_ifs <;> ring
  rw [← mul_sub, ← hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact finite_matching_kernel_error p q F G e d (fun x y => k x y - l x y) hepsilon hp hq hk

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_cell_residue_kernel_expand {X Y A B R : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (C : X → A) (D : Y → B) (F : X → R) (G : Y → R)
    (e : X → ℝ) (d : Y → ℝ) (k : A → B → R → ℝ) :
    p.mean (fun x => q.mean (fun y => if F x = G y then k (C x) (D y) (F x) * e x * d y else 0)) =
      ∑ r, ∑ a, ∑ b, k a b r * finiteCellResidueMean p C F e a r * finiteCellResidueMean q D G d b r := by
  have hpoint (x : X) (y : Y) :
      (if F x = G y then k (C x) (D y) (F x) * e x * d y else 0) =
      ∑ r, ∑ a, ∑ b, k a b r * (if C x = a ∧ F x = r then e x else 0) *
        (if D y = b ∧ G y = r then d y else 0) := by
    symm
    rw [Finset.sum_eq_single (F x)]
    · rw [Finset.sum_eq_single (C x)]
      · rw [Finset.sum_eq_single (D y)]
        · by_cases h : F x = G y <;> simp [h, eq_comm]
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  simp_rw [hpoint, q.mean_sum, p.mean_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [finiteCellResidueMean, q.mean_const_mul, p.mean_mul_const, p.mean_const_mul]

theorem weighted_cell_residue_cancellation {A B R : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    (p : FiniteProbabilityWeights A) (q : FiniteProbabilityWeights B)
    (e : A → R → ℝ) (d : B → R → ℝ) (k : A → B → R → ℝ)
    {delta gamma L : ℝ} (hdelta : 0 ≤ delta) (hL : 0 ≤ L)
    (he : ∀ a r, |e a r| ≤ p.weight a * delta / Fintype.card R)
    (hd : ∀ b r, |d b r| ≤ q.weight b * gamma / Fintype.card R)
    (hk : ∀ a b r, |k a b r| ≤ L) :
    |(Fintype.card R : ℝ) * ∑ r, ∑ a, ∑ b, k a b r * e a r * d b r| ≤ L * delta * gamma := by
  let N : ℝ := Fintype.card R
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos
  have hterm (a : A) (b : B) (r : R) :
      |k a b r * e a r * d b r| ≤ (L * delta * gamma / N ^ 2) * (p.weight a * q.weight b) := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (mul_le_mul (hk a b r) (he a r) (abs_nonneg _) hL)
      (hd b r) (abs_nonneg _) (mul_nonneg hL (div_nonneg (mul_nonneg (p.nonneg a) hdelta) hN.le))
    apply h.trans_eq
    dsimp only [N]
    ring
  have hs : |∑ r, ∑ a, ∑ b, k a b r * e a r * d b r| ≤
      ∑ _r : R, ∑ a, ∑ b, (L * delta * gamma / N ^ 2) * (p.weight a * q.weight b) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro r _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun b _ => hterm a b r)
  have hsum : (∑ _r : R, ∑ a, ∑ b, (L * delta * gamma / N ^ 2) * (p.weight a * q.weight b)) =
      N * (L * delta * gamma / N ^ 2) := by
    simp only [← mul_assoc, ← Finset.mul_sum, q.total, p.total, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  change |N * _| ≤ _
  rw [abs_mul, abs_of_pos hN]
  calc
    _ ≤ N * (N * (L * delta * gamma / N ^ 2)) :=
      mul_le_mul_of_nonneg_left (hs.trans_eq hsum) hN.le
    _ = _ := by field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_cell_kernel_cancellation {X Y A B R : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (C : X → A) (D : Y → B) (F : X → R) (G : Y → R)
    (e : X → ℝ) (d : Y → ℝ) (k : A → B → R → ℝ)
    {delta gamma L : ℝ} (hdelta : 0 ≤ delta) (hL : 0 ≤ L)
    (he : ∀ a r, |finiteCellResidueMean p C F e a r| ≤
      (finiteCellWeights p C).weight a * delta / Fintype.card R)
    (hd : ∀ b r, |finiteCellResidueMean q D G d b r| ≤
      (finiteCellWeights q D).weight b * gamma / Fintype.card R)
    (hk : ∀ a b r, |k a b r| ≤ L) :
    |(Fintype.card R : ℝ) * p.mean
      (fun x => q.mean (fun y => if F x = G y then k (C x) (D y) (F x) * e x * d y else 0))| ≤
      L * delta * gamma := by
  rw [finite_cell_residue_kernel_expand]
  exact weighted_cell_residue_cancellation (finiteCellWeights p C) (finiteCellWeights q D)
    (finiteCellResidueMean p C F e) (finiteCellResidueMean q D G d) k hdelta hL he hd hk

theorem finite_cell_kernel_correlation {X Y A B R : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (C : X → A) (D : Y → B) (F : X → R) (G : Y → R)
    (e : X → ℝ) (d : Y → ℝ) (k : X → Y → ℝ) (cell : A → B → R → ℝ)
    {delta gamma L K zeta : ℝ} (hdelta : 0 ≤ delta) (hL : 0 ≤ L) (hzeta : 0 ≤ zeta)
    (hp : ∀ r, p.eventProbability (fun x => F x = r) ≤ K / Fintype.card R)
    (hq : ∀ r, q.eventProbability (fun y => G y = r) ≤ K / Fintype.card R)
    (he : ∀ a r, |finiteCellResidueMean p C F e a r| ≤
      (finiteCellWeights p C).weight a * delta / Fintype.card R)
    (hd : ∀ b r, |finiteCellResidueMean q D G d b r| ≤
      (finiteCellWeights q D).weight b * gamma / Fintype.card R)
    (hcell : ∀ a b r, |cell a b r| ≤ L)
    (hgrid : ∀ x y, F x = G y → |k x y - cell (C x) (D y) (F x)| ≤ zeta) :
    |(Fintype.card R : ℝ) * p.mean
      (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0))| ≤
      L * delta * gamma + zeta * (K / 2 * (p.mean (fun x => e x ^ 2) + q.mean (fun y => d y ^ 2))) := by
  have herror := finite_matching_kernel_approximation p q F G e d k
    (fun x y => cell (C x) (D y) (F x)) hzeta hp hq hgrid
  have hmain := finite_cell_kernel_cancellation p q C D F G e d cell hdelta hL he hd hcell
  have htriangle := abs_add_le
    ((Fintype.card R : ℝ) * p.mean
      (fun x => q.mean (fun y => if F x = G y then k x y * e x * d y else 0)) -
      (Fintype.card R : ℝ) * p.mean
      (fun x => q.mean (fun y => if F x = G y then cell (C x) (D y) (F x) * e x * d y else 0)))
    ((Fintype.card R : ℝ) * p.mean
      (fun x => q.mean (fun y => if F x = G y then cell (C x) (D y) (F x) * e x * d y else 0)))
  rw [sub_add_cancel] at htriangle
  exact (htriangle.trans (add_le_add herror hmain)).trans_eq (add_comm _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueL1Surrogate
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped Classical BigOperators NNReal

theorem selectedResidueDensityMass_l1_surrogate
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K I : Type*} [Fintype K] [Fintype I]
    (stride : I → ℕ) (cells : Finset (ColumnResiduePattern K I stride))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (s : (K × I → ℤ) → X) (f ideal g : X → ℂ)
    (hf : Measurable f) (hi : Measurable ideal) (hg : Measurable g)
    {Cf Cg : ℝ} (hfb : ∀ x, ‖f x‖ ≤ Cf) (hgb : ∀ x, ‖g x‖ ≤ Cg)
    {E δ ε : ℝ} (happrox : ∀ x, ‖ideal x - g x‖ ≤ δ)
    (hmass : (∫ x, ‖f x - ideal x‖ ∂μ) ≤ E)
    (hsample : selectedResidueDensityMass stride cells V
      (fun z => ‖f (s z) - g (s z)‖) ≤ (∫ x, ‖f x - g x‖ ∂μ) + ε) :
    selectedResidueDensityMass stride cells V
      (fun z => ‖f (s z) - ideal (s z)‖) ≤ E + 2 * δ + ε := by
  let ν := (selectedResidueSmoothPMF stride cells V hV hZ).toMeasure
  have hib (x) : ‖ideal x‖ ≤ δ + Cg := by
    calc
      _ ≤ ‖ideal x - g x‖ + ‖g x‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (happrox x) (hgb x)
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable Cf (Filter.Eventually.of_forall hfb)
  have hii : Integrable ideal μ := Integrable.of_bound hi.aestronglyMeasurable (δ + Cg) (Filter.Eventually.of_forall hib)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable Cg (Filter.Eventually.of_forall hgb)
  have hfs : Integrable (fun z => f (s z)) ν := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable Cf (Filter.Eventually.of_forall (fun z => hfb _))
  have his : Integrable (fun z => ideal (s z)) ν := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable (δ + Cg) (Filter.Eventually.of_forall (fun z => hib _))
  have hgs : Integrable (fun z => g (s z)) ν := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable Cg (Filter.Eventually.of_forall (fun z => hgb _))
  have hs' : (∫ z, ‖f (s z) - g (s z)‖ ∂ν) ≤ (∫ x, ‖f x - g x‖ ∂μ) + ε := by
    exact (selectedResidueDensityMass_integral stride cells V hV hZ _ (hfs.sub hgs).norm).symm.trans_le hsample
  exact (selectedResidueDensityMass_integral stride cells V hV hZ _ (hfs.sub his).norm).trans_le
    (l1_sampling_via_uniform_surrogate μ ν s f ideal g hfi hii hgi hfs his hgs happrox hmass hs')

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnconditionedSmoothSlopeCap
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem selectedResidueSmoothWeight_one {K I : Type*} [Fintype K] [Fintype I]
    (W : K × I → ℝ) (z : K × I → ℤ) :
    selectedResidueSmoothWeight (fun _ => 1) {0} W z =
      rectangularWeight (smoothProductProfile (K × I)) 0 W z := by
  have hp : columnResiduePattern (fun _ : I => 1) z = 0 := Subsingleton.elim _ _
  simp only [selectedResidueSmoothWeight, hp, Finset.mem_singleton, ite_true,
    rectangularWeight, rectangularLatticePoint_zero_origin]

theorem selectedResidueSmoothMass_one {K I : Type*} [Fintype K] [Fintype I]
    (W : K × I → ℝ) :
    (∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} W z) =
      shiftedSmoothProductMass 0 W := by
  simp only [selectedResidueSmoothWeight_one, shiftedSmoothProductMass]

theorem selectedResidueSmoothPMF_one {K I : Type*} [Fintype K] [Fintype I]
    (W : K × I → ℝ) (hW : ∀ t, 0 < W t)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} W z) :
    selectedResidueSmoothPMF (fun _ => 1) {0} W hW hZ =
      shiftedSmoothProductPMF 0 W hW ((selectedResidueSmoothMass_one W) ▸ hZ) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [selectedResidueSmoothPMF_toReal, shiftedSmoothProductPMF_toReal,
    selectedResidueSmoothWeight_one, selectedResidueSmoothMass_one]

theorem independentProductPMF_slopes {K I X : Type*} [Fintype K] [Fintype I]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Option K × I → PMF X) :
    (independentProductPMF p).map (fun z => fun t : K × I => z (some t.1,t.2)) =
      independentProductPMF (fun t : K × I => p (some t.1,t.2)) := by
  rw [independentProductPMF_base_split, PMF.map_bind]
  simp only [PMF.map_comp]
  have hconst (tail : K × I → X) :
      (independentProductPMF (fun i => p (none,i))).map
        ((fun z => fun t : K × I => z (some t.1,t.2)) ∘ baseArrayJoin tail) =
      PMF.pure tail := by
    have he : ((fun z => fun t : K × I => z (some t.1,t.2)) ∘ baseArrayJoin tail) =
        Function.const (I → X) tail := by
      funext z t
      rcases t with ⟨k,i⟩
      rfl
    rw [he, PMF.map_const]
  simp only [hconst, PMF.bind_pure]

theorem shiftedSmoothProductPMF_slopes_cap {K I : Type*} [Fintype K] [Fintype I]
    (a W : Option K × I → ℝ) (hW : ∀ t, 0 < W t)
    (hZ : 0 < shiftedSmoothProductMass a W)
    (hlarge : ∀ t : K × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ W (some t.1,t.2))
    (y : K × I → ℤ) :
    (((shiftedSmoothProductPMF a W hW hZ).map
      (fun z => fun t : K × I => z (some t.1,t.2))) y).toReal ≤
      ∏ t : K × I, 2 / W (some t.1,t.2) := by
  rw [shiftedSmoothProductPMF_eq_independent, independentProductPMF_slopes,
    independentProductPMF_toReal]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    (fun t _ => shiftedSmoothCoefficientPMF_le (a (some t.1,t.2)) (hlarge t) (y t))

theorem selectedResidueFiniteLaw_one_slopes_cap {K I : Type*} [Fintype K] [Fintype I]
    (W : Option K × I → ℝ) (hW : ∀ t, 0 < W t)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => 1) {0} W z)
    (hlarge : ∀ t : K × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ W (some t.1,t.2))
    (y : K → I → ℤ) :
    (selectedResidueFiniteLaw (fun _ => 1) {0} W hW hZ).mean
      (fun z => if (fun k i => z.val (some k,i)) = y then 1 else 0) ≤
      ∏ t : K × I, 2 / W (some t.1,t.2) := by
  have he (z : Option K × I → ℤ) :
      ((fun k i => z (some k,i)) = y) ↔
      ((fun t : K × I => z (some t.1,t.2)) = fun t => y t.1 t.2) := by
    simp only [funext_iff, Prod.forall]
  simp_rw [he]
  rw [selectedResidueFiniteLaw_mean (fun _ => 1) {0} W hW hZ
    (fun z => if (fun t : K × I => z (some t.1,t.2)) = (fun t => y t.1 t.2) then 1 else 0),
    ← pmf_map_toReal_indicator, selectedResidueSmoothPMF_one]
  exact shiftedSmoothProductPMF_slopes_cap 0 W hW _ hlarge (fun t => y t.1 t.2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerBoxUniformWeightVolume
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem integerBox_volume_pos (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) :
    0 < ∏ i, ((hi i - lo i : ℤ) : ℝ) := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast sub_pos.mpr (hlen i)

theorem integerBoxUniformWeights_weight_eq_inv_volume
    [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i)
    (y : ∀ i, Finset.Ico (lo i) (hi i)) :
    (integerBoxUniformWeights lo hi hlen).weight y =
      (∏ i, ((hi i - lo i : ℤ) : ℝ))⁻¹ := by
  change (∏ i, (Fintype.card (Finset.Ico (lo i) (hi i)) : ℝ)⁻¹) = _
  rw [Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe, Int.card_Ico]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hlen i).le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueScalarReindex
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {K I K' I' : Type*} [Fintype K] [Fintype I] [Fintype K'] [Fintype I']

theorem selectedResidueSmoothWeight_one_reindex
    (e : (K × I) ≃ (K' × I')) (W : K × I → ℝ) (W' : K' × I' → ℝ)
    (hW : ∀ i, W' (e i) = W i) (z : K × I → ℤ) :
    selectedResidueSmoothWeight (fun _ : I' => 1) {0} W' (z ∘ e.symm) =
      selectedResidueSmoothWeight (fun _ : I => 1) {0} W z := by
  simp only [selectedResidueSmoothWeight_one, rectangularWeight,
    rectangularLatticePoint_zero_origin, smoothProductProfile]
  symm
  apply Fintype.prod_equiv e
  intro i
  simp only [Function.comp_apply, e.symm_apply_apply, hW]

theorem selectedResidueSmoothMass_one_reindex
    (e : (K × I) ≃ (K' × I')) (W : K × I → ℝ) (W' : K' × I' → ℝ)
    (hW : ∀ i, W' (e i) = W i) :
    (∑' z, selectedResidueSmoothWeight (fun _ : I' => 1) {0} W' z) =
      ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} W z := by
  let E : (K × I → ℤ) ≃ (K' × I' → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  calc
    _ = ∑' z, selectedResidueSmoothWeight (fun _ : I' => 1) {0} W' (E z) :=
      (E.tsum_eq _).symm
    _ = _ := tsum_congr (fun z => selectedResidueSmoothWeight_one_reindex e W W' hW z)

end Erdos3

end

end OAI
end

