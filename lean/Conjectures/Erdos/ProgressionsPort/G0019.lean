import Conjectures.Erdos.ProgressionsPort.G0015

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.BoxDifferenceHom
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_prod_split {X Y M : Type*} [Fintype X] [Fintype Y]
    [AddCommMonoid M] [Module ℚ≥0 M] (F : X × Y → M) :
    (𝔼 p, F p) = 𝔼 x, 𝔼 y, F (x,y) := by
  simpa using (Finset.expect_product' (Finset.univ : Finset X)
    (Finset.univ : Finset Y) (fun x y => F (x,y)))

theorem expect_empty_tuple {X : Fin 0 → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = F (fun i => Fin.elim0 i) := by
  calc
    (𝔼 x, F x) = 𝔼 _x : ∀ i, X i, F (fun i => Fin.elim0 i) := by
      apply Finset.expect_congr rfl
      intro x _
      congr 1
      exact Subsingleton.elim _ _
    _ = _ := Fintype.expect_const _

theorem expect_two_dependent_fin_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → (∀ i, X i) → M) :
    (𝔼 x, 𝔼 y, F x y) =
      𝔼 a : X 0, 𝔼 b : X 0, 𝔼 u : ∀ i : Fin n, X i.succ,
        𝔼 v : ∀ i : Fin n, X i.succ, F (Fin.cons a u) (Fin.cons b v) := by
  rw [expect_dependent_fin_cons]
  apply Finset.expect_congr rfl
  intro a _
  simp_rw [expect_dependent_fin_cons]
  exact Finset.expect_comm _ _ _

theorem expect_pow_two_pow_le {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x)^(2^n) ≤ 𝔼 x, (f x)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    calc
      ((𝔼 x, f x)^(2^n))^2 ≤ (𝔼 x, (f x)^(2^n))^2 :=
        pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg (fun x _ => hf x)) _) ih 2
      _ ≤ 𝔼 x, ((f x)^(2^n))^2 := expect_square_le _

theorem expect_double_pow_two_pow_le {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (n : ℕ) (f : X → Y → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    (𝔼 x, 𝔼 y, f x y)^(2^n) ≤ 𝔼 x, 𝔼 y, (f x y)^(2^n) := by
  apply (expect_pow_two_pow_le n (fun x => 𝔼 y, f x y)
    (fun x => Finset.expect_nonneg (fun y _ => hf x y))).trans
  exact Finset.expect_le_expect (fun x _ => expect_pow_two_pow_le n (f x) (hf x))

theorem norm_mean_first_difference {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y] (F : X → Y → ℂ) :
    ‖𝔼 x, 𝔼 y, F x y‖^2 ≤ 𝔼 x, 𝔼 x', ‖𝔼 y, F x y * star (F x' y)‖ := by
  have h := finite_family_cauchy_schwarz (fun _ : Y => (1 : ℂ)) F
    (show ∀ _ : Y, ‖(1 : ℂ)‖ ≤ (1 : ℝ) by intro; norm_num)
  simpa only [one_mul, one_pow, Finset.expect_comm (Finset.univ : Finset Y)
    (Finset.univ : Finset X)] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteBoxCorrelation {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → ℂ) : ℂ :=
  𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y',
    F x y * star (F x' y) * star (F x y') * F x' y'

theorem finiteBoxCorrelation_re_eq_mean_square {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → ℂ) :
    (finiteBoxCorrelation F).re = 𝔼 x, 𝔼 x', ‖𝔼 y, F x y * star (F x' y)‖ ^ 2 := by
  unfold finiteBoxCorrelation
  simp_rw [square_norm_mean_eq_cross_re, ← expect_re]
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro x' _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro y' _
  simp only [star_mul, star_star]
  ring

theorem finiteBoxCorrelation_re_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → ℂ) : 0 ≤ (finiteBoxCorrelation F).re := by
  rw [finiteBoxCorrelation_re_eq_mean_square]
  exact Finset.expect_nonneg (fun _ _ => Finset.expect_nonneg (fun _ _ => sq_nonneg _))

theorem norm_weighted_expect_sq_le {X : Type*} [Fintype X] [Nonempty X]
    (a f : X → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    ‖𝔼 x, a x * f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  have hcs := norm_expect_mul_star_sq_le a (fun x => star (f x))
  simp only [star_star, norm_star] at hcs
  have ha2 : (𝔼 x, ‖a x‖ ^ 2) ≤ 1 := by
    exact (Finset.expect_le_expect (fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ha x) 2)).trans_eq (by simp)
  exact hcs.trans ((mul_le_mul_of_nonneg_right ha2
    (Finset.expect_nonneg (fun _ _ => sq_nonneg _))).trans_eq (one_mul _))

theorem norm_weighted_pair_mean_pow_four_le_box {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, F x y * a x * b y‖ ^ 4 ≤ (finiteBoxCorrelation F).re := by
  let m : ℂ := 𝔼 x, 𝔼 x', a x * star (a x') * (𝔼 y, F x y * star (F x' y))
  have hleft : (𝔼 y, b y * (𝔼 x, F x y * a x)) = 𝔼 x, 𝔼 y, F x y * a x * b y := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    ring
  have hright : (𝔼 x, 𝔼 x', 𝔼 y, (F x y * a x) * star (F x' y * a x')) = m := by
    dsimp [m]
    simp_rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro x' _
    apply Finset.expect_congr rfl
    intro y _
    rw [map_mul]
    ring
  have hfirst : ‖𝔼 x, 𝔼 y, F x y * a x * b y‖ ^ 2 ≤ m.re := by
    simpa only [hleft, hright, one_pow, one_mul] using
      finite_family_cauchy_schwarz_re b (fun x y => F x y * a x) hb
  have hsecond : ‖m‖ ^ 2 ≤ 𝔼 x, 𝔼 x', ‖𝔼 y, F x y * star (F x' y)‖ ^ 2 := by
    have hh := norm_weighted_expect_sq_le
      (fun u : X × X => a u.1 * star (a u.2))
      (fun u : X × X => 𝔼 y, F u.1 y * star (F u.2 y)) (fun u => by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (ha _))
    simpa only [← Finset.univ_product_univ, Finset.expect_product, m] using hh
  have hm : 0 ≤ m.re := (sq_nonneg _).trans hfirst
  calc
    _ = (‖𝔼 x, 𝔼 y, F x y * a x * b y‖ ^ 2) ^ 2 := by ring
    _ ≤ m.re ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ hm (Complex.re_le_norm m) 2
    _ ≤ _ := hsecond.trans_eq (finiteBoxCorrelation_re_eq_mean_square F).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def iteratedBoxDifference {Z : Type*} :
    (n : ℕ) → {X : Fin n → Type*} → ((∀ i, X i) → Z → ℂ) →
      (∀ i, X i) → (∀ i, X i) → Z → ℂ
  | 0, _, F, _, _, z => F (fun i => Fin.elim0 i) z
  | n+1, _, F, u, v, z => iteratedBoxDifference n
      (fun x z => F (Fin.cons (u 0) x) z * star (F (Fin.cons (v 0) x) z))
      (Fin.tail u) (Fin.tail v) z

theorem iterated_box_cauchy_schwarz (n : ℕ) {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {Z : Type*} [Fintype Z] [Nonempty Z] (F : (∀ i, X i) → Z → ℂ) :
    ‖𝔼 x, 𝔼 z, F x z‖^(2^n) ≤
      𝔼 u, 𝔼 v, ‖𝔼 z, iteratedBoxDifference n F u v z‖ := by
  induction n with
  | zero => simp only [pow_zero, pow_one, expect_empty_tuple, iteratedBoxDifference, le_refl]
  | succ n ih =>
    let G := fun a b (x : ∀ i : Fin n, X i.succ) z =>
      F (Fin.cons a x) z * star (F (Fin.cons b x) z)
    have hcs : ‖𝔼 x, 𝔼 z, F x z‖^2 ≤
        𝔼 a : X 0, 𝔼 b : X 0, ‖𝔼 x : ∀ i : Fin n, X i.succ, 𝔼 z, G a b x z‖ := by
      rw [expect_dependent_fin_cons]
      have h := norm_mean_first_difference
        (fun (a : X 0) (p : (∀ i : Fin n, X i.succ) × Z) => F (Fin.cons a p.1) p.2)
      simpa only [expect_prod_split] using h
    calc
      _ = (‖𝔼 x, 𝔼 z, F x z‖^2)^(2^n) := by rw [← pow_mul, pow_succ]; congr 1; omega
      _ ≤ (𝔼 a : X 0, 𝔼 b : X 0,
          ‖𝔼 x : ∀ i : Fin n, X i.succ, 𝔼 z, G a b x z‖)^(2^n) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ 𝔼 a : X 0, 𝔼 b : X 0,
          ‖𝔼 x : ∀ i : Fin n, X i.succ, 𝔼 z, G a b x z‖^(2^n) :=
        expect_double_pow_two_pow_le n _ (fun _ _ => norm_nonneg _)
      _ ≤ 𝔼 a : X 0, 𝔼 b : X 0, 𝔼 u : ∀ i : Fin n, X i.succ,
          𝔼 v : ∀ i : Fin n, X i.succ, ‖𝔼 z, iteratedBoxDifference n (G a b) u v z‖ := by
        apply Finset.expect_le_expect
        intro a _
        apply Finset.expect_le_expect
        intro b _
        exact ih (G a b)
      _ = _ := by
        rw [expect_two_dependent_fin_cons]
        rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def boxSlice {X : Type*} (a z : Fin 2 → X) : Fin 4 → X := ![z 0, a 0, z 1, a 1]

def boxSliceEquiv (X : Type*) : ((Fin 2 → X) × (Fin 2 → X)) ≃ (Fin 4 → X) where
  toFun p := boxSlice p.1 p.2
  invFun x := (![x 1, x 3], ![x 0, x 2])
  left_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

theorem expect_boxSlice {X M : Type*} [Fintype X] [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (Fin 4 → X) → M) :
    (𝔼 x, F x) = 𝔼 a : Fin 2 → X, 𝔼 z : Fin 2 → X, F (boxSlice a z) := by
  calc
    _ = 𝔼 p : (Fin 2 → X) × (Fin 2 → X), F (boxSlice p.1 p.2) :=
      (Fintype.expect_equiv (boxSliceEquiv X) _ F (fun _ => rfl)).symm
    _ = _ := by
      simpa using (Finset.expect_product' Finset.univ Finset.univ
        (fun a z => F (boxSlice a z)))

noncomputable def boxKernel {X : Type*} (K : X → X → ℂ) (x : Fin 4 → X) : ℂ :=
  K (x 0) (x 2) * star (K (x 1) (x 2)) * star (K (x 0) (x 3)) * K (x 1) (x 3)

noncomputable def boxAnchorFactor {X : Type*} (K : X → X → ℂ)
    (a z : Fin 2 → X) : ℂ :=
  star (K (a 0) (z 1)) * star (K (z 0) (a 1)) * K (a 0) (a 1)

theorem boxKernel_slice {X : Type*} (K : X → X → ℂ) (a z : Fin 2 → X) :
    boxKernel K (boxSlice a z) = K (z 0) (z 1) * boxAnchorFactor K a z := by
  simp [boxKernel, boxSlice, boxAnchorFactor, mul_assoc]

theorem boxKernel_mean {X : Type*} [Fintype X] (K : X → X → ℂ) :
    (𝔼 x : Fin 4 → X, boxKernel K x) = finiteBoxCorrelation K := by
  simp_rw [expect_fin_cons]
  unfold finiteBoxCorrelation
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro b _
  change (𝔼 _ : Fin 0 → X, K x y * star (K a y) * star (K x b) * K a b) = _
  rw [Fintype.expect_const]

theorem boxAnchorFactor_norm_le_one {X : Type*} (K : X → X → ℂ)
    (hK : ∀ x y, ‖K x y‖ ≤ 1) (a z : Fin 2 → X) : ‖boxAnchorFactor K a z‖ ≤ 1 := by
  simp only [boxAnchorFactor, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hK _ _)).trans (hK _ _))).trans (hK _ _)

theorem boxAnchorFactor_mean_square {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → ℂ) (hK : ∀ x y, ‖K x y‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbias : δ ≤ (finiteBoxCorrelation K).re) :
    δ ^ 2 ≤ 𝔼 a : Fin 2 → X, 𝔼 z : Fin 2 → X, ‖boxAnchorFactor K a z‖ ^ 2 := by
  calc
    _ ≤ ‖finiteBoxCorrelation K‖ ^ 2 :=
      pow_le_pow_left₀ hδ (hbias.trans (Complex.re_le_norm _)) 2
    _ ≤ 𝔼 x : Fin 4 → X, ‖boxKernel K x‖ ^ 2 := by
      rw [← boxKernel_mean]
      exact norm_expect_sq_le_expect_norm_sq _
    _ = 𝔼 a : Fin 2 → X, 𝔼 z : Fin 2 → X, ‖boxKernel K (boxSlice a z)‖ ^ 2 :=
      expect_boxSlice _
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro a _
      apply Finset.expect_le_expect
      intro z _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [boxKernel_slice, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hK _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteTripleBoxCorrelation {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (F : X → Y → Z → ℂ) : ℂ :=
  𝔼 x, 𝔼 x', finiteBoxCorrelation (fun y z => F x y z * star (F x' y z))

theorem finiteTripleBoxCorrelation_re_nonneg {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (F : X → Y → Z → ℂ) :
    0 ≤ (finiteTripleBoxCorrelation F).re := by
  simp only [finiteTripleBoxCorrelation, expect_re]
  exact Finset.expect_nonneg (fun _ _ => Finset.expect_nonneg (fun _ _ =>
    finiteBoxCorrelation_re_nonneg _))

theorem norm_pairwise_weighted_mean_pow_eight_le_box {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (F : X → Y → Z → ℂ) (A : X → Y → ℂ) (B : Y → Z → ℂ) (D : X → Z → ℂ)
    (hA : ∀ x y, ‖A x y‖ ≤ 1) (hB : ∀ y z, ‖B y z‖ ≤ 1)
    (hD : ∀ x z, ‖D x z‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, 𝔼 z, F x y z * A x y * B y z * D x z‖ ^ 8 ≤
      (finiteTripleBoxCorrelation F).re := by
  let v (x : X) (u : Y × Z) := F x u.1 u.2 * A x u.1 * D x u.2
  let G (x x' : X) (y : Y) (z : Z) := F x y z * star (F x' y z)
  let A₂ (x x' : X) (y : Y) := A x y * star (A x' y)
  let D₂ (x x' : X) (z : Z) := D x z * star (D x' z)
  let M (x x' : X) := 𝔼 y, 𝔼 z, G x x' y z * A₂ x x' y * D₂ x x' z
  let m : ℂ := 𝔼 x, 𝔼 x', M x x'
  have hleft : (𝔼 u : Y × Z, B u.1 u.2 * (𝔼 x, v x u)) =
      𝔼 x, 𝔼 y, 𝔼 z, F x y z * A x y * B y z * D x z := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    apply Finset.expect_congr rfl
    intro z _
    dsimp only [v]
    ring
  have hright : (𝔼 x, 𝔼 x', 𝔼 u : Y × Z, v x u * star (v x' u)) = m := by
    dsimp only [m, M]
    simp_rw [expect_prod_split]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro x' _
    apply Finset.expect_congr rfl
    intro y _
    apply Finset.expect_congr rfl
    intro z _
    simp only [v, G, A₂, D₂, star_mul]
    ring
  have hfirst : ‖𝔼 x, 𝔼 y, 𝔼 z, F x y z * A x y * B y z * D x z‖ ^ 2 ≤ m.re := by
    simpa only [hleft, hright, one_pow, one_mul] using
      finite_family_cauchy_schwarz_re (fun u : Y × Z => B u.1 u.2) v (fun u => hB u.1 u.2)
  have hnorm : ‖m‖ ≤ 𝔼 x, 𝔼 x', ‖M x x'‖ := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact Finset.expect_le_expect (fun x _ => RCLike.norm_expect_le (K := ℂ))
  have hpower : ‖m‖ ^ 4 ≤ 𝔼 x, 𝔼 x', ‖M x x'‖ ^ 4 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 4).trans
      (expect_double_pow_two_pow_le 2 (fun x x' => ‖M x x'‖) (fun _ _ => norm_nonneg _))
  have hpair (x x' : X) : ‖M x x'‖ ^ 4 ≤ (finiteBoxCorrelation (G x x')).re := by
    exact norm_weighted_pair_mean_pow_four_le_box (G x x') (A₂ x x') (D₂ x x')
      (fun y => by
        simp only [A₂, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hA x y)).trans (hA x' y))
      (fun z => by
        simp only [D₂, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hD x z)).trans (hD x' z))
  calc
    _ = (‖𝔼 x, 𝔼 y, 𝔼 z, F x y z * A x y * B y z * D x z‖ ^ 2) ^ 4 := by ring
    _ ≤ ‖m‖ ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (hfirst.trans (Complex.re_le_norm m)) 4
    _ ≤ 𝔼 x, 𝔼 x', ‖M x x'‖ ^ 4 := hpower
    _ ≤ _ := by
      simp only [finiteTripleBoxCorrelation, expect_re]
      exact Finset.expect_le_expect (fun x _ => Finset.expect_le_expect (fun x' _ => hpair x x'))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def additiveBoxDifference {Z R : Type*} [AddGroup R] :
    (n : ℕ) → {X : Fin n → Type*} → ((∀ i, X i) → Z → R) →
      (∀ i, X i) → (∀ i, X i) → Z → R
  | 0, _, F, _, _, z => F (fun i => Fin.elim0 i) z
  | n+1, _, F, u, v, z => additiveBoxDifference n
      (fun x z => F (Fin.cons (u 0) x) z - F (Fin.cons (v 0) x) z)
      (Fin.tail u) (Fin.tail v) z

theorem additiveBoxDifference_sum {Z R J : Type*} [AddCommGroup R]
    (n : ℕ) {X : Fin n → Type*} (S : Finset J)
    (F : J → (∀ i, X i) → Z → R) (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n (fun x z => ∑ j ∈ S, F j x z) u v z =
      ∑ j ∈ S, additiveBoxDifference n (F j) u v z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [additiveBoxDifference, ← Finset.sum_sub_distrib]
    exact ih (fun j x z => F j (Fin.cons (u 0) x) z - F j (Fin.cons (v 0) x) z)
      (Fin.tail u) (Fin.tail v)

theorem additiveBoxDifference_product {Z R : Type*} [CommRing R]
    (n : ℕ) {X : Fin n → Type*} (a : Z → R) (f : ∀ i, X i → R)
    (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n (fun x z => a z * ∏ i, f i (x i)) u v z =
      a z * ∏ i, (f i (u i)-f i (v i)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [additiveBoxDifference]
    have he : (fun x z =>
        a z * ∏ i, f i (Fin.cons (u 0) x i) - a z * ∏ i, f i (Fin.cons (v 0) x i)) =
        (fun (x : ∀ i : Fin n, X i.succ) z =>
          (a z*(f 0 (u 0)-f 0 (v 0))) * ∏ i, f i.succ (x i)) := by
      funext x z
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [he, ih]
    simp only [Fin.prod_univ_succ, Fin.tail_def]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_box_anchor_approximation {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → ℂ) (hK : ∀ x y, ‖K x y‖ ≤ 1) (F : (Fin 4 → X) → ℂ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hbias : δ ≤ (finiteBoxCorrelation K).re)
    (herr : (𝔼 x : Fin 4 → X, ‖boxKernel K x - F x‖) ≤ ε) :
    ∃ a : Fin 2 → X,
      δ ^ 2 / 2 ≤ (𝔼 z : Fin 2 → X, ‖boxAnchorFactor K a z‖ ^ 2) ∧
      δ ^ 2 / 2 ≤ (𝔼 z : Fin 2 → X, ‖K (z 0) (z 1) * boxAnchorFactor K a z‖ ^ 2) ∧
      (𝔼 z : Fin 2 → X,
        ‖K (z 0) (z 1) * boxAnchorFactor K a z - F (boxSlice a z)‖) ≤ 2 * ε / δ ^ 2 := by
  let A := fun a : Fin 2 → X =>
    𝔼 z : Fin 2 → X, ‖K (z 0) (z 1) * boxAnchorFactor K a z‖ ^ 2
  let B := fun a : Fin 2 → X => 𝔼 z : Fin 2 → X, ‖boxKernel K (boxSlice a z) - F (boxSlice a z)‖
  have hA : ∀ a, A a ≤ 1 := by
    intro a
    have hnorm (z : Fin 2 → X) : ‖K (z 0) (z 1) * boxAnchorFactor K a z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hK _ _)).trans
        (boxAnchorFactor_norm_le_one K hK a z)
    exact (Finset.expect_le_expect (fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hnorm z) 2)).trans_eq (by simp)
  have hB : ∀ a, 0 ≤ B a := fun a => Finset.expect_nonneg (fun z _ => norm_nonneg _)
  have hmass : δ ^ 2 ≤ 𝔼 a, A a := by
    calc
      _ ≤ ‖finiteBoxCorrelation K‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (hbias.trans (Complex.re_le_norm _)) 2
      _ ≤ 𝔼 x : Fin 4 → X, ‖boxKernel K x‖ ^ 2 := by
        rw [← boxKernel_mean]
        exact norm_expect_sq_le_expect_norm_sq _
      _ = _ := by simpa only [A, boxKernel_slice] using expect_boxSlice (fun x => ‖boxKernel K x‖ ^ 2)
  have herror : (𝔼 a, B a) ≤ ε := by
    rw [expect_boxSlice] at herr
    exact herr
  obtain ⟨a, ha, he⟩ := exists_mass_error_point A B (sq_pos_of_pos hδ) hε hA hB hmass herror
  refine ⟨a, ha.trans ?_, ha, by simpa only [B, boxKernel_slice] using he⟩
  apply Finset.expect_le_expect
  intro z _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hK _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_box_anchor_correlation {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → ℂ) :
    ∃ a : Fin 2 → X, (finiteBoxCorrelation K).re ≤
      ‖𝔼 z : Fin 2 → X, K (z 0) (z 1) * boxAnchorFactor K a z‖ := by
  have hmean : (finiteBoxCorrelation K).re =
      𝔼 a : Fin 2 → X, (𝔼 z : Fin 2 → X,
        K (z 0) (z 1) * boxAnchorFactor K a z).re := by
    rw [← boxKernel_mean, expect_boxSlice, expect_re]
    simp_rw [boxKernel_slice]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean.le
  exact ⟨a, ha.trans (Complex.re_le_norm _)⟩

end Erdos3

end

section

namespace Erdos3

theorem additiveBoxDifference_hom {Z R S : Type*} [AddGroup R] [AddGroup S]
    (L : R →+ S) (n : ℕ) {X : Fin n → Type*}
    (F : (∀ i, X i) → Z → R) (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n (fun x t => L (F x t)) u v z =
      L (additiveBoxDifference n F u v z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [additiveBoxDifference, ← map_sub]
    exact ih (fun x t => F (Fin.cons (u 0) x) t - F (Fin.cons (v 0) x) t)
      (Fin.tail u) (Fin.tail v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.JointBooleanPolynomialPerturbation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff

variable {Z I O : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

theorem parameterPolynomialMap_c2_bounds
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) {t : ℝ} (ht : |t| ≤ 1)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let N := Fintype.card (PolynomialParameter Z I)
    ‖parameterPolynomialMap p t z x‖ ≤ (d + 1 : ℝ) ^ N * C ∧
      ‖fderiv ℝ (parameterPolynomialMap p t z) x‖ ≤
        N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * C)) ∧
      ‖fderiv ℝ (fderiv ℝ (parameterPolynomialMap p t z)) x‖ ≤
        N * (N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * ((d : ℝ) * C)))) := by
  have hb := polynomialParameterPoint_unit_box ht hz hx
  have he : parameterPolynomialMap p t z =
      fun y => polynomialVectorMap p (polynomialParameterPoint t z 0 + polynomialParameterInjection Z I y) :=
    funext (fun y => congrArg (polynomialVectorMap p) (polynomialParameterPoint_affine t z y))
  refine ⟨polynomialVectorMap_norm_bound p hd hC hc _ hb, ?_, ?_⟩
  · rw [he]
    apply affineSlice_fderiv_norm_le _ _ _ x
      ((polynomialVectorMap_contDiff p).differentiable (by norm_num) _)
      (polynomialParameterInjection_norm_le Z I)
    rw [← polynomialParameterPoint_affine]
    exact polynomialVectorMap_fderiv_bound p hd hC hc _ hb
  · rw [he]
    apply affineSlice_second_fderiv_norm_le _ ((polynomialVectorMap_contDiff p).of_le (by norm_num))
      _ _ x (polynomialParameterInjection_norm_le Z I)
    rw [← polynomialParameterPoint_affine]
    exact polynomialVectorMap_second_fderiv_bound p hd hC hc _ hb

theorem parameterPolynomialMap_perturbation_bounds
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) {t : ℝ} (ht : |t| ≤ 1)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let N := Fintype.card (PolynomialParameter Z I)
    ‖parameterPolynomialMap p t z x - parameterPolynomialMap p 0 z x‖ ≤
      |t| * ((d + 1 : ℝ) ^ N * C) ∧
      ‖fderiv ℝ (parameterPolynomialMap p t z) x - fderiv ℝ (parameterPolynomialMap p 0 z) x‖ ≤
        |t| * (N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * C))) ∧
      ‖fderiv ℝ (fderiv ℝ (parameterPolynomialMap p t z)) x -
          fderiv ℝ (fderiv ℝ (parameterPolynomialMap p 0 z)) x‖ ≤
        |t| * (N * (N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * ((d : ℝ) * C))))) := by
  let q := fun o => (p o).divMonomial (Finsupp.single none 1)
  have hq := parameterPolynomialMap_c2_bounds q
    (fun o i => mvPolynomial_div_single_degreeOf_le (p o) none i (hd o i)) hC
    (fun o m => mvPolynomial_div_single_coeff_bound (p o) none (hc o) m) ht z hz x hx
  exact factoredDifference_c2_bounds (parameterPolynomialMap p t z) (parameterPolynomialMap p 0 z)
    (parameterPolynomialMap q t z) t
    ((parameterPolynomialMap_contDiff p t z).of_le (by norm_num))
    ((parameterPolynomialMap_contDiff p 0 z).of_le (by norm_num))
    ((parameterPolynomialMap_contDiff q t z).of_le (by norm_num))
    (parameterPolynomialMap_sub_zero p t z) x hq.1 hq.2.1 hq.2.2

end Erdos3

end

section

namespace Erdos3

noncomputable def scalePerturbedPolynomial {Z I : Type*}
    (p : MvPolynomial I ℝ) (r : MvPolynomial (PolynomialParameter Z I) ℝ) :
    MvPolynomial (PolynomialParameter Z I) ℝ :=
  MvPolynomial.rename (fun i => some (Sum.inr i)) p + MvPolynomial.X none * r

theorem scalePerturbedPolynomial_eval {Z I : Type*}
    (p : MvPolynomial I ℝ) (r : MvPolynomial (PolynomialParameter Z I) ℝ)
    (t : ℝ) (z : Z → ℝ) (x : I → ℝ) :
    MvPolynomial.eval (polynomialParameterPoint t z x) (scalePerturbedPolynomial p r) =
      MvPolynomial.eval x p + t * MvPolynomial.eval (polynomialParameterPoint t z x) r := by
  simp only [scalePerturbedPolynomial, map_add, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X]
  rfl

theorem scalePerturbedPolynomial_mass_le {Z I : Type*}
    (p : MvPolynomial I ℝ) (r : MvPolynomial (PolynomialParameter Z I) ℝ) :
    realPolynomialMass (scalePerturbedPolynomial p r) ≤ realPolynomialMass p + realPolynomialMass r := by
  apply (realPolynomialMass_add_le _ _).trans
  apply add_le_add (realPolynomialMass_rename_le _ _)
  exact (realPolynomialMass_mul_le _ _).trans (by simp only [realPolynomialMass_X, one_mul, le_refl])

theorem scalePerturbedPolynomial_totalDegree_le {Z I : Type*}
    (p : MvPolynomial I ℝ) (r : MvPolynomial (PolynomialParameter Z I) ℝ) :
    (scalePerturbedPolynomial p r).totalDegree ≤ max p.totalDegree (1 + r.totalDegree) := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le_max (MvPolynomial.totalDegree_rename_le _ _)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_X, le_refl])

theorem scalePerturbedPolynomial_map_zero {Z I O : Type*} [Fintype Z] [Fintype I] [Fintype O]
    (p : O → MvPolynomial I ℝ) (r : O → MvPolynomial (PolynomialParameter Z I) ℝ)
    (z : Z → ℝ) :
    parameterPolynomialMap (fun o => scalePerturbedPolynomial (p o) (r o)) 0 z = polynomialVectorMap p := by
  funext x
  funext o
  change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
  rw [scalePerturbedPolynomial_eval, zero_mul, add_zero]

end Erdos3

end

section

namespace Erdos3

noncomputable def polynomialC2BoxBudget (N d : ℕ) (C : ℝ) : ℝ :=
  (1 + (N : ℝ) * d) ^ 2 * (d + 1 : ℝ) ^ N * C

theorem polynomialC2BoxBudget_nonneg (N d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ polynomialC2BoxBudget N d C := by unfold polynomialC2BoxBudget; positivity

theorem polynomialC2BoxBudget_dominates (N d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (d + 1 : ℝ) ^ N * C ≤ polynomialC2BoxBudget N d C ∧
      N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * C)) ≤ polynomialC2BoxBudget N d C ∧
      N * (N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * ((d : ℝ) * C)))) ≤ polynomialC2BoxBudget N d C := by
  let x : ℝ := (N : ℝ) * d
  let a : ℝ := (d + 1 : ℝ) ^ N * C
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h0 : 1 ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have h1 : x ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
  have hb : polynomialC2BoxBudget N d C = (1 + x) ^ 2 * a := by dsimp [polynomialC2BoxBudget, x, a]; ring
  rw [hb]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right h0 ha
  · have he : N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * C)) = x * a := by dsimp [x, a]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right h1 ha
  · have he : N * (N * ((d + 1 : ℝ) ^ N * ((d : ℝ) * ((d : ℝ) * C)))) = x ^ 2 * a := by
      dsimp [x, a]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right h2 ha

theorem parameterPolynomialMap_uniform_c2_error
    {Z I O : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) {t : ℝ} (ht : |t| ≤ 1)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z I)) d C
    ‖parameterPolynomialMap p t z x - parameterPolynomialMap p 0 z x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (parameterPolynomialMap p t z) x - fderiv ℝ (parameterPolynomialMap p 0 z) x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ (parameterPolynomialMap p t z)) x -
        fderiv ℝ (fderiv ℝ (parameterPolynomialMap p 0 z)) x‖ ≤ |t| * M := by
  have h := parameterPolynomialMap_perturbation_bounds p hd hC hc ht z hz x hx
  have hb := polynomialC2BoxBudget_dominates (Fintype.card (PolynomialParameter Z I)) d hC
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hb.1 (abs_nonneg t)),
    h.2.1.trans (mul_le_mul_of_nonneg_left hb.2.1 (abs_nonneg t)),
    h.2.2.trans (mul_le_mul_of_nonneg_left hb.2.2 (abs_nonneg t))⟩

end Erdos3

end

section

namespace Erdos3

theorem polynomialC2BoxBudget_le_exp (N d : ℕ) {C p : ℝ} (hC : 0 ≤ C) (hCp : C ≤ Real.exp p) :
    polynomialC2BoxBudget N d C ≤ Real.exp (3 * (N : ℝ) * d + p) := by
  have hbase : 1 + (N : ℝ) * d ≤ Real.exp ((N : ℝ) * d) := by
    simpa only [add_comm] using Real.add_one_le_exp ((N : ℝ) * d)
  have hdegree : (d + 1 : ℝ) ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ) * d) hbase 2
  have hterms := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ)) hdegree N
  calc
    _ ≤ (Real.exp ((N : ℝ) * d)) ^ 2 * (Real.exp (d : ℝ)) ^ N * Real.exp p :=
      mul_le_mul (mul_le_mul hpow hterms (by positivity) (by positivity)) hCp hC (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num
      ring

theorem polynomialC2BoxBudget_log_le (N d : ℕ) {C p : ℝ} (hC : 0 < C) (hCp : C ≤ Real.exp p) :
    Real.log (polynomialC2BoxBudget N d C) ≤ 3 * (N : ℝ) * d + p := by
  have hpos : 0 < polynomialC2BoxBudget N d C := by unfold polynomialC2BoxBudget; positivity
  exact (Real.log_le_log hpos (polynomialC2BoxBudget_le_exp N d hC.le hCp)).trans_eq (Real.log_exp _)

end Erdos3

end

section

namespace Erdos3

theorem centeredPolynomialC2Budget_le_exp (N d : ℕ) {A B a b : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAe : A + 1 ≤ Real.exp a) (hBe : B ≤ Real.exp b) :
    polynomialC2BoxBudget N (d * 2) (B * (A + 1) ^ d) ≤
      Real.exp (6 * (N : ℝ) * d + b + d * a) := by
  have hc : B * (A + 1) ^ d ≤ Real.exp (b + d * a) := by
    calc
      _ ≤ Real.exp b * Real.exp a ^ d :=
        mul_le_mul hBe (pow_le_pow_left₀ (by positivity) hAe _) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  have he := polynomialC2BoxBudget_le_exp N (d * 2) (by positivity : 0 ≤ B * (A + 1) ^ d) hc
  convert he using 1
  push_cast
  ring_nf

theorem centeredPolynomial_uniform_c2_error
    {Z I O : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    (p : O → MvPolynomial (Z ⊕ I) ℝ) (center : Z → ℝ)
    {d : ℕ} (hd : ∀ o, (p o).totalDegree ≤ d)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcenter : ∀ j, |center j| ≤ A) (hp : ∀ o, realPolynomialMass (p o) ≤ B)
    {t : ℝ} (ht : |t| ≤ 1) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let F := parameterPolynomialMap (fun o => centeredPolynomial center (p o))
    let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z I)) (d * 2)
      (B * (A + 1) ^ d)
    ‖F t z x - F 0 z x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (F t z) x - fderiv ℝ (F 0 z) x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ (F t z)) x - fderiv ℝ (fderiv ℝ (F 0 z)) x‖ ≤ |t| * M := by
  apply parameterPolynomialMap_uniform_c2_error
  · intro o i
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (centeredPolynomial_totalDegree_le center (p o) (hd o))
  · positivity
  · intro o m
    exact (realPolynomialMass_coeff_le _ _).trans
      ((centeredPolynomial_mass_le center (p o) hA hcenter (hd o)).trans
        (mul_le_mul_of_nonneg_right (hp o) (by positivity)))
  · exact ht
  · exact hz
  · exact hx

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D α : Type*} [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)]

noncomputable def jointBooleanPolynomial (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (o : Σ d, O d) :
    MvPolynomial (JointBlockParameter B h α) ℝ :=
  MvPolynomial.rename (Sigma.mk o.1)
    (booleanSamplerPolynomial (F := Fin (h o.1)) (c o.1) (sets o.1 o.2))

theorem jointBooleanPolynomial_eval (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (x : JointBlockParameter B h α → ℝ) (o : Σ d, O d) :
    MvPolynomial.eval x (jointBooleanPolynomial h c sets o) = jointBooleanSampler h c sets x o := by
  rw [jointBooleanPolynomial, MvPolynomial.eval_rename]
  rfl

theorem jointBooleanPolynomial_mass_le (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (o : Σ d, O d) :
    realPolynomialMass (jointBooleanPolynomial h c sets o) ≤
      (2 : ℝ) ^ (sets o.1 o.2).card *
        ((∑ b, |c o.1 b|) * ((Fintype.card α : ℝ) + 1) ^ h o.1) := by
  apply (realPolynomialMass_rename_le _ _).trans
  simpa only [Fintype.card_fin] using
    booleanSamplerPolynomial_mass_le (F := Fin (h o.1)) (c o.1) (sets o.1 o.2)

theorem jointBooleanPolynomial_totalDegree_le (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (o : Σ d, O d) :
    (jointBooleanPolynomial h c sets o).totalDegree ≤ h o.1 := by
  apply (MvPolynomial.totalDegree_rename_le _ _).trans
  simpa only [Fintype.card_fin] using
    booleanSamplerPolynomial_totalDegree_le (F := Fin (h o.1)) (c o.1) (sets o.1 o.2)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D α Z : Type*} [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)]

noncomputable def jointBooleanPerturbedPolynomial (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α)
    (r : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    (o : Σ d, O d) : MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ :=
  scalePerturbedPolynomial (jointBooleanPolynomial h c sets o) (r o)

theorem jointBooleanPerturbedPolynomial_eval (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α)
    (r : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) (o : Σ d, O d) :
    MvPolynomial.eval (polynomialParameterPoint t z x) (jointBooleanPerturbedPolynomial h c sets r o) =
      jointBooleanSampler h c sets x o + t * MvPolynomial.eval (polynomialParameterPoint t z x) (r o) := by
  rw [jointBooleanPerturbedPolynomial, scalePerturbedPolynomial_eval, jointBooleanPolynomial_eval]

theorem jointBooleanPerturbedPolynomial_zero [Fintype D] [Fintype Z] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (r : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    (z : Z → ℝ) :
    parameterPolynomialMap (jointBooleanPerturbedPolynomial h c sets r) 0 z = jointBooleanSampler h c sets := by
  funext x o
  change MvPolynomial.eval _ _ = _
  rw [jointBooleanPerturbedPolynomial_eval, zero_mul, add_zero]

theorem jointBooleanPerturbedPolynomial_bounds
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (r : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    {H e : ℕ} (hh : ∀ d, h d ≤ H) (hrdeg : ∀ o, (r o).totalDegree ≤ e)
    {C R : ℝ}
    (hC : ∀ o : Σ d, O d, (2 : ℝ) ^ (sets o.1 o.2).card *
      ((∑ b, |c o.1 b|) * ((Fintype.card α : ℝ) + 1) ^ h o.1) ≤ C)
    (hrmass : ∀ o, realPolynomialMass (r o) ≤ R) :
    (∀ o i, (jointBooleanPerturbedPolynomial h c sets r o).degreeOf i ≤ max H (1 + e)) ∧
      (∀ o m, |(jointBooleanPerturbedPolynomial h c sets r o).coeff m| ≤ C + R) := by
  constructor
  · intro o i
    apply (MvPolynomial.degreeOf_le_totalDegree _ _).trans
    apply (scalePerturbedPolynomial_totalDegree_le _ _).trans
    exact max_le_max ((jointBooleanPolynomial_totalDegree_le h c sets o).trans (hh o.1))
      (Nat.add_le_add_left (hrdeg o) 1)
  · intro o m
    apply (realPolynomialMass_coeff_le _ _).trans
    apply (scalePerturbedPolynomial_mass_le _ _).trans
    exact add_le_add ((jointBooleanPolynomial_mass_le h c sets o).trans (hC o)) (hrmass o)

theorem jointBooleanPerturbedPolynomial_c2_error
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (r : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    {H e : ℕ} (hh : ∀ d, h d ≤ H) (hrdeg : ∀ o, (r o).totalDegree ≤ e)
    {C R : ℝ} (hC0 : 0 ≤ C) (hR0 : 0 ≤ R)
    (hC : ∀ o : Σ d, O d, (2 : ℝ) ^ (sets o.1 o.2).card *
      ((∑ b, |c o.1 b|) * ((Fintype.card α : ℝ) + 1) ^ h o.1) ≤ C)
    (hrmass : ∀ o, realPolynomialMass (r o) ≤ R)
    {t : ℝ} (ht : |t| ≤ 1) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (x : JointBlockParameter B h α → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let V := parameterPolynomialMap (jointBooleanPerturbedPolynomial h c sets r) t z
    let U := jointBooleanSampler h c sets
    let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
      (max H (1 + e)) (C + R)
    ‖V x - U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ |t| * M := by
  have hb := jointBooleanPerturbedPolynomial_bounds h c sets r hh hrdeg hC hrmass
  have he := parameterPolynomialMap_uniform_c2_error (jointBooleanPerturbedPolynomial h c sets r)
    hb.1 (add_nonneg hC0 hR0) hb.2 ht z hz x hx
  rw [jointBooleanPerturbedPolynomial_zero] at he
  exact he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScaledCubeProductMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

def scalarCubeProductDomain (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] :
    Set (ι → Option α → ℝ) := Set.univ.pi (fun _ => scalarCubeDomain α)

noncomputable def scalarCubeProductMeasure (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] : Measure (ι → Option α → ℝ) :=
  Measure.pi (fun _ : ι => scalarCubeMeasure α)

instance scalarCubeProductMeasure_probability (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] : IsProbabilityMeasure (scalarCubeProductMeasure ι α) := by
  unfold scalarCubeProductMeasure
  infer_instance

theorem scalarCubeProductMeasure_eq_closed (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] :
    scalarCubeProductMeasure ι α = Measure.pi (fun _ : ι => closedScalarCubeMeasure α) := by
  simp only [closedScalarCubeMeasure_eq, scalarCubeProductMeasure]

theorem scalarCubeProductMeasure_eq_smul_restrict (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] :
    scalarCubeProductMeasure ι α =
      (volume (scalarCubeDomain α))⁻¹ ^ Fintype.card ι •
        volume.restrict (scalarCubeProductDomain ι α) := by
  unfold scalarCubeProductMeasure
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  change _ * volume (Set.univ.pi s ∩ Set.univ.pi (fun _ : ι => scalarCubeDomain α)) = _
  rw [← Set.pi_inter_distrib, volume_pi_pi]
  simp only [scalarCubeMeasure, Measure.smul_apply, Measure.restrict_apply (hs _),
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem scalarCubeProductMeasure_integral {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (f : (ι → Option α → ℝ) → ℝ) :
    (∫ x, f x ∂scalarCubeProductMeasure ι α) =
      scalarCubeDomainDensity α ^ Fintype.card ι *
        ∫ x in scalarCubeProductDomain ι α, f x := by
  rw [scalarCubeProductMeasure_eq_smul_restrict, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem scalarCubeProductMeasure_ae_domain (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] :
    ∀ᵐ x ∂scalarCubeProductMeasure ι α, x ∈ scalarCubeProductDomain ι α := by
  change ∀ᵐ x ∂Measure.pi (fun _ : ι => scalarCubeMeasure α),
    x ∈ Set.univ.pi (fun _ => scalarCubeDomain α)
  have h : ∀ i : ι, ∀ᵐ x ∂Measure.pi (fun _ : ι => scalarCubeMeasure α),
      x i ∈ scalarCubeDomain α := fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (scalarCubeMeasure_ae_domain α)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact fun i _ => hx i

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable (ι : Type*) [Fintype ι]

theorem unitBoxMeasure_eq_pi :
    unitBoxMeasure ι = Measure.pi (fun _ : ι => unitScalarMeasure) := by
  change (Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict
    (Set.univ.pi (fun _ => Set.Ioc (0 : ℝ) 1)) = _
  exact Measure.restrict_pi_pi _ _

theorem scalarOneCube_product_endpoints :
    (scalarCubeProductMeasure ι (Fin 1)).map
      (fun a => ((fun i => a i none), (fun i => a i none + a i (some 0)))) =
      (unitBoxMeasure ι).prod (unitBoxMeasure ι) := by
  have hscalar : MeasurePreserving oneCubeEndpointEquiv (scalarCubeMeasure (Fin 1))
      (unitScalarMeasure.prod unitScalarMeasure) :=
    ⟨oneCubeEndpointEquiv.measurable, scalarCubeMeasure_one_endpoints⟩
  have hp := measurePreserving_pi (fun _ : ι => scalarCubeMeasure (Fin 1))
    (fun _ : ι => unitScalarMeasure.prod unitScalarMeasure) (fun _ => hscalar)
  have hsplit := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => unitScalarMeasure) (fun _ => unitScalarMeasure)
  have h := (hsplit.comp hp).map_eq
  rw [← unitBoxMeasure_eq_pi ι] at h
  exact h

theorem scalarOneCube_product_image {Y : Type*} [MeasurableSpace Y]
    (F : (ι → ℝ) → Y) (hF : Measurable F) :
    (scalarCubeProductMeasure ι (Fin 1)).map
      (fun a => (F (fun i => a i none), F (fun i => a i none + a i (some 0)))) =
      ((unitBoxMeasure ι).map F).prod ((unitBoxMeasure ι).map F) := by
  have hEnd : Measurable (fun a : ι → Option (Fin 1) → ℝ =>
      ((fun i => a i none), (fun i => a i none + a i (some 0)))) := by fun_prop
  rw [Measure.map_prod_map _ _ hF hF, ← scalarOneCube_product_endpoints ι,
    Measure.map_map (hF.prodMap hF) hEnd]
  rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def scaledScalarCubeMeasure (α : Type*) [Fintype α] [DecidableEq α]
    (T : ℝ) : Measure (Option α → ℝ) :=
  (volume (scaledScalarCubeDomain α T))⁻¹ • volume.restrict (scaledScalarCubeDomain α T)

theorem scaledScalarCubeMeasure_eq_map {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    scaledScalarCubeMeasure α T = (scalarCubeMeasure α).map (T • ·) := by
  let e := (Homeomorph.smulOfNeZero (α := Option α → ℝ) T hT.ne').toMeasurableEquiv
  let c := ENNReal.ofReal |(T ^ Module.finrank ℝ (Option α → ℝ))⁻¹|
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr
    (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hT.ne')))).ne'
  have he : (volume : Measure (Option α → ℝ)).map e = c • volume :=
    Measure.map_addHaar_smul volume hT.ne'
  have h := normalizedRestriction_map_equiv e volume volume hc ENNReal.ofReal_ne_top he
    (scalarCubeDomain α)
  change (scalarCubeMeasure α).map (T • ·) =
    (volume ((T • ·) '' scalarCubeDomain α))⁻¹ •
      volume.restrict ((T • ·) '' scalarCubeDomain α) at h
  rw [← scaledScalarCubeDomain_eq_image hT] at h
  exact h.symm

theorem scaledScalarCubeMeasure_probability {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (scaledScalarCubeMeasure α T) := by
  rw [scaledScalarCubeMeasure_eq_map hT]
  infer_instance

theorem scaledScalarCubeMeasure_normalize {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    (scaledScalarCubeMeasure α T).map (T⁻¹ • ·) = scalarCubeMeasure α := by
  rw [scaledScalarCubeMeasure_eq_map hT,
    Measure.map_map (measurable_const_smul T⁻¹) (measurable_const_smul T)]
  have he : (fun x : Option α → ℝ => T⁻¹ • T • x) = id := by
    funext x
    exact inv_smul_smul₀ hT.ne' x
  rw [show (T⁻¹ • ·) ∘ (T • ·) = (fun x : Option α → ℝ => T⁻¹ • T • x) from rfl,
    he, Measure.map_id]

theorem scaledScalarCubeMeasure_integral {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) (f : (Option α → ℝ) → ℝ) :
    (∫ x, f x ∂scaledScalarCubeMeasure α T) = ∫ x, f (T • x) ∂scalarCubeMeasure α := by
  rw [scaledScalarCubeMeasure_eq_map hT]
  exact (Homeomorph.smulOfNeZero (α := Option α → ℝ) T hT.ne').toMeasurableEquiv.measurableEmbedding.integral_map f

theorem scaledScalarCubeMeasure_ae_domain {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x ∂scaledScalarCubeMeasure α T, x ∈ scaledScalarCubeDomain α T := by
  rw [scaledScalarCubeMeasure_eq_map hT]
  apply (Homeomorph.smulOfNeZero (α := Option α → ℝ) T hT.ne').toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [scalarCubeMeasure_ae_domain α] with x hx
  exact (scaledScalarCubeDomain_smul_iff hT x).mpr hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem scalarCubeDomain_empty :
    scalarCubeDomain Empty =
      (fun x : Option Empty → ℝ => x none) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · intro hx
    simpa only [Set.mem_preimage, scalarCubeValue_empty] using hx ∅
  · intro hx t
    have ht : t = ∅ := Subsingleton.elim _ _
    simpa only [ht, scalarCubeValue_empty, Set.mem_preimage] using hx

theorem scalarCubeDomain_empty_volume : volume (scalarCubeDomain Empty) = 1 := by
  have hm : MeasurePreserving (fun x : Option Empty → ℝ => x none) volume volume :=
    volume_preserving_funUnique (Option Empty) ℝ
  rw [scalarCubeDomain_empty, hm.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  simp

theorem scalarCubeMeasure_empty_map :
    (scalarCubeMeasure Empty).map (fun x => x none) = unitScalarMeasure := by
  have hm : MeasurePreserving (fun x : Option Empty → ℝ => x none) volume volume :=
    volume_preserving_funUnique (Option Empty) ℝ
  rw [scalarCubeMeasure, scalarCubeDomain_empty_volume, inv_one, one_smul,
    scalarCubeDomain_empty, (hm.restrict_preimage measurableSet_Ioo).map_eq]
  exact restrict_Ioo_eq_restrict_Ioc

theorem scalarCubeProductMeasure_empty_map (J : Type*) [Fintype J] :
    (scalarCubeProductMeasure J Empty).map (fun x j => x j none) = unitBoxMeasure J := by
  have hm : MeasurePreserving (fun x : Option Empty → ℝ => x none)
      (scalarCubeMeasure Empty) unitScalarMeasure :=
    ⟨measurable_pi_apply none, scalarCubeMeasure_empty_map⟩
  have hp := (measurePreserving_pi (fun _ : J => scalarCubeMeasure Empty)
    (fun _ : J => unitScalarMeasure) (fun _ => hm)).map_eq
  simpa only [scalarCubeProductMeasure, unitBoxMeasure_eq_pi] using hp

theorem scalarCubeProductMeasure_empty_integral (J : Type*) [Fintype J]
    (φ : (J → ℝ) → ℝ) (hφ : Measurable φ) :
    (∫ x, φ (fun j => x j none) ∂scalarCubeProductMeasure J Empty) =
      ∫ y, φ y ∂unitBoxMeasure J := by
  have hm : Measurable (fun x : J → Option Empty → ℝ => fun j => x j none) := by fun_prop
  rw [← scalarCubeProductMeasure_empty_map J]
  exact (integral_map hm.aemeasurable hφ.aestronglyMeasurable).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

def scaledClosedCubeDomain (α : Type*) [Fintype α] [DecidableEq α] (T : ℝ) :
    Set (Option α → ℝ) :=
  {a | ∀ vertex : Finset α, scalarCubeValue a vertex ∈ Set.Icc (0 : ℝ) T}

theorem scaledClosedCubeDomain_smul_iff {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) (a : Option α → ℝ) :
    T • a ∈ scaledClosedCubeDomain α T ↔ a ∈ closedScalarCubeDomain α := by
  change (∀ vertex, 0 ≤ scalarCubeValue (T • a) vertex ∧ scalarCubeValue (T • a) vertex ≤ T) ↔ _
  simp only [scalarCubeValue_smul, mul_nonneg_iff_of_pos_left hT,
    mul_le_iff_le_one_right hT]
  rfl

theorem scaledClosedCubeDomain_eq_image {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    scaledClosedCubeDomain α T = (T • ·) '' closedScalarCubeDomain α := by
  ext a
  constructor
  · intro ha
    refine ⟨T⁻¹ • a, ?_, smul_inv_smul₀ hT.ne' a⟩
    apply (scaledClosedCubeDomain_smul_iff hT _).mp
    simpa only [smul_inv_smul₀ hT.ne'] using ha
  · rintro ⟨a, ha, rfl⟩
    exact (scaledClosedCubeDomain_smul_iff hT a).mpr ha

theorem scaledScalarCubeMeasure_eq_closed {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    scaledScalarCubeMeasure α T =
      (volume (scaledClosedCubeDomain α T))⁻¹ • volume.restrict (scaledClosedCubeDomain α T) := by
  let e := (Homeomorph.smulOfNeZero (α := Option α → ℝ) T hT.ne').toMeasurableEquiv
  let c := ENNReal.ofReal |(T ^ Module.finrank ℝ (Option α → ℝ))⁻¹|
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr
    (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hT.ne')))).ne'
  have he : (volume : Measure (Option α → ℝ)).map e = c • volume :=
    Measure.map_addHaar_smul volume hT.ne'
  have h := normalizedRestriction_map_equiv e volume volume hc ENNReal.ofReal_ne_top he
    (closedScalarCubeDomain α)
  change (closedScalarCubeMeasure α).map (T • ·) =
    (volume ((T • ·) '' closedScalarCubeDomain α))⁻¹ •
      volume.restrict ((T • ·) '' closedScalarCubeDomain α) at h
  rw [closedScalarCubeMeasure_eq, ← scaledClosedCubeDomain_eq_image hT,
    ← scaledScalarCubeMeasure_eq_map hT] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def scaledCubeProductMeasure {I : Type*} [Fintype I]
    (α : Type*) [Fintype α] [DecidableEq α] (T : I → ℝ) :
    Measure (I → Option α → ℝ) :=
  Measure.pi (fun i => scaledScalarCubeMeasure α (T i))

theorem scaledCubeProductMeasure_eq_map {I α : Type*} [Fintype I] [Fintype α]
    [DecidableEq α] (T : I → ℝ) (hT : ∀ i, 0 < T i) :
    scaledCubeProductMeasure α T =
      (scalarCubeProductMeasure I α).map (fun x i => T i • x i) := by
  let : ∀ i, IsProbabilityMeasure ((scalarCubeMeasure α).map (T i • ·)) :=
    fun _ => inferInstance
  rw [scalarCubeProductMeasure, Measure.pi_map_pi
    (fun i => (measurable_const_smul (T i)).aemeasurable)]
  unfold scaledCubeProductMeasure
  congr 1
  funext i
  exact scaledScalarCubeMeasure_eq_map (hT i)

theorem scaledCubeProductMeasure_probability {I α : Type*} [Fintype I] [Fintype α]
    [DecidableEq α] (T : I → ℝ) (hT : ∀ i, 0 < T i) :
    IsProbabilityMeasure (scaledCubeProductMeasure α T) := by
  let : ∀ i, IsProbabilityMeasure (scaledScalarCubeMeasure α (T i)) :=
    fun i => scaledScalarCubeMeasure_probability (hT i)
  unfold scaledCubeProductMeasure
  infer_instance

theorem scaledCubeProductMeasure_eq_smul_restrict {I α : Type*} [Fintype I] [Fintype α]
    [DecidableEq α] (T : I → ℝ) (hT : ∀ i, 0 < T i) :
    scaledCubeProductMeasure α T =
      (∏ i, (volume (scaledScalarCubeDomain α (T i)))⁻¹) •
        volume.restrict (Set.univ.pi (fun i => scaledScalarCubeDomain α (T i))) := by
  let : ∀ i, IsProbabilityMeasure (scaledScalarCubeMeasure α (T i)) :=
    fun i => scaledScalarCubeMeasure_probability (hT i)
  unfold scaledCubeProductMeasure
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  rw [← Set.pi_inter_distrib, volume_pi_pi]
  simp only [scaledScalarCubeMeasure, Measure.smul_apply, Measure.restrict_apply (hs _),
    smul_eq_mul, Finset.prod_mul_distrib]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ScalarCubeLatticeGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem scalarCubeValue_formula {I : Type*} [Fintype I] [DecidableEq I]
    (x : Option I → ℝ) (t : Finset I) :
    scalarCubeValue x t = x none + ∑ i ∈ t, x (some i) := by
  simp [scalarCubeValue, Fintype.sum_option, booleanFeature, ite_mul]

theorem scalarCubeValue_sub_bound {I : Type*} [Fintype I] [DecidableEq I]
    (x y : Option I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (he : ‖x-y‖ ≤ δ) (t : Finset I) :
    |scalarCubeValue x t - scalarCubeValue y t| ≤ (Fintype.card I + 1 : ℝ)*δ := by
  have hi (i : Option I) : |x i-y i| ≤ δ := (norm_le_pi_norm (x-y) i).trans he
  have hsum : |∑ i ∈ t, (x (some i)-y (some i))| ≤ (t.card : ℝ)*δ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ t) => hi (some i))
  have hcard : (t.card : ℝ) ≤ Fintype.card I := by exact_mod_cast t.card_le_univ
  have hid : scalarCubeValue x t - scalarCubeValue y t =
      (x none-y none) + ∑ i ∈ t, (x (some i)-y (some i)) := by
    simp only [scalarCubeValue_formula, Finset.sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (hi none) hsum).trans (by nlinarith))

theorem scalarCubeIndicator_disagreement {I : Type*} [Fintype I] [DecidableEq I]
    (x y : Option I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (he : ‖y-x‖ ≤ δ)
    (hne : scalarCubeIndicator I y ≠ scalarCubeIndicator I x) :
    ∃ i : Bool × Finset I, x ∈ scalarCubeFaceSlab i ((Fintype.card I + 1 : ℝ)*δ) := by
  have hv (t : Finset I) := scalarCubeValue_sub_bound y x hδ he t
  have hxnorm (hy : y ∈ halfOpenScalarCubeDomain I) : ‖x‖ ≤ 2 := by
    have ht : ‖x‖ ≤ ‖y-x‖ + ‖y‖ := by
      calc
        ‖x‖ = ‖-(y-x)+y‖ := by congr 1; abel
        _ ≤ ‖-(y-x)‖ + ‖y‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith [halfOpenScalarCubeDomain_norm_le hy]
  by_cases hx : x ∈ halfOpenScalarCubeDomain I
  · have hy : y ∉ halfOpenScalarCubeDomain I := by
      intro hy
      exact hne (by simp only [scalarCubeIndicator, hx, hy, ite_true])
    obtain ⟨t, ht⟩ := not_forall.mp hy
    have hbox : x ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (halfOpenScalarCubeDomain_norm_le hx).trans (by norm_num : (1 : ℝ) ≤ 2)
    have hxval := hx t
    have hdiff := abs_le.mp (hv t)
    by_cases hlo : scalarCubeValue y t < 0
    · refine ⟨(false,t), hbox, ?_⟩
      change |scalarCubeValue x t| ≤ _
      rw [abs_of_nonneg hxval.1]
      linarith [hxval.1, hxval.2, hdiff.1, hdiff.2]
    · have hhi : 1 ≤ scalarCubeValue y t := by
        by_contra! hn
        exact ht ⟨le_of_not_gt hlo, hn⟩
      refine ⟨(true,t), hbox, ?_⟩
      change |1-scalarCubeValue x t| ≤ _
      rw [abs_of_nonneg (by linarith [hxval.2])]
      linarith [hxval.1, hxval.2, hdiff.1, hdiff.2]
  · have hy : y ∈ halfOpenScalarCubeDomain I := by
      by_contra hy
      exact hne (by simp only [scalarCubeIndicator, hx, hy, ite_false])
    obtain ⟨t, ht⟩ := not_forall.mp hx
    have hbox : x ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxnorm hy
    have hyval := hy t
    have hdiff := abs_le.mp (hv t)
    by_cases hlo : scalarCubeValue x t < 0
    · refine ⟨(false,t), hbox, ?_⟩
      change |scalarCubeValue x t| ≤ _
      rw [abs_of_neg hlo]
      linarith [hyval.1, hyval.2, hdiff.1, hdiff.2]
    · have hhi : 1 ≤ scalarCubeValue x t := by
        by_contra! hn
        exact ht ⟨le_of_not_gt hlo, hn⟩
      refine ⟨(true,t), hbox, ?_⟩
      change |1-scalarCubeValue x t| ≤ _
      rw [abs_of_nonpos (by linarith)]
      linarith [hyval.1, hyval.2, hdiff.1, hdiff.2]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalImageComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem local_selected_inverse_image_comparison
    (ρ χ : (κ → ℝ) → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρmass : (∫ x, ρ x) = 1)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 (fun x => ρ x * χ x)) (hws : HasCompactSupport (fun x => ρ x * χ x))
    (F : Fin 2 → (κ → ℝ) → (ι → ℝ)) (hmF : ∀ t, Measurable (F t))
    (hF : ∀ t x, x ∈ tsupport (fun x => ρ x * χ x) → ContDiffAt ℝ 2 (F t) x)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hinv : ∀ t x, x ∈ tsupport (fun x => ρ x * χ x) → (selectedDerivative (F t) J x).IsInvertible)
    (B : ℝ≥0) (hdiv : ∀ t i, (∫ x, |coordinateDivergence
      (fun j x => (ρ x * χ x) * selectedInverseField (F t) J i j x) x|) ≤ B)
    {ε η : ℝ} (hε : 0 ≤ ε) (hcut : (∫ x, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, ρ x * φ (F 0 x)) - ∫ x, ρ x * φ (F 1 x)| ≤
      2 * η + 2 * (Fintype.card ι : ℝ) * B * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
  let μ := realDensityMeasure volume ρ
  let : IsProbabilityMeasure μ := realDensityMeasure_probability volume ρ hρi hρ0 hρmass
  have hT (t : Fin 2) : ImageTranslationBound (realDensityMeasure μ χ) (F t)
      ((Fintype.card ι : ℝ≥0) * B) := by
    rw [realDensityMeasure_mul volume ρ χ hρ hχ hρ0]
    have h := imageTranslationBound_of_local_selected_inverse (F t) (hmF t) J
      (fun x => ρ x * χ x) hw hws (fun x => mul_nonneg (hρ0 x) (hχ01 x).1)
      (hF t) (hinv t) (fun _ => B) (hdiv t)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hcut' : (∫ x, 1 - χ x ∂μ) ≤ η := by
    rw [realDensityMeasure_integral volume ρ hρ hρ0]
    exact hcut
  have hclose' : ∀ᵐ x ∂realDensityMeasure μ χ, dist (F 0 x) (F 1 x) ≤ ε := by
    rw [realDensityMeasure_mul volume ρ χ hρ hχ hρ0]
    exact ae_realDensityMeasure_of_forall_nonzero volume _ (hρ.mul hχ) _ hclose
  have h := cutoff_box_image_comparison μ χ hχ hχ01 (F 0) (F 1) (hmF 0) (hmF 1)
    _ _ (hT 0) (hT 1) hε hcut' hclose' δ hδ φ hφ hbound
  unfold mappedTest at h
  rw [realDensityMeasure_integral volume ρ hρ hρ0, realDensityMeasure_integral volume ρ hρ hρ0] at h
  apply h.trans_eq
  push_cast
  ring

theorem local_selected_inverse_image_comparison_sqrt
    (ρ χ : (κ → ℝ) → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρmass : (∫ x, ρ x) = 1)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 (fun x => ρ x * χ x)) (hws : HasCompactSupport (fun x => ρ x * χ x))
    (F : Fin 2 → (κ → ℝ) → (ι → ℝ)) (hmF : ∀ t, Measurable (F t))
    (hF : ∀ t x, x ∈ tsupport (fun x => ρ x * χ x) → ContDiffAt ℝ 2 (F t) x)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hinv : ∀ t x, x ∈ tsupport (fun x => ρ x * χ x) → (selectedDerivative (F t) J x).IsInvertible)
    (B : ℝ≥0) (hB : 0 < (B : ℝ)) (hdiv : ∀ t i, (∫ x, |coordinateDivergence
      (fun j x => (ρ x * χ x) * selectedInverseField (F t) J i j x) x|) ≤ B)
    {ε η : ℝ} (hε : 0 < ε) (hcut : (∫ x, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, ρ x * φ (F 0 x)) - ∫ x, ρ x * φ (F 1 x)| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by
  have h := local_selected_inverse_image_comparison ρ χ hρ hρi hρ0 hρmass hχ hχ01 hw hws F hmF hF J
    hinv B hdiv hε.le hcut hclose (Real.sqrt (ε / (B : ℝ)))
    (Real.sqrt_pos.mpr (div_pos hε hB)) φ hφ hbound
  apply h.trans_eq
  have hbal := sqrt_smoothing_balance hB hε
  calc
    2 * η + 2 * (Fintype.card ι : ℝ) * B * Real.sqrt (ε / (B : ℝ)) +
        2 * (Fintype.card ι : ℝ) * ε / Real.sqrt (ε / (B : ℝ)) =
      2 * η + 2 * (Fintype.card ι : ℝ) *
        ((B : ℝ) * Real.sqrt (ε / (B : ℝ)) + ε / Real.sqrt (ε / (B : ℝ))) := by ring
    _ = 2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by rw [hbal]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientTailScaling
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {D K Z α : Type*} [Fintype α] [DecidableEq α]
  {B O T : D → Type*} [∀ d, Fintype (B d)]

noncomputable def jointCoefficientTail (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) (o : Σ d, O d) :
    MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ :=
  normalizedCoefficientTail (terms o.1) (weight o.1) (exponent o.1) (coefficientIndex o.1)
    inputIndex (sets o.1 o.2)

noncomputable def coefficientArraySampler (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (T d))
    (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) (o : Σ d, O d) : ℝ :=
  jointBooleanSampler h c sets x o + t * normalizedCoefficientTailValue
    (terms o.1) (weight o.1) (exponent o.1) (coefficientIndex o.1) inputIndex z x (sets o.1 o.2)

theorem coefficientArraySampler_polynomial [Fintype D] [Fintype Z] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) (t : ℝ) (z : Z → ℝ) :
    coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z =
      parameterPolynomialMap (jointBooleanPerturbedPolynomial h c sets
        (jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex)) t z := by
  funext x o
  symm
  change MvPolynomial.eval _ _ = _
  rw [jointBooleanPerturbedPolynomial_eval]
  unfold jointCoefficientTail
  rw [normalizedCoefficientTail_eval]
  rfl

theorem coefficientArraySampler_zero (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (T d))
    (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) (z : Z → ℝ) :
    coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex 0 z =
      jointBooleanSampler h c sets := by
  funext x o
  simp only [coefficientArraySampler, zero_mul, add_zero]

omit [∀ d, Fintype (B d)] in
theorem jointCoefficientTail_degree (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) {H : ℕ}
    (hdegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ H) (o : Σ d, O d) :
    (jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex o).totalDegree ≤ H + 1 :=
  normalizedCoefficientTail_totalDegree_le _ _ _ _ _ _ (hdegree o.1)

omit [∀ d, Fintype (B d)] in
theorem jointCoefficientTail_mass (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) {H : ℕ}
    (hdegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ H)
    {W : ℝ} (hW : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ W) (o : Σ d, O d) :
    realPolynomialMass (jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex o) ≤
      booleanJetMassBudget (Fintype.card α) H W :=
  (normalizedCoefficientTail_mass_le _ _ _ _ _ _ (hdegree o.1)).trans
    (booleanJetMassBudget_bound _ le_rfl (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hW o.1))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem coefficientArraySampler_polynomial_bounds
    {D K Z α : Type*} [Fintype α] [DecidableEq α]
    {B O T : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {H : ℕ} (hh : ∀ d, h d ≤ H)
    (hdegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ H)
    {C W : ℝ} (hc : ∀ d, (∑ b, |c d b|) ≤ C) (hw : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ W) :
    let p := jointBooleanPerturbedPolynomial h c sets
      (jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex)
    (∀ o i, (p o).degreeOf i ≤ H + 2) ∧
      (∀ o m, |(p o).coeff m| ≤
        booleanJetMassBudget (Fintype.card α) H C + booleanJetMassBudget (Fintype.card α) H W) := by
  have hrdeg := jointCoefficientTail_degree h sets terms weight exponent coefficientIndex inputIndex hdegree
  have hrmass := jointCoefficientTail_mass h sets terms weight exponent coefficientIndex inputIndex hdegree hw
  have hc' (o : Σ d, O d) := booleanJetMassBudget_bound (sets o.1 o.2) (hh o.1)
    (Finset.sum_nonneg (fun b (_ : b ∈ (Finset.univ : Finset (B o.1))) => abs_nonneg (c o.1 b))) (hc o.1)
  have he := jointBooleanPerturbedPolynomial_bounds h c sets _ hh hrdeg hc' hrmass
  have hmax : max H (1 + (H + 1)) = H + 2 := by omega
  simpa only [hmax] using he

theorem coefficientArraySampler_c2_error
    {D K Z α : Type*} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] {B O T : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {H : ℕ} (hh : ∀ d, h d ≤ H)
    (hdegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ H)
    {C W : ℝ} (hC0 : 0 ≤ C) (hW0 : 0 ≤ W)
    (hc : ∀ d, (∑ b, |c d b|) ≤ C) (hw : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ W)
    {t : ℝ} (ht : |t| ≤ 1) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (x : JointBlockParameter B h α → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let V := coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z
    let U := jointBooleanSampler h c sets
    let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
      (H + 2) (booleanJetMassBudget (Fintype.card α) H C + booleanJetMassBudget (Fintype.card α) H W)
    ‖V x - U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ |t| * M := by
  let r := jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex
  have hrdeg : ∀ o, (r o).totalDegree ≤ H + 1 :=
    jointCoefficientTail_degree h sets terms weight exponent coefficientIndex inputIndex hdegree
  have hrmass : ∀ o, realPolynomialMass (r o) ≤ booleanJetMassBudget (Fintype.card α) H W :=
    jointCoefficientTail_mass h sets terms weight exponent coefficientIndex inputIndex hdegree hw
  have hc' (o : Σ d, O d) : (2 : ℝ) ^ (sets o.1 o.2).card *
      ((∑ b, |c o.1 b|) * ((Fintype.card α : ℝ) + 1) ^ h o.1) ≤
        booleanJetMassBudget (Fintype.card α) H C :=
    booleanJetMassBudget_bound _ (hh o.1) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hc o.1)
  have he := jointBooleanPerturbedPolynomial_c2_error h c sets r hh hrdeg
    (booleanJetMassBudget_nonneg _ _ hC0) (booleanJetMassBudget_nonneg _ _ hW0)
    hc' hrmass ht z hz x hx
  have hmax : max H (1 + (H + 1)) = H + 2 := by omega
  dsimp only [r] at he
  rw [hmax, ← coefficientArraySampler_polynomial] at he
  exact he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem normalizedCoefficientTailValue_scale_weight
    {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I)
    (a : ℝ) (z : Z → ℝ) (x : I → ℝ) (s : Finset α) :
    normalizedCoefficientTailValue terms (fun n => a * weight n) exponent coefficientIndex inputIndex z x s =
      a * normalizedCoefficientTailValue terms weight exponent coefficientIndex inputIndex z x s := by
  unfold normalizedCoefficientTailValue
  rw [← booleanCoefficient_const_mul]
  congr 1
  funext v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem coefficientArraySampler_scale_weight
    {D K Z α : Type*} [Fintype α] [DecidableEq α]
    {B O T : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ)
    (exponent : ∀ d, T d → K →₀ ℕ) (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    (a t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    coefficientArraySampler h c sets terms (fun d n => a * weight d n) exponent
        coefficientIndex inputIndex t z x =
      coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex (t * a) z x := by
  funext o
  simp only [coefficientArraySampler, normalizedCoefficientTailValue_scale_weight, mul_assoc]

theorem coefficientTailWeightSum_scale_le {T : Type*}
    (terms : Finset T) (weight : T → ℝ) {a W : ℝ}
    (ha : |a| ≤ 1) (hW : (∑ n ∈ terms, |weight n|) ≤ W) :
    (∑ n ∈ terms, |a * weight n|) ≤ W := by
  apply le_trans (Finset.sum_le_sum (fun n _ => ?_)) hW
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FourSlicedProductSmoothing
noncomputable section
namespace OAI

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def pairCapNN {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) : ℝ≥0 := ⟨pairCap A B, (pairCap_pos hA hB).le⟩

noncomputable def fourDensity (A B C D : SlicedProductBlock ι) : ℝ → ℝ :=
  scalarDensityConvolution (pairDensity A B) (pairDensity C D)

theorem fourDensity_cap {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) (x : ℝ) :
    fourDensity A B C D x ∈ Set.Icc (0 : ℝ) (pairCap C D) :=
  scalarDensityConvolution_cap _ _ (pairDensity_probability_density hA hB).2.1
    (pairDensity_probability_density hA hB).1 (pairDensity_probability_density hA hB).2.2
    (pairDensity_measurable C D) (pairDensity_cap hC hD) x

theorem fourDensity_lipschitz {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) :
    LipschitzWith (pairCapNN hC hD * (2 * pairCapNN hA hB)) (fourDensity A B C D) := by
  apply scalarDensityConvolution_lipschitz _ _ _ _ (pairDensity_probability_density hA hB).2.1
    (pairDensity_measurable C D)
  · intro x
    rw [Real.norm_of_nonneg (pairDensity_cap hC hD x).1]
    exact (pairDensity_cap hC hD x).2
  · intro x y
    exact pairDensity_translation_l1 hA hB x y

theorem fourDensity_probability_density {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) :
    (∀ x, 0 ≤ fourDensity A B C D x) ∧ Integrable (fourDensity A B C D) ∧
      (∫ x, fourDensity A B C D x) = 1 := by
  have hab := pairDensity_probability_density hA hB
  have hcd := pairDensity_probability_density hC hD
  refine ⟨fun x => (fourDensity_cap hA hB hC hD x).1,
    scalarDensityConvolution_integrable _ _ (pairDensity_measurable A B)
      (pairDensity_measurable C D) hab.2.1 hcd.2.1, ?_⟩
  unfold fourDensity
  rw [scalarDensityConvolution_mass _ _ (pairDensity_measurable A B)
    (pairDensity_measurable C D) hab.2.1 hcd.2.1, hab.2.2, hcd.2.2, one_mul]

theorem fourDensity_test_integral {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible)
    (φ : ℝ → ℝ) (hφ : Measurable φ) {K : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ K) :
    (∫ x, fourDensity A B C D x * φ x) =
      ∫ t, pairDensity C D t * ∫ u, pairDensity A B u * φ (u + t) :=
  scalarDensityConvolution_test_integral _ _ φ (pairDensity_measurable A B)
    (pairDensity_measurable C D) (pairDensity_probability_density hA hB).2.1
    (pairDensity_probability_density hC hD).2.1 hφ hbound

noncomputable def uniformCap (ι : Type*) [Fintype ι] (r : ℝ) (hr : 0 < r) : ℝ≥0 :=
  ⟨r⁻¹ * 4 ^ Fintype.card ι, mul_nonneg (inv_nonneg.mpr hr.le) (by positivity)⟩

theorem fourDensity_uniform_bound {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible)
    {r : ℝ} (hr : 0 < r) (ha : r ≤ A.volumeScale) (hb : r ≤ B.volumeScale)
    (hc : r ≤ C.volumeScale) (hd : r ≤ D.volumeScale) :
    (∀ x, fourDensity A B C D x ∈ Set.Icc (0 : ℝ) (uniformCap ι r hr)) ∧
      LipschitzWith (uniformCap ι r hr * (2 * uniformCap ι r hr)) (fourDensity A B C D) := by
  have hab := pairCap_le_of_scale_lower hr ha hb
  have hcd := pairCap_le_of_scale_lower hr hc hd
  constructor
  · intro x
    exact ⟨(fourDensity_cap hA hB hC hD x).1, (fourDensity_cap hA hB hC hD x).2.trans hcd⟩
  · apply scalarDensityConvolution_lipschitz _ _ _ _ (pairDensity_probability_density hA hB).2.1
      (pairDensity_measurable C D)
    · intro x
      rw [Real.norm_of_nonneg (pairDensity_cap hC hD x).1]
      exact (pairDensity_cap hC hD x).2.trans hcd
    · intro x y
      exact (pairDensity_translation_l1 hA hB x y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) (abs_nonneg _))

theorem fourDensity_of_uniform_slice_width (B : Fin 4 → SlicedProductBlock ι)
    (hB : ∀ j, (B j).Admissible) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hcoeff : ∀ j, c ≤ |(B j).coefficient|)
    (hlast : ∀ j, δ ≤ (B j).lastWidth) (hwidth : ∀ j i, δ ≤ (B j).width i) :
    let hr : 0 < c * δ ^ (Fintype.card ι + 1) := mul_pos hc (pow_pos hδ _)
    let K := uniformCap ι (c * δ ^ (Fintype.card ι + 1)) hr
    (∀ x, fourDensity (B 0) (B 1) (B 2) (B 3) x ∈ Set.Icc (0 : ℝ) K) ∧
      LipschitzWith (K * (2 * K)) (fourDensity (B 0) (B 1) (B 2) (B 3)) := by
  have hs (j : Fin 4) : c * δ ^ (Fintype.card ι + 1) ≤ (B j).volumeScale :=
    volumeScale_lower hc.le hδ.le (hcoeff j) (hlast j) (hwidth j)
  exact fourDensity_uniform_bound (hB 0) (hB 1) (hB 2) (hB 3)
    (mul_pos hc (pow_pos hδ _)) (hs 0) (hs 1) (hs 2) (hs 3)

end Erdos3.SlicedProductBlock

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductCutoffLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def finiteRectangleRefinement {I : Type*} (K N : I → ℕ) :
    ((∀ i, Fin (K i)) × (∀ i, Fin (N i))) ≃ (∀ i, Fin (K i * N i)) where
  toFun x i := finProdFinEquiv (x.1 i, x.2 i)
  invFun y := (fun i => (finProdFinEquiv.symm (y i)).1,
    fun i => (finProdFinEquiv.symm (y i)).2)
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv y := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (y i)

theorem finiteRectangleRefinement_val {I : Type*} (K N : I → ℕ)
    (k : ∀ i, Fin (K i)) (t : ∀ i, Fin (N i)) (i : I) :
    (finiteRectangleRefinement K N (k, t) i).val = N i * (k i).val + (t i).val := by
  exact Nat.add_comm _ _

theorem expect_finiteRectangleRefinement {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid V] [Module ℚ≥0 V] (K N : I → ℕ)
    (F : (∀ i, Fin (K i * N i)) → V) :
    (𝔼 x, F x) = 𝔼 k, 𝔼 t, F (finiteRectangleRefinement K N (k, t)) := by
  calc
    _ = 𝔼 p, F (finiteRectangleRefinement K N p) :=
      (Fintype.expect_equiv (finiteRectangleRefinement K N) _ _ (fun _ => rfl)).symm
    _ = _ := expect_prod_split _

end Erdos3

end

section

namespace Erdos3

noncomputable def progressionCellCorner {I : Type*} (N : I → ℕ) (u v : I → ℝ)
    {K : I → ℕ} (k : ∀ i, Fin (K i)) : I → ℝ :=
  fun i => u i + v i * (N i * (k i).val : ℕ)

theorem finiteRectangleRefinement_affine {I : Type*} (K N : I → ℕ) (u v : I → ℝ)
    (k : ∀ i, Fin (K i)) (t : ∀ i, Fin (N i)) :
    (fun i => u i + v i * (finiteRectangleRefinement K N (k, t) i).val) =
      fun i => progressionCellCorner N u v k i + v i * (t i).val := by
  funext i
  rw [finiteRectangleRefinement_val]
  simp only [Nat.cast_add, progressionCellCorner]
  ring

theorem progressionCell_dist_corner {I : Type*} [Fintype I]
    (K N : I → ℕ) (u v : I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmesh : ∀ i, |v i| * N i ≤ δ)
    (k : ∀ i, Fin (K i)) (t : ∀ i, Fin (N i)) :
    dist (fun i => u i + v i * (finiteRectangleRefinement K N (k, t) i).val)
      (progressionCellCorner N u v k) ≤ δ := by
  rw [finiteRectangleRefinement_affine, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro i
  simp only [Pi.sub_apply, add_sub_cancel_left, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t i).val)]
  exact (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (t i).isLt.le : ((t i).val : ℝ) ≤ N i) (abs_nonneg _)).trans (hmesh i)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem norm_weighted_cell_replacement {C T : Type*} [Fintype C] [Fintype T]
    [Nonempty C] [Nonempty T] (w : C → T → ℝ) (c : C → ℝ) (F : C → T → ℂ)
    {ε : ℝ} (hw : ∀ k t, |w k t - c k| ≤ ε) (hF : ∀ k t, ‖F k t‖ ≤ 1) :
    ‖(𝔼 k, 𝔼 t, (w k t : ℂ) * F k t) -
      (𝔼 k, (c k : ℂ) * (𝔼 t, F k t))‖ ≤ ε := by
  have heq : (𝔼 k, 𝔼 t, (w k t : ℂ) * F k t) -
      (𝔼 k, (c k : ℂ) * (𝔼 t, F k t)) =
      𝔼 k, 𝔼 t, ((w k t - c k : ℝ) : ℂ) * F k t := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.expect_sub_distrib, Finset.mul_expect]
  rw [heq]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply (Finset.expect_le_expect (fun k _ => RCLike.norm_expect_le (K := ℂ))).trans
  calc
    _ ≤ 𝔼 _k : C, 𝔼 _t : T, ε := by
      apply Finset.expect_le_expect
      intro k _
      apply Finset.expect_le_expect
      intro t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hF k t)).trans (hw k t)
    _ = ε := by simp

theorem exists_cell_of_weighted_bias {C T : Type*} [Fintype C] [Fintype T]
    [Nonempty C] [Nonempty T] (w : C → T → ℝ) (c : C → ℝ) (F : C → T → ℂ)
    {ζ ε B : ℝ} (hB : 0 < B) (hε : ε < ζ)
    (hc : ∀ k, 0 ≤ c k) (hmass : (𝔼 k, c k) ≤ B)
    (hw : ∀ k t, |w k t - c k| ≤ ε) (hF : ∀ k t, ‖F k t‖ ≤ 1)
    (hbias : ζ ≤ ‖𝔼 k, 𝔼 t, (w k t : ℂ) * F k t‖) :
    ∃ k, 0 < c k ∧ (ζ - ε) / B ≤ ‖𝔼 t, F k t‖ := by
  classical
  have he := norm_weighted_cell_replacement w c F hw hF
  have ht := norm_le_norm_sub_add (𝔼 j, 𝔼 t, (w j t : ℂ) * F j t)
    (𝔼 j, (c j : ℂ) * (𝔼 t, F j t))
  have hpos : (Finset.univ.filter (fun k => 0 < c k)).Nonempty := by
    by_contra h
    have hz (k) : c k = 0 := by
      have hn : ¬ 0 < c k := by
        intro hk
        exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      exact le_antisymm (le_of_not_gt hn) (hc k)
    simp only [hz, Complex.ofReal_zero, zero_mul, Fintype.expect_const, sub_zero] at he
    linarith
  obtain ⟨k, hkpos, hk⟩ := Finset.exists_max_image _ (fun k => ‖𝔼 t, F k t‖) hpos
  have hupper : ‖𝔼 j, (c j : ℂ) * (𝔼 t, F j t)‖ ≤ B * ‖𝔼 t, F k t‖ := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    calc
      _ ≤ 𝔼 j, c j * ‖𝔼 t, F k t‖ := by
        apply Finset.expect_le_expect
        intro j _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc j)]
        by_cases hj : 0 < c j
        · exact mul_le_mul_of_nonneg_left
            (hk j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) (hc j)
        · rw [le_antisymm (le_of_not_gt hj) (hc j), zero_mul, zero_mul]
      _ = (𝔼 j, c j) * ‖𝔼 t, F k t‖ := (Finset.expect_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (norm_nonneg _)
  refine ⟨k, (Finset.mem_filter.mp hkpos).2, (div_le_iff₀ hB).mpr ?_⟩
  nlinarith

theorem exists_cell_of_lipschitz_weight {C T E : Type*} [Fintype C] [Fintype T]
    [Nonempty C] [Nonempty T] [PseudoMetricSpace E]
    (x : C → T → E) (a : C → E) (w : E → ℝ) (F : C → T → ℂ)
    {K : ℝ≥0} (hLip : LipschitzWith K w) {δ ζ B : ℝ}
    (hB : 0 < B) (hδ : (K : ℝ) * δ < ζ)
    (hw : ∀ k, 0 ≤ w (a k)) (hmass : (𝔼 k, w (a k)) ≤ B)
    (hcell : ∀ k t, dist (x k t) (a k) ≤ δ) (hF : ∀ k t, ‖F k t‖ ≤ 1)
    (hbias : ζ ≤ ‖𝔼 k, 𝔼 t, (w (x k t) : ℂ) * F k t‖) :
    ∃ k, 0 < w (a k) ∧ (ζ - K * δ) / B ≤ ‖𝔼 t, F k t‖ := by
  apply exists_cell_of_weighted_bias (fun k t => w (x k t)) (fun k => w (a k))
    F hB hδ hw hmass _ hF hbias
  intro k t
  have h := hLip.dist_le_mul (x k t) (a k)
  rw [Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hcell k t) K.coe_nonneg)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def scalarCubeCutoffLipschitzConstant (I : Type*) [Fintype I]
    (A : ℝ≥0) (r : ℝ≥0) : ℝ≥0 :=
  (2 * 2 ^ Fintype.card I : ℕ) * (A / r * (Fintype.card I + 1))

theorem scalarCubeBoundaryCutoff_lipschitz (I : Type*) [Fintype I] [DecidableEq I]
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {r : ℝ≥0} (hr : 0 < r) :
    LipschitzWith (scalarCubeCutoffLipschitzConstant I A r)
      (inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ)) scalarCubeFace) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((inequalityBoundaryCutoff_smooth _ _ scalarCubeFace_contDiff).differentiable (by norm_num))
  intro x
  apply NNReal.coe_le_coe.mp
  simpa only [scalarCubeCutoffLipschitzConstant, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one, coe_nnnorm] using
    scalarCubeBoundaryCutoff_fderiv_norm_le A hA (show (0 : ℝ) < r from hr) x

theorem scalarCubeFace_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) : LipschitzWith (Fintype.card I + 1 : ℝ≥0) (scalarCubeFace i) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((scalarCubeFace_contDiff i).differentiable (by norm_num))
  intro x
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, coe_nnnorm] using
    scalarCubeFace_fderiv_norm_le i x

theorem scalarCubeBoundaryCutoff_near_support {I : Type*} [Fintype I] [DecidableEq I]
    {r δ : ℝ} (hr : 0 < r) {x y : Option I → ℝ}
    (hx : x ∈ tsupport
      (inequalityBoundaryCutoff (fun _ : Bool × Finset I => r) scalarCubeFace))
    (hxy : dist x y ≤ δ) (hδ : ((Fintype.card I : ℝ) + 1) * δ < r) :
    y ∈ scalarCubeDomain I := by
  rw [← positiveInequalityDomain_scalarCubeFace I]
  intro i
  have hface := inequalityBoundaryCutoff_tsupport_subset _ (fun _ => hr) _
    (fun i => (scalarCubeFace_contDiff i).continuous) hx i
  have hd := (scalarCubeFace_lipschitz i).dist_le_mul x y
  rw [Real.dist_eq] at hd
  simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hd
  have hmul := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (Fintype.card I : ℝ) + 1)
  have hu := (le_abs_self (scalarCubeFace i x - scalarCubeFace i y)).trans hd
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

noncomputable def scalarCubeCutoffWeight {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (a : Option α → ℝ) : ℝ := scalarCubeDomainDensity α * b a

theorem scalarCubeCutoffWeight_contDiff {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (scalarCubeCutoffWeight b) := contDiff_const.mul hb

theorem scalarCubeCutoffWeight_compact {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : HasCompactSupport b) :
    HasCompactSupport (scalarCubeCutoffWeight b) := hb.mul_left

theorem scalarCubeCutoffWeight_tsupport_subset {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) : tsupport (scalarCubeCutoffWeight b) ⊆ tsupport b :=
  tsupport_mul_subset_right

theorem scalarCubeCutoffWeight_integral {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : tsupport b ⊆ scalarCubeDomain α) :
    (∫ a, scalarCubeCutoffWeight b a) = ∫ a, b a ∂scalarCubeMeasure α := by
  rw [scalarCubeMeasure_integral]
  change (∫ a, scalarCubeDomainDensity α * b a) = _
  rw [integral_const_mul]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  exact image_eq_zero_of_notMem_tsupport (fun h => ha (hb h))

theorem scalarCubeCutoffWeight_abs_mass_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : Measurable b) (hs : tsupport b ⊆ scalarCubeDomain α)
    (hrange : ∀ a, b a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ a, |scalarCubeCutoffWeight b a|) ≤ 1 := by
  have heq : (fun a => |scalarCubeCutoffWeight b a|) = scalarCubeCutoffWeight b := by
    funext a
    exact abs_of_nonneg (mul_nonneg (scalarCubeDomainDensity_pos α).le (hrange a).1)
  rw [heq, scalarCubeCutoffWeight_integral b hs]
  have h := integral_mono (cutoff_integrable (scalarCubeMeasure α) b hb hrange)
    (integrable_const (1 : ℝ)) (fun a => (hrange a).2)
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem scalarCubeCutoffWeight_derivative_integral {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : ContDiff ℝ 1 b) (hs : tsupport b ⊆ scalarCubeDomain α)
    (v : Option α → ℝ) :
    (∫ a, |fderiv ℝ (scalarCubeCutoffWeight b) a v|) =
      ∫ a, |fderiv ℝ b a v| ∂scalarCubeMeasure α := by
  have heq (a : Option α → ℝ) :
      |fderiv ℝ (scalarCubeCutoffWeight b) a v| =
        scalarCubeDomainDensity α * |fderiv ℝ b a v| := by
    change |fderiv ℝ (fun x => scalarCubeDomainDensity α * b x) a v| = _
    rw [fderiv_const_mul (hb.differentiable one_ne_zero a), smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (scalarCubeDomainDensity_pos α)]
  simp_rw [heq]
  rw [integral_const_mul, scalarCubeMeasure_integral]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  rw [fderiv_of_notMem_tsupport ℝ (fun h => ha (hs h)), zero_apply, abs_zero]

theorem scalarCubeMean_derivative_le {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : ContDiff ℝ 1 b) {L : ℝ} (hL : 0 ≤ L)
    (hder : ∀ a ∈ scalarCubeDomain α, ‖fderiv ℝ b a‖ ≤ L) (v : Option α → ℝ) :
    (∫ a, |fderiv ℝ b a v| ∂scalarCubeMeasure α) ≤ L * ‖v‖ := by
  have hbound : ∀ᵐ a ∂scalarCubeMeasure α, |fderiv ℝ b a v| ≤ L * ‖v‖ := by
    filter_upwards [scalarCubeMeasure_ae_domain α] with a ha
    have h := ((fderiv ℝ b a).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hder a ha) (norm_nonneg v))
    simpa only [Real.norm_eq_abs] using h
  have hm : Measurable (fun a => |fderiv ℝ b a v|) :=
    ((hb.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.measurable
  have hi : Integrable (fun a => |fderiv ℝ b a v|) (scalarCubeMeasure α) :=
    (integrable_const (L * ‖v‖)).mono hm.aestronglyMeasurable (by
      filter_upwards [hbound] with a ha
      simpa only [Real.norm_eq_abs, abs_abs, abs_of_nonneg (mul_nonneg hL (norm_nonneg v))] using ha)
  have h := integral_mono_ae hi (integrable_const (L * ‖v‖)) hbound
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem scalarCubeCutoffWeight_derivative_le {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : ContDiff ℝ 1 b) (hs : tsupport b ⊆ scalarCubeDomain α)
    {L : ℝ} (hL : 0 ≤ L) (hder : ∀ a ∈ scalarCubeDomain α, ‖fderiv ℝ b a‖ ≤ L)
    (v : Option α → ℝ) : (∫ a, |fderiv ℝ (scalarCubeCutoffWeight b) a v|) ≤ L * ‖v‖ := by
  rw [scalarCubeCutoffWeight_derivative_integral b hb hs]
  exact scalarCubeMean_derivative_le b hb hL hder v

theorem scalarCubeCutoffWeight_coordinate_sum_le {α : Type*} [Fintype α] [DecidableEq α]
    (b : (Option α → ℝ) → ℝ) (hb : ContDiff ℝ 1 b) (hs : tsupport b ⊆ scalarCubeDomain α)
    {L : ℝ} (hL : 0 ≤ L) (hder : ∀ a ∈ scalarCubeDomain α, ‖fderiv ℝ b a‖ ≤ L) :
    (∑ j : Option α, ∫ a, |fderiv ℝ (scalarCubeCutoffWeight b) a (Pi.single j 1)|) ≤
      ((Fintype.card α : ℝ) + 1) * L := by
  calc
    _ ≤ ∑ _j : Option α, L := Finset.sum_le_sum (fun j _ => by
      have h := scalarCubeCutoffWeight_derivative_le b hb hs hL hder (Pi.single j 1)
      simpa only [Pi.norm_single, norm_one, mul_one] using h)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_interior_progression_cell {I : Type*} [Fintype I] [DecidableEq I]
    (K N : I → ℕ) (hK : ∀ i, 0 < K i) (hN : ∀ i, 0 < N i) (u v : I → ℝ)
    (w : (I → ℝ) → ℝ) (D : Set (I → ℝ)) {Q : ℝ≥0} (hLip : LipschitzWith Q w)
    {δ ζ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B) (herror : (Q : ℝ) * δ < ζ)
    (hmesh : ∀ i, |v i| * N i ≤ δ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (hsafe : ∀ x, 0 < w x → ∀ y, dist y x ≤ δ → y ∈ D)
    (F : (∀ i, Fin (K i * N i)) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖𝔼 x, (w (fun i => u i + v i * (x i).val) : ℂ) * F x‖) :
    ∃ k : ∀ i, Fin (K i),
      (∀ t : ∀ i, Fin (N i),
        (fun i => progressionCellCorner N u v k i + v i * (t i).val) ∈ D) ∧
      (ζ - Q * δ) / B ≤ ‖𝔼 t, F (finiteRectangleRefinement K N (k, t))‖ := by
  let : ∀ i, Nonempty (Fin (K i)) := fun i => ⟨⟨0, hK i⟩⟩
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hN i⟩⟩
  have hb : ζ ≤ ‖𝔼 k, 𝔼 t,
      (w (fun i => u i + v i * (finiteRectangleRefinement K N (k, t) i).val) : ℂ) *
        F (finiteRectangleRefinement K N (k, t))‖ := by
    rwa [expect_finiteRectangleRefinement K N] at hbias
  obtain ⟨k, hk, hphase⟩ := exists_cell_of_lipschitz_weight
    (fun k t i => u i + v i * (finiteRectangleRefinement K N (k, t) i).val)
    (progressionCellCorner N u v) w (fun k t => F (finiteRectangleRefinement K N (k, t)))
    hLip hB herror (fun k => (hw _).1)
    ((Finset.expect_le_expect (fun k _ => (hw (progressionCellCorner N u v k)).2)).trans_eq
      (Fintype.expect_const B))
    (progressionCell_dist_corner K N u v hδ hmesh) (fun _ _ => hF _) hb
  refine ⟨k, fun t => ?_, hphase⟩
  have hd := hsafe _ hk _ (progressionCell_dist_corner K N u v hδ hmesh k t)
  rwa [finiteRectangleRefinement_affine] at hd

theorem scalarCube_cutoff_safe {I : Type*} [Fintype I] [DecidableEq I]
    {r δ : ℝ} (hr : 0 < r) (hδ : ((Fintype.card I : ℝ) + 1) * δ < r)
    (w : (Option I → ℝ) → ℝ)
    (hs : tsupport w ⊆ tsupport
      (inequalityBoundaryCutoff (fun _ : Bool × Finset I => r) scalarCubeFace)) :
    ∀ x, 0 < w x → ∀ y, dist y x ≤ δ → y ∈ scalarCubeDomain I := by
  intro x hx y hy
  exact scalarCubeBoundaryCutoff_near_support hr
    (hs (subset_closure (show x ∈ Function.support w from ne_of_gt hx)))
    (by rwa [dist_comm]) hδ

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem scalarCubeBoundaryCutoff_tsupport_domain (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℝ} (hr : 0 < r) :
    tsupport (inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace) ⊆
      scalarCubeDomain α := by
  rw [← positiveInequalityDomain_scalarCubeFace α]
  exact inequalityBoundaryCutoff_tsupport_domain _ (fun _ => hr) _
    (fun i => (scalarCubeFace_contDiff i).continuous)

noncomputable def scalarCubeBoundaryWeight (α : Type*) [Fintype α] [DecidableEq α]
    (r : ℝ) : (Option α → ℝ) → ℝ :=
  scalarCubeCutoffWeight (inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace)

theorem scalarCubeBoundaryWeight_spec (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 1 (scalarCubeBoundaryWeight α r) ∧ HasCompactSupport (scalarCubeBoundaryWeight α r) ∧
      tsupport (scalarCubeBoundaryWeight α r) ⊆ scalarCubeDomain α ∧
      (∀ a, 0 ≤ scalarCubeBoundaryWeight α r a) ∧ (∫ a, |scalarCubeBoundaryWeight α r a|) ≤ 1 := by
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace
  have hb : ContDiff ℝ 1 b :=
    (inequalityBoundaryCutoff_smooth _ _ scalarCubeFace_contDiff).of_le (by norm_num)
  have hs : tsupport b ⊆ scalarCubeDomain α := scalarCubeBoundaryCutoff_tsupport_domain α hr
  refine ⟨scalarCubeCutoffWeight_contDiff b hb,
    scalarCubeCutoffWeight_compact b (scalarCubeBoundaryCutoff_compact α hr),
    (scalarCubeCutoffWeight_tsupport_subset b).trans hs, ?_, ?_⟩
  · intro a
    exact mul_nonneg (scalarCubeDomainDensity_pos α).le (inequalityBoundaryCutoff_range _ _ a).1
  · exact scalarCubeCutoffWeight_abs_mass_le_one b hb.continuous.measurable hs
      (inequalityBoundaryCutoff_range _ _)

theorem scalarCubeBoundaryWeight_mass_lower (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℝ} (hr : 0 < r) :
    1 - scalarCubeBoundaryConstant α * r ≤ ∫ a, scalarCubeBoundaryWeight α r a := by
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace
  have hbs : tsupport b ⊆ scalarCubeDomain α := scalarCubeBoundaryCutoff_tsupport_domain α hr
  have hbi : Integrable b (scalarCubeMeasure α) := cutoff_integrable _ b
    (inequalityBoundaryCutoff_smooth _ _ scalarCubeFace_contDiff).continuous.measurable
    (inequalityBoundaryCutoff_range _ _)
  have hloss := scalarCubeBoundaryCutoff_mass_loss α hr
  change (∫ a, 1 - b a ∂scalarCubeMeasure α) ≤ _ at hloss
  rw [integral_sub (integrable_const (1 : ℝ)) hbi] at hloss
  simp only [integral_const, probReal_univ, one_smul] at hloss
  change _ ≤ ∫ a, scalarCubeCutoffWeight b a
  rw [scalarCubeCutoffWeight_integral b hbs]
  linarith

theorem scalarCubeBoundaryWeight_derivative_budget {α : Type*} [Fintype α] [DecidableEq α]
    (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition) {r : ℝ} (hr : 0 < r) :
    (∑ j : Option α, ∫ a, |fderiv ℝ (scalarCubeBoundaryWeight α r) a (Pi.single j 1)|) ≤
      ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * A / r := by
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace
  have hb : ContDiff ℝ 1 b :=
    (inequalityBoundaryCutoff_smooth _ _ scalarCubeFace_contDiff).of_le (by norm_num)
  have hs : tsupport b ⊆ scalarCubeDomain α := scalarCubeBoundaryCutoff_tsupport_domain α hr
  have h := scalarCubeCutoffWeight_coordinate_sum_le b hb hs (by positivity)
    (fun a _ => scalarCubeBoundaryCutoff_fderiv_norm_le A hLip hr a)
  exact h.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

noncomputable def scalarCubeProductWeight {ι : Type*} [Fintype ι]
    (α : Type*) [Fintype α] [DecidableEq α] (r : ι → ℝ) : (ι → Option α → ℝ) → ℝ :=
  tensorCutoffWeight (fun i => scalarCubeBoundaryWeight α (r i))

theorem scalarCubeProductWeight_spec {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ContDiff ℝ 1 (scalarCubeProductWeight α r) ∧
      HasCompactSupport (scalarCubeProductWeight α r) ∧
      tsupport (scalarCubeProductWeight α r) ⊆ scalarCubeProductDomain ι α ∧
      (∀ x, 0 ≤ scalarCubeProductWeight α r x) ∧
      (∫ x, |scalarCubeProductWeight α r x|) ≤ 1 := by
  have h := fun i => scalarCubeBoundaryWeight_spec α (hr i)
  refine ⟨tensorCutoffWeight_contDiff _ (fun i => (h i).1),
    tensorCutoffWeight_compact _ (fun i => (h i).2.1), ?_,
    tensorCutoffWeight_nonneg _ (fun i => (h i).2.2.2.1),
    tensorCutoffWeight_abs_mass_le_one _ (fun i => (h i).2.2.2.2)⟩
  intro x hx i _
  exact (h i).2.2.1 (tensorCutoffWeight_tsupport _ hx i)

theorem scalarCubeProductWeight_mass_lower {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    1 - scalarCubeBoundaryConstant α * ∑ i, r i ≤ ∫ x, scalarCubeProductWeight α r x := by
  have h := fun i => scalarCubeBoundaryWeight_spec α (hr i)
  have hm (i : ι) : (∫ y, scalarCubeBoundaryWeight α (r i) y) ≤ 1 := by
    have habs (y) : |scalarCubeBoundaryWeight α (r i) y| =
        scalarCubeBoundaryWeight α (r i) y := abs_of_nonneg ((h i).2.2.2.1 y)
    simpa only [habs] using (h i).2.2.2.2
  have hb := tensorCutoffWeight_mass_loss (fun i => scalarCubeBoundaryWeight α (r i))
    (fun i => (h i).2.2.2.1) hm (fun i => scalarCubeBoundaryConstant α * r i)
    (fun i => scalarCubeBoundaryWeight_mass_lower α (hr i))
  simp only [← Finset.mul_sum] at hb
  exact hb

theorem scalarCubeProductWeight_derivative_budget {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition) :
    (∑ i, ∑ j : Option α, ∫ x,
      |fderiv ℝ (scalarCubeProductWeight α r) x (Pi.single i (Pi.single j 1))|) ≤
      ∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * A / r i := by
  have h := fun i => scalarCubeBoundaryWeight_spec α (hr i)
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j : Option α, ∫ y, |fderiv ℝ (scalarCubeBoundaryWeight α (r i)) y (Pi.single j 1)| :=
      Finset.sum_le_sum (fun j _ => tensorCutoffWeight_derivative_le _
        (fun i => (h i).1) (fun i => (h i).2.2.2.2) i (Pi.single j 1))
    _ ≤ _ := scalarCubeBoundaryWeight_derivative_budget A hLip (hr i)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def scalarCubeProductCutoff {ι : Type*} [Fintype ι]
    (α : Type*) [Fintype α] [DecidableEq α] (r : ι → ℝ) : (ι → Option α → ℝ) → ℝ :=
  tensorCutoffWeight (fun i => inequalityBoundaryCutoff
    (fun _ : Bool × Finset α => r i) scalarCubeFace)

theorem scalarCubeProductCutoff_range {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (x : ι → Option α → ℝ) :
    scalarCubeProductCutoff α r x ∈ Set.Icc (0 : ℝ) 1 :=
  product_cutoff_range _ (fun i => inequalityBoundaryCutoff_range _ _ (x i))

theorem scalarCubeProductCutoff_smooth {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) : ContDiff ℝ ∞ (scalarCubeProductCutoff α r) :=
  contDiff_prod (fun i _ => (inequalityBoundaryCutoff_smooth _ _ scalarCubeFace_contDiff).comp
    (contDiff_apply ℝ (fun _ => Option α → ℝ) i))

theorem scalarCubeProductCutoff_tsupport {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    tsupport (scalarCubeProductCutoff α r) ⊆ scalarCubeProductDomain ι α := by
  intro x hx i _
  exact scalarCubeBoundaryCutoff_tsupport_domain α (hr i) (tensorCutoffWeight_tsupport _ hx i)

theorem scalarCubeProductWeight_eq_mul {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (x : ι → Option α → ℝ) :
    scalarCubeProductWeight α r x =
      scalarCubeDomainDensity α ^ Fintype.card ι * scalarCubeProductCutoff α r x := by
  simp only [scalarCubeProductWeight, scalarCubeBoundaryWeight, scalarCubeCutoffWeight,
    tensorCutoffWeight, scalarCubeProductCutoff, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

theorem scalarCubeProductWeight_integral_test {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i) (f : (ι → Option α → ℝ) → ℝ) :
    (∫ x, scalarCubeProductWeight α r x * f x) =
      ∫ x, scalarCubeProductCutoff α r x * f x ∂scalarCubeProductMeasure ι α := by
  simp_rw [scalarCubeProductWeight_eq_mul, mul_assoc]
  rw [integral_const_mul, scalarCubeProductMeasure_integral]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : scalarCubeProductCutoff α r x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (scalarCubeProductCutoff_tsupport r hr h))
  rw [hz, zero_mul]

theorem scalarCubeProductCutoff_mass_loss {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    (∫ x, 1 - scalarCubeProductCutoff α r x ∂scalarCubeProductMeasure ι α) ≤
      scalarCubeBoundaryConstant α * ∑ i, r i := by
  have hi := cutoff_integrable (scalarCubeProductMeasure ι α) (scalarCubeProductCutoff α r)
    (scalarCubeProductCutoff_smooth r).continuous.measurable (scalarCubeProductCutoff_range r)
  rw [integral_sub (integrable_const (1 : ℝ)) hi]
  simp only [integral_const, probReal_univ, one_smul]
  have he := scalarCubeProductWeight_integral_test (α := α) r hr (fun _ => 1)
  simp only [mul_one] at he
  rw [← he]
  linarith [scalarCubeProductWeight_mass_lower (α := α) r hr]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem tensor_cutoff_lipschitz {J E : Type*} [Fintype J] [PseudoMetricSpace E]
    (b : J → E → ℝ) (K : J → ℝ≥0) (hb : ∀ j x, b j x ∈ Set.Icc (0 : ℝ) 1)
    (hLip : ∀ j, LipschitzWith (K j) (b j)) :
    LipschitzWith (∑ j, K j) (fun x : J → E => ∏ j, b j (x j)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have h := bounded_nonnegative_prod_difference Finset.univ
    (fun j => b j (x j)) (fun j => b j (y j)) (fun _ => 1)
    (fun _ => le_rfl) (fun j => hb j _) (fun j => hb j _)
  simp only [Finset.prod_const_one, one_mul] at h
  apply h.trans
  calc
    _ ≤ ∑ j, (K j : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      exact ((hLip j).dist_le_mul (x j) (y j)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (K j).coe_nonneg)
    _ = _ := by rw [NNReal.coe_sum, Finset.sum_mul]

theorem scalarCubeProductCutoff_lipschitz {J I : Type*} [Fintype J]
    [Fintype I] [DecidableEq I] (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (r : J → ℝ≥0) (hr : ∀ j, 0 < r j) :
    LipschitzWith (∑ j, scalarCubeCutoffLipschitzConstant I A (r j))
      (scalarCubeProductCutoff I (fun j => (r j : ℝ))) :=
  tensor_cutoff_lipschitz _ _ (fun _ _ => inequalityBoundaryCutoff_range _ _ _)
    (fun j => scalarCubeBoundaryCutoff_lipschitz I A hA (hr j))

theorem scalarCubeProductCutoff_near_support {J I : Type*} [Fintype J]
    [Fintype I] [DecidableEq I] (r : J → ℝ) (hr : ∀ j, 0 < r j)
    {x y : J → Option I → ℝ} {δ : ℝ}
    (hx : x ∈ tsupport (scalarCubeProductCutoff I r)) (hxy : dist x y ≤ δ)
    (hδ : ∀ j, ((Fintype.card I : ℝ) + 1) * δ < r j) :
    y ∈ scalarCubeProductDomain J I := by
  intro j _
  apply scalarCubeBoundaryCutoff_near_support (hr j)
    (tensorCutoffWeight_tsupport _ hx j) ((dist_le_pi_dist x y j).trans hxy) (hδ j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScalarCubeDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def scalarCubeInnerBox (I : Type*) [Fintype I] : Set (Option I → ℝ) :=
  Set.Icc (fun i => scalarCubeCenter I i-1/(4*((Fintype.card I : ℝ)+1)))
    (fun i => scalarCubeCenter I i+1/(4*((Fintype.card I : ℝ)+1)))

theorem scalarCubeInnerBox_subset (I : Type*) [Fintype I] [DecidableEq I] :
    scalarCubeInnerBox I ⊆ scalarCubeDomain I := by
  intro x hx t
  have hr : 0 ≤ 1/(4*((Fintype.card I : ℝ)+1)) := by positivity
  have hn : ‖x-scalarCubeCenter I‖ ≤ 1/(4*((Fintype.card I : ℝ)+1)) := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    change |x i-scalarCubeCenter I i| ≤ _
    exact abs_le.mpr ⟨by linarith [hx.1 i], by linarith [hx.2 i]⟩
  have hb := scalarCubeValue_sub_bound x (scalarCubeCenter I) hr hn t
  rw [scalarCubeValue_center] at hb
  have he : ((Fintype.card I : ℝ)+1)*(1/(4*((Fintype.card I : ℝ)+1))) = 1/4 := by
    field_simp
  rw [he] at hb
  have ha := abs_le.mp hb
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem scalarCubeInnerBox_volume (I : Type*) [Fintype I] :
    volume.real (scalarCubeInnerBox I) = (1/(2*((Fintype.card I : ℝ)+1)))^(Fintype.card I+1) := by
  have hr : 0 ≤ 1/(4*((Fintype.card I : ℝ)+1)) := by positivity
  have ho : (fun i => scalarCubeCenter I i-1/(4*((Fintype.card I : ℝ)+1))) ≤
      (fun i => scalarCubeCenter I i+1/(4*((Fintype.card I : ℝ)+1))) := fun i => by linarith
  have he (i : Option I) : scalarCubeCenter I i+1/(4*((Fintype.card I : ℝ)+1))-
      (scalarCubeCenter I i-1/(4*((Fintype.card I : ℝ)+1))) = 1/(2*((Fintype.card I : ℝ)+1)) := by
    field_simp
    ring
  simp only [measureReal_def, scalarCubeInnerBox, Real.volume_Icc_pi_toReal ho, he,
    Finset.prod_const, Finset.card_univ, Fintype.card_option]

theorem scalarCubeDomainDensity_le_power (I : Type*) [Fintype I] [DecidableEq I] :
    scalarCubeDomainDensity I ≤ (2*((Fintype.card I : ℝ)+1))^(Fintype.card I+1) := by
  have hv := measureReal_mono (scalarCubeInnerBox_subset I) (scalarCubeDomain_volume_lt_top I).ne
  rw [scalarCubeInnerBox_volume] at hv
  have hp : 0 < (1/(2*((Fintype.card I : ℝ)+1)))^(Fintype.card I+1) := by positivity
  have hi := one_div_le_one_div_of_le hp hv
  simpa only [scalarCubeDomainDensity, one_div, inv_pow, inv_inv] using hi

theorem scalarCubeDomainDensity_le_exp (I : Type*) [Fintype I] [DecidableEq I] :
    scalarCubeDomainDensity I ≤ Real.exp (((Fintype.card I : ℝ)+1)^2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb : 2*((Fintype.card I : ℝ)+1) ≤ Real.exp ((Fintype.card I : ℝ)+1) := by
    calc
      _ ≤ Real.exp 1*Real.exp (Fintype.card I) := by gcongr; exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_add, add_comm]
  calc
    _ ≤ (2*((Fintype.card I : ℝ)+1))^(Fintype.card I+1) := scalarCubeDomainDensity_le_power I
    _ ≤ (Real.exp ((Fintype.card I : ℝ)+1))^(Fintype.card I+1) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedInequalityGoodCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff

theorem sublevelCutoff_integral_loss_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, 2 ≤ |t| → ψ t = 1) {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) (hd : Measurable d) :
    (∫ x, 1 - sublevelCutoff ψ r d x ∂μ) ≤ μ.real {x | |d x| < 2 * r} := by
  let s := {x | |d x| < 2 * r}
  have hs : MeasurableSet s := measurableSet_lt hd.abs measurable_const
  have hf : Measurable (sublevelCutoff ψ r d) := hψ.comp (hd.div_const r)
  have hfi := cutoff_integrable μ _ hf (sublevelCutoff_range ψ hrange r d)
  calc
    _ ≤ ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := by
      apply integral_mono ((integrable_const (1 : ℝ)).sub hfi)
        ((integrable_const (1 : ℝ)).indicator hs)
      intro x
      change 1 - sublevelCutoff ψ r d x ≤ s.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        change 1 - ψ (d x / r) ≤ 1
        linarith [(hrange (d x / r)).1]
      · rw [Set.indicator_of_notMem hx]
        have hx' : 2 * r ≤ |d x| := le_of_not_gt hx
        rw [sublevelCutoff_eq_one ψ hone hr d hx']
        norm_num
    _ = _ := integral_indicator_one hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def goodDomainCutoff {ι E : Type*} [Fintype ι]
    (ψ : ℝ → ℝ) (r : ι → ℝ) (d : ι → E → ℝ) (b : E → ℝ) (x : E) : ℝ :=
  b x * ∏ i, sublevelCutoff ψ (r i) (d i) x

theorem goodDomainCutoff_range {ι E : Type*} [Fintype ι]
    (ψ : ℝ → ℝ) (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (r : ι → ℝ) (d : ι → E → ℝ) (b : E → ℝ)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    goodDomainCutoff ψ r d b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := product_cutoff_range (fun i => sublevelCutoff ψ (r i) (d i) x)
    (fun i => sublevelCutoff_range ψ hψ (r i) (d i) x)
  exact ⟨mul_nonneg (hb x).1 hp.1, (mul_le_mul (hb x).2 hp.2 hp.1 zero_le_one).trans_eq (by ring)⟩

theorem goodDomainCutoff_smooth {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (r : ι → ℝ)
    (d : ι → E → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (goodDomainCutoff ψ r d b) :=
  hb.mul (contDiff_prod (fun i _ => contDiff_sublevelCutoff ψ hψ (r i) (d i) (hd i)))

theorem goodDomainCutoff_compact {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    (ψ : ℝ → ℝ) (r : ι → ℝ) (d : ι → E → ℝ) (b : E → ℝ)
    (hb : HasCompactSupport b) : HasCompactSupport (goodDomainCutoff ψ r d b) :=
  hb.mul_right

theorem goodDomainCutoff_tsupport_subset {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    (ψ : ℝ → ℝ) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (d : ι → E → ℝ) (hd : ∀ i, Continuous (d i))
    (b : E → ℝ) :
    tsupport (goodDomainCutoff ψ r d b) ⊆ tsupport b ∩ {x | ∀ i, r i ≤ |d i x|} := by
  intro x hx
  refine ⟨tsupport_mul_subset_left hx, ?_⟩
  intro i
  exact sublevelCutoff_tsupport_subset ψ hzero (hr i) (d i) (hd i)
    (product_cutoff_tsupport_subset (fun j => sublevelCutoff ψ (r j) (d j)) i
      (tsupport_mul_subset_right hx))

theorem goodDomainCutoff_eq_one {ι E : Type*} [Fintype ι]
    (ψ : ℝ → ℝ) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (d : ι → E → ℝ) (b : E → ℝ)
    {x : E} (hb : b x = 1) (hd : ∀ i, 2 * r i ≤ |d i x|) :
    goodDomainCutoff ψ r d b x = 1 := by
  unfold goodDomainCutoff
  rw [hb, one_mul]
  exact Finset.prod_eq_one (fun i _ => sublevelCutoff_eq_one ψ hone (hr i) (d i) (hd i))

theorem goodDomainCutoff_fderiv_norm_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (A : ℝ≥0) (hLip : LipschitzWith A ψ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (d : ι → E → ℝ) (b : E → ℝ) (hbrange : ∀ y, b y ∈ Set.Icc (0 : ℝ) 1)
    {x : E} (hd : ∀ i, DifferentiableAt ℝ (d i) x) (hb : DifferentiableAt ℝ b x) :
    ‖fderiv ℝ (goodDomainCutoff ψ r d b) x‖ ≤
      ‖fderiv ℝ b x‖ + ∑ i, ((A : ℝ) / r i) * ‖fderiv ℝ (d i) x‖ := by
  let f : Option ι → E → ℝ := fun o => match o with
    | none => b
    | some i => sublevelCutoff ψ (r i) (d i)
  have hfd : ∀ o, DifferentiableAt ℝ (f o) x := by
    intro o
    cases o with
    | none => exact hb
    | some i =>
      have hdi : DifferentiableAt ℝ (fun y => d i y / r i) x := by
        simpa only [div_eq_mul_inv] using (hd i).mul_const (r i)⁻¹
      exact (hψ.differentiable (by norm_num)).differentiableAt.comp x hdi
  have hfr : ∀ o, f o x ∈ Set.Icc (0 : ℝ) 1 := by
    intro o
    cases o with
    | none => exact hbrange x
    | some i => exact sublevelCutoff_range ψ hrange (r i) (d i) x
  have h := product_cutoff_fderiv_norm_le f x hfd hfr
  have heq : (fun y => ∏ o, f o y) = goodDomainCutoff ψ r d b := by
    funext y
    simp only [Fintype.prod_option, f, goodDomainCutoff]
  rw [heq] at h
  simp only [Fintype.sum_option, f] at h
  apply h.trans
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun i _ => sublevelCutoff_fderiv_norm_le ψ hψ A hLip (hr i) (d i) (hd i))

theorem goodDomainCutoff_integral_loss_le {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ]
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, 2 ≤ |t| → ψ t = 1) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (d : ι → E → ℝ) (hd : ∀ i, Measurable (d i))
    (b : E → ℝ) (hb : Measurable b) (hbrange : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, 1 - goodDomainCutoff ψ r d b x ∂μ) ≤
      (∫ x, 1 - b x ∂μ) + ∑ i, μ.real {x | |d i x| < 2 * r i} := by
  let f : Option ι → E → ℝ := fun o => match o with
    | none => b
    | some i => sublevelCutoff ψ (r i) (d i)
  have hfm : ∀ o, Measurable (f o) := by
    intro o
    cases o with
    | none => exact hb
    | some i => exact hψ.comp ((hd i).div_const (r i))
  have hfr : ∀ o y, f o y ∈ Set.Icc (0 : ℝ) 1 := by
    intro o y
    cases o with
    | none => exact hbrange y
    | some i => exact sublevelCutoff_range ψ hrange (r i) (d i) y
  have h := product_cutoff_integral_loss_le μ f hfm hfr
  simp only [Fintype.prod_option, Fintype.sum_option, f] at h
  change (∫ x, 1 - goodDomainCutoff ψ r d b x ∂μ) ≤ _ at h
  apply h.trans
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun i _ => sublevelCutoff_integral_loss_le μ ψ hψ hrange hone
    (hr i) (d i) (hd i))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def sublevelCutoffProduct {J E : Type*} [Fintype J]
    (ψ : ℝ → ℝ) (κ : J → ℝ) (d : J → E → ℝ) (x : E) : ℝ :=
  ∏ i, sublevelCutoff ψ (κ i) (d i) x

theorem sublevelCutoffProduct_range {J E : Type*} [Fintype J]
    (ψ : ℝ → ℝ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (κ : J → ℝ) (d : J → E → ℝ) (x : E) :
    sublevelCutoffProduct ψ κ d x ∈ Set.Icc (0 : ℝ) 1 :=
  product_cutoff_range _ (fun i => sublevelCutoff_range ψ hrange (κ i) (d i) x)

theorem sublevelCutoffProduct_smooth {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (κ : J → ℝ)
    (d : J → E → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) :
    ContDiff ℝ ∞ (sublevelCutoffProduct ψ κ d) :=
  contDiff_prod (fun i _ => contDiff_sublevelCutoff ψ hψ (κ i) (d i) (hd i))

theorem sublevelCutoffProduct_fderiv_norm_le {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (A : ℝ≥0) (hLip : LipschitzWith A ψ) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (d : J → E → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) (x : E) :
    ‖fderiv ℝ (sublevelCutoffProduct ψ κ d) x‖ ≤
      ∑ i, ((A : ℝ) / κ i) * ‖fderiv ℝ (d i) x‖ := by
  have h := product_cutoff_fderiv_norm_le (fun i => sublevelCutoff ψ (κ i) (d i)) x
    (fun i => ((contDiff_sublevelCutoff ψ hψ (κ i) (d i) (hd i)).differentiable
      (by norm_num)).differentiableAt)
    (fun i => sublevelCutoff_range ψ hrange (κ i) (d i) x)
  exact h.trans (Finset.sum_le_sum (fun i _ => sublevelCutoff_fderiv_norm_le ψ hψ A hLip
    (hκ i) (d i) ((hd i).differentiable (by norm_num)).differentiableAt))

theorem sublevelCutoffProduct_integral_loss_le {J E : Type*} [Fintype J] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (κ : J → ℝ) (hκ : ∀ i, 0 < κ i) (d : J → E → ℝ) (hd : ∀ i, Measurable (d i)) :
    (∫ x, 1 - sublevelCutoffProduct ψ κ d x ∂μ) ≤
      ∑ i, μ.real {x | |d i x| < 2 * κ i} := by
  have h := product_cutoff_integral_loss_le μ (fun i => sublevelCutoff ψ (κ i) (d i))
    (fun i => hψ.comp ((hd i).div_const (κ i)))
    (fun i => sublevelCutoff_range ψ hrange (κ i) (d i))
  exact h.trans (Finset.sum_le_sum (fun i _ => sublevelCutoff_integral_loss_le μ ψ hψ
    hrange hone (hκ i) (d i) (hd i)))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Topology

theorem indicator_eventuallyEq_on_open {X Y : Type*} [TopologicalSpace X] [Zero Y]
    {s : Set X} (hs : IsOpen s) (f : X → Y) {x : X} (hx : x ∈ s) :
    s.indicator f =ᶠ[𝓝 x] f := by
  filter_upwards [hs.mem_nhds hx] with y hy
  exact Set.indicator_of_mem hy f

theorem indicator_measurable_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Zero Y] {s : Set X} (hs : MeasurableSet s)
    (f : X → Y) (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  exact hf.measurable_piecewise continuousOn_const hs

theorem integral_indicator_weight_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (f g : X → ℝ) :
    (∫ x, s.indicator f x * g x ∂μ) = ∫ x in s, f x * g x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ s <;> simp [hx]

theorem integral_indicator_weight_image {X Y : Type*} [MeasurableSpace X] [Zero Y]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (ρ : X → ℝ) (F : X → Y) (φ : Y → ℝ) :
    (∫ x, s.indicator ρ x * φ (s.indicator F x) ∂μ) = ∫ x in s, ρ x * φ (F x) ∂μ := by
  rw [integral_indicator_weight_mul μ hs]
  apply setIntegral_congr_fun hs
  intro x hx
  change ρ x * φ (s.indicator F x) = ρ x * φ (F x)
  rw [Set.indicator_of_mem hx]

theorem weighted_selectedInverse_indicator_eq
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {s : Set (κ → ℝ)} (hs : IsOpen s) (w : (κ → ℝ) → ℝ) (hws : tsupport w ⊆ s)
    (U : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (i : ι) (j : κ) :
    (fun x => w x * selectedInverseField (s.indicator U) J i j x) =
      (fun x => w x * selectedInverseField U J i j x) := by
  funext x
  by_cases hx : w x = 0
  · simp only [hx, zero_mul]
  · have hEq := indicator_eventuallyEq_on_open hs U (hws (subset_tsupport w hx))
    simp only [selectedInverseField, selectedDerivative, hEq.fderiv_eq]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem exists_good_domain_cutoff :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ {ι E : Type*} [Fintype ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsFiniteMeasure μ]
      (Ω : Set E) (b : E → ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x, b x ∈ Set.Icc (0 : ℝ) 1) → tsupport b ⊆ Ω →
      ∀ (r : ι → ℝ), (∀ i, 0 < r i) →
      ∀ (d : ι → E → ℝ), (∀ i, ContDiff ℝ ∞ (d i)) →
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
        tsupport χ ⊆ Ω ∩ {x | ∀ i, r i ≤ |d i x|} ∧
        (∀ x, b x = 1 → (∀ i, 2 * r i ≤ |d i x|) → χ x = 1) ∧
        (∀ x, ‖fderiv ℝ χ x‖ ≤ ‖fderiv ℝ b x‖ +
          ∑ i, ((A : ℝ) / r i) * ‖fderiv ℝ (d i) x‖) ∧
        (∫ x, 1 - χ x ∂μ) ≤ (∫ x, 1 - b x ∂μ) +
          ∑ i, μ.real {x | |d i x| < 2 * r i} := by
  obtain ⟨A, hA, ψ, hs, hrange, hzero, hone, hLip⟩ := exists_smooth_sublevel_cutoff
  refine ⟨A, hA, ?_⟩
  intro ι E _ _ _ _ _ μ _ Ω b hb hbc hbr hbs r hr d hd
  refine ⟨goodDomainCutoff ψ r d b, goodDomainCutoff_smooth ψ hs r d hd b hb,
    goodDomainCutoff_compact ψ r d b hbc, goodDomainCutoff_range ψ hrange r d b hbr,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := goodDomainCutoff_tsupport_subset ψ hzero r hr d (fun i => (hd i).continuous) b hx
    exact ⟨hbs h.1, h.2⟩
  · intro x hbx hdx
    exact goodDomainCutoff_eq_one ψ hone r hr d b hbx hdx
  · intro x
    exact goodDomainCutoff_fderiv_norm_le ψ hs hrange A hLip r hr d b hbr
      (fun i => ((hd i).differentiable (by norm_num)).differentiableAt)
      ((hb.differentiable (by norm_num)).differentiableAt)
  · exact goodDomainCutoff_integral_loss_le μ ψ hs.continuous.measurable hrange hone r hr d
      (fun i => (hd i).continuous.measurable) b hb.continuous.measurable hbr

theorem supported_density_cutoff_weight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (ρ χ : E → ℝ)
    (hρ : ContDiffOn ℝ 1 ρ Ω) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ContDiff ℝ 1 (fun x => Ω.indicator ρ x * χ x) ∧
      HasCompactSupport (fun x => Ω.indicator ρ x * χ x) ∧
      tsupport (fun x => Ω.indicator ρ x * χ x) ⊆ Ω := by
  have hl : ∀ x ∈ tsupport χ, ContDiffAt ℝ 1 (Ω.indicator ρ) x := by
    intro x hx
    exact (hρ.contDiffAt (hΩ.mem_nhds (hs hx))).congr_of_eventuallyEq
      (indicator_eventuallyEq_on_open hΩ ρ (hs hx))
  refine ⟨?_, hc.mul_left, tsupport_mul_subset_right.trans hs⟩
  have h := contDiff_mul_of_local_right hχ hl
  simpa only [mul_comm] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem open_domain_image_comparison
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
    (B : ℝ≥0) (hdiv : ∀ t i, (∫ x in Ω, |coordinateDivergence
      (fun j x => (Ω.indicator ρ x * χ x) * selectedInverseField (F t) J i j x) x|) ≤ B)
    {ε η : ℝ} (hε : 0 ≤ ε) (hcut : (∫ x in Ω, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, Ω.indicator ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x in Ω, ρ x * φ (F 0 x)) - ∫ x in Ω, ρ x * φ (F 1 x)| ≤
      2 * η + 2 * (Fintype.card ι : ℝ) * B * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
  let r := Ω.indicator ρ
  let w := fun x => r x * χ x
  let G := fun t : Fin 2 => Ω.indicator (F t)
  have hr : Measurable r := hρ.indicator hΩ.measurableSet
  have hri : Integrable r := (integrable_indicator_iff hΩ.measurableSet).mpr hρi
  have hr0 (x : κ → ℝ) : 0 ≤ r x := by
    by_cases hx : x ∈ Ω
    · change 0 ≤ Ω.indicator ρ x
      rw [Set.indicator_of_mem hx]
      exact hρ0 x hx
    · simp only [r, Set.indicator_of_notMem hx, le_refl]
  have hrmass : (∫ x, r x) = 1 := by rw [integral_indicator hΩ.measurableSet, hρmass]
  have hGm (t : Fin 2) : Measurable (G t) :=
    indicator_measurable_of_continuousOn hΩ.measurableSet (F t) (hF t).continuousOn
  have hGl (t : Fin 2) (x : κ → ℝ) (hx : x ∈ tsupport w) : ContDiffAt ℝ 2 (G t) x :=
    ((hF t).contDiffAt (hΩ.mem_nhds (hwsΩ hx))).congr_of_eventuallyEq
      (indicator_eventuallyEq_on_open hΩ (F t) (hwsΩ hx))
  have hGi (t : Fin 2) (x : κ → ℝ) (hx : x ∈ tsupport w) :
      (selectedDerivative (G t) J x).IsInvertible := by
    have heq := indicator_eventuallyEq_on_open hΩ (F t) (hwsΩ hx)
    simpa only [G, selectedDerivative, heq.fderiv_eq] using hinv t x hx
  have hGdiv (t : Fin 2) (i : ι) :
      (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField (G t) J i j x) x|) ≤ B := by
    have heq : (fun j x => w x * selectedInverseField (G t) J i j x) =
        (fun j x => w x * selectedInverseField (F t) J i j x) := by
      funext j
      exact weighted_selectedInverse_indicator_eq hΩ w hwsΩ (F t) J i j
    rw [heq, integral_abs_divergence_eq_setIntegral
      (fun j x => w x * selectedInverseField (F t) J i j x) w
      (fun j => tsupport_smul_subset_left w (selectedInverseField (F t) J i j)) hwsΩ]
    exact hdiv t i
  have hcut' : (∫ x, r x * (1 - χ x)) ≤ η := by
    rw [integral_indicator_weight_mul volume hΩ.measurableSet]
    exact hcut
  have hclose' (x : κ → ℝ) (hx : w x ≠ 0) : dist (G 0 x) (G 1 x) ≤ ε := by
    have hxΩ := hwsΩ (subset_tsupport w hx)
    simpa only [G, Set.indicator_of_mem hxΩ] using hclose x hx
  have h := local_selected_inverse_image_comparison r χ hr hri hr0 hrmass hχ hχ01 hw hws
    G hGm hGl J hGi B hGdiv hε hcut' hclose' δ hδ φ hφ hbound
  change |(∫ x, Ω.indicator ρ x * φ (Ω.indicator (F 0) x)) -
    ∫ x, Ω.indicator ρ x * φ (Ω.indicator (F 1) x)| ≤ _ at h
  rw [integral_indicator_weight_image volume hΩ.measurableSet,
    integral_indicator_weight_image volume hΩ.measurableSet] at h
  exact h

theorem open_domain_image_comparison_sqrt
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
    (B : ℝ≥0) (hB : 0 < (B : ℝ)) (hdiv : ∀ t i, (∫ x in Ω, |coordinateDivergence
      (fun j x => (Ω.indicator ρ x * χ x) * selectedInverseField (F t) J i j x) x|) ≤ B)
    {ε η : ℝ} (hε : 0 < ε) (hcut : (∫ x in Ω, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, Ω.indicator ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x in Ω, ρ x * φ (F 0 x)) - ∫ x in Ω, ρ x * φ (F 1 x)| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by
  have h := open_domain_image_comparison Ω hΩ ρ χ hρ hρi hρ0 hρmass hχ hχ01 hw hws hwsΩ F hF J
    hinv B hdiv hε.le hcut hclose (Real.sqrt (ε / (B : ℝ)))
    (Real.sqrt_pos.mpr (div_pos hε hB)) φ hφ hbound
  apply h.trans_eq
  have hbal := sqrt_smoothing_balance hB hε
  calc
    2 * η + 2 * (Fintype.card ι : ℝ) * B * Real.sqrt (ε / (B : ℝ)) +
        2 * (Fintype.card ι : ℝ) * ε / Real.sqrt (ε / (B : ℝ)) =
      2 * η + 2 * (Fintype.card ι : ℝ) *
        ((B : ℝ) * Real.sqrt (ε / (B : ℝ)) + ε / Real.sqrt (ε / (B : ℝ))) := by ring
    _ = 2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by rw [hbal]; ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem exists_bounded_inequality_good_cutoff :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∃ B : ℝ≥0, 1 ≤ B ∧
      ∀ {I J E : Type*} [Fintype I] [Fintype J]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
      (d : I → E → ℝ), (∀ i, ContDiff ℝ ∞ (d i)) →
      Bornology.IsBounded (positiveInequalityDomain d) →
      ∀ (r : I → ℝ), (∀ i, 0 < r i) →
      ∀ (p : J → E → ℝ), (∀ j, ContDiff ℝ ∞ (p j)) →
      ∀ (κ : J → ℝ), (∀ j, 0 < κ j) →
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
        tsupport χ ⊆ positiveInequalityDomain d ∩ {x | ∀ j, κ j ≤ |p j x|} ∧
        (∀ x, (∀ i, 2 * r i ≤ d i x) → (∀ j, 2 * κ j ≤ |p j x|) → χ x = 1) ∧
        (∀ x, ‖fderiv ℝ χ x‖ ≤
          (∑ i, ((A : ℝ) / r i) * ‖fderiv ℝ (d i) x‖) +
          ∑ j, ((B : ℝ) / κ j) * ‖fderiv ℝ (p j) x‖) ∧
        (∫ x, 1 - χ x ∂μ) ≤
          (∑ i, μ.real {x | d i x < 2 * r i}) + ∑ j, μ.real {x | |p j x| < 2 * κ j} := by
  obtain ⟨A, hA, hLip⟩ := exists_smoothTransition_lipschitz
  obtain ⟨B, hB, hgood⟩ := exists_good_domain_cutoff
  refine ⟨A, hA, B, hB, ?_⟩
  intro I J E _ _ _ _ _ _ _ μ _ d hd hbounded r hr p hp κ hκ
  let b := inequalityBoundaryCutoff r d
  have hdc : ∀ i, Continuous (d i) := fun i => (hd i).continuous
  obtain ⟨χ, hs, hcomp, hrange, hsupp, hone, hder, hloss⟩ := hgood μ
    (positiveInequalityDomain d) b (inequalityBoundaryCutoff_smooth r d hd)
    (inequalityBoundaryCutoff_compact r hr d hdc hbounded) (inequalityBoundaryCutoff_range r d)
    (inequalityBoundaryCutoff_tsupport_domain r hr d hdc) κ hκ p hp
  refine ⟨χ, hs, hcomp, hrange, hsupp, ?_, ?_, ?_⟩
  · intro x hx hpx
    exact hone x (inequalityBoundaryCutoff_eq_one r hr d hx) hpx
  · intro x
    exact (hder x).trans (add_le_add (inequalityBoundaryCutoff_fderiv_norm_le A hLip r hr d hd x) le_rfl)
  · exact hloss.trans (add_le_add (inequalityBoundaryCutoff_integral_loss_le μ r hr d
      (fun i => (hd i).continuous.measurable)) le_rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RestrictedComplexChartDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem realDensityMeasure_indicator {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {S : Set X} (hS : MeasurableSet S) :
    realDensityMeasure μ (S.indicator f) = (realDensityMeasure μ f).restrict S := by
  have he : (fun x => ENNReal.ofReal (S.indicator f x)) =
      S.indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  unfold realDensityMeasure
  rw [he, withDensity_indicator hS, restrict_withDensity hS]

theorem realDensityMeasure_eq_indicator_of_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {S : Set X} (hS : MeasurableSet S)
    (hf : ∀ᵐ x ∂realDensityMeasure μ f, x ∈ S) :
    realDensityMeasure μ f = realDensityMeasure μ (S.indicator f) := by
  rw [realDensityMeasure_indicator μ f hS, Measure.restrict_eq_self_of_ae_mem hf]

theorem mappedDensity_restrict_to_source_support {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (F : X → Y) (hF : Measurable F) (f : Y → ℝ)
    (hlaw : μ.map F = realDensityMeasure ν f)
    {S : Set Y} (hS : MeasurableSet S) (hs : ∀ᵐ x ∂μ, F x ∈ S) :
    μ.map F = realDensityMeasure ν (S.indicator f) := by
  refine hlaw.trans (realDensityMeasure_eq_indicator_of_ae ν f hS ?_)
  rw [← hlaw]
  exact (ae_map_iff hF.aemeasurable hS).mpr hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def restrictedChartDensity (q : X → Y) (S : Set X) (c : ℝ)
    (f : X → ℝ) : Y → ℝ :=
  embeddingDensity (fun x : S => q x.val) c (fun x => f x.val)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem restrictedChartDensity_apply (q : X → Y) (S : Set X) (c : ℝ) (f : X → ℝ)
    (hinj : Set.InjOn q S) {x : X} (hx : x ∈ S) :
    restrictedChartDensity q S c f (q x) = c * f x :=
  embeddingDensity_apply _ (fun a b h => Subtype.ext (hinj a.property b.property h)) c _ ⟨x,hx⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem restrictedChartDensity_zero (q : X → Y) (S : Set X) (c : ℝ) (f : X → ℝ)
    {y : Y} (hy : y ∉ q '' S) : restrictedChartDensity q S c f y = 0 := by
  apply embeddingDensity_zero
  rintro ⟨x, rfl⟩
  exact hy ⟨x.val, x.property, rfl⟩

theorem subtype_density_map (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (f : X → ℝ) (hf : ∀ x ∉ S, f x = 0) :
    Measure.map ((↑) : S → X)
      (realDensityMeasure (Measure.comap ((↑) : S → X) μ) (fun x => f x.val)) =
      realDensityMeasure μ f := by
  have hmap : Measure.map ((↑) : S → X) (Measure.comap ((↑) : S → X) μ) =
      ENNReal.ofReal (1 : ℝ) • μ.restrict (Set.range ((↑) : S → X)) := by
    simpa only [ENNReal.ofReal_one, one_smul, Subtype.range_coe] using map_comap_subtype_coe hS μ
  have h := embeddingDensity_law ((↑) : S → X) (MeasurableEmbedding.subtype_coe hS)
    (Measure.comap ((↑) : S → X) μ) μ zero_le_one hmap (fun x => f x.val)
  have he : embeddingDensity ((↑) : S → X) 1 (fun x => f x.val) = f := by
    funext x
    by_cases hx : x ∈ S
    · have hi := embeddingDensity_apply ((↑) : S → X) Subtype.coe_injective 1 (fun x => f x.val) ⟨x,hx⟩
      simpa only [one_mul] using hi
    · rw [embeddingDensity_zero _ _ _ x (by simpa only [Subtype.range_coe] using hx), hf x hx]
  rwa [he] at h

theorem restrictedChartDensity_law (q : X → Y) (hq : Measurable q)
    {S : Set X} (hS : MeasurableSet S)
    (he : MeasurableEmbedding (fun x : S => q x.val))
    (μ : Measure X) (ν : Measure Y) {c : ℝ} (hc : 0 ≤ c)
    (hmap : Measure.map q (μ.restrict S) = ENNReal.ofReal c • ν.restrict (q '' S))
    (f : X → ℝ) (hf : ∀ x ∉ S, f x = 0) :
    Measure.map q (realDensityMeasure μ f) = realDensityMeasure ν (restrictedChartDensity q S c f) := by
  let μS := Measure.comap ((↑) : S → X) μ
  have hrange : Set.range (fun x : S => q x.val) = q '' S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x,hx⟩, rfl⟩
  have hm : Measure.map (fun x : S => q x.val) μS =
      ENNReal.ofReal c • ν.restrict (Set.range (fun x : S => q x.val)) := by
    rw [hrange]
    change Measure.map (q ∘ ((↑) : S → X)) μS = _
    rw [← Measure.map_map hq measurable_subtype_coe]
    change Measure.map q (Measure.map ((↑) : S → X) (Measure.comap ((↑) : S → X) μ)) = _
    rw [map_comap_subtype_coe hS μ, hmap]
  rw [← subtype_density_map μ hS f hf, Measure.map_map hq measurable_subtype_coe]
  exact embeddingDensity_law _ he μS ν hc hm _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem continuousDensity_zero_off_closed {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {S : Set X} (hS : IsClosed S) (hs : ∀ᵐ x ∂realDensityMeasure μ f, x ∈ S) :
    ∀ x ∉ S, f x = 0 := by
  have hm := realDensityMeasure_eq_indicator_of_ae μ f hS.measurableSet hs
  have hi : Measurable (S.indicator f) := hf.measurable.indicator hS.measurableSet
  have h := (withDensity_eq_iff_of_sigmaFinite
    hf.measurable.ennreal_ofReal.aemeasurable hi.ennreal_ofReal.aemeasurable).mp hm
  have he : f =ᵐ[μ.restrict Sᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hS.measurableSet.compl] with x hx hxS
    rw [Set.indicator_of_notMem hxS, ENNReal.ofReal_zero] at hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hf0 x)
  have hall := Measure.eqOn_open_of_ae_eq he hS.isOpen_compl hf.continuousOn continuousOn_const
  exact fun x hx => hall hx

theorem continuousDensity_zero_off_mapped_compact {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure X) (ν : Measure Y) [SigmaFinite ν] [ν.IsOpenPosMeasure]
    (q : X → Y) (hq : Continuous q) {S : Set X} (hS : IsCompact S)
    (hs : ∀ᵐ x ∂ρ, x ∈ S) (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (hlaw : ρ.map q = realDensityMeasure ν f) :
    ∀ y ∉ q '' S, f y = 0 := by
  apply continuousDensity_zero_off_closed ν f hf hf0 (hS.image hq).isClosed
  rw [← hlaw]
  apply (ae_map_iff hq.measurable.aemeasurable (hS.image hq).isClosed.measurableSet).mpr
  filter_upwards [hs] with x hx
  exact ⟨x, hx, rfl⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Set

theorem continuousDensity_open_chart {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] (ν : Measure Y) [SigmaFinite ν]
    (q : X → Y) (hq : Continuous q) {S : Set X} (hS : IsOpen S)
    (he : MeasurableEmbedding (fun x : S => q x.val))
    (hmap : (μ.restrict S).map q = ν.restrict (q '' S))
    (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (g : Y → ℝ) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hlaw : realDensityMeasure ν g = realDensityMeasure ν (restrictedChartDensity q S 1 f)) :
    EqOn (g ∘ q) f S := by
  let density := restrictedChartDensity q S 1 f
  have hd : Measurable density :=
    embeddingDensity_measurable _ he 1 _ (hf.measurable.comp measurable_subtype_coe)
  have hd0 : ∀ y, 0 ≤ density y :=
    embeddingDensity_nonneg _ he.injective zero_le_one _ (fun x => hf0 x.val)
  have hae : g =ᵐ[ν] density := by
    have h := (withDensity_eq_iff_of_sigmaFinite
      hg.measurable.ennreal_ofReal.aemeasurable hd.ennreal_ofReal.aemeasurable).mp hlaw
    filter_upwards [h] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (hg0 y) (hd0 y)).mp hy
  have hqp : MeasureTheory.QuasiMeasurePreserving q (μ.restrict S) ν :=
    ⟨hq.measurable.aemeasurable, by rw [hmap]; exact Measure.absolutelyContinuous_restrict⟩
  have hpoint : g ∘ q =ᵐ[μ.restrict S] f := by
    filter_upwards [hqp.ae_eq_comp hae, ae_restrict_mem hS.measurableSet] with x hx hxS
    have hinj : InjOn q S := fun a ha b hb hab =>
      congrArg Subtype.val (he.injective (show q (⟨a, ha⟩ : S).val = q (⟨b, hb⟩ : S).val from hab))
    refine hx.trans ?_
    change restrictedChartDensity q S 1 f (q x) = f x
    rw [restrictedChartDensity_apply q S 1 f hinj hxS, one_mul]
  exact Measure.eqOn_open_of_ae_eq hpoint hS (hg.comp hq).continuousOn hf.continuousOn

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem realDensityMeasure_lintegral_of_map (μ : Measure X) (ν : Measure Y)
    (q : X → Y) (hq : Measurable q) (f : X → ℝ) (g : Y → ℝ)
    (hlaw : Measure.map q (realDensityMeasure μ f) = realDensityMeasure ν g) :
    (∫⁻ y, ENNReal.ofReal (g y) ∂ν) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h := congrArg (fun ρ : Measure Y => ρ Set.univ) hlaw
  rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ] at h
  simpa only [realDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h.symm

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem restrictedChartDensity_indicator (q : X → Y) (S : Set X) (c : ℝ) (f : X → ℝ) :
    restrictedChartDensity q S c (S.indicator f) = restrictedChartDensity q S c f := by
  unfold restrictedChartDensity
  congr 1
  funext x
  exact indicator_of_mem x.property f

theorem restrictedChartDensity_measurable (q : X → Y) {S : Set X}
    (he : MeasurableEmbedding (fun x : S => q x.val)) (c : ℝ)
    (f : X → ℝ) (hf : Measurable f) :
    Measurable (restrictedChartDensity q S c f) :=
  embeddingDensity_measurable _ he c _ (hf.comp measurable_subtype_coe)

theorem restrictedChartDensity_lintegral (q : X → Y) (hq : Measurable q)
    {S : Set X} (hS : MeasurableSet S)
    (he : MeasurableEmbedding (fun x : S => q x.val))
    (μ : Measure X) (ν : Measure Y)
    (hmap : Measure.map q (μ.restrict S) = ν.restrict (q '' S)) (f : X → ℝ) :
    (∫⁻ y, ENNReal.ofReal (restrictedChartDensity q S 1 f y) ∂ν) =
      ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ := by
  have hind : restrictedChartDensity q S 1 (S.indicator f) =
      restrictedChartDensity q S 1 f := by
    unfold restrictedChartDensity
    congr 1
    funext x
    exact indicator_of_mem x.property f
  have hlaw := restrictedChartDensity_law q hq hS he μ ν zero_le_one
    (by simpa only [ENNReal.ofReal_one, one_smul] using hmap) (S.indicator f)
    (fun x hx => indicator_of_notMem hx f)
  rw [hind, realDensityMeasure_indicator μ f hS] at hlaw
  have hm := congrArg (fun ρ : Measure Y => ρ Set.univ) hlaw
  rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hm
  simpa only [realDensityMeasure, withDensity_apply _ hS,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hm.symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {X Y : Type*}

noncomputable def restrictedComplexChartDensity (q : X → Y) (S : Set X) (c : ℝ)
    (f : X → ℂ) : Y → ℂ :=
  fun y => (c : ℂ) * Function.extend (fun x : S => q x.val) (fun x => f x.val) (fun _ => 0) y

theorem restrictedComplexChartDensity_apply (q : X → Y) (S : Set X) (c : ℝ)
    (f : X → ℂ) (hinj : Set.InjOn q S) {x : X} (hx : x ∈ S) :
    restrictedComplexChartDensity q S c f (q x) = (c : ℂ) * f x := by
  have he : Function.Injective (fun x : S => q x.val) := fun a b h => Subtype.ext (hinj a.property b.property h)
  exact congrArg (fun z : ℂ => (c : ℂ) * z) (he.extend_apply (fun x => f x.val) (fun _ => 0) ⟨x, hx⟩)

theorem restrictedComplexChartDensity_zero (q : X → Y) (S : Set X) (c : ℝ)
    (f : X → ℂ) {y : Y} (hy : y ∉ q '' S) :
    restrictedComplexChartDensity q S c f y = 0 := by
  have hy' : y ∉ Set.range (fun x : S => q x.val) := by
    rintro ⟨x, rfl⟩
    exact hy ⟨x.val, x.property, rfl⟩
  simp only [restrictedComplexChartDensity, Function.extend_apply' _ _ _ hy', mul_zero]

theorem restrictedComplexChartDensity_real (q : X → Y) (S : Set X) (c : ℝ)
    (hinj : Set.InjOn q S) (f : X → ℝ) (y : Y) :
    restrictedComplexChartDensity q S c (fun x => (f x : ℂ)) y =
      (restrictedChartDensity q S c f y : ℂ) := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply q S c _ hinj hx,
      restrictedChartDensity_apply q S c f hinj hx, Complex.ofReal_mul]
  · rw [restrictedComplexChartDensity_zero q S c _ hy, restrictedChartDensity_zero q S c f hy,
      Complex.ofReal_zero]

theorem restrictedComplexChartDensity_sum {T : Type*} [Fintype T]
    (q : X → Y) (S : Set X) (c : ℝ) (hinj : Set.InjOn q S)
    (a : T → ℂ) (f : T → X → ℂ) (y : Y) :
    restrictedComplexChartDensity q S c (fun x => ∑ i, a i * f i x) y =
      ∑ i, a i * restrictedComplexChartDensity q S c (f i) y := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    simp_rw [restrictedComplexChartDensity_apply q S c _ hinj hx]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [restrictedComplexChartDensity_zero q S c _ hy, mul_zero, Finset.sum_const_zero]

theorem restrictedComplexChartDensity_norm_sub (q : X → Y) (S : Set X) (c : ℝ)
    (hinj : Set.InjOn q S) (f g : X → ℂ) (y : Y) :
    ‖restrictedComplexChartDensity q S c f y - restrictedComplexChartDensity q S c g y‖ =
      restrictedChartDensity q S |c| (fun x => ‖f x - g x‖) y := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply q S c f hinj hx,
      restrictedComplexChartDensity_apply q S c g hinj hx,
      restrictedChartDensity_apply q S |c| _ hinj hx,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [restrictedComplexChartDensity_zero q S c f hy, restrictedComplexChartDensity_zero q S c g hy,
      sub_self, norm_zero, restrictedChartDensity_zero q S |c| _ hy]

theorem restrictedComplexChartDensity_pointwise_error (q : X → Y) (S : Set X) (c : ℝ)
    (hinj : Set.InjOn q S) (f g : X → ℂ) (envelope : X → ℝ) (ε : ℝ)
    (he : ∀ x ∈ S, ‖f x - g x‖ ≤ ε * envelope x) (y : Y) :
    ‖restrictedComplexChartDensity q S c f y - restrictedComplexChartDensity q S c g y‖ ≤
      ε * restrictedChartDensity q S |c| envelope y := by
  rw [restrictedComplexChartDensity_norm_sub q S c hinj]
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedChartDensity_apply q S |c| _ hinj hx,
      restrictedChartDensity_apply q S |c| _ hinj hx]
    calc
      _ ≤ |c| * (ε * envelope x) := mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)
      _ = _ := by ring
  · rw [restrictedChartDensity_zero q S |c| _ hy, restrictedChartDensity_zero q S |c| _ hy, mul_zero]

end Erdos3

end

section

namespace Erdos3

theorem restrictedComplexChartDensity_re_mul_bounds {X Y : Type*}
    (q : X → Y) (S : Set X) (c : ℝ) (hc : 0 ≤ c) (hinj : Set.InjOn q S)
    (f g : X → ℂ) (lower upper : ℝ)
    (hsource : ∀ x ∈ S, lower * (g x).re ≤ (f x).re ∧ (f x).re ≤ upper * (g x).re)
    (y : Y) :
    lower * (restrictedComplexChartDensity q S c g y).re ≤
        (restrictedComplexChartDensity q S c f y).re ∧
      (restrictedComplexChartDensity q S c f y).re ≤
        upper * (restrictedComplexChartDensity q S c g y).re := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply q S c f hinj hx,
      restrictedComplexChartDensity_apply q S c g hinj hx]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · simpa only [mul_left_comm c lower] using
        mul_le_mul_of_nonneg_left (hsource x hx).1 hc
    · simpa only [mul_left_comm c upper] using
        mul_le_mul_of_nonneg_left (hsource x hx).2 hc
  · rw [restrictedComplexChartDensity_zero q S c f hy,
      restrictedComplexChartDensity_zero q S c g hy]
    simp only [Complex.zero_re, mul_zero, le_refl, and_self]

theorem restrictedComplexChartDensity_scaled_re_mul_bounds {X Y : Type*}
    (q : X → Y) (S : Set X) (c : ℝ) (hc : 0 ≤ c) (hinj : Set.InjOn q S)
    (f g : X → ℂ) (lower upper κ : ℝ) (hκ : 0 ≤ κ)
    (hsource : ∀ x ∈ S, lower * (g x).re ≤ (f x).re ∧ (f x).re ≤ upper * (g x).re)
    (y : Y) :
    lower * ((κ : ℂ) * restrictedComplexChartDensity q S c g y).re ≤
        ((κ : ℂ) * restrictedComplexChartDensity q S c f y).re ∧
      ((κ : ℂ) * restrictedComplexChartDensity q S c f y).re ≤
        upper * ((κ : ℂ) * restrictedComplexChartDensity q S c g y).re := by
  have h := restrictedComplexChartDensity_re_mul_bounds q S c hc hinj f g lower upper hsource y
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · simpa only [mul_left_comm κ lower] using mul_le_mul_of_nonneg_left h.1 hκ
  · simpa only [mul_left_comm κ upper] using mul_le_mul_of_nonneg_left h.2 hκ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.BooleanSamplerMeasurability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem jointBooleanSampler_formula {D α : Type*} [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (x : JointBlockParameter B h α → ℝ) (o : Σ d, O d) :
    jointBooleanSampler h c sets x o = booleanCoefficient
      (fun t => ∑ b : B o.1, c o.1 b * ∏ v : Fin (h o.1),
        ∑ r : Option α, (booleanFeature r t : ℝ) * x ⟨o.1, (b, v, r)⟩) (sets o.1 o.2) := by
  apply booleanSamplerMap_formula

theorem jointBooleanSampler_measurable_comp {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] {B O : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun ω => c ω d b))
    (x : Ω → JointBlockParameter B h α → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => jointBooleanSampler h (c ω) sets (x ω)) := by
  apply Measurable.of_eval
  intro o
  simp_rw [jointBooleanSampler_formula, booleanCoefficient]
  fun_prop

theorem normalizedCoefficientTailValue_measurable_comp {Ω T K Z I α : Type*}
    [MeasurableSpace Ω] [Fintype Z] [Fintype I] [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I) (s : Finset α)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → I → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => normalizedCoefficientTailValue terms weight exponent coefficientIndex inputIndex
      (z ω) (x ω) s) := by
  have he : (fun ω => normalizedCoefficientTailValue terms weight exponent coefficientIndex inputIndex
      (z ω) (x ω) s) = fun ω => MvPolynomial.eval (polynomialParameterPoint 0 (z ω) (x ω))
        (normalizedCoefficientTail terms weight exponent coefficientIndex inputIndex s) :=
    funext (fun ω => (normalizedCoefficientTail_eval _ _ _ _ _ 0 _ _ _).symm)
  rw [he]
  apply (mvPolynomial_contDiff_eval _).continuous.measurable.comp
  apply Measurable.of_eval
  intro j
  rcases j with _ | (j | i)
  · exact measurable_const
  · exact hz j
  · exact hx i

theorem coefficientArraySampler_measurable_comp {Ω D K Z α : Type*}
    [MeasurableSpace Ω] [Fintype D] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O T : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) (t : ℝ)
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun ω => c ω d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → JointBlockParameter B h α → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => coefficientArraySampler h (c ω) sets terms weight exponent
      coefficientIndex inputIndex t (z ω) (x ω)) := by
  apply Measurable.of_eval
  intro o
  exact ((measurable_pi_apply o).comp (jointBooleanSampler_measurable_comp h sets c hc x hx)).add
    (measurable_const.mul (normalizedCoefficientTailValue_measurable_comp (terms o.1) (weight o.1)
      (exponent o.1) (coefficientIndex o.1) inputIndex (sets o.1 o.2) z hz x hx))

theorem jointBooleanSampler_measurable_frozen {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] {B O : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b)) :
    Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      jointBooleanSampler h (c p.1) sets p.2) :=
  jointBooleanSampler_measurable_comp (Ω := Ω × (JointBlockParameter B h α → ℝ)) h sets
    (fun p => c p.1) (fun d b => (hc d b).comp measurable_fst)
    (fun p => p.2) (fun i => (measurable_pi_apply i).comp measurable_snd)

theorem coefficientArraySampler_measurable_frozen {Ω D K Z α : Type*}
    [MeasurableSpace Ω] [Fintype D] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O T : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α) (t : ℝ)
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j)) :
    Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex inputIndex t
        (z p.1) p.2) :=
  coefficientArraySampler_measurable_comp (Ω := Ω × (JointBlockParameter B h α → ℝ))
    h sets terms weight exponent coefficientIndex inputIndex t
    (fun p => c p.1) (fun d b => (hc d b).comp measurable_fst)
    (fun p => z p.1) (fun j => (hz j).comp measurable_fst)
    (fun p => p.2) (fun i => (measurable_pi_apply i).comp measurable_snd)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SlicedProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

theorem uniformCap_log (r : ℝ) (hr : 0 < r) :
    Real.log (uniformCap ι r hr : ℝ) = (Fintype.card ι : ℝ) * Real.log 4 - Real.log r := by
  change Real.log (r⁻¹ * 4 ^ Fintype.card ι) = _
  rw [Real.log_mul (inv_ne_zero hr.ne') (pow_ne_zero _ (by norm_num)), Real.log_inv, Real.log_pow]
  ring

theorem uniformCap_slice_log (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    Real.log (uniformCap ι (c * δ ^ (Fintype.card ι + 1)) (mul_pos hc (pow_pos hδ _)) : ℝ) =
      (Fintype.card ι : ℝ) * Real.log 4 - Real.log c -
        (Fintype.card ι + 1 : ℕ) * Real.log δ := by
  rw [uniformCap_log, Real.log_mul hc.ne' (pow_ne_zero _ hδ.ne'), Real.log_pow]
  ring

theorem fourDensity_with_independent_remainder {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {z : T → ℝ} (hz : Measurable z)
    {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) :
    let f := independentShiftDensity μ z (fourDensity A B C D)
    (∀ x, f x ∈ Set.Icc (0 : ℝ) (pairCap C D)) ∧
      LipschitzWith (pairCapNN hC hD * (2 * pairCapNN hA hB)) f ∧
      Integrable f ∧ (∫ x, f x) = 1 := by
  have hLip := fourDensity_lipschitz hA hB hC hD
  have hm := hLip.continuous.measurable
  have hp := fourDensity_probability_density hA hB hC hD
  have hb := fourDensity_cap hA hB hC hD
  have hn (x : ℝ) : ‖fourDensity A B C D x‖ ≤ pairCap C D := by
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  have hmix := independentShiftDensity_probability_density μ hz hm hp.2.1 hp.1 hp.2.2
  exact ⟨independentShiftDensity_cap μ hz hm hb,
    independentShiftDensity_lipschitz μ hz _ hLip hn, hmix.2.1, hmix.2.2⟩

end Erdos3.SlicedProductBlock

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BlockCubeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def blockCubeFlatten (B F α : Type*) [Fintype B] [Fintype F] [Fintype α] :
    ((B × F) → Option α → ℝ) ≃L[ℝ] (BlockParameter B F α → ℝ) where
  toLinearEquiv :=
    { toFun := fun x z => x (z.1, z.2.1) z.2.2
      invFun := fun a bf r => a (bf.1, bf.2, r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem blockCubeFlatten_apply {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (x : (B × F) → Option α → ℝ) (z : BlockParameter B F α) :
    blockCubeFlatten B F α x z = x (z.1, z.2.1) z.2.2 := rfl

theorem blockCubeFlatten_symm_apply {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (a : BlockParameter B F α → ℝ) (bf : B × F) (r : Option α) :
    (blockCubeFlatten B F α).symm a bf r = a (bf.1, bf.2, r) := rfl

theorem blockCubeFlatten_norm_le_one (B F α : Type*) [Fintype B] [Fintype F] [Fintype α] :
    ‖(blockCubeFlatten B F α).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro z
  exact (norm_le_pi_norm (x (z.1, z.2.1)) z.2.2).trans (norm_le_pi_norm x (z.1, z.2.1))

theorem blockCubeFlatten_symm_norm_le_one (B F α : Type*) [Fintype B] [Fintype F] [Fintype α] :
    ‖(blockCubeFlatten B F α).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro bf
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro r
  exact norm_le_pi_norm a (bf.1, bf.2, r)

theorem blockCubeFlatten_measurePreserving (B F α : Type*) [Fintype B] [Fintype F] [Fintype α] :
    MeasurePreserving (blockCubeFlatten B F α) volume volume := by
  refine ⟨(blockCubeFlatten B F α).continuous.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (blockCubeFlatten B F α).continuous.measurable (MeasurableSet.univ_pi hs)]
  have he : blockCubeFlatten B F α ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun bf : B × F => Set.univ.pi (fun r => s (bf.1, bf.2, r))) := by
    ext x
    constructor
    · intro hx bf _ r _
      exact hx (bf.1, bf.2, r) (Set.mem_univ _)
    · intro hx z _
      exact hx (z.1, z.2.1) (Set.mem_univ _) z.2.2 (Set.mem_univ _)
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type]

theorem blockCubeFlatten_symm_measurePreserving (B F α : Type*) [Fintype B] [Fintype F]
    [Fintype α] : MeasurePreserving (blockCubeFlatten B F α).symm volume volume :=
  (blockCubeFlatten_measurePreserving B F α).symm
    (blockCubeFlatten B F α).toHomeomorph.toMeasurableEquiv

theorem blockCubeFlatten_symm_single {B F α : Type*} [Fintype B] [DecidableEq B]
    [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α]
    (b : B) (f : F) (r : Option α) :
    (blockCubeFlatten B F α).symm (Pi.single (b, f, r) (1 : ℝ)) =
      Pi.single (b, f) (Pi.single r 1) := by
  ext bf r'
  rcases bf with ⟨b', f'⟩
  by_cases hb : b' = b <;> by_cases hf : f' = f <;> by_cases hr : r' = r <;>
    simp [blockCubeFlatten_symm_apply, hb, hf, hr]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarCubeBoundaryLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

noncomputable def scalarCubeProductBoundaryRadius (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] (η : ℝ) : ℝ :=
  η / (scalarCubeBoundaryConstant α * ((Fintype.card ι : ℝ) + 1))

theorem scalarCubeProductBoundaryRadius_pos (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] {η : ℝ} (hη : 0 < η) : 0 < scalarCubeProductBoundaryRadius ι α η :=
  div_pos hη (mul_pos (scalarCubeBoundaryConstant_pos α) (by positivity))

theorem scalarCubeProductBoundaryRadius_loss (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] {η : ℝ} (hη : 0 < η) :
    scalarCubeBoundaryConstant α * ∑ _i : ι, scalarCubeProductBoundaryRadius ι α η ≤ η := by
  have hC := scalarCubeBoundaryConstant_pos α
  have hm : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have he : scalarCubeBoundaryConstant α *
      ((Fintype.card ι : ℝ) * scalarCubeProductBoundaryRadius ι α η) =
      η * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
    unfold scalarCubeProductBoundaryRadius
    field_simp
  rw [he]
  apply (div_le_iff₀ hm).mpr
  nlinarith

noncomputable def scalarCubeProductDerivativeConstant (α : Type*) [Fintype α]
    [DecidableEq α] (A : ℝ≥0) : ℝ :=
  ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * A *
    scalarCubeBoundaryConstant α

theorem scalarCubeProductBoundaryRadius_derivative (ι α : Type*) [Fintype ι] [Fintype α]
    [DecidableEq α] (A : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    (∑ _i : ι, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * A /
      scalarCubeProductBoundaryRadius ι α η) ≤
      scalarCubeProductDerivativeConstant α A * ((Fintype.card ι : ℝ) + 1) ^ 2 / η := by
  have hC := scalarCubeBoundaryConstant_pos α
  have hm : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have he : (∑ _i : ι, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * A /
      scalarCubeProductBoundaryRadius ι α η) =
      scalarCubeProductDerivativeConstant α A * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) + 1) / η := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      scalarCubeProductBoundaryRadius, scalarCubeProductDerivativeConstant]
    field_simp
  rw [he]
  have hB : 0 ≤ scalarCubeProductDerivativeConstant α A := by
    unfold scalarCubeProductDerivativeConstant
    positivity
  apply div_le_div_of_nonneg_right _ hη.le
  have h := mul_le_mul_of_nonneg_left
    (show (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) ≤
      ((Fintype.card ι : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) hB
  simpa only [mul_assoc] using h

theorem exists_scalarCubeProductWeight_with_error (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : (ι → Option α → ℝ) → ℝ,
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ tsupport w ⊆ scalarCubeProductDomain ι α ∧
      (∀ x, 0 ≤ w x) ∧ 1 - η ≤ (∫ x, w x) ∧ (∫ x, |w x|) ≤ 1 ∧
      (∑ i, ∑ j : Option α, ∫ x, |fderiv ℝ w x (Pi.single i (Pi.single j 1))|) ≤
        scalarCubeProductDerivativeConstant α A * ((Fintype.card ι : ℝ) + 1) ^ 2 / η := by
  let r : ι → ℝ := fun _ => scalarCubeProductBoundaryRadius ι α η
  have hr : ∀ i, 0 < r i := fun _ => scalarCubeProductBoundaryRadius_pos ι α hη
  have hs := scalarCubeProductWeight_spec (α := α) r hr
  refine ⟨scalarCubeProductWeight α r, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_,
    hs.2.2.2.2, (scalarCubeProductWeight_derivative_budget r hr A hLip).trans
      (scalarCubeProductBoundaryRadius_derivative ι α A hη)⟩
  have hl := scalarCubeProductWeight_mass_lower (α := α) r hr
  have he := scalarCubeProductBoundaryRadius_loss ι α hη
  exact (sub_le_sub_left he 1).trans hl

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def scalarCubeBoundaryLog (q : ℕ) : ℝ := ((q : ℝ)+1)^2+2*q+2
def scalarCubeDerivativeLog (q : ℕ) (P : ℝ) : ℝ := P+3*q+1+scalarCubeBoundaryLog q

theorem scalarCubeBoundaryConstant_le_exp (I : Type*) [Fintype I] [DecidableEq I] :
    scalarCubeBoundaryConstant I ≤ Real.exp (scalarCubeBoundaryLog (Fintype.card I)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hd := scalarCubeDomainDensity_le_exp I
  have hd0 := (scalarCubeDomainDensity_pos I).le
  unfold scalarCubeBoundaryConstant
  calc
    _ ≤ Real.exp 2*Real.exp (((Fintype.card I : ℝ)+1)^2)*((Real.exp 1)^Fintype.card I)^2 := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold scalarCubeBoundaryLog
      ring

theorem scalarCubeProductBoundaryRadius_inverse_le_exp (J I : Type*)
    [Fintype J] [Fintype I] [DecidableEq I] {η E : ℝ}
    (hη : 0 < η) (hηE : η⁻¹ ≤ Real.exp E) :
    (scalarCubeProductBoundaryRadius J I η)⁻¹ ≤
      Real.exp (scalarCubeBoundaryLog (Fintype.card I)+Fintype.card J+E) := by
  have hC := scalarCubeBoundaryConstant_le_exp I
  have hC0 := (scalarCubeBoundaryConstant_pos I).le
  have hn : (Fintype.card J : ℝ)+1 ≤ Real.exp (Fintype.card J) := Real.add_one_le_exp _
  rw [scalarCubeProductBoundaryRadius, inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp (scalarCubeBoundaryLog (Fintype.card I))*Real.exp (Fintype.card J)*Real.exp E := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]

theorem scalarCubeProductDerivativeConstant_le_exp (I : Type*) [Fintype I] [DecidableEq I]
    (A : ℝ≥0) {P : ℝ} (hA : (A : ℝ) ≤ Real.exp P) :
    scalarCubeProductDerivativeConstant I A ≤ Real.exp (scalarCubeDerivativeLog (Fintype.card I) P) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : (Fintype.card I : ℝ)+1 ≤ Real.exp (Fintype.card I) := Real.add_one_le_exp _
  have hC := scalarCubeBoundaryConstant_le_exp I
  have hC0 := (scalarCubeBoundaryConstant_pos I).le
  unfold scalarCubeProductDerivativeConstant
  push_cast
  calc
    _ ≤ (Real.exp 1*(Real.exp 1)^Fintype.card I)*(Real.exp (Fintype.card I))^2*
        Real.exp P*Real.exp (scalarCubeBoundaryLog (Fintype.card I)) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold scalarCubeDerivativeLog
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RawProductArrayNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {D K Z α : Type*} [Fintype α] [DecidableEq α]
  {B O L : D → Type*} [∀ d, Fintype (B d)]

noncomputable def rawProductArrayValue (h : D → ℕ) (terms : ∀ d, Finset (L d))
    (exponent : ∀ d, L d → K →₀ ℕ) (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant : D → ℝ) (y : K → ℝ) (d : D) : ℝ :=
  constant d + (∑ j, a d j * ∏ v, y (principal d j v)) +
    ∑ n ∈ terms d, b d n * ∏ k ∈ (exponent d n).support, y k ^ exponent d n k

noncomputable def rawProductArrayJet (h : D → ℕ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (L d)) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant Q : D → ℝ)
    (tuple : Finset α → K → ℝ) (o : Σ d, O d) : ℝ :=
  booleanCoefficient (fun vertex => rawProductArrayValue h terms exponent principal a b constant
    (tuple vertex) o.1) (sets o.1 o.2) / Q o.1

noncomputable def scaledPrincipalCoefficient (h : D → ℕ) (Q : D → ℝ) (scale : K → ℝ)
    (principal : ∀ d, B d → Fin (h d) → K) (c : ∀ d, B d → ℝ) (d : D) (j : B d) : ℝ :=
  Q d * c d j / ∏ v, scale (principal d j v)

noncomputable def scaledTailCoefficient (Q : D → ℝ) (scale : K → ℝ)
    (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (t : ℝ) (z : Z → ℝ) (d : D) (n : L d) : ℝ :=
  Q d * (t * (weight d n * z (coefficientIndex d n))) /
    ∏ k ∈ (exponent d n).support, scale k ^ exponent d n k

noncomputable def scaledProductArrayJet (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d))
    (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K) (coefficientIndex : ∀ d, L d → Z)
    (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (Q : D → ℝ) (scale : K → ℝ) (constant : D → ℝ)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) : (Σ d, O d) → ℝ :=
  rawProductArrayJet h sets terms exponent principal
    (scaledPrincipalCoefficient h Q scale principal c)
    (scaledTailCoefficient Q scale weight exponent coefficientIndex t z)
    (fun d => Q d * constant d) Q (fun vertex k => scale k * normalizedCubeTuple input z x vertex k)

def booleanConstantJet (sets : ∀ d, O d → Finset α) (constant : D → ℝ) (o : Σ d, O d) : ℝ :=
  if sets o.1 o.2 = ∅ then constant o.1 else 0

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rawProductArrayValue_scaled {D K Z : Type*} {B L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → K →₀ ℕ) (principal : ∀ d, B d → Fin (h d) → K)
    (coefficientIndex : ∀ d, L d → Z) (c : ∀ d, B d → ℝ)
    (Q : D → ℝ) (scale : K → ℝ) (constant : D → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hscale : ∀ k, scale k ≠ 0) (t : ℝ) (z : Z → ℝ) (y : K → ℝ) (d : D) :
    rawProductArrayValue h terms exponent principal (scaledPrincipalCoefficient h Q scale principal c)
      (scaledTailCoefficient Q scale weight exponent coefficientIndex t z)
      (fun d => Q d * constant d) (fun k => scale k * y k) d / Q d =
        constant d + (∑ j, c d j * ∏ v, y (principal d j v)) +
          t * (∑ n ∈ terms d, (weight d n * z (coefficientIndex d n)) *
            ∏ k ∈ (exponent d n).support, y k ^ exponent d n k) := by
  classical
  have hc : (Q d * constant d) / Q d = constant d := by field_simp [hQ d]
  have hp : (∑ j, scaledPrincipalCoefficient h Q scale principal c d j *
      ∏ v, scale (principal d j v) * y (principal d j v)) / Q d =
        ∑ j, c d j * ∏ v, y (principal d j v) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    exact normalizedProductTerm _ _ _ _ (hQ d) (fun v => hscale (principal d j v))
  have ht : (∑ n ∈ terms d, scaledTailCoefficient Q scale weight exponent coefficientIndex t z d n *
      ∏ k ∈ (exponent d n).support, (scale k * y k) ^ exponent d n k) / Q d =
        t * (∑ n ∈ terms d, (weight d n * z (coefficientIndex d n)) *
          ∏ k ∈ (exponent d n).support, y k ^ exponent d n k) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [scaledTailCoefficient, normalizedMonomialTerm _ _ _ _ _ (hQ d) hscale]
    ring
  rw [rawProductArrayValue, add_div, add_div, hc, hp, ht]

theorem scaledProductArrayJet_eq {D K Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K) (coefficientIndex : ∀ d, L d → Z)
    (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (hinput : ∀ d j v r, input (principal d j v) r = .inr ⟨d, j, v, r⟩)
    (Q : D → ℝ) (scale : K → ℝ) (constant : D → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    scaledProductArrayJet h c sets terms weight exponent principal coefficientIndex input Q scale constant t z x =
      booleanConstantJet sets constant + coefficientArraySampler h c sets terms weight exponent coefficientIndex input t z x := by
  classical
  funext o
  unfold scaledProductArrayJet rawProductArrayJet
  rw [← booleanCoefficient_div]
  simp_rw [rawProductArrayValue_scaled h terms weight exponent principal coefficientIndex c Q scale constant hQ hscale]
  rw [booleanCoefficient_add, booleanCoefficient_add, booleanCoefficient_const, booleanCoefficient_const_mul]
  have hp : booleanCoefficient (fun vertex => ∑ j, c o.1 j *
      ∏ v, normalizedCubeTuple input z x vertex (principal o.1 j v)) (sets o.1 o.2) =
        jointBooleanSampler h c sets x o := by
    rw [jointBooleanSampler_formula]
    simp only [normalizedCubeTuple, hinput, Sum.elim_inr]
  rw [hp]
  change (if sets o.1 o.2 = ∅ then constant o.1 else 0) + jointBooleanSampler h c sets x o +
      t * normalizedCoefficientTailValue (terms o.1) (weight o.1) (exponent o.1) (coefficientIndex o.1)
        input z x (sets o.1 o.2) = _
  simp only [Pi.add_apply, booleanConstantJet, coefficientArraySampler, add_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnitBoxInteriorCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem unitBoxMeasure_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e)
      (unitBoxMeasure I) (unitBoxMeasure J) := by
  simpa only [unitBoxMeasure_eq_pi] using
    measurePreserving_piCongrLeft (fun _ : J => unitScalarMeasure) e

theorem unitBoxMeasure_curry (I J : Type*) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ) (unitBoxMeasure (I × J))
      (Measure.pi (fun _ : I => unitBoxMeasure J)) := by
  simpa only [unitBoxMeasure_eq_pi, MeasurableEquiv.symm_symm] using
    (finiteArray_uncurry_measurePreserving (fun (_ : I) (_ : J) => unitScalarMeasure)).symm
      (MeasurableEquiv.curry I J ℝ).symm

theorem unitBoxMeasure_option (I : Type*) [Fintype I] :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ))
      (unitBoxMeasure (Option I)) ((unitBoxMeasure I).prod unitScalarMeasure) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ)).symm
      ((Measure.pi (fun _ : I => unitScalarMeasure)).prod unitScalarMeasure)
      (Measure.pi (fun _ : Option I => unitScalarMeasure)) :=
    ⟨(MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ)).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ : Option I => unitScalarMeasure)⟩
  simpa only [unitBoxMeasure_eq_pi, MeasurableEquiv.symm_symm] using
    h.symm (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ)).symm

theorem unitBoxMeasure_sum (I J : Type*) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ))
      (unitBoxMeasure (I ⊕ J)) ((unitBoxMeasure I).prod (unitBoxMeasure J)) := by
  simpa only [unitBoxMeasure_eq_pi] using
    measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => unitScalarMeasure)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

variable {ι : Type*} [Fintype ι]

def unitBoxFace (j : Bool × ι) (x : ι → ℝ) : ℝ :=
  if j.1 then 1 - x j.2 else x j.2

theorem unitBoxFace_contDiff (j : Bool × ι) : ContDiff ℝ ∞ (unitBoxFace j) := by
  rcases j with ⟨b, i⟩
  cases b
  · change ContDiff ℝ ∞ (fun x : ι → ℝ => x i)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : ι → ℝ => 1 - x i)
    fun_prop

theorem unitBoxFace_lipschitz (j : Bool × ι) : LipschitzWith 1 (unitBoxFace j) := by
  rcases j with ⟨b, i⟩
  cases b
  · exact LipschitzWith.eval i
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [unitBoxFace, ↓reduceIte, NNReal.coe_one, one_mul, dist_sub_left] using
      dist_le_pi_dist x y i

noncomputable def unitBoxInteriorCutoff (r : ℝ) : (ι → ℝ) → ℝ :=
  inequalityBoundaryCutoff (fun _ : Bool × ι => r) unitBoxFace

theorem unitBoxInteriorCutoff_range (r : ℝ) (x : ι → ℝ) :
    unitBoxInteriorCutoff r x ∈ Set.Icc (0 : ℝ) 1 :=
  inequalityBoundaryCutoff_range _ _ _

theorem unitBoxInteriorCutoff_contDiff (r : ℝ) : ContDiff ℝ ∞ (unitBoxInteriorCutoff (ι := ι) r) :=
  inequalityBoundaryCutoff_smooth _ _ unitBoxFace_contDiff

theorem unitBoxInteriorCutoff_tsupport {r : ℝ} (hr : 0 < r)
    {x : ι → ℝ} (hx : x ∈ tsupport (unitBoxInteriorCutoff r)) :
    ∀ i, r ≤ x i ∧ x i ≤ 1 - r := by
  have h := inequalityBoundaryCutoff_tsupport_subset (fun _ : Bool × ι => r)
    (fun _ => hr) unitBoxFace (fun j => (unitBoxFace_contDiff j).continuous) hx
  intro i
  have h0 : r ≤ x i := h (false, i)
  have h1 : r ≤ 1 - x i := h (true, i)
  exact ⟨h0, by linarith⟩

theorem unitBoxInteriorCutoff_support_box {r : ℝ} (hr : 0 < r) :
    tsupport (unitBoxInteriorCutoff (ι := ι) r) ⊆ positiveUnitBox ι := by
  intro x hx i _
  have hi := unitBoxInteriorCutoff_tsupport hr hx i
  exact ⟨hr.trans_le hi.1, hi.2.trans (by linarith)⟩

theorem unitBoxInteriorCutoff_compact {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (unitBoxInteriorCutoff (ι := ι) r) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : ι => r) (fun _ : ι => 1 - r))).of_isClosed_subset
    (isClosed_tsupport _)
  intro x hx
  exact ⟨fun i => (unitBoxInteriorCutoff_tsupport hr hx i).1,
    fun i => (unitBoxInteriorCutoff_tsupport hr hx i).2⟩

theorem unitBoxFace_strip {r : ℝ} (hr : 0 ≤ r) (j : Bool × ι) :
    (unitBoxMeasure ι).real {x | unitBoxFace j x < r} ≤ r := by
  rcases j with ⟨b, i⟩
  have he : (unitBoxMeasure ι).map (Function.eval i) = unitScalarMeasure := by
    rw [unitBoxMeasure_eq_pi]
    exact (measurePreserving_eval (fun _ : ι => unitScalarMeasure) i).map_eq
  cases b
  · change (unitBoxMeasure ι).real ((Function.eval i) ⁻¹' Set.Iio r) ≤ r
    rw [← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iio, he,
      unitScalarMeasure, measureReal_restrict_apply measurableSet_Iio]
    calc
      _ ≤ volume.real (Set.Ioc (0 : ℝ) r) := measureReal_mono (by
        intro t ht
        exact ⟨ht.2.1, ht.1.le⟩) (by simp)
      _ = r := by rw [Real.volume_real_Ioc_of_le hr]; ring
  · let s := {t : ℝ | 1 - t < r}
    have hs : MeasurableSet s := measurableSet_lt (measurable_const.sub measurable_id) measurable_const
    change (unitBoxMeasure ι).real ((Function.eval i) ⁻¹' s) ≤ r
    rw [← map_measureReal_apply (measurable_pi_apply i) hs, he,
      unitScalarMeasure, measureReal_restrict_apply hs]
    calc
      _ ≤ volume.real (Set.Ioc (1 - r) 1) := measureReal_mono (by
        intro t ht
        have h : 1 - t < r := ht.1
        exact ⟨by linarith, ht.2.2⟩) (by simp)
      _ = r := by rw [Real.volume_real_Ioc_of_le (by linarith : 1 - r ≤ 1)]; ring

theorem unitBoxInteriorCutoff_loss {r : ℝ} (hr : 0 < r) :
    (∫ x, 1 - unitBoxInteriorCutoff r x ∂unitBoxMeasure ι) ≤ 4 * Fintype.card ι * r := by
  have h := inequalityBoundaryCutoff_integral_loss_le (unitBoxMeasure ι)
    (fun _ : Bool × ι => r) (fun _ => hr) unitBoxFace
    (fun j => (unitBoxFace_contDiff j).continuous.measurable)
  apply h.trans
  calc
    _ ≤ ∑ _j : Bool × ι, 2 * r := Finset.sum_le_sum (fun j _ => unitBoxFace_strip (by positivity) j)
    _ = _ := by simp [Fintype.card_prod]; ring

theorem unitBoxInteriorCutoff_integral {r : ℝ} (hr : 0 < r) :
    (∫ x : ι → ℝ, unitBoxInteriorCutoff r x) =
      ∫ x, unitBoxInteriorCutoff r x ∂unitBoxMeasure ι := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (unitBoxInteriorCutoff_support_box hr h))

theorem unitBoxInteriorCutoff_mass {r : ℝ} (hr : 0 < r) :
    1 - 4 * Fintype.card ι * r ≤ ∫ x : ι → ℝ, unitBoxInteriorCutoff r x := by
  have hi := cutoff_integrable (unitBoxMeasure ι) (unitBoxInteriorCutoff r)
    (unitBoxInteriorCutoff_contDiff r).continuous.measurable (unitBoxInteriorCutoff_range r)
  have h := unitBoxInteriorCutoff_loss (ι := ι) hr
  rw [integral_sub (integrable_const (1 : ℝ)) hi] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [unitBoxInteriorCutoff_integral hr]
  linarith

theorem unitBoxInteriorCutoff_density {r : ℝ} (hr : 0 < r) :
    realDensityMeasure volume (unitBoxInteriorCutoff (ι := ι) r) =
      realDensityMeasure (unitBoxMeasure ι) (unitBoxInteriorCutoff r) := by
  have hi : (positiveUnitBox ι).indicator (unitBoxInteriorCutoff r) = unitBoxInteriorCutoff r := by
    apply Set.indicator_eq_self.2
    intro x hx
    exact unitBoxInteriorCutoff_support_box hr (subset_tsupport _ hx)
  have h := realDensityMeasure_indicator volume (unitBoxInteriorCutoff r)
    (positiveUnitBox_measurable (ι := ι))
  rw [hi] at h
  exact h.trans (restrict_withDensity (positiveUnitBox_measurable (ι := ι)) _)

theorem unitBoxInteriorCutoff_fderiv_bound (A : ℝ≥0)
    (hA : LipschitzWith A Real.smoothTransition) {r : ℝ} (hr : 0 < r) (x : ι → ℝ) :
    ‖fderiv ℝ (unitBoxInteriorCutoff r) x‖ ≤ 2 * Fintype.card ι * A / r := by
  have h := inequalityBoundaryCutoff_fderiv_norm_le A hA
    (fun _ : Bool × ι => r) (fun _ => hr) unitBoxFace unitBoxFace_contDiff x
  apply h.trans
  calc
    _ ≤ ∑ _j : Bool × ι, (A : ℝ) / r := Finset.sum_le_sum (fun j _ =>
      mul_le_of_le_one_right (div_nonneg A.coe_nonneg hr.le)
        (norm_fderiv_le_of_lipschitz ℝ (unitBoxFace_lipschitz j)))
    _ = _ := by simp [Fintype.card_prod]; ring

theorem unitBoxInteriorCutoff_directional_integral (A : ℝ≥0)
    (hA : LipschitzWith A Real.smoothTransition) {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    (∫ x, |fderiv ℝ (unitBoxInteriorCutoff r) x v|) ≤
      (2 * Fintype.card ι * A / r) * ‖v‖ := by
  let L : ℝ := 2 * Fintype.card ι * A / r
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb (x : ι → ℝ) : |fderiv ℝ (unitBoxInteriorCutoff r) x v| ≤ L * ‖v‖ := by
    exact ((fderiv ℝ (unitBoxInteriorCutoff r) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (unitBoxInteriorCutoff_fderiv_bound A hA hr x) (norm_nonneg v))
  have hm : Measurable (fun x : ι → ℝ => |fderiv ℝ (unitBoxInteriorCutoff r) x v|) :=
    (((unitBoxInteriorCutoff_contDiff r).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).abs.measurable
  have hi : Integrable (fun x : ι → ℝ => |fderiv ℝ (unitBoxInteriorCutoff r) x v|)
      (unitBoxMeasure ι) :=
    (integrable_const (L * ‖v‖)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hb x))
  have he : (∫ x, |fderiv ℝ (unitBoxInteriorCutoff r) x v|) =
      ∫ x, |fderiv ℝ (unitBoxInteriorCutoff r) x v| ∂unitBoxMeasure ι := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (unitBoxInteriorCutoff_support_box hr h))]
    simp
  rw [he]
  have h := integral_mono hi (integrable_const (L * ‖v‖)) hb
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem unitBoxInteriorCutoff_derivative_budget [DecidableEq ι] (A : ℝ≥0)
    (hA : LipschitzWith A Real.smoothTransition) {r : ℝ} (hr : 0 < r) :
    (∑ j : ι, ∫ x, |fderiv ℝ (unitBoxInteriorCutoff r) x (Pi.single j 1)|) ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * A / r := by
  calc
    _ ≤ ∑ _j : ι, 2 * Fintype.card ι * A / r := Finset.sum_le_sum (fun j _ => by
      simpa only [Pi.norm_single, norm_one, mul_one] using
        unitBoxInteriorCutoff_directional_integral A hA hr (Pi.single j 1))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SpatialProductDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {P T : Type*} [MeasurableSpace P] [MeasurableSpace T]

theorem affinePairDensity_measurable_family (μ : Measure T) [SFinite μ]
    (a b c : P → T → ℝ) (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun p : P × ℝ => affinePairDensity μ (a p.1) (b p.1) (c p.1) p.2) := by
  have hm : Measurable (fun q : (P × ℝ) × (T × ℝ) => (q.1.1, q.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hA := ha.comp hm
  have hB := hb.comp hm
  have hC := hc.comp hm
  have hwidth : Measurable (fun q : (P × ℝ) × (T × ℝ) =>
      max |a q.1.1 q.2.1| |b q.1.1 q.2.1|) := hA.abs.max hB.abs
  have hshift : Measurable (fun q : (P × ℝ) × (T × ℝ) =>
      c q.1.1 q.2.1 + min 0 (a q.1.1 q.2.1) + min 0 (b q.1.1 q.2.1) +
        min |a q.1.1 q.2.1| |b q.1.1 q.2.1| * q.2.2) :=
    ((hC.add (measurable_const.min hA)).add (measurable_const.min hB)).add
      ((hA.abs.min hB.abs).mul measurable_snd.snd)
  have hkernel := measurable_normalizedIntervalWindow _ _ _ hwidth hshift measurable_fst.snd
  exact hkernel.stronglyMeasurable.integral_prod_right'.measurable

theorem scalarDensityConvolution_measurable_family (f g : P → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : P × ℝ => scalarDensityConvolution (f p.1) (g p.1) p.2) := by
  have hleft : Measurable (fun q : (P × ℝ) × ℝ => (q.1.1, q.1.2 - q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hright : Measurable (fun q : (P × ℝ) × ℝ => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm := (hf.comp hleft).mul (hg.comp hright)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end Erdos3

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory

variable {P ι : Type*} [MeasurableSpace P] [Fintype ι]

structure MeasurableFamily (B : P → SlicedProductBlock ι) : Prop where
  coefficient : Measurable (fun p => (B p).coefficient)
  lower : ∀ i, Measurable (fun p => (B p).lower i)
  width : ∀ i, Measurable (fun p => (B p).width i)
  lastLower : Measurable (fun p => (B p).lastLower)
  lastWidth : Measurable (fun p => (B p).lastWidth)

theorem prefixProduct_measurable_family {B : P → SlicedProductBlock ι} (hB : MeasurableFamily B) :
    Measurable (fun p : P × (ι → ℝ) => (B p.1).prefixProduct p.2) := by
  unfold prefixProduct
  apply Finset.measurable_prod
  intro i _
  exact ((hB.lower i).comp measurable_fst).add
    (((hB.width i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))

theorem slope_measurable_family {B : P → SlicedProductBlock ι} (hB : MeasurableFamily B) :
    Measurable (fun p : P × (ι → ℝ) => (B p.1).slope p.2) :=
  ((hB.coefficient.comp measurable_fst).mul (hB.lastWidth.comp measurable_fst)).mul
    (prefixProduct_measurable_family hB)

theorem base_measurable_family {B : P → SlicedProductBlock ι} (hB : MeasurableFamily B) :
    Measurable (fun p : P × (ι → ℝ) => (B p.1).base p.2) :=
  ((hB.coefficient.comp measurable_fst).mul (hB.lastLower.comp measurable_fst)).mul
    (prefixProduct_measurable_family hB)

theorem pairDensity_measurable_family {A B : P → SlicedProductBlock ι}
    (hA : MeasurableFamily A) (hB : MeasurableFamily B) :
    Measurable (fun p : P × ℝ => pairDensity (A p.1) (B p.1) p.2) := by
  have ha : Measurable (fun q : P × ((ι → ℝ) × (ι → ℝ)) => (A q.1).slope q.2.1) :=
    (slope_measurable_family hA).comp (measurable_fst.prodMk measurable_snd.fst)
  have hb : Measurable (fun q : P × ((ι → ℝ) × (ι → ℝ)) => (B q.1).slope q.2.2) :=
    (slope_measurable_family hB).comp (measurable_fst.prodMk measurable_snd.snd)
  have hc : Measurable (fun q : P × ((ι → ℝ) × (ι → ℝ)) =>
      (A q.1).base q.2.1 + (B q.1).base q.2.2) :=
    ((base_measurable_family hA).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((base_measurable_family hB).comp (measurable_fst.prodMk measurable_snd.snd))
  exact affinePairDensity_measurable_family ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (fun p q => (A p).slope q.1) (fun p q => (B p).slope q.2)
    (fun p q => (A p).base q.1 + (B p).base q.2) ha hb hc

theorem fourDensity_measurable_family {A B C D : P → SlicedProductBlock ι}
    (hA : MeasurableFamily A) (hB : MeasurableFamily B)
    (hC : MeasurableFamily C) (hD : MeasurableFamily D) :
    Measurable (fun p : P × ℝ => fourDensity (A p.1) (B p.1) (C p.1) (D p.1) p.2) :=
  scalarDensityConvolution_measurable_family (fun p => pairDensity (A p) (B p))
    (fun p => pairDensity (C p) (D p))
    (pairDensity_measurable_family hA hB) (pairDensity_measurable_family hC hD)

end Erdos3.SlicedProductBlock

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped NNReal

variable {P ι : Type*} [MeasurableSpace P] [Fintype ι]

noncomputable def mixedFourDensity (μ : Measure P) (B : P → Fin 4 → SlicedProductBlock ι) : ℝ → ℝ :=
  densityMixture μ (fun p => fourDensity (B p 0) (B p 1) (B p 2) (B p 3))

theorem mixedFourDensity_spec (μ : Measure P) [IsProbabilityMeasure μ]
    (B : P → Fin 4 → SlicedProductBlock ι) (hm : ∀ j, MeasurableFamily (fun p => B p j))
    {r : ℝ} (hr : 0 < r)
    (hgood : ∀ᵐ p ∂μ, (∀ j, (B p j).Admissible) ∧ (∀ j, r ≤ (B p j).volumeScale)) :
    (∀ x, mixedFourDensity μ B x ∈ Set.Icc (0 : ℝ) (uniformCap ι r hr)) ∧
      LipschitzWith (uniformCap ι r hr * (2 * uniformCap ι r hr)) (mixedFourDensity μ B) ∧
      Integrable (mixedFourDensity μ B) ∧ (∫ x, mixedFourDensity μ B x) = 1 := by
  have hmeas := fourDensity_measurable_family (hm 0) (hm 1) (hm 2) (hm 3)
  have hbd : ∀ᵐ p ∂μ,
      (∀ x, fourDensity (B p 0) (B p 1) (B p 2) (B p 3) x ∈ Set.Icc (0 : ℝ) (uniformCap ι r hr)) ∧
      LipschitzWith (uniformCap ι r hr * (2 * uniformCap ι r hr))
        (fourDensity (B p 0) (B p 1) (B p 2) (B p 3)) := by
    filter_upwards [hgood] with p hp
    exact fourDensity_uniform_bound (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3) hr
      (hp.2 0) (hp.2 1) (hp.2 2) (hp.2 3)
  have hbound := densityMixture_uniform_bound μ _ (uniformCap ι r hr)
    (uniformCap ι r hr * (2 * uniformCap ι r hr))
    (fun x => (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hbd
  have hprob := densityMixture_probability_density μ volume _ hmeas (hgood.mono (fun p hp =>
    fourDensity_probability_density (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3)))
  exact ⟨hbound.1, hbound.2, hprob.2.1, hprob.2.2⟩

theorem mixedFourDensity_test_integral (μ : Measure P) [IsProbabilityMeasure μ]
    (B : P → Fin 4 → SlicedProductBlock ι) (hm : ∀ j, MeasurableFamily (fun p => B p j))
    (hgood : ∀ᵐ p ∂μ, ∀ j, (B p j).Admissible)
    (φ : ℝ → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, mixedFourDensity μ B x * φ x) =
      ∫ p, ∫ t, pairDensity (B p 2) (B p 3) t *
        ∫ u, pairDensity (B p 0) (B p 1) u * φ (u + t) ∂volume ∂volume ∂μ := by
  have hmeas := fourDensity_measurable_family (hm 0) (hm 1) (hm 2) (hm 3)
  have hi := densityMixture_joint_integrable μ volume _ hmeas (hgood.mono (fun p hp =>
    fourDensity_probability_density (hp 0) (hp 1) (hp 2) (hp 3)))
  have h := densityMixture_test_integral μ volume _ hi φ hφ hbound
  apply h.trans
  apply integral_congr_ae
  filter_upwards [hgood] with p hp
  exact fourDensity_test_integral (hp 0) (hp 1) (hp 2) (hp 3) φ hφ hbound

end Erdos3.SlicedProductBlock

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory

variable {ι : Type*} [Fintype ι]

abbrev PairInput (ι : Type*) := ((ι → ℝ) × (ι → ℝ)) × (ℝ × ℝ)

noncomputable def pairSource (ι : Type*) [Fintype ι] : Measure (PairInput ι) :=
  ((unitBoxMeasure ι).prod (unitBoxMeasure ι)).prod
    (unitScalarMeasure.prod unitScalarMeasure)

instance pairSource_probability : IsProbabilityMeasure (pairSource ι) := by
  unfold pairSource
  infer_instance

noncomputable def pairValue (A B : SlicedProductBlock ι) (p : PairInput ι) : ℝ :=
  A.value p.1.1 p.2.1 + B.value p.1.2 p.2.2

theorem pairValue_measurable (A B : SlicedProductBlock ι) : Measurable (pairValue A B) := by
  unfold pairValue value prefixProduct
  fun_prop

theorem pairSource_image {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) :
    (pairSource ι).map (pairValue A B) = realDensityMeasure volume (pairDensity A B) := by
  have hp := pairDensity_probability_density hA hB
  apply imageLaw_eq_density_of_bounded_tests _ volume _ (pairValue_measurable A B)
    _ (pairDensity_measurable A B) hp.2.1 hp.1
  intro φ hφ hb
  have hi : Integrable (fun p => φ (pairValue A B p)) (pairSource ι) :=
    (integrable_const (1 : ℝ)).mono' (hφ.comp (pairValue_measurable A B)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hb _))
  rw [pairSource, integral_prod _ hi]
  have hi' (p : (ι → ℝ) × (ι → ℝ)) : Integrable
      (fun uv : ℝ × ℝ => φ (A.value p.1 uv.1 + B.value p.2 uv.2))
      (unitScalarMeasure.prod unitScalarMeasure) := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      apply hφ.comp
      unfold value
      fun_prop
    · exact Filter.Eventually.of_forall (fun uv => hb _)
  simp only [pairValue]
  simp_rw [integral_prod _ (hi' _)]
  exact (pairDensity_test_integral hA hB φ hφ hb).symm

abbrev FourInput (ι : Type*) := PairInput ι × PairInput ι

noncomputable def fourSource (ι : Type*) [Fintype ι] : Measure (FourInput ι) :=
  (pairSource ι).prod (pairSource ι)

instance fourSource_probability : IsProbabilityMeasure (fourSource ι) := by
  unfold fourSource
  infer_instance

noncomputable def fourValue (A B C D : SlicedProductBlock ι) (p : FourInput ι) : ℝ :=
  pairValue A B p.2 + pairValue C D p.1

theorem fourValue_measurable (A B C D : SlicedProductBlock ι) :
    Measurable (fourValue A B C D) :=
  ((pairValue_measurable A B).comp measurable_snd).add
    ((pairValue_measurable C D).comp measurable_fst)

theorem fourSource_image {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) :
    (fourSource ι).map (fourValue A B C D) =
      realDensityMeasure volume (fourDensity A B C D) := by
  have hp := pairDensity_probability_density hA hB
  have hq := pairDensity_probability_density hC hD
  have h := scalarDensityConvolution_image_law (pairDensity A B) (pairDensity C D)
    (pairDensity_measurable A B) (pairDensity_measurable C D)
    hp.2.1 hq.2.1 hp.1 hq.1 hp.2.2 hq.2.2
  have hadd : Measurable (fun p : ℝ × ℝ => p.2 + p.1) :=
    measurable_snd.add measurable_fst
  rw [← pairSource_image hA hB, ← pairSource_image hC hD,
    Measure.map_prod_map _ _ (pairValue_measurable C D) (pairValue_measurable A B),
    Measure.map_map hadd
      ((pairValue_measurable C D).prodMap (pairValue_measurable A B))] at h
  exact h

theorem twoSiteSource_image {A B C D : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (hC : C.Admissible) (hD : D.Admissible) :
    ((fourSource ι).prod (fourSource ι)).map
      (Prod.map (fourValue A B C D) (fourValue A B C D)) =
      realDensityMeasure (volume.prod volume)
        (binaryDensity (fourDensity A B C D) (fourDensity A B C D)) := by
  rw [← Measure.map_prod_map _ _ (fourValue_measurable A B C D)
    (fourValue_measurable A B C D), fourSource_image hA hB hC hD]
  have hm := (fourDensity_lipschitz hA hB hC hD).continuous.measurable
  exact binaryDensity_measure _ _ _ _ hm hm (fourDensity_probability_density hA hB hC hD).1

end Erdos3.SlicedProductBlock

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped BigOperators NNReal

variable {I : Type*} [Fintype I] {P J : I → Type*}
  [∀ i, MeasurableSpace (P i)] [∀ i, Fintype (J i)]

noncomputable def jointMixedDensity (μ : ∀ i, Measure (P i))
    (B : ∀ i, P i → Fin 4 → SlicedProductBlock (J i)) : (I → ℝ) → ℝ :=
  independentCoordinateDensity (fun i => mixedFourDensity (μ i) (B i))

theorem jointMixedDensity_spec (μ : ∀ i, Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (B : ∀ i, P i → Fin 4 → SlicedProductBlock (J i))
    (hm : ∀ i j, MeasurableFamily (fun p => B i p j))
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hgood : ∀ i, ∀ᵐ p ∂μ i, (∀ j, (B i p j).Admissible) ∧ (∀ j, r i ≤ (B i p j).volumeScale)) :
    let K := fun i => uniformCap (J i) (r i) (hr i)
    (∀ x, jointMixedDensity μ B x ∈ Set.Icc (0 : ℝ) (∏ i, (K i : ℝ))) ∧
      LipschitzWith ((∏ i, (K i + 1)) * ∑ i, K i * (2 * K i)) (jointMixedDensity μ B) ∧
      Integrable (jointMixedDensity μ B) ∧ (∫ x, jointMixedDensity μ B x) = 1 := by
  have hs (i) := mixedFourDensity_spec (μ i) (B i) (hm i) (hr i) (hgood i)
  refine ⟨independentCoordinateDensity_cap _ _ (fun i => (hs i).1),
    independentCoordinateDensity_lipschitz _ _ _ (fun i => (hs i).1) (fun i => (hs i).2.1),
    independentCoordinateDensity_integrable _ (fun i => (hs i).2.2.1),
    independentCoordinateDensity_mass _ (fun i => (hs i).2.2.2)⟩

theorem jointMixedDensity_test_product (μ : ∀ i, Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (B : ∀ i, P i → Fin 4 → SlicedProductBlock (J i))
    (hm : ∀ i j, MeasurableFamily (fun p => B i p j))
    (hgood : ∀ i, ∀ᵐ p ∂μ i, ∀ j, (B i p j).Admissible)
    (φ : I → ℝ → ℝ) (hφ : ∀ i, Measurable (φ i))
    (C : I → ℝ) (hbound : ∀ i x, ‖φ i x‖ ≤ C i) :
    (∫ x : I → ℝ, jointMixedDensity μ B x * ∏ i, φ i (x i)) =
      ∏ i, ∫ p, ∫ t, pairDensity (B i p 2) (B i p 3) t *
        ∫ u, pairDensity (B i p 0) (B i p 1) u * φ i (u + t) ∂volume ∂volume ∂μ i := by
  unfold jointMixedDensity
  rw [independentCoordinateDensity_test_product]
  apply Finset.prod_congr rfl
  intro i _
  exact mixedFourDensity_test_integral (μ i) (B i) (hm i) (hgood i) (φ i) (hφ i) (hbound i)

end Erdos3.SlicedProductBlock

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def twoSiteDensity (B : Fin 4 → SlicedProductBlock ι) : ℝ × ℝ → ℝ :=
  binaryDensity (fourDensity (B 0) (B 1) (B 2) (B 3))
    (fourDensity (B 0) (B 1) (B 2) (B 3))

theorem twoSiteDensity_probability (B : Fin 4 → SlicedProductBlock ι)
    (hB : ∀ j, (B j).Admissible) :
    (∀ z, 0 ≤ twoSiteDensity B z) ∧
      Integrable (twoSiteDensity B) (volume.prod volume) ∧
      (∫ z, twoSiteDensity B z ∂volume.prod volume) = 1 := by
  have hp := fourDensity_probability_density (hB 0) (hB 1) (hB 2) (hB 3)
  refine ⟨fun z => mul_nonneg (hp.1 _) (hp.1 _), binaryDensity_integrable hp.2.1 hp.2.1, ?_⟩
  rw [twoSiteDensity, binaryDensity_mass, hp.2.2, one_mul]

theorem twoSiteDensity_uniform_slice_bound (B : Fin 4 → SlicedProductBlock ι)
    (hB : ∀ j, (B j).Admissible) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hcoeff : ∀ j, c ≤ |(B j).coefficient|)
    (hlast : ∀ j, δ ≤ (B j).lastWidth) (hwidth : ∀ j i, δ ≤ (B j).width i) :
    let hr : 0 < c * δ ^ (Fintype.card ι + 1) := mul_pos hc (pow_pos hδ _)
    let K := uniformCap ι (c * δ ^ (Fintype.card ι + 1)) hr
    (∀ z, twoSiteDensity B z ∈ Set.Icc (0 : ℝ) (K * K)) ∧
      LipschitzWith (K * (K * (2 * K)) + K * (K * (2 * K))) (twoSiteDensity B) := by
  dsimp only
  have hb := fourDensity_of_uniform_slice_width B hB hc hδ hcoeff hlast hwidth
  exact ⟨binaryDensity_cap _ _ _ _ hb.1 hb.1,
    binaryDensity_lipschitz _ _ _ _ _ _ hb.1 hb.1 hb.2 hb.2⟩

variable {P : Type*} [MeasurableSpace P]

theorem value_measurable_family {B : P → SlicedProductBlock ι} (hB : MeasurableFamily B) :
    Measurable (fun p : P × ((ι → ℝ) × ℝ) => (B p.1).value p.2.1 p.2.2) := by
  simp_rw [value_eq]
  exact ((base_measurable_family hB).comp (measurable_fst.prodMk measurable_snd.fst)).add
    (((slope_measurable_family hB).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      measurable_snd.snd)

set_option maxHeartbeats 540000 in
theorem pairValue_measurable_family {A B : P → SlicedProductBlock ι}
    (hA : MeasurableFamily A) (hB : MeasurableFamily B) :
    Measurable (fun p : P × PairInput ι => pairValue (A p.1) (B p.1) p.2) := by
  exact ((value_measurable_family hA).comp
    (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).add
    ((value_measurable_family hB).comp
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)))

private theorem pairedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    {F G : P × Ω → ℝ} (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun p : P × (Ω × Ω) => F (p.1, p.2.2) + G (p.1, p.2.1)) := by
  exact (hf.comp (measurable_fst.prodMk measurable_snd.snd)).add
    (hg.comp (measurable_fst.prodMk measurable_snd.fst))

theorem fourValue_measurable_family {B : P → Fin 4 → SlicedProductBlock ι}
    (hB : ∀ j, MeasurableFamily (fun p => B p j)) :
    Measurable (fun p : P × FourInput ι =>
      fourValue (B p.1 0) (B p.1 1) (B p.1 2) (B p.1 3) p.2) := by
  exact pairedSum_measurable (Ω := PairInput ι)
    (pairValue_measurable_family (hB 0) (hB 1))
    (pairValue_measurable_family (hB 2) (hB 3))

theorem twoSiteDensity_measurable_family {B : P → Fin 4 → SlicedProductBlock ι}
    (hB : ∀ j, MeasurableFamily (fun p => B p j)) :
    Measurable (Function.uncurry (fun p => twoSiteDensity (B p))) := by
  let f : P × ℝ → ℝ := fun p => fourDensity (B p.1 0) (B p.1 1) (B p.1 2) (B p.1 3) p.2
  have hm : Measurable f := fourDensity_measurable_family
    (A := fun p => B p 0) (B := fun p => B p 1)
    (C := fun p => B p 2) (D := fun p => B p 3) (hB 0) (hB 1) (hB 2) (hB 3)
  change Measurable (fun p : P × (ℝ × ℝ) => f (p.1, p.2.1) * f (p.1, p.2.2))
  have hleft : Measurable (fun p : P × (ℝ × ℝ) => f (p.1, p.2.1)) :=
    hm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hright : Measurable (fun p : P × (ℝ × ℝ) => f (p.1, p.2.2)) :=
    hm.comp (measurable_fst.prodMk measurable_snd.snd)
  exact hleft.mul hright

private theorem pairedSample_image {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure P) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : P → Ω → ℝ) (hF : Measurable (fun p : P × Ω => F p.1 p.2))
    (D : P → ℝ × ℝ → ℝ) (hD : Measurable (Function.uncurry D))
    (hp : ∀ p, (∀ z, 0 ≤ D p z) ∧ Integrable (D p) (volume.prod volume) ∧
      (∫ z, D p z ∂volume.prod volume) = 1)
    (hlaw : ∀ p, (ν.prod ν).map (Prod.map (F p) (F p)) =
      realDensityMeasure (volume.prod volume) (D p)) :
    (μ.prod (ν.prod ν)).map (fun p => (F p.1 p.2.1, F p.1 p.2.2)) =
      realDensityMeasure (volume.prod volume) (densityMixture μ D) := by
  exact densityMixture_image_law μ (ν.prod ν) (volume.prod volume)
    (fun p => (F p.1 p.2.1, F p.1 p.2.2))
    ((hF.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hF.comp (measurable_fst.prodMk measurable_snd.snd)))
    D hD hp (fun p => hlaw p)

theorem averagedTwoSiteDensity_image (μ : Measure P) [IsProbabilityMeasure μ]
    (B : P → Fin 4 → SlicedProductBlock ι)
    (hBm : ∀ j, MeasurableFamily (fun p => B p j))
    (hB : ∀ p j, (B p j).Admissible) :
    (μ.prod ((fourSource ι).prod (fourSource ι))).map
      (fun p => (fourValue (B p.1 0) (B p.1 1) (B p.1 2) (B p.1 3) p.2.1,
        fourValue (B p.1 0) (B p.1 1) (B p.1 2) (B p.1 3) p.2.2)) =
      realDensityMeasure (volume.prod volume) (densityMixture μ (fun p => twoSiteDensity (B p))) := by
  exact pairedSample_image μ (fourSource ι)
    (fun p => fourValue (B p 0) (B p 1) (B p 2) (B p 3))
    (fourValue_measurable_family (B := B) hBm)
    (fun p => twoSiteDensity (B p)) (twoSiteDensity_measurable_family (B := B) hBm)
    (fun p => twoSiteDensity_probability (B p) (hB p))
    (fun p => twoSiteSource_image (hB p 0) (hB p 1) (hB p 2) (hB p 3))

theorem averagedTwoSiteDensity_of_bounds (μ : Measure P) [IsProbabilityMeasure μ]
    (B : P → Fin 4 → SlicedProductBlock ι)
    (hBm : ∀ j, MeasurableFamily (fun p => B p j)) (C L : ℝ≥0)
    (hbound : ∀ p, (∀ z, twoSiteDensity (B p) z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith L (twoSiteDensity (B p))) :
    (∀ z, densityMixture μ (fun p => twoSiteDensity (B p)) z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith L (densityMixture μ (fun p => twoSiteDensity (B p))) := by
  have hm := twoSiteDensity_measurable_family (B := B) hBm
  have hsection (z : ℝ × ℝ) : AEStronglyMeasurable (fun p => twoSiteDensity (B p) z) μ :=
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact densityMixture_uniform_bound μ (fun p => twoSiteDensity (B p)) C L hsection
    (Filter.Eventually.of_forall hbound)

theorem averagedTwoSiteDensity_uniform_bound (μ : Measure P) [IsProbabilityMeasure μ]
    (B : P → Fin 4 → SlicedProductBlock ι)
    (hBm : ∀ j, MeasurableFamily (fun p => B p j))
    (hB : ∀ p j, (B p j).Admissible) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hcoeff : ∀ p j, c ≤ |(B p j).coefficient|)
    (hlast : ∀ p j, δ ≤ (B p j).lastWidth) (hwidth : ∀ p j i, δ ≤ (B p j).width i) :
    let hr : 0 < c * δ ^ (Fintype.card ι + 1) := mul_pos hc (pow_pos hδ _)
    let K := uniformCap ι (c * δ ^ (Fintype.card ι + 1)) hr
    (∀ z, densityMixture μ (fun p => twoSiteDensity (B p)) z ∈ Set.Icc (0 : ℝ) (K * K)) ∧
      LipschitzWith (K * (K * (2 * K)) + K * (K * (2 * K)))
        (densityMixture μ (fun p => twoSiteDensity (B p))) := by
  dsimp only
  let K := uniformCap ι (c * δ ^ (Fintype.card ι + 1)) (mul_pos hc (pow_pos hδ _))
  apply averagedTwoSiteDensity_of_bounds μ B hBm (K * K)
    (K * (K * (2 * K)) + K * (K * (2 * K)))
  intro p
  exact twoSiteDensity_uniform_slice_bound (B p) (hB p)
    (c := c) (δ := δ) hc hδ (hcoeff p) (hlast p) (hwidth p)

end Erdos3.SlicedProductBlock

end

section

namespace Erdos3

open MeasureTheory SlicedProductBlock
open scoped BigOperators NNReal

variable {η I : Type*} [Fintype η] [Fintype I] {P J : I → Type*}
  [∀ i, MeasurableSpace (P i)] [∀ i, Fintype (J i)]

noncomputable def spatialProductDensity (ℓ r : η → ℝ)
    (A B : (η → ℝ) ≃L[ℝ] (η → ℝ)) (μ : ∀ i, Measure (P i))
    (D : ∀ i, P i → Fin 4 → SlicedProductBlock (J i)) : ((η → ℝ) × (I → ℝ)) → ℝ :=
  binaryDensity (twoBoxDifferenceDensity ℓ r A B) (jointMixedDensity μ D)

theorem spatialProductDensity_spec [DecidableEq η] (ℓ r : η → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    (A B : (η → ℝ) ≃L[ℝ] (η → ℝ)) (μ : ∀ i, Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (D : ∀ i, P i → Fin 4 → SlicedProductBlock (J i))
    (hm : ∀ i j, MeasurableFamily (fun p => D i p j)) (R : I → ℝ) (hR : ∀ i, 0 < R i)
    (hgood : ∀ i, ∀ᵐ p ∂μ i, (∀ j, (D i p j).Admissible) ∧ (∀ j, R i ≤ (D i p j).volumeScale)) :
    let S := linearBoxDensityCap r hr B
    let Ls := (S * boxWindowTranslationBound ℓ hℓ) * ‖A.symm.toContinuousLinearMap‖₊
    let K := fun i => uniformCap (J i) (R i) (hR i)
    let C := ∏ i, K i
    let L := (∏ i, (K i + 1)) * ∑ i, K i * (2 * K i)
    (∀ x, spatialProductDensity ℓ r A B μ D x ∈ Set.Icc (0 : ℝ) (S * C)) ∧
      LipschitzWith (C * Ls + S * L) (spatialProductDensity ℓ r A B μ D) ∧
      Integrable (spatialProductDensity ℓ r A B μ D) ∧
      (∫ x, spatialProductDensity ℓ r A B μ D x) = 1 := by
  have hj := jointMixedDensity_spec μ D hm R hR hgood
  have hscap := twoBoxDifferenceDensity_mem_Icc ℓ r hℓ hr A B
  have hslip := twoBoxDifferenceDensity_lipschitz ℓ r hℓ hr A B
  have hjcap (x : I → ℝ) : jointMixedDensity μ D x ∈
      Set.Icc (0 : ℝ) (∏ i, uniformCap (J i) (R i) (hR i) : ℝ≥0) := by
    simpa only [NNReal.coe_prod] using hj.1 x
  refine ⟨binaryDensity_cap _ _ _ _ hscap hjcap,
    binaryDensity_lipschitz _ _ _ _ _ _ hscap hjcap hslip hj.2.1,
    binaryDensity_integrable (twoBoxDifferenceDensity_integrable ℓ r A B) hj.2.2.1, ?_⟩
  change (∫ x, binaryDensity (twoBoxDifferenceDensity ℓ r A B) (jointMixedDensity μ D) x
    ∂volume.prod volume) = 1
  rw [binaryDensity_mass volume volume, twoBoxDifferenceDensity_mass ℓ r hℓ hr A B,
    hj.2.2.2, one_mul]

theorem spatialProductDensity_test_product (ℓ r : η → ℝ)
    (A B : (η → ℝ) ≃L[ℝ] (η → ℝ)) (μ : ∀ i, Measure (P i))
    (D : ∀ i, P i → Fin 4 → SlicedProductBlock (J i))
    (φ : (η → ℝ) → ℝ) (ψ : (I → ℝ) → ℝ) :
    (∫ x, spatialProductDensity ℓ r A B μ D x * (φ x.1 * ψ x.2)) =
      (∫ x, twoBoxDifferenceDensity ℓ r A B x * φ x) * ∫ y, jointMixedDensity μ D y * ψ y :=
  binaryDensity_test_product volume volume _ φ _ ψ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointBooleanGoodWeight
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weightedCutoff_derivative_pointwise (w θ : E → ℝ)
    (hw : ContDiff ℝ 1 w) (hθ : ContDiff ℝ 1 θ)
    (hrange : ∀ x, θ x ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hder : ∀ x ∈ tsupport w, ‖fderiv ℝ θ x‖ ≤ L) (x v : E) :
    |fderiv ℝ (fun y => w y * θ y) x v| ≤
      |fderiv ℝ w x v| + (L * ‖v‖) * |w x| := by
  by_cases hx : x ∈ tsupport w
  · have hd : |fderiv ℝ θ x v| ≤ L * ‖v‖ := by
      have h := ((fderiv ℝ θ x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hder x hx) (norm_nonneg v))
      simpa only [Real.norm_eq_abs] using h
    rw [fderiv_fun_mul (hw.differentiable one_ne_zero x) (hθ.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have ha := abs_add_le (w x * fderiv ℝ θ x v) (θ x * fderiv ℝ w x v)
    simp only [abs_mul, abs_of_nonneg (hrange x).1] at ha
    have hb := mul_le_mul_of_nonneg_left hd (abs_nonneg (w x))
    have hc := mul_le_of_le_one_left (abs_nonneg (fderiv ℝ w x v)) (hrange x).2
    nlinarith
  · have hs : x ∉ tsupport (fun y => w y * θ y) :=
      fun h => hx (tsupport_mul_subset_left h)
    rw [fderiv_of_notMem_tsupport ℝ hs, zero_apply, abs_zero]
    positivity

theorem compact_weight_directional_integrable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (w : E → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) (v : E) :
    Integrable (fun x => |fderiv ℝ w x v|) μ := by
  have hi : Integrable (fun x => fderiv ℝ w x v) μ :=
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  simpa only [Real.norm_eq_abs] using hi.norm

theorem weightedCutoff_derivative_integral_le [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (w θ : E → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hθ : ContDiff ℝ 1 θ) (hrange : ∀ x, θ x ∈ Set.Icc (0 : ℝ) 1)
    {L : ℝ} (hL : 0 ≤ L) (hder : ∀ x ∈ tsupport w, ‖fderiv ℝ θ x‖ ≤ L) (v : E) :
    (∫ x, |fderiv ℝ (fun y => w y * θ y) x v| ∂μ) ≤
      (∫ x, |fderiv ℝ w x v| ∂μ) + (L * ‖v‖) * ∫ x, |w x| ∂μ := by
  have hdi := compact_weight_directional_integrable μ w hw hs v
  have hwi : Integrable (fun x => |w x|) μ := by
    simpa only [Real.norm_eq_abs] using (hw.continuous.integrable_of_hasCompactSupport hs (μ := μ)).norm
  have hleft := compact_weight_directional_integrable μ (fun y => w y * θ y)
    (hw.mul hθ) hs.mul_right v
  have h := integral_mono hleft (hdi.add (hwi.const_mul (L * ‖v‖)))
    (fun x => weightedCutoff_derivative_pointwise w θ hw hθ hrange hL hder x v)
  simp only [Pi.add_apply] at h
  rw [integral_add hdi (hwi.const_mul (L * ‖v‖)), integral_const_mul] at h
  exact h

theorem weightedCutoff_abs_mass_le [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (w θ : E → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hθ : ContDiff ℝ 1 θ) (hrange : ∀ x, θ x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, |w x * θ x| ∂μ) ≤ ∫ x, |w x| ∂μ := by
  have hwθ : Integrable (fun x => w x * θ x) μ :=
    (hw.mul hθ).continuous.integrable_of_hasCompactSupport hs.mul_right
  have hwi : Integrable w μ := hw.continuous.integrable_of_hasCompactSupport hs
  have hleft : Integrable (fun x => |w x * θ x|) μ := by
    simpa only [Real.norm_eq_abs] using hwθ.norm
  have hright : Integrable (fun x => |w x|) μ := by
    simpa only [Real.norm_eq_abs] using hwi.norm
  apply integral_mono hleft hright
  intro x
  change |w x * θ x| ≤ |w x|
  rw [abs_mul, abs_of_nonneg (hrange x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hrange x).2

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def blockCubeWeight {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (a : BlockParameter B F α → ℝ) : ℝ :=
  w ((blockCubeFlatten B F α).symm a)

theorem blockCubeWeight_contDiff {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (blockCubeWeight w) := hw.comp (blockCubeFlatten B F α).symm.contDiff

theorem blockCubeWeight_compact {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (hw : HasCompactSupport w) :
    HasCompactSupport (blockCubeWeight w) :=
  hw.comp_homeomorph (blockCubeFlatten B F α).symm.toHomeomorph

theorem blockCubeWeight_tsupport {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) :
    tsupport (blockCubeWeight w) = (blockCubeFlatten B F α).symm ⁻¹' tsupport w :=
  tsupport_comp_eq_preimage w (blockCubeFlatten B F α).symm.toHomeomorph

theorem blockCubeWeight_integral {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) :
    (∫ a, blockCubeWeight w a) = ∫ x, w x :=
  (blockCubeFlatten_symm_measurePreserving B F α).integral_comp
    (blockCubeFlatten B F α).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding w

theorem blockCubeWeight_abs_integral {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) :
    (∫ a, |blockCubeWeight w a|) = ∫ x, |w x| :=
  blockCubeWeight_integral (fun x => |w x|)

theorem blockCubeWeight_coordinate_fderiv {B F α : Type*} [Fintype B] [DecidableEq B]
    [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (hw : ContDiff ℝ 1 w)
    (a : BlockParameter B F α → ℝ) (b : B) (f : F) (r : Option α) :
    fderiv ℝ (blockCubeWeight w) a (Pi.single (b, f, r) 1) =
      fderiv ℝ w ((blockCubeFlatten B F α).symm a) (Pi.single (b, f) (Pi.single r 1)) := by
  have hd := (hw.differentiable one_ne_zero ((blockCubeFlatten B F α).symm a)).hasFDerivAt.comp a
    (blockCubeFlatten B F α).symm.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (w ∘ (blockCubeFlatten B F α).symm) a (Pi.single (b, f, r) 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ w ((blockCubeFlatten B F α).symm a)) (blockCubeFlatten_symm_single b f r)

theorem blockCubeWeight_coordinate_integral {B F α : Type*} [Fintype B] [DecidableEq B]
    [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (hw : ContDiff ℝ 1 w)
    (b : B) (f : F) (r : Option α) :
    (∫ a, |fderiv ℝ (blockCubeWeight w) a (Pi.single (b, f, r) 1)|) =
      ∫ x, |fderiv ℝ w x (Pi.single (b, f) (Pi.single r 1))| := by
  simp_rw [blockCubeWeight_coordinate_fderiv w hw]
  exact blockCubeWeight_integral (fun x => |fderiv ℝ w x (Pi.single (b, f) (Pi.single r 1))|)

theorem blockCubeWeight_derivative_sum {B F α : Type*} [Fintype B] [DecidableEq B]
    [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) :
    (∑ z : BlockParameter B F α, ∫ a, |fderiv ℝ (blockCubeWeight w) a (Pi.single z 1)|) =
      ∑ bf : B × F, ∑ r : Option α, ∫ x, |fderiv ℝ w x (Pi.single bf (Pi.single r 1))| := by
  simp only [Fintype.sum_prod_type, blockCubeWeight_coordinate_integral w hw]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def blockCubeMeasure (B F α : Type*) [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] : Measure (BlockParameter B F α → ℝ) :=
  Measure.map (blockCubeFlatten B F α) (scalarCubeProductMeasure (B × F) α)

instance blockCubeMeasure_probability (B F α : Type*) [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] : IsProbabilityMeasure (blockCubeMeasure B F α) := by
  constructor
  rw [blockCubeMeasure, Measure.map_apply (blockCubeFlatten B F α).continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem blockCubeMeasure_integral {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] (f : (BlockParameter B F α → ℝ) → ℝ) :
    (∫ a, f a ∂blockCubeMeasure B F α) =
      ∫ x, f (blockCubeFlatten B F α x) ∂scalarCubeProductMeasure (B × F) α :=
  (blockCubeFlatten B F α).toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map f

theorem blockCubeMeasure_real_apply {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] (s : Set (BlockParameter B F α → ℝ)) (hs : MeasurableSet s) :
    (blockCubeMeasure B F α).real s =
      (scalarCubeProductMeasure (B × F) α).real (blockCubeFlatten B F α ⁻¹' s) := by
  rw [measureReal_def, blockCubeMeasure,
    Measure.map_apply (blockCubeFlatten B F α).continuous.measurable hs]
  rfl

theorem blockCubeFlatten_box {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] {x : (B × F) → Option α → ℝ} (hx : x ∈ scalarCubeProductDomain (B × F) α)
    (z : BlockParameter B F α) : |blockCubeFlatten B F α x z| ≤ 1 :=
  (scalarCubeDomain_coordinate_abs_lt_one (hx (z.1, z.2.1) (Set.mem_univ _)) z.2.2).le

theorem blockCubeWeight_box {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    [DecidableEq α] (w : ((B × F) → Option α → ℝ) → ℝ)
    (hs : tsupport w ⊆ scalarCubeProductDomain (B × F) α)
    {a : BlockParameter B F α → ℝ} (ha : a ∈ tsupport (blockCubeWeight w))
    (z : BlockParameter B F α) : |a z| ≤ 1 := by
  rw [blockCubeWeight_tsupport] at ha
  have hx := blockCubeFlatten_box (hs ha) z
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem blockCubeWeight_integral_test {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
    (w : ((B × F) → Option α → ℝ) → ℝ) (f : (BlockParameter B F α → ℝ) → ℝ) :
    (∫ a, blockCubeWeight w a * f a) =
      ∫ x, w x * f (blockCubeFlatten B F α x) := by
  have h := (blockCubeFlatten_measurePreserving B F α).integral_comp
    (blockCubeFlatten B F α).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun a => blockCubeWeight w a * f a)
  simp only [blockCubeWeight, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

noncomputable def booleanCubeDeterminant {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (x : (B × F) → Option α → ℝ) : ℝ :=
  booleanMinorDeterminant c sets block v r (blockCubeFlatten B F α x)

theorem booleanCubeDeterminant_contDiff {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α) :
    ContDiff ℝ ∞ (booleanCubeDeterminant c sets block v r) :=
  (booleanMinorDeterminant_contDiff c sets block v r).comp (blockCubeFlatten B F α).contDiff

theorem booleanCubeDeterminant_fderiv_norm_le {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ o, |c (block o)| ≤ C)
    (x : (B × Fin h) → Option α → ℝ) (hx : x ∈ scalarCubeProductDomain (B × Fin h) α) :
    ‖fderiv ℝ (booleanCubeDeterminant c sets block v r) x‖ ≤
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C 1 := by
  let e := (blockCubeFlatten B (Fin h) α).toContinuousLinearMap
  have hd := ((booleanMinorDeterminant_contDiff c sets block v r).differentiable
    (by norm_num) (e x)).hasFDerivAt
  have he := (hd.comp x e.hasFDerivAt).fderiv
  change fderiv ℝ (booleanCubeDeterminant c sets block v r) x = _ at he
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ (booleanMinorDeterminant c sets block v r) (e x)‖ * ‖e‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (booleanMinorDeterminant c sets block v r) (e x)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (blockCubeFlatten_norm_le_one B (Fin h) α)
    _ ≤ _ := booleanMinorDeterminant_fderiv_norm_le c sets block v r hcard (e x)
      hC le_rfl hc (blockCubeFlatten_box hx)

theorem booleanCubeDeterminant_sublevel_probability {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α) (u : ℝ) :
    (scalarCubeProductMeasure (B × F) α).real {x | |booleanCubeDeterminant c sets block v r x| < u} =
      (blockCubeMeasure B F α).real {a | |booleanMinorDeterminant c sets block v r a| < u} := by
  symm
  exact blockCubeMeasure_real_apply _ (measurableSet_lt
    (booleanMinorDeterminant_contDiff c sets block v r).continuous.measurable.abs measurable_const)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

def blockCubeScale {B F α : Type*} (T : B × F → ℝ)
    (x : BlockParameter B F α → ℝ) (j : BlockParameter B F α) : ℝ :=
  T (j.1, j.2.1) * x j

theorem blockCubeScale_measurable {B F α : Type*} (T : B × F → ℝ) :
    Measurable (blockCubeScale (α := α) T) :=
  Measurable.of_eval (fun index => measurable_const.mul (measurable_pi_apply index))

noncomputable def scaledBlockCubeMeasure {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] (T : B × F → ℝ) :
    Measure (BlockParameter B F α → ℝ) :=
  (scaledCubeProductMeasure α T).map (blockCubeFlatten B F α)

theorem scaledBlockCubeMeasure_eq_map {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] (T : B × F → ℝ) (hT : ∀ i, 0 < T i) :
    scaledBlockCubeMeasure (α := α) T =
      (blockCubeMeasure B F α).map (blockCubeScale T) := by
  have hm : Measurable (fun x : (B × F) → Option α → ℝ => fun i => T i • x i) :=
    Measurable.of_eval (fun index => (measurable_pi_apply index).const_smul (T index))
  rw [scaledBlockCubeMeasure, scaledCubeProductMeasure_eq_map T hT,
    blockCubeMeasure, Measure.map_map (blockCubeFlatten B F α).continuous.measurable hm,
    Measure.map_map (blockCubeScale_measurable T) (blockCubeFlatten B F α).continuous.measurable]
  rfl

theorem scaledBlockCubeMeasure_probability {B F α : Type*} [Fintype B] [Fintype F]
    [Fintype α] [DecidableEq α] (T : B × F → ℝ) (hT : ∀ i, 0 < T i) :
    IsProbabilityMeasure (scaledBlockCubeMeasure (α := α) T) := by
  rw [scaledBlockCubeMeasure_eq_map T hT]
  infer_instance

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

noncomputable def scalarCubeGoodWeight {I J : Type*} [Fintype I] [Fintype J]
    (α : Type*) [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (r : I → ℝ) (κ : J → ℝ)
    (d : J → (I → Option α → ℝ) → ℝ) (x : I → Option α → ℝ) : ℝ :=
  scalarCubeProductWeight α r x * sublevelCutoffProduct ψ κ d x

theorem scalarCubeGoodWeight_spec {I J α : Type*} [Fintype I] [Fintype J]
    [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (d : J → (I → Option α → ℝ) → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) :
    ContDiff ℝ 1 (scalarCubeGoodWeight α ψ r κ d) ∧
      HasCompactSupport (scalarCubeGoodWeight α ψ r κ d) ∧
      tsupport (scalarCubeGoodWeight α ψ r κ d) ⊆
        scalarCubeProductDomain I α ∩ {x | ∀ i, κ i ≤ |d i x|} ∧
      (∀ x, 0 ≤ scalarCubeGoodWeight α ψ r κ d x) ∧
      (∫ x, |scalarCubeGoodWeight α ψ r κ d x|) ≤ 1 := by
  have hb := scalarCubeProductWeight_spec (α := α) r hr
  have hθ : ContDiff ℝ 1 (sublevelCutoffProduct ψ κ d) :=
    (sublevelCutoffProduct_smooth ψ hψ κ d hd).of_le (by norm_num)
  refine ⟨hb.1.mul hθ, hb.2.1.mul_right, ?_, ?_, ?_⟩
  · intro x hx
    have h := goodDomainCutoff_tsupport_subset ψ hzero κ hκ d
      (fun i => (hd i).continuous) (scalarCubeProductWeight α r) hx
    exact ⟨hb.2.2.1 h.1, h.2⟩
  · intro x
    exact mul_nonneg (hb.2.2.2.1 x) (sublevelCutoffProduct_range ψ hrange κ d x).1
  · exact (weightedCutoff_abs_mass_le volume _ _ hb.1 hb.2.1 hθ
      (sublevelCutoffProduct_range ψ hrange κ d)).trans hb.2.2.2.2

theorem scalarCubeGoodWeight_integral_test {I J α : Type*} [Fintype I] [Fintype J]
    [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (κ : J → ℝ) (d : J → (I → Option α → ℝ) → ℝ) (f : (I → Option α → ℝ) → ℝ) :
    (∫ x, scalarCubeGoodWeight α ψ r κ d x * f x) =
      ∫ x, goodDomainCutoff ψ κ d (scalarCubeProductCutoff α r) x * f x
        ∂scalarCubeProductMeasure I α := by
  have h := scalarCubeProductWeight_integral_test r hr
    (fun x => sublevelCutoffProduct ψ κ d x * f x)
  simpa only [scalarCubeGoodWeight, sublevelCutoffProduct, goodDomainCutoff, mul_assoc] using h

theorem scalarCubeGoodWeight_mass_lower {I J α : Type*} [Fintype I] [Fintype J]
    [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (d : J → (I → Option α → ℝ) → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) :
    1 - scalarCubeBoundaryConstant α * ∑ i, r i -
        ∑ i, (scalarCubeProductMeasure I α).real {x | |d i x| < 2 * κ i} ≤
      ∫ x, scalarCubeGoodWeight α ψ r κ d x := by
  let b := scalarCubeProductCutoff α r
  have hb : ContDiff ℝ ∞ b := scalarCubeProductCutoff_smooth r
  have hbr : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1 := scalarCubeProductCutoff_range r
  have hχ := goodDomainCutoff_smooth ψ hψ κ d hd b hb
  have hχi := cutoff_integrable (scalarCubeProductMeasure I α) _ hχ.continuous.measurable
    (goodDomainCutoff_range ψ hrange κ d b hbr)
  have hl := goodDomainCutoff_integral_loss_le (scalarCubeProductMeasure I α) ψ
    hψ.continuous.measurable hrange hone κ hκ d (fun i => (hd i).continuous.measurable)
    b hb.continuous.measurable hbr
  rw [integral_sub (integrable_const (1 : ℝ)) hχi] at hl
  simp only [integral_const, probReal_univ, one_smul] at hl
  have he := scalarCubeGoodWeight_integral_test ψ r hr κ d (fun _ => 1)
  simp only [mul_one] at he
  rw [← he] at hl
  have hboundary := scalarCubeProductCutoff_mass_loss (α := α) r hr
  change (∫ x, 1 - b x ∂scalarCubeProductMeasure I α) ≤ _ at hboundary
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem restrictBlockParameters_measurable {B O F α : Type*} (block : O → B) :
    Measurable (restrictBlockParameters (F := F) (α := α) block) := by
  unfold restrictBlockParameters
  fun_prop

theorem restrictBlockParameters_cube_measurePreserving {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α] [DecidableEq α]
    (block : O → B) (hblock : Function.Injective block) :
    MeasurePreserving (restrictBlockParameters (F := F) (α := α) block)
      (blockCubeMeasure B F α) (blockCubeMeasure O F α) := by
  let e : O × F → B × F := fun z => (block z.1, z.2)
  have he : Function.Injective e := by
    intro x y hxy
    exact Prod.ext (hblock (congrArg (fun z : B × F => z.1) hxy))
      (congrArg (fun z : B × F => z.2) hxy)
  have hsel := finiteProductMarginal_measurePreserving
    (fun _ : B × F => scalarCubeMeasure α) e he
  change MeasurePreserving _ (scalarCubeProductMeasure (B × F) α)
    (scalarCubeProductMeasure (O × F) α) at hsel
  refine ⟨restrictBlockParameters_measurable block, ?_⟩
  change Measure.map (restrictBlockParameters block)
      (Measure.map (blockCubeFlatten B F α) (scalarCubeProductMeasure (B × F) α)) =
    Measure.map (blockCubeFlatten O F α) (scalarCubeProductMeasure (O × F) α)
  rw [Measure.map_map (restrictBlockParameters_measurable block)
    (blockCubeFlatten B F α).continuous.measurable]
  have hcomp : restrictBlockParameters block ∘ blockCubeFlatten B F α =
      blockCubeFlatten O F α ∘ (fun x : (B × F) → Option α → ℝ => fun z => x (e z)) := rfl
  rw [hcomp, ← Measure.map_map (blockCubeFlatten O F α).continuous.measurable hsel.measurable]
  exact congrArg (Measure.map (blockCubeFlatten O F α)) hsel.map_eq

theorem booleanMinorDeterminant_restrict {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) :
    booleanMinorDeterminant c sets block v r a =
      booleanMinorDeterminant (c ∘ block) sets id v r (restrictBlockParameters block a) :=
  congrArg Matrix.det (booleanSelectedMinor_restrict_eval c sets block v r a)

theorem booleanMinorDeterminant_sublevel_marginal {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (hblock : Function.Injective block)
    (v : F) (r : O → Option α) (u : ℝ) :
    (blockCubeMeasure B F α).real {a | |booleanMinorDeterminant c sets block v r a| ≤ u} =
      (blockCubeMeasure O F α).real {a | |booleanMinorDeterminant (c ∘ block) sets id v r a| ≤ u} := by
  have hs : MeasurableSet {a | |booleanMinorDeterminant (c ∘ block) sets id v r a| ≤ u} :=
    measurableSet_le (booleanMinorDeterminant_contDiff (c ∘ block) sets id v r).continuous.measurable.abs
      measurable_const
  have hm := (restrictBlockParameters_cube_measurePreserving (F := F) (α := α) block hblock).measureReal_preimage
    hs.nullMeasurableSet
  simpa only [Set.preimage_ofPred_eq, ← booleanMinorDeterminant_restrict] using hm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem scalarCubeGoodWeight_directional_le {I J α : Type*} [Fintype I] [Fintype J]
    [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (A : ℝ≥0) (hLip : LipschitzWith A ψ)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (d : J → (I → Option α → ℝ) → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) (L : J → ℝ≥0)
    (hder : ∀ i x, x ∈ scalarCubeProductDomain I α → ‖fderiv ℝ (d i) x‖ ≤ L i)
    (v : I → Option α → ℝ) :
    (∫ x, |fderiv ℝ (scalarCubeGoodWeight α ψ r κ d) x v|) ≤
      (∫ x, |fderiv ℝ (scalarCubeProductWeight α r) x v|) +
        (∑ i, (A : ℝ) / κ i * L i) * ‖v‖ := by
  have hb := scalarCubeProductWeight_spec (α := α) r hr
  have hθ : ContDiff ℝ 1 (sublevelCutoffProduct ψ κ d) :=
    (sublevelCutoffProduct_smooth ψ hψ κ d hd).of_le (by norm_num)
  have hS : 0 ≤ ∑ i, (A : ℝ) / κ i * L i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg A.coe_nonneg (hκ i).le) (L i).coe_nonneg)
  have hθbound (x) (hx : x ∈ tsupport (scalarCubeProductWeight α r)) :
      ‖fderiv ℝ (sublevelCutoffProduct ψ κ d) x‖ ≤ ∑ i, (A : ℝ) / κ i * L i :=
    (sublevelCutoffProduct_fderiv_norm_le ψ hψ hrange A hLip κ hκ d hd x).trans
      (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (hder i x (hb.2.2.1 hx)) (div_nonneg A.coe_nonneg (hκ i).le)))
  have h := weightedCutoff_derivative_integral_le volume _ _ hb.1 hb.2.1 hθ
    (sublevelCutoffProduct_range ψ hrange κ d) hS hθbound v
  exact h.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (mul_nonneg hS (norm_nonneg v)) hb.2.2.2.2))

theorem scalarCubeGoodWeight_derivative_budget {I J α : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype α] [DecidableEq α] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (A T : ℝ≥0)
    (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i)
    (d : J → (I → Option α → ℝ) → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) (L : J → ℝ≥0)
    (hder : ∀ i x, x ∈ scalarCubeProductDomain I α → ‖fderiv ℝ (d i) x‖ ≤ L i) :
    (∑ i, ∑ j : Option α, ∫ x,
      |fderiv ℝ (scalarCubeGoodWeight α ψ r κ d) x (Pi.single i (Pi.single j 1))|) ≤
      (∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((Fintype.card α : ℝ) + 1) ^ 2 * T / r i) +
        (Fintype.card I : ℝ) * ((Fintype.card α : ℝ) + 1) *
          (∑ i, (A : ℝ) / κ i * L i) := by
  let S := ∑ i, (A : ℝ) / κ i * L i
  have hcoord (i : I) (j : Option α) :
      (∫ x, |fderiv ℝ (scalarCubeGoodWeight α ψ r κ d) x (Pi.single i (Pi.single j 1))|) ≤
        (∫ x, |fderiv ℝ (scalarCubeProductWeight α r) x (Pi.single i (Pi.single j 1))|) + S := by
    have h := scalarCubeGoodWeight_directional_le ψ hψ hrange A hLip r hr κ hκ d hd L hder
      (Pi.single i (Pi.single j 1))
    simpa only [Pi.norm_single, norm_one, mul_one] using h
  calc
    _ ≤ ∑ i, ∑ j : Option α,
        ((∫ x, |fderiv ℝ (scalarCubeProductWeight α r) x (Pi.single i (Pi.single j 1))|) + S) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcoord i j))
    _ = (∑ i, ∑ j : Option α,
        ∫ x, |fderiv ℝ (scalarCubeProductWeight α r) x (Pi.single i (Pi.single j 1))|) +
        (Fintype.card I : ℝ) * ((Fintype.card α : ℝ) + 1) * S := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_option, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := add_le_add (scalarCubeProductWeight_derivative_budget (α := α) r hr T hTransition) le_rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

noncomputable def booleanCubeGoodWeight {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ)
    (r : B × Fin h → ℝ) (κ : J → ℝ) : (BlockParameter B (Fin h) α → ℝ) → ℝ :=
  blockCubeWeight (scalarCubeGoodWeight α ψ r κ
    (fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j)))

theorem booleanCubeGoodWeight_spec {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i) :
    let w := booleanCubeGoodWeight c sets block v sel ψ r κ
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ a, 0 ≤ w a) ∧ (∫ a, |w a|) ≤ 1 ∧
      ∀ a ∈ tsupport w, (∀ z, |a z| ≤ 1) ∧
        ∀ j, κ j ≤ |booleanMinorDeterminant (c j) sets (block j) v (sel j) a| := by
  let d := fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j)
  have hd := fun j => booleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j)
  have hs := scalarCubeGoodWeight_spec ψ hψ hrange hzero r hr κ hκ d hd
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
    have hj := (hs.2.2.1 ha).2 j
    change κ j ≤ |booleanMinorDeterminant (c j) sets (block j) v (sel j)
      (blockCubeFlatten B (Fin h) α ((blockCubeFlatten B (Fin h) α).symm a))| at hj
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hj

theorem booleanCubeGoodWeight_mass_lower {B O J α : Type*}
    [Fintype B] [Fintype O] [Fintype J] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : J → B → ℝ) (sets : O → Finset α) (block : J → O → B) {h : ℕ}
    (v : Fin h) (sel : J → O → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (r : B × Fin h → ℝ) (hr : ∀ i, 0 < r i) (κ : J → ℝ) (hκ : ∀ i, 0 < κ i) :
    1 - scalarCubeBoundaryConstant α * ∑ i, r i -
        ∑ j, (blockCubeMeasure B (Fin h) α).real
          {a | |booleanMinorDeterminant (c j) sets (block j) v (sel j) a| < 2 * κ j} ≤
      ∫ a, booleanCubeGoodWeight c sets block v sel ψ r κ a := by
  unfold booleanCubeGoodWeight
  rw [blockCubeWeight_integral]
  have hs := scalarCubeGoodWeight_mass_lower ψ hψ hrange hone r hr κ hκ
    (fun j => booleanCubeDeterminant (c j) sets (block j) v (sel j))
    (fun j => booleanCubeDeterminant_contDiff (c j) sets (block j) v (sel j))
  simp_rw [booleanCubeDeterminant_sublevel_probability] at hs
  exact hs

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

noncomputable def jointBooleanGoodWeight {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) : (JointBlockParameter B h α → ℝ) → ℝ :=
  sigmaAxisWeight (fun d => booleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ (r d) (fun _ => κ d))

theorem jointBooleanGoodWeight_spec {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) :
    let w := jointBooleanGoodWeight c sets block v sel ψ r κ
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∫ x, |w x|) ≤ 1 ∧
      ∀ x ∈ tsupport w, (∀ s, |x s| ≤ 1) ∧ ∀ d, κ d ≤
        |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d) (fun i => x ⟨d, i⟩)| := by
  have hs (d : D) := booleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (v d) (fun _ => sel d) ψ hψ hrange hzero (r d) (hr d)
    (fun _ => κ d) (fun _ => hκ d)
  refine ⟨sigmaAxisWeight_contDiff _ (fun d => (hs d).1),
    sigmaAxisWeight_compact _ (fun d => (hs d).2.1),
    sigmaAxisWeight_nonneg _ (fun d => (hs d).2.2.1),
    sigmaAxisWeight_abs_mass_le_one _ (fun d => (hs d).2.2.2.1), ?_⟩
  intro x hx
  have hp (d : D) := (hs d).2.2.2.2 _ (sigmaAxisWeight_tsupport _ hx d)
  exact ⟨fun s => (hp s.1).1 s.2, fun d => (hp d).2 ()⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CanonicalRawSampler
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def canonicalScaledProductArrayJet {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) : (Σ d, O d) → ℝ :=
  scaledProductArrayJet h c sets terms weight exponent (fun d j v => .inr ⟨d, j, v⟩)
    coefficientIndex (canonicalTupleInput extra) Q scale constant t z x

theorem canonicalScaledProductArrayJet_eq {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    canonicalScaledProductArrayJet h c sets terms weight exponent coefficientIndex extra Q scale constant t z x =
      booleanConstantJet sets constant + coefficientArraySampler h c sets terms weight exponent
        coefficientIndex (canonicalTupleInput extra) t z x :=
  scaledProductArrayJet_eq h c sets terms weight exponent _ coefficientIndex (canonicalTupleInput extra)
    (fun _ _ _ _ => rfl) Q scale constant hQ hscale t z x

theorem canonicalScaledProductArrayJet_zero {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    canonicalScaledProductArrayJet h c sets terms weight exponent coefficientIndex extra Q scale constant 0 z x =
      booleanConstantJet sets constant + jointBooleanSampler h c sets x := by
  rw [canonicalScaledProductArrayJet_eq h c sets terms weight exponent coefficientIndex extra Q scale constant hQ hscale,
    coefficientArraySampler_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SlicedRemainderDensityFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {T G : Type*} [MeasurableSpace T] [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

omit [MeasurableNeg G] in
theorem realDensityMeasure_map_add_right (μ : Measure G) [μ.IsAddLeftInvariant]
    (f : G → ℝ) (a : G) :
    (realDensityMeasure μ f).map (fun u => u + a) =
      realDensityMeasure μ (fun y => f (y - a)) := by
  have h := realDensityMeasure_map_equiv (MeasurableEquiv.addRight a) μ f
  simpa only [MeasurableEquiv.symm_addRight, MeasurableEquiv.coe_addRight,
    map_add_right_eq_self, sub_eq_add_neg] using h

theorem haarShiftDensity_image_law (μ : Measure G) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1) :
    (ν.prod (realDensityMeasure μ f)).map (fun p => p.2 + z p.1) =
      realDensityMeasure μ (haarShiftDensity ν z f) := by
  let _ := realDensityMeasure_probability μ f hfi hf0 hmass
  apply densityMixture_image_law ν (realDensityMeasure μ f) μ _
    (measurable_snd.add (hz.comp measurable_fst)) (fun t y => f (y - z t))
  · exact hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  · exact fun t => ⟨fun y => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩
  · exact fun t => realDensityMeasure_map_add_right μ f (z t)

theorem realDensityMeasure_le_of_cap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {C : ℝ} (hcap : ∀ x, f x ≤ C) :
    realDensityMeasure μ f ≤ ENNReal.ofReal C • μ := by
  change μ.withDensity (fun x => ENNReal.ofReal (f x)) ≤ _
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all μ (fun x => ENNReal.ofReal_le_ofReal (hcap x)))

theorem haarShiftDensity_image_le (μ : Measure G) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f μ) {C : ℝ} (hcap : ∀ x, f x ∈ Set.Icc (0 : ℝ) C)
    (hmass : (∫ x, f x ∂μ) = 1) :
    (ν.prod (realDensityMeasure μ f)).map (fun p => p.2 + z p.1) ≤ ENNReal.ofReal C • μ := by
  rw [haarShiftDensity_image_law μ ν hz hf hfi (fun x => (hcap x).1) hmass]
  exact realDensityMeasure_le_of_cap μ _ (fun y => (haarShiftDensity_cap ν hz hf hcap y).2)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {D : Type*} [Fintype D] {I O : D → Type*}
  [∀ d, Fintype (I d)] [∀ d, Fintype (O d)]

noncomputable def sigmaAxisMeasure (μ : ∀ d, Measure (I d → ℝ)) : Measure ((Σ d, I d) → ℝ) :=
  Measure.map (sigmaAxisCoordinates I).symm (Measure.pi μ)

instance sigmaAxisMeasure_probability (μ : ∀ d, Measure (I d → ℝ))
    [∀ d, IsProbabilityMeasure (μ d)] : IsProbabilityMeasure (sigmaAxisMeasure μ) := by
  unfold sigmaAxisMeasure
  infer_instance

theorem sigmaAxisMeasure_projection (μ : ∀ d, Measure (I d → ℝ))
    [∀ d, IsProbabilityMeasure (μ d)] (d : D) :
    MeasurePreserving (sigmaAxisProjection I d) (sigmaAxisMeasure μ) (μ d) := by
  refine ⟨(sigmaAxisProjection I d).continuous.measurable, ?_⟩
  rw [sigmaAxisMeasure, Measure.map_map (sigmaAxisProjection I d).continuous.measurable
    (sigmaAxisCoordinates I).symm.continuous.measurable]
  exact (measurePreserving_eval μ d).map_eq

theorem sigmaAxisMeasure_integral (μ : ∀ d, Measure (I d → ℝ))
    (f : ((Σ d, I d) → ℝ) → ℝ) :
    (∫ x, f x ∂sigmaAxisMeasure μ) =
      ∫ x, f ((sigmaAxisCoordinates I).symm x) ∂Measure.pi μ :=
  (sigmaAxisCoordinates I).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map f

omit [∀ d, Fintype (O d)] in
theorem sigmaAxisSampler_measurable (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (hU : ∀ d, Measurable (U d)) : Measurable (sigmaAxisSampler U) :=
  Measurable.of_eval (fun s => (measurable_pi_apply s.2).comp
    ((hU s.1).comp (sigmaAxisProjection I s.1).continuous.measurable))

theorem sigmaAxisSampler_image_law (μ : ∀ d, Measure (I d → ℝ))
    [∀ d, IsProbabilityMeasure (μ d)]
    (U : ∀ d, (I d → ℝ) → (O d → ℝ)) (hU : ∀ d, Measurable (U d)) :
    Measure.map (sigmaAxisSampler U) (sigmaAxisMeasure μ) =
      sigmaAxisMeasure (fun d => Measure.map (U d) (μ d)) := by
  let : ∀ d, IsProbabilityMeasure (Measure.map (U d) (μ d)) :=
    fun d => inferInstance
  rw [sigmaAxisMeasure, Measure.map_map (sigmaAxisSampler_measurable U hU)
    (sigmaAxisCoordinates I).symm.continuous.measurable]
  have he : sigmaAxisSampler U ∘ (sigmaAxisCoordinates I).symm =
      (sigmaAxisCoordinates O).symm ∘ (fun x d => U d (x d)) := rfl
  have hPi : Measurable (fun x : ∀ d, I d → ℝ => fun d => U d (x d)) :=
    Measurable.of_eval (fun d => (hU d).comp (measurable_pi_apply d))
  rw [he, ← Measure.map_map (sigmaAxisCoordinates O).symm.continuous.measurable
    hPi]
  rw [Measure.pi_map_pi (fun d => (hU d).aemeasurable)]
  rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)]

theorem sigmaAxisMeasure_withDensity (μ : ∀ d, Measure (I d → ℝ)) [∀ d, SigmaFinite (μ d)]
    (f : ∀ d, (I d → ℝ) → ℝ) (hf : ∀ d, Integrable (f d) (μ d)) (hf0 : ∀ d x, 0 ≤ f d x) :
    sigmaAxisMeasure (fun d => realDensityMeasure (μ d) (f d)) =
      realDensityMeasure (sigmaAxisMeasure μ) (sigmaAxisWeight f) := by
  unfold sigmaAxisMeasure
  rw [realDensityMeasure_pi μ f hf hf0]
  exact realDensityMeasure_map_equiv
    (sigmaAxisCoordinates I).symm.toHomeomorph.toMeasurableEquiv _ _

theorem sigmaAxisMeasure_volume :
    sigmaAxisMeasure (fun d => (volume : Measure (I d → ℝ))) = volume :=
  (sigmaAxisCoordinates_symm_measurePreserving I).map_eq

theorem sigmaAxisMeasure_density (f : ∀ d, (I d → ℝ) → ℝ)
    (hf : ∀ d, Integrable (f d)) (hf0 : ∀ d x, 0 ≤ f d x) :
    sigmaAxisMeasure (fun d => realDensityMeasure volume (f d)) =
      realDensityMeasure volume (sigmaAxisWeight f) := by
  rw [sigmaAxisMeasure_withDensity _ f hf hf0, sigmaAxisMeasure_volume]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem sigmaAxisMeasure_unitBox {D : Type*} [Fintype D] (I : D → Type*) [∀ d, Fintype (I d)] :
    sigmaAxisMeasure (fun d => unitBoxMeasure (I d)) = unitBoxMeasure (Σ d, I d) := by
  unfold sigmaAxisMeasure
  simp_rw [unitBoxMeasure_eq_pi]
  exact sigmaProductMeasure_flatten (fun _ : Σ d, I d => unitScalarMeasure)

theorem realDensityMeasure_unit_lift (f : ℝ → ℝ) :
    (realDensityMeasure volume f).map (fun x (_ : Unit) => x) =
      realDensityMeasure volume (fun v : Unit → ℝ => f (v ())) := by
  have hvol := (volume_preserving_funUnique Unit ℝ).symm (MeasurableEquiv.funUnique Unit ℝ)
  have he := realDensityMeasure_map_equiv (MeasurableEquiv.funUnique Unit ℝ).symm volume f
  rw [hvol.map_eq] at he
  exact he

theorem unit_lift_integral (f : ℝ → ℝ) :
    (∫ v : Unit → ℝ, f (v ())) = ∫ x, f x :=
  (volume_preserving_funUnique Unit ℝ).integral_comp (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding f

theorem scalarJoint_image_density
    {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)]
    (F : ∀ d, (I d → ℝ) → ℝ) (hF : ∀ d, Measurable (F d)) (f : D → ℝ → ℝ)
    (_hf : ∀ d, Integrable (f d)) (hf0 : ∀ d x, 0 ≤ f d x) (hfm : ∀ d, (∫ x, f d x) = 1)
    (hlaw : ∀ d, (unitBoxMeasure (I d)).map (F d) = realDensityMeasure volume (f d))
    (shift : D → ℝ) :
    (unitBoxMeasure (Σ d, I d)).map
        (fun x (o : Σ _d : D, Unit) => shift o.1 + F o.1 (fun i => x ⟨o.1, i⟩)) =
      realDensityMeasure volume
        (sigmaAxisWeight (fun d (v : Unit → ℝ) => f d (v () - shift d))) := by
  let U := fun d (x : I d → ℝ) (_ : Unit) => shift d + F d x
  have hU (d) : Measurable (U d) := Measurable.of_eval (fun _ => measurable_const.add (hF d))
  have hsingle (d) : (unitBoxMeasure (I d)).map (U d) =
      realDensityMeasure volume (fun v : Unit → ℝ => f d (v () - shift d)) := by
    have ha : Measurable (fun x : ℝ => x + shift d) := measurable_id.add measurable_const
    have hc : Measurable (fun x : ℝ => fun _ : Unit => x) := Measurable.of_eval (fun _ => measurable_id)
    rw [← realDensityMeasure_unit_lift (fun y => f d (y - shift d)), ← realDensityMeasure_map_add_right,
      ← hlaw d, Measure.map_map ha (hF d), Measure.map_map hc (ha.comp (hF d))]
    congr 1
    funext x u
    exact add_comm _ _
  have hi (d) : Integrable (fun v : Unit → ℝ => f d (v () - shift d)) := by
    apply Integrable.of_integral_ne_zero
    rw [unit_lift_integral (fun y => f d (y - shift d)), integral_sub_right_eq_self, hfm d]
    exact one_ne_zero
  rw [← sigmaAxisMeasure_unitBox I]
  change (sigmaAxisMeasure (fun d => unitBoxMeasure (I d))).map (sigmaAxisSampler U) = _
  rw [sigmaAxisSampler_image_law _ U hU]
  simp_rw [hsingle]
  exact sigmaAxisMeasure_density _ hi (fun d v => hf0 d _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]

noncomputable def principalProductValue (c : B → ℝ) (x : B × F → ℝ) : ℝ :=
  ∑ b, c b * ∏ k, x (b, k)

omit [DecidableEq B] [DecidableEq F] in
theorem principalProductValue_measurable [DecidableEq B] [DecidableEq F] (c : B → ℝ) :
    Measurable (principalProductValue (F := F) c) := by
  unfold principalProductValue
  fun_prop

noncomputable def booleanOneCubeEndpoints (c : B → ℝ)
    (a : BlockParameter B F (Fin 1) → ℝ) : ℝ × ℝ :=
  (booleanSamplerMap c id a ∅,
    booleanSamplerMap c id a ∅ + booleanSamplerMap c id a {0})

omit [DecidableEq B] [DecidableEq F] in
theorem booleanOneCubeEndpoints_eq [DecidableEq B] [DecidableEq F]
    (c : B → ℝ) (a : BlockParameter B F (Fin 1) → ℝ) :
    booleanOneCubeEndpoints c a =
      (principalProductValue c (fun i => a (i.1, i.2, none)),
        principalProductValue c (fun i => a (i.1, i.2, none) + a (i.1, i.2, some 0))) := by
  have hpow : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  simp [booleanOneCubeEndpoints, booleanSamplerMap_formula, booleanCoefficient,
    hpow, principalProductValue, Fintype.sum_option, booleanFeature]

theorem booleanOneCubeEndpoints_measurable (c : B → ℝ) :
    Measurable (booleanOneCubeEndpoints (F := F) c) := by
  change Measurable (fun a => booleanOneCubeEndpoints (F := F) c a)
  simp_rw [booleanOneCubeEndpoints_eq]
  exact ((principalProductValue_measurable c).comp (by fun_prop)).prodMk
    ((principalProductValue_measurable c).comp (by fun_prop))

theorem booleanOneCubeEndpoints_image (c : B → ℝ) :
    (blockCubeMeasure B F (Fin 1)).map (booleanOneCubeEndpoints c) =
      ((unitBoxMeasure (B × F)).map (principalProductValue c)).prod
        ((unitBoxMeasure (B × F)).map (principalProductValue c)) := by
  rw [blockCubeMeasure,
    Measure.map_map (booleanOneCubeEndpoints_measurable c)
      (blockCubeFlatten B F (Fin 1)).continuous.measurable]
  have he : booleanOneCubeEndpoints c ∘ blockCubeFlatten B F (Fin 1) =
      (fun a => (principalProductValue c (fun i => a i none),
        principalProductValue c (fun i => a i none + a i (some 0)))) := by
    funext a
    rw [Function.comp_apply, booleanOneCubeEndpoints_eq]
    rfl
  rw [he]
  exact scalarOneCube_product_image (B × F) (principalProductValue c)
    (principalProductValue_measurable c)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointBooleanSource (h : D → ℕ) : Measure (JointBlockParameter B h α → ℝ) :=
  sigmaAxisMeasure (fun d => blockCubeMeasure (B d) (Fin (h d)) α)

instance jointBooleanSource_probability (h : D → ℕ) :
    IsProbabilityMeasure (jointBooleanSource (B := B) (α := α) h) := by
  unfold jointBooleanSource
  infer_instance

theorem jointBooleanSampler_image_law (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) :
    Measure.map (jointBooleanSampler h c sets) (jointBooleanSource h) =
      sigmaAxisMeasure (fun d => Measure.map (booleanSamplerMap (F := Fin (h d)) (c d) (sets d))
        (blockCubeMeasure (B d) (Fin (h d)) α)) :=
  sigmaAxisSampler_image_law _ _ (fun d => (booleanSamplerMap_contDiff (c d) (sets d)).continuous.measurable)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]

noncomputable def principalSliceValue (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B × F → ℝ) : ℝ :=
  ∑ b, c b * ∏ k, (lower (b, k) + width (b, k) * x (b, k))

omit [DecidableEq B] [DecidableEq F] in
theorem principalSliceValue_measurable [DecidableEq B] [DecidableEq F]
    (c : B → ℝ) (lower width : B × F → ℝ) :
    Measurable (principalSliceValue c lower width) := by
  unfold principalSliceValue
  fun_prop

def blockCubeShiftScale (lower width : B × F → ℝ)
    (a : BlockParameter B F (Fin 1) → ℝ) (j : BlockParameter B F (Fin 1)) : ℝ :=
  match j.2.2 with
  | none => lower (j.1, j.2.1) + width (j.1, j.2.1) * a j
  | some _ => width (j.1, j.2.1) * a j

omit [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F] in
theorem blockCubeShiftScale_measurable [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]
    (lower width : B × F → ℝ) :
    Measurable (blockCubeShiftScale lower width) := by
  apply Measurable.of_eval
  intro j
  rcases j with ⟨b, k, r⟩
  cases r <;> dsimp only [blockCubeShiftScale] <;> fun_prop

theorem booleanOneCube_shiftScale (c : B → ℝ) (lower width : B × F → ℝ)
    (a : BlockParameter B F (Fin 1) → ℝ) :
    booleanOneCubeEndpoints c (blockCubeShiftScale lower width a) =
      (principalSliceValue c lower width (fun i => a (i.1, i.2, none)),
        principalSliceValue c lower width
          (fun i => a (i.1, i.2, none) + a (i.1, i.2, some 0))) := by
  rw [booleanOneCubeEndpoints_eq]
  simp only [principalProductValue, blockCubeShiftScale, principalSliceValue,
    mul_add, add_assoc]

theorem slicedBooleanOneCube_image (c : B → ℝ) (lower width : B × F → ℝ) :
    ((blockCubeMeasure B F (Fin 1)).map (blockCubeShiftScale lower width)).map
      (booleanOneCubeEndpoints c) =
      ((unitBoxMeasure (B × F)).map (principalSliceValue c lower width)).prod
        ((unitBoxMeasure (B × F)).map (principalSliceValue c lower width)) := by
  rw [blockCubeMeasure,
    Measure.map_map (blockCubeShiftScale_measurable lower width)
      (blockCubeFlatten B F (Fin 1)).continuous.measurable,
    Measure.map_map (booleanOneCubeEndpoints_measurable c)
      ((blockCubeShiftScale_measurable lower width).comp
        (blockCubeFlatten B F (Fin 1)).continuous.measurable)]
  have he : booleanOneCubeEndpoints c ∘
      (blockCubeShiftScale lower width ∘ blockCubeFlatten B F (Fin 1)) =
      (fun a => (principalSliceValue c lower width (fun i => a i none),
        principalSliceValue c lower width (fun i => a i none + a i (some 0)))) := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, booleanOneCube_shiftScale]
    rfl
  rw [he]
  exact scalarOneCube_product_image (B × F) (principalSliceValue c lower width)
    (principalSliceValue_measurable c lower width)

end Erdos3

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def packPair (x : Fin 2 → (ι → ℝ) × ℝ) : PairInput ι :=
  (((x 0).1, (x 1).1), ((x 0).2, (x 1).2))

theorem packPair_measurePreserving :
    MeasurePreserving (packPair (ι := ι))
      (Measure.pi (fun _ : Fin 2 => (unitBoxMeasure ι).prod unitScalarMeasure))
      (pairSource ι) := by
  have hs := measurePreserving_arrowProdEquivProdArrow (ι → ℝ) ℝ (Fin 2)
    (fun _ => unitBoxMeasure ι) (fun _ => unitScalarMeasure)
  exact ((measurePreserving_finTwoArrow (unitBoxMeasure ι)).prod
    (measurePreserving_finTwoArrow unitScalarMeasure)).comp hs

def packFour (x : Fin 4 → (ι → ℝ) × ℝ) : FourInput ι :=
  (packPair ![x 2, x 3], packPair ![x 0, x 1])

theorem packFour_measurePreserving :
    MeasurePreserving (packFour (ι := ι))
      (Measure.pi (fun _ : Fin 4 => (unitBoxMeasure ι).prod unitScalarMeasure))
      (fourSource ι) := by
  let μ := (unitBoxMeasure ι).prod unitScalarMeasure
  have hr := measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin 2 => μ)
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
  have hc := (finiteArray_uncurry_measurePreserving (fun (_ : Fin 2) (_ : Fin 2) => μ)).symm
    (MeasurableEquiv.curry (Fin 2) (Fin 2) ((ι → ℝ) × ℝ)).symm
  have hp := measurePreserving_pi (fun _ : Fin 2 => Measure.pi (fun _ : Fin 2 => μ))
    (fun _ : Fin 2 => pairSource ι) (fun _ => packPair_measurePreserving (ι := ι))
  have ht := measurePreserving_finTwoArrow (pairSource ι)
  have hw := Measure.measurePreserving_swap (μ := pairSource ι) (ν := pairSource ι)
  exact hw.comp (ht.comp (hp.comp (hc.comp hr)))

def fourBoxPacking (x : Fin 4 × Option ι → ℝ) : FourInput ι :=
  packFour (fun b => ((fun i => x (b, some i)), x (b, none)))

theorem fourBoxPacking_measurePreserving :
    MeasurePreserving (fourBoxPacking (ι := ι))
      (unitBoxMeasure (Fin 4 × Option ι)) (fourSource ι) := by
  have hc := unitBoxMeasure_curry (Fin 4) (Option ι)
  have hp := measurePreserving_pi (fun _ : Fin 4 => unitBoxMeasure (Option ι))
    (fun _ : Fin 4 => (unitBoxMeasure ι).prod unitScalarMeasure)
    (fun _ => unitBoxMeasure_option ι)
  exact packFour_measurePreserving.comp (hp.comp hc)

noncomputable def fourBoxValue (B : Fin 4 → SlicedProductBlock ι)
    (x : Fin 4 × Option ι → ℝ) : ℝ :=
  ∑ b, (B b).value (fun i => x (b, some i)) (x (b, none))

theorem fourBoxValue_eq (B : Fin 4 → SlicedProductBlock ι) (x : Fin 4 × Option ι → ℝ) :
    fourBoxValue B x = fourValue (B 0) (B 1) (B 2) (B 3) (fourBoxPacking x) := by
  simp [fourBoxValue, Fin.sum_univ_four, fourValue, fourBoxPacking, packFour, packPair,
    pairValue, add_assoc]

theorem fourBoxValue_image (B : Fin 4 → SlicedProductBlock ι)
    (hB : ∀ b, (B b).Admissible) :
    (unitBoxMeasure (Fin 4 × Option ι)).map (fourBoxValue B) =
      realDensityMeasure volume (fourDensity (B 0) (B 1) (B 2) (B 3)) := by
  have h := fourSource_image (hB 0) (hB 1) (hB 2) (hB 3)
  rw [← fourBoxPacking_measurePreserving.map_eq,
    Measure.map_map (fourValue_measurable _ _ _ _) fourBoxPacking_measurePreserving.measurable] at h
  simpa only [Function.comp_def, ← fourBoxValue_eq] using h

end Erdos3.SlicedProductBlock

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {B ι : Type*} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]

def principalSliceBlock (c : B → ℝ) (lower width : B × Option ι → ℝ) (b : B) :
    SlicedProductBlock ι where
  coefficient := c b
  lower i := lower (b, some i)
  width i := width (b, some i)
  lastLower := lower (b, none)
  lastWidth := width (b, none)

omit [DecidableEq B] [DecidableEq ι] in
theorem principalSliceValue_eq_blocks [DecidableEq B] [DecidableEq ι]
    (c : B → ℝ) (lower width : B × Option ι → ℝ)
    (x : B × Option ι → ℝ) :
    principalSliceValue c lower width x =
      ∑ b, (principalSliceBlock c lower width b).value (fun i => x (b, some i)) (x (b, none)) := by
  unfold principalSliceValue SlicedProductBlock.value SlicedProductBlock.prefixProduct
  simp only [Fintype.prod_option, principalSliceBlock]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem principalSliceValue_four_image (c : Fin 4 → ℝ)
    (lower width : Fin 4 × Option ι → ℝ)
    (hB : ∀ b, (principalSliceBlock c lower width b).Admissible) :
    (unitBoxMeasure (Fin 4 × Option ι)).map (principalSliceValue c lower width) =
      realDensityMeasure volume
        (SlicedProductBlock.fourDensity (principalSliceBlock c lower width 0)
          (principalSliceBlock c lower width 1) (principalSliceBlock c lower width 2)
          (principalSliceBlock c lower width 3)) := by
  have he : principalSliceValue c lower width =
      SlicedProductBlock.fourBoxValue (principalSliceBlock c lower width) := by
    funext x
    exact principalSliceValue_eq_blocks c lower width x
  rw [he]
  exact SlicedProductBlock.fourBoxValue_image (principalSliceBlock c lower width) hB

theorem slicedBooleanOneCube_four_density (c : Fin 4 → ℝ)
    (lower width : Fin 4 × Option ι → ℝ)
    (hB : ∀ b, (principalSliceBlock c lower width b).Admissible) :
    ((blockCubeMeasure (Fin 4) (Option ι) (Fin 1)).map (blockCubeShiftScale lower width)).map
      (booleanOneCubeEndpoints c) =
      realDensityMeasure (volume.prod volume)
        (SlicedProductBlock.twoSiteDensity (principalSliceBlock c lower width)) := by
  rw [slicedBooleanOneCube_image, principalSliceValue_four_image c lower width hB]
  have hp := SlicedProductBlock.fourDensity_probability_density (hB 0) (hB 1) (hB 2) (hB 3)
  have hm := (SlicedProductBlock.fourDensity_lipschitz (hB 0) (hB 1) (hB 2) (hB 3)).continuous.measurable
  exact binaryDensity_measure _ _ _ _ hm hm hp.1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem independentShiftDensity_of_image {T X : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : T → ℝ) (F : X → ℝ) (hz : Measurable z) (hF : Measurable F)
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfmass : (∫ x, f x) = 1)
    (hlaw : ν.map F = realDensityMeasure volume f) :
    (μ.prod ν).map (fun p => F p.2 + z p.1) =
      realDensityMeasure volume (independentShiftDensity μ z f) := by
  apply densityMixture_image_law μ ν volume _
    ((hF.comp measurable_snd).add (hz.comp measurable_fst))
    (fun t x => f (x - z t))
  · exact hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  · intro t
    exact ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hfmass⟩
  · intro t
    have hshift : Measurable (fun u : ℝ => u + z t) := measurable_id.add_const _
    rw [← realDensityMeasure_map_add_right volume f (z t), ← hlaw,
      Measure.map_map hshift hF]
    rfl

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]

def principalSumBoxSplit (x : (Fin 4 ⊕ J) × Option ι → ℝ) :
    (Fin 4 × Option ι → ℝ) × (J × Option ι → ℝ) :=
  ((fun p => x (.inl p.1, p.2)), (fun p => x (.inr p.1, p.2)))

omit [DecidableEq J] [DecidableEq ι] in
theorem principalSumBoxSplit_measurePreserving [DecidableEq J] [DecidableEq ι] :
    MeasurePreserving (principalSumBoxSplit (J := J) (ι := ι))
      (unitBoxMeasure ((Fin 4 ⊕ J) × Option ι))
      ((unitBoxMeasure (Fin 4 × Option ι)).prod (unitBoxMeasure (J × Option ι))) := by
  exact (unitBoxMeasure_sum (Fin 4 × Option ι) (J × Option ι)).comp
    (unitBoxMeasure_reindex (Equiv.sumProdDistrib (Fin 4) J (Option ι)))

omit [DecidableEq J] [DecidableEq ι] in
theorem principalSliceValue_sum [DecidableEq J] [DecidableEq ι] (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (x : (Fin 4 ⊕ J) × Option ι → ℝ) :
    principalSliceValue c lower width x =
      principalSliceValue (fun b => c (.inl b))
        (fun p => lower (.inl p.1, p.2)) (fun p => width (.inl p.1, p.2))
        (principalSumBoxSplit x).1 +
      principalSliceValue (fun b => c (.inr b))
        (fun p => lower (.inr p.1, p.2)) (fun p => width (.inr p.1, p.2))
        (principalSumBoxSplit x).2 := by
  simp only [principalSliceValue, Fintype.sum_sum_type, principalSumBoxSplit]

noncomputable def principalFourRemainderDensity (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ) : ℝ → ℝ :=
  independentShiftDensity (unitBoxMeasure (J × Option ι))
    (principalSliceValue (fun b => c (.inr b))
      (fun p => lower (.inr p.1, p.2)) (fun p => width (.inr p.1, p.2)))
    (SlicedProductBlock.fourDensity
      (principalSliceBlock c lower width (.inl 0))
      (principalSliceBlock c lower width (.inl 1))
      (principalSliceBlock c lower width (.inl 2))
      (principalSliceBlock c lower width (.inl 3)))

theorem principalSliceValue_extra_image (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible) :
    (unitBoxMeasure ((Fin 4 ⊕ J) × Option ι)).map (principalSliceValue c lower width) =
      realDensityMeasure volume (principalFourRemainderDensity c lower width) := by
  let F := principalSliceValue (fun b => c (.inl b))
    (fun p => lower (.inl p.1, p.2)) (fun p => width (.inl p.1, p.2))
  let z := principalSliceValue (fun b => c (.inr b))
    (fun p => lower (.inr p.1, p.2)) (fun p => width (.inr p.1, p.2))
  let f := SlicedProductBlock.fourDensity
    (principalSliceBlock c lower width (.inl 0))
    (principalSliceBlock c lower width (.inl 1))
    (principalSliceBlock c lower width (.inl 2))
    (principalSliceBlock c lower width (.inl 3))
  have hF : Measurable F := principalSliceValue_measurable _ _ _
  have hz : Measurable z := principalSliceValue_measurable _ _ _
  have hf : Measurable f :=
    (SlicedProductBlock.fourDensity_lipschitz (hB 0) (hB 1) (hB 2) (hB 3)).continuous.measurable
  have hp := SlicedProductBlock.fourDensity_probability_density (hB 0) (hB 1) (hB 2) (hB 3)
  have hlaw : (unitBoxMeasure (Fin 4 × Option ι)).map F = realDensityMeasure volume f :=
    principalSliceValue_four_image _ _ _ hB
  have h := independentShiftDensity_of_image (unitBoxMeasure (J × Option ι))
    (unitBoxMeasure (Fin 4 × Option ι)) z F hz hF f hf hp.2.1 hp.1 hp.2.2 hlaw
  have hs := (Measure.measurePreserving_swap
    (μ := unitBoxMeasure (Fin 4 × Option ι)) (ν := unitBoxMeasure (J × Option ι))).comp
      (principalSumBoxSplit_measurePreserving (J := J) (ι := ι))
  have hm : Measurable (fun p : (J × Option ι → ℝ) × (Fin 4 × Option ι → ℝ) =>
      F p.2 + z p.1) := (hF.comp measurable_snd).add (hz.comp measurable_fst)
  rw [← hs.map_eq, Measure.map_map hm hs.measurable] at h
  have he : (fun p => F p.2 + z p.1) ∘ (Prod.swap ∘ principalSumBoxSplit) =
      principalSliceValue c lower width := by
    funext x
    exact (principalSliceValue_sum c lower width x).symm
  rw [he] at h
  exact h

theorem principalFourRemainderDensity_bounds (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ b : Fin 4, a ≤ |c (.inl b)|)
    (hw : ∀ (b : Fin 4) i, δ ≤ width (.inl b, i)) :
    let K := SlicedProductBlock.uniformCap ι (a * δ ^ (Fintype.card ι + 1))
      (mul_pos ha (pow_pos hδ _))
    (∀ x, principalFourRemainderDensity c lower width x ∈ Set.Icc (0 : ℝ) K) ∧
      LipschitzWith (K * (2 * K)) (principalFourRemainderDensity c lower width) ∧
      Integrable (principalFourRemainderDensity c lower width) ∧
      (∫ x, principalFourRemainderDensity c lower width x) = 1 := by
  dsimp only
  let B := fun b : Fin 4 => principalSliceBlock c lower width (.inl b)
  have hb := SlicedProductBlock.fourDensity_of_uniform_slice_width B hB ha hδ hc
    (fun b => hw b none) (fun b i => hw b (some i))
  have hp := SlicedProductBlock.fourDensity_probability_density (hB 0) (hB 1) (hB 2) (hB 3)
  have hm := hb.2.continuous.measurable
  have hz := principalSliceValue_measurable (fun b => c (.inr b))
    (fun p => lower (.inr p.1, p.2)) (fun p => width (.inr p.1, p.2))
  have hi := independentShiftDensity_probability_density (unitBoxMeasure (J × Option ι))
    hz hm hp.2.1 hp.1 hp.2.2
  refine ⟨independentShiftDensity_cap _ hz hm hb.1, ?_, hi.2.1, hi.2.2⟩
  apply independentShiftDensity_lipschitz _ hz _ hb.2
  intro x
  rw [Real.norm_of_nonneg (hb.1 x).1]
  exact (hb.1 x).2

theorem principalFourRemainderDensity_probability (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible) :
    (∀ x, 0 ≤ principalFourRemainderDensity c lower width x) ∧
      Integrable (principalFourRemainderDensity c lower width) ∧
      (∫ x, principalFourRemainderDensity c lower width x) = 1 := by
  have hp := SlicedProductBlock.fourDensity_probability_density (hB 0) (hB 1) (hB 2) (hB 3)
  exact independentShiftDensity_probability_density _
    (principalSliceValue_measurable _ _ _)
    (SlicedProductBlock.fourDensity_lipschitz (hB 0) (hB 1) (hB 2) (hB 3)).continuous.measurable
    hp.2.1 hp.1 hp.2.2

theorem principalFourRemainderDensity_measurable (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible) :
    Measurable (principalFourRemainderDensity c lower width) :=
  independentShiftDensity_measurable _ (principalSliceValue_measurable _ _ _)
    (SlicedProductBlock.fourDensity_lipschitz (hB 0) (hB 1) (hB 2) (hB 3)).continuous.measurable

theorem slicedBooleanOneCube_extra_density (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible) :
    ((blockCubeMeasure (Fin 4 ⊕ J) (Option ι) (Fin 1)).map
      (blockCubeShiftScale lower width)).map (booleanOneCubeEndpoints c) =
      realDensityMeasure (volume.prod volume)
        (binaryDensity (principalFourRemainderDensity c lower width)
          (principalFourRemainderDensity c lower width)) := by
  rw [slicedBooleanOneCube_image, principalSliceValue_extra_image c lower width hB]
  have hm := principalFourRemainderDensity_measurable c lower width hB
  exact binaryDensity_measure _ _ _ _ hm hm
    (principalFourRemainderDensity_probability c lower width hB).1

theorem slicedOneCube_extra_density_bounds (c : Fin 4 ⊕ J → ℝ)
    (lower width : (Fin 4 ⊕ J) × Option ι → ℝ)
    (hB : ∀ b : Fin 4, (principalSliceBlock c lower width (.inl b)).Admissible)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ b : Fin 4, a ≤ |c (.inl b)|)
    (hw : ∀ (b : Fin 4) i, δ ≤ width (.inl b, i)) :
    let K := SlicedProductBlock.uniformCap ι (a * δ ^ (Fintype.card ι + 1))
      (mul_pos ha (pow_pos hδ _))
    let D := binaryDensity (principalFourRemainderDensity c lower width)
      (principalFourRemainderDensity c lower width)
    (∀ z, D z ∈ Set.Icc (0 : ℝ) (K * K)) ∧
      LipschitzWith (K * (K * (2 * K)) + K * (K * (2 * K))) D := by
  have hb := principalFourRemainderDensity_bounds c lower width hB ha hδ hc hw
  exact ⟨binaryDensity_cap _ _ _ _ hb.1 hb.1,
    binaryDensity_lipschitz _ _ _ _ _ _ hb.1 hb.1 hb.2.1 hb.2.1⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem principalSliceValue_reindex
    {B F B' F' : Type*} [Fintype B] [Fintype F] [Fintype B'] [Fintype F']
    [DecidableEq B] [DecidableEq F] [DecidableEq B'] [DecidableEq F']
    (eB : B' ≃ B) (eF : F' ≃ F) (c : B → ℝ) (lower width : B × F → ℝ)
    (x : B' × F' → ℝ) :
    principalSliceValue c lower width (fun p => x (eB.symm p.1, eF.symm p.2)) =
      principalSliceValue (fun b => c (eB b))
        (fun p => lower (eB p.1, eF p.2)) (fun p => width (eB p.1, eF p.2)) x := by
  unfold principalSliceValue
  rw [← eB.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  simp only [eB.symm_apply_apply]
  congr 1
  rw [← eF.prod_comp]
  simp only [eF.symm_apply_apply]

theorem principalSliceValue_reindex_image
    {B F B' F' : Type*} [Fintype B] [Fintype F] [Fintype B'] [Fintype F']
    [DecidableEq B] [DecidableEq F] [DecidableEq B'] [DecidableEq F']
    (eB : B' ≃ B) (eF : F' ≃ F) (c : B → ℝ) (lower width : B × F → ℝ) :
    (unitBoxMeasure (B × F)).map (principalSliceValue c lower width) =
      (unitBoxMeasure (B' × F')).map (principalSliceValue (fun b => c (eB b))
        (fun p => lower (eB p.1, eF p.2)) (fun p => width (eB p.1, eF p.2))) := by
  have he := unitBoxMeasure_reindex (eB.prodCongr eF)
  rw [← he.map_eq, Measure.map_map (principalSliceValue_measurable c lower width) he.measurable]
  congr 1
  funext x
  have hr : MeasurableEquiv.piCongrLeft (fun _ : B × F => ℝ) (eB.prodCongr eF) x =
      fun p => x (eB.symm p.1, eF.symm p.2) := by
    funext p
    obtain ⟨b, hb⟩ := eB.surjective p.1
    obtain ⟨f, hf⟩ := eF.surjective p.2
    have hp : p = (eB b, eF f) := Prod.ext hb.symm hf.symm
    rw [hp]
    simpa only [Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : B × F => ℝ) (eB.prodCongr eF) x (b, f)
  change principalSliceValue c lower width _ = _
  rw [hr]
  exact principalSliceValue_reindex eB eF c lower width x

noncomputable def reindexedSlicedPrincipalDensity
    {B F J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (eB : Fin 4 ⊕ J ≃ B) (eF : Option I ≃ F)
    (c : B → ℝ) (lower width : B × F → ℝ) : ℝ → ℝ :=
  principalFourRemainderDensity (fun b => c (eB b))
    (fun p => lower (eB p.1, eF p.2)) (fun p => width (eB p.1, eF p.2))

theorem reindexedSlicedPrincipalDensity_law_bounds
    {B F J I : Type*} [Fintype B] [Fintype F] [Fintype J] [Fintype I]
    [DecidableEq B] [DecidableEq F] [DecidableEq J] [DecidableEq I]
    (eB : Fin 4 ⊕ J ≃ B) (eF : Option I ≃ F)
    (c : B → ℝ) (lower width : B × F → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ b : Fin 4, a ≤ |c (eB (.inl b))|)
    (hw : ∀ (b : Fin 4) i, δ ≤ width (eB (.inl b), i))
    (hl : ∀ (b : Fin 4) i, 0 ≤ lower (eB (.inl b), i)) :
    let f := reindexedSlicedPrincipalDensity eB eF c lower width
    let K := SlicedProductBlock.uniformCap I (a * δ ^ (Fintype.card I + 1)) (mul_pos ha (pow_pos hδ _))
    (unitBoxMeasure (B × F)).map (principalSliceValue c lower width) = realDensityMeasure volume f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) K) ∧ LipschitzWith (K * (2 * K)) f ∧
        Integrable f ∧ (∫ x, f x) = 1 := by
  have hadm (b : Fin 4) : (principalSliceBlock (fun b => c (eB b))
      (fun p => lower (eB p.1, eF p.2)) (fun p => width (eB p.1, eF p.2)) (.inl b)).Admissible :=
    ⟨abs_pos.mp (ha.trans_le (hc b)), fun i => hl b _, fun i => hδ.trans_le (hw b _), hδ.trans_le (hw b _)⟩
  refine ⟨?_, principalFourRemainderDensity_bounds _ _ _ hadm ha hδ hc (fun b i => hw b (eF i))⟩
  rw [principalSliceValue_reindex_image eB eF]
  exact principalSliceValue_extra_image _ _ _ hadm

noncomputable def fourBlockDecomposition (B : Type*) [Fintype B] (hB : 4 ≤ Fintype.card B) :
    Fin 4 ⊕ Fin (Fintype.card B - 4) ≃ B :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)

noncomputable def canonicalSlicedPrincipalDensity
    {B F : Type*} [Fintype B] [Fintype F] [DecidableEq F]
    (hB : 4 ≤ Fintype.card B) (i : F) (c : B → ℝ) (lower width : B × F → ℝ) : ℝ → ℝ :=
  reindexedSlicedPrincipalDensity (fourBlockDecomposition B hB) (Equiv.optionSubtypeNe i) c lower width

theorem canonicalSlicedPrincipalDensity_law_bounds
    {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]
    (hB : 4 ≤ Fintype.card B) (i : F) (c : B → ℝ) (lower width : B × F → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ b, a ≤ |c b|) (hw : ∀ p, δ ≤ width p) (hl : ∀ p, 0 ≤ lower p) :
    let f := canonicalSlicedPrincipalDensity hB i c lower width
    let K := SlicedProductBlock.uniformCap {j : F // j ≠ i}
      (a * δ ^ (Fintype.card {j : F // j ≠ i} + 1)) (mul_pos ha (pow_pos hδ _))
    (unitBoxMeasure (B × F)).map (principalSliceValue c lower width) = realDensityMeasure volume f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) K) ∧ LipschitzWith (K * (2 * K)) f ∧
        Integrable f ∧ (∫ x, f x) = 1 :=
  reindexedSlicedPrincipalDensity_law_bounds (fourBlockDecomposition B hB) (Equiv.optionSubtypeNe i)
    c lower width ha hδ (fun _ => hc _) (fun _ _ => hw _) (fun _ _ => hl _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem independentShiftDensity_measurable_family
    {P T : Type*} [MeasurableSpace P] [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] (z : P → T → ℝ) (f : P → ℝ → ℝ)
    (hz : Measurable (Function.uncurry z)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : P × ℝ => independentShiftDensity μ (z p.1) (f p.1) p.2) := by
  have hz' : Measurable (fun q : (P × ℝ) × T => z q.1.1 q.2) :=
    hz.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable (fun q : (P × ℝ) × T => f q.1.1 (q.1.2 - z q.1.1 q.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub hz'))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem principalFourRemainderDensity_measurable_family
    {P J I : Type*} [MeasurableSpace P] [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I]
    (c : P → Fin 4 ⊕ J → ℝ) (lower width : P → (Fin 4 ⊕ J) × Option I → ℝ)
    (hc : ∀ b, Measurable (fun p => c p b))
    (hl : ∀ j, Measurable (fun p => lower p j)) (hw : ∀ j, Measurable (fun p => width p j)) :
    Measurable (fun p : P × ℝ => principalFourRemainderDensity (c p.1) (lower p.1) (width p.1) p.2) := by
  have hblock (b : Fin 4) : SlicedProductBlock.MeasurableFamily
      (fun p => principalSliceBlock (c p) (lower p) (width p) (.inl b)) :=
    ⟨hc (.inl b), fun i => hl (.inl b, some i), fun i => hw (.inl b, some i),
      hl (.inl b, none), hw (.inl b, none)⟩
  have hz : Measurable (fun p : P × (J × Option I → ℝ) =>
      principalSliceValue (fun b => c p.1 (.inr b))
        (fun j => lower p.1 (.inr j.1, j.2)) (fun j => width p.1 (.inr j.1, j.2)) p.2) := by
    unfold principalSliceValue
    fun_prop
  have hf := SlicedProductBlock.fourDensity_measurable_family (hblock 0) (hblock 1) (hblock 2) (hblock 3)
  have he := independentShiftDensity_measurable_family (unitBoxMeasure (J × Option I))
    (fun p => principalSliceValue (fun b => c p (.inr b))
      (fun j => lower p (.inr j.1, j.2)) (fun j => width p (.inr j.1, j.2)))
    (fun p => SlicedProductBlock.fourDensity
      (principalSliceBlock (c p) (lower p) (width p) (.inl 0))
      (principalSliceBlock (c p) (lower p) (width p) (.inl 1))
      (principalSliceBlock (c p) (lower p) (width p) (.inl 2))
      (principalSliceBlock (c p) (lower p) (width p) (.inl 3))) hz hf
  exact he

theorem canonicalSlicedPrincipalDensity_measurable_family
    {P B F : Type*} [MeasurableSpace P] [Fintype B] [Fintype F] [DecidableEq F]
    (hB : 4 ≤ Fintype.card B) (i : F)
    (c : P → B → ℝ) (lower width : P → B × F → ℝ)
    (hc : ∀ b, Measurable (fun p => c p b))
    (hl : ∀ j, Measurable (fun p => lower p j)) (hw : ∀ j, Measurable (fun p => width p j)) :
    Measurable (fun p : P × ℝ => canonicalSlicedPrincipalDensity hB i (c p.1) (lower p.1) (width p.1) p.2) :=
  principalFourRemainderDensity_measurable_family
    (fun p b => c p (fourBlockDecomposition B hB b))
    (fun p j => lower p (fourBlockDecomposition B hB j.1, Equiv.optionSubtypeNe i j.2))
    (fun p j => width p (fourBlockDecomposition B hB j.1, Equiv.optionSubtypeNe i j.2))
    (fun _ => hc _) (fun _ => hl _) (fun _ => hw _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScaledJointFrozenSource
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

def jointCubeScale {D α : Type*} {B : D → Type*} (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (x : JointBlockParameter B h α → ℝ)
    (j : JointBlockParameter B h α) : ℝ :=
  T ⟨j.1, j.2.1, j.2.2.1⟩ * x j

theorem jointCubeScale_measurable {D α : Type*} {B : D → Type*} (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) : Measurable (jointCubeScale (α := α) h T) :=
  Measurable.of_eval (fun coordinate => measurable_const.mul (measurable_pi_apply coordinate))

noncomputable def jointCubeScaleHomeomorph {D α : Type*} {B : D → Type*} (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, T i ≠ 0) :
    (JointBlockParameter B h α → ℝ) ≃ₜ (JointBlockParameter B h α → ℝ) :=
  Homeomorph.piCongrRight (fun j =>
    Homeomorph.smulOfNeZero (α := ℝ) (T ⟨j.1, j.2.1, j.2.2.1⟩) (hT _))

theorem jointCubeScaleHomeomorph_apply {D α : Type*} {B : D → Type*} (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, T i ≠ 0)
    (x : JointBlockParameter B h α → ℝ) :
    jointCubeScaleHomeomorph h T hT x = jointCubeScale h T x := rfl

noncomputable def scaledJointCubeSource {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) : Measure (JointBlockParameter B h α → ℝ) :=
  sigmaAxisMeasure (fun d => scaledBlockCubeMeasure (fun i : B d × Fin (h d) => T ⟨d, i⟩))

theorem scaledJointCubeSource_eq_map {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, 0 < T i) :
    scaledJointCubeSource (α := α) h T =
      (jointBooleanSource h).map (jointCubeScale h T) := by
  change _ = (jointBooleanSource h).map
    (sigmaAxisSampler (fun d => blockCubeScale (α := α) (fun i : B d × Fin (h d) => T ⟨d, i⟩)))
  rw [jointBooleanSource, sigmaAxisSampler_image_law _ _
    (fun d => blockCubeScale_measurable (fun i : B d × Fin (h d) => T ⟨d, i⟩))]
  unfold scaledJointCubeSource
  congr 1
  funext d
  exact scaledBlockCubeMeasure_eq_map _ (fun i => hT ⟨d, i⟩)

theorem scaledJointCubeSource_probability {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, 0 < T i) :
    IsProbabilityMeasure (scaledJointCubeSource (α := α) h T) := by
  rw [scaledJointCubeSource_eq_map h T hT]
  infer_instance

theorem scaledJointCubeSource_integral {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, 0 < T i)
    (f : (JointBlockParameter B h α → ℝ) → ℝ) :
    (∫ x, f x ∂scaledJointCubeSource h T) =
      ∫ x, f (jointCubeScale h T x) ∂jointBooleanSource h := by
  rw [scaledJointCubeSource_eq_map h T hT]
  exact (jointCubeScaleHomeomorph h T (fun i => (hT i).ne')).toMeasurableEquiv.measurableEmbedding.integral_map f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def rawCanonicalCubeTuple {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B : D → Type*} {h : D → ℕ} (extra : G → Option α → Z)
    (scale : SamplerTupleIndex G B h → ℝ) (z : Z → ℝ)
    (x : JointBlockParameter B h α → ℝ) (vertex : Finset α) : SamplerTupleIndex G B h → ℝ
  | .inl g => scale (.inl g) * ∑ r : Option α, (booleanFeature r vertex : ℝ) * z (extra g r)
  | .inr ⟨d, b, v⟩ => scalarCubeValue (fun r => x ⟨d, b, v, r⟩) vertex

theorem rawCanonicalCubeTuple_rescale {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B : D → Type*} {h : D → ℕ} (extra : G → Option α → Z)
    (scale : SamplerTupleIndex G B h → ℝ) (z : Z → ℝ)
    (x : JointBlockParameter B h α → ℝ) (vertex : Finset α) (k : SamplerTupleIndex G B h) :
    rawCanonicalCubeTuple extra scale z (jointCubeScale h (fun i => scale (.inr i)) x) vertex k =
      scale k * normalizedCubeTuple (canonicalTupleInput extra) z x vertex k := by
  cases k with
  | inl g => rfl
  | inr i =>
    rcases i with ⟨d, b, v⟩
    exact scalarCubeValue_smul (scale (.inr ⟨d, b, v⟩)) (fun r => x ⟨d, b, v, r⟩) vertex

noncomputable def rawCanonicalJet {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) : (Σ d, O d) → ℝ :=
  rawProductArrayJet h sets terms exponent (fun d b v => .inr ⟨d, b, v⟩)
    (scaledPrincipalCoefficient h Q scale (fun d b v => .inr ⟨d, b, v⟩) c)
    (scaledTailCoefficient Q scale weight exponent coefficientIndex t z)
    (fun d => Q d * constant d) Q (rawCanonicalCubeTuple extra scale z x)

theorem rawCanonicalJet_rescale {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    rawCanonicalJet h c sets terms weight exponent coefficientIndex extra Q scale constant t z
      (jointCubeScale h (fun i => scale (.inr i)) x) =
      canonicalScaledProductArrayJet h c sets terms weight exponent coefficientIndex extra
        Q scale constant t z x := by
  unfold rawCanonicalJet canonicalScaledProductArrayJet scaledProductArrayJet
  have he : rawCanonicalCubeTuple extra scale z (jointCubeScale h (fun i => scale (.inr i)) x) =
      fun vertex k => scale k * normalizedCubeTuple (canonicalTupleInput extra) z x vertex k := by
    funext vertex k
    exact rawCanonicalCubeTuple_rescale extra scale z x vertex k
  rw [he]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem scaledJointCubeSource_prod {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype α] [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, 0 < T i)
    (μ : Measure Ω) [SFinite μ] :
    μ.prod (scaledJointCubeSource (α := α) h T) =
      (μ.prod (jointBooleanSource h)).map (Prod.map id (jointCubeScale h T)) := by
  rw [scaledJointCubeSource_eq_map h T hT]
  simpa only [Measure.map_id] using
    Measure.map_prod_map μ (jointBooleanSource h) measurable_id (jointCubeScale_measurable h T)

theorem scaledJointCubeSource_prod_integral {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype α] [DecidableEq α] {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (T : PrincipalTupleIndex B h → ℝ) (hT : ∀ i, 0 < T i)
    (μ : Measure Ω) [SFinite μ] (f : Ω × (JointBlockParameter B h α → ℝ) → ℝ) :
    (∫ p, f p ∂μ.prod (scaledJointCubeSource h T)) =
      ∫ p, f (p.1, jointCubeScale h T p.2) ∂μ.prod (jointBooleanSource h) := by
  rw [scaledJointCubeSource_prod h T hT]
  exact ((MeasurableEquiv.refl Ω).prodCongr
    (jointCubeScaleHomeomorph h T (fun i => (hT i).ne')).toMeasurableEquiv).measurableEmbedding.integral_map f

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RawCanonicalNormalizedPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def rawProductArrayPolynomial {D K : Type*} {B L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (terms : ∀ d, Finset (L d)) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant : D → ℝ) (d : D) : MvPolynomial K ℝ :=
  MvPolynomial.C (constant d) +
    (∑ j, MvPolynomial.C (a d j) * ∏ v, MvPolynomial.X (principal d j v)) +
      ∑ n ∈ terms d, MvPolynomial.monomial (exponent d n) (b d n)

theorem rawProductArrayPolynomial_eval {D K : Type*} {B L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (terms : ∀ d, Finset (L d)) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant : D → ℝ) (y : K → ℝ) (d : D) :
    MvPolynomial.eval y (rawProductArrayPolynomial h terms exponent principal a b constant d) =
      rawProductArrayValue h terms exponent principal a b constant y d := by
  simp only [rawProductArrayPolynomial, rawProductArrayValue, map_add, map_sum, map_mul,
    map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_monomial, Finsupp.prod]

theorem rawProductArrayJet_polynomial {D K α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d))
    (exponent : ∀ d, L d → K →₀ ℕ) (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant Q : D → ℝ)
    (tuple : Finset α → K → ℝ) (o : Σ d, O d) :
    rawProductArrayJet h sets terms exponent principal a b constant Q tuple o =
      booleanCoefficient (fun vertex => MvPolynomial.eval (tuple vertex)
        (rawProductArrayPolynomial h terms exponent principal a b constant o.1))
        (sets o.1 o.2) / Q o.1 := by
  simp only [rawProductArrayPolynomial_eval, rawProductArrayJet]

theorem rawProductArrayPolynomial_totalDegree_le {D K : Type*}
    {B L : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (terms : ∀ d, Finset (L d)) (exponent : ∀ d, L d → K →₀ ℕ)
    (principal : ∀ d, B d → Fin (h d) → K)
    (a : ∀ d, B d → ℝ) (b : ∀ d, L d → ℝ) (constant : D → ℝ) (d : D)
    {H : ℕ} (hh : h d ≤ H) (he : ∀ n ∈ terms d, (exponent d n).sum (fun _ e => e) ≤ H) :
    (rawProductArrayPolynomial h terms exponent principal a b constant d).totalDegree ≤ H := by
  classical
  unfold rawProductArrayPolynomial
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro j _
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simp only [MvPolynomial.totalDegree_C, zero_add]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      simpa only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] using hh
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro n hn
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (he n hn)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_coefficient_split {K : Type*} [DecidableEq K] (p : MvPolynomial K ℝ)
    (selected : Finset (K →₀ ℕ)) :
    p = (∑ n ∈ selected, MvPolynomial.monomial n (p.coeff n)) +
      ∑ n ∈ p.support \ selected, MvPolynomial.monomial n (p.coeff n) := by
  classical
  ext n
  by_cases hs : n ∈ selected
  · simp [MvPolynomial.coeff_monomial, hs]
  · by_cases hp : n ∈ p.support
    · simp [MvPolynomial.coeff_monomial, hs, hp]
    · have hc := MvPolynomial.notMem_support_iff.mp hp
      simp [MvPolynomial.coeff_monomial, hs, hp, hc]

noncomputable def nonprincipalSupport {K J : Type*} [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ) : Finset (K →₀ ℕ) := by
  classical
  exact p.support \ insert 0 (Finset.univ.image principal)

theorem polynomial_coefficient_split_principal {K J : Type*} [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ)
    (hinj : Function.Injective principal) (hzero : ∀ j, principal j ≠ 0) :
    p = MvPolynomial.C (p.coeff 0) +
      (∑ j, MvPolynomial.monomial (principal j) (p.coeff (principal j))) +
      ∑ n ∈ nonprincipalSupport p principal, MvPolynomial.monomial n (p.coeff n) := by
  classical
  have hnot : (0 : K →₀ ℕ) ∉ Finset.univ.image principal := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hzero
  have he := polynomial_coefficient_split p (insert 0 (Finset.univ.image principal))
  rw [Finset.sum_insert hnot, Finset.sum_image (fun i _ j _ hij => hinj hij)] at he
  exact he

theorem nonprincipalSupport_subset {K J : Type*} [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ) :
    nonprincipalSupport p principal ⊆ p.support := by
  classical
  exact Finset.sdiff_subset

theorem nonprincipalSupport_degree {K J : Type*} [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ)
    {n : K →₀ ℕ} (hn : n ∈ nonprincipalSupport p principal) :
    n.sum (fun _ e => e) ≤ p.totalDegree :=
  MvPolynomial.le_totalDegree (nonprincipalSupport_subset p principal hn)

theorem nonprincipalSupport_card_le {K J : Type*} [Fintype K] [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ)
    {h : ℕ} (hp : p.totalDegree ≤ h) :
    (nonprincipalSupport p principal).card ≤ (Fintype.card K + 1) ^ h :=
  (Finset.card_le_card (nonprincipalSupport_subset p principal)).trans
    (mvPolynomial_support_card_le_totalDegree p hp)

theorem nonprincipalSupport_abs_sum_le {K J : Type*} [Fintype K] [Fintype J]
    (p : MvPolynomial K ℝ) (principal : J → K →₀ ℕ)
    {h : ℕ} (hp : p.totalDegree ≤ h) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ n ∈ nonprincipalSupport p principal, |p.coeff n| ≤ M) :
    (∑ n ∈ nonprincipalSupport p principal, |p.coeff n|) ≤
      ((Fintype.card K : ℝ) + 1) ^ h * M :=
  monomialArray_abs_sum_le (nonprincipalSupport p principal) id
    (fun _ _ _ _ he => he) h (fun _ hn => (nonprincipalSupport_degree p principal hn).trans hp)
    p.coeff hM hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rawCanonicalJet_normalized_polynomial {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : D → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    rawCanonicalJet h c sets terms weight exponent coefficientIndex extra Q scale constant t z
      (jointCubeScale h (fun i => scale (.inr i)) x) =
      fun o => booleanCoefficient (fun vertex =>
        MvPolynomial.eval (normalizedCubeTuple (canonicalTupleInput extra) z x vertex)
          (rawProductArrayPolynomial h terms exponent (fun d b v => .inr ⟨d, b, v⟩) c
            (fun d j => t * (weight d j * z (coefficientIndex d j))) constant o.1))
        (sets o.1 o.2) := by
  rw [rawCanonicalJet_rescale]
  funext o
  unfold canonicalScaledProductArrayJet scaledProductArrayJet rawProductArrayJet
  rw [← booleanCoefficient_div]
  congr 1
  funext vertex
  rw [rawProductArrayValue_scaled h terms weight exponent _ coefficientIndex c Q scale constant hQ hscale,
    rawProductArrayPolynomial_eval]
  simp only [rawProductArrayValue, Finset.mul_sum, mul_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrincipalBlockExponent
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def productBlockExponent {K : Type*} {h : ℕ} (principal : Fin h → K) : K →₀ ℕ :=
  ∑ v, Finsupp.single (principal v) 1

theorem productBlockExponent_monomial {K : Type*} {h : ℕ}
    (principal : Fin h → K) (c : ℝ) :
    MvPolynomial.monomial (productBlockExponent principal) c =
      MvPolynomial.C c * ∏ v, MvPolynomial.X (principal v) := by
  rw [productBlockExponent, MvPolynomial.monomial_sum_index]
  rfl

noncomputable def canonicalPrincipalExponent {D G : Type*} {B : D → Type*} (h : D → ℕ)
    (d : D) (b : B d) : SamplerTupleIndex G B h →₀ ℕ :=
  productBlockExponent (fun v => .inr ⟨d, b, v⟩)

theorem canonicalPrincipalExponent_apply {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) [DecidableEq (B d)] (b b' : B d) (v : Fin (h d)) :
    canonicalPrincipalExponent (G := G) h d b (.inr ⟨d, b', v⟩) = if b = b' then 1 else 0 := by
  classical
  by_cases hb : b = b' <;>
    simp [canonicalPrincipalExponent, productBlockExponent, Finsupp.single_apply, hb]

theorem canonicalPrincipalExponent_ne_zero {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (hd : 0 < h d) (b : B d) :
    canonicalPrincipalExponent (G := G) h d b ≠ 0 := by
  classical
  intro he
  have hv := congrArg (fun e : SamplerTupleIndex G B h →₀ ℕ => e (.inr ⟨d, b, ⟨0, hd⟩⟩)) he
  simp [canonicalPrincipalExponent_apply] at hv

theorem canonicalPrincipalExponent_injective {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (hd : 0 < h d) :
    Function.Injective (canonicalPrincipalExponent (G := G) (B := B) h d) := by
  classical
  intro b b' he
  by_contra hne
  have hv := congrArg (fun e : SamplerTupleIndex G B h →₀ ℕ => e (.inr ⟨d, b', ⟨0, hd⟩⟩)) he
  simp [canonicalPrincipalExponent_apply, hne] at hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PrincipalMonomialScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem monomialScale_productBlockExponent {K : Type*} {h : ℕ}
    (principal : Fin h → K) (T : K → ℝ) :
    monomialScale T (productBlockExponent principal) = ∏ v, T (principal v) := by
  have he := congrArg (MvPolynomial.eval T) (productBlockExponent_monomial principal (1 : ℝ))
  simpa only [MvPolynomial.eval_monomial, one_mul, map_mul, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Finsupp.prod, monomialScale] using he

theorem monomialScale_canonicalPrincipal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (T : SamplerTupleIndex G B h → ℝ) (d : D) (b : B d) :
    monomialScale T (canonicalPrincipalExponent h d b) = ∏ v, T (.inr ⟨d, b, v⟩) :=
  monomialScale_productBlockExponent _ T

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialPivotNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

abbrev UnselectedColumn {I J : Type*} (s : I ↪ J) := {j : J // j ∉ Set.range s}

noncomputable instance unselectedColumnFintype {I J : Type*} [Fintype J] (s : I ↪ J) :
    Fintype (UnselectedColumn s) := Fintype.ofFinite _

noncomputable def selectedColumnEquiv {I J : Type*} [Fintype I] (s : I ↪ J) : I ⊕ UnselectedColumn s ≃ J := by
  classical
  exact (Equiv.sumCongr s.toEquivRange (Equiv.refl (UnselectedColumn s))).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range s))

noncomputable def selectedSpatialColumnEquiv {I J : Type*} [Fintype I] (s : I ↪ J) :
    (Unit ⊕ I) ⊕ UnselectedColumn s ≃ Unit ⊕ J :=
  (Equiv.sumAssoc Unit I (UnselectedColumn s)).trans
    (Equiv.sumCongr (Equiv.refl Unit) (selectedColumnEquiv s))

def selectedSpatialPivot {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I ↪ J) : Matrix (Unit ⊕ I) (Unit ⊕ I) R :=
  rootDifferenceMatrix (fun i => root (s i)) (D.submatrix id s)

def selectedSpatialFreeColumns {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I ↪ J) : Matrix (Unit ⊕ I) (UnselectedColumn s) R :=
  Matrix.of (fun i j => Sum.elim (fun _ : Unit => root j.val) (fun i => D i j.val) i)

theorem selectedSpatial_fromCols {I J R : Type*} [Fintype I] [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I ↪ J) :
    Matrix.fromCols (selectedSpatialPivot root D s) (selectedSpatialFreeColumns root D s) =
      (rootDifferenceMatrix root D).submatrix id (selectedSpatialColumnEquiv s) := by
  ext i j
  cases j with
  | inl j => cases j <;> cases i <;> rfl
  | inr j => cases i <;> rfl

theorem selectedSpatial_mulVec {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I ↪ J)
    (v : (Unit ⊕ I) ⊕ UnselectedColumn s → R) :
    rootDifferenceMatrix root D *ᵥ (v ∘ (selectedSpatialColumnEquiv s).symm) =
      selectedSpatialPivot root D s *ᵥ (v ∘ Sum.inl) +
        selectedSpatialFreeColumns root D s *ᵥ (v ∘ Sum.inr) := by
  have h := Matrix.submatrix_mulVec_equiv (rootDifferenceMatrix root D) v id (selectedSpatialColumnEquiv s)
  rw [← selectedSpatial_fromCols, Matrix.fromCols_mulVec] at h
  exact h.symm

end Erdos3

end

section

namespace Erdos3

noncomputable def spatialPivotScale (I : Type*) (H L : ℝ) : Unit ⊕ I → ℝ :=
  Sum.elim (fun _ : Unit => H) (fun _ : I => H / L)

theorem spatialPivotScale_pos (I : Type*) {H L : ℝ} (hH : 0 < H) (hL : 0 < L) :
    ∀ i, 0 < spatialPivotScale I H L i := by
  intro i
  cases i
  · exact hH
  · exact div_pos hH hL

theorem normalized_selectedSpatialPivot {I J : Type*} [Fintype I] [DecidableEq I]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) {H L : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) :
    normalizedIntegerPivot (selectedSpatialPivot root D s) (spatialPivotScale I H L) (fun _ => H) =
      rootDifferenceMatrix (fun i => (root (s i) : ℝ) / L)
        (Matrix.of (fun i j => (D i (s j) : ℝ) / L)) := by
  ext i j
  rw [normalizedIntegerPivot_entry]
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j =>
      cases j
      simp [selectedSpatialPivot, rootDifferenceMatrix, spatialPivotScale, Matrix.fromBlocks, hH]
    | inr j =>
      simp only [selectedSpatialPivot, rootDifferenceMatrix, spatialPivotScale, Matrix.fromBlocks,
        Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      field_simp
  | inr i =>
    cases j with
    | inl j => simp [selectedSpatialPivot, rootDifferenceMatrix, spatialPivotScale, Matrix.fromBlocks]
    | inr j =>
      simp only [selectedSpatialPivot, rootDifferenceMatrix, spatialPivotScale, Matrix.fromBlocks,
        Matrix.of_apply, Sum.elim_inr, Matrix.submatrix_apply, id_eq]
      field_simp

theorem rootDifferenceMatrix_real_bound {I J : Type*}
    (root : J → ℝ) (D : Matrix I J ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hr : ∀ j, |root j| ≤ C) (hD : ∀ i j, |D i j| ≤ C) :
    ∀ i j, |rootDifferenceMatrix root D i j| ≤ C := by
  rintro (i | i) (j | j)
  · cases i; cases j
    simpa [rootDifferenceMatrix, Matrix.fromBlocks] using hC
  · exact hr j
  · change |(0 : ℝ)| ≤ C
    simpa using (zero_le_one.trans hC)
  · exact hD i j

theorem normalizedPivotEquiv_inverse_eq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (S P : I → ℝ)
    (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    (normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap =
      (matrixSupCLM (normalizedIntegerPivot A S P)).inverse := by
  rw [← normalizedPivotEquiv_coe A hA S P hS hP, ContinuousLinearMap.inverse_equiv]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PivotDensityCap
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

theorem normalizedFiberDensity_law {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    {f : (J → ℝ) × (I → ℝ) → ℝ} (hf : Integrable f) (hf0 : ∀ p, 0 ≤ f p) :
    Measure.map (fun p : (J → ℝ) × (I → ℝ) =>
      normalizedIntegerPivot A S P *ᵥ p.2 + normalizedIntegerColumns B T P *ᵥ p.1)
      (realDensityMeasure volume f) =
      realDensityMeasure volume (normalizedFiberDensity A hA B S P T hS hP f) := by
  have he : (fun p : (J → ℝ) × (I → ℝ) =>
      (normalizedPivotEquiv A hA S P hS hP) p.2 +
        matrixSupCLM (normalizedIntegerColumns B T P) p.1) =
      fun p : (J → ℝ) × (I → ℝ) =>
        normalizedIntegerPivot A S P *ᵥ p.2 + normalizedIntegerColumns B T P *ᵥ p.1 := by
    funext p
    change (normalizedPivotEquiv A hA S P hS hP).toContinuousLinearMap p.2 + _ = _
    rw [normalizedPivotEquiv_coe, matrixSupCLM_apply, matrixSupCLM_apply]
  rw [← he]
  exact pivotOutputDensity_law _ _ hf hf0

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J]

theorem pivotOutputDensity_abs_le (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ)
    {R H : ℝ} (hR : 0 ≤ R) (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (hbound : ∀ p, ‖f p‖ ≤ H) (v : I → ℝ) :
    |pivotOutputDensity A B f v| ≤ inverseJacobian A * H * (2 * R) ^ Fintype.card J := by
  have hi := integral_norm_le_box (pivotSliceProfile A B f v) hR
    (pivotSliceProfile_zero_outside A B hsupport v) (fun y _ => hbound _)
  have hb := (norm_integral_le_integral_norm (f := pivotSliceProfile A B f v)).trans hi
  rw [pivotOutputDensity_slice_formula, abs_mul, abs_of_pos (inverseJacobian_pos A)]
  have h := mul_le_mul_of_nonneg_left hb (inverseJacobian_pos A).le
  simpa only [Real.norm_eq_abs, mul_assoc] using h

theorem pivotOutputDensity_abs_le_uniform [DecidableEq I]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f : (J → ℝ) × (I → ℝ) → ℝ) {R H U : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hbound : ∀ p, ‖f p‖ ≤ H)
    (hinv : ‖A.symm.toContinuousLinearMap‖ ≤ U) (v : I → ℝ) :
    |pivotOutputDensity A B f v| ≤
      ((Fintype.card I).factorial * U ^ Fintype.card I) * H * (2 * R) ^ Fintype.card J :=
  (pivotOutputDensity_abs_le A B f hR hsupport hbound v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inverseJacobian_le_norm_bound A hinv) hH) (by positivity))

end Erdos3

end

end OAI
end

