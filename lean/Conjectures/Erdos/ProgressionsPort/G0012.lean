import Conjectures.Erdos.ProgressionsPort.G0006
import Conjectures.Erdos.ProgressionsPort.G0007

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.BooleanCubeProduct
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def mixedGowersMoment : (j : ℕ) → ((Fin j → Bool) → H → ℂ) → ℂ
  | 0, F => 𝔼 x, F default x
  | j + 1, F => 𝔼 h, mixedGowersMoment j
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)

theorem mixedGowersMoment_const (j : ℕ) (f : H → ℂ) :
    mixedGowersMoment j (fun _ ↦ f) = gowersMoment j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [mixedGowersMoment, crossDerivative_self, ih, gowersMoment]

theorem mixedGowersMoment_one (F : (Fin 1 → Bool) → H → ℂ) :
    mixedGowersMoment 1 F =
      (𝔼 x, F (Fin.cons false default) x) * star (𝔼 x, F (Fin.cons true default) x) :=
  expect_crossDerivative _ _

theorem norm_mixedGowersMoment_le (j : ℕ) (F : (Fin (j + 1) → Bool) → H → ℂ) :
    ‖mixedGowersMoment (j + 1) F‖ ≤ ∏ ω, gowersNorm (j + 1) (F ω) := by
  induction j with
  | zero =>
    rw [mixedGowersMoment_one, norm_mul, norm_star, prod_bool_tuple_succ]
    rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool),
      Fintype.prod_subsingleton _ (default : Fin 0 → Bool),
      gowersNorm_one, gowersNorm_one]
  | succ j ih =>
    let D (ω : Fin (j + 1) → Bool) (h : H) :=
      crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h
    have hnorm : ‖mixedGowersMoment (j + 2) F‖ ≤
        𝔼 h, ∏ ω, gowersNorm (j + 1) (D ω h) := by
      change ‖𝔼 h, mixedGowersMoment (j + 1) (fun ω ↦ D ω h)‖ ≤ _
      exact (RCLike.norm_expect_le (K := ℂ)).trans
        (Finset.expect_le_expect (fun h _ ↦ ih (fun ω ↦ D ω h)))
    have hholder := expect_prod_boolean_pow_le (j + 1)
      (fun ω h ↦ gowersNorm (j + 1) (D ω h)) (fun ω h ↦ gowersNorm_nonneg j _)
    have hcross : (∏ ω, 𝔼 h, gowersNorm (j + 1) (D ω h) ^ (2 ^ (j + 1))) ≤
        ∏ ω : Fin (j + 1) → Bool,
          (gowersNorm (j + 2) (F (Fin.cons false ω)) *
            gowersNorm (j + 2) (F (Fin.cons true ω))) ^ (2 ^ (j + 1)) := by
      apply Finset.prod_le_prod₀
      · intro ω hω
        exact Finset.expect_nonneg (fun h _ ↦ pow_nonneg (gowersNorm_nonneg j _) _)
      · intro ω hω
        exact expect_cross_gowersNorm_pow_le j _ _
    have hfactor : (∏ ω : Fin (j + 1) → Bool,
          (gowersNorm (j + 2) (F (Fin.cons false ω)) *
            gowersNorm (j + 2) (F (Fin.cons true ω))) ^ (2 ^ (j + 1))) =
        (∏ ω, gowersNorm (j + 2) (F ω)) ^ (2 ^ (j + 1)) := by
      rw [Finset.prod_pow, Finset.prod_mul_distrib,
        ← prod_bool_tuple_succ (fun ω ↦ gowersNorm (j + 2) (F ω))]
    apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
      (Finset.prod_nonneg (fun ω _ ↦ gowersNorm_nonneg (j + 1) _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans
      (hholder.trans (hcross.trans_eq hfactor))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def booleanWeight {j : ℕ} (ω : Fin j → Bool) : ℕ :=
  ∑ i, if ω i then 1 else 0

@[simp] theorem booleanWeight_cons_false {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons false ω) = booleanWeight ω := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem booleanWeight_cons_true {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons true ω) = booleanWeight ω + 1 := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

variable {H : Type*} [AddCommGroup H]

def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

@[simp] theorem cubeShift_cons_false {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons false ω) = cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

@[simp] theorem cubeShift_cons_true {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons true ω) = h + cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

def mixedCubeProduct {j : ℕ} (F : (Fin j → Bool) → H → ℂ) (hs : Fin j → H) (x : H) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (F ω (x + cubeShift hs ω))

@[simp] theorem mixedCubeProduct_zero (F : (Fin 0 → Bool) → H → ℂ)
    (hs : Fin 0 → H) (x : H) : mixedCubeProduct F hs x = F default x := by
  unfold mixedCubeProduct
  rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool)]
  simp [booleanWeight, cubeShift, conjugationPower]

theorem mixedCubeProduct_cons {j : ℕ} (F : (Fin (j + 1) → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct F (Fin.cons h hs) x =
      mixedCubeProduct (fun ω ↦ F (Fin.cons false ω)) hs x *
        star (mixedCubeProduct (fun ω ↦ F (Fin.cons true ω)) hs (x + h)) := by
  simp only [mixedCubeProduct]
  rw [prod_bool_tuple_succ]
  simp only [booleanWeight_cons_false, booleanWeight_cons_true,
    cubeShift_cons_false, cubeShift_cons_true, conjugationPower, RingHom.comp_apply,
    starRingEnd_apply, ← add_assoc]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  simp only [starRingEnd_apply]

theorem mixedCubeProduct_crossDerivative {j : ℕ} (F G : (Fin j → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct (fun ω ↦ crossDerivative (F ω) (G ω) h) hs x =
      mixedCubeProduct F hs x * star (mixedCubeProduct G hs (x + h)) := by
  simp only [mixedCubeProduct, crossDerivative, map_mul, conjugationPower_star,
    Finset.prod_mul_distrib]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro ω hω
  congr 3
  abel

variable [Fintype H]

theorem mixedGowersMoment_eq_expect_cube {j : ℕ} (F : (Fin j → Bool) → H → ℂ) :
    mixedGowersMoment j F = 𝔼 hs : Fin j → H, 𝔼 x, mixedCubeProduct F hs x := by
  induction j with
  | zero => simp [mixedGowersMoment]
  | succ j ih =>
    rw [mixedGowersMoment, expect_fin_cons]
    simp_rw [ih, mixedCubeProduct_crossDerivative, mixedCubeProduct_cons]

theorem mixedGowersMoment_sum {j : ℕ} {κ : (Fin j → Bool) → Type*}
    [∀ ω, Fintype (κ ω)] (F : ∀ ω, κ ω → H → ℂ) :
    mixedGowersMoment j (fun ω x ↦ ∑ k, F ω k x) =
      ∑ q : ∀ ω, κ ω, mixedGowersMoment j (fun ω ↦ F ω (q ω)) := by
  classical
  simp only [mixedGowersMoment_eq_expect_cube, mixedCubeProduct, map_sum,
    Fintype.prod_sum, Finset.expect_sum_comm]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem norm_gowersMoment (j : ℕ) (f : H → ℂ) :
    ‖gowersMoment (j + 1) f‖ = (gowersMoment (j + 1) f).re := by
  have he : gowersMoment (j + 1) f = ((gowersMoment (j + 1) f).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [gowersMoment_im_zero, Complex.ofReal_im]
  conv_lhs => rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gowersMoment_re_nonneg j f)]

theorem gowersNorm_sum {ι : Type*} [Fintype ι] (j : ℕ) (f : ι → H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ ∑ i, f i x) ≤ ∑ i, gowersNorm (j + 1) (f i) := by
  classical
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
    (Finset.sum_nonneg (fun i _ ↦ gowersNorm_nonneg j _))
  calc
    gowersNorm (j + 1) (fun x ↦ ∑ i, f i x) ^ (2 ^ (j + 1)) =
        ‖mixedGowersMoment (j + 1) (fun _ x ↦ ∑ i, f i x)‖ := by
      rw [mixedGowersMoment_const, norm_gowersMoment, gowersNorm_pow]
    _ = ‖∑ q : (Fin (j + 1) → Bool) → ι,
        mixedGowersMoment (j + 1) (fun ω ↦ f (q ω))‖ := by
      rw [mixedGowersMoment_sum (fun _ i ↦ f i)]
    _ ≤ ∑ q : (Fin (j + 1) → Bool) → ι,
        ‖mixedGowersMoment (j + 1) (fun ω ↦ f (q ω))‖ := norm_sum_le _ _
    _ ≤ ∑ q : (Fin (j + 1) → Bool) → ι,
        ∏ ω, gowersNorm (j + 1) (f (q ω)) :=
      Finset.sum_le_sum (fun q _ ↦ norm_mixedGowersMoment_le j _)
    _ = ∏ _ω : Fin (j + 1) → Bool, ∑ i, gowersNorm (j + 1) (f i) :=
      (Fintype.prod_sum (fun (_ω : Fin (j + 1) → Bool) i ↦
        gowersNorm (j + 1) (f i))).symm
    _ = (∑ i, gowersNorm (j + 1) (f i)) ^ (2 ^ (j + 1)) := by simp

theorem gowersNorm_add (j : ℕ) (f g : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ f x + g x) ≤
      gowersNorm (j + 1) f + gowersNorm (j + 1) g := by
  simpa [add_comm] using
    (gowersNorm_sum j (fun b : Bool ↦ if b then f else g))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem gowersMoment_translate (j : ℕ) (f : H → ℂ) (a : H) :
    gowersMoment j (fun x ↦ f (a + x)) = gowersMoment j f := by
  induction j generalizing f with
  | zero => exact expect_translate f a
  | succ j ih =>
    have hd (h : H) : multiplicativeDerivative (fun x ↦ f (a + x)) h =
        (fun x ↦ multiplicativeDerivative f h (a + x)) := by
      funext x
      simp only [multiplicativeDerivative, add_assoc]
    simp only [gowersMoment, hd, ih]

theorem gowersNorm_translate (j : ℕ) (f : H → ℂ) (a : H) :
    gowersNorm j (fun x ↦ f (a + x)) = gowersNorm j f := by
  simp only [gowersNorm, gowersMoment_translate]

omit [Fintype H] in
theorem multiplicativeDerivative_const_mul (c : ℂ) (f : H → ℂ) (h : H) :
    multiplicativeDerivative (fun x ↦ c * f x) h =
      (fun x ↦ (c * star c) * multiplicativeDerivative f h x) := by
  funext x
  simp only [multiplicativeDerivative, star_mul]
  ring

theorem gowersNorm_const_mul (j : ℕ) (c : ℂ) (f : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ c * f x) = ‖c‖ * gowersNorm (j + 1) f := by
  induction j generalizing c f with
  | zero =>
    simp only [Nat.zero_add, gowersNorm_one, ← Finset.mul_expect, norm_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _)
      (mul_nonneg (norm_nonneg _) (gowersNorm_nonneg (j + 1) _))
      (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, mul_pow, gowersNorm_derivative]
    simp only [multiplicativeDerivative_const_mul, ih, norm_mul, norm_star, mul_pow]
    rw [← Finset.mul_expect]
    congr 1
    rw [← pow_add]
    congr 1
    simp [pow_succ, Nat.mul_two]

theorem gowersNorm_le_succ (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 1) f ≤ gowersNorm (j + 2) f := by
  let F (ω : Fin (j + 2) → Bool) : H → ℂ := if ω 0 then (fun _ ↦ 1) else f
  have hm : mixedGowersMoment (j + 2) F = gowersMoment (j + 1) f := by
    change (𝔼 h, mixedGowersMoment (j + 1)
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)) = _
    have hd (h : H) :
        (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h) =
        (fun _ : Fin (j + 1) → Bool ↦ f) := by
      funext ω x
      simp [F, crossDerivative]
    simp only [hd, mixedGowersMoment_const, Fintype.expect_const]
  have hp : (∏ ω, gowersNorm (j + 2) (F ω)) = gowersNorm (j + 2) f ^ (2 ^ (j + 1)) := by
    rw [prod_bool_tuple_succ]
    simp [F, gowersNorm_const_one]
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
    (gowersNorm_nonneg (j + 1) f)
  rw [gowersNorm_pow, ← norm_gowersMoment, ← hm]
  exact (norm_mixedGowersMoment_le (j + 1) F).trans_eq hp

theorem norm_expect_le_gowersNorm (j : ℕ) (f : H → ℂ) :
    ‖𝔼 x, f x‖ ≤ gowersNorm (j + 1) f := by
  induction j with
  | zero => exact (gowersNorm_one f).ge
  | succ j ih => exact ih.trans (gowersNorm_le_succ j f)

theorem gowersNorm_mul_character (j : ℕ) (χ f : H → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hunit : ∀ x, ‖χ x‖ = 1) :
    gowersNorm (j + 2) (fun x ↦ χ x * f x) = gowersNorm (j + 2) f := by
  have hcancel (x : H) : χ x * star (χ x) = 1 := by
    change χ x * (starRingEnd ℂ) (χ x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  have hd (h : H) : multiplicativeDerivative (fun x ↦ χ x * f x) h =
      (fun x ↦ star (χ h) * multiplicativeDerivative f h x) := by
    funext x
    simp only [multiplicativeDerivative, hχ, star_mul]
    calc
      _ =
          (χ x * star (χ x)) * (star (χ h) * (f x * star (f (x + h)))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _)
    (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  simp only [hd, gowersNorm_const_mul, norm_star, hunit, one_mul]

theorem gowersNorm_const (j : ℕ) (c : ℂ) :
    gowersNorm (j + 1) (fun _ : H ↦ c) = ‖c‖ := by
  simpa only [mul_one, gowersNorm_const_one] using
    (gowersNorm_const_mul j c (fun _ : H ↦ 1))

@[simp] theorem gowersNorm_zero (j : ℕ) :
    gowersNorm (j + 1) (fun _ : H ↦ 0) = 0 := by
  rw [gowersNorm_const, norm_zero]

theorem gowersNorm_neg (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ -f x) = gowersNorm (j + 1) f := by
  simpa using gowersNorm_const_mul j (-1) f

theorem gowersNorm_sub_le (j : ℕ) (f g : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ f x - g x) ≤
      gowersNorm (j + 1) f + gowersNorm (j + 1) g := by
  simpa only [sub_eq_add_neg, gowersNorm_neg] using gowersNorm_add j f (fun x ↦ -g x)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem norm_gowersMoment_le_mean_norm (j : ℕ) (f : H → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : ‖gowersMoment j f‖ ≤ 𝔼 x, ‖f x‖ := by
  induction j generalizing f with
  | zero => exact RCLike.norm_expect_le (K := ℂ)
  | succ j ih =>
    have hunit (h x : H) : ‖multiplicativeDerivative f h x‖ ≤ 1 := by
      simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
        mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hnorm (h x : H) : ‖multiplicativeDerivative f h x‖ ≤ ‖f x‖ := by
      simpa only [multiplicativeDerivative, norm_mul, norm_star, mul_one] using
        mul_le_mul_of_nonneg_left (hf (x + h)) (norm_nonneg (f x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment j (multiplicativeDerivative f h)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : H, 𝔼 x, ‖f x‖ := by
        apply Finset.expect_le_expect
        intro h _
        exact (ih _ (hunit h)).trans (Finset.expect_le_expect (fun x _ => hnorm h x))
      _ = _ := Fintype.expect_const _

theorem gowersNorm_pow_le_mean_norm (j : ℕ) (f : H → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersNorm (j + 1) f ^ (2 ^ (j + 1)) ≤ 𝔼 x, ‖f x‖ := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_mean_norm (j + 1) f hf

theorem gowersNorm_le_of_mean_norm_le_pow (j : ℕ) (f : H → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hmean : (𝔼 x, ‖f x‖) ≤ ε ^ (2 ^ (j + 1))) : gowersNorm (j + 1) f ≤ ε := by
  exact le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hε
    ((gowersNorm_pow_le_mean_norm j f hf).trans hmean)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def restrictTo (Q : Finset H) (f : H → ℂ) : H → ℂ :=
  fun x ↦ if x ∈ Q then f x else 0

omit [AddCommGroup H] [Fintype H] in
@[simp] theorem restrictTo_empty (f : H → ℂ) :
    restrictTo ∅ f = (fun _ ↦ 0) := by
  funext x
  simp [restrictTo]

omit [AddCommGroup H] in
theorem expect_restrictTo (Q : Finset H) (f : H → ℂ) :
    (𝔼 x, restrictTo Q f x) = (∑ x ∈ Q, f x) / Fintype.card H := by
  simp [restrictTo, Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem norm_expect_restrict_one (Q : Finset H) :
    ‖𝔼 x, restrictTo Q (fun _ ↦ 1) x‖ = (Q.card : ℝ) / Fintype.card H := by
  rw [expect_restrictTo]
  simp

theorem gowersNorm_restrict_one_pos (j : ℕ) {Q : Finset H} (hQ : Q.Nonempty) :
    0 < gowersNorm (j + 1) (restrictTo Q (fun _ ↦ 1)) := by
  have hmean : 0 < ‖𝔼 x, restrictTo Q (fun _ ↦ 1) x‖ := by
    rw [norm_expect_restrict_one]
    exact div_pos (by exact_mod_cast hQ.card_pos)
      (by exact_mod_cast Fintype.card_pos)
  exact hmean.trans_le (norm_expect_le_gowersNorm j _)

noncomputable def restrictedGowersNorm (j : ℕ) (Q : Finset H) (f : H → ℂ) : ℝ :=
  gowersNorm j (restrictTo Q f) / gowersNorm j (restrictTo Q (fun _ ↦ 1))

theorem restrictedGowersNorm_nonneg (j : ℕ) (Q : Finset H) (f : H → ℂ) :
    0 ≤ restrictedGowersNorm (j + 1) Q f :=
  div_nonneg (gowersNorm_nonneg j _) (gowersNorm_nonneg j _)

theorem restrictedGowersNorm_one (j : ℕ) {Q : Finset H} (hQ : Q.Nonempty) :
    restrictedGowersNorm (j + 1) Q (fun _ ↦ 1) = 1 :=
  div_self (gowersNorm_restrict_one_pos j hQ).ne'

theorem restrictedGowersNorm_degree_one {Q : Finset H} (hQ : Q.Nonempty) (f : H → ℂ) :
    restrictedGowersNorm 1 Q f = ‖𝔼 x ∈ Q, f x‖ := by
  rw [restrictedGowersNorm, gowersNorm_one, gowersNorm_one,
    norm_expect_restrict_one, expect_restrictTo, Finset.expect_eq_sum_div_card]
  simp only [norm_div, Complex.norm_natCast]
  have hcard : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem gowersNorm_restrict_pow (j : ℕ) (Q : Finset H) (f : H → ℂ) :
    gowersNorm (j + 1) (restrictTo Q f) ^ (2 ^ (j + 1)) =
      (gowersMoment (j + 1) (restrictTo Q (fun _ ↦ 1))).re *
        restrictedGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) := by
  by_cases hQ : Q.Nonempty
  · rw [restrictedGowersNorm, div_pow, ← gowersNorm_pow]
    field_simp [(gowersNorm_restrict_one_pos j hQ).ne']
  · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he, restrictedGowersNorm, gowersNorm_zero]

omit [AddCommGroup H] [Fintype H] in
theorem restrictTo_add (Q : Finset H) (f g : H → ℂ) :
    restrictTo Q (fun x ↦ f x + g x) = fun x ↦ restrictTo Q f x + restrictTo Q g x := by
  funext x
  by_cases hx : x ∈ Q <;> simp [restrictTo, hx]

theorem restrictedGowersNorm_add (j : ℕ) (Q : Finset H) (f g : H → ℂ) :
    restrictedGowersNorm (j + 1) Q (fun x ↦ f x + g x) ≤
      restrictedGowersNorm (j + 1) Q f + restrictedGowersNorm (j + 1) Q g := by
  simp only [restrictedGowersNorm, restrictTo_add]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gowersNorm_add j _ _) (gowersNorm_nonneg j _)

theorem norm_mixedGowersMoment_restrict_le (j : ℕ) (Q : Finset H)
    (F : (Fin (j + 1) → Bool) → H → ℂ) :
    ‖mixedGowersMoment (j + 1) (fun ω ↦ restrictTo Q (F ω))‖ /
        (gowersMoment (j + 1) (restrictTo Q (fun _ ↦ 1))).re ≤
      ∏ ω, restrictedGowersNorm (j + 1) Q (F ω) := by
  simp only [restrictedGowersNorm, Finset.prod_div_distrib]
  rw [Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [gowersNorm_pow]
  exact div_le_div_of_nonneg_right (norm_mixedGowersMoment_le j _)
    (gowersMoment_re_nonneg j _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

theorem multiplicativeDerivative_norm_le_one (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) : ‖multiplicativeDerivative f h x‖ ≤ 1 := by
  simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
    mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

variable [Fintype G]

theorem gowersNorm_le_one (s : ℕ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersNorm (s + 1) f ≤ 1 := by
  apply gowersNorm_le_of_mean_norm_le_pow s f hf (by norm_num)
  simpa only [one_pow, Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun x _ => hf x)

def derivativeInverseBudget (s : ℕ) (p : ℝ) : ℝ := (2 ^ (s + 2) : ℕ) * p + 2

theorem derivativeInverseBudget_ge_two (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    2 ≤ derivativeInverseBudget s p := by
  unfold derivativeInverseBudget
  exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp)

theorem exists_many_large_gowers_derivatives (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    (hG : Real.exp (-p) ≤ gowersNorm (s + 2) f) :
    ∃ H : Finset G, H.Nonempty ∧
      Real.exp (-derivativeInverseBudget s p) * Fintype.card G ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, Real.exp (-derivativeInverseBudget s p) ≤
        gowersNorm (s + 1) (multiplicativeDerivative f h) := by
  let a := Real.exp (-((2 ^ (s + 2) : ℕ) : ℝ) * p)
  have hmean : a ≤ 𝔼 h, gowersNorm (s + 1) (multiplicativeDerivative f h) ^
      (2 ^ (s + 1)) := by
    rw [← gowersNorm_derivative]
    calc
      a = Real.exp (-p) ^ (2 ^ (s + 2)) := by
        dsimp [a]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hG _
  have hunit (h : G) : gowersNorm (s + 1) (multiplicativeDerivative f h) ≤ 1 :=
    gowersNorm_le_one s _ (multiplicativeDerivative_norm_le_one f hf h)
  obtain ⟨H, hcard, hlarge⟩ := exists_dense_level_set
    (fun h => gowersNorm (s + 1) (multiplicativeDerivative f h) ^ (2 ^ (s + 1)))
    (Real.exp_nonneg _) (fun h => pow_le_one₀ (gowersNorm_nonneg s _) (hunit h)) hmean
  have hsmall : Real.exp (-derivativeInverseBudget s p) ≤ a / 2 := by
    calc
      _ ≤ Real.exp (-((2 ^ (s + 2) : ℕ) : ℝ) * p - 1) := by
        apply Real.exp_le_exp.mpr
        unfold derivativeInverseBudget
        linarith
      _ ≤ _ := exp_sub_one_le_half_exp _
  have hdense : Real.exp (-derivativeInverseBudget s p) * Fintype.card G ≤
      (H.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)).trans hcard
  have hnonempty : H.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    exact_mod_cast (mul_pos (Real.exp_pos _) hpos).trans_le hdense
  refine ⟨H, hnonempty, hdense, fun h hh => ?_⟩
  exact exp_neg_le_of_pow (gowersNorm_nonneg s _)
    (by linarith [derivativeInverseBudget_ge_two s hp])
    (pow_ne_zero _ (by norm_num)) (hsmall.trans (hlarge h hh))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def groupCubeSet (j : ℕ) (Q : Finset H) : Finset ((Fin j → H) × H) :=
  Finset.univ.filter (fun p ↦ ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q)

def groupCubeCount (j : ℕ) (Q : Finset H) : ℕ := (groupCubeSet j Q).card

omit [Fintype H] in
theorem mixedCubeProduct_indicator (j : ℕ) (Q : Finset H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct (fun _ ↦ restrictTo Q (fun _ ↦ 1)) hs x =
      if ∀ ω : Fin j → Bool, x + cubeShift hs ω ∈ Q then 1 else 0 := by
  have hv (ω : Fin j → Bool) :
      conjugationPower (booleanWeight ω) (restrictTo Q (fun _ ↦ 1) (x + cubeShift hs ω)) =
        if x + cubeShift hs ω ∈ Q then 1 else 0 := by
    by_cases hω : x + cubeShift hs ω ∈ Q <;> simp [restrictTo, hω]
  simp only [mixedCubeProduct, hv]
  by_cases hall : ∀ ω : Fin j → Bool, x + cubeShift hs ω ∈ Q
  · simp [hall]
  · rw [ite_eq_right hall]
    obtain ⟨ω, hω⟩ := not_forall.mp hall
    exact Finset.prod_eq_zero (Finset.mem_univ ω) (ite_eq_right hω)

theorem gowersMoment_indicator_eq_cubeCount (j : ℕ) (Q : Finset H) :
    gowersMoment j (restrictTo Q (fun _ ↦ 1)) =
      (groupCubeCount j Q : ℂ) / (Fintype.card H : ℂ) ^ (j + 1) := by
  rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  simp_rw [mixedCubeProduct_indicator]
  rw [← Finset.expect_product', Finset.univ_product_univ]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ p : (Fin j → H) × H,
      if ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q then (1 : ℂ) else 0) =
        (groupCubeCount j Q : ℂ) := by
    simp [groupCubeCount, groupCubeSet]
  rw [hsum]
  simp [Fintype.card_prod, pow_succ]

theorem gowersMoment_indicator_re (j : ℕ) (Q : Finset H) :
    (gowersMoment j (restrictTo Q (fun _ ↦ 1))).re =
      (groupCubeCount j Q : ℝ) / (Fintype.card H : ℝ) ^ (j + 1) := by
  rw [gowersMoment_indicator_eq_cubeCount]
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast] using
    (Complex.ofReal_re ((groupCubeCount j Q : ℝ) / (Fintype.card H : ℝ) ^ (j + 1)))

theorem gowersNorm_restrict_cubeCount (j : ℕ) (Q : Finset H) (f : H → ℂ) :
    gowersNorm (j + 1) (restrictTo Q f) ^ (2 ^ (j + 1)) =
      ((groupCubeCount (j + 1) Q : ℝ) / (Fintype.card H : ℝ) ^ (j + 2)) *
        restrictedGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) := by
  rw [gowersNorm_restrict_pow, gowersMoment_indicator_re]

theorem card_le_groupCubeCount (j : ℕ) (Q : Finset H) : Q.card ≤ groupCubeCount j Q := by
  have hi : Function.Injective (fun x : H ↦ ((0 : Fin j → H), x)) := by
    intro x y h
    exact congrArg Prod.snd h
  have hsub : Q.image (fun x ↦ ((0 : Fin j → H), x)) ⊆ groupCubeSet j Q := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro ω
    simpa [cubeShift] using hx
  calc
    Q.card = (Q.image (fun x ↦ ((0 : Fin j → H), x))).card :=
      (Finset.card_image_of_injective Q hi).symm
    _ ≤ groupCubeCount j Q := Finset.card_le_card hsub

theorem groupCubeCount_pos (j : ℕ) {Q : Finset H} (hQ : Q.Nonempty) :
    0 < groupCubeCount j Q := hQ.card_pos.trans_le (card_le_groupCubeCount j Q)

end Erdos3

end

section

namespace Erdos3

variable {G : Type*} [AddCommGroup G]

theorem cubeProduct_norm_le_one (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hs : List G) (x : G) : ‖cubeProduct f hs x‖ ≤ 1 := by
  induction hs generalizing x with
  | nil => simpa only [cubeProduct_nil] using hf x
  | cons h hs ih =>
    rw [cubeProduct_cons, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih x)).trans (ih (x + h))

theorem cubeProduct_mul (f g : G → ℂ) (hs : List G) (x : G) :
    cubeProduct (fun y => f y * g y) hs x = cubeProduct f hs x * cubeProduct g hs x := by
  induction hs generalizing x with
  | nil => simp only [cubeProduct_nil]
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih, star_mul]
    ring

theorem cubeProduct_star (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct (fun y => star (f y)) hs x = star (cubeProduct f hs x) := by
  induction hs generalizing x with
  | nil => simp only [cubeProduct_nil]
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih, star_mul, star_star]
    exact mul_comm _ _

theorem cubeProduct_tuple_cons {d : ℕ} (f : G → ℂ) (h : G)
    (u : Fin d → G) (x : G) :
    cubeProduct f (List.ofFn (Fin.cons h u)) x =
      cubeProduct (multiplicativeDerivative f h) (List.ofFn u) x := by
  rw [List.ofFn_cons, cubeProduct_cons_eq_derivative]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def additiveQuadrupleCorrelation (g : G → G → ℂ) (a h k : G) : ℝ :=
  ‖𝔼 x, star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))‖

theorem derivative_correlations_force_additive_quadruples
    (f : G → ℂ) (g : G → G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 h, ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖) ^ 4 ≤
      𝔼 a, 𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
  let C (a : G) := 𝔼 h, ‖𝔼 x, multiplicativeDerivative f a x *
    (star (g h x) * g (h - a) (x + a))‖
  have hfirst : (𝔼 h, ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖) ^ 2 ≤
      𝔼 a, C a := by
    have hcs := shifted_test_cauchy_schwarz f (fun x => star (f x))
      (fun h x => star (g h x)) (M := 1) (by simpa only [norm_star] using hf)
    have hreindex : (𝔼 h, 𝔼 k, ‖𝔼 x, f x * star (f (x + h - k)) *
        star (g h x) * g k (x + h - k)‖) = 𝔼 a, C a := by
      calc
        _ = 𝔼 h, 𝔼 a, ‖𝔼 x, multiplicativeDerivative f a x *
            (star (g h x) * g (h - a) (x + a))‖ := by
          apply Finset.expect_congr rfl
          intro h _
          apply Fintype.expect_equiv (Equiv.subLeft h)
          intro k
          simp only [Equiv.subLeft_apply, sub_sub_cancel, multiplicativeDerivative,
            ← add_sub_assoc, mul_assoc]
        _ = _ := Finset.expect_comm _ _ _
    rw [← hreindex]
    simpa only [one_pow, one_mul, star_star, multiplicativeDerivative, mul_assoc] using hcs
  have hsecond (a : G) : C a ^ 2 ≤
      𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
    have hcs := finite_absolute_cauchy_schwarz (multiplicativeDerivative f a)
      (fun h x => star (g h x) * g (h - a) (x + a))
      (multiplicativeDerivative_norm_le_one f hf a)
    simpa only [one_pow, one_mul, C, additiveQuadrupleCorrelation, star_mul,
      star_star, mul_assoc, mul_comm, mul_left_comm] using hcs
  calc
    _ = ((𝔼 h, ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖) ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 a, C a) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ 𝔼 a, C a ^ 2 := expect_square_le C
    _ ≤ _ := Finset.expect_le_expect (fun a _ => hsecond a)

theorem additiveQuadrupleCorrelation_le_one (g : G → G → ℂ)
    (hg : ∀ h x, ‖g h x‖ ≤ 1) (a h k : G) : additiveQuadrupleCorrelation g a h k ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  simp only [norm_mul, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg _ _)
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem derivative_correlation_energy_exchange (f : G → ℂ) (g : G → G → ℂ) :
    (𝔼 h, ‖finiteCorrelation Finset.univ (multiplicativeDerivative f h) (g h)‖ ^ 2) =
      𝔼 k, 𝔼 h, (finiteCorrelation Finset.univ
        (multiplicativeDerivative (multiplicativeDerivative f k) h)
        (multiplicativeDerivative (g h) k)).re := by
  calc
    _ = 𝔼 h, 𝔼 k, (finiteCorrelation Finset.univ
        (multiplicativeDerivative (multiplicativeDerivative f h) k)
        (multiplicativeDerivative (g h) k)).re := by
      apply Finset.expect_congr rfl
      intro h _
      exact correlation_sq_eq_expect_derivative (multiplicativeDerivative f h) (g h)
    _ = 𝔼 k, 𝔼 h, (finiteCorrelation Finset.univ
        (multiplicativeDerivative (multiplicativeDerivative f h) k)
        (multiplicativeDerivative (g h) k)).re := Finset.expect_comm _ _ _
    _ = _ := by
      apply Finset.expect_congr rfl
      intro k _
      apply Finset.expect_congr rfl
      intro h _
      rw [multiplicativeDerivative_comm]

theorem exists_many_exchanged_derivative_correlations
    (f : G → ℂ) (g : G → G → ℂ) (H : Finset G)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ h x, ‖g h x‖ ≤ 1)
    (hzero : ∀ h, h ∉ H → ∀ x, g h x = 0)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hdense : α * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, δ ≤ ‖finiteCorrelation Finset.univ (multiplicativeDerivative f h) (g h)‖) :
    ∃ Q : Finset (G × G), Q.Nonempty ∧
      α * δ ^ 2 / 2 * (Fintype.card G : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2 ∈ H ∧ α * δ ^ 2 / 2 ≤
        (finiteCorrelation Finset.univ
          (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2)
          (multiplicativeDerivative (g t.2) t.1)).re := by
  classical
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hmean : α * δ ^ 2 ≤
      𝔼 h, ‖finiteCorrelation Finset.univ (multiplicativeDerivative f h) (g h)‖ ^ 2 := by
    have hindicator : (𝔼 h : G, if h ∈ H then δ ^ 2 else 0) =
        (H.card : ℝ) * δ ^ 2 / Fintype.card G := by
      rw [Fintype.expect_eq_sum_div_card]
      simp
    calc
      _ ≤ (H.card : ℝ) * δ ^ 2 / Fintype.card G := by
        apply (le_div_iff₀ hcard).mpr
        nlinarith [mul_le_mul_of_nonneg_right hdense (sq_nonneg δ)]
      _ = _ := hindicator.symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        split_ifs with hh
        · exact pow_le_pow_left₀ hδ.le (hcorr h hh) 2
        · exact sq_nonneg _
  let value (t : G × G) := (finiteCorrelation Finset.univ
    (multiplicativeDerivative (multiplicativeDerivative f t.1) t.2)
    (multiplicativeDerivative (g t.2) t.1)).re
  have havg : α * δ ^ 2 ≤ 𝔼 t : G × G, value t := by
    rw [derivative_correlation_energy_exchange] at hmean
    simpa only [← Finset.univ_product_univ, Finset.expect_product, value] using hmean
  have hunit (t : G × G) : value t ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_finiteCorrelation_le Finset.univ_nonempty _ _
      (fun x _ => multiplicativeDerivative_norm_le_one _
        (multiplicativeDerivative_norm_le_one f hf t.1) t.2 x)
      (fun x _ => multiplicativeDerivative_norm_le_one (g t.2) (hg t.2) t.1 x))
  obtain ⟨Q, hQsize, hQ⟩ := exists_dense_level_set value (by positivity : 0 ≤ α * δ ^ 2) hunit havg
  have hcards : (Fintype.card (G × G) : ℝ) = (Fintype.card G : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Nat.cast_mul, pow_two]
  rw [hcards] at hQsize
  have hQne : Q.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < α * δ ^ 2 / 2 * (Fintype.card G : ℝ) ^ 2) hQsize
  refine ⟨Q, hQne, hQsize, ?_⟩
  intro t ht
  have hpositive : 0 < value t := lt_of_lt_of_le (by positivity) (hQ t ht)
  have hmem : t.2 ∈ H := by
    by_contra hn
    simp [value, finiteCorrelation, multiplicativeDerivative, hzero t.2 hn] at hpositive
  exact ⟨hmem, hQ t ht⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem conjugationPower_norm (n : ℕ) (z : ℂ) : ‖conjugationPower n z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ‖star (conjugationPower n z)‖ = ‖z‖
    rw [norm_star, ih]

theorem cubeProduct_eq_mixedCubeProduct {H : Type*} [AddCommGroup H]
    (f : H → ℂ) {d : ℕ} (k : Fin d → H) (x : H) :
    cubeProduct f (List.ofFn k) x = mixedCubeProduct (fun _ => f) k x := by
  induction d generalizing x with
  | zero => simp only [List.ofFn_zero, cubeProduct_nil, mixedCubeProduct_zero]
  | succ d ih =>
    rw [← Fin.cons_self_tail k, List.ofFn_cons, cubeProduct_cons, mixedCubeProduct_cons]
    rw [ih, ih]

theorem cubeProduct_eq_boolean_product {H : Type*} [AddCommGroup H]
    (f : H → ℂ) {d : ℕ} (k : Fin d → H) (x : H) :
    cubeProduct f (List.ofFn k) x =
      ∏ ω : Fin d → Bool, conjugationPower (booleanWeight ω) (f (x + cubeShift k ω)) :=
  cubeProduct_eq_mixedCubeProduct f k x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DiagonalImageDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem realDensityMeasure_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (φ : X → ℝ) :
    (∫ x, φ x ∂realDensityMeasure μ f) = ∫ x, f x * φ x ∂μ := by
  unfold realDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]

theorem realDensityMeasure_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (realDensityMeasure μ f) := by
  constructor
  rw [realDensityMeasure_apply μ f hf hf0 MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem realDensityMeasure_real_univ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    (realDensityMeasure μ f).real Set.univ = ∫ x, f x ∂μ := by
  change (realDensityMeasure μ f Set.univ).toReal = _
  rw [realDensityMeasure_apply μ f hf hf0 MeasurableSet.univ, Measure.restrict_univ,
    ENNReal.toReal_ofReal (integral_nonneg hf0)]

theorem mappedTest_eq_density {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (U : Ω → X) (hU : Measurable U)
    (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hmap : Measure.map U μ = realDensityMeasure ν f)
    (φ : X → ℝ) (hφ : Measurable φ) : mappedTest μ U φ = ∫ x, f x * φ x ∂ν := by
  change (∫ a, φ (U a) ∂μ) = _
  rw [← integral_map hU.aemeasurable hφ.aestronglyMeasurable, hmap,
    realDensityMeasure_integral ν f hf hf0]

theorem imageTranslationBound_of_density {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (U : Ω → (ι → ℝ)) (hU : Measurable U)
    (f : (ι → ℝ) → ℝ) (hf : Measurable f) (hfi : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hmap : Measure.map U μ = realDensityMeasure volume f) (H : ℝ≥0)
    (hmove : ∀ z, (∫ x, |f (x - z) - f x|) ≤ H * dist z 0) : ImageTranslationBound μ U H := by
  intro φ hφ hbound z
  have hshiftMeas : Measurable (fun x : ι → ℝ => φ (x + z)) :=
    hφ.comp (measurable_id.add_const z)
  rw [mappedTest_eq_density μ volume U hU f hf hf0 hmap
    (fun x => φ (x + z)) hshiftMeas, mappedTest_eq_density μ volume U hU f hf hf0 hmap φ hφ]
  have hshift := integral_add_right_eq_self (μ := volume) (fun x => f (x - z) * φ x) z
  simp only [add_sub_cancel_right] at hshift
  rw [hshift]
  have hi₁ : Integrable (fun x => f (x - z) * φ x) :=
    (hfi.comp_sub_right z).mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hi₂ : Integrable (fun x => f x * φ x) :=
    hfi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  rw [← integral_sub hi₁ hi₂]
  have hd : Integrable (fun x => |f (x - z) - f x|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hfi.comp_sub_right z).sub hfi).norm
  have hp (x : ι → ℝ) : ‖f (x - z) * φ x - f x * φ x‖ ≤ |f (x - z) - f x| := by
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)).trans_eq (mul_one _)
  have h := norm_integral_le_of_norm_le hd (Filter.Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h.trans (hmove z)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal Classical

variable {X T : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace T]

noncomputable def fixedSpatialBlockDensity
    (μ : Measure T) (center : X → ℝ) (rest : T → X → ℝ)
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) : (X → ℝ) → ℝ :=
  haarShiftDensity μ (fun t => center + rest t)
    (twoBoxDifferenceDensity (fun _ => 1) (fun _ => 1)
      (A.trans (ContinuousLinearEquiv.neg ℝ)) B)

noncomputable def fixedSpatialBlockDensityCap
    (B : (X → ℝ) ≃L[ℝ] (X → ℝ)) : ℝ≥0 :=
  linearBoxDensityCap (fun _ => 1) (fun _ => zero_lt_one) B

noncomputable def fixedSpatialBlockDensityLipschitz
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) : ℝ≥0 :=
  (fixedSpatialBlockDensityCap B *
    boxWindowTranslationBound (fun _ : X => 1) (fun _ => zero_lt_one)) *
    ‖(A.trans (ContinuousLinearEquiv.neg ℝ)).symm.toContinuousLinearMap‖₊

private theorem fixedSpatialBlockKernel_lipschitz
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    LipschitzWith (fixedSpatialBlockDensityLipschitz A B)
      (twoBoxDifferenceDensity (fun _ => 1) (fun _ => 1)
        (A.trans (ContinuousLinearEquiv.neg ℝ)) B) :=
  twoBoxDifferenceDensity_lipschitz _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one) _ _

theorem fixedSpatialBlockDensity_measurable
    (μ : Measure T) [SFinite μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    Measurable (fixedSpatialBlockDensity μ center rest A B) :=
  haarShiftDensity_measurable μ (measurable_const.add hrest)
    (fixedSpatialBlockKernel_lipschitz A B).continuous.measurable

theorem fixedSpatialBlockDensity_bounds
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    (∀ x, fixedSpatialBlockDensity μ center rest A B x ∈
      Set.Icc (0 : ℝ) (fixedSpatialBlockDensityCap B)) ∧
      LipschitzWith (fixedSpatialBlockDensityLipschitz A B)
        (fixedSpatialBlockDensity μ center rest A B) := by
  let f := twoBoxDifferenceDensity (fun _ : X => 1) (fun _ => 1)
    (A.trans (ContinuousLinearEquiv.neg ℝ)) B
  have hf : LipschitzWith (fixedSpatialBlockDensityLipschitz A B) f :=
    fixedSpatialBlockKernel_lipschitz A B
  have hc (x : X → ℝ) : f x ∈ Set.Icc (0 : ℝ) (fixedSpatialBlockDensityCap B) :=
    twoBoxDifferenceDensity_mem_Icc _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one) _ _ x
  apply densityMixture_uniform_bound μ (fun t x => f (x - (center + rest t)))
    (fixedSpatialBlockDensityCap B) (fixedSpatialBlockDensityLipschitz A B)
  · intro x
    exact (hf.continuous.measurable.comp
      (measurable_const.sub (measurable_const.add hrest))).aestronglyMeasurable
  · exact ae_of_all μ (fun t => ⟨fun x => hc _, by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_sub_right] using hf.dist_le_mul
        (x - (center + rest t)) (y - (center + rest t))⟩)

theorem fixedSpatialBlockDensity_probability_density
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    (∀ x, 0 ≤ fixedSpatialBlockDensity μ center rest A B x) ∧
      Integrable (fixedSpatialBlockDensity μ center rest A B) ∧
      (∫ x, fixedSpatialBlockDensity μ center rest A B x) = 1 := by
  apply haarShiftDensity_probability volume μ (measurable_const.add hrest)
    (fixedSpatialBlockKernel_lipschitz A B).continuous.measurable
    (twoBoxDifferenceDensity_integrable _ _ _ _)
  · intro x
    exact (twoBoxDifferenceDensity_mem_Icc _ _ (fun _ => zero_lt_one)
      (fun _ => zero_lt_one) _ _ x).1
  · exact twoBoxDifferenceDensity_mass _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one) _ _

theorem fixedSpatialBlockDensity_probability
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    IsProbabilityMeasure (realDensityMeasure volume (fixedSpatialBlockDensity μ center rest A B)) := by
  have hp := fixedSpatialBlockDensity_probability_density μ center hrest A B
  exact realDensityMeasure_probability volume _ hp.2.1 hp.1 hp.2.2

theorem fixedSpatialBlockDensity_real_test_integral
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ))
    (φ : (X → ℝ) → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, fixedSpatialBlockDensity μ center rest A B x * φ x) =
      ∫ t, ∫ u, boxProbabilityWindow (fun _ : X => 1) 0 u *
        ∫ v, boxProbabilityWindow (fun _ : X => 1) 0 v *
          φ (center + A u + B v + rest t) ∂volume ∂volume ∂μ := by
  have hf := fixedSpatialBlockKernel_lipschitz A B
  have hi := twoBoxDifferenceDensity_integrable (fun _ : X => 1) (fun _ => 1)
    (A.trans (ContinuousLinearEquiv.neg ℝ)) B
  have h0 (x : X → ℝ) : 0 ≤ twoBoxDifferenceDensity (fun _ : X => 1) (fun _ => 1)
      (A.trans (ContinuousLinearEquiv.neg ℝ)) B x :=
    (twoBoxDifferenceDensity_mem_Icc _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one) _ _ x).1
  have hm := twoBoxDifferenceDensity_mass (fun _ : X => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) (A.trans (ContinuousLinearEquiv.neg ℝ)) B
  change (∫ x, haarShiftDensity μ (fun t => center + rest t) _ x * φ x) = _
  rw [haarShiftDensity_test_integral volume μ (z := fun t => center + rest t)
    (measurable_const.add hrest)
    hf.continuous.measurable hi h0 hm φ hφ hbound]
  apply integral_congr_ae
  exact ae_of_all μ (fun t => by
    have he (u v : X → ℝ) :
        B v - (A.trans (ContinuousLinearEquiv.neg ℝ)) u + (center + rest t) =
          center + A u + B v + rest t := by
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.neg_apply,
        sub_neg_eq_add]
      abel
    simpa only [he] using twoBoxDifferenceDensity_test_integral (fun _ : X => 1)
      (fun _ => 1) (A.trans (ContinuousLinearEquiv.neg ℝ)) B
      (fun y => φ (y + (center + rest t)))
      (hφ.comp (measurable_id.add measurable_const)) (fun y => hbound _))

theorem fixedSpatialBlockDensity_complex_test_integral
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ))
    (φ : (X → ℝ) → ℂ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (fixedSpatialBlockDensity μ center rest A B x : ℂ) * φ x) =
      ∫ t, ∫ u, (boxProbabilityWindow (fun _ : X => 1) 0 u : ℂ) *
        ∫ v, (boxProbabilityWindow (fun _ : X => 1) 0 v : ℂ) *
          φ (center + A u + B v + rest t) ∂volume ∂volume ∂μ := by
  have hf := fixedSpatialBlockKernel_lipschitz A B
  have hi := twoBoxDifferenceDensity_integrable (fun _ : X => 1) (fun _ => 1)
    (A.trans (ContinuousLinearEquiv.neg ℝ)) B
  have h0 (x : X → ℝ) : 0 ≤ twoBoxDifferenceDensity (fun _ : X => 1) (fun _ => 1)
      (A.trans (ContinuousLinearEquiv.neg ℝ)) B x :=
    (twoBoxDifferenceDensity_mem_Icc _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one) _ _ x).1
  have hm := twoBoxDifferenceDensity_mass (fun _ : X => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) (A.trans (ContinuousLinearEquiv.neg ℝ)) B
  change (∫ x, (haarShiftDensity μ (fun t => center + rest t) _ x : ℂ) * φ x) = _
  rw [haarShiftDensity_test_integral_complex volume μ (z := fun t => center + rest t)
    (measurable_const.add hrest)
    hf.continuous.measurable hi h0 hm φ hφ hbound]
  apply integral_congr_ae
  exact ae_of_all μ (fun t => by
    have he (u v : X → ℝ) :
        B v - (A.trans (ContinuousLinearEquiv.neg ℝ)) u + (center + rest t) =
          center + A u + B v + rest t := by
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.neg_apply,
        sub_neg_eq_add]
      abel
    simpa only [he] using twoBoxDifferenceDensity_complex_test_integral (fun _ : X => 1)
      (fun _ => 1) (A.trans (ContinuousLinearEquiv.neg ℝ)) B
      (fun y => φ (y + (center + rest t)))
      (hφ.comp (measurable_id.add measurable_const)) (fun y => hbound _))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem boundedDensity_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {B : ℝ} (hB : ∀ x, f x ≤ B)
    [IsProbabilityMeasure (realDensityMeasure μ f)] : Integrable f μ ∧ (∫ x, f x ∂μ) = 1 := by
  have hi : Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hB x))
  refine ⟨hi, ?_⟩
  have he := realDensityMeasure_real_univ μ f hi hf0
  change ((realDensityMeasure μ f) Set.univ).toReal = _ at he
  rw [measure_univ, ENNReal.toReal_one] at he
  exact he.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem density_l1_le_of_bounded_tests {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g μ) {ε : ℝ}
    (he : ∀ φ : X → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |(∫ x, f x*φ x ∂μ)-(∫ x, g x*φ x ∂μ)| ≤ ε) :
    (∫ x, |f x-g x| ∂μ) ≤ ε := by
  let φ := fun x => if 0 ≤ f x-g x then (1 : ℝ) else -1
  have hφ : Measurable φ := Measurable.ite (measurableSet_le measurable_const (hf.sub hg))
    measurable_const measurable_const
  have hbound : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    dsimp [φ]
    split_ifs <;> norm_num
  have hif := hfi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hig := hgi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hid : (∫ x, f x*φ x ∂μ)-(∫ x, g x*φ x ∂μ) = ∫ x, |f x-g x| ∂μ := by
    rw [← integral_sub hif hig]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← sub_mul]
    dsimp [φ]
    split_ifs with hx
    · rw [mul_one, abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      ring
  have h := he φ hφ hbound
  rw [hid, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] at h
  exact h

theorem imageComparison_density_l1 {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (U V : Ω → X) (hU : Measurable U) (hV : Measurable V)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f ν) (hgi : Integrable g ν) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hUf : μ.map U = realDensityMeasure ν f) (hVg : μ.map V = realDensityMeasure ν g) {ε : ℝ}
    (he : ∀ φ : X → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |mappedTest μ U φ-mappedTest μ V φ| ≤ ε) : (∫ x, |f x-g x| ∂ν) ≤ ε := by
  apply density_l1_le_of_bounded_tests ν f g hf hg hfi hgi
  intro φ hφ hbound
  have h := he φ hφ hbound
  rw [mappedTest_eq_density μ ν U hU f hf hf0 hUf φ hφ,
    mappedTest_eq_density μ ν V hV g hg hg0 hVg φ hφ] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem realDensityMeasure_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) :
    realDensityMeasure (realDensityMeasure μ f) g = realDensityMeasure μ (fun x => f x * g x) := by
  unfold realDensityMeasure
  rw [← withDensity_mul μ hf.ennreal_ofReal hg.ennreal_ofReal]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (hf0 x)).symm

theorem ae_realDensityMeasure_of_forall_nonzero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (P : X → Prop)
    (hP : ∀ x, f x ≠ 0 → P x) : ∀ᵐ x ∂realDensityMeasure μ f, P x := by
  apply (ae_withDensity_iff hf.ennreal_ofReal).mpr
  filter_upwards [] with x hx
  apply hP x
  intro hzero
  simp only [hzero, ENNReal.ofReal_zero, ne_eq, not_true_eq_false] at hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {X : Type*} [Fintype X]

theorem fixedSpatialBlockDensityCap_eq
    (B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    (fixedSpatialBlockDensityCap B : ℝ) = inverseJacobian B := by
  change inverseJacobian B * (∏ _ : X, (1 : ℝ) / 1) = inverseJacobian B
  simp

theorem fixedSpatialNegBlock_inverse_norm
    (A : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    ‖(A.trans (ContinuousLinearEquiv.neg ℝ)).symm.toContinuousLinearMap‖₊ =
      ‖A.symm.toContinuousLinearMap‖₊ := by
  have he : (A.trans (ContinuousLinearEquiv.neg ℝ)).symm.toContinuousLinearMap =
      -A.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change A.symm (-x) = -(A.symm x)
    exact map_neg A.symm x
  rw [he, nnnorm_neg]

theorem fixedSpatialBlockDensityLipschitz_eq
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    (fixedSpatialBlockDensityLipschitz A B : ℝ) =
      2 * Fintype.card X * inverseJacobian B * ‖A.symm.toContinuousLinearMap‖ := by
  unfold fixedSpatialBlockDensityLipschitz
  rw [fixedSpatialNegBlock_inverse_norm]
  simp only [NNReal.coe_mul, fixedSpatialBlockDensityCap_eq, coe_nnnorm]
  change inverseJacobian B * (∑ _ : X, (2 : ℝ) / 1) * _ = _
  simp only [div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [DecidableEq X]

theorem fixedSpatialBlockDensity_bounds_of_inverseBounds
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    (center : X → ℝ) {rest : T → X → ℝ} (hrest : Measurable rest)
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) (CJ KA : ℝ≥0)
    (hJ : inverseJacobian B ≤ CJ) (hA : ‖A.symm.toContinuousLinearMap‖ ≤ KA) :
    (∀ x, fixedSpatialBlockDensity μ center rest A B x ∈ Set.Icc (0 : ℝ) CJ) ∧
      LipschitzWith (2 * Fintype.card X * CJ * KA)
        (fixedSpatialBlockDensity μ center rest A B) := by
  have hb := fixedSpatialBlockDensity_bounds μ center hrest A B
  constructor
  · intro x
    refine ⟨(hb.1 x).1, (hb.1 x).2.trans ?_⟩
    simpa only [fixedSpatialBlockDensityCap_eq] using hJ
  · apply hb.2.weaken
    apply NNReal.coe_le_coe.mp
    rw [fixedSpatialBlockDensityLipschitz_eq]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hJ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      hA (norm_nonneg _) (by positivity)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical ENNReal

theorem boxProbabilityWindow_one_eq_indicator (X : Type*) [Fintype X] :
    boxProbabilityWindow (fun _ : X => 1) 0 =
      (positiveUnitBox X).indicator (fun _ => (1 : ℝ)) := by
  funext u
  by_cases hu : u ∈ positiveUnitBox X
  · rw [Set.indicator_of_mem hu]
    simp only [boxProbabilityWindow, normalizedIntervalWindow, Pi.zero_apply,
      zero_add, div_one, intervalWindow]
    simp only [Set.indicator_of_mem (hu _ (Set.mem_univ _)), Finset.prod_const_one]
  · rw [Set.indicator_of_notMem hu]
    have he : ∃ i, u i ∉ Set.Ioc (0 : ℝ) 1 := by
      simpa only [positiveUnitBox, Set.mem_pi, Set.mem_univ, forall_const, not_forall] using hu
    obtain ⟨i, hi⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [normalizedIntervalWindow, Pi.zero_apply, zero_add, div_one,
      intervalWindow, Set.indicator_of_notMem hi]

theorem unitBoxMeasure_eq_boxWindowDensity (X : Type*) [Fintype X] :
    unitBoxMeasure X = realDensityMeasure volume (boxProbabilityWindow (fun _ : X => 1) 0) := by
  rw [boxProbabilityWindow_one_eq_indicator]
  change volume.restrict (positiveUnitBox X) =
    volume.withDensity (fun u => ENNReal.ofReal ((positiveUnitBox X).indicator (fun _ => (1 : ℝ)) u))
  have he : (fun u => ENNReal.ofReal ((positiveUnitBox X).indicator (fun _ => (1 : ℝ)) u)) =
      (positiveUnitBox X).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext u
    by_cases hu : u ∈ positiveUnitBox X <;> simp [hu]
  rw [he]
  exact (withDensity_indicator_one (μ := volume) (positiveUnitBox_measurable (ι := X))).symm

theorem unitBoxMeasure_real_integral {X : Type*} [Fintype X] (φ : (X → ℝ) → ℝ) :
    (∫ u, φ u ∂unitBoxMeasure X) =
      ∫ u, boxProbabilityWindow (fun _ : X => 1) 0 u * φ u := by
  rw [unitBoxMeasure_eq_boxWindowDensity,
    realDensityMeasure_integral volume _ (boxProbabilityWindow_measurable _ _)
      (boxProbabilityWindow_nonneg _ (fun _ => zero_lt_one) _)]

variable {X T : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace T]

theorem fixedSpatialBlockDensity_mapped_real_integral
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ))
    (φ : (X → ℝ) → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ p, φ (center + A p.2.1 + B p.2.2 + rest p.1)
      ∂μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))) =
        ∫ y, fixedSpatialBlockDensity μ center rest A B y * φ y := by
  have hmap : Measurable (fun p : T × ((X → ℝ) × (X → ℝ)) =>
      center + A p.2.1 + B p.2.2 + rest p.1) := by
    fun_prop
  have hi : Integrable (fun p => φ (center + A p.2.1 + B p.2.2 + rest p.1))
      (μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))) :=
    (integrable_const C).mono' (hφ.comp hmap).aestronglyMeasurable
      (ae_of_all _ (fun p => hbound _))
  rw [integral_prod _ hi, fixedSpatialBlockDensity_real_test_integral μ center hrest A B φ hφ hbound]
  apply integral_congr_ae
  filter_upwards [] with t
  have hit : Integrable (fun p : (X → ℝ) × (X → ℝ) =>
      φ (center + A p.1 + B p.2 + rest t)) ((unitBoxMeasure X).prod (unitBoxMeasure X)) :=
    (integrable_const C).mono'
      (hφ.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ (fun p => hbound _))
  rw [integral_prod _ hit, unitBoxMeasure_real_integral]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [unitBoxMeasure_real_integral]

theorem fixedSpatialBlockDensity_image_law
    (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
    (hrest : Measurable rest) (A B : (X → ℝ) ≃L[ℝ] (X → ℝ)) :
    (μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))).map
        (fun p => center + A p.2.1 + B p.2.2 + rest p.1) =
      realDensityMeasure volume (fixedSpatialBlockDensity μ center rest A B) := by
  let source := μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))
  let U := fun p : T × ((X → ℝ) × (X → ℝ)) => center + A p.2.1 + B p.2.2 + rest p.1
  have hU : Measurable U := by fun_prop
  let : IsProbabilityMeasure (source.map U) := inferInstance
  let := fixedSpatialBlockDensity_probability μ center hrest A B
  change source.map U = _
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hb : ∀ x, ‖s.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  have ht := fixedSpatialBlockDensity_mapped_real_integral μ center hrest A B
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) hb
  change (∫ p, s.indicator (fun _ => (1 : ℝ)) (U p) ∂source) = _ at ht
  rw [← integral_map hU.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable,
    ← realDensityMeasure_integral volume _ (fixedSpatialBlockDensity_measurable μ center hrest A B)
      (fixedSpatialBlockDensity_probability_density μ center hrest A B).1] at ht
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem coordinateScaleEquiv_det (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    LinearMap.det (coordinateScaleEquiv d hd).toLinearMap = ∏ i, d i :=
  diagonalDensityTransport_det d hd

noncomputable def diagonalImageDensity (d : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (∏ i, |d i|)⁻¹ * f (fun i => x i / d i)

theorem diagonalImageDensity_eq_pullback (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (f : (ι → ℝ) → ℝ) :
    diagonalImageDensity d f =
      linearDensityPullback (coordinateScaleEquiv d hd).toContinuousLinearEquiv f := by
  funext x
  simpa only [diagonalImageDensity, diagonalDensityTransport, Finset.abs_prod] using
    (diagonalDensityTransport_eq d hd f x).symm

theorem diagonalImageDensity_measurable (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) : Measurable (diagonalImageDensity d f) := by
  rw [diagonalImageDensity_eq_pullback d hd]
  exact linearDensityPullback_measurable _ hf

theorem diagonalImageDensity_nonneg (d : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ι → ℝ) :
    0 ≤ diagonalImageDensity d f x :=
  mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg (fun i _ => abs_nonneg (d i)))) (hf _)

theorem diagonalImageDensity_integrable (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f) : Integrable (diagonalImageDensity d f) := by
  rw [diagonalImageDensity_eq_pullback d hd]
  exact linearDensityPullback_integrable _ hf

theorem diagonalImageDensity_integral (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (f : (ι → ℝ) → ℝ) : (∫ x, diagonalImageDensity d f x) = ∫ x, f x := by
  rw [diagonalImageDensity_eq_pullback d hd]
  exact linearDensityPullback_integral _ f

theorem diagonalImageDensity_test_integral (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (f φ : (ι → ℝ) → ℝ) :
    (∫ x, diagonalImageDensity d f x * φ x) = ∫ x, f x * φ (fun i => d i * x i) := by
  rw [diagonalImageDensity_eq_pullback d hd]
  exact linearDensityPullback_test_integral _ f φ

theorem diagonalImageDensity_l1_le_of_tests (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f) (hgi : Integrable g) {ε : ℝ}
    (he : ∀ φ : (ι → ℝ) → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |(∫ x, f x * φ (fun i => d i * x i)) - (∫ x, g x * φ x)| ≤ ε) :
    (∫ x, |diagonalImageDensity d f x - g x|) ≤ ε := by
  apply density_l1_le_of_bounded_tests volume _ g
    (diagonalImageDensity_measurable d hd hf) hg
    (diagonalImageDensity_integrable d hd hfi) hgi
  intro φ hφ hφb
  rw [diagonalImageDensity_test_integral d hd]
  exact he φ hφ hφb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProgressionPartitionComposition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def truncatedProgressionLength (N a q H : ℕ) : ℕ :=
  if a < N then min H ((N - 1 - a) / q + 1) else 0

theorem lt_truncatedProgressionLength_iff {N a q H j : ℕ} (hq : 0 < q) :
    j < truncatedProgressionLength N a q H ↔ j < H ∧ a + q * j < N := by
  by_cases ha : a < N
  · simp only [truncatedProgressionLength, ite_eq_left ha, lt_min_iff]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm j q]
    omega
  · simp only [truncatedProgressionLength, ite_eq_right ha, Nat.not_lt_zero, false_iff,
      not_and]
    omega

def progressionBlockLabel {N : ℕ} (q H : ℕ) (hq : 0 < q) (n : Fin N) :
    Fin q × Fin (N / q / H + 1) :=
  (⟨n.val % q, Nat.mod_lt _ hq⟩,
    ⟨n.val / q / H, Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt n.isLt)))⟩)

def progressionBlockStart {N q H : ℕ} (i : Fin q × Fin (N / q / H + 1)) : ℕ :=
  i.1.val + q * (H * i.2.val)

theorem progressionBlock_reconstruct {N q H : ℕ} (hq : 0 < q) (n : Fin N) :
    progressionBlockStart (progressionBlockLabel q H hq n) + q * (n.val / q % H) =
      n.val := by
  dsimp [progressionBlockStart, progressionBlockLabel]
  calc
    _ = n.val % q + q * (n.val / q % H + H * (n.val / q / H)) := by ring
    _ = n.val := by rw [Nat.mod_add_div, Nat.mod_add_div]

theorem progressionBlockLabel_of_point {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) {j : ℕ} (hj : j < H)
    (hpoint : progressionBlockStart i + q * j < N) :
    progressionBlockLabel q H hq ⟨progressionBlockStart i + q * j, hpoint⟩ = i := by
  apply Prod.ext <;> apply Fin.ext
  · simp [progressionBlockLabel, progressionBlockStart, Nat.add_mod,
      Nat.mod_eq_of_lt i.1.isLt]
  · change (i.1.val + q * (H * i.2.val) + q * j) / q / H = i.2.val
    rw [show i.1.val + q * (H * i.2.val) + q * j =
      i.1.val + q * (H * i.2.val + j) by ring]
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.1.isLt, zero_add]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hj, zero_add]

theorem progressionBlockLabel_eq_iff {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) (n : Fin N) :
    progressionBlockLabel q H hq n = i ↔
      ∃ j < truncatedProgressionLength N (progressionBlockStart i) q H,
        n.val = progressionBlockStart i + q * j := by
  constructor
  · intro hi
    have heq := progressionBlock_reconstruct (H := H) hq n
    rw [hi] at heq
    exact ⟨n.val / q % H,
      (lt_truncatedProgressionLength_iff hq).mpr
        ⟨Nat.mod_lt _ hH, lt_of_eq_of_lt heq n.isLt⟩,
      heq.symm⟩
  · rintro ⟨j, hj, hn⟩
    have hj' := (lt_truncatedProgressionLength_iff hq).mp hj
    have heq := progressionBlockLabel_of_point hq hH i hj'.1 hj'.2
    have hfin : n = ⟨progressionBlockStart i + q * j, hj'.2⟩ := Fin.ext hn
    rwa [← hfin] at heq

noncomputable def progressionBlockEquiv {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) :
    Fin (truncatedProgressionLength N (progressionBlockStart i) q H) ≃
      ↥(partitionCell (progressionBlockLabel q H hq) i) := by
  let point (j : Fin (truncatedProgressionLength N (progressionBlockStart i) q H)) :
      ↥(partitionCell (progressionBlockLabel q H hq) i) :=
    ⟨⟨progressionBlockStart i + q * j.val,
        ((lt_truncatedProgressionLength_iff hq).mp j.isLt).2⟩,
      (mem_partitionCell _ _ _).mpr
        (progressionBlockLabel_of_point hq hH i
          ((lt_truncatedProgressionLength_iff hq).mp j.isLt).1 _)⟩
  apply Equiv.ofBijective point
  constructor
  · intro j k hjk
    apply Fin.ext
    have heq : progressionBlockStart i + q * j.val =
        progressionBlockStart i + q * k.val := congrArg (fun n => n.val.val) hjk
    exact mul_left_cancel₀ hq.ne' (Nat.add_left_cancel heq)
  · intro n
    obtain ⟨j, hj, hn⟩ := (progressionBlockLabel_eq_iff hq hH i n.val).mp
      ((mem_partitionCell _ _ _).mp n.property)
    exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hn.symm)⟩

theorem progressionBlock_card {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) :
    (partitionCell (progressionBlockLabel q H hq) i).card =
      truncatedProgressionLength N (progressionBlockStart i) q H := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_congr (progressionBlockEquiv hq hH i)).symm

theorem progressionBlock_expect {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) (f : ℕ → ℝ) :
    (𝔼 n ∈ partitionCell (progressionBlockLabel q H hq) i, f n.val) =
      𝔼 j : Fin (truncatedProgressionLength N (progressionBlockStart i) q H),
        f (progressionBlockStart i + q * j.val) := by
  classical
  have he := Fintype.expect_equiv (progressionBlockEquiv hq hH i)
    (fun j => f (progressionBlockStart i + q * j.val))
    (fun n => f n.val.val) (fun _ => rfl)
  have hcoe : (𝔼 n : ↥(partitionCell (progressionBlockLabel q H hq) i), f n.val.val) =
      𝔼 n ∈ partitionCell (progressionBlockLabel q H hq) i, f n.val := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
    rw [Finset.sum_coe_sort (partitionCell (progressionBlockLabel q H hq) i)
      (fun n : Fin N => f n.val)]
  exact hcoe.symm.trans he.symm

theorem progressionBlock_label_count (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) ≤ N / H + q := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_right
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q H, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem progressionBlock_label_count_mul (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ N + q * H := by
  calc
    _ ≤ (N / H + q) * H := Nat.mul_le_mul_right H (progressionBlock_label_count N q H)
    _ = N / H * H + q * H := Nat.add_mul _ _ _
    _ ≤ N + q * H := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem progressionBlock_label_count_mul_le_twice {N q H : ℕ} (hfit : q * H ≤ N) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ 2 * N := by
  have h := progressionBlock_label_count_mul N q H
  omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

structure FiniteProgressionPartition (N : ℕ) where
  Label : Type
  labelFintype : Fintype Label
  start : Label → ℕ
  step : Label → ℕ
  length : Label → ℕ
  step_pos : ∀ i, 0 < step i
  equiv : (Σ i : Label, Fin (length i)) ≃ Fin N
  equiv_val : ∀ i (j : Fin (length i)), (equiv ⟨i, j⟩).val = start i + step i * j.val

attribute [instance] FiniteProgressionPartition.labelFintype

namespace FiniteProgressionPartition

variable {N : ℕ} (P : FiniteProgressionPartition N)

def point (i : P.Label) (j : Fin (P.length i)) : Fin N := P.equiv ⟨i, j⟩

@[simp] theorem point_val (i : P.Label) (j : Fin (P.length i)) :
    (P.point i j).val = P.start i + P.step i * j.val := P.equiv_val i j

theorem point_lt (i : P.Label) {j : ℕ} (hj : j < P.length i) :
    P.start i + P.step i * j < N := by
  simpa only [P.point_val] using (P.point i ⟨j, hj⟩).isLt

def cell (n : Fin N) : P.Label := (P.equiv.symm n).1

def offset (n : Fin N) : Fin (P.length (P.cell n)) := (P.equiv.symm n).2

@[simp] theorem cell_point (i : P.Label) (j : Fin (P.length i)) :
    P.cell (P.point i j) = i := by simp [cell, point]

@[simp] theorem point_cell_offset (n : Fin N) : P.point (P.cell n) (P.offset n) = n := by
  exact P.equiv.apply_symm_apply n

noncomputable def pointEquiv (i : P.Label) :
    Fin (P.length i) ≃ ↥(partitionCell P.cell i) := by
  let f (j : Fin (P.length i)) : ↥(partitionCell P.cell i) :=
    ⟨P.point i j, (mem_partitionCell P.cell i _).mpr (P.cell_point i j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    have he : P.equiv ⟨i, j⟩ = P.equiv ⟨i, k⟩ := congrArg Subtype.val h
    exact sigma_mk_injective (β := fun i : P.Label => Fin (P.length i)) (P.equiv.injective he)
  · intro n
    have hi : P.cell n.val = i := (mem_partitionCell P.cell i n.val).mp n.property
    rcases hx : P.equiv.symm n.val with ⟨k, j⟩
    have hki : k = i := by simpa only [cell, hx] using hi
    subst k
    refine ⟨j, Subtype.ext ?_⟩
    have he := congrArg P.equiv hx
    simpa only [f, point, Equiv.apply_symm_apply] using he.symm

theorem card_cell (i : P.Label) : (partitionCell P.cell i).card = P.length i := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (P.pointEquiv i)).symm

theorem expect_cell (i : P.Label) (f : ℕ → ℝ) :
    (𝔼 n ∈ partitionCell P.cell i, f n.val) =
      𝔼 j : Fin (P.length i), f (P.start i + P.step i * j.val) := by
  classical
  have he := Fintype.expect_equiv (P.pointEquiv i)
    (fun j => f (P.start i + P.step i * j.val)) (fun n => f n.val.val)
    (fun j => by simp [pointEquiv, point, P.equiv_val])
  have hcoe : (𝔼 n : ↥(partitionCell P.cell i), f n.val.val) =
      𝔼 n ∈ partitionCell P.cell i, f n.val := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
    rw [Finset.sum_coe_sort (partitionCell P.cell i) (fun n : Fin N => f n.val)]
  exact hcoe.symm.trans he.symm

def whole (N : ℕ) : FiniteProgressionPartition N where
  Label := Unit
  labelFintype := inferInstance
  start := fun _ => 0
  step := fun _ => 1
  length := fun _ => N
  step_pos := fun _ => by decide
  equiv := {
    toFun := fun x => x.2
    invFun := fun n => ⟨(), n⟩
    left_inv := fun ⟨i, j⟩ => by cases i; rfl
    right_inv := fun _ => rfl }
  equiv_val := fun _ _ => by simp

noncomputable def blocks (N q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    FiniteProgressionPartition N where
  Label := Fin q × Fin (N / q / H + 1)
  labelFintype := inferInstance
  start := progressionBlockStart
  step := fun _ => q
  length := fun i => truncatedProgressionLength N (progressionBlockStart i) q H
  step_pos := fun _ => hq
  equiv := (Equiv.sigmaCongrRight (fun i => (progressionBlockEquiv hq hH i).trans
    (Equiv.subtypeEquivRight (fun n => mem_partitionCell (progressionBlockLabel q H hq) i n)))).trans
    (Equiv.sigmaFiberEquiv (progressionBlockLabel q H hq))
  equiv_val := fun _ _ => rfl

end FiniteProgressionPartition
end Erdos3

end

section

namespace Erdos3

def mergedIntervalLength (N H k : ℕ) : ℕ :=
  if k + 1 = N / H then N - H * k else H

theorem mergedInterval_start_le {N H k : ℕ} (hk : k < N / H) : H * k ≤ N := by
  have hq : H * (N / H) ≤ N := by simpa only [mul_comm] using Nat.div_mul_le_self N H
  exact (Nat.mul_le_mul_left H hk.le).trans hq

theorem mergedInterval_length_bounds {N H k : ℕ} (hH : 0 < H) (hk : k < N / H) :
    H ≤ mergedIntervalLength N H k ∧ mergedIntervalLength N H k < 2 * H := by
  by_cases hlast : k + 1 = N / H
  · have hstart := mergedInterval_start_le hk
    have hcancel := Nat.sub_add_cancel hstart
    have hq : H * (N / H) ≤ N := by simpa only [mul_comm] using Nat.div_mul_le_self N H
    have hdiv := Nat.mod_add_div N H
    have hrem := Nat.mod_lt N hH
    rw [← hlast] at hq hdiv
    simp only [mergedIntervalLength, hlast, ite_true]
    constructor <;> nlinarith
  · simp only [mergedIntervalLength, hlast, ite_false]
    exact ⟨le_rfl, by omega⟩

theorem mergedInterval_point_lt {N H k j : ℕ} (hk : k < N / H)
    (hj : j < mergedIntervalLength N H k) : H * k + j < N := by
  by_cases hlast : k + 1 = N / H
  · have hstart := mergedInterval_start_le hk
    simp only [mergedIntervalLength, hlast, ite_true] at hj
    omega
  · have hjH : j < H := by simpa only [mergedIntervalLength, hlast, ite_false] using hj
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hk)
    have hq : H * (N / H) ≤ N := by simpa only [mul_comm] using Nat.div_mul_le_self N H
    nlinarith

theorem mergedInterval_index_unique {N H k l j t : ℕ}
    (hk : k < N / H) (hl : l < N / H)
    (hj : j < mergedIntervalLength N H k) (ht : t < mergedIntervalLength N H l)
    (heq : H * k + j = H * l + t) : k = l := by
  rcases lt_trichotomy k l with hkl | hkl | hlk
  · have hlast : k + 1 ≠ N / H := by omega
    have hjH : j < H := by simpa only [mergedIntervalLength, hlast, ite_false] using hj
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hkl)
    nlinarith
  · exact hkl
  · have hlast : l + 1 ≠ N / H := by omega
    have htH : t < H := by simpa only [mergedIntervalLength, hlast, ite_false] using ht
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hlk)
    nlinarith

theorem exists_mergedInterval_coordinate {N H y : ℕ} (hH : 0 < H) (hHN : H ≤ N) (hy : y < N) :
    ∃ k < N / H, ∃ j < mergedIntervalLength N H k, H * k + j = y := by
  have hq : 0 < N / H := Nat.div_pos hHN hH
  let k := min (y / H) (N / H - 1)
  have hkleft : k ≤ y / H := Nat.min_le_left _ _
  have hkright : k ≤ N / H - 1 := Nat.min_le_right _ _
  have hk : k < N / H := by omega
  have hdivy : H * (y / H) ≤ y := by simpa only [mul_comm] using Nat.div_mul_le_self y H
  have hstart : H * k ≤ y := (Nat.mul_le_mul_left H hkleft).trans hdivy
  have hj : y - H * k < mergedIntervalLength N H k := by
    by_cases hlast : k + 1 = N / H
    · simp only [mergedIntervalLength, hlast, ite_true]
      omega
    · have hkeq : k = y / H := by
        by_cases hle : y / H ≤ N / H - 1
        · exact min_eq_left hle
        · have heq : k = N / H - 1 := min_eq_right (le_of_not_ge hle)
          omega
      have hdiv := Nat.mod_add_div y H
      have hrem := Nat.mod_lt y hH
      rw [← hkeq] at hdiv
      simp only [mergedIntervalLength, hlast, ite_false]
      omega
  exact ⟨k, hk, y - H * k, hj, by omega⟩

end Erdos3

end

section

namespace Erdos3

theorem truncatedProgressionLength_le (N a q H : ℕ) :
    truncatedProgressionLength N a q H ≤ H := by
  unfold truncatedProgressionLength
  split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _

namespace FiniteProgressionPartition

variable {N : ℕ} (P : FiniteProgressionPartition N)

noncomputable def restrict (M : ℕ) (hMN : M ≤ N) : FiniteProgressionPartition M := by
  let len (i : P.Label) := truncatedProgressionLength M (P.start i) (P.step i) (P.length i)
  have hlen (i : P.Label) : len i ≤ P.length i := truncatedProgressionLength_le _ _ _ _
  let emb : (Σ i : P.Label, Fin (len i)) → Σ i : P.Label, Fin (P.length i) :=
    Sigma.map id (fun i j => ⟨j.val, j.isLt.trans_le (hlen i)⟩)
  have hemb : Function.Injective emb := by
    apply Function.injective_id.sigma_map
    intro i x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (P.length i) => z.val) h
  let f (x : Σ i : P.Label, Fin (len i)) : Fin M :=
    ⟨P.start x.1 + P.step x.1 * x.2.val,
      ((lt_truncatedProgressionLength_iff (P.step_pos x.1)).mp x.2.isLt).2⟩
  have hrel (x : Σ i : P.Label, Fin (len i)) : (P.equiv (emb x)).val = (f x).val :=
    P.equiv_val x.1 _
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply hemb
      apply P.equiv.injective
      apply Fin.ext
      rw [hrel, hrel, h]
    · intro n
      let y := P.equiv.symm ⟨n.val, n.isLt.trans_le hMN⟩
      have hy : P.start y.1 + P.step y.1 * y.2.val = n.val := by
        rw [← P.equiv_val]
        exact congrArg Fin.val (P.equiv.apply_symm_apply _)
      have hj : y.2.val < len y.1 :=
        (lt_truncatedProgressionLength_iff (P.step_pos y.1)).mpr ⟨y.2.isLt, by rw [hy]; exact n.isLt⟩
      exact ⟨⟨y.1, ⟨y.2.val, hj⟩⟩, Fin.ext hy⟩
  exact {
    Label := P.Label
    labelFintype := P.labelFintype
    start := P.start
    step := P.step
    length := len
    step_pos := P.step_pos
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => rfl }

theorem restrict_length_le (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).length i ≤ P.length i := truncatedProgressionLength_le _ _ _ _

@[simp] theorem restrict_start (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).start i = P.start i := rfl

@[simp] theorem restrict_step (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).step i = P.step i := rfl

@[simp] theorem restrict_card (M : ℕ) (hMN : M ≤ N) :
    Fintype.card (P.restrict M hMN).Label = Fintype.card P.Label := rfl

end FiniteProgressionPartition
end Erdos3

end

section

namespace Erdos3.FiniteProgressionPartition

noncomputable def mergedIntervals (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N) :
    FiniteProgressionPartition N := by
  let len : Fin (N / H) → ℕ := fun k => mergedIntervalLength N H k.val
  let f : (Σ k : Fin (N / H), Fin (len k)) → Fin N := fun x =>
    ⟨H * x.1.val + x.2.val, mergedInterval_point_lt x.1.isLt x.2.isLt⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, j⟩ ⟨l, t⟩ heq
      have he : H * k.val + j.val = H * l.val + t.val := congrArg Fin.val heq
      have hkl : k = l := Fin.ext (mergedInterval_index_unique k.isLt l.isLt j.isLt t.isLt he)
      cases hkl
      have hjt : j = t := Fin.ext (Nat.add_left_cancel he)
      cases hjt
      rfl
    · intro y
      obtain ⟨k, hk, j, hj, heq⟩ := exists_mergedInterval_coordinate hH hHN y.isLt
      exact ⟨⟨⟨k, hk⟩, ⟨j, hj⟩⟩, Fin.ext heq⟩
  exact {
    Label := Fin (N / H)
    labelFintype := inferInstance
    start := fun k => H * k.val
    step := fun _ => 1
    length := len
    step_pos := fun _ => Nat.zero_lt_one
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => by simp only [Equiv.ofBijective_apply, f, one_mul] }

theorem mergedIntervals_length_bounds (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N)
    (k : (mergedIntervals N H hH hHN).Label) :
    H ≤ (mergedIntervals N H hH hHN).length k ∧
      (mergedIntervals N H hH hHN).length k < 2 * H :=
  mergedInterval_length_bounds hH k.isLt

@[simp] theorem mergedIntervals_start (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N)
    (k : (mergedIntervals N H hH hHN).Label) :
    (mergedIntervals N H hH hHN).start k = H * k.val := rfl

@[simp] theorem mergedIntervals_step (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N)
    (k : (mergedIntervals N H hH hHN).Label) :
    (mergedIntervals N H hH hHN).step k = 1 := rfl

@[simp] theorem mergedIntervals_card (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N) :
    Fintype.card (mergedIntervals N H hH hHN).Label = N / H := Fintype.card_fin _

theorem cell_eq_iff_of_step_one {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (n : Fin N) (k : P.Label) :
    P.cell n = k ↔ P.start k ≤ n.val ∧ n.val < P.start k + P.length k := by
  constructor
  · intro hn
    subst k
    have heq := congrArg Fin.val (P.point_cell_offset n)
    rw [P.point_val, hstep, one_mul] at heq
    have hj := (P.offset n).isLt
    omega
  · rintro ⟨hlo, hhi⟩
    let j : Fin (P.length k) := ⟨n.val - P.start k, by omega⟩
    have heq : P.point k j = n := by
      apply Fin.ext
      rw [P.point_val, hstep, one_mul]
      dsimp only [j]
      omega
    rw [← heq, P.cell_point]

theorem end_le_of_step_one {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (k : P.Label) (hpos : 0 < P.length k) :
    P.start k + P.length k ≤ N := by
  have h := P.point_lt k (j := P.length k - 1) (by omega)
  rw [hstep, one_mul] at h
  omega

end Erdos3.FiniteProgressionPartition

end

section

namespace Erdos3.FiniteProgressionPartition

variable {N : ℕ} (P : FiniteProgressionPartition N)

noncomputable def bind (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    FiniteProgressionPartition N where
  Label := Σ i : P.Label, (Q i).Label
  labelFintype := inferInstance
  start := fun x => P.start x.1 + P.step x.1 * (Q x.1).start x.2
  step := fun x => P.step x.1 * (Q x.1).step x.2
  length := fun x => (Q x.1).length x.2
  step_pos := fun x => Nat.mul_pos (P.step_pos x.1) ((Q x.1).step_pos x.2)
  equiv := (Equiv.sigmaAssoc (fun i j => Fin ((Q i).length j))).trans
    ((Equiv.sigmaCongrRight (fun i => (Q i).equiv)).trans P.equiv)
  equiv_val := by
    intro x j
    change (P.equiv ⟨x.1, (Q x.1).equiv ⟨x.2, j⟩⟩).val = _
    rw [P.equiv_val, (Q x.1).equiv_val]
    ring

@[simp] theorem bind_start (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) :
    (P.bind Q).start ⟨i, j⟩ = P.start i + P.step i * (Q i).start j := rfl

@[simp] theorem bind_step (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) :
    (P.bind Q).step ⟨i, j⟩ = P.step i * (Q i).step j := rfl

@[simp] theorem bind_length (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) : (P.bind Q).length ⟨i, j⟩ = (Q i).length j := rfl

theorem bind_card (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    Fintype.card (P.bind Q).Label = ∑ i : P.Label, Fintype.card (Q i).Label := Fintype.card_sigma

theorem bind_card_mul_le (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (H B : ℕ) (hQ : ∀ i, Fintype.card (Q i).Label * H ≤ B) :
    Fintype.card (P.bind Q).Label * H ≤ Fintype.card P.Label * B := by
  classical
  rw [P.bind_card, Finset.sum_mul]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset P.Label)) => hQ i)

end Erdos3.FiniteProgressionPartition

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GowersWeightedDerivative
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def derivativeSupport (Q : Finset H) (h : H) : Finset H :=
  Q.filter (fun x ↦ x + h ∈ Q)

omit [Fintype H] in
theorem multiplicativeDerivative_restrictTo (Q : Finset H) (f : H → ℂ) (h : H) :
    multiplicativeDerivative (restrictTo Q f) h =
      restrictTo (derivativeSupport Q h) (multiplicativeDerivative f h) := by
  funext x
  by_cases hx : x ∈ Q <;> by_cases hxh : x + h ∈ Q <;>
    simp [multiplicativeDerivative, restrictTo, derivativeSupport, hx, hxh]

theorem groupCubeCount_succ (j : ℕ) (Q : Finset H) :
    groupCubeCount (j + 1) Q = ∑ h, groupCubeCount j (derivativeSupport Q h) := by
  have hd (h : H) : multiplicativeDerivative (restrictTo Q (fun _ ↦ 1)) h =
      restrictTo (derivativeSupport Q h) (fun _ ↦ 1) := by
    rw [multiplicativeDerivative_restrictTo]
    congr 1
    funext x
    simp [multiplicativeDerivative]
  have hm : (gowersMoment (j + 1) (restrictTo Q (fun _ ↦ 1))).re =
      𝔼 h, (gowersMoment j (restrictTo (derivativeSupport Q h) (fun _ ↦ 1))).re := by
    rw [gowersMoment, expect_re]
    simp only [hd]
  simp only [gowersMoment_indicator_re, Fintype.expect_eq_sum_div_card] at hm
  rw [← Finset.sum_div, div_div, ← pow_succ] at hm
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he := (div_left_inj' (pow_ne_zero (j + 2) hH)).mp hm
  exact_mod_cast he

theorem sum_cubeCount_weights (j : ℕ) {Q : Finset H} (hQ : Q.Nonempty) :
    (∑ h, (groupCubeCount j (derivativeSupport Q h) : ℝ) /
      groupCubeCount (j + 1) Q) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, ← groupCubeCount_succ]
  exact div_self (by exact_mod_cast (groupCubeCount_pos (j + 1) hQ).ne')

theorem restrictedGowersNorm_derivative_mul_count (j : ℕ) (Q : Finset H) (f : H → ℂ) :
    (groupCubeCount (j + 2) Q : ℝ) * restrictedGowersNorm (j + 2) Q f ^ (2 ^ (j + 2)) =
      ∑ h, (groupCubeCount (j + 1) (derivativeSupport Q h) : ℝ) *
        restrictedGowersNorm (j + 1) (derivativeSupport Q h)
          (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
  have hm : ((groupCubeCount (j + 2) Q : ℝ) / (Fintype.card H : ℝ) ^ (j + 3)) *
        restrictedGowersNorm (j + 2) Q f ^ (2 ^ (j + 2)) =
      𝔼 h, ((groupCubeCount (j + 1) (derivativeSupport Q h) : ℝ) /
        (Fintype.card H : ℝ) ^ (j + 2)) *
        restrictedGowersNorm (j + 1) (derivativeSupport Q h)
          (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
    rw [← gowersNorm_restrict_cubeCount, gowersNorm_derivative]
    simp only [multiplicativeDerivative_restrictTo, gowersNorm_restrict_cubeCount]
  rw [Fintype.expect_eq_sum_div_card] at hm
  simp only [div_mul_eq_mul_div] at hm
  rw [← Finset.sum_div, div_div, ← pow_succ] at hm
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (div_left_inj' (pow_ne_zero (j + 3) hH)).mp hm

theorem restrictedGowersNorm_derivative (j : ℕ) {Q : Finset H} (hQ : Q.Nonempty)
    (f : H → ℂ) :
    restrictedGowersNorm (j + 2) Q f ^ (2 ^ (j + 2)) =
      ∑ h, ((groupCubeCount (j + 1) (derivativeSupport Q h) : ℝ) /
        groupCubeCount (j + 2) Q) *
        restrictedGowersNorm (j + 1) (derivativeSupport Q h)
          (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
  have hC : (groupCubeCount (j + 2) Q : ℝ) ≠ 0 := by
    exact_mod_cast (groupCubeCount_pos (j + 2) hQ).ne'
  calc
    _ = ((groupCubeCount (j + 2) Q : ℝ) *
        restrictedGowersNorm (j + 2) Q f ^ (2 ^ (j + 2))) /
        groupCubeCount (j + 2) Q := by field_simp
    _ = _ := by
      rw [restrictedGowersNorm_derivative_mul_count, Finset.sum_div]
      simp only [div_mul_eq_mul_div]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CutoffImageTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem cutoff_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hbound : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1) : Integrable w μ := by
  apply (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable
  filter_upwards [] with a
  rw [Real.norm_of_nonneg (hbound a).1]
  exact (hbound a).2

theorem cutoffMeasure_mass_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → ℝ) (hw : Measurable w)
    (hbound : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1) : (realDensityMeasure μ w).real Set.univ ≤ 1 := by
  have hi := cutoff_integrable μ w hw hbound
  rw [realDensityMeasure_real_univ μ w hi (fun a => (hbound a).1)]
  have h := integral_mono hi (integrable_const (1 : ℝ)) (fun a => (hbound a).2)
  simpa using h

theorem mappedTest_cutoff_error {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω → ℝ) (hw : Measurable w)
    (hbound : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1)
    (U : Ω → X) (hU : Measurable U) (φ : X → ℝ) (hφ : Measurable φ)
    (hφbound : ∀ x, ‖φ x‖ ≤ 1) :
    |mappedTest μ U φ - mappedTest (realDensityMeasure μ w) U φ| ≤ ∫ a, 1 - w a ∂μ := by
  have hwi := cutoff_integrable μ w hw hbound
  have hgi := mappedTest_integrable μ U hU φ hφ hφbound
  have hwgi : Integrable (fun a => w a * φ (U a)) μ :=
    hwi.mul_bdd (hφ.comp hU).aestronglyMeasurable (Filter.Eventually.of_forall (fun a => hφbound _))
  change |(∫ a, φ (U a) ∂μ) - ∫ a, φ (U a) ∂realDensityMeasure μ w| ≤ _
  rw [realDensityMeasure_integral μ w hw (fun a => (hbound a).1), ← integral_sub hgi hwgi]
  have hrem : Integrable (fun a => 1 - w a) μ := (integrable_const (1 : ℝ)).sub hwi
  have hp (a : Ω) : ‖φ (U a) - w a * φ (U a)‖ ≤ 1 - w a := by
    rw [show φ (U a) - w a * φ (U a) = (1 - w a) * φ (U a) by ring, norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hbound a).2)]
    exact (mul_le_mul_of_nonneg_left (hφbound _) (sub_nonneg.mpr (hbound a).2)).trans_eq (mul_one _)
  have h := norm_integral_le_of_norm_le hrem (Filter.Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def earlierSlot {d : ℕ} (i : Fin d) (j : Fin i.val) : Fin d :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

def patchVariableWeight {σ : Type*} {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    σ ⊕ Fin i.val → ℕ := Sum.elim (fun _ => 1) (fun j => w (earlierSlot i j))

structure PolynomialSlots (σ : Type*) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (patchVariableWeight w i) (w i)

namespace PolynomialSlots

variable {σ : Type*} {d D E : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : PolynomialSlots σ d w) (t : σ → ℝ) : TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) (by simpa only [Fin.lt_def, earlierSlot] using j.isLt)

noncomputable def prefixSubstitution (I : Fin D → MvPolynomial σ ℝ) (i : Fin E) :
    σ ⊕ Fin (D + i.val) → MvPolynomial (σ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a))
    (Fin.addCases (fun j => aeval (fun a => X (Sum.inl a)) (I j))
      (fun j => X (Sum.inr j)))

theorem prefixSubstitution_degree {w : Fin (D + E) → ℕ}
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (i : Fin E) (v : σ ⊕ Fin (D + i.val)) :
    prefixSubstitution I i v ∈
      weightedSupportLE (patchVariableWeight (fun j => w (j.natAdd D)) i)
        (patchVariableWeight w (i.natAdd D) v) := by
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_left]
      apply weightedSupportLE_aeval (fun _ : σ => 1)
        (patchVariableWeight (fun j => w (j.natAdd D)) i)
        (fun a => (X (Sum.inl a) : MvPolynomial (σ ⊕ Fin i.val) ℝ))
      · intro a
        exact weightedSupportLE_X _ (Sum.inl a)
      · exact hI k
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_right]
      exact weightedSupportLE_X (R := ℝ)
        (patchVariableWeight (fun j => w (j.natAdd D)) i) (Sum.inr k)

noncomputable def freezePrefix {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E))) :
    PolynomialSlots σ E (fun j => w (j.natAdd D)) where
  center i := aeval (prefixSubstitution I i) (A.center (i.natAdd D))
  degree i := weightedSupportLE_aeval _ _ _ (prefixSubstitution_degree I hI i)
    (A.degree (i.natAdd D))

theorem freezePrefix_center_eval {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (t : σ → ℝ) (x : Fin E → ℝ) (i : Fin E) :
    ((A.freezePrefix I hI).slots t).center x i =
      (A.slots t).center (Fin.append (fun j => aeval t (I j)) x) (i.natAdd D) := by
  simp only [slots, freezePrefix, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : σ ⊕ Fin (D + i.val) → ℝ => aeval f (A.center (i.natAdd D)))
  funext v
  cases v with
  | inl a => simp [prefixSubstitution]
  | inr j =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_left]
      change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (aeval (fun a => (X (Sum.inl a) : MvPolynomial (σ ⊕ Fin i.val) ℝ)) (I k)) =
        Fin.append (fun j => aeval t (I j)) x (k.castAdd E)
      rw [MvPolynomial.comp_aeval_apply, Fin.append_left]
      simp only [aeval_X, Sum.elim_inl]
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_right]
      change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (X (Sum.inr k) : MvPolynomial (σ ⊕ Fin i.val) ℝ) =
        Fin.append (fun j => aeval t (I j)) x ((earlierSlot i k).natAdd D)
      simp only [aeval_X, Sum.elim_inr, Fin.append_right]

end PolynomialSlots

structure PolynomialPatch (σ : Type*) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : PolynomialSlots σ d weight
  kernel : PatchKernel d

namespace PolynomialPatch

variable {σ : Type*} {s d D E : ℕ}

noncomputable def value (A : PolynomialPatch σ s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

theorem value_mem_Icc (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t ∈ Set.Icc (0 : ℝ) 1 := (A.form.slots t).patchValue_mem_Icc A.kernel

noncomputable def freezePrefix (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) : PolynomialPatch σ s E where
  weight i := A.weight (i.natAdd D)
  weight_pos i := A.weight_pos _
  weight_le i := A.weight_le _
  weight_mono i j hij := A.weight_mono (by simpa only [Fin.le_def, Fin.val_natAdd,
    Nat.add_le_add_iff_left] using hij)
  form := A.form.freezePrefix I hI
  kernel := A.kernel.freeze z

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def ofCoordinates (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) : PolynomialSlots σ d w where
  center i := aeval (fun a => X (Sum.inl a)) (P i)
  degree i := weightedSupportLE_aeval (fun _ : σ => 1) (patchVariableWeight w i)
    (fun a => X (Sum.inl a)) (fun a => weightedSupportLE_X _ (Sum.inl a)) (hP i)

theorem ofCoordinates_center (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (t : σ → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    ((ofCoordinates P hP).slots t).center x i = aeval t (P i) := by
  simp only [slots, ofCoordinates, MvPolynomial.comp_aeval_apply, aeval_X, Sum.elim_inl]

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

noncomputable def ofCoordinates (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) (Φ : PatchKernel d) :
    PolynomialPatch σ s d where
  weight := w
  weight_pos := hw
  weight_le := hws
  weight_mono := hmono
  form := PolynomialSlots.ofCoordinates P hP
  kernel := Φ

theorem ofCoordinates_residual (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) (Φ : PatchKernel d)
    (t : σ → ℝ) (b : Fin d → ℤ) :
    ((ofCoordinates w hw hws hmono P hP Φ).form.slots t).residual b =
      fun i => (b i : ℝ) - aeval t (P i) := by
  funext i
  change (b i : ℝ) - ((PolynomialSlots.ofCoordinates P hP).slots t).center _ i = _
  rw [PolynomialSlots.ofCoordinates_center]

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

theorem slots_freezePrefix {σ : Type*} {D E : ℕ} {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (t : σ → ℝ) :
    (A.freezePrefix I hI).slots t = (A.slots t).dropPrefix (fun j => aeval t (I j)) := by
  apply TriangularSlots.ext
  intro x i
  exact A.freezePrefix_center_eval I hI t x i

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s D E : ℕ}

theorem value_rank_zero (A : PolynomialPatch σ s 0) (t : σ → ℝ) :
    A.value t = A.kernel.value 0 := by
  have h := (A.form.slots t).patchValue_eq_at_residual A.kernel
    (b := 0) (fun i => Fin.elim0 i)
  have hr : (A.form.slots t).residual 0 = 0 := Subsingleton.elim _ _
  simpa only [value, hr] using h

theorem freezePrefix_value (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) (t : σ → ℝ) :
    (A.freezePrefix I (by exact hI) z).value t =
      ((A.form.slots t).dropPrefix (fun j => aeval t (I j))).patchValue (A.kernel.freeze z) := by
  change ((A.form.freezePrefix I hI).slots t).patchValue _ = _
  rw [PolynomialSlots.slots_freezePrefix]
  rfl

theorem freezePrefix_error (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) (t : σ → ℝ) (b : Fin D → ℤ) {ε : ℝ}
    (hint : ∀ j, aeval t (I j) = (b j : ℝ))
    (hz : ∀ i, |z i| ≤ 1 / 4) (hε : ε < 1 / 12)
    (hclose : dist ((A.form.slots t).takePrefix.residual b) z ≤ ε) :
    dist (A.value t) ((A.freezePrefix I hI z).value t) ≤ A.kernel.lip * ε := by
  have h := (A.form.slots t).takePrefix.patchValue_freeze_prefix
    (A.form.slots t).dropPrefix A.kernel b z hz hε hclose
  rw [TriangularSlots.append_take_drop] at h
  rw [freezePrefix_value, show (fun j => aeval t (I j)) = (fun j => (b j : ℝ)) from funext hint]
  exact h

end PolynomialPatch

noncomputable def shiftedParameterPolynomials {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ : σ → ℝ) (b₀ : Fin D → ℤ) :
    Fin D → MvPolynomial σ ℝ := fun i => C (b₀ i : ℝ) + I i - C (aeval t₀ (I i))

theorem shiftedParameterPolynomials_degree {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ : σ → ℝ) (b₀ : Fin D → ℤ)
    (w : Fin D → ℕ)
    (hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) :
    ∀ i, shiftedParameterPolynomials I t₀ b₀ i ∈ weightedSupportLE (fun _ : σ => 1) (w i) := by
  intro i
  exact (weightedSupportLE _ _).sub_mem
    ((weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _) (hI i))
    (weightedSupportLE_C _ _ _)

theorem shiftedParameterPolynomials_eval {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ t : σ → ℝ) (b₀ : Fin D → ℤ) :
    ∀ i, aeval t (shiftedParameterPolynomials I t₀ b₀ i) =
      (b₀ i : ℝ) + aeval t (I i) - aeval t₀ (I i) := by
  intro i
  simp only [shiftedParameterPolynomials, map_add, map_sub, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

namespace PolynomialPatch

theorem exists_freeze_affine_layer {σ : Type*} {s D E : ℕ}
    (A : PolynomialPatch σ s (D + E))
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (U : Set (σ → ℝ)) (P : (σ → ℝ) → Fin D → ℝ)
    (I : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (hint : ∀ t ∈ U, ∀ j, aeval t (I j) = (v t j : ℝ))
    (hhead : ∀ t ∈ U, (A.form.slots t).takePrefix = TriangularSlots.affineBlock M hM (P t))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(1 - M).mulVec
      ((P t - fun j => aeval t (I j)) - (P t₀ - fun j => aeval t₀ (I j)))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ε := by
  let b₀ := slotPrefix bref
  let z := (A.form.slots t₀).takePrefix.residual b₀
  let J := shiftedParameterPolynomials I t₀ b₀
  have hJ : ∀ j, J j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)) :=
    shiftedParameterPolynomials_degree I t₀ b₀ _ hI
  refine ⟨A.freezePrefix J hJ z, rfl, (fun _ => rfl), ?_⟩
  have hz : ∀ i, |z i| ≤ 1 / 4 := by
    intro i
    have h := A.kernel.support _ href (i.castAdd E)
    simpa only [z, b₀, TriangularSlots.takePrefix_residual, slotPrefix] using h
  intro t ht
  have hJvalue : ∀ j, aeval t (J j) = (shiftedIntegerBlock v t₀ b₀ t j : ℝ) := by
    intro j
    simp only [J, shiftedParameterPolynomials_eval, hint t ht, hint t₀ ht₀,
      shiftedIntegerBlock, Pi.add_apply, Pi.sub_apply, Int.cast_sub, Int.cast_add]
  apply A.freezePrefix_error J hJ z t (shiftedIntegerBlock v t₀ b₀ t) hJvalue hz hε
  change dist ((A.form.slots t).takePrefix.residual (shiftedIntegerBlock v t₀ b₀ t))
    ((A.form.slots t₀).takePrefix.residual b₀) ≤ ε
  rw [hhead t ht, hhead t₀ ht₀, affine_residual_shift_dist]
  simpa only [hint t ht, hint t₀ ht₀] using hosc t ht

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ τ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def parameterSubstitution (f : σ → MvPolynomial τ ℝ) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => aeval (fun b => X (Sum.inl b)) (f a)) (fun j => X (Sum.inr j))

theorem parameterSubstitution_degree (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin d)
    (v : σ ⊕ Fin i.val) :
    parameterSubstitution f i v ∈
      weightedSupportLE (patchVariableWeight (σ := τ) w i)
        (patchVariableWeight (σ := σ) w i v) := by
  cases v with
  | inl a =>
    apply weightedSupportLE_aeval (fun _ : τ => 1) (patchVariableWeight w i)
    · intro b
      exact weightedSupportLE_X _ (Sum.inl b)
    · exact hf a
  | inr j => exact weightedSupportLE_X _ (Sum.inr j)

noncomputable def reparam (A : PolynomialSlots σ d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) : PolynomialSlots τ d w where
  center i := aeval (parameterSubstitution f i) (A.center i)
  degree i := weightedSupportLE_aeval _ _ _ (parameterSubstitution_degree f hf i) (A.degree i)

theorem reparam_slots (A : PolynomialSlots σ d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (A.reparam f hf).slots t = A.slots (fun a => aeval t (f a)) := by
  apply TriangularSlots.ext
  intro x i
  simp only [slots, reparam, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext v
  cases v with
  | inl a =>
    simp only [parameterSubstitution, Sum.elim_inl, MvPolynomial.comp_aeval_apply, aeval_X]
  | inr j => simp [parameterSubstitution]

end PolynomialSlots

namespace PolynomialPatch

variable {σ τ : Type*} {s d : ℕ}

noncomputable def reparam (A : PolynomialPatch σ s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) : PolynomialPatch τ s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.form.reparam f hf
  kernel := A.kernel

theorem reparam_value (A : PolynomialPatch σ s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (A.reparam f hf).value t = A.value (fun a => aeval t (f a)) := by
  change ((A.form.reparam f hf).slots t).patchValue A.kernel = _
  rw [PolynomialSlots.reparam_slots]
  rfl

noncomputable def affineLineParameters (a q : σ → ℝ) : σ → MvPolynomial Unit ℝ :=
  fun i => C (a i) + q i • X ()

theorem affineLineParameters_degree (a q : σ → ℝ) (i : σ) :
    affineLineParameters a q i ∈ weightedSupportLE (fun _ : Unit => 1) 1 :=
  (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    ((weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ ()))

noncomputable def onAffineLine (A : PolynomialPatch σ s d) (a q : σ → ℝ) :
    PolynomialPatch Unit s d := A.reparam (affineLineParameters a q) (affineLineParameters_degree a q)

theorem onAffineLine_value (A : PolynomialPatch σ s d) (a q : σ → ℝ) (n : ℝ) :
    (A.onAffineLine a q).value (fun _ => n) = A.value (fun i => a i + q i * n) := by
  rw [onAffineLine, reparam_value]
  congr 1
  funext i
  simp [affineLineParameters]

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open MvPolynomial

variable {X : Type*} {s d : ℕ}

noncomputable def shiftedKernel (A : PolynomialPatch X s d)
    (v : Fin d → ℝ) (Φ : PatchKernel d) : PolynomialPatch X s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := {
    center := fun i => A.form.center i + C (v i)
    degree := fun i => (weightedSupportLE _ _).add_mem (A.form.degree i)
      (weightedSupportLE_C _ _ _) }
  kernel := Φ

theorem shiftedKernel_residual (A : PolynomialPatch X s d)
    (v : Fin d → ℝ) (Φ : PatchKernel d) (t : X → ℝ) (b : Fin d → ℤ) :
    ((A.shiftedKernel v Φ).form.slots t).residual b = (A.form.slots t).residual b - v := by
  funext i
  simp only [shiftedKernel, TriangularSlots.residual, PolynomialSlots.slots,
    map_add, aeval_C, Pi.sub_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem shiftedKernel_value (A : PolynomialPatch X s d)
    (v : Fin d → ℝ) (Φ : PatchKernel d) (t : X → ℝ) :
    (A.shiftedKernel v Φ).value t =
      ∑' b, Φ.value ((A.form.slots t).residual b - v) := by
  simp only [value, TriangularSlots.patchValue, shiftedKernel_residual]
  rfl

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d n D E : ℕ}

noncomputable def placementSubstitution (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin k.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a)) (fun j =>
    if h : (f (earlierSlot i j)).val < k.val then X (Sum.inr ⟨_, h⟩) else 0)

theorem placementSubstitution_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (f : Fin d → Fin n) (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d)
    (a : σ ⊕ Fin i.val) :
    placementSubstitution f k i a ∈
      weightedSupportLE (patchVariableWeight v k) (patchVariableWeight w i a) := by
  cases a with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    simp only [placementSubstitution, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (patchVariableWeight (σ := σ) v k)
        (Sum.inr (⟨(f (earlierSlot i j)).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (v (f (earlierSlot i j))) at hX
      rw [hweight] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem

noncomputable def placeCenter {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (placementSubstitution f k i) (A.center i)

theorem placeCenter_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (A : PolynomialSlots σ d w) (f : Fin d → Fin n)
    (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d) :
    A.placeCenter f k i ∈ weightedSupportLE (patchVariableWeight v k) (w i) :=
  weightedSupportLE_aeval _ _ _ (placementSubstitution_degree f hweight k i) (A.degree i)

theorem placeCenter_eval {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (hf : StrictMono f) (i : Fin d) (t : σ → ℝ) (x : Fin n → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (f i) j))) (A.placeCenter f (f i) i) =
      (A.slots t).center (fun j => x (f j)) i := by
  simp only [placeCenter, MvPolynomial.comp_aeval_apply, slots]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a => simp [placementSubstitution]
  | inr j =>
    have h : (f (earlierSlot i j)).val < (f i).val :=
      hf (show earlierSlot i j < i from j.isLt)
    simp only [placementSubstitution, Sum.elim_inr, dite_eq_left h, aeval_X]
    rfl

noncomputable def interleave {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E) :
    PolynomialSlots σ (D + E) (I.fill w v) where
  center k := Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k)
  degree k := by
    change Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k) ∈
      weightedSupportLE (patchVariableWeight (I.fill w v) k) (Fin.append w v (I.perm k))
    generalize I.perm k = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simpa only [Fin.addCases_left, Fin.append_left] using
        A.placeCenter_degree I.left (fun j => I.fill_left w v j) k i
    · simpa only [Fin.addCases_right, Fin.append_right] using
        B.placeCenter_degree I.right (fun j => I.fill_right w v j) k i

@[simp] theorem interleave_center_left {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
    (i : Fin D) : (A.interleave B I).center (I.left i) = A.placeCenter I.left (I.left i) i := by
  simp [interleave, SlotInterleaving.left]

@[simp] theorem interleave_center_right {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
    (i : Fin E) : (A.interleave B I).center (I.right i) = B.placeCenter I.right (I.right i) i := by
  simp [interleave, SlotInterleaving.right]

theorem interleave_slots {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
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

end PolynomialSlots

end Erdos3

end

section

namespace Erdos3

namespace PolynomialPatch

variable {σ : Type*} {s D E : ℕ}

def constant (σ : Type*) (s : ℕ) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    PolynomialPatch σ s 0 where
  weight := Fin.elim0
  weight_pos := fun i => Fin.elim0 i
  weight_le := fun i => Fin.elim0 i
  weight_mono i := Fin.elim0 i
  form := { center := fun i => Fin.elim0 i, degree := fun i => Fin.elim0 i }
  kernel := {
    value := fun _ => c
    nonneg := fun _ => hc.1
    le_one := fun _ => hc.2
    support := fun _ _ i => Fin.elim0 i
    lip := 0
    lipschitz := LipschitzWith.const c }

@[simp] theorem constant_value (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (t : σ → ℝ) :
    (constant σ s c hc).value t = c := by
  exact ((constant σ s c hc).form.slots t).patchValue_eq_at_residual (constant σ s c hc).kernel
    (b := 0) (fun i => Fin.elim0 i)

@[simp] theorem constant_lip (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (constant σ s c hc).kernel.lip = 0 := rfl

noncomputable def product (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E) :
    PolynomialPatch σ s (D + E) :=
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  { weight := I.fill A.weight B.weight
    weight_pos := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_pos i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_pos i)
    weight_le := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_le i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_le i)
    weight_mono := SlotInterleaving.sorted_weight_mono _ _ _ _
    form := A.form.interleave B.form I
    kernel := A.kernel.product B.kernel I }

@[simp] theorem product_lip (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E) :
    (A.product B).kernel.lip = A.kernel.lip + B.kernel.lip := rfl

@[simp] theorem product_value (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E)
    (t : σ → ℝ) : (A.product B).value t = A.value t * B.value t := by
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  change ((A.form.interleave B.form I).slots t).patchValue (A.kernel.product B.kernel I) = _
  rw [PolynomialSlots.interleave_slots, TriangularSlots.interleave_patchValue]
  rfl

theorem exists_finset_product {ι : Type*} (T : Finset ι) (d : ι → ℕ)
    (A : ∀ i, PolynomialPatch σ s (d i)) :
    ∃ P : PolynomialPatch σ s (∑ i ∈ T, d i),
      (∀ t, P.value t = ∏ i ∈ T, (A i).value t) ∧
      P.kernel.lip = ∑ i ∈ T, (A i).kernel.lip := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨constant σ s 1 ⟨zero_le_one, le_rfl⟩,
      fun t => constant_value 1 ⟨zero_le_one, le_rfl⟩ t, rfl⟩
  | @insert i T hi ih =>
    obtain ⟨P, hP, hPlip⟩ := ih
    rw [Finset.sum_insert hi]
    refine ⟨(A i).product P, ?_, ?_⟩
    · intro t
      rw [product_value, hP, Finset.prod_insert hi]
    · rw [product_lip, hPlip, Finset.sum_insert hi]

theorem exists_fin_product {n d : ℕ} (A : Fin n → PolynomialPatch σ s d) :
    ∃ P : PolynomialPatch σ s (n * d),
      (∀ t, P.value t = ∏ i, (A i).value t) ∧ P.kernel.lip = ∑ i, (A i).kernel.lip := by
  have h := exists_finset_product Finset.univ (fun _ : Fin n => d) A
  have hsum : (∑ _i : Fin n, d) = n * d := by simp
  rw [hsum] at h
  exact h

theorem exists_background_product {d₀ n d : ℕ} (B : PolynomialPatch σ s d₀)
    (A : Fin n → PolynomialPatch σ s d) :
    ∃ P : PolynomialPatch σ s (d₀ + n * d),
      (∀ t, P.value t = B.value t * ∏ i, (A i).value t) ∧
      P.kernel.lip = B.kernel.lip + ∑ i, (A i).kernel.lip := by
  obtain ⟨P, hP, hPlip⟩ := exists_fin_product A
  exact ⟨B.product P, fun t => by rw [product_value, hP], by rw [product_lip, hPlip]⟩

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3
namespace PolynomialPatch

open MvPolynomial

variable {σ τ : Type*} {s : ℕ}

theorem exists_reparam_product {ι : Type*} (T : Finset ι) (d : ι → ℕ)
    (ρ : ι → Type*) (A : ∀ i, PolynomialPatch (ρ i) s (d i))
    (f : ∀ i, ρ i → MvPolynomial τ ℝ)
    (hf : ∀ i a, f i a ∈ weightedSupportLE (fun _ : τ => 1) 1) :
    ∃ P : PolynomialPatch τ s (∑ i ∈ T, d i),
      (∀ t, P.value t = ∏ i ∈ T, (A i).value (fun a => aeval t (f i a))) ∧
      P.kernel.lip = ∑ i ∈ T, (A i).kernel.lip := by
  obtain ⟨P, hP, hPlip⟩ := exists_finset_product T d (fun i => (A i).reparam (f i) (hf i))
  exact ⟨P, fun t => by simpa only [reparam_value] using hP t, hPlip⟩

theorem product_lip_exp_le {D E : ℕ} (A : PolynomialPatch σ s D)
    (B : PolynomialPatch σ s E) {U V : ℝ}
    (hA : (A.kernel.lip : ℝ) + 1 ≤ Real.exp U)
    (hB : (B.kernel.lip : ℝ) + 1 ≤ Real.exp V) :
    ((A.product B).kernel.lip : ℝ) + 1 ≤ Real.exp (U + V) := by
  rw [product_lip, NNReal.coe_add, Real.exp_add]
  calc
    (A.kernel.lip : ℝ) + B.kernel.lip + 1 ≤
        (A.kernel.lip + 1) * (B.kernel.lip + 1) := by
      nlinarith [mul_nonneg A.kernel.lip.coe_nonneg B.kernel.lip.coe_nonneg]
    _ ≤ Real.exp U * Real.exp V :=
      mul_le_mul hA hB (by positivity) (Real.exp_pos _).le

theorem exists_fin_product_budget {n d : ℕ} (A : Fin n → PolynomialPatch σ s d)
    {U : ℝ} (hU : 0 ≤ U) (hA : ∀ i, ((A i).kernel.lip : ℝ) + 1 ≤ Real.exp U) :
    ∃ P : PolynomialPatch σ s (n * d),
      (∀ t, P.value t = ∏ i, (A i).value t) ∧
      P.kernel.lip = ∑ i, (A i).kernel.lip ∧
      (P.kernel.lip : ℝ) + 1 ≤ Real.exp (U + Real.log ((n : ℝ) + 1)) := by
  obtain ⟨P, hP, hPlip⟩ := exists_fin_product A
  refine ⟨P, hP, hPlip, ?_⟩
  have hsum : (∑ i, ((A i).kernel.lip : ℝ)) ≤ (n : ℝ) * Real.exp U := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin n => ((A i).kernel.lip : ℝ))
      (g := fun _ => Real.exp U) (fun i _ => (le_add_of_nonneg_right zero_le_one).trans (hA i))
    simpa using h
  have hlip : (P.kernel.lip : ℝ) = ∑ i, ((A i).kernel.lip : ℝ) := by
    rw [hPlip, NNReal.coe_sum]
  rw [hlip, Real.exp_add, Real.exp_log (by positivity : 0 < (n : ℝ) + 1)]
  have hunit : 1 ≤ Real.exp U := Real.one_le_exp_iff.mpr hU
  nlinarith

theorem exists_background_product_budget {d₀ n d : ℕ} (B : PolynomialPatch σ s d₀)
    (A : Fin n → PolynomialPatch σ s d) {U : ℝ}
    (hB : (B.kernel.lip : ℝ) + 1 ≤ Real.exp U)
    (hA : ∀ i, ((A i).kernel.lip : ℝ) + 1 ≤ Real.exp U) :
    ∃ P : PolynomialPatch σ s (d₀ + n * d),
      (∀ t, P.value t = B.value t * ∏ i, (A i).value t) ∧
      P.kernel.lip = B.kernel.lip + ∑ i, (A i).kernel.lip ∧
      (P.kernel.lip : ℝ) + 1 ≤ Real.exp (U + Real.log ((n : ℝ) + 1)) := by
  obtain ⟨P, hP, hPlip⟩ := exists_background_product B A
  refine ⟨P, hP, hPlip, ?_⟩
  have hsum : (∑ i, ((A i).kernel.lip : ℝ)) ≤ (n : ℝ) * Real.exp U := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin n => ((A i).kernel.lip : ℝ))
      (g := fun _ => Real.exp U) (fun i _ => (le_add_of_nonneg_right zero_le_one).trans (hA i))
    simpa using h
  rw [hPlip, NNReal.coe_add, NNReal.coe_sum, Real.exp_add,
    Real.exp_log (by positivity : 0 < (n : ℝ) + 1)]
  nlinarith

end PolynomialPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealKernelJetInverse
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def realJetMatrix {α K O J : Type*} [DecidableEq α]
    (basis : J → MvPolynomial K ℝ) (vertices : Finset α → K → ℝ)
    (rows : O → Finset α) : Matrix O J ℝ :=
  fun o j => booleanCoefficient (fun t => MvPolynomial.eval (vertices t) (basis j)) (rows o)

theorem realJetMatrix_apply_coefficients {α K O J : Type*} [DecidableEq α] [Fintype J]
    (basis : J → MvPolynomial K ℝ) (vertices : Finset α → K → ℝ)
    (rows : O → Finset α) (c : J → ℝ) (o : O) :
    (realJetMatrix basis vertices rows *ᵥ c) o =
      booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
        (∑ j, MvPolynomial.C (c j) * basis j)) (rows o) := by
  simp only [map_sum, map_mul, MvPolynomial.eval_C,
    booleanCoefficient_sum, booleanCoefficient_const_mul]
  change (∑ j, realJetMatrix basis vertices rows o j * c j) = _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def boundedDegreeRealJetMatrix {α K O : Type*} [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (h : ℕ)
    (rows : O → Finset α) : Matrix O (BoundedIntegerExponent K h) ℝ :=
  realJetMatrix (fun e => MvPolynomial.monomial e.val 1)
    (realAffineCube root difference) rows

theorem boundedDegreeRealJetMatrix_interpolation {α K O : Type*}
    [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℝ) (difference : α → K → ℝ) (h : ℕ) (rows : O → Finset α)
    (p : O → MvPolynomial K ℝ) (hp : ∀ o, (p o).totalDegree ≤ h)
    (hjet : ∀ i j, booleanCoefficient
      (fun t => MvPolynomial.eval (realAffineCube root difference t) (p j)) (rows i) =
        if i = j then 1 else 0) :
    boundedDegreeRealJetMatrix root difference h rows *
      Matrix.of (fun (e : BoundedIntegerExponent K h) j => (p j).coeff e.val) = 1 := by
  ext i j
  change (realJetMatrix _ _ rows *ᵥ
    (fun e : BoundedIntegerExponent K h => (p j).coeff e.val)) i = _
  rw [realJetMatrix_apply_coefficients, boundedRealPolynomial_expansion (p j) h (hp j)]
  exact hjet i j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def realDifferencePivot {α K : Type*} (difference : α → K → ℝ)
    (selection : α → K) : Matrix α α ℝ := fun i j => difference i (selection j)

theorem realDifferencePivot_inverse_dual {α K : Type*} [Fintype α] [DecidableEq α]
    (difference : α → K → ℝ) (selection : α → K)
    (hd : (realDifferencePivot difference selection).det ≠ 0) (r s : α) :
    (∑ j, (realDifferencePivot difference selection)⁻¹ j r * difference s (selection j)) =
      if r = s then 1 else 0 := by
  have hm := Matrix.mul_nonsing_inv (realDifferencePivot difference selection)
    (isUnit_iff_ne_zero.mpr hd)
  have he := congrFun (congrFun hm s) r
  simpa only [Matrix.mul_apply, realDifferencePivot, Matrix.one_apply, mul_comm, eq_comm] using he

noncomputable def realKernelInterpolant {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (s : Finset α) : MvPolynomial K ℝ :=
  realBooleanInterpolant (fun r => realAffineDualPolynomial root selection
    (fun j => (realDifferencePivot difference selection)⁻¹ j r)) s

theorem realKernelInterpolant_degree {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K) (s : Finset α) :
    (realKernelInterpolant root difference selection s).totalDegree ≤ s.card :=
  realBooleanInterpolant_degree _ _ (fun _ _ => realAffineDualPolynomial_degree _ _ _)

theorem realKernelInterpolant_jet {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hd : (realDifferencePivot difference selection).det ≠ 0) (s row : Finset α) :
    booleanCoefficient (fun t => MvPolynomial.eval (realAffineCube root difference t)
      (realKernelInterpolant root difference selection s)) row =
        if row = s then 1 else 0 := by
  apply realBooleanInterpolant_jet
  exact realAffineDualPolynomial_boolean root difference selection _
    (realDifferencePivot_inverse_dual difference selection hd)

theorem realKernelInterpolant_mass {α K : Type*} [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hroot : ∀ j, |root (selection j)| ≤ 1)
    (hentry : ∀ i j, |difference i (selection j)| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hd : κ ≤ |(realDifferencePivot difference selection).det|)
    {h : ℕ} (s : Finset α) (hs : s.card ≤ h) :
    realPolynomialMass (realKernelInterpolant root difference selection s) ≤
      (1 + (Fintype.card α : ℝ) * (2 * ((Fintype.card α).factorial / κ))) ^ h := by
  apply realBooleanInterpolant_mass _ s (le_add_of_nonneg_right (by positivity)) _ hs
  intro r _
  have hi : ∀ j, |(realDifferencePivot difference selection)⁻¹ j r| ≤
      (Fintype.card α).factorial / κ := by
    intro j
    simpa only [one_pow, mul_one] using
      matrix_inverse_entry_abs_le (realDifferencePivot difference selection) hentry hκ hd j r
  exact (realAffineDualPolynomial_mass root selection _ hroot (by positivity) hi).trans
    (by linarith)

end Erdos3

end

section

namespace Erdos3

noncomputable def realKernelJetRightInverse {α K O : Type*}
    [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (h : ℕ) (rows : O → Finset α) : Matrix (BoundedIntegerExponent K h) O ℝ :=
  fun e o => (realKernelInterpolant root difference selection (rows o)).coeff e.val

theorem realKernelJetRightInverse_spec {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hd : (realDifferencePivot difference selection).det ≠ 0)
    (h : ℕ) (rows : O → Finset α) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    boundedDegreeRealJetMatrix root difference h rows *
      realKernelJetRightInverse root difference selection h rows = 1 := by
  apply boundedDegreeRealJetMatrix_interpolation
  · intro o
    exact (realKernelInterpolant_degree root difference selection (rows o)).trans (hrows o)
  · intro i j
    rw [realKernelInterpolant_jet root difference selection hd]
    simp only [hr.eq_iff]

theorem realKernelJetRightInverse_entry_bound {α K O : Type*}
    [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hroot : ∀ j, |root (selection j)| ≤ 1)
    (hentry : ∀ i j, |difference i (selection j)| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hd : κ ≤ |(realDifferencePivot difference selection).det|)
    (h : ℕ) (rows : O → Finset α) (hrows : ∀ o, (rows o).card ≤ h)
    (e : BoundedIntegerExponent K h) (o : O) :
    |realKernelJetRightInverse root difference selection h rows e o| ≤
      (1 + (Fintype.card α : ℝ) * (2 * ((Fintype.card α).factorial / κ))) ^ h := by
  exact (realPolynomialMass_coeff_le _ _).trans
    (realKernelInterpolant_mass root difference selection hroot hentry hκ hd (rows o) (hrows o))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BooleanBlockCoefficientPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def booleanBlockValue {G α : Type*} [Fintype G] [Fintype α] [DecidableEq α]
    (a : G → Option α → ℝ) (t : Finset α) : ℝ :=
  ∏ g, ∑ r, (booleanFeature r t : ℝ)*a g r

noncomputable def booleanBlockPhase {G α : Type*} [Fintype G] [Fintype α] [DecidableEq α]
    (ξ : Finset α → ℝ) (a : G → Option α → ℝ) : ℝ :=
  ∑ s, ξ s * booleanCoefficient (booleanBlockValue a) s

theorem booleanBlockValue_eq_polynomial {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (a : G → Option α → ℝ) (t : Finset α) :
    booleanBlockValue a t =
      MvPolynomial.eval (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
        (booleanBlockPolynomial (F := G) () t) := by
  simp only [booleanBlockValue, booleanBlockPolynomial, map_prod, booleanAffinePolynomial_eval]

def frozenBooleanConstant {G α : Type*} [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (t : Finset α) (g : G) : ℝ :=
  ∑ r ∈ Finset.univ.erase (label g), (booleanFeature r t : ℝ)*c g r

theorem booleanAffine_resample {G α : Type*} [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (x : G → ℝ) (t : Finset α) (g : G) :
    (∑ r, (booleanFeature r t : ℝ)*resampleGroupCoordinates label c x g r) =
      (booleanFeature (label g) t : ℝ)*x g + frozenBooleanConstant label c t g := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (label g))]
  rw [resampleGroupCoordinates_selected]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  simp only [resampleGroupCoordinates, Function.update_of_ne (Finset.ne_of_mem_erase hr)]

theorem booleanBlockValue_resample {G α : Type*} [Fintype G] [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (x : G → ℝ) (t : Finset α) :
    booleanBlockValue (resampleGroupCoordinates label c x) t =
      ∏ g, ((booleanFeature (label g) t : ℝ)*x g + frozenBooleanConstant label c t g) := by
  simp only [booleanBlockValue, booleanAffine_resample]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem booleanCoefficient_degreeOf_le {α ι : Type*} [DecidableEq α]
    (f : Finset α → MvPolynomial ι ℝ) (s : Finset α) (j : ι) (d : ℕ)
    (hf : ∀ t ∈ s.powerset, (f t).degreeOf j ≤ d) :
    (booleanCoefficient f s).degreeOf j ≤ d := by
  classical
  unfold booleanCoefficient
  apply (MvPolynomial.degreeOf_sum_le j s.powerset _).trans
  apply Finset.sup_le
  intro t ht
  have hc : (-1 : MvPolynomial ι ℝ) ^ (s \ t).card =
      MvPolynomial.C ((-1 : ℝ) ^ (s \ t).card) := by simp
  rw [hc]
  exact (MvPolynomial.degreeOf_C_mul_le _ j _).trans (hf t ht)

theorem booleanSelectedColumn_degreeOf_le {B F α : Type*} [Fintype F] [Fintype α]
    [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (b : B) (v : F) (r : Option α) (s : Finset α) (j : BlockParameter B F α) :
    (booleanSelectedColumn c b v r s).degreeOf j ≤ Fintype.card F - 1 := by
  unfold booleanSelectedColumn
  apply (MvPolynomial.degreeOf_C_mul_le _ j _).trans
  apply booleanCoefficient_degreeOf_le
  intro t _
  apply (MvPolynomial.degreeOf_C_mul_le _ j _).trans
  apply (MvPolynomial.degreeOf_prod_le j (Finset.univ.erase v) _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.univ.erase v, (1 : ℕ) :=
      Finset.sum_le_sum (fun k _ => booleanAffinePolynomial_degreeOf_le b k t j)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem booleanBlockJet_eq_sampler {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (a : G → Option α → ℝ) (s : Finset α) :
    booleanCoefficient (booleanBlockValue a) s =
      MvPolynomial.eval (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
        (booleanSamplerPolynomial (F := G) (fun _ : Unit => 1) s) := by
  rw [booleanSamplerPolynomial, booleanCoefficient_map]
  congr 1
  funext t
  simp only [map_sum, map_mul, MvPolynomial.eval_C, one_mul]
  simpa using booleanBlockValue_eq_polynomial a t

theorem booleanBlockPhase_eq_sampler {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (ξ : Finset α → ℝ) (a : G → Option α → ℝ) :
    booleanBlockPhase ξ a = ∑ s, ξ s *
      MvPolynomial.eval (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
        (booleanSamplerPolynomial (F := G) (fun _ : Unit => 1) s) := by
  simp only [booleanBlockPhase, booleanBlockJet_eq_sampler]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def frozenBooleanFactor {G α : Type*} [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (t : Finset α) (g : G) : MvPolynomial G ℝ :=
  MvPolynomial.C (booleanFeature (label g) t : ℝ)*MvPolynomial.X g +
    MvPolynomial.C (frozenBooleanConstant label c t g)

noncomputable def frozenBooleanPhasePolynomial {G α : Type*} [Fintype G]
    [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (ξ : Finset α → ℝ) : MvPolynomial G ℝ :=
  ∑ s, MvPolynomial.C (ξ s) * booleanCoefficient (fun t => ∏ g, frozenBooleanFactor label c t g) s

theorem frozenBooleanFactor_degree {G α : Type*} [DecidableEq G] [Fintype α] [DecidableEq α]
    (label : G → Option α) (c : G → Option α → ℝ) (t : Finset α) (g j : G) :
    (frozenBooleanFactor label c t g).degreeOf j ≤ if g=j then 1 else 0 := by
  unfold frozenBooleanFactor
  apply (MvPolynomial.degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    simp only [MvPolynomial.degreeOf_X, eq_comm]
    exact le_rfl
  · simp only [MvPolynomial.degreeOf_C]
    split_ifs <;> omega

theorem frozenBooleanProduct_degree {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (label : G → Option α) (c : G → Option α → ℝ)
    (t : Finset α) (j : G) : (∏ g, frozenBooleanFactor label c t g).degreeOf j ≤ 1 := by
  apply (MvPolynomial.degreeOf_prod_le j Finset.univ _).trans
  apply (Finset.sum_le_sum (fun g _ => frozenBooleanFactor_degree label c t g j)).trans
  simp

theorem frozenBooleanPhasePolynomial_degree {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (label : G → Option α) (c : G → Option α → ℝ)
    (ξ : Finset α → ℝ) (j : G) : (frozenBooleanPhasePolynomial label c ξ).degreeOf j ≤ 1 := by
  unfold frozenBooleanPhasePolynomial
  apply (MvPolynomial.degreeOf_sum_le j Finset.univ _).trans
  apply Finset.sup_le
  intro s _
  apply (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
  exact booleanCoefficient_degreeOf_le _ s j 1
    (fun t _ => frozenBooleanProduct_degree label c t j)

theorem frozenBooleanPhasePolynomial_eval {G α : Type*} [Fintype G] [Fintype α]
    [DecidableEq α] (label : G → Option α) (c : G → Option α → ℝ)
    (ξ : Finset α → ℝ) (x : G → ℝ) :
    MvPolynomial.eval x (frozenBooleanPhasePolynomial label c ξ) =
      booleanBlockPhase ξ (resampleGroupCoordinates label c x) := by
  simp only [frozenBooleanPhasePolynomial, booleanBlockPhase, map_sum, map_mul,
    MvPolynomial.eval_C, booleanCoefficient_map, map_prod, frozenBooleanFactor,
    map_add, MvPolynomial.eval_X]
  have he : booleanBlockValue (resampleGroupCoordinates label c x) =
      (fun t => ∏ g, ((booleanFeature (label g) t : ℝ)*x g + frozenBooleanConstant label c t g)) := by
    funext t
    exact booleanBlockValue_resample label c x t
  rw [he]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem booleanBlock_scaled_jet_eq_sampler {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (a : G → Option α → ℝ) (b : ℝ) (s : Finset α) :
    b*booleanCoefficient (booleanBlockValue a) s =
      MvPolynomial.eval (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
        (booleanSamplerPolynomial (F := G) (fun _ : Unit => b) s) := by
  rw [booleanSamplerPolynomial, booleanCoefficient_map]
  have he : (fun t => MvPolynomial.eval
      (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
      (∑ i : Unit, MvPolynomial.C b * booleanBlockPolynomial (F := G) i t)) =
      (fun t => b*booleanBlockValue a t) := by
    funext t
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    simp [← booleanBlockValue_eq_polynomial]
  rw [he, booleanCoefficient_const_mul]

theorem booleanBlock_scaled_phase_eq_sampler {G α : Type*} [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] (ξ : Finset α → ℝ) (a : G → Option α → ℝ) (b : ℝ) :
    b*booleanBlockPhase ξ a = ∑ s, ξ s *
      MvPolynomial.eval (fun z : BlockParameter Unit G α => a z.2.1 z.2.2)
        (booleanSamplerPolynomial (F := G) (fun _ : Unit => b) s) := by
  simp only [booleanBlockPhase, Finset.mul_sum, ← booleanBlock_scaled_jet_eq_sampler]
  apply Finset.sum_congr rfl
  intro s _
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxBlockBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (i : ι) (f : X i → ℝ) :
    (𝔼 x : (∀ j, X j), f (x i)) = 𝔼 a, f a := by
  have h := Fintype.expect_equiv (Equiv.piSplitAt i X)
    (fun x => f (x i)) (fun x => f x.1) (fun _ => rfl)
  rw [h]
  simpa using Finset.expect_product' (Finset.univ : Finset (X i))
    (Finset.univ : Finset (∀ j : {j // j ≠ i}, X j)) (fun a _ => f a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def coordinateExceptional {ι X : Type*} [Fintype ι] [Fintype X]
    (B : Finset X) : Finset (ι → X) := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, x i ∈ B)

theorem not_mem_coordinateExceptional {ι X : Type*} [Fintype ι] [Fintype X]
    (B : Finset X) (x : ι → X) : x ∉ coordinateExceptional B ↔ ∀ i, x i ∉ B := by
  classical
  simp [coordinateExceptional]

theorem coordinateExceptional_density_le {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] (B : Finset X) :
    ((coordinateExceptional (ι := ι) B).card : ℝ) / Fintype.card (ι → X) ≤
      (Fintype.card ι : ℝ) * (B.card : ℝ) / Fintype.card X := by
  classical
  have hpoint (x : ι → X) : (if ∃ i, x i ∈ B then (1 : ℝ) else 0) ≤
      ∑ i, if x i ∈ B then (1 : ℝ) else 0 := by
    by_cases h : ∃ i, x i ∈ B
    · obtain ⟨i, hi⟩ := h
      rw [ite_eq_left ⟨i, hi⟩]
      calc
        (1 : ℝ) = if x i ∈ B then 1 else 0 := by rw [ite_eq_left hi]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j : ι => if x j ∈ B then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    _ = 𝔼 x : ι → X, if ∃ i, x i ∈ B then (1 : ℝ) else 0 := by
      simp [coordinateExceptional, Fintype.expect_eq_sum_div_card]
      congr 1
      ext x
      simp
    _ ≤ 𝔼 x : ι → X, ∑ i, if x i ∈ B then (1 : ℝ) else 0 :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ i, 𝔼 x : ι → X, if x i ∈ B then (1 : ℝ) else 0 := Finset.expect_sum_comm _ _ _
    _ = ∑ _i : ι, (B.card : ℝ) / Fintype.card X := by
      congr 1
      funext i
      rw [expect_coordinate (X := fun _ : ι => X) i (fun x : X => if x ∈ B then (1 : ℝ) else 0)]
      simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

section

namespace Erdos3.BoxProgressionPartition

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i))

def cell (x : ∀ i, Fin (N i)) : ∀ i, (P i).Label := fun i => (P i).cell (x i)

def point (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) : ∀ i, Fin (N i) :=
  fun i => (P i).point (a i) (j i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem point_val (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) (i : ι) :
    (point P a j i).val = (P i).start (a i) + (P i).step (a i) * (j i).val :=
  (P i).point_val _ _

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem cell_point (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) :
    cell P (point P a j) = a := by
  funext i
  exact (P i).cell_point _ _

noncomputable def pointEquiv (a : ∀ i, (P i).Label) :
    (∀ i, Fin ((P i).length (a i))) ≃ ↥(partitionCell (cell P) a) :=
  (Equiv.piCongrRight (fun i => (P i).pointEquiv (a i))).trans
    (Equiv.subtypePiEquivPi.symm.trans (Equiv.subtypeEquivRight (fun x => by
      simp only [mem_partitionCell, cell, funext_iff])))

@[simp] theorem pointEquiv_val (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) :
    (pointEquiv P a j).val = point P a j := rfl

theorem card_cell (a : ∀ i, (P i).Label) :
    (partitionCell (cell P) a).card = ∏ i, (P i).length (a i) := by
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    (Fintype.card_congr (pointEquiv P a)).symm

theorem expect_cell (a : ∀ i, (P i).Label) (f : (∀ i, Fin (N i)) → ℝ) :
    (𝔼 x ∈ partitionCell (cell P) a, f x) =
      𝔼 j : (∀ i, Fin ((P i).length (a i))), f (point P a j) := by
  have h := Fintype.expect_equiv (pointEquiv P a)
    (fun j => f (point P a j)) (fun x => f x.val) (fun _ => rfl)
  have hcoe : (𝔼 x : ↥(partitionCell (cell P) a), f x.val) =
      𝔼 x ∈ partitionCell (cell P) a, f x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe,
      Finset.sum_coe_sort]
  exact hcoe.symm.trans h.symm

end Erdos3.BoxProgressionPartition

end

section

namespace Erdos3.BoxProgressionPartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i))

noncomputable def normalizedPoint (x : ∀ i, Fin (N i)) : ι → ℝ :=
  fun i => (x i).val / (N i : ℝ)

noncomputable def normalizedStart (a : ∀ i, (P i).Label) : ι → ℝ :=
  fun i => ((P i).start (a i) : ℝ) / N i

omit [DecidableEq ι] in
theorem normalizedPoint_dist_start (hN : ∀ i, 0 < N i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : ∀ i, (P i).Label)
    (hwidth : ∀ i, ((P i).step (a i) : ℝ) * (P i).length (a i) ≤ ρ * N i)
    (j : ∀ i, Fin ((P i).length (a i))) :
    dist (normalizedPoint (point P a j)) (normalizedStart P a) ≤ ρ := by
  apply (dist_pi_le_iff hρ).mpr
  intro i
  have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hj : ((j i).val : ℝ) ≤ (P i).length (a i) := by exact_mod_cast (j i).isLt.le
  rw [Real.dist_eq]
  change |((point P a j i).val : ℝ) / N i - ((P i).start (a i) : ℝ) / N i| ≤ ρ
  rw [point_val, Nat.cast_add, Nat.cast_mul, ← sub_div, add_sub_cancel_left]
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hNi).mpr
  exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hwidth i)

omit [Fintype ι] [DecidableEq ι] in
theorem point_residue (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i)))
    (q : ℕ) (hstep : ∀ i, q ∣ (P i).step (a i)) (i : ι) :
    (point P a j i).val % q = (P i).start (a i) % q := by
  rw [point_val, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (hstep i)]
  simp

omit [DecidableEq ι] in
theorem blocks_normalizedPoint_dist_start (q : ℕ) (H : ι → ℕ)
    (hq : 0 < q) (hH : ∀ i, 0 < H i) (hN : ∀ i, 0 < N i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfit : ∀ i, (q : ℝ) * H i ≤ ρ * N i)
    (a : ∀ i, (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).Label)
    (j : ∀ i, Fin ((FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).length (a i))) :
    dist (normalizedPoint (point (fun i => FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)) a j))
      (normalizedStart (fun i => FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)) a) ≤ ρ := by
  apply normalizedPoint_dist_start _ hN hρ a _ j
  intro i
  have hlen : ((FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).length (a i) : ℝ) ≤ H i := by
    exact_mod_cast truncatedProgressionLength_le (N i) (progressionBlockStart (a i)) q (H i)
  exact (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg q)).trans (hfit i)

end Erdos3.BoxProgressionPartition

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_partition_cell_norm_mean_le {X K : Type*} [Fintype X] [Nonempty X]
    [Fintype K] (cell : X → K) (f : X → ℂ) :
    ∃ k, (partitionCell cell k).Nonempty ∧
      ‖𝔼 x, f x‖ ≤ ‖𝔼 x ∈ partitionCell cell k, f x‖ := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image
    (fun x : X => ‖𝔼 y ∈ partitionCell cell (cell x), f y‖) Finset.univ_nonempty
  have hmax (k : K) : ‖𝔼 y ∈ partitionCell cell k, f y‖ ≤
      ‖𝔼 y ∈ partitionCell cell (cell x), f y‖ := by
    by_cases hk : (partitionCell cell k).Nonempty
    · obtain ⟨y, hy⟩ := hk
      have h := hx y (Finset.mem_univ _)
      simpa only [(mem_partitionCell cell k y).mp hy] using h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hk]
      simp only [Finset.expect_empty, norm_zero]
      exact norm_nonneg (𝔼 y ∈ partitionCell cell (cell x), f y)
  refine ⟨cell x, ⟨x, (mem_partitionCell cell _ _).mpr rfl⟩, ?_⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := X))
  rw [complex_expect_partition_count_weights cell f, card_partitionCell_sum]
  calc
    _ ≤ ∑ k, ‖(((partitionCell cell k).card : ℝ) / Fintype.card X : ℂ) *
        (𝔼 y ∈ partitionCell cell k, f y)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ((partitionCell cell k).card : ℝ) / Fintype.card X *
        ‖𝔼 y ∈ partitionCell cell (cell x), f y‖ := by
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_mul, norm_div, Complex.norm_real, norm_natCast]
      exact mul_le_mul_of_nonneg_left (hmax k) (by positivity)
    _ = ‖𝔼 y ∈ partitionCell cell (cell x), f y‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_div, card_partitionCell_sum, div_self hcard,
        one_mul]

namespace BoxProgressionPartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i))

theorem expect_cell_complex (a : ∀ i, (P i).Label) (f : (∀ i, Fin (N i)) → ℂ) :
    (𝔼 x ∈ partitionCell (cell P) a, f x) =
      𝔼 j : (∀ i, Fin ((P i).length (a i))), f (point P a j) := by
  have h := Fintype.expect_equiv (pointEquiv P a)
    (fun j => f (point P a j)) (fun x => f x.val) (fun _ => rfl)
  have hcoe : (𝔼 x : ↥(partitionCell (cell P) a), f x.val) =
      𝔼 x ∈ partitionCell (cell P) a, f x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe,
      Finset.sum_coe_sort]
  exact hcoe.symm.trans h.symm

theorem exists_positive_box_norm_mean_le (hN : ∀ i, 0 < N i) (f : (ι → ℕ) → ℂ) :
    ∃ a : ∀ i, (P i).Label, (∀ i, 0 < (P i).length (a i)) ∧
      ‖𝔼 x : (∀ i, Fin (N i)), f (fun i => (x i).val)‖ ≤
        ‖𝔼 j : (∀ i, Fin ((P i).length (a i))),
          f (fun i => (P i).start (a i) + (P i).step (a i) * (j i).val)‖ := by
  classical
  let : Nonempty (∀ i, Fin (N i)) := ⟨fun i => ⟨0, hN i⟩⟩
  obtain ⟨a, ha, hmean⟩ := exists_partition_cell_norm_mean_le (cell P)
    (fun x => f (fun i => (x i).val))
  refine ⟨a, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := ha
    let j := (pointEquiv P a).symm ⟨x, hx⟩
    exact fun i => Nat.zero_lt_of_lt (j i).isLt
  · rw [expect_cell_complex] at hmean
    simpa only [point_val] using hmean

theorem exists_box_norm_mean_le (hN : ∀ i, 0 < N i) (f : (ι → ℕ) → ℂ) :
    ∃ a : ∀ i, (P i).Label,
      ‖𝔼 x : (∀ i, Fin (N i)), f (fun i => (x i).val)‖ ≤
        ‖𝔼 j : (∀ i, Fin ((P i).length (a i))),
          f (fun i => (P i).start (a i) + (P i).step (a i) * (j i).val)‖ := by
  obtain ⟨a, _, ha⟩ := exists_positive_box_norm_mean_le P hN f
  exact ⟨a, ha⟩

end BoxProgressionPartition
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem short_progression_cell_mass_le {N : ℕ} (P : FiniteProgressionPartition N)
    {L : ℝ} (hL : 0 ≤ L) :
    (𝔼 n : Fin N, if ((P.length (P.cell n) : ℕ) : ℝ) < L then 1 else 0) ≤
      (Fintype.card P.Label : ℝ) * L / N := by
  classical
  let b : Fin N → ℝ := fun n => if (P.length (P.cell n) : ℝ) < L then 1 else 0
  have hcell (a : P.Label) : (∑ n ∈ partitionCell P.cell a, b n) ≤ L := by
    have heq : (∑ n ∈ partitionCell P.cell a, b n) =
        if (P.length a : ℝ) < L then (P.length a : ℝ) else 0 := by
      calc
        _ = ∑ _n ∈ partitionCell P.cell a, if (P.length a : ℝ) < L then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [b, (mem_partitionCell _ _ _).mp hn]
        _ = _ := by split_ifs <;> simp [P.card_cell]
    rw [heq]
    split_ifs with h
    · exact h.le
    · exact hL
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset P.Label)) => hcell a)
  rw [sum_partitionCell] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)

theorem short_box_side_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i)) (hN : ∀ i, 0 < N i)
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (𝔼 x : (∀ i, Fin (N i)), if (∀ i, L i ≤ ((P i).length ((P i).cell (x i)) : ℝ)) then 0 else 1) ≤
      ∑ i, (Fintype.card (P i).Label : ℝ) * L i / N i := by
  classical
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hN i⟩⟩
  have hpoint (x : ∀ i, Fin (N i)) :
      (if (∀ i, L i ≤ ((P i).length ((P i).cell (x i)) : ℝ)) then (0 : ℝ) else 1) ≤
        ∑ i, if ((P i).length ((P i).cell (x i)) : ℝ) < L i then 1 else 0 := by
    split_ifs with h
    · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => if ((P j).length ((P j).cell (x j)) : ℝ) < L j then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      simpa only [hi, ite_true] using hs
  apply (Finset.expect_le_expect (fun x _ => hpoint x)).trans
  rw [Finset.expect_sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [expect_coordinate (X := fun j => Fin (N j)) i
    (fun n : Fin (N i) => if ((P i).length ((P i).cell n) : ℝ) < L i then (1 : ℝ) else 0)]
  exact short_progression_cell_mass_le (P i) (hL i)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem progressionBlock_short_side_bound {N q H : ℕ} (hN : 0 < N) (hH : 0 < H)
    (hfit : q * H ≤ N) {L : ℝ} (hL : 0 ≤ L) :
    (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) * L / N ≤ 2 * L / H := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  apply (div_le_div_iff₀ hNr hHr).mpr
  have hc : (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) * H ≤ 2 * N := by
    exact_mod_cast progressionBlock_label_count_mul_le_twice hfit
  nlinarith [mul_le_mul_of_nonneg_right hc hL]

theorem boxBlock_short_side_budget {ι : Type*} [Fintype ι] (N H : ι → ℕ) (q : ℕ)
    (hN : ∀ i, 0 < N i) (hH : ∀ i, 0 < H i) (hfit : ∀ i, q * H i ≤ N i)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ i, (Fintype.card (Fin q × Fin (N i / q / H i + 1)) : ℝ) *
      (θ * H i / (2 * (Fintype.card ι + 1))) / N i) ≤ θ := by
  have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  calc
    _ ≤ ∑ i, 2 * (θ * H i / (2 * (Fintype.card ι + 1))) / H i := by
      apply Finset.sum_le_sum
      intro i _
      exact progressionBlock_short_side_bound (hN i) (hH i) (hfit i) (by positivity)
    _ = ∑ _i : ι, θ / (Fintype.card ι + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have hHi : (H i : ℝ) ≠ 0 := by exact_mod_cast (hH i).ne'
      field_simp
    _ ≤ θ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn).mpr
      nlinarith

theorem exists_box_block_mesh {ι : Type*} (N : ι → ℕ) (q : ℕ) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hlarge : ∀ i, 2 * (q : ℝ) ≤ ρ * N i) :
    ∃ H : ι → ℕ, (∀ i, 0 < H i) ∧ (∀ i, q * H i ≤ N i) ∧
      (∀ i, (q : ℝ) * H i ≤ ρ * N i) ∧
      (∀ i, ρ * N i / (2 * q) ≤ (H i : ℝ)) := by
  let H : ι → ℕ := fun i => ⌊ρ * N i / q⌋₊
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hx (i) : 2 ≤ ρ * N i / q := (le_div_iff₀ hqr).mpr (hlarge i)
  have hlo (i) : ρ * N i / q - 1 < (H i : ℝ) := Nat.sub_one_lt_floor _
  have hhi (i) : (H i : ℝ) ≤ ρ * N i / q := Nat.floor_le (by positivity)
  have hH (i) : 0 < H i := by
    have h : (0 : ℝ) < H i := by linarith [hlo i, hx i]
    exact_mod_cast h
  have hwidth (i) : (q : ℝ) * H i ≤ ρ * N i := by
    have h := (le_div_iff₀ hqr).mp (hhi i)
    simpa only [mul_comm] using h
  refine ⟨H, hH, ?_, hwidth, ?_⟩
  · intro i
    have h := (hwidth i).trans (mul_le_of_le_one_left (Nat.cast_nonneg (N i)) hρ1)
    exact_mod_cast h
  · intro i
    have heq : ρ * N i / (2 * q) = (ρ * N i / q) / 2 := by ring
    rw [heq]
    linarith [hlo i, hx i]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.EmbeddedMatrixDeterminantPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_det_totalDegree_le {I X : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial X ℝ)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card I * d := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  have hsign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial X ℝ)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hsign]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  calc
    _ ≤ ∑ _i : I, d := Finset.sum_le_sum (fun i _ => hM (σ i) i)
    _ = _ := by simp

theorem coordinateMatrixPolynomial_totalDegree {I X : Type*} [Fintype I]
    [DecidableEq I] (index : I → I → X) :
    (coordinateMatrixPolynomial index).det.totalDegree ≤ Fintype.card I := by
  apply (polynomial_det_totalDegree_le _ 1 ?_).trans_eq (Nat.mul_one _)
  intro i j
  simp only [coordinateMatrixPolynomial, MvPolynomial.totalDegree_X, le_refl]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

def unitMvPolynomialSublevel {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (u : ℝ) : Set (Fin N → ℝ) :=
  symmetricUnitBox N ∩ {x | |MvPolynomial.eval x p| ≤ u}

theorem unitMvPolynomialSublevel_measurable {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (u : ℝ) :
    MeasurableSet (unitMvPolynomialSublevel p u) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).inter
    (isClosed_le p.continuous_eval.abs continuous_const).measurableSet

theorem unitMvPolynomialSublevel_volume_ne_top {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (u : ℝ) :
    volume (unitMvPolynomialSublevel p u) ≠ ⊤ := by
  have hbox : volume (symmetricUnitBox N) ≠ ⊤ := by
    rw [symmetricUnitBox, volume_pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact measure_ne_top_of_subset Set.inter_subset_left hbox

noncomputable def multivariateSublevelConstant (N d : ℕ) : ℝ :=
  (2 : ℝ) ^ N * N * univariateSublevelConstant d

theorem multivariateSublevelConstant_pos {N : ℕ} (hN : 0 < N) (d : ℕ) :
    0 < multivariateSublevelConstant N d := by
  unfold multivariateSublevelConstant
  exact mul_pos (mul_pos (by positivity) (by exact_mod_cast hN)) (univariateSublevelConstant_pos d)

theorem multivariate_polynomial_sublevel_bound {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    {u c : ℝ} (hu : 0 < u) (hc : 0 < c) (m : Fin N →₀ ℕ)
    (hm : c ≤ |p.coeff m|) :
    volume.real (unitMvPolynomialSublevel p u) ≤
      multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have h := symmetricCube_polynomial_sublevel_bound d hd n p hp hu hc m hm
  rw [unitMvPolynomialSublevel, symmetricUnitBox_volume_inter _ _
    (isClosed_le p.continuous_eval.abs continuous_const).measurableSet]
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1))
  simpa only [multivariateSublevelConstant, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, mul_assoc] using hmul

theorem weighted_multivariate_polynomial_sublevel_bound {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    (ρ : (Fin N → ℝ) → ℝ) (hρ : IntegrableOn ρ (symmetricUnitBox N))
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x ∈ symmetricUnitBox N, ρ x ≤ H)
    {u c : ℝ} (hu : 0 < u) (hc : 0 < c) (m : Fin N →₀ ℕ)
    (hm : c ≤ |p.coeff m|) :
    (∫ x in unitMvPolynomialSublevel p u, ρ x) ≤
      H * multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have hi : IntegrableOn (fun _ : Fin N → ℝ => H) (unitMvPolynomialSublevel p u) :=
    integrableOn_const (unitMvPolynomialSublevel_volume_ne_top p u)
  calc
    _ ≤ ∫ _x in unitMvPolynomialSublevel p u, H :=
      setIntegral_mono_on (hρ.mono_set Set.inter_subset_left) hi
        (unitMvPolynomialSublevel_measurable p u) (fun x hx => hbound x hx.1)
    _ = H * volume.real (unitMvPolynomialSublevel p u) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ H * (multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (multivariate_polynomial_sublevel_bound hN hd p hp hu hc m hm) hH
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Pointwise

def boxMvPolynomialSublevel {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (R u : ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ i, |x i| ≤ R) ∧ |MvPolynomial.eval x p| ≤ u}

theorem boxMvPolynomialSublevel_eq_smul {N : ℕ} (p : MvPolynomial (Fin N) ℝ)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    boxMvPolynomialSublevel p R u = R • unitMvPolynomialSublevel (dilateMvPolynomial R p) u := by
  ext x
  constructor
  · intro hx
    have hback : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    refine Set.mem_smul_set.mpr ⟨R⁻¹ • x, ⟨?_, ?_⟩, hback⟩
    · apply (symmetricUnitBox_mem N _).mpr
      intro i
      change |R⁻¹ * x i| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos hR]
      calc
        R⁻¹ * |x i| ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hx.1 i) (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    · change |MvPolynomial.eval (R⁻¹ • x) (dilateMvPolynomial R p)| ≤ u
      rw [dilateMvPolynomial_eval, hback]
      exact hx.2
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    refine ⟨?_, ?_⟩
    · intro i
      change |R * y i| ≤ R
      rw [abs_mul, abs_of_pos hR]
      have hi := (symmetricUnitBox_mem N y).mp hy.1 i
      exact (mul_le_mul_of_nonneg_left hi hR.le).trans_eq (mul_one R)
    · rw [← dilateMvPolynomial_eval]
      exact hy.2

theorem boxMvPolynomialSublevel_volume {N : ℕ} (p : MvPolynomial (Fin N) ℝ)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    volume.real (boxMvPolynomialSublevel p R u) =
      R ^ N * volume.real (unitMvPolynomialSublevel (dilateMvPolynomial R p) u) := by
  rw [boxMvPolynomialSublevel_eq_smul p hR, measureReal_def, Measure.addHaar_smul_of_nonneg volume hR.le,
    ENNReal.toReal_mul]
  simp [Module.finrank_fintype_fun_eq_card, measureReal_def, hR.le]

theorem boxMvPolynomialSublevel_volume_ne_top {N : ℕ} (p : MvPolynomial (Fin N) ℝ)
    {R : ℝ} (hR : 0 < R) (u : ℝ) : volume (boxMvPolynomialSublevel p R u) ≠ ⊤ := by
  rw [boxMvPolynomialSublevel_eq_smul p hR, Measure.addHaar_smul_of_nonneg volume hR.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unitMvPolynomialSublevel_volume_ne_top _ _)

theorem polynomial_sublevel_box_bound {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    {R u c : ℝ} (hR : 1 ≤ R) (hu : 0 < u) (hc : 0 < c) (m : Fin N →₀ ℕ)
    (hm : c ≤ |p.coeff m|) :
    volume.real (boxMvPolynomialSublevel p R u) ≤
      R ^ N * multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  rw [boxMvPolynomialSublevel_volume p (zero_lt_one.trans_le hR)]
  have h := multivariate_polynomial_sublevel_bound hN hd (dilateMvPolynomial R p)
    (fun j => dilateMvPolynomial_degree_le R p j (hp j)) hu hc m
    (hm.trans (dilateMvPolynomial_coeff_abs_le hR p m))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hR) N)

theorem polynomial_sublevel_bounded_set_bound {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    (Ω : Set (Fin N → ℝ)) {R u c : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ i, |x i| ≤ R) (hu : 0 < u) (hc : 0 < c) (m : Fin N →₀ ℕ)
    (hm : c ≤ |p.coeff m|) :
    volume.real (Ω ∩ {x | |MvPolynomial.eval x p| ≤ u}) ≤
      R ^ N * multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have hs : Ω ∩ {x | |MvPolynomial.eval x p| ≤ u} ⊆ boxMvPolynomialSublevel p R u :=
    fun x hx => ⟨hΩ x hx.1, hx.2⟩
  exact (measureReal_mono hs (boxMvPolynomialSublevel_volume_ne_top p (zero_lt_one.trans_le hR) u)).trans
    (polynomial_sublevel_box_bound hN hd p hp hR hu hc m hm)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem weighted_polynomial_sublevel_bounded_set_bound {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    (Ω : Set (Fin N → ℝ)) (hΩm : MeasurableSet Ω) {R u c : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ i, |x i| ≤ R)
    (ρ : (Fin N → ℝ) → ℝ) (hρ : IntegrableOn ρ Ω)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x ∈ Ω, ρ x ≤ H)
    (hu : 0 < u) (hc : 0 < c) (m : Fin N →₀ ℕ) (hm : c ≤ |p.coeff m|) :
    (∫ x in Ω ∩ {x | |MvPolynomial.eval x p| ≤ u}, ρ x) ≤
      H * (R ^ N * multivariateSublevelConstant N d) * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  let s := Ω ∩ {x | |MvPolynomial.eval x p| ≤ u}
  have hs : MeasurableSet s := hΩm.inter (isClosed_le p.continuous_eval.abs continuous_const).measurableSet
  have hsub : s ⊆ boxMvPolynomialSublevel p R u := fun x hx => ⟨hΩ x hx.1, hx.2⟩
  have hsfin : volume s ≠ ⊤ := measure_ne_top_of_subset hsub
    (boxMvPolynomialSublevel_volume_ne_top p (zero_lt_one.trans_le hR) u)
  calc
    _ ≤ ∫ _x in s, H := setIntegral_mono_on (hρ.mono_set Set.inter_subset_left)
      (integrableOn_const hsfin) hs (fun x hx => hbound x hx.1)
    _ = H * volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ H * (R ^ N * multivariateSublevelConstant N d * (u / c) ^ (((N * d : ℕ) : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (polynomial_sublevel_bounded_set_bound hN hd p hp Ω hR hΩ hu hc m hm) hH
    _ = _ := by ring

theorem polynomial_sublevel_bound_of_value {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    (Ω : Set (Fin N → ℝ)) {R u v : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ i, |x i| ≤ R) (hu : 0 < u) (hv : 0 < v)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hval : v ≤ |MvPolynomial.eval x₀ p|) :
    volume.real (Ω ∩ {x | |MvPolynomial.eval x p| ≤ u}) ≤
      R ^ N * multivariateSublevelConstant N d *
        (u * (d + 1 : ℝ) ^ N / v) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨m, hm⟩ := exists_coefficient_of_unit_box_value p hp x₀ hx₀ hv hval
  have h := polynomial_sublevel_bounded_set_bound hN hd p hp Ω hR hΩ hu
    (div_pos hv (by positivity : 0 < (d + 1 : ℝ) ^ N)) m hm
  simpa only [div_div_eq_mul_div] using h

theorem weighted_polynomial_sublevel_bound_of_value {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ j, p.degreeOf j ≤ d)
    (Ω : Set (Fin N → ℝ)) (hΩm : MeasurableSet Ω) {R u v : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ i, |x i| ≤ R)
    (ρ : (Fin N → ℝ) → ℝ) (hρ : IntegrableOn ρ Ω)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x ∈ Ω, ρ x ≤ H)
    (hu : 0 < u) (hv : 0 < v)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hval : v ≤ |MvPolynomial.eval x₀ p|) :
    (∫ x in Ω ∩ {x | |MvPolynomial.eval x p| ≤ u}, ρ x) ≤
      H * (R ^ N * multivariateSublevelConstant N d) *
        (u * (d + 1 : ℝ) ^ N / v) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨m, hm⟩ := exists_coefficient_of_unit_box_value p hp x₀ hx₀ hv hval
  have h := weighted_polynomial_sublevel_bounded_set_bound hN hd p hp Ω hΩm hR hΩ ρ hρ hH hbound hu
    (div_pos hv (by positivity : 0 < (d + 1 : ℝ) ^ N)) m hm
  simpa only [div_div_eq_mul_div] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem polynomial_det_exists_large_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N e : ℕ} (M : Matrix ι ι (MvPolynomial (Fin N) ℝ))
    (hM : ∀ a b j, (M a b).degreeOf j ≤ e)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ j, |x₀ j| ≤ 1) (a : ι → ℝ)
    (hdiag : M.map (MvPolynomial.eval x₀) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ |a i|) :
    ∃ m : Fin N →₀ ℕ,
      c ^ Fintype.card ι / (Fintype.card ι * e + 1 : ℝ) ^ N ≤ |M.det.coeff m| := by
  have h := exists_coefficient_of_unit_box_value M.det
    (fun j => polynomial_det_degreeOf_le M j e (fun a b => hM a b j)) x₀ hx₀
    (pow_pos hc _) (polynomial_det_value_abs_lower M x₀ a hdiag hc.le ha)
  simpa only [Nat.cast_mul] using h

theorem polynomial_det_sublevel_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N e d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdeg : Fintype.card ι * e ≤ d)
    (M : Matrix ι ι (MvPolynomial (Fin N) ℝ)) (hM : ∀ a b j, (M a b).degreeOf j ≤ e)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ j, |x₀ j| ≤ 1) (a : ι → ℝ)
    (hdiag : M.map (MvPolynomial.eval x₀) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ |a i|)
    (Ω : Set (Fin N → ℝ)) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R) (hu : 0 < u) :
    volume.real (Ω ∩ {x | |(M.map (MvPolynomial.eval x)).det| ≤ u}) ≤
      R ^ N * multivariateSublevelConstant N d *
        (u * (d + 1 : ℝ) ^ N / c ^ Fintype.card ι) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have h := polynomial_sublevel_bound_of_value hN hd M.det
    (fun j => (polynomial_det_degreeOf_le M j e (fun a b => hM a b j)).trans hdeg)
    Ω hR hΩ hu (pow_pos hc _) x₀ hx₀ (polynomial_det_value_abs_lower M x₀ a hdiag hc.le ha)
  simp only [RingHom.map_det, RingHom.mapMatrix_apply] at h
  exact h

theorem weighted_polynomial_det_sublevel_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N e d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdeg : Fintype.card ι * e ≤ d)
    (M : Matrix ι ι (MvPolynomial (Fin N) ℝ)) (hM : ∀ a b j, (M a b).degreeOf j ≤ e)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ j, |x₀ j| ≤ 1) (a : ι → ℝ)
    (hdiag : M.map (MvPolynomial.eval x₀) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ |a i|)
    (Ω : Set (Fin N → ℝ)) (hΩm : MeasurableSet Ω) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R)
    (ρ : (Fin N → ℝ) → ℝ) (hρ : IntegrableOn ρ Ω)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x ∈ Ω, ρ x ≤ H) (hu : 0 < u) :
    (∫ x in Ω ∩ {x | |(M.map (MvPolynomial.eval x)).det| ≤ u}, ρ x) ≤
      H * (R ^ N * multivariateSublevelConstant N d) *
        (u * (d + 1 : ℝ) ^ N / c ^ Fintype.card ι) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have h := weighted_polynomial_sublevel_bound_of_value hN hd M.det
    (fun j => (polynomial_det_degreeOf_le M j e (fun a b => hM a b j)).trans hdeg)
    Ω hΩm hR hΩ ρ hρ hH hbound hu (pow_pos hc _) x₀ hx₀
    (polynomial_det_value_abs_lower M x₀ a hdiag hc.le ha)
  simp only [RingHom.map_det, RingHom.mapMatrix_apply] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem polynomial_grid_sublevel_transfer {Ω : Type*} [Fintype Ω] {N : ℕ}
    (p : FiniteProbabilityWeights Ω) (grid : Ω → Fin N → ℤ) (hinj : Function.Injective grid)
    (L : ℕ) (hL : 0 < L) (hgrid : ∀ ω i, -(L : ℤ) ≤ grid ω i ∧ grid ω i < L)
    (P : MvPolynomial (Fin N) ℝ) (M K u : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hw : ∀ ω, p.weight ω ≤ M * ((L : ℝ) ^ N)⁻¹)
    (hLip : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ K * ‖x - y‖) :
    p.eventProbability (fun ω => |MvPolynomial.eval (fun i => (grid ω i : ℝ) / L) P| ≤ u) ≤
      M * volume.real (boxMvPolynomialSublevel P 1 (u + K / L)) := by
  let cell := fun ω => rectangularLatticeCell (fun _ => 0) (fun _ => (L : ℝ)) (grid ω)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply finite_cell_event_probability_le p _ volume cell _ M (((L : ℝ) ^ N)⁻¹) hM
    (fun a b hab => rectangularLatticeCell_disjoint _ _ (fun _ => hL') (hinj.ne hab))
    (fun ω => rectangularLatticeCell_measurable _ _ _)
    (fun ω => rectangularLatticeCell_volume_ne_top _ _ _) _ hw _
    (boxMvPolynomialSublevel_volume_ne_top P (by norm_num) _)
  · intro ω
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      rectangularLatticeCell_volume (fun _ : Fin N => 0) (fun _ => (L : ℝ)) (fun _ => hL') (grid ω)
  · intro ω hω x hx
    have hxbox := integerBoxCell_unit_bound L hL (grid ω) (hgrid ω) x hx
    have hycell := rectangularLatticePoint_mem_cell (fun _ : Fin N => 0) (fun _ => (L : ℝ))
      (fun _ => hL') (grid ω)
    have hybox := integerBoxCell_unit_bound L hL (grid ω) (hgrid ω) _ hycell
    have hdist := rectangularLatticeCell_point_distance (fun _ : Fin N => 0) (fun _ => (L : ℝ))
      (fun _ => hL') (1 / (L : ℝ)) (by positivity) (fun _ => le_rfl) (grid ω) x hx
    have h := hLip x _ hxbox hybox
    have hpoint : rectangularLatticePoint (fun _ : Fin N => 0) (fun _ => (L : ℝ)) (grid ω) =
        (fun i => (grid ω i : ℝ) / L) := by
      funext i
      simp only [rectangularLatticePoint, sub_zero]
    rw [hpoint] at h hdist
    refine ⟨hxbox, ?_⟩
    have hchange : |MvPolynomial.eval x P - MvPolynomial.eval
        (fun i => (grid ω i : ℝ) / L) P| ≤ K / L := by
      simpa only [mul_one_div] using
        h.trans (mul_le_mul_of_nonneg_left hdist hK)
    have ht := abs_sub_abs_le_abs_sub (MvPolynomial.eval x P)
      (MvPolynomial.eval (fun i => (grid ω i : ℝ) / L) P)
    nlinarith

theorem polynomial_grid_sublevel_bound_of_value {Ω : Type*} [Fintype Ω] {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (p : FiniteProbabilityWeights Ω) (grid : Ω → Fin N → ℤ) (hinj : Function.Injective grid)
    (L : ℕ) (hL : 0 < L) (hgrid : ∀ ω i, -(L : ℤ) ≤ grid ω i ∧ grid ω i < L)
    (P : MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, P.degreeOf i ≤ d)
    (M K u : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hu : 0 < u)
    (hw : ∀ ω, p.weight ω ≤ M * ((L : ℝ) ^ N)⁻¹)
    (hLip : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ K * ‖x - y‖)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hval : 1 ≤ |MvPolynomial.eval x₀ P|) :
    p.eventProbability (fun ω => |MvPolynomial.eval (fun i => (grid ω i : ℝ) / L) P| ≤ u) ≤
      M * (multivariateSublevelConstant N d *
        ((u + K / L) * (d + 1 : ℝ) ^ N) ^ (((N * d : ℕ) : ℝ)⁻¹)) := by
  apply (polynomial_grid_sublevel_transfer p grid hinj L hL hgrid P M K u hM hK hw hLip).trans
  apply mul_le_mul_of_nonneg_left _ hM
  obtain ⟨m, hm⟩ := exists_coefficient_of_unit_box_value P hdeg x₀ hx₀ zero_lt_one hval
  have h := polynomial_sublevel_box_bound hN hd P hdeg (by norm_num : (1 : ℝ) ≤ 1)
    (add_pos_of_pos_of_nonneg hu (div_nonneg hK (Nat.cast_nonneg L)))
    (by positivity : (0 : ℝ) < 1 / (d + 1 : ℝ) ^ N) m hm
  simpa only [one_pow, one_mul, div_div_eq_mul_div, div_one] using h

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

def normalizedMatrixEntryIndex (n : ℕ) (i j : Fin n) : Fin (n * n) :=
  finProdFinEquiv (i,j)

noncomputable def normalizedMatrixDeterminantPolynomial (n : ℕ) :
    MvPolynomial (Fin (n * n)) ℝ :=
  (coordinateMatrixPolynomial (normalizedMatrixEntryIndex n)).det

def normalizedMatrixIdentityPoint (n : ℕ) (k : Fin (n * n)) : ℝ :=
  if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0

theorem normalizedMatrixDeterminantPolynomial_eval (n : ℕ) (x : Fin (n * n) → ℝ) :
    MvPolynomial.eval x (normalizedMatrixDeterminantPolynomial n) =
      Matrix.det (fun i j : Fin n => x (normalizedMatrixEntryIndex n i j)) :=
  coordinateMatrixPolynomial_eval _ _

theorem normalizedMatrixDeterminantPolynomial_degree (n : ℕ) (k : Fin (n * n)) :
    (normalizedMatrixDeterminantPolynomial n).degreeOf k ≤ n := by
  simpa only [Fintype.card_fin, normalizedMatrixDeterminantPolynomial] using
    coordinateMatrixPolynomial_degree (normalizedMatrixEntryIndex n) k

theorem normalizedMatrixDeterminantPolynomial_totalDegree (n : ℕ) :
    (normalizedMatrixDeterminantPolynomial n).totalDegree ≤ n := by
  simpa only [Fintype.card_fin, normalizedMatrixDeterminantPolynomial] using
    coordinateMatrixPolynomial_totalDegree (normalizedMatrixEntryIndex n)

theorem normalizedMatrixIdentityPoint_bound (n : ℕ) (k : Fin (n * n)) :
    |normalizedMatrixIdentityPoint n k| ≤ 1 := by
  unfold normalizedMatrixIdentityPoint
  split_ifs <;> norm_num

theorem normalizedMatrixDeterminantPolynomial_identity (n : ℕ) :
    MvPolynomial.eval (normalizedMatrixIdentityPoint n) (normalizedMatrixDeterminantPolynomial n) = 1 := by
  rw [normalizedMatrixDeterminantPolynomial_eval]
  have he : (fun i j : Fin n => normalizedMatrixIdentityPoint n (normalizedMatrixEntryIndex n i j)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [normalizedMatrixIdentityPoint, normalizedMatrixEntryIndex,
      Equiv.symm_apply_apply, Matrix.one_apply]
  rw [he, Matrix.det_one]

noncomputable def normalizedMatrixDeterminantLip (n : ℕ) : ℝ :=
  (n * n : ℕ) * ((n.factorial : ℝ) * ((n : ℝ) * 2 ^ n))

theorem normalizedMatrixDeterminantLip_nonneg (n : ℕ) :
    0 ≤ normalizedMatrixDeterminantLip n := by
  unfold normalizedMatrixDeterminantLip
  positivity

theorem normalizedMatrixDeterminantPolynomial_derivative (n : ℕ)
    (x : Fin (n * n) → ℝ) (hx : ∀ j, |x j| ≤ 2) :
    ‖fderiv ℝ (fun x => MvPolynomial.eval x (normalizedMatrixDeterminantPolynomial n)) x‖ ≤
      normalizedMatrixDeterminantLip n := by
  have h := polynomial_det_fderiv_norm_le
    (coordinateMatrixPolynomial (normalizedMatrixEntryIndex n)) x
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
    (fun a b => by
      simpa only [coordinateMatrixPolynomial, MvPolynomial.eval_X]
        using hx (normalizedMatrixEntryIndex n a b))
    (fun a b j => by
      simp only [coordinateMatrixPolynomial, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> norm_num)
  rw [polynomial_det_eval_function] at h
  simpa only [Fintype.card_fin, mul_one, normalizedMatrixDeterminantLip,
    normalizedMatrixDeterminantPolynomial] using h

theorem normalizedMatrixDeterminantPolynomial_lipschitz (n : ℕ)
    (x y : Fin (n * n) → ℝ) (hx : ∀ j, |x j| ≤ 2) (hy : ∀ j, |y j| ≤ 2) :
    |MvPolynomial.eval x (normalizedMatrixDeterminantPolynomial n) -
      MvPolynomial.eval y (normalizedMatrixDeterminantPolynomial n)| ≤
      normalizedMatrixDeterminantLip n * ‖x - y‖ := by
  let S : Set (Fin (n * n) → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)
  have hmem (z : Fin (n * n) → ℝ) : z ∈ S ↔ ∀ j, |z j| ≤ 2 := by
    simp only [S, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => (mvPolynomial_contDiff_eval (normalizedMatrixDeterminantPolynomial n)).differentiable
      (by norm_num) z)
    (fun z hz => normalizedMatrixDeterminantPolynomial_derivative n z ((hmem z).mp hz))
    (convex_Icc _ _) ((hmem y).mpr hy) ((hmem x).mpr hx)
  simpa only [Real.norm_eq_abs] using h

theorem normalizedMatrixDeterminantPolynomial_sublevel {n : ℕ} (hn : 0 < n)
    (Ω : Set (Fin (n * n) → ℝ)) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R) (hu : 0 < u) :
    volume.real (Ω ∩ {x | |MvPolynomial.eval x (normalizedMatrixDeterminantPolynomial n)| ≤ u}) ≤
      R ^ (n * n) * multivariateSublevelConstant (n * n) n *
        (u * (n + 1 : ℝ) ^ (n * n)) ^ (((n * n * n : ℕ) : ℝ)⁻¹) := by
  have h := polynomial_sublevel_bound_of_value (Nat.mul_pos hn hn) hn
    (normalizedMatrixDeterminantPolynomial n) (normalizedMatrixDeterminantPolynomial_degree n)
    Ω hR hΩ hu (by norm_num : (0 : ℝ) < 1)
    (normalizedMatrixIdentityPoint n) (normalizedMatrixIdentityPoint_bound n)
    (by rw [normalizedMatrixDeterminantPolynomial_identity]; norm_num)
  simpa only [div_one] using h

theorem normalizedMatrixDeterminantPolynomial_zero_eval (x : Fin (0 * 0) → ℝ) :
    MvPolynomial.eval x (normalizedMatrixDeterminantPolynomial 0) = 1 := by
  rw [normalizedMatrixDeterminantPolynomial_eval]
  exact Matrix.det_isEmpty

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def reindexPolynomialMatrix {I J O : Type*} (e : I ≃ J)
    (M : Matrix O O (MvPolynomial I ℝ)) : Matrix O O (MvPolynomial J ℝ) :=
  M.map (MvPolynomial.rename e)

theorem reindexPolynomialMatrix_degreeOf {I J O : Type*} (e : I ≃ J)
    (M : Matrix O O (MvPolynomial I ℝ)) (a b : O) (j : J) :
    (reindexPolynomialMatrix e M a b).degreeOf j = (M a b).degreeOf (e.symm j) := by
  have h := MvPolynomial.degreeOf_rename_of_injective (p := M a b) e.injective (e.symm j)
  simp only [e.apply_symm_apply] at h
  exact h

theorem reindexPolynomialMatrix_eval {I J O : Type*} (e : I ≃ J)
    (M : Matrix O O (MvPolynomial I ℝ)) (x : J → ℝ) :
    (reindexPolynomialMatrix e M).map (MvPolynomial.eval x) =
      M.map (MvPolynomial.eval (x ∘ e)) := by
  ext a b
  exact MvPolynomial.eval_rename e x (M a b)

theorem reindexed_polynomial_det_sublevel_bound {I O : Type*}
    [Fintype O] [DecidableEq O] {N t d : ℕ} (e : I ≃ Fin N)
    (hN : 0 < N) (hd : 0 < d) (hdeg : Fintype.card O * t ≤ d)
    (M : Matrix O O (MvPolynomial I ℝ)) (hM : ∀ a b j, (M a b).degreeOf j ≤ t)
    (x₀ : I → ℝ) (hx₀ : ∀ j, |x₀ j| ≤ 1) (a : O → ℝ)
    (hdiag : M.map (MvPolynomial.eval x₀) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ |a i|)
    (Ω : Set (Fin N → ℝ)) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R) (hu : 0 < u) :
    volume.real (Ω ∩ {x | |(M.map (MvPolynomial.eval (x ∘ e))).det| ≤ u}) ≤
      R ^ N * multivariateSublevelConstant N d *
        (u * (d + 1 : ℝ) ^ N / c ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have hM' : ∀ a b j, (reindexPolynomialMatrix e M a b).degreeOf j ≤ t := by
    intro a b j
    rw [reindexPolynomialMatrix_degreeOf]
    exact hM a b (e.symm j)
  have hdiag' : (reindexPolynomialMatrix e M).map (MvPolynomial.eval (x₀ ∘ e.symm)) =
      Matrix.diagonal a := by
    rw [reindexPolynomialMatrix_eval]
    simpa only [Function.comp_def, e.symm_apply_apply] using hdiag
  have h := polynomial_det_sublevel_bound hN hd hdeg (reindexPolynomialMatrix e M) hM'
    (x₀ ∘ e.symm) (fun j => hx₀ (e.symm j)) a hdiag' hc ha Ω hR hΩ hu
  simp only [reindexPolynomialMatrix_eval] at h
  exact h

theorem weighted_reindexed_polynomial_det_sublevel_bound {I O : Type*}
    [Fintype O] [DecidableEq O] {N t d : ℕ} (e : I ≃ Fin N)
    (hN : 0 < N) (hd : 0 < d) (hdeg : Fintype.card O * t ≤ d)
    (M : Matrix O O (MvPolynomial I ℝ)) (hM : ∀ a b j, (M a b).degreeOf j ≤ t)
    (x₀ : I → ℝ) (hx₀ : ∀ j, |x₀ j| ≤ 1) (a : O → ℝ)
    (hdiag : M.map (MvPolynomial.eval x₀) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ |a i|)
    (Ω : Set (Fin N → ℝ)) (hΩm : MeasurableSet Ω) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R)
    (ρ : (Fin N → ℝ) → ℝ) (hρ : IntegrableOn ρ Ω)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x ∈ Ω, ρ x ≤ H) (hu : 0 < u) :
    (∫ x in Ω ∩ {x | |(M.map (MvPolynomial.eval (x ∘ e))).det| ≤ u}, ρ x) ≤
      H * (R ^ N * multivariateSublevelConstant N d) *
        (u * (d + 1 : ℝ) ^ N / c ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have hM' : ∀ a b j, (reindexPolynomialMatrix e M a b).degreeOf j ≤ t := by
    intro a b j
    rw [reindexPolynomialMatrix_degreeOf]
    exact hM a b (e.symm j)
  have hdiag' : (reindexPolynomialMatrix e M).map (MvPolynomial.eval (x₀ ∘ e.symm)) =
      Matrix.diagonal a := by
    rw [reindexPolynomialMatrix_eval]
    simpa only [Function.comp_def, e.symm_apply_apply] using hdiag
  have h := weighted_polynomial_det_sublevel_bound hN hd hdeg (reindexPolynomialMatrix e M) hM'
    (x₀ ∘ e.symm) (fun j => hx₀ (e.symm j)) a hdiag' hc ha Ω hΩm hR hΩ ρ hρ hH hbound hu
  simp only [reindexPolynomialMatrix_eval] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem shiftedPolynomial_grid_sublevel_transfer {Ω : Type*} [Fintype Ω] {N : ℕ}
    (p : FiniteProbabilityWeights Ω) (grid : Ω → Fin N → ℤ) (hinj : Function.Injective grid)
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hgrid : ∀ ω i, |rectangularLatticePoint a S (grid ω) i| ≤ 1)
    (P : MvPolynomial (Fin N) ℝ) (M K u : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hw : ∀ ω, p.weight ω ≤ M * (∏ i, S i)⁻¹)
    (hLip : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ K * ‖x - y‖) :
    p.eventProbability (fun ω => |MvPolynomial.eval (rectangularLatticePoint a S (grid ω)) P| ≤ u) ≤
      M * volume.real (boxMvPolynomialSublevel P 2 (u + K * δ)) := by
  let cell := fun ω => rectangularLatticeCell a S (grid ω)
  apply finite_cell_event_probability_le p _ volume cell _ M ((∏ i, S i)⁻¹) hM
    (fun v w hvw => rectangularLatticeCell_disjoint a S hS (hinj.ne hvw))
    (fun ω => rectangularLatticeCell_measurable _ _ _)
    (fun ω => rectangularLatticeCell_volume_ne_top _ _ _)
    (fun ω => rectangularLatticeCell_volume a S hS (grid ω)) hw _
    (boxMvPolynomialSublevel_volume_ne_top P (by norm_num) _)
  intro ω hω x hx
  have hd := rectangularLatticeCell_point_distance a S hS δ hδ hmesh (grid ω) x hx
  have hxb (i : Fin N) : |x i| ≤ 2 := by
    have hi0 : |x i - rectangularLatticePoint a S (grid ω) i| ≤
        ‖x - rectangularLatticePoint a S (grid ω)‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (x - rectangularLatticePoint a S (grid ω)) i
    have hi := hi0.trans hd
    have ht := abs_add_le (x i - rectangularLatticePoint a S (grid ω) i)
      (rectangularLatticePoint a S (grid ω) i)
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith [hgrid ω i])
  have hyb (i : Fin N) : |rectangularLatticePoint a S (grid ω) i| ≤ 2 :=
    (hgrid ω i).trans (by norm_num)
  have he := (hLip x _ hxb hyb).trans (mul_le_mul_of_nonneg_left hd hK)
  refine ⟨hxb, ?_⟩
  have ha := abs_sub_abs_le_abs_sub (MvPolynomial.eval x P)
    (MvPolynomial.eval (rectangularLatticePoint a S (grid ω)) P)
  linarith

theorem shiftedPolynomial_grid_sublevel_bound_of_value {Ω : Type*} [Fintype Ω] {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (p : FiniteProbabilityWeights Ω) (grid : Ω → Fin N → ℤ) (hinj : Function.Injective grid)
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hgrid : ∀ ω i, |rectangularLatticePoint a S (grid ω) i| ≤ 1)
    (P : MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, P.degreeOf i ≤ d)
    (M K u : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hu : 0 < u)
    (hw : ∀ ω, p.weight ω ≤ M * (∏ i, S i)⁻¹)
    (hLip : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ K * ‖x - y‖)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hval : 1 ≤ |MvPolynomial.eval x₀ P|) :
    p.eventProbability (fun ω => |MvPolynomial.eval (rectangularLatticePoint a S (grid ω)) P| ≤ u) ≤
      M * (2 ^ N * multivariateSublevelConstant N d *
        ((u + K * δ) * (d + 1 : ℝ) ^ N) ^ (((N * d : ℕ) : ℝ)⁻¹)) := by
  apply (shiftedPolynomial_grid_sublevel_transfer p grid hinj a S hS hδ hδ1 hmesh hgrid
    P M K u hM hK hw hLip).trans
  apply mul_le_mul_of_nonneg_left _ hM
  obtain ⟨t, ht⟩ := exists_coefficient_of_unit_box_value P hdeg x₀ hx₀ zero_lt_one hval
  have h := polynomial_sublevel_box_bound hN hd P hdeg (by norm_num : (1 : ℝ) ≤ 2)
    (add_pos_of_pos_of_nonneg hu (mul_nonneg hK hδ))
    (by positivity : (0 : ℝ) < 1 / (d + 1 : ℝ) ^ N) t ht
  simpa only [div_div_eq_mul_div, div_one] using h

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

variable {n N : ℕ}

noncomputable def embeddedMatrixDeterminantPolynomial
    (e : Fin n × Fin n ↪ Fin N) : MvPolynomial (Fin N) ℝ :=
  (coordinateMatrixPolynomial (fun i j => e (i,j))).det

noncomputable def embeddedMatrixIdentityPoint
    (e : Fin n × Fin n ↪ Fin N) (k : Fin N) : ℝ :=
  if ∃ i : Fin n, e (i,i) = k then 1 else 0

theorem embeddedMatrixIdentityPoint_entry (e : Fin n × Fin n ↪ Fin N) (a b : Fin n) :
    embeddedMatrixIdentityPoint e (e (a,b)) = if a = b then 1 else 0 := by
  have hdiag : (∃ i : Fin n, e (i,i) = e (a,b)) ↔ a = b := by
    constructor
    · rintro ⟨i,hi⟩
      have hh := e.injective hi
      exact (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
    · intro hab
      subst b
      exact ⟨a,rfl⟩
  simp only [embeddedMatrixIdentityPoint, hdiag]

theorem embeddedMatrixIdentityPoint_bound (e : Fin n × Fin n ↪ Fin N) (k : Fin N) :
    |embeddedMatrixIdentityPoint e k| ≤ 1 := by
  unfold embeddedMatrixIdentityPoint
  split_ifs <;> norm_num

theorem embeddedMatrixDeterminantPolynomial_eval
    (e : Fin n × Fin n ↪ Fin N) (x : Fin N → ℝ) :
    MvPolynomial.eval x (embeddedMatrixDeterminantPolynomial e) =
      Matrix.det (fun i j : Fin n => x (e (i,j))) :=
  coordinateMatrixPolynomial_eval _ _

theorem embeddedMatrixDeterminantPolynomial_degree
    (e : Fin n × Fin n ↪ Fin N) (k : Fin N) :
    (embeddedMatrixDeterminantPolynomial e).degreeOf k ≤ n := by
  simpa only [Fintype.card_fin, embeddedMatrixDeterminantPolynomial] using
    coordinateMatrixPolynomial_degree (fun i j => e (i,j)) k

theorem embeddedMatrixDeterminantPolynomial_totalDegree
    (e : Fin n × Fin n ↪ Fin N) :
    (embeddedMatrixDeterminantPolynomial e).totalDegree ≤ n := by
  simpa only [Fintype.card_fin, embeddedMatrixDeterminantPolynomial] using
    coordinateMatrixPolynomial_totalDegree (fun i j => e (i,j))

theorem embeddedMatrixDeterminantPolynomial_identity
    (e : Fin n × Fin n ↪ Fin N) :
    MvPolynomial.eval (embeddedMatrixIdentityPoint e) (embeddedMatrixDeterminantPolynomial e) = 1 := by
  rw [embeddedMatrixDeterminantPolynomial_eval]
  have he : (fun i j : Fin n => embeddedMatrixIdentityPoint e (e (i,j))) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simpa only [Matrix.one_apply] using embeddedMatrixIdentityPoint_entry e i j
  rw [he, Matrix.det_one]

noncomputable def embeddedMatrixDeterminantLip (n N : ℕ) : ℝ :=
  (N : ℝ) * ((n.factorial : ℝ) * ((n : ℝ) * 2 ^ n))

theorem embeddedMatrixDeterminantLip_nonneg (n N : ℕ) :
    0 ≤ embeddedMatrixDeterminantLip n N := by
  unfold embeddedMatrixDeterminantLip
  positivity

theorem embeddedMatrixDeterminantPolynomial_derivative
    (e : Fin n × Fin n ↪ Fin N) (x : Fin N → ℝ) (hx : ∀ j, |x j| ≤ 2) :
    ‖fderiv ℝ (fun x => MvPolynomial.eval x (embeddedMatrixDeterminantPolynomial e)) x‖ ≤
      embeddedMatrixDeterminantLip n N := by
  have h := polynomial_det_fderiv_norm_le
    (coordinateMatrixPolynomial (fun i j => e (i,j))) x
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
    (fun a b => by
      simpa only [coordinateMatrixPolynomial, MvPolynomial.eval_X] using hx (e (a,b)))
    (fun a b j => by
      simp only [coordinateMatrixPolynomial, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> norm_num)
  rw [polynomial_det_eval_function] at h
  simpa only [Fintype.card_fin, mul_one, embeddedMatrixDeterminantLip,
    embeddedMatrixDeterminantPolynomial] using h

theorem embeddedMatrixDeterminantPolynomial_lipschitz
    (e : Fin n × Fin n ↪ Fin N) (x y : Fin N → ℝ)
    (hx : ∀ j, |x j| ≤ 2) (hy : ∀ j, |y j| ≤ 2) :
    |MvPolynomial.eval x (embeddedMatrixDeterminantPolynomial e) -
      MvPolynomial.eval y (embeddedMatrixDeterminantPolynomial e)| ≤
      embeddedMatrixDeterminantLip n N * ‖x - y‖ := by
  let S : Set (Fin N → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)
  have hmem (z : Fin N → ℝ) : z ∈ S ↔ ∀ j, |z j| ≤ 2 := by
    simp only [S, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => (mvPolynomial_contDiff_eval (embeddedMatrixDeterminantPolynomial e)).differentiable
      (by norm_num) z)
    (fun z hz => embeddedMatrixDeterminantPolynomial_derivative e z ((hmem z).mp hz))
    (convex_Icc _ _) ((hmem y).mpr hy) ((hmem x).mpr hx)
  simpa only [Real.norm_eq_abs] using h

theorem embeddedMatrixDeterminantPolynomial_sublevel
    (e : Fin n × Fin n ↪ Fin N) (hn : 0 < n)
    (Ω : Set (Fin N → ℝ)) {R u : ℝ} (hR : 1 ≤ R)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ R) (hu : 0 < u) :
    volume.real (Ω ∩ {x | |MvPolynomial.eval x (embeddedMatrixDeterminantPolynomial e)| ≤ u}) ≤
      R ^ N * multivariateSublevelConstant N n *
        (u * (n + 1 : ℝ) ^ N) ^ (((N * n : ℕ) : ℝ)⁻¹) := by
  have hN : 0 < N := Nat.zero_lt_of_lt (e (⟨0,hn⟩,⟨0,hn⟩)).isLt
  have h := polynomial_sublevel_bound_of_value hN hn
    (embeddedMatrixDeterminantPolynomial e) (embeddedMatrixDeterminantPolynomial_degree e)
    Ω hR hΩ hu (by norm_num : (0 : ℝ) < 1)
    (embeddedMatrixIdentityPoint e) (embeddedMatrixIdentityPoint_bound e)
    (by rw [embeddedMatrixDeterminantPolynomial_identity]; norm_num)
  simpa only [div_one] using h

theorem embeddedMatrixDeterminantPolynomial_zero_eval
    (e : Fin 0 × Fin 0 ↪ Fin N) (x : Fin N → ℝ) :
    MvPolynomial.eval x (embeddedMatrixDeterminantPolynomial e) = 1 := by
  rw [embeddedMatrixDeterminantPolynomial_eval]
  exact Matrix.det_isEmpty

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.GowersFourierMultiplier
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem gowersNorm_mul_fourier (j : ℕ) (f : H → ℂ) (a : AddChar H ℂ → ℂ) :
    gowersNorm (j + 2) (fun x => f x * (∑ χ : AddChar H ℂ, a χ * χ x)) ≤
      (∑ χ : AddChar H ℂ, ‖a χ‖) * gowersNorm (j + 2) f := by
  simp only [Finset.mul_sum]
  apply (gowersNorm_sum (j + 1) _).trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ _
  have he : (fun x => f x * (a χ * χ x)) = (fun x => a χ * (χ x * f x)) := by
    funext x
    ring
  rw [he, gowersNorm_const_mul, gowersNorm_mul_character j χ f χ.map_add_eq_mul χ.norm_apply]

theorem gowersNorm_mul_convolution (j : ℕ) (f u v : H → ℂ) :
    gowersNorm (j + 2) (fun x => f x * finiteConvolution u v x) ≤
      (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff u χ * finiteFourierCoeff v χ‖) *
        gowersNorm (j + 2) f := by
  simp only [finiteConvolution_fourier]
  exact gowersNorm_mul_fourier j f _

theorem gowersNorm_mul_approximation (j : ℕ) (f u v : H → ℂ) {M ε : ℝ}
    (hε : 0 ≤ ε) (hf : ∀ x, ‖f x‖ ≤ 1) (huv : ∀ x, ‖u x - v x‖ ≤ 1)
    (herror : (𝔼 x, ‖u x - v x‖) ≤ ε ^ (2 ^ (j + 2)))
    (hmult : gowersNorm (j + 2) (fun x => f x * v x) ≤ M * gowersNorm (j + 2) f) :
    gowersNorm (j + 2) (fun x => f x * u x) ≤ M * gowersNorm (j + 2) f + ε := by
  let e := fun x => f x * (u x - v x)
  have heunit (x : H) : ‖e x‖ ≤ 1 := by
    simpa only [e, norm_mul, one_mul] using mul_le_mul (hf x) (huv x) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hepoint (x : H) : ‖e x‖ ≤ ‖u x - v x‖ := by
    simpa only [e, norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hf x) (norm_nonneg (u x - v x))
  have he : gowersNorm (j + 2) e ≤ ε :=
    gowersNorm_le_of_mean_norm_le_pow (j + 1) e heunit hε
      ((Finset.expect_le_expect (fun x _ => hepoint x)).trans herror)
  have hsplit : (fun x => f x * u x) = (fun x => f x * v x + e x) := by
    funext x
    dsimp [e]
    ring
  rw [hsplit]
  exact (gowersNorm_add (j + 1) _ _).trans (add_le_add hmult he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedCubeEquivTransport
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

@[simp] theorem cubeShift_false {j : ℕ} (hs : Fin j → A) :
    cubeShift hs (fun _ ↦ false) = 0 := by simp [cubeShift]

def cubeAxis {j : ℕ} (i : Fin j) : Fin j → Bool := fun k ↦ decide (k = i)

@[simp] theorem cubeShift_axis {j : ℕ} (hs : Fin j → A) (i : Fin j) :
    cubeShift hs (cubeAxis i) = hs i := by simp [cubeShift, cubeAxis]

theorem map_cubeShift (φ : A →+ B) {j : ℕ} (hs : Fin j → A) (ω : Fin j → Bool) :
    φ (cubeShift hs ω) = cubeShift (fun i ↦ φ (hs i)) ω := by
  simp only [cubeShift, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

def ReflectsPairSums (φ : A →+ B) (Q : Set A) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q,
    φ a + φ b = φ c + φ d → a + b = c + d

theorem ReflectsPairSums.injOn {φ : A →+ B} {Q : Set A}
    (hφ : ReflectsPairSums φ Q) : Set.InjOn φ Q := by
  intro a ha b hb he
  exact add_right_cancel (hφ a ha a ha b hb a ha (by rw [he]))

abbrev SupportedCube (j : ℕ) (Q : Set A) :=
  {p : (Fin j → A) × A // ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q}

theorem SupportedCube.base_mem {j : ℕ} {Q : Set A} (p : SupportedCube j Q) : p.val.2 ∈ Q := by
  simpa using p.property (fun _ ↦ false)

theorem SupportedCube.axis_mem {j : ℕ} {Q : Set A} (p : SupportedCube j Q) (i : Fin j) :
    p.val.2 + p.val.1 i ∈ Q := by
  simpa using p.property (cubeAxis i)

def SupportedCube.map (φ : A →+ B) {j : ℕ} {Q : Set A} (p : SupportedCube j Q) :
    SupportedCube j (φ '' Q) :=
  ⟨(fun i ↦ φ (p.val.1 i), φ p.val.2), fun ω ↦
    ⟨p.val.2 + cubeShift p.val.1 ω, p.property ω, by rw [map_add, map_cubeShift]⟩⟩

theorem SupportedCube.map_injective {φ : A →+ B} {Q : Set A}
    (hφ : Set.InjOn φ Q) (j : ℕ) :
    Function.Injective (SupportedCube.map φ : SupportedCube j Q → _) := by
  intro p q he
  have hb : φ p.val.2 = φ q.val.2 := congrArg (fun r ↦ r.val.2) he
  have hx : p.val.2 = q.val.2 := hφ p.base_mem q.base_mem hb
  have hh (i : Fin j) : φ (p.val.1 i) = φ (q.val.1 i) :=
    congrArg (fun r ↦ r.val.1 i) he
  have hi (i : Fin j) : p.val.1 i = q.val.1 i := by
    have hv := hφ (p.axis_mem i) (q.axis_mem i) (by simp only [map_add, hb, hh])
    rw [hx] at hv
    exact add_left_cancel hv
  apply Subtype.ext
  exact Prod.ext (funext hi) hx

theorem exists_lift_cube {φ : A →+ B} {Q : Set A} (hφ : ReflectsPairSums φ Q)
    (j : ℕ) (x : B) (hs : Fin j → B)
    (hQ : ∀ ω : Fin j → Bool, x + cubeShift hs ω ∈ φ '' Q) :
    ∃ a : A, ∃ ds : Fin j → A,
      (∀ ω : Fin j → Bool, a + cubeShift ds ω ∈ Q) ∧ φ a = x ∧ ∀ i, φ (ds i) = hs i := by
  induction j generalizing x with
  | zero =>
    obtain ⟨a, ha, he⟩ := hQ (fun _ ↦ false)
    refine ⟨a, (fun i ↦ Fin.elim0 i), ?_, ?_, fun i ↦ Fin.elim0 i⟩
    · intro ω
      simpa [cubeShift] using ha
    · simpa using he
  | succ j ih =>
    have hface : ∀ ω : Fin j → Bool, x + cubeShift (Fin.tail hs) ω ∈ φ '' Q := by
      intro ω
      have hv := hQ (Fin.cons false ω)
      rw [← Fin.cons_self_tail hs, cubeShift_cons_false] at hv
      exact hv
    obtain ⟨a, ds, hds, ha, hmap⟩ := ih x (Fin.tail hs) hface
    obtain ⟨b, hb, hbmap⟩ := hQ (Fin.cons true (fun _ ↦ false))
    rw [← Fin.cons_self_tail hs, cubeShift_cons_true, cubeShift_false, add_zero] at hbmap
    have hamem : a ∈ Q := by simpa using hds (fun _ ↦ false)
    have hdmap : φ (b - a) = hs 0 := by rw [map_sub, hbmap, ha]; abel
    refine ⟨a, Fin.cons (b - a) ds, ?_, ha, ?_⟩
    · intro ω
      rw [← Fin.cons_self_tail ω]
      cases hω : ω 0 with
      | false => simpa only [cubeShift_cons_false] using hds (Fin.tail ω)
      | true =>
        rw [cubeShift_cons_true]
        obtain ⟨c, hc, hcmap⟩ := hQ (Fin.cons true (Fin.tail ω))
        rw [← Fin.cons_self_tail hs, cubeShift_cons_true] at hcmap
        have hpair : (a + cubeShift ds (Fin.tail ω)) + b = c + a := by
          apply hφ _ (hds (Fin.tail ω)) b hb c hc a hamem
          simp only [map_add, map_cubeShift, hmap, hbmap, hcmap, ha]
          abel
        have he : a + (b - a + cubeShift ds (Fin.tail ω)) = c := by
          apply add_right_cancel (b := a)
          calc
            (a + (b - a + cubeShift ds (Fin.tail ω))) + a =
                (a + cubeShift ds (Fin.tail ω)) + b := by abel
            _ = c + a := hpair
        rwa [he]
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · exact hdmap
      · exact hmap k

theorem SupportedCube.map_surjective {φ : A →+ B} {Q : Set A}
    (hφ : ReflectsPairSums φ Q) (j : ℕ) :
    Function.Surjective (SupportedCube.map φ : SupportedCube j Q → _) := by
  intro p
  obtain ⟨a, ds, hds, ha, hmap⟩ := exists_lift_cube hφ j p.val.2 p.val.1 p.property
  refine ⟨⟨(ds, a), hds⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext (funext hmap) ha

noncomputable def supportedCubeEquiv {φ : A →+ B} {Q : Set A}
    (hφ : ReflectsPairSums φ Q) (j : ℕ) : SupportedCube j Q ≃ SupportedCube j (φ '' Q) :=
  Equiv.ofBijective (SupportedCube.map φ) ⟨SupportedCube.map_injective hφ.injOn j,
    SupportedCube.map_surjective hφ j⟩

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A : Type*} [AddCommGroup A]

def SupportedCube.points {j : ℕ} {Q : Set A} (p : SupportedCube j Q) : Q × (Fin j → Q) :=
  (⟨p.val.2, p.base_mem⟩, fun i ↦ ⟨p.val.2 + p.val.1 i, p.axis_mem i⟩)

theorem SupportedCube.points_injective (j : ℕ) (Q : Set A) :
    Function.Injective (SupportedCube.points : SupportedCube j Q → _) := by
  intro p q he
  have hx : p.val.2 = q.val.2 := congrArg (fun r ↦ r.1.val) he
  have hd (i : Fin j) : p.val.1 i = q.val.1 i := by
    have hi : p.val.2 + p.val.1 i = q.val.2 + q.val.1 i :=
      congrArg (fun r ↦ (r.2 i).val) he
    rw [hx] at hi
    exact add_left_cancel hi
  apply Subtype.ext
  exact Prod.ext (funext hd) hx

instance supportedCubeFinite (j : ℕ) (Q : Set A) [Finite Q] : Finite (SupportedCube j Q) :=
  Finite.of_injective SupportedCube.points (SupportedCube.points_injective j Q)

noncomputable instance supportedCubeFintype (j : ℕ) (Q : Set A) [Finite Q] :
    Fintype (SupportedCube j Q) := Fintype.ofFinite _

noncomputable def supportedCubeSum (j : ℕ) (Q : Set A) [Finite Q]
    (F : (Fin j → Bool) → A → ℂ) : ℂ :=
  ∑ p : SupportedCube j Q, mixedCubeProduct F p.val.1 p.val.2

section FiniteAmbient

variable [Fintype A] [DecidableEq A]

noncomputable def supportedCubeFinsetEquiv (j : ℕ) (Q : Finset A) :
    SupportedCube j (Q : Set A) ≃ (groupCubeSet j Q) :=
  Equiv.subtypeEquivRight (fun p ↦ by simp [groupCubeSet])

theorem card_supportedCube (j : ℕ) (Q : Finset A) :
    Nat.card (SupportedCube j (Q : Set A)) = groupCubeCount j Q := by
  rw [Nat.card_congr (supportedCubeFinsetEquiv j Q), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem supportedCubeSum_eq_sum (j : ℕ) (Q : Finset A) (F : (Fin j → Bool) → A → ℂ) :
    supportedCubeSum j (Q : Set A) F =
      ∑ p ∈ groupCubeSet j Q, mixedCubeProduct F p.1 p.2 := by
  exact (Finset.sum_subtype (groupCubeSet j Q) (fun p ↦ by simp [groupCubeSet])
    (fun p ↦ mixedCubeProduct F p.1 p.2)).symm

omit [Fintype A] in
theorem mixedCubeProduct_restrictTo {j : ℕ} (Q : Finset A)
    (F : (Fin j → Bool) → A → ℂ) (hs : Fin j → A) (x : A) :
    mixedCubeProduct (fun ω ↦ restrictTo Q (F ω)) hs x =
      if ∀ ω : Fin j → Bool, x + cubeShift hs ω ∈ Q then mixedCubeProduct F hs x else 0 := by
  classical
  by_cases hall : ∀ ω : Fin j → Bool, x + cubeShift hs ω ∈ Q
  · rw [ite_eq_left hall]
    unfold mixedCubeProduct
    apply Finset.prod_congr rfl
    intro ω hω
    simp only [restrictTo, ite_eq_left (hall ω)]
  · rw [ite_eq_right hall]
    obtain ⟨ω, hω⟩ := not_forall.mp hall
    unfold mixedCubeProduct
    apply Finset.prod_eq_zero (Finset.mem_univ ω)
    simp only [restrictTo, ite_eq_right hω, map_zero]

theorem mixedGowersMoment_restrict_eq_supportedCubeSum (j : ℕ) (Q : Finset A)
    (F : (Fin j → Bool) → A → ℂ) :
    mixedGowersMoment j (fun ω ↦ restrictTo Q (F ω)) =
      supportedCubeSum j (Q : Set A) F / (Fintype.card A : ℂ) ^ (j + 1) := by
  classical
  rw [mixedGowersMoment_eq_expect_cube]
  simp_rw [mixedCubeProduct_restrictTo]
  rw [← Finset.expect_product', Finset.univ_product_univ,
    Fintype.expect_eq_sum_div_card, supportedCubeSum_eq_sum]
  have hc : (Fintype.card ((Fin j → A) × A) : ℂ) = (Fintype.card A : ℂ) ^ (j + 1) := by
    simp [pow_succ]
  rw [hc]
  congr 1
  simp [groupCubeSet, Finset.sum_filter]

end FiniteAmbient

variable [DecidableEq A]

theorem supportedCubeSum_eq_tsum (j : ℕ) (Q : Finset A) (F : (Fin j → Bool) → A → ℂ) :
    supportedCubeSum j (Q : Set A) F =
      ∑' p : (Fin j → A) × A, mixedCubeProduct (fun ω ↦ restrictTo Q (F ω)) p.1 p.2 := by
  classical
  unfold supportedCubeSum
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  change (∑' b : {p : (Fin j → A) × A // ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q},
    mixedCubeProduct F b.val.1 b.val.2) = _
  calc
    _ = ∑' p : (Fin j → A) × A,
        if ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q then
          mixedCubeProduct F p.1 p.2 else 0 := by
      convert! (tsum_subtype
        {p : (Fin j → A) × A | ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q}
        (fun p ↦ mixedCubeProduct F p.1 p.2)) using 1
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = _ := tsum_congr (fun p ↦ (mixedCubeProduct_restrictTo Q F p.1 p.2).symm)

omit [DecidableEq A] in
theorem card_supportedCube_le (j : ℕ) (Q : Finset A) :
    Nat.card (SupportedCube j (Q : Set A)) ≤ Q.card ^ (j + 1) := by
  have h := Nat.card_le_card_of_injective SupportedCube.points
    (SupportedCube.points_injective j (Q : Set A))
  simpa [Nat.card_eq_fintype_card, pow_succ, mul_comm] using h

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def imageExtension (φ : A →+ B) (Q : Finset A) (f : A → ℂ) : B → ℂ := by
  classical
  exact fun y ↦ ∑ a ∈ Q, if φ a = y then f a else 0

theorem imageExtension_apply {φ : A →+ B} {Q : Finset A} (hi : Set.InjOn φ (Q : Set A))
    (f : A → ℂ) {a : A} (ha : a ∈ Q) : imageExtension φ Q f (φ a) = f a := by
  classical
  unfold imageExtension
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact ite_eq_right (fun he ↦ hba (hi hb ha he))
  · intro hna
    exact (hna ha).elim

theorem imageExtension_eq_zero {φ : A →+ B} {Q : Finset A} (f : A → ℂ) {y : B}
    (hy : y ∉ φ '' (Q : Set A)) : imageExtension φ Q f y = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a ha
  exact ite_eq_right (fun he ↦ hy ⟨a, ha, he⟩)

theorem mixedCubeProduct_imageExtension {φ : A →+ B} {Q : Finset A}
    (hi : Set.InjOn φ (Q : Set A)) {j : ℕ} (F : (Fin j → Bool) → A → ℂ)
    (p : SupportedCube j (Q : Set A)) :
    mixedCubeProduct (fun ω ↦ imageExtension φ Q (F ω))
      (fun i ↦ φ (p.val.1 i)) (φ p.val.2) = mixedCubeProduct F p.val.1 p.val.2 := by
  unfold mixedCubeProduct
  apply Finset.prod_congr rfl
  intro ω hω
  rw [← map_cubeShift, ← map_add]
  exact congrArg (conjugationPower (booleanWeight ω))
    (imageExtension_apply hi (F ω) (p.property ω))

variable [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem restrictTo_imageExtension (φ : A →+ B) (Q : Finset A) (f : A → ℂ) :
    restrictTo (Q.image φ) (imageExtension φ Q f) = imageExtension φ Q f := by
  classical
  funext y
  by_cases hy : y ∈ Q.image φ
  · simp only [restrictTo, ite_eq_left hy]
  · rw [restrictTo, ite_eq_right hy]
    exact (imageExtension_eq_zero f (by
      rintro ⟨a, ha, he⟩
      exact hy (Finset.mem_image.mpr ⟨a, ha, he⟩))).symm

omit [Fintype B] [DecidableEq B] in
theorem supportedCubeSum_imageExtension {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (F : (Fin j → Bool) → A → ℂ) :
    supportedCubeSum j (φ '' (Q : Set A)) (fun ω ↦ imageExtension φ Q (F ω)) =
      supportedCubeSum j (Q : Set A) F := by
  classical
  symm
  apply Fintype.sum_equiv (supportedCubeEquiv hφ j)
  intro p
  exact (mixedCubeProduct_imageExtension hφ.injOn F p).symm

theorem mixedGowersMoment_imageExtension {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (F : (Fin j → Bool) → A → ℂ) :
    mixedGowersMoment j (fun ω ↦ imageExtension φ Q (F ω)) =
      supportedCubeSum j (Q : Set A) F / (Fintype.card B : ℂ) ^ (j + 1) := by
  classical
  have hr : (fun ω ↦ imageExtension φ Q (F ω)) =
      (fun ω ↦ restrictTo (Q.image φ) (imageExtension φ Q (F ω))) := by
    funext ω
    exact (restrictTo_imageExtension φ Q (F ω)).symm
  rw [hr, mixedGowersMoment_restrict_eq_supportedCubeSum]
  simp only [Finset.coe_image, supportedCubeSum_imageExtension hφ]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

def cubeDifferenceSupport (Q : Finset A) : Finset A :=
  (Q ×ˢ Q).image (fun p ↦ p.2 - p.1)

theorem mem_cubeDifferenceSupport (Q : Finset A) (h : A) :
    h ∈ cubeDifferenceSupport Q ↔ (derivativeSupport Q h).Nonempty := by
  constructor
  · intro hh
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    simpa using hy
  · rintro ⟨x, hx⟩
    obtain ⟨hx, hxh⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨(x, x + h), Finset.mem_product.mpr ⟨hx, hxh⟩, by simp⟩

theorem SupportedCube.first_mem_difference {j : ℕ} {Q : Finset A}
    (p : SupportedCube (j + 1) (Q : Set A)) : p.val.1 0 ∈ cubeDifferenceSupport Q :=
  Finset.mem_image.mpr ⟨(p.val.2, p.val.2 + p.val.1 0),
    Finset.mem_product.mpr ⟨p.base_mem, p.axis_mem 0⟩, by simp⟩

def SupportedCube.tail {j : ℕ} {Q : Finset A} (p : SupportedCube (j + 1) (Q : Set A)) :
    SupportedCube j (derivativeSupport Q (p.val.1 0) : Set A) := by
  refine ⟨(Fin.tail p.val.1, p.val.2), ?_⟩
  intro ω
  apply Finset.mem_filter.mpr
  have hfalse := p.property (Fin.cons false ω)
  have htrue := p.property (Fin.cons true ω)
  rw [← Fin.cons_self_tail p.val.1, cubeShift_cons_false] at hfalse
  rw [← Fin.cons_self_tail p.val.1, cubeShift_cons_true] at htrue
  exact ⟨hfalse, by simpa only [Finset.mem_coe, add_assoc, add_left_comm, add_comm] using htrue⟩

def SupportedCube.cons {j : ℕ} {Q : Finset A} (h : A)
    (p : SupportedCube j (derivativeSupport Q h : Set A)) : SupportedCube (j + 1) (Q : Set A) := by
  refine ⟨(Fin.cons h p.val.1, p.val.2), ?_⟩
  intro ω
  obtain ⟨hfalse, htrue⟩ := Finset.mem_filter.mp (p.property (Fin.tail ω))
  rw [← Fin.cons_self_tail ω]
  cases ω 0 with
  | false => simpa only [Finset.mem_coe, cubeShift_cons_false] using hfalse
  | true => simpa only [Finset.mem_coe, cubeShift_cons_true, add_assoc, add_left_comm, add_comm] using htrue

def supportedCubeDerivativeEquiv (j : ℕ) (Q : Finset A) :
    SupportedCube (j + 1) (Q : Set A) ≃
      Σ h : cubeDifferenceSupport Q, SupportedCube j (derivativeSupport Q h.val : Set A) where
  toFun p := ⟨⟨p.val.1 0, p.first_mem_difference⟩, p.tail⟩
  invFun p := p.2.cons p.1.val
  left_inv p := by
    apply Subtype.ext
    change (Fin.cons (p.val.1 0) (Fin.tail p.val.1), p.val.2) = p.val
    rw [Fin.cons_self_tail]
  right_inv p := by
    rcases p with ⟨h, p⟩
    rfl

theorem card_supportedCube_succ (j : ℕ) (Q : Finset A) :
    Nat.card (SupportedCube (j + 1) (Q : Set A)) =
      ∑ h ∈ cubeDifferenceSupport Q, Nat.card (SupportedCube j (derivativeSupport Q h : Set A)) := by
  rw [Nat.card_congr (supportedCubeDerivativeEquiv j Q)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_coe_sort (cubeDifferenceSupport Q)
    (fun h ↦ Fintype.card (SupportedCube j (derivativeSupport Q h : Set A)))

theorem supportedCubeSum_derivative (j : ℕ) (Q : Finset A)
    (F : (Fin (j + 1) → Bool) → A → ℂ) :
    supportedCubeSum (j + 1) (Q : Set A) F =
      ∑ h ∈ cubeDifferenceSupport Q, supportedCubeSum j (derivativeSupport Q h : Set A)
        (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h) := by
  let he := (supportedCubeDerivativeEquiv j Q).symm
  calc
    _ = ∑ p : Σ h : cubeDifferenceSupport Q,
        SupportedCube j (derivativeSupport Q h.val : Set A),
        mixedCubeProduct F (Fin.cons p.1.val p.2.val.1) p.2.val.2 := by
      symm
      apply Fintype.sum_equiv he
      intro p
      rfl
    _ = _ := by
      simp only [Fintype.sum_sigma, mixedCubeProduct_cons,
        ← mixedCubeProduct_crossDerivative, supportedCubeSum]
      exact Finset.sum_coe_sort (cubeDifferenceSupport Q)
        (fun h ↦ supportedCubeSum j (derivativeSupport Q h : Set A)
          (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def finiteSupportGowersNorm (j : ℕ) (Q : Finset A) (f : A → ℂ) : ℝ :=
  ((supportedCubeSum j (Q : Set A) (fun _ ↦ f)).re /
    Nat.card (SupportedCube j (Q : Set A))) ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem supportedCubeSum_one (j : ℕ) (Q : Finset A) :
    supportedCubeSum j (Q : Set A) (fun _ _ ↦ 1) =
      (Nat.card (SupportedCube j (Q : Set A)) : ℂ) := by
  classical
  simp [supportedCubeSum, mixedCubeProduct, Nat.card_eq_fintype_card]

theorem finiteSupportGowersNorm_one (j : ℕ) {Q : Finset A} (hQ : Q.Nonempty) :
    finiteSupportGowersNorm j Q (fun _ ↦ 1) = 1 := by
  classical
  obtain ⟨a, ha⟩ := hQ
  let : Nonempty (SupportedCube j (Q : Set A)) :=
    ⟨⟨((fun _ ↦ 0), a), fun ω ↦ by simpa [cubeShift] using ha⟩⟩
  have hcard : (Nat.card (SupportedCube j (Q : Set A)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  simp only [finiteSupportGowersNorm, supportedCubeSum_one, Complex.natCast_re,
    div_self hcard, Real.one_rpow]

theorem imageExtension_add (φ : A →+ B) (Q : Finset A) (f g : A → ℂ) :
    imageExtension φ Q (fun x ↦ f x + g x) =
      (fun y ↦ imageExtension φ Q f y + imageExtension φ Q g y) := by
  classical
  funext y
  simp only [imageExtension, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

variable [Fintype B] [DecidableEq B]

theorem card_supportedCube_image {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) :
    Nat.card (SupportedCube j (Q : Set A)) = groupCubeCount j (Q.image φ) := by
  classical
  rw [Nat.card_congr (supportedCubeEquiv hφ j)]
  simpa only [Finset.coe_image] using card_supportedCube j (Q.image φ)

theorem gowersMoment_imageExtension_re {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    (gowersMoment j (imageExtension φ Q f)).re =
      (supportedCubeSum j (Q : Set A) (fun _ ↦ f)).re /
        (Fintype.card B : ℝ) ^ (j + 1) := by
  have hm := congrArg Complex.re (mixedGowersMoment_imageExtension hφ j (fun _ ↦ f))
  simpa only [mixedGowersMoment_const, ← Nat.cast_pow, Complex.div_natCast_re] using hm

theorem restrictedGowersNorm_imageExtension_pow {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    restrictedGowersNorm (j + 1) (Q.image φ) (imageExtension φ Q f) ^ (2 ^ (j + 1)) =
      (supportedCubeSum (j + 1) (Q : Set A) (fun _ ↦ f)).re /
        Nat.card (SupportedCube (j + 1) (Q : Set A)) := by
  simp only [restrictedGowersNorm, div_pow, gowersNorm_pow,
    restrictTo_imageExtension, gowersMoment_imageExtension_re hφ, gowersMoment_indicator_re]
  rw [← card_supportedCube_image hφ]
  exact div_div_div_cancel_right₀
    (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card B : ℝ) ≠ 0)) _ _

theorem finiteSupportGowersNorm_eq_restricted {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    finiteSupportGowersNorm (j + 1) Q f =
      restrictedGowersNorm (j + 1) (Q.image φ) (imageExtension φ Q f) := by
  unfold finiteSupportGowersNorm
  rw [← restrictedGowersNorm_imageExtension_pow hφ]
  exact Real.pow_rpow_inv_natCast (restrictedGowersNorm_nonneg j _ _)
    (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))

theorem finiteSupportGowersNorm_add_of_embedding {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f g : A → ℂ) :
    finiteSupportGowersNorm (j + 1) Q (fun x ↦ f x + g x) ≤
      finiteSupportGowersNorm (j + 1) Q f + finiteSupportGowersNorm (j + 1) Q g := by
  simp only [finiteSupportGowersNorm_eq_restricted hφ, imageExtension_add]
  exact restrictedGowersNorm_add j _ _ _

theorem norm_supportedCubeSum_le_of_embedding {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (F : (Fin (j + 1) → Bool) → A → ℂ) :
    ‖supportedCubeSum (j + 1) (Q : Set A) F‖ /
        Nat.card (SupportedCube (j + 1) (Q : Set A)) ≤
      ∏ ω, finiteSupportGowersNorm (j + 1) Q (F ω) := by
  have h := norm_mixedGowersMoment_restrict_le j (Q.image φ)
    (fun ω ↦ imageExtension φ Q (F ω))
  simp only [restrictTo_imageExtension, mixedGowersMoment_imageExtension hφ,
    norm_div, norm_pow, Complex.norm_natCast, gowersMoment_indicator_re,
    ← card_supportedCube_image hφ, ← finiteSupportGowersNorm_eq_restricted hφ] at h
  rwa [div_div_div_cancel_right₀
    (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card B : ℝ) ≠ 0))] at h

theorem finiteSupportGowersNorm_ambient_comparison {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    gowersNorm (j + 1) (imageExtension φ Q f) ^ (2 ^ (j + 1)) =
      ((Nat.card (SupportedCube (j + 1) (Q : Set A)) : ℝ) /
        (Fintype.card B : ℝ) ^ (j + 2)) * finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) := by
  have h := gowersNorm_restrict_cubeCount j (Q.image φ) (imageExtension φ Q f)
  simpa only [restrictTo_imageExtension, ← card_supportedCube_image hφ,
    ← finiteSupportGowersNorm_eq_restricted hφ] using h

theorem finiteSupportGowersNorm_degree_one_of_embedding {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (hQ : Q.Nonempty) (f : A → ℂ) :
    finiteSupportGowersNorm 1 Q f = ‖𝔼 x ∈ Q, f x‖ := by
  classical
  rw [finiteSupportGowersNorm_eq_restricted hφ 0,
    restrictedGowersNorm_degree_one (hQ.image φ)]
  simp only [Finset.expect_eq_sum_div_card]
  rw [Finset.card_image_of_injOn hφ.injOn, Finset.sum_image]
  · congr 2
    apply Finset.sum_congr rfl
    intro x hx
    exact imageExtension_apply hφ.injOn f hx
  · exact hφ.injOn

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem ReflectsPairSums.mono {φ : A →+ B} {Q R : Set A}
    (hφ : ReflectsPairSums φ Q) (hRQ : R ⊆ Q) : ReflectsPairSums φ R := by
  intro a ha b hb c hc d hd he
  exact hφ a (hRQ ha) b (hRQ hb) c (hRQ hc) d (hRQ hd) he

theorem card_supportedCube_pos (j : ℕ) {Q : Finset A} (hQ : Q.Nonempty) :
    0 < Nat.card (SupportedCube j (Q : Set A)) := by
  obtain ⟨a, ha⟩ := hQ
  let : Nonempty (SupportedCube j (Q : Set A)) :=
    ⟨⟨((fun _ ↦ 0), a), fun ω ↦ by simpa [cubeShift] using ha⟩⟩
  exact Nat.card_pos

variable [DecidableEq A]

theorem sum_supportedCube_weights (j : ℕ) {Q : Finset A} (hQ : Q.Nonempty) :
    (∑ h ∈ cubeDifferenceSupport Q,
      (Nat.card (SupportedCube j (derivativeSupport Q h : Set A)) : ℝ) /
        Nat.card (SupportedCube (j + 1) (Q : Set A))) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_supportedCube_succ]
  exact div_self (by exact_mod_cast (card_supportedCube_pos (j + 1) hQ).ne')

variable [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
theorem finiteSupportGowersNorm_pow_mul_count {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (hQ : Q.Nonempty) (j : ℕ) (f : A → ℂ) :
    (Nat.card (SupportedCube (j + 1) (Q : Set A)) : ℝ) *
        finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) =
      (supportedCubeSum (j + 1) (Q : Set A) (fun _ ↦ f)).re := by
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  have hC : (Nat.card (SupportedCube (j + 1) (Q : Set A)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_supportedCube_pos (j + 1) hQ).ne'
  field_simp

theorem finiteSupportGowersNorm_derivative_mul_count {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (hQ : Q.Nonempty) (j : ℕ) (f : A → ℂ) :
    (Nat.card (SupportedCube (j + 2) (Q : Set A)) : ℝ) *
        finiteSupportGowersNorm (j + 2) Q f ^ (2 ^ (j + 2)) =
      ∑ h ∈ cubeDifferenceSupport Q,
        (Nat.card (SupportedCube (j + 1) (derivativeSupport Q h : Set A)) : ℝ) *
          finiteSupportGowersNorm (j + 1) (derivativeSupport Q h)
            (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
  rw [finiteSupportGowersNorm_pow_mul_count hφ hQ]
  have he := congrArg Complex.re (supportedCubeSum_derivative (j + 1) Q (fun _ ↦ f))
  simp only [crossDerivative_self, Complex.re_sum] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro h hh
  have hφh : ReflectsPairSums φ (derivativeSupport Q h : Set A) :=
    hφ.mono (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  exact (finiteSupportGowersNorm_pow_mul_count hφh
    ((mem_cubeDifferenceSupport Q h).mp hh) j (multiplicativeDerivative f h)).symm

theorem finiteSupportGowersNorm_derivative {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (hQ : Q.Nonempty) (j : ℕ) (f : A → ℂ) :
    finiteSupportGowersNorm (j + 2) Q f ^ (2 ^ (j + 2)) =
      ∑ h ∈ cubeDifferenceSupport Q,
        ((Nat.card (SupportedCube (j + 1) (derivativeSupport Q h : Set A)) : ℝ) /
          Nat.card (SupportedCube (j + 2) (Q : Set A))) *
          finiteSupportGowersNorm (j + 1) (derivativeSupport Q h)
            (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
  have hC : (Nat.card (SupportedCube (j + 2) (Q : Set A)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_supportedCube_pos (j + 2) hQ).ne'
  calc
    _ = ((Nat.card (SupportedCube (j + 2) (Q : Set A)) : ℝ) *
        finiteSupportGowersNorm (j + 2) Q f ^ (2 ^ (j + 2))) /
          Nat.card (SupportedCube (j + 2) (Q : Set A)) := by field_simp
    _ = _ := by
      rw [finiteSupportGowersNorm_derivative_mul_count hφ hQ, Finset.sum_div]
      simp only [div_mul_eq_mul_div]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem supportedCubeSum_congr_on (j : ℕ) (Q : Finset A)
    (F G : (Fin j → Bool) → A → ℂ) (h : ∀ ω x, x ∈ Q → F ω x = G ω x) :
    supportedCubeSum j (Q : Set A) F = supportedCubeSum j (Q : Set A) G := by
  unfold supportedCubeSum
  apply Finset.sum_congr rfl
  intro p _
  unfold mixedCubeProduct
  apply Finset.prod_congr rfl
  intro ω _
  rw [h ω _ (p.property ω)]

theorem finiteSupportGowersNorm_congr_on (j : ℕ) (Q : Finset A) (f g : A → ℂ)
    (h : ∀ x ∈ Q, f x = g x) : finiteSupportGowersNorm j Q f = finiteSupportGowersNorm j Q g := by
  unfold finiteSupportGowersNorm
  rw [supportedCubeSum_congr_on j Q (fun _ => f) (fun _ => g) (fun _ => h)]

theorem reflectsPairSums_of_addEquiv (e : A ≃+ B) (Q : Set A) :
    ReflectsPairSums e.toAddMonoidHom Q := by
  intro a ha b hb c hc d hd he
  change e a + e b = e c + e d at he
  apply e.injective
  exact (map_add e a b).trans (he.trans (map_add e c d).symm)

theorem card_supportedCube_image_eq [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) :
    Nat.card (SupportedCube j (Q.image φ : Set B)) = Nat.card (SupportedCube j (Q : Set A)) := by
  simpa only [Finset.coe_image] using (Nat.card_congr (supportedCubeEquiv hφ j)).symm

theorem finiteSupportGowersNorm_imageExtension [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    finiteSupportGowersNorm j (Q.image φ) (imageExtension φ Q f) = finiteSupportGowersNorm j Q f := by
  unfold finiteSupportGowersNorm
  rw [card_supportedCube_image_eq hφ]
  simp only [Finset.coe_image, supportedCubeSum_imageExtension hφ]

theorem finiteSupportGowersNorm_addEquiv [DecidableEq B] (e : A ≃+ B)
    (j : ℕ) (Q : Finset A) (f : B → ℂ) :
    finiteSupportGowersNorm j (Q.image e) f = finiteSupportGowersNorm j Q (fun x => f (e x)) := by
  have hφ := reflectsPairSums_of_addEquiv e (Q : Set A)
  calc
    _ = finiteSupportGowersNorm j (Q.image e) (imageExtension e.toAddMonoidHom Q (fun x => f (e x))) := by
      apply finiteSupportGowersNorm_congr_on
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (imageExtension_apply hφ.injOn (fun x => f (e x)) hx).symm
    _ = _ := finiteSupportGowersNorm_imageExtension hφ j _

theorem finiteCorrelation_addEquiv [DecidableEq B] (e : A ≃+ B)
    (Q : Finset A) (f g : B → ℂ) :
    finiteCorrelation (Q.image e) f g = finiteCorrelation Q (fun x => f (e x)) (fun x => g (e x)) := by
  unfold finiteCorrelation
  exact Finset.expect_image e.injective.injOn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.TranslatedMixtureL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def pivotOutputDensity (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (v : I → ℝ) : ℝ := ∫ y, pivotDensityPullback A B f (y, v)

omit [Fintype I] in
theorem pivotOutputDensity_formula (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℝ) :
    pivotOutputDensity A B f v = inverseJacobian A * ∫ y, f (y, A.symm (v - B y)) := by
  exact integral_const_mul _ _

theorem pivotOutputDensity_measurable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Measurable f) : Measurable (pivotOutputDensity A B f) :=
  (pivotDensityPullback_measurable A B hf).stronglyMeasurable.integral_prod_left'.measurable

omit [Fintype I] in
theorem pivotOutputDensity_nonneg (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : ∀ p, 0 ≤ f p) (v : I → ℝ) : 0 ≤ pivotOutputDensity A B f v :=
  integral_nonneg fun _ => mul_nonneg (inverseJacobian_pos A).le (hf _)

theorem pivotOutputDensity_integrable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Integrable f) : Integrable (pivotOutputDensity A B f) :=
  (pivotDensityPullback_integrable A B hf).integral_prod_right

theorem pivotOutputDensity_integral (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Integrable f) : (∫ v, pivotOutputDensity A B f v) = ∫ p, f p := by
  unfold pivotOutputDensity
  rw [← integral_prod_symm _ (pivotDensityPullback_integrable A B hf)]
  exact pivotDensityPullback_integral A B f

theorem pivotOutputDensity_test_integral (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Integrable f) (φ : (I → ℝ) → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ v, ‖φ v‖ ≤ C) :
    (∫ v, pivotOutputDensity A B f v * φ v) =
      ∫ p, f p * φ (A p.2 + B p.1) := by
  have hi : Integrable (fun p : (J → ℝ) × (I → ℝ) => pivotDensityPullback A B f p * φ p.2) :=
    (pivotDensityPullback_integrable A B hf).mul_bdd
      (hφ.comp measurable_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun p => hC p.2)
  calc
    _ = ∫ v, ∫ y, pivotDensityPullback A B f (y, v) * φ v := by
      apply integral_congr_ae
      filter_upwards [] with v
      exact (integral_mul_const _ _).symm
    _ = ∫ p : (J → ℝ) × (I → ℝ), pivotDensityPullback A B f p * φ p.2 :=
      (integral_prod_symm _ hi).symm
    _ = _ := pivotDensityPullback_test_integral A B f (fun p => φ p.2)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J]

theorem pivotOutputDensity_l1_contract
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f g : (J → ℝ) × (I → ℝ) → ℝ) (hf : Integrable f) (hg : Integrable g) :
    (∫ v, |pivotOutputDensity A B f v - pivotOutputDensity A B g v|) ≤ ∫ p, |f p - g p| := by
  have hF := pivotDensityPullback_integrable A B hf
  have hG := pivotDensityPullback_integrable A B hg
  have he := densityMixture_l1_le (volume : Measure (J → ℝ)) (volume : Measure (I → ℝ))
    (fun y v => pivotDensityPullback A B f (y, v))
    (fun y v => pivotDensityPullback A B g (y, v)) hF hG
  change (∫ v, ‖pivotOutputDensity A B f v - pivotOutputDensity A B g v‖) ≤ _ at he
  have hdiff : Integrable (fun p => ‖pivotDensityPullback A B f p - pivotDensityPullback A B g p‖) :=
    (hF.sub hG).norm
  rw [← integral_prod _ hdiff] at he
  have hnorm : (fun p => ‖pivotDensityPullback A B f p - pivotDensityPullback A B g p‖) =
      pivotDensityPullback A B (fun p => |f p - g p|) := by
    funext p
    simp only [pivotDensityPullback, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inverseJacobian_pos A)]
  rw [hnorm] at he
  change (∫ v, ‖pivotOutputDensity A B f v - pivotOutputDensity A B g v‖) ≤
    ∫ p, pivotDensityPullback A B (fun p => |f p - g p|) p at he
  rw [pivotDensityPullback_integral] at he
  simpa only [Real.norm_eq_abs] using he

omit [Fintype I] in
theorem pivotOutputDensity_translate
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f : (J → ℝ) × (I → ℝ) → ℝ) (v z : I → ℝ) :
    pivotOutputDensity A B f (v + z) =
      pivotOutputDensity A B (fun p => f (p + (0, A.symm z))) v := by
  rw [pivotOutputDensity_formula, pivotOutputDensity_formula]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  have harg : v + z - B y = (v - B y) + z := by abel
  change f (y, A.symm (v + z - B y)) = f (y + 0, A.symm (v - B y) + A.symm z)
  rw [harg, map_add, add_zero]

theorem pivotOutputDensity_translation_l1
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf : Integrable f) (a b : I → ℝ) :
    (∫ v, |pivotOutputDensity A B f (v + a) - pivotOutputDensity A B f (v + b)|) ≤
      ∫ p, |f (p + (0, A.symm a)) - f (p + (0, A.symm b))| := by
  simp_rw [pivotOutputDensity_translate]
  let : (volume : Measure ((J → ℝ) × (I → ℝ))).IsAddRightInvariant := by
    change (Measure.prod (volume : Measure (J → ℝ)) (volume : Measure (I → ℝ))).IsAddRightInvariant
    infer_instance
  exact pivotOutputDensity_l1_contract A B _ _ (hf.comp_add_right _) (hf.comp_add_right _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem pivotOutputDensity_law {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} (hf : Integrable f) (hf0 : ∀ p, 0 ≤ f p) :
    Measure.map (fun p => A p.2 + B p.1) (realDensityMeasure volume f) =
      realDensityMeasure volume (pivotOutputDensity A B f) := by
  have hm : Measurable (fun p : (J → ℝ) × (I → ℝ) => A p.2 + B p.1) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, realDensityMeasure_apply volume f hf hf0 (hm hs),
    realDensityMeasure_apply volume _ (pivotOutputDensity_integrable A B hf)
      (pivotOutputDensity_nonneg A B hf0) hs]
  congr 1
  have h := pivotOutputDensity_test_integral A B hf (s.indicator (fun _ => 1))
    (measurable_const.indicator hs) (C := 1) (fun x => by
      by_cases hx : x ∈ s <;> simp [hx])
  have hl (v : I → ℝ) :
      pivotOutputDensity A B f v * s.indicator (fun _ => 1) v =
        s.indicator (pivotOutputDensity A B f) v := by
    by_cases hv : v ∈ s <;> simp [hv]
  have hr (p : (J → ℝ) × (I → ℝ)) :
      f p * s.indicator (fun _ => 1) (A p.2 + B p.1) =
        ((fun p : (J → ℝ) × (I → ℝ) => A p.2 + B p.1) ⁻¹' s).indicator f p := by
    by_cases hp : A p.2 + B p.1 ∈ s <;> simp [hp]
  simp_rw [hl, hr] at h
  rw [integral_indicator hs, integral_indicator (hm hs)] at h
  exact h.symm

theorem pivotOutputDensity_probability {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} (hf : Integrable f) (hf0 : ∀ p, 0 ≤ f p)
    (hmass : (∫ p, f p) = 1) :
    IsProbabilityMeasure (realDensityMeasure volume (pivotOutputDensity A B f)) :=
  realDensityMeasure_probability volume _ (pivotOutputDensity_integrable A B hf)
    (pivotOutputDensity_nonneg A B hf0) ((pivotOutputDensity_integral A B hf).trans hmass)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem pivotOutputDensity_input_translate {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f : (J → ℝ) × (I → ℝ) → ℝ) (a : (J → ℝ) × (I → ℝ)) (v : I → ℝ) :
    pivotOutputDensity A B (fun p => f (p - a)) v =
      pivotOutputDensity A B f (v - (A a.2 + B a.1)) := by
  rw [pivotOutputDensity_formula, pivotOutputDensity_formula]
  congr 1
  let g := fun y => f (y, A.symm (v - (A a.2 + B a.1) - B y))
  calc
    _ = ∫ y, g (y - a.1) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have harg : v - (A a.2 + B a.1) - B (y - a.1) = (v - B y) - A a.2 := by
        rw [map_sub]
        abel
      dsimp only [g]
      rw [harg, map_sub A.symm (v - B y) (A a.2), A.symm_apply_apply]
      rfl
    _ = ∫ y, g y := integral_sub_right_eq_self g a.1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem translatedMixture_l1 {T I : Type*} [MeasurableSpace T] [Fintype I]
    (μ : Measure T) [IsProbabilityMeasure μ] (ρ : (I → ℝ) → ℝ)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    (hρ1 : (∫ x, ρ x) = 1) {D δ : ℝ} (hD : 0 ≤ D)
    (hρ : ∀ a b, (∫ x, |ρ (x + a) - ρ (x + b)|) ≤ D * dist a b)
    (F G : T → I → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hmove : ∀ᵐ t ∂μ, dist (F t) (G t) ≤ δ) :
    (∫ x, |(∫ t, ρ (x + F t) ∂μ) - ∫ t, ρ (x + G t) ∂μ|) ≤ D * δ := by
  have hi (H : T → I → ℝ) (hH : Measurable H) :
      Integrable (Function.uncurry (fun t x => ρ (x + H t)))
        (μ.prod (volume : Measure (I → ℝ))) := by
    apply densityMixture_joint_integrable μ volume (fun t x => ρ (x + H t))
      (hρm.comp (measurable_snd.add (hH.comp measurable_fst)))
    filter_upwards [] with t
    exact ⟨fun x => hρ0 _, hρi.comp_add_right _, by
      rw [integral_add_right_eq_self, hρ1]⟩
  have hFi := hi F hF
  have hGi := hi G hG
  have he := densityMixture_l1_le μ volume
    (fun t x => ρ (x + F t)) (fun t x => ρ (x + G t)) hFi hGi
  simp only [densityMixture, Real.norm_eq_abs] at he
  apply he.trans
  calc
    (∫ t, (∫ x, |ρ (x + F t) - ρ (x + G t)|) ∂μ) ≤ ∫ _, D * δ ∂μ := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact ae_of_all μ (fun t => integral_nonneg (fun x => abs_nonneg _))
      filter_upwards [hmove] with t ht
      exact (hρ _ _).trans (mul_le_mul_of_nonneg_left ht hD)
    _ = D * δ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ProductCutoffBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem product_cutoff_range {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : (∏ i, f i) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (hf i).1),
    Finset.prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)⟩

theorem product_cutoff_loss_le {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ i, f i ≤ ∑ i, (1 - f i) := by
  have h := bounded_nonnegative_prod_difference Finset.univ (fun _ : ι => (1 : ℝ)) f
    (fun _ => (1 : ℝ)) (fun _ => le_rfl) (fun _ => ⟨zero_le_one, le_rfl⟩) hf
  have habs (i : ι) : |1 - f i| = 1 - f i := abs_of_nonneg (sub_nonneg.mpr (hf i).2)
  simpa only [Finset.prod_const_one, one_mul, habs,
    abs_of_nonneg (sub_nonneg.mpr (product_cutoff_range f hf).2)] using h

theorem product_cutoff_tsupport_subset {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    (f : ι → E → ℝ) (i : ι) : tsupport (fun x => ∏ j, f j x) ⊆ tsupport (f i) := by
  classical
  apply closure_mono
  intro x hx
  change f i x ≠ 0
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem product_cutoff_fderiv_norm_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (x : E) (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (hrange : ∀ i, f i x ∈ Set.Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fun y => ∏ i, f i y) x‖ ≤ ∑ i, ‖fderiv ℝ (f i) x‖ := by
  classical
  rw [fderiv_finsetProd (fun i _ => hf i)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hp0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, f j x :=
    Finset.prod_nonneg (fun j _ => (hrange j).1)
  have hp1 : (∏ j ∈ Finset.univ.erase i, f j x) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hrange j).1) (fun j _ => (hrange j).2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
  exact mul_le_of_le_one_left (norm_nonneg _) hp1

theorem product_cutoff_integral_loss_le {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : ι → E → ℝ)
    (hf : ∀ i, Measurable (f i)) (hrange : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, 1 - ∏ i, f i x ∂μ) ≤ ∑ i, ∫ x, 1 - f i x ∂μ := by
  have hprod : Measurable (fun x => ∏ i, f i x) := Finset.measurable_prod _ (fun i _ => hf i)
  have hprodi := cutoff_integrable μ _ hprod (fun x => product_cutoff_range _ (fun i => hrange i x))
  have hfi (i : ι) : Integrable (fun x => 1 - f i x) μ :=
    (integrable_const (1 : ℝ)).sub (cutoff_integrable μ _ (hf i) (hrange i))
  calc
    _ ≤ ∫ x, ∑ i, (1 - f i x) ∂μ := integral_mono
      ((integrable_const (1 : ℝ)).sub hprodi) (integrable_finsetSum _ (fun i _ => hfi i))
      (fun x => product_cutoff_loss_le _ (fun i => hrange i x))
    _ = _ := integral_finsetSum _ (fun i _ => hfi i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PivotGridErrorTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix BigOperators

theorem weighted_finite_sum_error {R : Type*} [Fintype R]
    (a : R → ℝ) {b E c : ℝ} (hc : 0 ≤ c) (ha : ∀ r, |a r - b| ≤ E) :
    |c * ∑ r, a r - (c * Fintype.card R) * b| ≤ (c * Fintype.card R) * E := by
  have he : c * ∑ r, a r - (c * Fintype.card R) * b = c * ∑ r, (a r - b) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg hc]
  calc
    c * |∑ r, (a r - b)| ≤ c * ∑ r, |a r - b| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
    _ ≤ c * ∑ _r : R, E := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ha r) hc
    _ = _ := by simp [mul_assoc]

theorem pivotFiber_error_of_grid_errors {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hT : ∀ j, 0 < T j) (w : (I → ℤ) × (J → ℤ) → ℝ)
    (hw : Summable (fun p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} => w p.val))
    {F E : ℝ}
    (hgrid : ∀ r : integerLatticeResidue (pivotFreeLattice A B) m,
      |((m.natAbs : ℝ) ^ Fintype.card J / (∏ j, T j)) *
        (∑' z : J → ℤ, w ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm (r, z)).val) - F| ≤ E) :
    |((∏ i, P i) / ((∏ i, S i) * (∏ j, T j))) *
        (∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v}, w p.val) -
        (((pivotFullImage A B).toAddSubgroup.index : ℝ) / |(normalizedIntegerPivot A S P).det|) * F| ≤
      (((pivotFullImage A B).toAddSubgroup.index : ℝ) / |(normalizedIntegerPivot A S P).det|) * E := by
  let := integerLatticeResidueFintype (pivotFreeLattice A B) hm
  let c : ℝ := ((∏ i, P i) / (∏ i, S i)) / (m.natAbs : ℝ) ^ Fintype.card J
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => (hP i).le)
      (Finset.prod_nonneg fun i _ => (hS i).le)) (by positivity)
  have hcount : c * Fintype.card (integerLatticeResidue (pivotFreeLattice A B) m) =
      ((pivotFullImage A B).toAddSubgroup.index : ℝ) / |(normalizedIntegerPivot A S P).det| := by
    have h := pivotGrid_normalization_factor A hA B S P hS hP hm hdiv
    rw [Nat.card_eq_fintype_card] at h
    simpa only [c, div_mul_eq_mul_div] using h
  have hb := weighted_finite_sum_error
    (fun r : integerLatticeResidue (pivotFreeLattice A B) m =>
      ((m.natAbs : ℝ) ^ Fintype.card J / (∏ j, T j)) *
        (∑' z : J → ℤ, w ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm (r, z)).val)) hc hgrid
  rw [hcount] at hb
  have hm' : (m.natAbs : ℝ) ^ Fintype.card J ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Int.natAbs_ne_zero.mpr hm)
  have hprodT : (∏ j, T j) ≠ 0 := (Finset.prod_pos fun j _ => hT j).ne'
  have he : c * ((m.natAbs : ℝ) ^ Fintype.card J / (∏ j, T j)) =
      (∏ i, P i) / ((∏ i, S i) * (∏ j, T j)) := by
    dsimp [c]
    field_simp [hm', hprodT]
  rw [← Finset.mul_sum, ← mul_assoc, he,
    ← pivotFiberGrid_tsum_real A hA B v y₀ hy₀ hm hdiv w hw] at hb
  exact hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueSliceNormalizedCell
noncomputable section
namespace OAI

section

namespace Erdos3

structure ResidueBoxSlice {ι : Type*} (N : ι → ℕ) (q : ℕ) where
  start : ι → ℕ
  length : ι → ℕ
  inside : ∀ i j, j < length i → start i + q * j < N i

namespace ResidueBoxSlice

variable {ι : Type*} {N : ι → ℕ} {q : ℕ}

def point (A : ResidueBoxSlice N q) (j : ∀ i, Fin (A.length i)) : ∀ i, Fin (N i) :=
  fun i => ⟨A.start i + q * (j i).val, A.inside i _ (j i).isLt⟩

noncomputable def center (A : ResidueBoxSlice N q) : ι → ℝ :=
  fun i => (A.start i : ℝ) / N i

theorem point_residue (A : ResidueBoxSlice N q) (j : ∀ i, Fin (A.length i)) (i : ι) :
    (A.point j i).val % q = A.start i % q := by
  simp [point, Nat.add_mod]

noncomputable abbrev ofBlocks (H : ι → ℕ) (hq : 0 < q) (hH : ∀ i, 0 < H i)
    (a : ∀ i, (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).Label) :
    ResidueBoxSlice N q where
  start i := (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).start (a i)
  length i := (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).length (a i)
  inside i _j hj := (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).point_lt (a i) hj

theorem ofBlocks_point (H : ι → ℕ) (hq : 0 < q) (hH : ∀ i, 0 < H i)
    (a : ∀ i, (FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)).Label)
    (j : ∀ i, Fin ((ofBlocks H hq hH a).length i)) :
    (ofBlocks H hq hH a).point j =
      BoxProgressionPartition.point (fun i => FiniteProgressionPartition.blocks (N i) q (H i) hq (hH i)) a j := by
  funext i
  apply Fin.ext
  rfl

end ResidueBoxSlice
end Erdos3

end

section

namespace Erdos3

namespace FiniteProgressionPartition

theorem entireResidue_length_ge {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (i : (blocks N q (N + 1) hq (Nat.succ_pos N)).Label) :
    H ≤ (blocks N q (N + 1) hq (Nat.succ_pos N)).length i := by
  have hdiv : N / q / (N + 1) = 0 :=
    Nat.div_eq_of_lt ((Nat.div_le_self N q).trans_lt (Nat.lt_succ_self N))
  have hi : i.2.val = 0 := by
    have hi := i.2.isLt
    omega
  have hHN : H ≤ N := (Nat.le_mul_of_pos_left H hq).trans hfit
  have hlast : i.1.val + q * (H - 1) < N := by
    calc
      _ < q + q * (H - 1) := Nat.add_lt_add_right i.1.isLt _
      _ = q * ((H - 1) + 1) := by ring
      _ = q * H := by rw [Nat.sub_add_cancel hH]
      _ ≤ N := hfit
  have hlen : H - 1 < truncatedProgressionLength N (progressionBlockStart i) q (N + 1) := by
    apply (lt_truncatedProgressionLength_iff hq).mpr
    refine ⟨by omega, ?_⟩
    simpa only [progressionBlockStart, hi, Nat.mul_zero, Nat.add_zero] using hlast
  change H ≤ truncatedProgressionLength N (progressionBlockStart i) q (N + 1)
  omega

noncomputable def comparableResidues (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) : FiniteProgressionPartition N :=
  (blocks N q (N + 1) hq (Nat.succ_pos N)).bind
    (fun i => mergedIntervals _ H hH (entireResidue_length_ge hq hH hfit i))

theorem comparableResidues_step (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (i : (comparableResidues N q H hq hH hfit).Label) :
    (comparableResidues N q H hq hH hfit).step i = q := by
  change q * 1 = q
  exact mul_one q

theorem comparableResidues_length (N q H : ℕ) (hq : 0 < q) (hH : 0 < H)
    (hfit : q * H ≤ N) (i : (comparableResidues N q H hq hH hfit).Label) :
    H ≤ (comparableResidues N q H hq hH hfit).length i ∧
      (comparableResidues N q H hq hH hfit).length i < 2 * H :=
  mergedIntervals_length_bounds _ H hH (entireResidue_length_ge hq hH hfit i.1) i.2

end FiniteProgressionPartition

open scoped BigOperators

theorem exists_partition_cell_average {Ω K : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype K] (cell : Ω → K) (f : Ω → ℝ) :
    ∃ k, (partitionCell cell k).Nonempty ∧
      (𝔼 x, f x) ≤ 𝔼 x ∈ partitionCell cell k, f x := by
  classical
  by_contra! hnone
  have hstrict (k : K) (hk : (partitionCell cell k).Nonempty) :
      (∑ x ∈ partitionCell cell k, f x) < (partitionCell cell k).card * (𝔼 x, f x) := by
    have hcard : (0 : ℝ) < (partitionCell cell k).card := by exact_mod_cast hk.card_pos
    have h := mul_lt_mul_of_pos_left (hnone k hk) hcard
    rwa [Finset.card_mul_expect] at h
  have hle (k : K) : (∑ x ∈ partitionCell cell k, f x) ≤
      (partitionCell cell k).card * (𝔼 x, f x) := by
    by_cases hk : (partitionCell cell k).Nonempty
    · exact (hstrict k hk).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hk]
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hk : (partitionCell cell (cell x₀)).Nonempty :=
    ⟨x₀, (mem_partitionCell cell (cell x₀) x₀).mpr rfl⟩
  have hsum := Finset.sum_lt_sum (fun k (_ : k ∈ (Finset.univ : Finset K)) => hle k)
    ⟨cell x₀, Finset.mem_univ _, hstrict _ hk⟩
  rw [sum_partitionCell, ← Finset.sum_mul, card_partitionCell_sum,
    Fintype.expect_eq_sum_div_card] at hsum
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hcard] at hsum
  exact lt_irrefl _ hsum

theorem exists_comparable_residueBoxSlice {I : Type*} [Fintype I] [DecidableEq I]
    (N H : I → ℕ) {q : ℕ} (hq : 0 < q) (hH : ∀ i, 0 < H i)
    (hfit : ∀ i, q * H i ≤ N i) (f : (∀ i, Fin (N i)) → ℝ) :
    ∃ A : ResidueBoxSlice N q,
      (∀ i, H i ≤ A.length i ∧ A.length i < 2 * H i) ∧
      (𝔼 x, f x) ≤ 𝔼 j : (∀ i, Fin (A.length i)), f (A.point j) := by
  classical
  let P := fun i => FiniteProgressionPartition.comparableResidues (N i) q (H i) hq (hH i) (hfit i)
  let : ∀ i, NeZero (N i) := fun i => ⟨ne_of_gt ((Nat.mul_pos hq (hH i)).trans_le (hfit i))⟩
  obtain ⟨k, _, hk⟩ := exists_partition_cell_average (BoxProgressionPartition.cell P) f
  let A : ResidueBoxSlice N q := {
    start := fun i => (P i).start (k i)
    length := fun i => (P i).length (k i)
    inside := fun i j hj => by
      have hp := (P i).point_lt (k i) hj
      rwa [FiniteProgressionPartition.comparableResidues_step] at hp }
  refine ⟨A, ?_, ?_⟩
  · intro i
    exact FiniteProgressionPartition.comparableResidues_length (N i) q (H i) hq (hH i) (hfit i) (k i)
  · rw [BoxProgressionPartition.expect_cell] at hk
    convert hk using 1
    apply Finset.expect_congr rfl
    intro j _
    congr 1
    ext i
    simp only [ResidueBoxSlice.point, BoxProgressionPartition.point_val,
      FiniteProgressionPartition.comparableResidues_step, A, P]

theorem exists_narrow_residueBoxSlice {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) {q : ℕ} (hq : 0 < q) {ρ : ℝ} (_hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hlarge : ∀ i, 4 * (q : ℝ) ≤ ρ * N i) (f : (∀ i, Fin (N i)) → ℝ) :
    ∃ A : ResidueBoxSlice N q,
      (∀ i, 0 < A.length i ∧ ρ * N i ≤ 4 * q * A.length i ∧
        (q : ℝ) * A.length i ≤ ρ * N i) ∧
      (𝔼 x, f x) ≤ 𝔼 j : (∀ i, Fin (A.length i)), f (A.point j) := by
  let H : I → ℕ := fun i => ⌊ρ * N i / (2 * q)⌋₊
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have htwoq : (0 : ℝ) < 2 * q := by positivity
  have harg (i : I) : 2 ≤ ρ * N i / (2 * q) :=
    (le_div_iff₀ htwoq).mpr (by nlinarith [hlarge i])
  have hH (i : I) : 0 < H i := Nat.floor_pos.mpr (by linarith [harg i])
  have hupper (i : I) : (H i : ℝ) * (2 * q) ≤ ρ * N i :=
    (le_div_iff₀ htwoq).mp (Nat.floor_le (by linarith [harg i]))
  have hlower (i : I) : ρ * N i ≤ 4 * q * H i := by
    have hn : ρ * N i / (2 * q) < (H i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh : 1 ≤ (H i : ℝ) := by exact_mod_cast hH i
    have hquot : ρ * N i / (2 * q) ≤ 2 * H i := by linarith
    have hm := (div_le_iff₀ htwoq).mp hquot
    nlinarith
  have hfit (i : I) : q * H i ≤ N i := by
    have hn : ρ * (N i : ℝ) ≤ N i := mul_le_of_le_one_left (Nat.cast_nonneg _) hρ1
    have hm : (q : ℝ) * H i ≤ N i := by
      nlinarith [hupper i, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) (H i))]
    exact_mod_cast hm
  obtain ⟨A, hA, hscore⟩ := exists_comparable_residueBoxSlice N H hq hH hfit f
  refine ⟨A, ?_, hscore⟩
  intro i
  have hlow : (H i : ℝ) ≤ A.length i := by exact_mod_cast (hA i).1
  have hhigh : (A.length i : ℝ) < 2 * H i := by exact_mod_cast (hA i).2
  refine ⟨(hH i).trans_le (hA i).1, ?_, ?_⟩
  · exact (hlower i).trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  · have hm := mul_le_mul_of_nonneg_left hhigh.le hqR.le
    nlinarith [hupper i]

end Erdos3

end

section

namespace Erdos3

theorem denseResidueMeshInterval (b len M : ℕ) (hM : 0 < M) (hlen : 2 * M < len) :
    let lo := b / M + 1
    let hi := (b + len) / M
    lo < hi ∧ b ≤ M * lo ∧ M * hi ≤ b + len ∧
      len - (M * hi - M * lo) ≤ 2 * M := by
  dsimp only
  have hb := Nat.mod_add_div b M
  have he := Nat.mod_add_div (b + len) M
  have hbm := Nat.mod_lt b hM
  have hem := Nat.mod_lt (b + len) hM
  have hstart : b < M * (b / M + 1) := by nlinarith
  have hstartUpper : M * (b / M + 1) ≤ b + M := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hend : M * ((b + len) / M) ≤ b + len := by omega
  have hendLower : b + len < M * ((b + len) / M) + M := by omega
  have hlt : b / M + 1 < (b + len) / M := by nlinarith
  refine ⟨hlt, hstart.le, hend, ?_⟩
  have hmul : M * (b / M + 1) ≤ M * ((b + len) / M) :=
    Nat.mul_le_mul_left M hlt.le
  omega

theorem denseResidueMeshInterval_code_bound (b len M K : ℕ)
    (hM : 0 < M) (hlen : 2 * M < len) (hbox : b + len ≤ K * M) :
    b / M + 1 ≤ K ∧ (b + len) / M ≤ K := by
  have h := denseResidueMeshInterval b len M hM hlen
  dsimp only at h
  have hhi : (b + len) / M ≤ K := by nlinarith [h.2.2.1]
  exact ⟨h.1.le.trans hhi, hhi⟩

namespace ResidueBoxSlice
variable {X : Type*} {N : X → ℕ} {q : ℕ}

theorem residueIndex_endpoint_le (S : ResidueBoxSlice N q) (hq : 0 < q)
    (hlen : ∀ i, 0 < S.length i) (i : X) :
    S.start i / q + S.length i ≤ N i := by
  have hi := S.inside i (S.length i - 1) (by have := hlen i; omega)
  have hmul : S.length i - 1 ≤ q * (S.length i - 1) := by nlinarith
  have hdiv : S.start i / q ≤ S.start i := Nat.div_le_self _ _
  omega

def meshRounded (S : ResidueBoxSlice N q) (_hq : 0 < q) (M : ℕ)
    (hM : 0 < M) (hlen : ∀ i, 2 * M < S.length i) : ResidueBoxSlice N q where
  start i := S.start i % q + q * (M * (S.start i / q / M + 1))
  length i := M * ((S.start i / q + S.length i) / M) - M * (S.start i / q / M + 1)
  inside i j hj := by
    have h := denseResidueMeshInterval (S.start i / q) (S.length i) M hM (hlen i)
    dsimp only at h
    let offset := M * (S.start i / q / M + 1) - S.start i / q
    have ho : offset + j < S.length i := by dsimp [offset]; omega
    have he := S.inside i (offset + j) ho
    have hmod := Nat.mod_add_div (S.start i) q
    have hstart := h.2.1
    have hoff : offset + S.start i / q = M * (S.start i / q / M + 1) := by
      dsimp [offset]
      omega
    nlinarith

theorem meshRounded_length_pos (S : ResidueBoxSlice N q) (hq : 0 < q) (M : ℕ)
    (hM : 0 < M) (hlen : ∀ i, 2 * M < S.length i) (i : X) :
    0 < (S.meshRounded hq M hM hlen).length i := by
  have h := (denseResidueMeshInterval (S.start i / q) (S.length i) M hM (hlen i)).1
  change 0 < M * ((S.start i / q + S.length i) / M) - M * (S.start i / q / M + 1)
  have := Nat.mul_lt_mul_of_pos_left h hM
  omega

theorem meshRounded_contained (S : ResidueBoxSlice N q) (hq : 0 < q) (M : ℕ)
    (hM : 0 < M) (hlen : ∀ i, 2 * M < S.length i) :
    ∃ offset : X → ℕ,
      (∀ i, (S.meshRounded hq M hM hlen).start i = S.start i + q * offset i) ∧
      (∀ i, offset i + (S.meshRounded hq M hM hlen).length i ≤ S.length i) ∧
      ∀ i, S.length i - (S.meshRounded hq M hM hlen).length i ≤ 2 * M := by
  refine ⟨fun i => M * (S.start i / q / M + 1) - S.start i / q, ?_, ?_, ?_⟩
  · intro i
    have h := (denseResidueMeshInterval (S.start i / q) (S.length i) M hM (hlen i)).2.1
    have he : M * (S.start i / q / M + 1) - S.start i / q + S.start i / q =
        M * (S.start i / q / M + 1) := by omega
    have hmod := Nat.mod_add_div (S.start i) q
    change _ + _ * _ = _ + _ * _
    nlinarith
  · intro i
    have h := denseResidueMeshInterval (S.start i / q) (S.length i) M hM (hlen i)
    dsimp only at h
    dsimp only [meshRounded]
    have hstart := h.2.1
    have hend := h.2.2.1
    have hmul := Nat.mul_le_mul_left M h.1.le
    omega
  · intro i
    exact (denseResidueMeshInterval (S.start i / q) (S.length i) M hM (hlen i)).2.2.2

end ResidueBoxSlice
end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {ι : Type*} {N : ι → ℕ} {q : ℕ}

theorem log_side_loss (A : ResidueBoxSlice N q) (hN : ∀ i, 0 < N i)
    {η : ℝ} (hη : 0 < η) (hlength : ∀ i, η * N i ≤ (A.length i : ℝ)) (i : ι) :
    Real.log (N i) - Real.log (A.length i) ≤ -Real.log η := by
  have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
  have h := Real.log_le_log (mul_pos hη hNi) (hlength i)
  rw [Real.log_mul hη.ne' hNi.ne'] at h
  linarith

theorem log_volume_loss [Fintype ι] (A : ResidueBoxSlice N q) (hN : ∀ i, 0 < N i)
    {η : ℝ} (hη : 0 < η) (hlength : ∀ i, η * N i ≤ (A.length i : ℝ)) :
    (∑ i, Real.log (N i)) - ∑ i, Real.log (A.length i) ≤
      (Fintype.card ι : ℝ) * (-Real.log η) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => A.log_side_loss hN hη hlength i)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

theorem spatial_freezing_log_side_loss [Fintype ι] (A : ResidueBoxSlice N q)
    (hN : ∀ i, 0 < N i) (hq : 0 < q) {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hlength : ∀ i, θ * ρ * N i / (4 * q * (Fintype.card ι + 1)) ≤ (A.length i : ℝ)) (i : ι) :
    Real.log (N i) - Real.log (A.length i) ≤
      Real.log (4 * q * ((Fintype.card ι : ℝ) + 1)) - Real.log θ - Real.log ρ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (0 : ℝ) < 4 * q * ((Fintype.card ι : ℝ) + 1) := by positivity
  have h := A.log_side_loss hN (div_pos (mul_pos hθ hρ) hden)
    (fun i => by simpa only [div_mul_eq_mul_div] using hlength i) i
  rw [Real.log_div (mul_pos hθ hρ).ne' hden.ne', Real.log_mul hθ.ne' hρ.ne'] at h
  linarith

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open MvPolynomial

variable {ι : Type*} {N : ι → ℕ} {q s d : ℕ}

noncomputable def parameters (A : ResidueBoxSlice N q) (i : ι) : MvPolynomial ι ℝ :=
  C (A.start i : ℝ) + (q : ℝ) • X i

theorem parameters_degree (A : ResidueBoxSlice N q) (i : ι) :
    A.parameters i ∈ weightedSupportLE (fun _ : ι => 1) 1 :=
  (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    ((weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ i))

noncomputable def reparamPatch (A : ResidueBoxSlice N q) (P : PolynomialPatch ι s d) :
    PolynomialPatch ι s d := P.reparam A.parameters A.parameters_degree

@[simp] theorem reparamPatch_kernel (A : ResidueBoxSlice N q) (P : PolynomialPatch ι s d) :
    (A.reparamPatch P).kernel = P.kernel := rfl

theorem reparamPatch_value (A : ResidueBoxSlice N q) (P : PolynomialPatch ι s d)
    (j : ∀ i, Fin (A.length i)) :
    (A.reparamPatch P).value (fun i => ((j i).val : ℝ)) =
      P.value (fun i => ((A.point j i).val : ℝ)) := by
  rw [reparamPatch, PolynomialPatch.reparam_value]
  congr 1
  funext i
  simp [parameters, point]

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3

theorem exists_normalized_cell_of_coordinate_intervals {ι : Type*}
    (T lo hi : ι → ℝ) (hT : ∀ i, 0 < T i) {Q : ℕ} (hQ : 0 < Q)
    (hlo : ∀ i, |lo i| ≤ T i) (hhi : ∀ i, |hi i| ≤ T i)
    (hwidth : ∀ i, hi i - lo i ≤ 2 * T i / Q) :
    ∃ a : ι → Fin (Q + 1), ∀ v : ι → ℝ,
      (∀ i, lo i ≤ v i ∧ v i ≤ hi i) →
      ∀ i, |v i - normalizedRealBoxGrid T Q a i| ≤ T i * (2 / Q) := by
  let mid := fun i => (lo i + hi i) / 2
  have hm (i) : |mid i| ≤ T i := by
    apply abs_le.mpr
    have hl := abs_le.mp (hlo i)
    have hh := abs_le.mp (hhi i)
    dsimp only [mid]
    constructor <;> linarith
  obtain ⟨a, ha⟩ := exists_normalizedRealBoxGrid_half_cell T hT hQ mid hm
  refine ⟨a, ?_⟩
  intro v hv i
  have hd : |v i - mid i| ≤ T i / Q := by
    apply abs_le.mpr
    have hw := hwidth i
    rw [mul_div_assoc] at hw
    have hh := hv i
    dsimp only [mid]
    constructor <;> linarith
  calc
    _ ≤ |v i - mid i| + |mid i - normalizedRealBoxGrid T Q a i| := abs_sub_le _ _ _
    _ ≤ T i / Q + T i / Q := add_le_add hd (ha i)
    _ = T i * (2 / Q) := by ring

namespace ResidueBoxSlice

theorem exists_affine_normalized_cell {ι : Type*} {N : ι → ℕ} {q Q : ℕ}
    (A : ResidueBoxSlice N q) (hlen : ∀ i, 0 < A.length i)
    (origin : ι → ℝ) (step : ℝ) (hstep : 0 ≤ step)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i) (hQ : 0 < Q)
    (hparent : ∀ i n, n < N i → |origin i + step * n| ≤ T i)
    (hwidth : ∀ i, step * q * A.length i ≤ 2 * T i / Q) :
    ∃ a : ι → Fin (Q + 1), ∀ j : ∀ i, Fin (A.length i), ∀ i,
      |origin i + step * (A.point j i).val - normalizedRealBoxGrid T Q a i| ≤
        T i * (2 / Q) := by
  let lo := fun i => origin i + step * A.start i
  let hi := fun i => origin i + step * (A.start i + q * (A.length i - 1) : ℕ)
  have hlo (i) : |lo i| ≤ T i := by
    apply hparent i (A.start i)
    simpa only [Nat.mul_zero, Nat.add_zero] using A.inside i 0 (hlen i)
  have hhi (i) : |hi i| ≤ T i :=
    hparent i _ (A.inside i _ (Nat.sub_lt (hlen i) (by decide)))
  have hw (i) : hi i - lo i ≤ 2 * T i / Q := by
    have hs : step * (q : ℝ) * (A.length i - 1 : ℕ) ≤ step * q * A.length i :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    dsimp only [hi, lo]
    push_cast
    nlinarith [hwidth i]
  obtain ⟨a, ha⟩ := exists_normalized_cell_of_coordinate_intervals T lo hi hT hQ hlo hhi hw
  refine ⟨a, fun j => ha (fun i => origin i + step * (A.point j i).val) ?_⟩
  intro i
  have hj : (j i).val ≤ A.length i - 1 := by have := (j i).isLt; omega
  have hs := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : ((j i).val : ℝ) ≤ _)
    (show 0 ≤ step * (q : ℝ) by positivity)
  dsimp only [lo, hi, point]
  push_cast
  constructor
  · have hn : 0 ≤ step * (q : ℝ) * ((j i).val : ℝ) := by positivity
    nlinarith
  · nlinarith

end ResidueBoxSlice
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BoxResiduePartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerResidueCount (a b r v : ℤ) : ℕ :=
  (Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card

noncomputable def rectangularResidueCount {I : Type*} [Fintype I] (a b r v : I → ℤ) : ℕ :=
  ∏ i, integerResidueCount (a i) (b i) (r i) (v i)

noncomputable def integerRectangleVolume {I : Type*} [Fintype I] (a b : I → ℤ) : ℝ :=
  ∏ i, ((b i - a i : ℤ) : ℝ)

theorem rectangularResidueCount_eq_card {I : Type*} [Fintype I] [DecidableEq I] (a b r v : I → ℤ) :
    rectangularResidueCount a b r v = Fintype.card
      (∀ i, ↥(Finset.filter (fun x => x ≡ v i [ZMOD r i]) (Finset.Ico (a i) (b i)))) := by
  classical
  rw [Fintype.card_pi]
  simp [rectangularResidueCount, integerResidueCount]

theorem rectangularResidueCount_relative_error {I : Type*} [Fintype I]
    (a b r v : I → ℤ) (hab : ∀ i, a i < b i) (hr : ∀ i, 0 < r i)
    (hsmall : (∑ i, (r i : ℝ) / ((b i - a i : ℤ) : ℝ)) ≤ 1 / 2) :
    |(∏ i, (r i : ℝ)) * (rectangularResidueCount a b r v : ℝ) - integerRectangleVolume a b| ≤
      (2 * ∑ i, (r i : ℝ) / ((b i - a i : ℤ) : ℝ)) * integerRectangleVolume a b := by
  let L : I → ℝ := fun i => ((b i - a i : ℤ) : ℝ)
  let c : I → ℝ := fun i => integerResidueCount (a i) (b i) (r i) (v i)
  let f : I → ℝ := fun i => c i * r i / L i
  let e : I → ℝ := fun i => (r i : ℝ) / L i
  have hL (i) : 0 < L i := by
    dsimp only [L]
    exact_mod_cast sub_pos.mpr (hab i)
  have hrR (i) : (0 : ℝ) < r i := by exact_mod_cast hr i
  have hV : 0 < integerRectangleVolume a b := Finset.prod_pos (fun i _ => hL i)
  have hprod := positive_prod_sub_one_le_twice_sum Finset.univ f e
    (fun i _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrR i).le) (hL i).le)
    (fun i _ => (div_pos (hrR i) (hL i)).le)
    (fun i _ => scalarResidue_relative_count_error (a i) (b i) (r i) (v i) (hab i) (hr i)) hsmall
  have heq : (∏ i, f i) * integerRectangleVolume a b =
      (∏ i, (r i : ℝ)) * (rectangularResidueCount a b r v : ℝ) := by
    change (∏ i, f i) * (∏ i, L i) = _
    rw [← Finset.prod_mul_distrib]
    calc
      (∏ i, f i * L i) = ∏ i, c i * r i := by
        apply Finset.prod_congr rfl
        intro i _
        exact div_mul_cancel₀ (c i * r i) (hL i).ne'
      _ = (∏ i, (r i : ℝ)) * (rectangularResidueCount a b r v : ℝ) := by
        simp only [Finset.prod_mul_distrib, rectangularResidueCount, Nat.cast_prod, c]
        ring
  calc
    _ = |((∏ i, f i) - 1) * integerRectangleVolume a b| := by
      rw [← heq]
      congr 1
      ring
    _ = |(∏ i, f i) - 1| * integerRectangleVolume a b := by rw [abs_mul, abs_of_pos hV]
    _ ≤ (2 * ∑ i, e i) * integerRectangleVolume a b := mul_le_mul_of_nonneg_right hprod hV.le

end Erdos3

end

section

namespace Erdos3

noncomputable def integerIntervalEquivFin (a : ℤ) (N : ℕ) :
    ↥(Finset.Ico a (a + N)) ≃ Fin N where
  toFun x := ⟨(x.val - a).toNat, by have hx := Finset.mem_Ico.mp x.property; omega⟩
  invFun n := ⟨a + n.val, by simp only [Finset.mem_Ico]; omega⟩
  left_inv x := by
    apply Subtype.ext
    have hx := Finset.mem_Ico.mp x.property
    dsimp only
    omega
  right_inv n := by
    apply Fin.ext
    dsimp only
    omega

theorem integerIntervalEquivFin_val (a : ℤ) (N : ℕ) (x : ↥(Finset.Ico a (a + N))) :
    ((integerIntervalEquivFin a N x).val : ℤ) = x.val - a := by
  have hx := Finset.mem_Ico.mp x.property
  change (((x.val - a).toNat : ℕ) : ℤ) = x.val - a
  omega

@[simp] theorem integerIntervalEquivFin_symm_val (a : ℤ) (N : ℕ) (n : Fin N) :
    ((integerIntervalEquivFin a N).symm n).val = a + n.val := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rectangularResidueCount_pos {I : Type*} [Fintype I]
    (a b r v : I → ℤ) (hab : ∀ i, a i < b i) (hr : ∀ i, 0 < r i)
    (hsmall : (∑ i, (r i : ℝ) / ((b i - a i : ℤ) : ℝ)) < 1 / 2) :
    0 < rectangularResidueCount a b r v := by
  have hV : 0 < integerRectangleVolume a b :=
    Finset.prod_pos (fun i _ => by exact_mod_cast sub_pos.mpr (hab i))
  have hR : 0 < ∏ i, (r i : ℝ) := Finset.prod_pos (fun i _ => by exact_mod_cast hr i)
  have hlower := (abs_le.mp (rectangularResidueCount_relative_error a b r v hab hr hsmall.le)).1
  have hmargin : 0 < (1 - 2 * ∑ i, (r i : ℝ) / ((b i - a i : ℤ) : ℝ)) * integerRectangleVolume a b :=
    mul_pos (by linarith) hV
  have hprod : 0 < (∏ i, (r i : ℝ)) * (rectangularResidueCount a b r v : ℝ) := by nlinarith
  exact_mod_cast (mul_pos_iff_of_pos_left hR).mp hprod

theorem rectangularResidueLaws_l1 {K I : Type*} [Fintype K] [Nonempty K] [Fintype I]
    (a b : K → I → ℤ) (r s : I → ℤ) (v w : K → I → ℤ)
    (hab : ∀ k i, a k i < b k i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hsmallR : ∀ k, (∑ i, (r i : ℝ) / ((b k i - a k i : ℤ) : ℝ)) ≤ ε)
    (hsmallS : ∀ k, (∑ i, (s i : ℝ) / ((b k i - a k i : ℤ) : ℝ)) ≤ ε) :
    0 < (∑ k, (rectangularResidueCount (a k) (b k) r (v k) : ℝ)) ∧
    0 < (∑ k, (rectangularResidueCount (a k) (b k) s (w k) : ℝ)) ∧
    (∑ k, |(rectangularResidueCount (a k) (b k) r (v k) : ℝ) /
        (∑ j, (rectangularResidueCount (a j) (b j) r (v j) : ℝ)) -
      (rectangularResidueCount (a k) (b k) s (w k) : ℝ) /
        (∑ j, (rectangularResidueCount (a j) (b j) s (w j) : ℝ))|) ≤ 8 * ε := by
  let f : K → ℝ := fun k => integerRectangleVolume (a k) (b k)
  let R : ℝ := ∏ i, (r i : ℝ)
  let S : ℝ := ∏ i, (s i : ℝ)
  let cr : K → ℝ := fun k => rectangularResidueCount (a k) (b k) r (v k)
  let cs : K → ℝ := fun k => rectangularResidueCount (a k) (b k) s (w k)
  let g : K → ℝ := fun k => R * cr k
  let h : K → ℝ := fun k => S * cs k
  have hf (k) : 0 < f k := Finset.prod_pos (fun i _ => by exact_mod_cast sub_pos.mpr (hab k i))
  have hR : 0 < R := Finset.prod_pos (fun i _ => by exact_mod_cast hr i)
  have hS : 0 < S := Finset.prod_pos (fun i _ => by exact_mod_cast hs i)
  have hfMass : 0 < ∑ k, f k := Finset.sum_pos (fun k _ => hf k) Finset.univ_nonempty
  have hg (k) : 0 ≤ g k := mul_nonneg hR.le (Nat.cast_nonneg _)
  have hh (k) : 0 ≤ h k := mul_nonneg hS.le (Nat.cast_nonneg _)
  have hgerr (k) : |g k - f k| ≤ (2 * ε) * f k := by
    exact (rectangularResidueCount_relative_error (a k) (b k) r (v k) (hab k) hr
      ((hsmallR k).trans hε.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmallR k) (by norm_num)) (hf k).le)
  have hherr (k) : |h k - f k| ≤ (2 * ε) * f k := by
    exact (rectangularResidueCount_relative_error (a k) (b k) s (w k) (hab k) hs
      ((hsmallS k).trans hε.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmallS k) (by norm_num)) (hf k).le)
  have hgMass := finite_weight_mass_pos_of_relative_error f g hfMass (by linarith : 2 * ε < 1) hgerr
  have hhMass := finite_weight_mass_pos_of_relative_error f h hfMass (by linarith : 2 * ε < 1) hherr
  have hgsum : (∑ k, g k) = R * ∑ k, cr k := (Finset.mul_sum _ _ _).symm
  have hhsum : (∑ k, h k) = S * ∑ k, cs k := (Finset.mul_sum _ _ _).symm
  have hcr : 0 < ∑ k, cr k := (mul_pos_iff_of_pos_left hR).mp (hgsum ▸ hgMass)
  have hcs : 0 < ∑ k, cs k := (mul_pos_iff_of_pos_left hS).mp (hhsum ▸ hhMass)
  have hgnorm (k) : g k / (∑ j, g j) = cr k / (∑ j, cr j) := by
    rw [hgsum]
    dsimp only [g]
    field_simp
  have hhnorm (k) : h k / (∑ j, h j) = cs k / (∑ j, cs j) := by
    rw [hhsum]
    dsimp only [h]
    field_simp
  have hbound := normalized_finite_weights_pair_l1 f g h hg hh hfMass hgMass hhMass hgerr hherr
  simp only [hgnorm, hhnorm] at hbound
  refine ⟨hcr, hcs, hbound.trans_eq ?_⟩
  ring

theorem exists_rectangular_residue_piece_discrepancy {K I : Type*}
    [Fintype K] [Nonempty K] [Fintype I]
    (a b : K → I → ℤ) (r s : I → ℤ) (v w : K → I → ℤ)
    (hab : ∀ k i, a k i < b k i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hsmallR : ∀ k, (∑ i, (r i : ℝ) / ((b k i - a k i : ℤ) : ℝ)) ≤ ε)
    (hsmallS : ∀ k, (∑ i, (s i : ℝ) / ((b k i - a k i : ℤ) : ℝ)) ≤ ε)
    (F G : K → ℂ) (hG : ∀ k, ‖G k‖ ≤ 1) :
    let nr : K → ℝ := fun k => rectangularResidueCount (a k) (b k) r (v k)
    let ns : K → ℝ := fun k => rectangularResidueCount (a k) (b k) s (w k)
    ∃ k, 0 < nr k ∧ 0 < ns k ∧
      ‖(∑ j, (nr j : ℂ) * F j) / ((∑ j, nr j : ℝ) : ℂ) -
        (∑ j, (ns j : ℂ) * G j) / ((∑ j, ns j : ℝ) : ℂ)‖ - 8 * ε ≤ ‖F k - G k‖ := by
  intro nr ns
  obtain ⟨hnr, hns, hl1⟩ := rectangularResidueLaws_l1 a b r s v w hab hr hs hε hsmallR hsmallS
  let p := FiniteProbabilityWeights.ofPositiveWeights nr (fun _ => Nat.cast_nonneg _) hnr
  let q := FiniteProbabilityWeights.ofPositiveWeights ns (fun _ => Nat.cast_nonneg _) hns
  obtain ⟨k, hk, hgap⟩ := p.exists_piece_discrepancy_of_weight_l1 q F G hG hl1
  have hk' : 0 < nr k / (∑ j, nr j) := hk
  have hkS : 0 < ns k := by
    change (0 : ℝ) < (rectangularResidueCount (a k) (b k) s (w k) : ℝ)
    exact_mod_cast rectangularResidueCount_pos (a k) (b k) s (w k) (hab k) hs ((hsmallS k).trans_lt hε)
  refine ⟨k, (div_pos_iff_of_pos_right hnr).mp hk', hkS, ?_⟩
  simpa only [p, q, FiniteProbabilityWeights.ofPositiveWeights_complexMean] using hgap

end Erdos3

end

section

namespace Erdos3

noncomputable def intervalCellLower (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N) (k : P.Label) : ℤ :=
  a + P.start k

noncomputable def intervalCellUpper (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N) (k : P.Label) : ℤ :=
  a + P.start k + P.length k

noncomputable def intervalResidueCell (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N) (r v : ℤ) :
    ↥(Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a (a + N))) → P.Label :=
  fun x => P.cell (integerIntervalEquivFin a N ⟨x.val, (Finset.mem_filter.mp x.property).1⟩)

theorem intervalResidueCell_eq_iff (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (r v : ℤ)
    (x : ↥(Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a (a + N)))) (k : P.Label) :
    intervalResidueCell a P r v x = k ↔
      intervalCellLower a P k ≤ x.val ∧ x.val < intervalCellUpper a P k := by
  let y := integerIntervalEquivFin a N ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  have hy : (y.val : ℤ) = x.val - a := integerIntervalEquivFin_val a N _
  change P.cell y = k ↔ _
  rw [P.cell_eq_iff_of_step_one hstep]
  unfold intervalCellLower intervalCellUpper
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (P.start k : ℤ) ≤ y.val := by exact_mod_cast hlo
    have hhi' : (y.val : ℤ) < (P.start k : ℤ) + P.length k := by exact_mod_cast hhi
    omega
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h : (P.start k : ℤ) ≤ y.val := by omega
      exact_mod_cast h
    · have h : (y.val : ℤ) < (P.start k : ℤ) + P.length k := by omega
      exact_mod_cast h

noncomputable def intervalResidueCellEquiv (a : ℤ) {N : ℕ} (P : FiniteProgressionPartition N)
    (hstep : ∀ k, P.step k = 1) (hpos : ∀ k, 0 < P.length k) (r v : ℤ) (k : P.Label) :
    {x : ↥(Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a (a + N))) //
      intervalResidueCell a P r v x = k} ≃
      ↥(Finset.filter (fun x => x ≡ v [ZMOD r])
        (Finset.Ico (intervalCellLower a P k) (intervalCellUpper a P k))) where
  toFun x := ⟨x.val.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ((intervalResidueCell_eq_iff a P hstep r v x.val k).mp x.property),
      (Finset.mem_filter.mp x.val.property).2⟩⟩
  invFun x := by
    have hx := Finset.mem_filter.mp x.property
    have hinterval := Finset.mem_Ico.mp hx.1
    have hend := P.end_le_of_step_one hstep k (hpos k)
    have hend' : (P.start k : ℤ) + P.length k ≤ N := by exact_mod_cast hend
    have hstart : (0 : ℤ) ≤ P.start k := Int.natCast_nonneg _
    have houter : x.val ∈ Finset.Ico a (a + N) := by
      simp only [intervalCellLower, intervalCellUpper] at hinterval
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    let y : ↥(Finset.filter (fun z => z ≡ v [ZMOD r]) (Finset.Ico a (a + N))) :=
      ⟨x.val, Finset.mem_filter.mpr ⟨houter, hx.2⟩⟩
    exact ⟨y, (intervalResidueCell_eq_iff a P hstep r v y k).mpr hinterval⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev IntegerResidueBox {I : Type*} (a b r v : I → ℤ) :=
  ∀ i, ↥(Finset.filter (fun x => x ≡ v i [ZMOD r i]) (Finset.Ico (a i) (b i)))

noncomputable def boxIntervalResidueCell {I : Type*} (a : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (r v : I → ℤ)
    (x : IntegerResidueBox a (fun i => a i + N i) r v) : ∀ i, (P i).Label :=
  fun i => intervalResidueCell (a i) (P i) (r i) (v i) (x i)

noncomputable def boxIntervalResidueCellEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (r v : I → ℤ) (k : ∀ i, (P i).Label) :
    ↥(partitionCell (boxIntervalResidueCell a N P r v) k) ≃
      IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i))
        (fun i => intervalCellUpper (a i) (P i) (k i)) r v := by
  let e₁ : ↥(partitionCell (boxIntervalResidueCell a N P r v) k) ≃
      {x : IntegerResidueBox a (fun i => a i + N i) r v //
        ∀ i, intervalResidueCell (a i) (P i) (r i) (v i) (x i) = k i} :=
    Equiv.subtypeEquivRight (fun x => by
      simp only [mem_partitionCell, boxIntervalResidueCell, funext_iff])
  exact e₁.trans (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight (fun i =>
    intervalResidueCellEquiv (a i) (P i) (hstep i) (hpos i) (r i) (v i) (k i))))

theorem boxIntervalResidueCell_card {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (r v : I → ℤ) (k : ∀ i, (P i).Label) :
    (partitionCell (boxIntervalResidueCell a N P r v) k).card =
      rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i))
        (fun i => intervalCellUpper (a i) (P i) (k i)) r v := by
  have he := Fintype.card_congr (boxIntervalResidueCellEquiv a N P hstep hpos r v k)
  calc
    _ = Fintype.card (IntegerResidueBox (fun i => intervalCellLower (a i) (P i) (k i))
        (fun i => intervalCellUpper (a i) (P i) (k i)) r v) := by
      simpa only [Fintype.card_coe] using he
    _ = _ := (rectangularResidueCount_eq_card _ _ _ _).symm

theorem boxIntervalResidue_mixture {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (P i).step k = 1) (hpos : ∀ i k, 0 < (P i).length k)
    (r v : I → ℤ) (f : IntegerResidueBox a (fun i => a i + N i) r v → ℂ) :
    (𝔼 x, f x) = ∑ k : (∀ i, (P i).Label),
      ((rectangularResidueCount (fun i => intervalCellLower (a i) (P i) (k i))
          (fun i => intervalCellUpper (a i) (P i) (k i)) r v : ℝ) /
        (∑ j : (∀ i, (P i).Label), (rectangularResidueCount
          (fun i => intervalCellLower (a i) (P i) (j i))
          (fun i => intervalCellUpper (a i) (P i) (j i)) r v : ℝ)) : ℂ) *
      (𝔼 x ∈ partitionCell (boxIntervalResidueCell a N P r v) k, f x) := by
  have hm := complex_expect_partition_count_weights (boxIntervalResidueCell a N P r v) f
  simpa only [boxIntervalResidueCell_card a N P hstep hpos r v] using hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BooleanMinorDimension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators ContDiff

variable {B F α O : Type*} [Fintype B] [Fintype F] [Fintype α]
  [DecidableEq B] [DecidableEq F] [DecidableEq α]

noncomputable def booleanSamplerMap (c : B → ℝ) (sets : O → Finset α)
    (a : BlockParameter B F α → ℝ) (o : O) : ℝ :=
  MvPolynomial.eval a (booleanSamplerPolynomial c (sets o))

noncomputable def booleanSelectedMinor (c : B → ℝ) (sets : O → Finset α)
    (block : O → B) (v : F) (r : O → Option α) : Matrix O O (MvPolynomial (BlockParameter B F α) ℝ) :=
  fun row col => MvPolynomial.pderiv (block col, v, r col) (booleanSamplerPolynomial c (sets row))

omit [DecidableEq B] [DecidableEq F] in
theorem booleanSamplerMap_formula (c : B → ℝ) (sets : O → Finset α)
    (a : BlockParameter B F α → ℝ) (o : O) :
    booleanSamplerMap c sets a o = booleanCoefficient
      (fun t => ∑ b : B, c b * ∏ k : F, ∑ r : Option α, (booleanFeature r t : ℝ) * a (b, k, r)) (sets o) := by
  simp only [booleanSamplerMap, booleanSamplerPolynomial, booleanCoefficient_map, map_sum,
    map_mul, MvPolynomial.eval_C, booleanBlockPolynomial, map_prod, booleanAffinePolynomial_eval]

omit [DecidableEq B] [DecidableEq F] in
theorem booleanSamplerMap_contDiff [Fintype O] (c : B → ℝ) (sets : O → Finset α) :
    ContDiff ℝ ∞ (booleanSamplerMap (F := F) c sets) :=
  contDiff_pi.mpr (fun o => mvPolynomial_contDiff_eval (booleanSamplerPolynomial c (sets o)))

theorem booleanSelectedMinor_degreeOf_le (c : B → ℝ) (sets : O → Finset α)
    (block : O → B) (v : F) (r : O → Option α) (row col : O) (j : BlockParameter B F α) :
    (booleanSelectedMinor c sets block v r row col).degreeOf j ≤ Fintype.card F - 1 := by
  unfold booleanSelectedMinor
  rw [booleanSamplerPolynomial_pderiv]
  exact booleanSelectedColumn_degreeOf_le c (block col) v (r col) (sets row) j

theorem booleanSelectedMinor_fderiv [Fintype O] [DecidableEq O]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) (row col : O) :
    (fderiv ℝ (booleanSamplerMap (F := F) c sets) a (Pi.single (block col, v, r col) 1)) row =
      MvPolynomial.eval a (booleanSelectedMinor c sets block v r row col) := by
  have hd := (booleanSamplerMap_contDiff (F := F) c sets).differentiable (by norm_num)
  have h := mvPolynomial_fderiv_coordinate (booleanSamplerPolynomial (F := F) c (sets row)) a
    (block col, v, r col)
  change fderiv ℝ (fun x => booleanSamplerMap c sets x row) a (Pi.single (block col, v, r col) 1) = _ at h
  rw [fderiv_apply (hd a) row] at h
  exact h

theorem booleanSelectedMinor_specialization [DecidableEq O]
    (c : B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets) (block : O → B) (v : F)
    (label : B → F → Option α)
    (hlabel : ∀ o a, (∃ k, label (block o) k = some a) ↔ a ∈ sets o) :
    (booleanSelectedMinor c sets block v (fun o => label (block o) v)).map
      (MvPolynomial.eval (blockSpecialization label)) = Matrix.diagonal (fun o => c (block o)) := by
  ext row col
  change MvPolynomial.eval (blockSpecialization label)
    (MvPolynomial.pderiv (block col, v, label (block col) v) (booleanSamplerPolynomial c (sets row))) = _
  rw [booleanSamplerPolynomial_pderiv, booleanSelectedColumn_specialization c label
    (block col) v (sets col) (sets row) (hlabel col)]
  by_cases h : row = col
  · subst row
    simp
  · have hs : sets row ≠ sets col := fun he => h (hsets he)
    simp [h, hs]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem booleanFeature_abs_le_one {α : Type*} [DecidableEq α]
    (r : Option α) (t : Finset α) : |(booleanFeature r t : ℝ)| ≤ 1 := by
  cases r with
  | none => norm_num [booleanFeature]
  | some a => simp only [booleanFeature]; split_ifs <;> norm_num

theorem booleanCoefficient_abs_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (s : Finset α) {M : ℝ}
    (hf : ∀ t ∈ s.powerset, |f t| ≤ M) :
    |booleanCoefficient f s| ≤ (2 : ℝ) ^ s.card * M := by
  unfold booleanCoefficient
  calc
    _ ≤ ∑ t ∈ s.powerset, |(-1 : ℝ) ^ (s \ t).card * f t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s.powerset, M := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hf t ht
    _ = _ := by simp

theorem booleanAffinePolynomial_eval_abs_le {B F α : Type*} [Fintype α] [DecidableEq α]
    (a : BlockParameter B F α → ℝ) (b : B) (v : F) (t : Finset α) {R : ℝ}
    (ha : ∀ j, |a j| ≤ R) :
    |MvPolynomial.eval a (booleanAffinePolynomial b v t)| ≤ ((Fintype.card α : ℝ) + 1) * R := by
  rw [booleanAffinePolynomial_eval]
  calc
    _ ≤ ∑ r : Option α, |(booleanFeature r t : ℝ) * a (b, v, r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Option α, R := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (booleanFeature_abs_le_one r t)
        (ha (b, v, r)) (abs_nonneg _) zero_le_one
    _ = _ := by simp

theorem booleanSelectedColumn_eval_abs_le {B F α : Type*}
    [Fintype F] [Fintype α] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (b : B) (v : F) (r : Option α) (s : Finset α)
    (a : BlockParameter B F α → ℝ) {R : ℝ} (ha : ∀ j, |a j| ≤ R) :
    |MvPolynomial.eval a (booleanSelectedColumn c b v r s)| ≤
      |c b| * ((2 : ℝ) ^ s.card *
        (((Fintype.card α : ℝ) + 1) * R) ^ (Fintype.card F - 1)) := by
  rw [booleanSelectedColumn, map_mul, MvPolynomial.eval_C, abs_mul, booleanCoefficient_map]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply booleanCoefficient_abs_le
  intro t _
  simp only [map_mul, MvPolynomial.eval_C, map_prod, abs_mul, Finset.abs_prod]
  calc
    _ ≤ 1 * ∏ _k ∈ Finset.univ.erase v, (((Fintype.card α : ℝ) + 1) * R) := by
      apply mul_le_mul (booleanFeature_abs_le_one r t)
      · exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun k _ => booleanAffinePolynomial_eval_abs_le a b k t ha)
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · exact zero_le_one
    _ = _ := by simp

def productMinorEntryBound (q h : ℕ) (C R : ℝ) : ℝ :=
  C * ((2 : ℝ) ^ h * (((q : ℝ) + 1) * R) ^ (h - 1))

theorem productMinorEntryBound_nonneg (q h : ℕ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ productMinorEntryBound q h C R := by
  unfold productMinorEntryBound
  positivity

theorem booleanSelectedMinor_entry_bound {B O α : Type*}
    [Fintype B] [Fintype α] [DecidableEq B] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (a : BlockParameter B (Fin h) α → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hc : ∀ o, |c (block o)| ≤ C) (ha : ∀ j, |a j| ≤ R) (row col : O) :
    |MvPolynomial.eval a (booleanSelectedMinor c sets block v r row col)| ≤
      productMinorEntryBound (Fintype.card α) h C R := by
  unfold booleanSelectedMinor
  rw [booleanSamplerPolynomial_pderiv]
  have hcol := booleanSelectedColumn_eval_abs_le c (block col) v (r col) (sets row) a ha
  simp only [Fintype.card_fin] at hcol
  have htwo : (2 : ℝ) ^ (sets row).card ≤ 2 ^ h :=
    pow_le_pow_right₀ (by norm_num) (hcard row)
  have hpower : 0 ≤ (((Fintype.card α : ℝ) + 1) * R) ^ (h - 1) := by positivity
  exact hcol.trans (mul_le_mul (hc col) (mul_le_mul_of_nonneg_right htwo hpower)
    (mul_nonneg (by positivity) hpower) hC)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def restrictBlockParameters {B O F α : Type*} (block : O → B)
    (a : BlockParameter B F α → ℝ) (j : BlockParameter O F α) : ℝ :=
  a (block j.1, j.2.1, j.2.2)

theorem booleanSelectedColumn_restrict_eval {B O F α : Type*}
    [Fintype F] [Fintype α] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (block : O → B) (a : BlockParameter B F α → ℝ)
    (o : O) (v : F) (r : Option α) (s : Finset α) :
    MvPolynomial.eval a (booleanSelectedColumn c (block o) v r s) =
      MvPolynomial.eval (restrictBlockParameters block a)
        (booleanSelectedColumn (c ∘ block) o v r s) := by
  simp only [booleanSelectedColumn, map_mul, MvPolynomial.eval_C, booleanCoefficient_map,
    map_prod, booleanAffinePolynomial_eval, Function.comp_apply, restrictBlockParameters]

theorem booleanSelectedMinor_restrict_eval {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) :
    (booleanSelectedMinor c sets block v r).map (MvPolynomial.eval a) =
      (booleanSelectedMinor (c ∘ block) sets id v r).map
        (MvPolynomial.eval (restrictBlockParameters block a)) := by
  ext row col
  change MvPolynomial.eval a (MvPolynomial.pderiv (block col, v, r col) _) =
    MvPolynomial.eval (restrictBlockParameters block a) (MvPolynomial.pderiv (col, v, r col) _)
  rw [booleanSamplerPolynomial_pderiv, booleanSamplerPolynomial_pderiv]
  exact booleanSelectedColumn_restrict_eval c block a col v (r col) (sets row)

end Erdos3

end

section

namespace Erdos3

theorem exists_allocated_boolean_labels {B O α : Type*} [DecidableEq α]
    (sets : O → Finset α) (h : ℕ) (hcard : ∀ o, (sets o).card ≤ h)
    (block : O → B) (hblock : Function.Injective block) :
    ∃ label : B → Fin h → Option α,
      ∀ o a, (∃ k, label (block o) k = some a) ↔ a ∈ sets o := by
  classical
  choose label hlabel using fun o => exists_padded_boolean_labels (sets o) h (hcard o)
  refine ⟨Function.extend block label (fun _ _ => none), ?_⟩
  intro o a
  simpa only [hblock.extend_apply] using hlabel o a

theorem exists_boolean_minor_specialization {B O α : Type*}
    [Fintype B] [Fintype α] [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    (block : O → B) (hblock : Function.Injective block) :
    ∃ (r : O → Option α) (a₀ : BlockParameter B (Fin h) α → ℝ),
      (∀ j, |a₀ j| ≤ 1) ∧
      (booleanSelectedMinor c sets block (⟨0, hh⟩ : Fin h) r).map (MvPolynomial.eval a₀) =
        Matrix.diagonal (fun o => c (block o)) := by
  obtain ⟨label, hlabel⟩ := exists_allocated_boolean_labels sets h hcard block hblock
  let v : Fin h := ⟨0, hh⟩
  have habs : ∀ j : BlockParameter B (Fin h) α, |blockSpecialization label j| ≤ 1 :=
    blockSpecialization_abs_le_one label
  have hdiag := booleanSelectedMinor_specialization c sets hsets block v label hlabel
  refine ⟨(fun o => label (block o) v), blockSpecialization label, ?_, ?_⟩
  · exact habs
  · exact hdiag

theorem blockParameter_card {B α : Type*} [Fintype B] [Fintype α] (h : ℕ) :
    Fintype.card (BlockParameter B (Fin h) α) = Fintype.card B * (h * (Fintype.card α + 1)) := by
  simp only [BlockParameter, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem booleanAffinePolynomial_pderiv_eval_abs_le {B F α : Type*}
    [Fintype α] [DecidableEq B] [DecidableEq F] [DecidableEq α]
    (a : BlockParameter B F α → ℝ) (b : B) (v : F) (t : Finset α)
    (j : BlockParameter B F α) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j (booleanAffinePolynomial b v t))| ≤ 1 := by
  rcases j with ⟨b₀, v₀, r⟩
  rw [booleanAffinePolynomial_pderiv]
  split_ifs
  · simpa only [MvPolynomial.eval_C] using booleanFeature_abs_le_one r t
  · simp

theorem booleanSelectedColumn_pderiv_eval_abs_le {B F α : Type*}
    [Fintype F] [Fintype α] [DecidableEq B] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (b : B) (v : F) (r : Option α) (s : Finset α)
    (a : BlockParameter B F α → ℝ) {R : ℝ} (hR : 1 ≤ R) (ha : ∀ j, |a j| ≤ R)
    (j : BlockParameter B F α) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j (booleanSelectedColumn c b v r s))| ≤
      |c b| * ((2 : ℝ) ^ s.card *
        (Fintype.card F * (((Fintype.card α : ℝ) + 1) * R) ^ Fintype.card F)) := by
  let L : ℝ := ((Fintype.card α : ℝ) + 1) * R
  have hL : 1 ≤ L := by
    dsimp [L]
    have hq : 0 ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hq (zero_le_one.trans hR)]
  rw [booleanSelectedColumn, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C,
    abs_mul, pderiv_booleanCoefficient, booleanCoefficient_map]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply booleanCoefficient_abs_le
  intro t _
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, abs_mul]
  have hd := mvPolynomial_prod_pderiv_eval_abs_le (Finset.univ.erase v)
    (fun k => booleanAffinePolynomial b k t) j a hL
    (fun k _ => booleanAffinePolynomial_eval_abs_le a b k t ha)
    (fun k _ => booleanAffinePolynomial_pderiv_eval_abs_le a b k t j)
  have hn : (Finset.univ.erase v).card ≤ Fintype.card F :=
    (Finset.card_erase_le).trans_eq (Finset.card_univ)
  have hpow := pow_le_pow_right₀ hL hn
  calc
    _ ≤ 1 * ((Finset.univ.erase v).card * L ^ (Finset.univ.erase v).card) :=
      mul_le_mul (booleanFeature_abs_le_one r t) hd (abs_nonneg _) zero_le_one
    _ ≤ Fintype.card F * L ^ Fintype.card F := by
      rw [one_mul]
      exact mul_le_mul (Nat.cast_le.mpr hn) hpow (pow_nonneg (zero_le_one.trans hL) _) (by positivity)

def productMinorPartialBound (q h : ℕ) (C R : ℝ) : ℝ :=
  C * ((2 : ℝ) ^ h * (h * (((q : ℝ) + 1) * R) ^ h))

theorem productMinorPartialBound_nonneg (q h : ℕ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ productMinorPartialBound q h C R := by
  unfold productMinorPartialBound
  positivity

theorem booleanSelectedMinor_partial_bound {B O α : Type*}
    [Fintype B] [Fintype α] [DecidableEq B] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (a : BlockParameter B (Fin h) α → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hc : ∀ o, |c (block o)| ≤ C) (ha : ∀ j, |a j| ≤ R)
    (row col : O) (j : BlockParameter B (Fin h) α) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j (booleanSelectedMinor c sets block v r row col))| ≤
      productMinorPartialBound (Fintype.card α) h C R := by
  unfold booleanSelectedMinor
  rw [booleanSamplerPolynomial_pderiv]
  have hd := booleanSelectedColumn_pderiv_eval_abs_le c (block col) v (r col) (sets row) a hR ha j
  simp only [Fintype.card_fin] at hd
  have htwo : (2 : ℝ) ^ (sets row).card ≤ 2 ^ h :=
    pow_le_pow_right₀ (by norm_num) (hcard row)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hpos : 0 ≤ (h : ℝ) * (((Fintype.card α : ℝ) + 1) * R) ^ h := by positivity
  exact hd.trans (mul_le_mul (hc col) (mul_le_mul_of_nonneg_right htwo hpos)
    (mul_nonneg (by positivity) hpos) hC)

end Erdos3

end

section

namespace Erdos3

theorem mvPolynomial_eq_constant_of_degreeOf_zero {I : Type*}
    (p : MvPolynomial I ℝ) (hp : ∀ i, p.degreeOf i = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  apply MvPolynomial.vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hp i)

theorem booleanLinearMinor_eval_eq {B O α : Type*}
    [Fintype B] [Fintype α] [DecidableEq B] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (r : O → Option α)
    (a a₀ : BlockParameter B (Fin 1) α → ℝ) :
    (booleanSelectedMinor c sets block (0 : Fin 1) r).map (MvPolynomial.eval a) =
      (booleanSelectedMinor c sets block (0 : Fin 1) r).map (MvPolynomial.eval a₀) := by
  ext row col
  have hdeg (i : BlockParameter B (Fin 1) α) :
      (booleanSelectedMinor c sets block (0 : Fin 1) r row col).degreeOf i = 0 := by
    have h := booleanSelectedMinor_degreeOf_le c sets block (0 : Fin 1) r row col i
    simp only [Fintype.card_fin, Nat.sub_self] at h
    exact Nat.eq_zero_of_le_zero h
  have hconst := mvPolynomial_eq_constant_of_degreeOf_zero
    (booleanSelectedMinor c sets block (0 : Fin 1) r row col) hdeg
  change MvPolynomial.eval a _ = MvPolynomial.eval a₀ _
  rw [hconst]
  simp only [MvPolynomial.eval_C]

theorem exists_boolean_linear_minor_uniform_lower {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (hcard : ∀ o, (sets o).card ≤ 1) (block : O → B) (hblock : Function.Injective block)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ o, c₀ ≤ |c (block o)|) :
    ∃ r : O → Option α, ∀ a : BlockParameter B (Fin 1) α → ℝ,
      c₀ ^ Fintype.card O ≤
        |((booleanSelectedMinor c sets block (0 : Fin 1) r).map (MvPolynomial.eval a)).det| := by
  obtain ⟨r, a₀, _, hdiag⟩ :=
    exists_boolean_minor_specialization c sets hsets 1 Nat.zero_lt_one hcard block hblock
  refine ⟨r, ?_⟩
  intro a
  have hdiag' : (booleanSelectedMinor c sets block (0 : Fin 1) r).map (MvPolynomial.eval a) =
      Matrix.diagonal (fun o => c (block o)) :=
    (booleanLinearMinor_eval_eq c sets block r a a₀).trans hdiag
  have h := polynomial_det_value_abs_lower
    (booleanSelectedMinor c sets block (0 : Fin 1) r) a (fun o => c (block o)) hdiag' hc₀ hc
  simp only [RingHom.map_det, RingHom.mapMatrix_apply] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

noncomputable def booleanMinorDeterminant {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) : ℝ :=
  ((booleanSelectedMinor c sets block v r).map (MvPolynomial.eval a)).det

theorem booleanMinorDeterminant_contDiff {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α) :
    ContDiff ℝ ∞ (booleanMinorDeterminant c sets block v r) := by
  change ContDiff ℝ ∞ (fun a => ((booleanSelectedMinor c sets block v r).map (MvPolynomial.eval a)).det)
  rw [polynomial_det_eval_function]
  exact mvPolynomial_contDiff_eval _

def productMinorDeterminantDerivativeBound (n j q h : ℕ) (C R : ℝ) : ℝ :=
  n * (j.factorial * (j * productMinorPartialBound q h C R *
    (1 + productMinorEntryBound q h C R) ^ j))

theorem productMinorDeterminantDerivativeBound_nonneg (n j q h : ℕ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ productMinorDeterminantDerivativeBound n j q h C R := by
  have he := productMinorEntryBound_nonneg q h hC hR
  have hd := productMinorPartialBound_nonneg q h hC hR
  unfold productMinorDeterminantDerivativeBound
  positivity

theorem booleanMinorDeterminant_fderiv_norm_le {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (a : BlockParameter B (Fin h) α → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hc : ∀ o, |c (block o)| ≤ C) (ha : ∀ j, |a j| ≤ R) :
    ‖fderiv ℝ (booleanMinorDeterminant c sets block v r) a‖ ≤
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have he := productMinorEntryBound_nonneg (Fintype.card α) h hC hR0
  have hL : 1 ≤ 1 + productMinorEntryBound (Fintype.card α) h C R := by linarith
  have hentry (row col : O) :
      |MvPolynomial.eval a (booleanSelectedMinor c sets block v r row col)| ≤
        1 + productMinorEntryBound (Fintype.card α) h C R := by
    have hbound := booleanSelectedMinor_entry_bound c sets block v r hcard a hC hR0 hc ha row col
    linarith
  exact polynomial_det_fderiv_norm_le (booleanSelectedMinor c sets block v r) a hL
    (productMinorPartialBound_nonneg _ _ hC hR0) hentry
    (booleanSelectedMinor_partial_bound c sets block v r hcard a hC hR hc ha)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem realAffineCube_abs_le {α K : Type*} [Fintype α]
    (root : K → ℝ) (difference : α → K → ℝ)
    (hroot : ∀ k, |root k| ≤ 1) (hd : ∀ r k, |difference r k| ≤ 1)
    (t : Finset α) (k : K) :
    |realAffineCube root difference t k| ≤ (Fintype.card α : ℝ) + 1 := by
  unfold realAffineCube
  calc
    _ ≤ |root k| + |∑ r ∈ t, difference r k| := abs_add_le _ _
    _ ≤ 1 + ∑ r ∈ t, |difference r k| :=
      add_le_add (hroot k) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ _r ∈ t, (1 : ℝ) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun r _ => hd r k))
    _ = 1 + t.card := by simp
    _ ≤ (Fintype.card α : ℝ) + 1 := by
      have hc : (t.card : ℝ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ t
      linarith

theorem real_monomial_eval_abs_le {K : Type*} (e : K →₀ ℕ) (x : K → ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hx : ∀ k, |x k| ≤ C) {h : ℕ}
    (he : e.sum (fun _ n => n) ≤ h) :
    |MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℝ))| ≤ C ^ h := by
  classical
  rw [MvPolynomial.eval_monomial, one_mul]
  change |∏ k ∈ e.support, x k ^ e k| ≤ _
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ k ∈ e.support, C ^ e k := by
      apply Finset.prod_le_prod₀ (fun k _ => abs_nonneg _)
      intro k _
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx k) _
    _ = C ^ e.sum (fun _ n => n) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ C ^ h := pow_le_pow_right₀ hC he

theorem boundedDegreeRealJetMatrix_entry_bound {α K O : Type*}
    [Fintype α] [DecidableEq α]
    (root : K → ℝ) (difference : α → K → ℝ)
    (hroot : ∀ k, |root k| ≤ 1) (hd : ∀ r k, |difference r k| ≤ 1)
    (h : ℕ) (rows : O → Finset α) (o : O) (e : BoundedIntegerExponent K h) :
    |boundedDegreeRealJetMatrix root difference h rows o e| ≤
      (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ h := by
  have hb := booleanCoefficient_abs_le
    (fun t => MvPolynomial.eval (realAffineCube root difference t)
      (MvPolynomial.monomial e.val (1 : ℝ))) (rows o)
    (fun t _ => real_monomial_eval_abs_le e.val _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (realAffineCube_abs_le root difference hroot hd t) e.property)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem exists_boolean_minor_sublevel_bound {O α : Type*}
    [Fintype O] [Fintype α] [DecidableEq O] [DecidableEq α]
    (c : O → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c o|) :
    ∃ r : O → Option α, ∀ (d : ℕ), 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ (Ω : Set (Fin N → ℝ)) (R u : ℝ), 1 ≤ R →
      (∀ x ∈ Ω, ∀ j, |x j| ≤ R) → 0 < u →
      volume.real (Ω ∩ {x | |((booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r).map
        (MvPolynomial.eval (x ∘ e))).det| ≤ u}) ≤
        R ^ N * multivariateSublevelConstant N d *
          (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨r, a₀, ha₀, hdiag⟩ :=
    exists_boolean_minor_specialization c sets hsets h hh hcard id Function.injective_id
  refine ⟨r, ?_⟩
  intro d hd hdeg Ω R u hR hΩ hu
  have hM : ∀ a b j, (booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r a b).degreeOf j ≤
      h - 1 := by
    intro a b j
    simpa only [Fintype.card_fin] using
      booleanSelectedMinor_degreeOf_le c sets id (⟨0, hh⟩ : Fin h) r a b j
  exact reindexed_polynomial_det_sublevel_bound e hN hd hdeg
    (booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r) hM a₀ ha₀ c hdiag hc₀ hc Ω hR hΩ hu

theorem exists_weighted_boolean_minor_sublevel_bound {O α : Type*}
    [Fintype O] [Fintype α] [DecidableEq O] [DecidableEq α]
    (c : O → ℝ) (sets : O → Finset α) (hsets : Function.Injective sets)
    (h : ℕ) (hh : 0 < h) (hcard : ∀ o, (sets o).card ≤ h)
    {N : ℕ} (e : BlockParameter O (Fin h) α ≃ Fin N) (hN : 0 < N)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ o, c₀ ≤ |c o|) :
    ∃ r : O → Option α, ∀ (d : ℕ), 0 < d → Fintype.card O * (h - 1) ≤ d →
      ∀ (Ω : Set (Fin N → ℝ)), MeasurableSet Ω →
      ∀ (R u : ℝ), 1 ≤ R → (∀ x ∈ Ω, ∀ j, |x j| ≤ R) →
      ∀ (ρ : (Fin N → ℝ) → ℝ), IntegrableOn ρ Ω →
      ∀ (H : ℝ), 0 ≤ H → (∀ x ∈ Ω, ρ x ≤ H) → 0 < u →
      (∫ x in Ω ∩ {x | |((booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r).map
        (MvPolynomial.eval (x ∘ e))).det| ≤ u}, ρ x) ≤
        H * (R ^ N * multivariateSublevelConstant N d) *
          (u * (d + 1 : ℝ) ^ N / c₀ ^ Fintype.card O) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  obtain ⟨r, a₀, ha₀, hdiag⟩ :=
    exists_boolean_minor_specialization c sets hsets h hh hcard id Function.injective_id
  refine ⟨r, ?_⟩
  intro d hd hdeg Ω hΩm R u hR hΩ ρ hρ H hH hbound hu
  have hM : ∀ a b j, (booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r a b).degreeOf j ≤
      h - 1 := by
    intro a b j
    simpa only [Fintype.card_fin] using
      booleanSelectedMinor_degreeOf_le c sets id (⟨0, hh⟩ : Fin h) r a b j
  exact weighted_reindexed_polynomial_det_sublevel_bound e hN hd hdeg
    (booleanSelectedMinor c sets id (⟨0, hh⟩ : Fin h) r) hM a₀ ha₀ c hdiag hc₀ hc
    Ω hΩm hR hΩ ρ hρ hH hbound hu

end Erdos3

end

section

namespace Erdos3

noncomputable def booleanBlockParameterEquiv (O α : Type*) [Fintype O] [Fintype α] (h : ℕ) :
    BlockParameter O (Fin h) α ≃ Fin (Fintype.card O * (h * (Fintype.card α + 1))) :=
  Fintype.equivFinOfCardEq (blockParameter_card h)

theorem boolean_minor_parameter_count_pos (O α : Type*) [Fintype O] [Nonempty O]
    [Fintype α] {h : ℕ} (hh : 0 < h) :
    0 < Fintype.card O * (h * (Fintype.card α + 1)) :=
  Nat.mul_pos Fintype.card_pos (Nat.mul_pos hh (Nat.succ_pos _))

theorem boolean_minor_degree_bound_pos (O : Type*) [Fintype O] [Nonempty O]
    {h : ℕ} (hh : 1 < h) : 0 < Fintype.card O * (h - 1) :=
  Nat.mul_pos Fintype.card_pos (Nat.sub_pos_of_lt hh)

abbrev BoundedBooleanMonomial (α : Type*) (h : ℕ) := {s : Finset α // s.card ≤ h}

instance boundedBooleanMonomialNonempty (α : Type*) (h : ℕ) :
    Nonempty (BoundedBooleanMonomial α h) :=
  ⟨⟨∅, by simp⟩⟩

theorem boundedBooleanMonomial_injective (α : Type*) (h : ℕ) :
    Function.Injective (fun s : BoundedBooleanMonomial α h => s.val) :=
  Subtype.val_injective

theorem boundedBooleanMonomial_card_le (α : Type*) (h : ℕ)
    (s : BoundedBooleanMonomial α h) : s.val.card ≤ h := s.property

theorem boundedBooleanMonomial_parameter_count_pos (α : Type*) [Fintype α]
    [DecidableEq α] {h : ℕ} (hh : 0 < h) :
    0 < Fintype.card (BoundedBooleanMonomial α h) * (h * (Fintype.card α + 1)) :=
  boolean_minor_parameter_count_pos (BoundedBooleanMonomial α h) α hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubeTranslation
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [DecidableEq A]

def translateSupport (a : A) (Q : Finset A) : Finset A := Q.image (fun x ↦ a + x)

theorem mem_translateSupport (a : A) (Q : Finset A) (x : A) :
    x ∈ translateSupport a Q ↔ x - a ∈ Q := by
  rw [translateSupport, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - a, hx, by abel⟩

theorem card_translateSupport (a : A) (Q : Finset A) : (translateSupport a Q).card = Q.card :=
  Finset.card_image_of_injective Q (fun _ _ h ↦ add_left_cancel h)

def supportedCubeTranslateEquiv (j : ℕ) (Q : Finset A) (a : A) :
    SupportedCube j (Q : Set A) ≃ SupportedCube j (translateSupport a Q : Set A) where
  toFun p := ⟨(p.val.1, a + p.val.2), fun ω ↦ by
    apply (mem_translateSupport a Q _).mpr
    simpa only [Finset.mem_coe, add_sub_cancel_left, add_assoc, add_sub_cancel_right] using p.property ω⟩
  invFun p := ⟨(p.val.1, p.val.2 - a), fun ω ↦ by
    have h := (mem_translateSupport a Q _).mp (p.property ω)
    simpa only [Finset.mem_coe, sub_add_eq_add_sub] using h⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1, (a + p.val.2) - a) = p.val
    apply Prod.ext
    · rfl
    · simp
  right_inv p := by
    apply Subtype.ext
    change (p.val.1, a + (p.val.2 - a)) = p.val
    apply Prod.ext
    · rfl
    · simp

theorem card_supportedCube_translate (j : ℕ) (Q : Finset A) (a : A) :
    Nat.card (SupportedCube j (translateSupport a Q : Set A)) =
      Nat.card (SupportedCube j (Q : Set A)) :=
  (Nat.card_congr (supportedCubeTranslateEquiv j Q a)).symm

omit [DecidableEq A] in
theorem mixedCubeProduct_translate {j : ℕ} (F : (Fin j → Bool) → A → ℂ)
    (a : A) (ds : Fin j → A) (x : A) :
    mixedCubeProduct F ds (a + x) = mixedCubeProduct (fun ω y ↦ F ω (a + y)) ds x := by
  simp only [mixedCubeProduct, add_assoc]

theorem supportedCubeSum_translate (j : ℕ) (Q : Finset A) (a : A)
    (F : (Fin j → Bool) → A → ℂ) :
    supportedCubeSum j (translateSupport a Q : Set A) F =
      supportedCubeSum j (Q : Set A) (fun ω x ↦ F ω (a + x)) := by
  symm
  apply Fintype.sum_equiv (supportedCubeTranslateEquiv j Q a)
  intro p
  exact (mixedCubeProduct_translate F a p.val.1 p.val.2).symm

theorem finiteSupportGowersNorm_translate (j : ℕ) (Q : Finset A) (a : A) (f : A → ℂ) :
    finiteSupportGowersNorm j (translateSupport a Q) f =
      finiteSupportGowersNorm j Q (fun x ↦ f (a + x)) := by
  simp only [finiteSupportGowersNorm, supportedCubeSum_translate, card_supportedCube_translate]

theorem ReflectsPairSums.translate {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (a : A) :
    ReflectsPairSums φ (translateSupport a Q : Set A) := by
  intro b hb c hc d hd e he hrel
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
  simp only [map_add] at hrel
  have hr : φ x + φ y = φ z + φ w := by
    apply add_left_cancel (a := φ a + φ a)
    calc
      _ = (φ a + φ x) + (φ a + φ y) := by abel
      _ = (φ a + φ z) + (φ a + φ w) := hrel
      _ = _ := by abel
  have hsum := hφ x hx y hy z hz w hw hr
  calc
    (a + x) + (a + y) = (a + a) + (x + y) := by abel
    _ = (a + a) + (z + w) := by rw [hsum]
    _ = _ := by abel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PivotJacobianBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def pivotSliceProfile (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (v : I → ℝ) (y : J → ℝ) : ℝ := f (y, A.symm (v - B y))

noncomputable def pivotGraphLipschitz (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) : ℝ≥0 :=
  max 1 (‖A.symm.toContinuousLinearMap‖₊ * ‖B‖₊)

theorem pivotSliceProfile_lipschitz (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (v : I → ℝ) :
    LipschitzWith (K * pivotGraphLipschitz A B) (pivotSliceProfile A B f v) := by
  have hs : LipschitzWith ‖B‖₊ (fun y => v - B y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [dist_sub_left] using B.lipschitzWith.dist_le_mul y z
  exact hf.comp (LipschitzWith.id.prodMk (A.symm.toContinuousLinearMap.lipschitzWith.comp hs))

theorem pivotSliceProfile_zero_outside (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ} {R : ℝ}
    (hf : ∀ p, R < ‖p‖ → f p = 0) (v : I → ℝ) (y : J → ℝ) (hy : R < ‖y‖) :
    pivotSliceProfile A B f v y = 0 :=
  hf _ (hy.trans_le (norm_fst_le (y, A.symm (v - B y))))

theorem pivotSliceProfile_integrable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Continuous f) {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (v : I → ℝ) :
    Integrable (pivotSliceProfile A B f v) := by
  have hc : Continuous (pivotSliceProfile A B f v) := by
    unfold pivotSliceProfile
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : J → ℝ) R)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hy (pivotSliceProfile_zero_outside A B hsupport v y h)

omit [Fintype I] in
theorem pivotOutputDensity_slice_formula (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℝ) :
    pivotOutputDensity A B f v = inverseJacobian A * ∫ y, pivotSliceProfile A B f v y :=
  pivotOutputDensity_formula A B f v

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem coordinateMatrix_entry_le_norm (f : (J → ℝ) →L[ℝ] (I → ℝ)) (i : I) (j : J) :
    |(LinearMap.toMatrix' f.toLinearMap) i j| ≤ ‖f‖ := by
  rw [LinearMap.toMatrix'_apply]
  calc
    |f (Pi.single j 1) i| ≤ ‖f (Pi.single j 1)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f (Pi.single j 1)) i
    _ ≤ ‖f‖ * ‖(Pi.single j 1 : J → ℝ)‖ := f.le_opNorm (Pi.single j 1)
    _ = ‖f‖ := by rw [Pi.norm_single, norm_one, mul_one]

theorem inverseJacobian_le_norm_bound (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) {U : ℝ}
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ U) :
    inverseJacobian A ≤ (Fintype.card I).factorial * U ^ Fintype.card I := by
  have h := matrix_det_abs_le_uniform_bound
    (LinearMap.toMatrix' A.symm.toContinuousLinearMap.toLinearMap)
    (fun i j => (coordinateMatrix_entry_le_norm A.symm.toContinuousLinearMap i j).trans hA)
  rw [LinearMap.det_toMatrix'] at h
  exact h

omit [DecidableEq I] [DecidableEq J] in
theorem pivotGraphLipschitz_le_norm_bounds (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {U V : ℝ}
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ U) (hB : ‖B‖ ≤ V) :
    (pivotGraphLipschitz A B : ℝ) ≤ max 1 (U * V) := by
  change max 1 (‖A.symm.toContinuousLinearMap‖ * ‖B‖) ≤ max 1 (U * V)
  exact max_le_max le_rfl (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RealGridSeparation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem eq_zero_of_mem_realDenominatorGrid_of_abs_lt {ι : Type*} {l : ℕ}
    (hl : 0 < l) {v : ι → ℝ} (hv : v ∈ realDenominatorGrid l)
    (hsmall : ∀ i, |v i| < 1 / (l : ℝ)) : v = 0 := by
  obtain ⟨z, hz⟩ := hv
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  funext i
  have hzi : (z i : ℝ) = (l : ℝ) * v i := congrFun hz i
  have habs : |(z i : ℝ)| < 1 := by
    rw [hzi, abs_mul, abs_of_pos hl']
    simpa only [mul_comm] using (lt_div_iff₀ hl').mp (hsmall i)
  have hz0 : z i = 0 := by
    have h : |z i| < (1 : ℤ) := by exact_mod_cast habs
    have := abs_lt.mp h
    omega
  have hv0 : (l : ℝ) * v i = 0 := by simpa only [hz0, Int.cast_zero] using hzi.symm
  exact (mul_eq_zero.mp hv0).resolve_left hl'.ne'

theorem exists_large_coordinate_of_mem_realDenominatorGrid {ι : Type*} {l : ℕ}
    (hl : 0 < l) {v : ι → ℝ} (hv : v ∈ realDenominatorGrid l) (hne : v ≠ 0) :
    ∃ i, 1 / (l : ℝ) ≤ |v i| := by
  by_contra! h
  exact hne (eq_zero_of_mem_realDenominatorGrid_of_abs_lt hl hv h)

end Erdos3

end

end OAI
end

