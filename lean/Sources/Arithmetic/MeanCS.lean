import Mathlib

/-!
Finite complex averaging for both stages of the bilinear argument.
The first Cauchy--Schwarz step discards arbitrary coefficients in one
variable. The second variant allows a controlled change of the domain.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean

variable {V U : Type*}

theorem norm_avg (S : Finset V) (F : V → ℂ) :
    ‖𝔼 x ∈ S, F x‖ ≤ 𝔼 x ∈ S, ‖F x‖ := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem avg_sq (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) :
    (𝔼 x ∈ S, g x)^2 ≤ 𝔼 x ∈ S, g x ^ 2 := by
  simpa only [mul_one,one_pow,expect_const hS] using
    expect_mul_sq_le_sq_mul_sq S g (fun _ => (1 : ℝ))

theorem avg_pow_two (S : Finset V) (hS : S.Nonempty) (g : V → ℝ) (n : ℕ) :
    (𝔼 x ∈ S, g x)^(2^n) ≤ 𝔼 x ∈ S, g x ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using avg_sq S hS g
    rw [pow_succ,pow_mul]
    simp_rw [pow_mul]
    refine le_trans (pow_le_pow_left₀ ?_ ih 2) (avg_sq S hS _)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ,pow_mul]
    exact sq_nonneg _

theorem weighted_cs (S : Finset V) (hS : S.Nonempty) (a F : V → ℂ)
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) :
    ‖𝔼 x ∈ S, a x * F x‖^2 ≤ 𝔼 x ∈ S, ‖F x‖^2 := by
  have h : ‖𝔼 x ∈ S, a x * F x‖ ≤ 𝔼 x ∈ S, ‖F x‖ := by
    refine (norm_avg S _).trans (expect_le_expect ?_)
    intro x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha x hx)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (avg_sq S hS _)

theorem square_identity (H : Finset U) (f : U → ℂ) :
    ((‖𝔼 h ∈ H, f h‖^2 : ℝ) : ℂ) =
      𝔼 h ∈ H, 𝔼 k ∈ H, f h * conj (f k) := by
  rw [Complex.sq_norm,← Complex.mul_conj, map_expect,expect_mul_expect]

theorem norm_square_avg (S : Finset V) (H : Finset U) (F : V → U → ℂ) :
    (𝔼 x ∈ S, ‖𝔼 h ∈ H, F x h‖^2) =
      ‖𝔼 h ∈ H, 𝔼 k ∈ H, 𝔼 x ∈ S, F x h * conj (F x k)‖ := by
  have he : 0 ≤ 𝔼 x ∈ S, ‖𝔼 h ∈ H, F x h‖^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  conv_lhs => rw [← Real.norm_of_nonneg he, ← Complex.norm_real, Complex.ofReal_expect]
  simp_rw [square_identity]
  rw [expect_comm S H]
  simp_rw [expect_comm S H]

theorem correlation_cs (S : Finset V) (H : Finset U) (hS : S.Nonempty)
    (a : V → ℂ) (F : V → U → ℂ) (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) :
    ‖𝔼 x ∈ S, a x * (𝔼 h ∈ H, F x h)‖^2 ≤
      𝔼 h ∈ H, 𝔼 k ∈ H, ‖𝔼 x ∈ S, F x h * conj (F x k)‖ := by
  refine (weighted_cs S hS a _ ha).trans ?_
  rw [norm_square_avg]
  exact (norm_avg H _).trans (expect_le_expect fun _ _ => norm_avg H _)

theorem bilinear_cs (S : Finset V) (H : Finset U) (hS : S.Nonempty)
    (a : V → ℂ) (b : U → ℂ) (F : V → U → ℂ)
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (hb : ∀ h ∈ H, ‖b h‖ ≤ 1) :
    ‖𝔼 x ∈ S, a x * (𝔼 h ∈ H, b h * F x h)‖^2 ≤
      𝔼 h ∈ H, 𝔼 k ∈ H, ‖𝔼 x ∈ S, F x h * conj (F x k)‖ := by
  refine (correlation_cs S H hS a (fun x h => b h * F x h) ha).trans ?_
  refine expect_le_expect fun h hh => expect_le_expect fun k hk => ?_
  have hu (x : V) : b h * F x h * conj (b k * F x k) =
      (b h * conj (b k)) * (F x h * conj (F x k)) := by
    rw [map_mul]
    ring
  simp_rw [hu,← mul_expect,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb h hh)).trans (hb k hk))

theorem sq_le_error {x y δ : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hd : 0 ≤ δ)
    (h : x ≤ y + δ) : x^2 ≤ y^2 + 2*δ := by
  nlinarith [mul_le_mul_of_nonneg_left h hx, mul_le_of_le_one_left hd h1, sq_nonneg (x-y)]

theorem pow_two_le_error {x y δ : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hd : 0 ≤ δ)
    (h : x ≤ y + δ) (n : ℕ) : x^(2^n) ≤ y^(2^n) + 2^n * δ := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hs := sq_le_error (pow_nonneg hx (2^n)) (pow_le_one₀ hx h1) (by positivity) ih
    rw [pow_succ (2:ℕ) n,pow_mul,pow_mul,pow_succ (2:ℝ) n]
    linarith

theorem avg_le_one (S : Finset V) (hS : S.Nonempty) (F : V → ℂ)
    (hF : ∀ x ∈ S, ‖F x‖ ≤ 1) : ‖𝔼 x ∈ S, F x‖ ≤ 1 :=
  (norm_avg S F).trans (expect_le hS hF)

/-- A short shift that annihilates a single factor. No regularity in the
    coefficients is used. The cost here is the actual translation error. -/
theorem shift_cs [AddCommGroup V] (S : Finset V) (H : Finset U)
    (hS : S.Nonempty) (hH : H.Nonempty) (v : U → V) (a F : V → ℂ)
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (hF : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hi : ∀ x ∈ S, ∀ h ∈ H, a (x + v h) = a x)
    {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ h ∈ H, ‖(𝔼 x ∈ S, a x * F x) -
      𝔼 x ∈ S, a (x + v h) * F (x + v h)‖ ≤ δ) :
    ‖𝔼 x ∈ S, a x * F x‖^2 ≤
      (𝔼 h ∈ H, 𝔼 k ∈ H, ‖𝔼 x ∈ S, F (x + v h) * conj (F (x + v k))‖) + 2*δ := by
  have h1 : ‖𝔼 x ∈ S, a x * F x‖ ≤ 1 := by
    apply avg_le_one S hS
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha x hx)).trans (hF x hx)
  have hm : ‖(𝔼 x ∈ S, a x * F x) -
      𝔼 x ∈ S, a x * (𝔼 h ∈ H, F (x + v h))‖ ≤ δ := by
    have hz : (𝔼 x ∈ S, a x * (𝔼 h ∈ H, F (x + v h))) =
        𝔼 h ∈ H, 𝔼 x ∈ S, a (x + v h) * F (x + v h) := by
      simp_rw [mul_expect]
      rw [expect_comm S H]
      refine expect_congr rfl fun h hh => expect_congr rfl fun x hx => ?_
      rw [hi x hx h hh]
    rw [hz, ← expect_const hH (𝔼 x ∈ S, a x * F x), ← expect_sub_distrib]
    exact (norm_avg H _).trans (expect_le hH he)
  have hs := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hm)).2
  refine (sq_le_error (norm_nonneg _) h1 hd (by linarith : _ ≤
    ‖𝔼 x ∈ S, a x * (𝔼 h ∈ H, F (x + v h))‖ + δ)).trans ?_
  exact add_le_add_left (correlation_cs S H hS a (fun x h => F (x + v h)) ha) _

end AstraMean
#check AstraMean.bilinear_cs
#print axioms AstraMean.avg_pow_two
#print axioms AstraMean.correlation_cs
#print axioms AstraMean.bilinear_cs

#check AstraMean.shift_cs
#print axioms AstraMean.pow_two_le_error
#print axioms AstraMean.shift_cs
