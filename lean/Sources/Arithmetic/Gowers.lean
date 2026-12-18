import AstraDirections

/-!
Finite-group Gowers moments and the mass of the pushforward of a finite set.
For the order-two estimate below, the shift distribution may be arbitrary.
-/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean

variable {G U V : Type*} [AddCommGroup G] [Fintype G]

/-- The order-(r+1) Gowers moment. Independent shift pairs allow a direct
    comparison to the short-shift averages. -/
def gowers : ℕ → (G → ℂ) → ℝ
  | 0,f => ‖𝔼 t, f t‖^2
  | r+1,f => 𝔼 a, 𝔼 b, gowers r (diff a b f)

theorem gowers_nonneg (r : ℕ) (f : G → ℂ) : 0 ≤ gowers r f := by
  induction r generalizing f with
  | zero => exact sq_nonneg _
  | succ r ih =>
    rw [gowers]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => ih _

theorem gowers_translate (r : ℕ) (f : G → ℂ) (t : G) :
    gowers r (fun x => f (x+t)) = gowers r f := by
  induction r generalizing f with
  | zero =>
    have h : (𝔼 x, f (x+t)) = 𝔼 x, f x :=
      Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
    rw [gowers,gowers,h]
  | succ r ih =>
    rw [gowers,gowers]
    refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
    have h : diff a b (fun x => f (x+t)) = (fun x => diff a b f (x+t)) := by
      funext x
      simp only [diff,add_right_comm x a t,add_right_comm x b t]
    rw [h,ih]

/-- The usual single-shift recursion. -/
theorem gowers_succ (r : ℕ) (f : G → ℂ) :
    gowers (r+1) f = 𝔼 h, gowers r (fun x => f x * conj (f (x+h))) := by
  rw [gowers]
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 h, gowers r (fun x => f x * conj (f (x+h))))]
  refine expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.subRight a) _ _ ?_
  intro b
  have h : diff a b f = (fun x => f (x+a) * conj (f (x+a+(b-a)))) := by
    funext x
    rw [diff,show x+a+(b-a) = x+b by abel]
  change gowers r (diff a b f) = gowers r (fun x => f x * conj (f (x+(b-a))))
  rw [h]
  exact gowers_translate r (fun x => f x * conj (f (x+(b-a)))) a

/-- The density of the image distribution with respect to uniform measure. -/
def mass (H : Finset U) (π : U → G) (t : G) : ℝ :=
  ((H.filter fun h => π h = t).card:ℝ) * Fintype.card G / H.card

def collision (H : Finset U) (π : U → G) : ℝ := 𝔼 t, mass H π t ^ 2

theorem mass_nonneg (H : Finset U) (π : U → G) (t : G) : 0 ≤ mass H π t := by
  unfold mass
  positivity

theorem mass_avg (H : Finset U) (π : U → G) (F : G → ℝ) :
    (𝔼 h ∈ H, F (π h)) = 𝔼 t, mass H π t * F t := by
  rw [expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← sum_fiberwise' H π F]
  simp only [sum_const,nsmul_eq_mul]
  rw [sum_div,sum_div]
  refine sum_congr rfl fun t _ => ?_
  have hg : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass
  field_simp

theorem mass_dominate (H : Finset U) (π : U → G) {D : ℝ}
    (hD : ∀ t, mass H π t ≤ D) (F : G → ℝ) (hF : ∀ t, 0 ≤ F t) :
    (𝔼 h ∈ H, F (π h)) ≤ D * 𝔼 t, F t := by
  rw [mass_avg,mul_expect]
  exact expect_le_expect fun t _ => mul_le_mul_of_nonneg_right (hD t) (hF t)

theorem collision_le (H : Finset U) (hH : H.Nonempty) (π : U → G) {D : ℝ}
    (hD : ∀ t, mass H π t ≤ D) : collision H π ≤ D := by
  have h : collision H π = 𝔼 h ∈ H, mass H π (π h) := by
    rw [mass_avg H π (mass H π)]
    simp only [collision,sq]
  rw [h]
  exact expect_le hH fun _ _ => hD _

/-- Replacement of an arbitrary pair of GP shifts by two uniform directions.
    The loss is bounded by the square of the normalized collision mass. -/
theorem gp_to_u2 (H : Finset U) (π : U → G) (f : G → ℂ) :
    (𝔼 x, ‖𝔼 h ∈ H, f (x + π h)‖^2)^2 ≤
      collision H π ^ 2 * gowers 1 f := by
  have h :
      (𝔼 x, ‖𝔼 h ∈ H, f (x + π h)‖^2) ≤
        𝔼 h ∈ H, 𝔼 k ∈ H, ‖𝔼 x, diff (π h) (π k) f x‖ := by
    rw [norm_square_avg]
    exact (norm_avg H _).trans (expect_le_expect fun _ _ => norm_avg H _)
  refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => sq_nonneg _) h 2).trans ?_
  let C := fun a b => ‖𝔼 x, diff a b f x‖
  have hm : (𝔼 h ∈ H, 𝔼 k ∈ H, C (π h) (π k)) =
      𝔼 a, 𝔼 b, (mass H π a * mass H π b) * C a b := by
    rw [mass_avg H π (fun a => 𝔼 k ∈ H, C a (π k))]
    refine expect_congr rfl fun a _ => ?_
    rw [mass_avg H π (C a),mul_expect]
    simp_rw [mul_assoc]
  rw [hm]
  have hc := expect_mul_sq_le_sq_mul_sq (univ ×ˢ (univ : Finset G))
    (fun z : G × G => mass H π z.1 * mass H π z.2) (fun z => C z.1 z.2)
  simp only [expect_product,mul_pow,← mul_expect,← expect_mul] at hc
  rw [sq (collision H π)]
  exact hc

/-- A lower bound on a projected mean implies a lower bound on the U² moment.
    The box and the short-shift law enter only through their actual masses. -/
theorem projected_cs [AddCommGroup V] (S H : Finset V) (hS : S.Nonempty)
    (hH : H.Nonempty) (π : V →+ G) (f : G → ℂ) (hf : OneBound f)
    {D δ : ℝ} (hD : ∀ t, mass S π t ≤ D) (hd : 0 ≤ δ)
    (he : ∀ h ∈ H, ‖(𝔼 x ∈ S, f (π x)) - 𝔼 x ∈ S, f (π (x+h))‖ ≤ δ) :
    ‖𝔼 x ∈ S, f (π x)‖^4 ≤ D^2 * (collision H π ^ 2 * gowers 1 f) + 4*δ := by
  let A := fun t => 𝔼 h ∈ H, f (t + π h)
  have hl : ‖(𝔼 x ∈ S, f (π x)) - 𝔼 x ∈ S, A (π x)‖ ≤ δ := by
    unfold A
    simp_rw [← map_add]
    rw [expect_comm S H, ← expect_const hH (𝔼 x ∈ S, f (π x)), ← expect_sub_distrib]
    exact (norm_avg H _).trans (expect_le hH he)
  have h0 := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hl)).2
  have h1 := avg_le_one S hS (fun x => f (π x)) (fun x _ => hf _)
  have h2 := pow_two_le_error (norm_nonneg _) h1 hd
    (show _ ≤ ‖𝔼 x ∈ S, A (π x)‖ + δ by linarith) 2
  norm_num at h2
  refine h2.trans (add_le_add_left ?_ _)
  have h3 : ‖𝔼 x ∈ S, A (π x)‖^2 ≤ D * 𝔼 t, ‖A t‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_avg S _) 2).trans ?_
    refine (avg_sq S hS _).trans ?_
    exact mass_dominate S π hD (fun t => ‖A t‖^2) (fun _ => sq_nonneg _)
  rw [show 4 = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (gp_to_u2 H π f) (sq_nonneg _)

end AstraMean

#check AstraMean.gowers_succ
#check AstraMean.gp_to_u2
#check AstraMean.projected_cs
#print axioms AstraMean.gowers_succ
#print axioms AstraMean.mass_avg
#print axioms AstraMean.gp_to_u2
#print axioms AstraMean.projected_cs
