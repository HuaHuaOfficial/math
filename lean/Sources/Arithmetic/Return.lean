import AstraYoung
import AstraGPCollision

/-!
Explicit treatment of the all-zero step. The round count is unrestricted,
and only the initial off-zero squared mass enters the residual.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law

def tailFactor (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 4*((s:ℝ)^(2^k))^2 * tailFactor s k

def zeroFactor (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*(s:ℝ)^(2^k) * zeroFactor s k + tailFactor s k

theorem factors_nonneg (s k : ℕ) : 0 ≤ tailFactor s k ∧ 0 ≤ zeroFactor s k := by
  induction k with
  | zero => simp [tailFactor,zeroFactor]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [tailFactor,zeroFactor]
    constructor <;> positivity

theorem square_error {x y V e : ℝ} (hx : 0 ≤ x) (hv : x ≤ V)
    (he : 0 ≤ e) (h : x ≤ y+e) :
    x^2 ≤ y^2 + 2*V*e := by
  nlinarith [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_right hv he,sq_nonneg (x-y)]

variable {I : Type*} {G : Type} [AddCommGroup G] [Fintype G]

theorem profile_return (J : Law I) (A : I → List (Law G)) (k s : ℕ) (hA : Size A s) :
    energy (off (profile J A k)) ≤ tailFactor s k * energy (off (profile J A 0)) ∧
    profile J A k 0 ≤ profile J A 0 0 ^ (2^k) +
      zeroFactor s k * energy (off (profile J A 0)) := by
  induction k with
  | zero => simp [tailFactor,zeroFactor]
  | succ k ih =>
    let u := profile J A k
    let E := energy (off (profile J A 0))
    have hu : ∀ t, 0 ≤ u t := profile_nonneg J A k
    have hs : (∑ x, u x) = (s:ℝ)^(2^k) := profile_sum J A k s hA
    have hx : u 0 ≤ (s:ℝ)^(2^k) :=
      (single_le_sum (f := u) (fun x _ => hu x) (mem_univ 0)).trans hs.le
    have hE : 0 ≤ E := energy_nonneg _
    have hz := (factors_nonneg s k).2
    have hsq := square_error (hu 0) hx (mul_nonneg hz hE) ih.2
    have hc : profile J A (k+1) = conv u u := funext (profile_step J A k)
    rw [hc,tailFactor,zeroFactor]
    constructor
    · refine (off_energy u hu).trans ?_
      rw [hs,mul_assoc (4*((s:ℝ)^(2^k))^2)]
      exact mul_le_mul_of_nonneg_left ih.1 (by positivity)
    · refine (conv_zero u).trans ?_
      rw [pow_succ (2:ℕ),pow_mul]
      change _ ≤ _ + _ * E
      linarith [show energy (off u) ≤ tailFactor s k * E from ih.1]

def budget (J : Law I) (A : I → List (Law G)) (k s : ℕ) :=
  (Fintype.card G:ℝ) * (profile J A 0 0 ^ (2^k) +
    zeroFactor s k * energy (off (profile J A 0)))

theorem quantitative_concatenation (J : Law I) (k s : ℕ) (A : I → List (Law G))
    (hA : Size A s) {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => augmented (A i) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) D f +
        D⁻¹ * (finalScale k s * budget J A k s) := by
  refine (concatenate_zero J k s A hA hD f hf).trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (finalScale_nonneg _ _)
  exact mul_le_mul_of_nonneg_left (profile_return J A k s hA).2 (by positivity)

theorem mixed_budget {U : Type} (H : Finset U) (h : H.Nonempty)
    (J : Law I) (k s : ℕ) (L : I → List (U → G)) (hl : ∀ i, (L i).length = s)
    {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => mixed H 1 (L i) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) D f +
        D⁻¹ * (finalScale k s * budget J (fun i => (L i).map (sampled h)) k s) := by
  simp_rw [mixed_eq_augmented H h]
  exact quantitative_concatenation J k s _ (fun i => by simp [hl]) hD f hf

end AstraMean.GP
#check AstraMean.GP.profile_return
#check AstraMean.GP.mixed_budget
#print AstraMean.GP.budget
#print axioms AstraMean.GP.profile_return
#print axioms AstraMean.GP.quantitative_concatenation
#print axioms AstraMean.GP.mixed_budget
