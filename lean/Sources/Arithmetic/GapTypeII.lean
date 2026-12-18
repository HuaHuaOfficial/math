import AstraGapSaving

/-! Explicit Type II inequality on the complete integer box. The constants
and the ordinary Gowers order depend only on the fixed data. -/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP
variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J n L d k Z : ℕ}

theorem amp_sum {P : ℕ} (R : ℝ) (hR : 0 < R) (U : Finset ι) (l : ℤ) (hn : 0 < n)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (a : Vector ι) (B : List (Vector ι))
    (w : Vector ι → ℤ → ℂ) (f : ZMod P → ℂ) :
    amp R U l n α β a B w f =
    ‖∑ x ∈ square l n, β x * (∑ i ∈ U, α i * oneSide a B w f x i)‖ /
      (R * (n:ℝ)^2) := by
  by_cases hu : U.Nonempty
  · have hu' : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
    simp only [amp,expect_eq_sum_div_card,← mul_div_assoc,← sum_div,norm_div,
      Complex.norm_natCast,square_card,Nat.cast_mul]
    field_simp
    simp [norm_pow]
  · simp [amp,not_nonempty_iff_eq_empty.mp hu]

theorem Geometry.fixed_gap [NeZero (modulus J n)]
    (g : Geometry U a B q J L d) (r : Gap J n Z k) (l : ℤ)
    (α : ι → ℂ) (β : ℤ × ℤ → ℂ) (hα : ∀ i ∈ U, ‖α i‖ ≤ 1)
    (hβ : ∀ x ∈ square l n, ‖β x‖ ≤ 1)
    (w : Vector ι → ℤ → ℂ) (hw : ∀ b ∈ B, OneBound (w b))
    (f : ZMod (modulus J n) → ℂ) (hf : OneBound f) :
    (‖∑ x ∈ square l n, β x * (∑ i ∈ U, α i * oneSide a B w f x i)‖ /
        (ambient J * (n:ℝ)^2)) ^ (2^typeIIdepth B.length k) ≤
      savingConstant B.length k L * (Z:ℝ)^savingPower B.length k *
        gowers (1+finalSize k (2*B.length+1)) f +
      lossConstant B.length k L d / Z := by
  have hM := pow_pos (show 0 < (Z:ℝ) by exact_mod_cast r.pos) (thresholdPower B.length k)
  rw [← amp_sum _ (ambient_pos _) U l r.npos]
  exact (g.bilinear l _ k r.width.1 r.width.2 r.npos
    (modulus_bound _ _) r.Xsmall r.pos (ambient_pos _) g.ambient_card hM
    α β hα hβ w hw f hf).trans (r.saved B.length L d f)

theorem gap_of_powers {e : ℕ} (hZ : 0 < Z) (hJ : Z ≤ J) (hn : 2*J*Z ≤ n)
    (he : 2*e ≤ 2^k) (hsmall : (2*Z)^(2*e) ≤ J*n)
    (hgap : (J*n)*J^e ≤ n^e) (hlog : 1+Real.log (4*(J:ℝ)*n) ≤ Z) :
    Gap J n Z k :=
  ⟨hZ,hJ,hn,gap_power hZ (hZ.trans_le hJ) ((Nat.mul_le_mul_right Z
    (show J ≤ 2*J by omega)).trans hn) he hsmall hgap,hlog⟩

end AstraMean.GP
#check AstraMean.GP.Geometry.fixed_gap
#check AstraMean.GP.gap_of_powers
#print AstraMean.GP.oneSide
#print AstraMean.GP.modulus
#print AstraMean.GP.ambient
#print axioms AstraMean.GP.amp_sum
#print axioms AstraMean.GP.Geometry.fixed_gap
#print axioms AstraMean.GP.gap_of_powers
