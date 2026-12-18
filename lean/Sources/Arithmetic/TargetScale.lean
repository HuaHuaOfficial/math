import AstraFormScale
import AstraComparison

/-! Uniform logarithmic rescaling for the actual ideal target, retaining
the original target and the full form support. -/
open Finset Filter AstraBuchstab
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

theorem target_scalar (s : ℂ) (N z : ℕ) (S : Finset R) (F : R → ℂ) (c : Ideal R) :
    target N z (targetWeight S (fun x => s*F x) c) = s * target N z (targetWeight S F c) := by
  unfold target
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  unfold targetWeight
  rw [← mul_sum,mul_assoc]

def factorScale (X : ℕ) : ℂ := (((Real.log X)^3:ℝ):ℂ)⁻¹

theorem factorScale_norm (X : ℕ) (hX : 1 ≤ Real.log X) :
    ‖factorScale X‖ = ((Real.log X)^3)⁻¹ := by
  have hp : 0 < Real.log X := by linarith
  rw [factorScale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]


theorem factorScale_small (X : ℕ) (hX : 1 ≤ Real.log X) : ‖factorScale X‖ ≤ 1 := by
  rw [factorScale_norm X hX]
  rw [← one_div]
  exact (div_le_one (pow_pos (by linarith) _)).mpr (one_le_pow₀ hX)

theorem cancel_factorScale (X A k : ℕ) (hX : 1 ≤ Real.log X) {t : ℂ}
    (ht : ‖factorScale X ^ k * t‖ ≤ (X:ℝ)^2/(Real.log X)^(A+3*k)) :
    ‖t‖ ≤ (X:ℝ)^2/(Real.log X)^A := by
  have hl : 0 < Real.log X := by linarith
  rw [norm_mul,norm_pow,factorScale_norm X hX,inv_pow,← pow_mul,
    inv_mul_eq_div,pow_add] at ht
  refine ((div_le_iff₀ (by positivity : 0 < (Real.log X)^(3*k))).mp ht).trans_eq ?_
  field_simp

end AstraMean.Lattice
#check AstraMean.Lattice.cancel_factorScale
#print axioms AstraMean.Lattice.target_scalar
#print axioms AstraMean.Lattice.factorScale_small
#print axioms AstraMean.Lattice.cancel_factorScale
