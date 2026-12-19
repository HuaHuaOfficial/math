import ReciprocalSums.NumberFields.Hyp
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

open MeasureTheory
variable {r₁ r₂ s₁ s₂ z₁ z₂ δ h : ℝ} {μ : Measure (ℝ × ℝ)}

variable {U : Finset (Ideal (𝓞 E) × 𝓞 E)}

open Module
abbrev RP := ℝ × ℝ

def planar (a b c d : ℝ) : RP →ₗ[ℝ] RP :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![a,b;c,d]

theorem planar_apply (a b c d : ℝ) (z : RP) :
    planar a b c d z = (a*z.1+b*z.2,c*z.1+d*z.2) :=
  Matrix.toLin_finTwoProd_apply _ _ _ _ _

theorem planar_det (a b c d : ℝ) :
    LinearMap.det (planar a b c d) = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),planar,LinearMap.toMatrix_toLin,
     Matrix.det_fin_two_of]

theorem planar_inj {a b c d : ℝ} (hd : a*d-b*c ≠ 0) :
    Function.Injective (planar a b c d) := by
  intro x y h
  rw [planar_apply,planar_apply,Prod.mk.injEq] at h
  apply Prod.ext <;> apply mul_left_cancel₀ hd
  · linear_combination d*h.1 - b*h.2
  · linear_combination -c*h.1 + a*h.2

theorem planar_int {a b c d : ℝ} (hd : a*d-b*c ≠ 0)
    {R : Set RP} (hR : MeasurableSet R) (g : RP → ℝ) :
    (∫ z in planar a b c d '' R, g z) = |a*d-b*c| * ∫ z in R, g (planar a b c d z) := by
  let f := (planar a b c d).toContinuousLinearMap
  have hf : ∀ x ∈ R, HasFDerivWithinAt (planar a b c d) f R x :=
    fun _ _ => f.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hR (f':=fun _ => f)
    hf (planar_inj hd).injOn g]
  have he : f.det = a*d-b*c := planar_det _ _ _ _
  simp only [he,smul_eq_mul,integral_const_mul]

theorem planar_area {a b c d : ℝ} (hd : a*d-b*c ≠ 0)
    {R : Set RP} (hR : MeasurableSet R) :
    volume.real (planar a b c d '' R) = |a*d-b*c| * volume.real R := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    planar_int hd hR (fun _ => 1)

end ReciprocalSums.PrimesInNumberFields
