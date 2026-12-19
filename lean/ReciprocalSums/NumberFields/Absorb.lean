import ReciprocalSums.NumberFields.Real
import ReciprocalSums.NumberFields.Integral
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

/-- An exp(-c √log X) estimate is stronger than every fixed power of log X,
without varying c or choosing a modulus-dependent threshold. -/
def expCut (c : ℝ) (X : ℕ) := Real.exp (-(c*Real.sqrt (Real.log X)))

theorem exp_power {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, expCut c X ≤ 1 / Real.log X ^ n := by
  let p := 2*n+1
  have hp : 0 < p := by unfold p; omega
  let a := c/(p:ℝ)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually ((a^p)⁻¹ ^ 2),
    ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hX hL
  have hl : 0 < Real.log X := by linarith
  let y := Real.sqrt (Real.log X)
  have hy : (a^p)⁻¹ ≤ y := (Real.le_sqrt (by positivity) hl.le).2 hX
  have hym : 1 ≤ a^p*y := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mp hy
  have hb : Real.log X ^ n ≤ Real.exp (c*y) := by
    rw [show c*y = (p:ℝ)*(a*y) by unfold a; field_simp,Real.exp_nat_mul]
    calc
      _ ≤ (a^p*y) * Real.log X ^ n := le_mul_of_one_le_left (by positivity) hym
      _ = (a*y)^p := by
        rw [mul_pow,show y^p = (Real.log X)^n*y by
          rw [show p=2*n+1 by rfl,pow_succ,pow_mul,show y^2=Real.log X by
            exact Real.sq_sqrt hl.le]]
        ring
      _ ≤ Real.exp (a*y)^p := pow_le_pow_left₀ (by unfold y; positivity)
        (by linarith [Real.add_one_le_exp (a*y)]) _
  rw [expCut,Real.exp_neg,one_div]
  exact one_div_le_one_div_of_le (by positivity) hb |>.trans_eq (one_div _)
    |> fun z => (one_div _).symm.trans_le z

/-- A pointwise comparison of the same real-zero term on two sign components.
The exponent δ=1−β and the modulus in the normalized amplitude are shared;
the two component signs need not be equal. -/
theorem signed_absorb {Y A Z B E₀ E₁ L R u v J₀ J₁ : ℝ}
    (hbase : |Z-A| ≤ E₀)
    (href : |Z-A+u*L*J₀| ≤ E₁)
    (hbox : |Y-B+v*L*J₁| ≤ E₁)
    (hu : |u|=1) (hv : |v|=1)
    (hr : 1/4 ≤ J₀) (hs : |J₁| ≤ R) :
    |Y-B| ≤ E₁ + 4*R*(E₀+E₁) := by
  have hp : |L| * J₀ ≤ E₀+E₁ := by
    have hh := (abs_sub (Z-A+u*L*J₀) (Z-A)).trans (add_le_add href hbase)
    rwa [add_sub_cancel_left, abs_mul,abs_mul,hu,one_mul,abs_of_nonneg (by linarith : 0 ≤ J₀),
      add_comm E₁] at hh
  have hm : |L| ≤ 4*(E₀+E₁) := by nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg L)]
  have hh := mul_le_mul hs hm (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [show Y-B = (Y-B+v*L*J₁)-v*L*J₁ by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,hv,one_mul]
  exact add_le_add hbox (by linarith)

end ReciprocalSums.PrimesInNumberFields
