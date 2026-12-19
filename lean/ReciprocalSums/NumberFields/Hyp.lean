import ReciprocalSums.NumberFields.Absorb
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

/-- Same rational modulus on both sides of the exceptional-zero comparison.
No narrow ideal or congruence classes are assumed to be trivial. -/
def refSum (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (X m : ℕ) : ℝ :=
  ∑' α : 𝓞 E,
    if Prime (gen α) ∧ α-1 ∈ gen (m:𝓞 E) ∧
      (arch e β (plusRoot K) α / X,arch e β (minusRoot K) α / X) ∈ probe
    then Real.log (Ideal.absNorm (gen α)) else 0

def loc (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E)) (t η : ℚ)
    (H : ℝ) (m : ℕ) (ξ : 𝓞 E) (z : Ideal (𝓞 E) × 𝓞 E) : Prop :=
  Prime z.1 ∧ gen z.2 = c*z.1 ∧ Window e β t η H z.2 ∧ z.2-ξ ∈ gen (m:𝓞 E)*c

def genSum (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E)) (t η : ℚ)
    (H : ℝ) (m : ℕ) (ξ : 𝓞 E) : ℝ :=
  ∑' z, if loc e β c t η H m ξ z then lnWt z else 0

theorem genSum_fin (hu : ∀ z, z ∈ U ↔ loc e β c t η H m ξ z) :
    genSum e β c t η H m ξ = ∑ z ∈ U, lnWt z := by
  unfold genSum
  rw [tsum_eq_sum (s:=U) (fun z hz => ite_eq_right (mt (hu z).mpr hz))]
  exact Finset.sum_congr rfl fun z hz => ite_eq_left ((hu z).mp hz)

def volumeScale (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E)) (η : ℚ) : ℝ :=
  (Ideal.absNorm c:ℝ) * (dilation K η e β)^2

def positiveMain (E : Type) [Field E] [NumberField E] (d : ℝ) (X m : ℕ) :=
  d*(X:ℝ)^2 / (phiE E m:ℝ)
def errorMain (a b : ℝ) (X : ℕ) := a*(X:ℝ)^2 * expCut b X

/-- The positive-quadrant unit-class estimate only, no power-saving claim
at an arbitrary ray class.  d is the field's unweighted area constant. -/
def Classic (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (d : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
    0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    |refSum K e β X m - positiveMain E d X m / 4| ≤ errorMain C b X

/-- The exceptional version for that class and the target. δ = 1−β_s.
I is the exceptional amplitude, zero when no exceptional zero occurs.
The signs, unlike the amplitude and exponent, vary with the chosen class. -/
def WithException (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E))
    (t η : ℚ) (d : ℝ) : Prop :=
  let D := volumeScale K e β c η
  let r := gap K / D
  ∀ j : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
    0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    let P := positiveMain E d X m
    ∃ δ I u : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ (I=0 ∨ I=P*((X:ℝ)^2)^(-δ)) ∧ |u|=1 ∧
    |refSum K e β X m - P/4 + u*I*probeJ δ| ≤ errorMain C b X ∧
    ∀ ξ : 𝓞 E, gen ξ ⊔ gen (m:𝓞 E)*c = c → ∃ v : ℝ, |v|=1 ∧
      |genSum e β c t η ((X:ℝ)/dilation K η e β) m ξ -
        P*r*(2*(η:ℝ))^2 + v*I*(r*targetJ K t η D δ)| ≤ errorMain C b X

end ReciprocalSums.PrimesInNumberFields
