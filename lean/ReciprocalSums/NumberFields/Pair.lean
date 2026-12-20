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

theorem error_pow {a b : ℝ} (ha : 0 ≤ a) (hb : expCut b X ≤ 1 / Real.log X ^ n) :
    errorMain a b X ≤ a * ((X:ℝ)^2 / Real.log X ^ n) := by
  exact (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ a*(X:ℝ)^2 by positivity)).trans_eq (by ring)

theorem sw_of_pair {d : ℝ} (hK : 32 ≤ K) (ht : Strict K t η)
    (hc : c ≠ 0) (hd : 0 < d) (h₁ : Classic K e β d)
    (h₂ : WithException K e β c t η d) :
    FieldSW K e β c t η := by
  let D := volumeScale K e β c η
  let r := gap K / D
  have hp : 0 < Ideal.absNorm c := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc)
  have hD : 0 < D := mul_pos (by exact_mod_cast hp) (pow_pos (dilation_pos ht e β) _)
  have hr : 0 < r := div_pos (gap_pos hK) hD
  have hη := ht.1
  obtain ⟨R,hR,hg⟩ := target_upper ht hD
  refine ⟨d*r*(2*(η:ℝ))^2,by positivity,?_⟩
  intro j n
  obtain ⟨A,a,hA,ha,he⟩ := h₁ j
  obtain ⟨B,b,hB,hb,hv⟩ := h₂ j
  refine ⟨B + 4*(r*R)*(A+B),by positivity,?_⟩
  filter_upwards [he,hv,exp_power ha n, exp_power hb n] with X hx hy hpa hpb
  intro m hm hl ξ hξ U hu
  obtain ⟨δ,I,u,hδ,hδ',-,hu₀,hi,hy'⟩ := hy m hm hl
  obtain ⟨v,hv',hn⟩ := hy' ξ hξ
  have ha' := hx m hm hl
  have hh : |r*targetJ K t η D δ| ≤ r*R := by
    obtain ⟨h₁',h₂'⟩ := hg δ hδ hδ'
    rw [abs_of_nonneg (mul_nonneg hr.le h₁')]
    exact mul_le_mul_of_nonneg_left h₂' hr.le
  have hs := signed_absorb ha' hi hn hu₀ hv' (probe_lower hδ) hh
  rw [← genSum_fin (show ∀ z, z ∈ U ↔ loc e β c t η _ m ξ z from hu)]
  rw [show d*r*(2*(η:ℝ))^2 * (X:ℝ)^2 / (phiE E m:ℝ)
    = positiveMain E d X m * r * (2*(η:ℝ))^2 by unfold positiveMain; ring]
  refine hs.trans ?_
  refine (add_le_add (error_pow hB hpb) (mul_le_mul_of_nonneg_left
    (add_le_add (error_pow hA hpa) (error_pow hB hpb)) (by positivity))).trans_eq ?_
  ring

def PairedInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
  ∃ d : ℝ, 0 < d ∧ ∀ (K : ℕ), 32 ≤ K → 4 ∣ K → ∀ (β : 𝓞 E), rootEq K β →
    ∀ (e : ZBasis (𝓞 E)), 0 < orient e β →
      Classic K e β d ∧ ∀ (c : Ideal (𝓞 E)), c ≠ 0 →
        ∀ t η : ℚ, Strict K t η → WithException K e β c t η d

theorem field_of_pair (h : PairedInput) : FieldInput := by
  intro E _e _n hE K hK h4 β hβ e ho c hc t η ht
  obtain ⟨d,hd,hh⟩ := h E hE
  obtain ⟨h₁,h₂⟩ := hh K hK h4 β hβ e ho
  exact sw_of_pair hK ht hc hd h₁ (h₂ c hc t η ht)

theorem selection_of_pair (h : PairedInput) (htail : HighTail) :
    ReciprocalSums.Diophantine.Terminal.AllPrimeSelections := selection_of_field (field_of_pair h) htail

end ReciprocalSums.PrimesInNumberFields
