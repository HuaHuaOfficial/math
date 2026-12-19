import ReciprocalSums.NumberFields.Euler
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

/-- The uniform prime-element estimate without any reference to the four
linear forms, sieve exclusions, CRT modules, or desired PNT strength.
The modulus is an ordinary integer ideal with its actual norm and Euler
denominator. The ideal c need not be principal. -/
def ClassCount (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E))
    (t η : ℚ) (H M δ : ℝ) (m : ℕ) : Prop :=
  ∀ ξ : 𝓞 E, gen ξ ⊔ gen (m:𝓞 E)*c = c →
  ∀ U : Finset (Ideal (𝓞 E) × 𝓞 E),
    (∀ z, z ∈ U ↔ Prime z.1 ∧ gen z.2 = c*z.1 ∧ Window e β t η H z.2 ∧
      z.2 - ξ ∈ gen (m:𝓞 E)*c) →
      |(∑ z ∈ U, lnWt z) - M / phiE E m| ≤ δ

def FieldSW (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E)) (t η : ℚ) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∀ j n : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
      ClassCount e β c t η ((X:ℝ)/dilation K η e β)
        (W*(X:ℝ)^2) (C₁*(X:ℝ)^2/Real.log X ^ n) m

theorem norm_mod_bound (hE : Module.finrank ℚ E = 2)
    (hL : 1 ≤ Real.log X) (hm : (m:ℝ) ≤ Real.log X)
    (hk : (k:ℝ) ≤ Real.log X ^ j) :
    (Ideal.absNorm (gen (↑(m*k):𝓞 E)):ℝ) ≤ Real.log X ^ ((j+1)*2) := by
  rw [rational_norm hE,Nat.cast_pow,Nat.cast_mul,pow_mul,pow_succ (Real.log X) j,mul_comm (Real.log X^j)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hm hk (by positivity) (by linarith)) _

theorem from_sw (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ho : 0 < orient e β) (hβ : rootEq K β)
    (hf : FieldSW K e β (anchor β a b C) t η) :
    ∃ V : ℝ, 0 < V ∧ Uniform K N e β (anchor β a b C) t η (fixedMod L C e β) V := by
  let m := fixedMod L C e β
  have hm : 0 < m := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hl.l0) (Nat.pos_of_ne_zero hl.c0))
      (Nat.factorial_pos _)) (Int.natAbs_pos.mpr ho.ne')
  have he := phi_pos hE hm
  obtain ⟨W,hW,h⟩ := hf
  refine ⟨W/(phiE E m:ℝ),by positivity,?_⟩
  intro j n
  obtain ⟨C₁,_,hc⟩ := h ((j+1)*2) (n+1)
  filter_upwards [hc,ReciprocalSums.MeanValues.Lattice.log_eventually C₁,
    ReciprocalSums.MeanValues.Lattice.log_eventually m,ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hv hC hM hL
  intro T hp hs hd
  let s := index T hp
  let hi := index_inj T hp
  have hq : (modulus s:ℝ) ≤ Real.log X ^ j := by
    rw [show modulus s = ∏ p ∈ T, p from Finset.prod_coe_sort T id]
    exact hd
  have hb := hv (m*modulus s) (Nat.mul_pos hm (NeZero.pos _)) (norm_mod_bound hE hL hM hq)
  intro ξ hξ U hU
  have hh := hb ξ hξ U hU
  have hi₀ : phiE E (m*modulus s) = phiE E m * (unitSet s hi K).card :=
    exact_denominator hE hl ho hβ hi hs
  rw [hi₀,Nat.cast_mul,show W*(X:ℝ)^2/((phiE E m:ℝ)*(unitSet s hi K).card) =
      W/(phiE E m:ℝ)*(X:ℝ)^2/(unitSet s hi K).card by
      simp only [div_eq_mul_inv,mul_inv_rev];ring] at hh
  refine hh.trans ?_
  have hl' : 0 < Real.log X := by linarith
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (X:ℝ)) (pow_nonneg hl'.le n)) using 1 <;> ring

def FieldInput : Prop :=
  ∀ (E : Type) [_e : Field E] [_n : NumberField E], Module.finrank ℚ E = 2 →
  ∀ (K : ℕ), 32 ≤ K → 4 ∣ K → ∀ (β : 𝓞 E), rootEq K β →
  ∀ (e : ZBasis (𝓞 E)), 0 < orient e β →
  ∀ (c : Ideal (𝓞 E)), c ≠ 0 → ∀ t η : ℚ, Strict K t η → FieldSW K e β c t η

theorem prime_window_of_field (h : FieldInput) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    PrimeWindow K := by
  intro N L A B C a b hl t η ht _ E _e _n e hE β hβ ho
  have hne : anchor β a b C ≠ 0 := fun hc => hl.c0
    ((anchor_norm hE hl ho hβ).symm.trans (Ideal.absNorm_eq_zero_iff.mpr hc))
  exact from_sw hE hl ho hβ (h E hE K hK h4 β hβ e ho _ hne t η ht)

theorem selection_of_field (h : FieldInput) (htail : HighTail) : ReciprocalSums.Diophantine.Terminal.AllPrimeSelections :=
  selection_of_inputs (fun _ hK h4 => prime_window_of_field h hK h4) htail

end ReciprocalSums.PrimesInNumberFields
