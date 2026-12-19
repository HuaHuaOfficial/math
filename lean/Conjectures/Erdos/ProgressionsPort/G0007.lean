import Conjectures.Erdos.ProgressionsPort.G0000
import Conjectures.Erdos.ProgressionsPort.G0001
import Conjectures.Erdos.ProgressionsPort.G0002

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

/- Compatibility for the former uniform mass function on a finite type.
In this version Mathlib uses the former name for a measure. -/
namespace PMF
open scoped ENNReal

noncomputable def uniformOnFinite (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ => (Fintype.card X : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] theorem uniformOnFinite_apply {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    uniformOnFinite X x = (Fintype.card X : ℝ≥0∞)⁻¹ := rfl
end PMF

-- OAI.Combinatorics.Progressions.Fourier.FiniteFourierSmoothing
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  𝔼 x, f x * star (χ x)

theorem addChar_sub_star (χ : AddChar H ℂ) (x y : H) :
    χ (x - y) = χ x * star (χ y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  rfl

theorem star_finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) :
    star (finiteFourierCoeff f χ) = 𝔼 x, star (f x) * χ x := by
  rw [finiteFourierCoeff, ← expect_star]
  apply Finset.expect_congr rfl
  intro x _
  simp only [star_mul, star_star]
  ring

theorem finiteFourier_inversion (f : H → ℂ) (x : H) :
    (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * χ x) = f x := by
  classical
  calc
    _ = 𝔼 y, f y * (∑ χ : AddChar H ℂ, χ (x - y)) := by
      simp only [finiteFourierCoeff, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [addChar_sub_star]
      ring
    _ = 𝔼 y, if x = y then (Fintype.card H : ℂ) * f x else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      rw [AddChar.sum_apply_eq_ite]
      by_cases hxy : x = y
      · subst y
        simp [mul_comm]
      · simp [sub_eq_zero, hxy]
    _ = _ := by
      have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single x]
      · simp [hc]
      · intro y _ hy
        simp only [ite_eq_right (Ne.symm hy)]
      · simp

theorem finiteFourier_inner (f g : H → ℂ) :
    (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * star (finiteFourierCoeff g χ)) =
      𝔼 x, f x * star (g x) := by
  simp_rw [star_finiteFourierCoeff, Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  calc
    _ = (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * χ x) * star (g x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [finiteFourier_inversion]

theorem finiteFourier_parseval (f : H → ℂ) :
    (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff f χ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  have h := congrArg Complex.re (finiteFourier_inner f f)
  simpa only [Complex.re_sum, expect_re, mul_star_re_eq_norm_sq] using h

end Erdos3

end

section

open Finset
open scoped BigOperators

namespace Erdos3

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def fourierL1 (f : G → ℂ) : ℝ :=
  ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖

theorem norm_sub_translate_le_fourier_sum (f : G → ℂ) (t x : G) :
    ‖f (x - t) - f x‖ ≤
      ∑ ψ : AddChar G ℂ,
        ‖finiteFourierCoeff f ψ‖ * ‖ψ (-t) - 1‖ := by
  classical
  rw [← finiteFourier_inversion f (x - t),
    ← finiteFourier_inversion f x, ← Finset.sum_sub_distrib]
  calc
    ‖∑ ψ : AddChar G ℂ,
        (finiteFourierCoeff f ψ * ψ (x - t) -
          finiteFourierCoeff f ψ * ψ x)‖
        ≤ ∑ ψ : AddChar G ℂ,
            ‖finiteFourierCoeff f ψ * ψ (x - t) -
              finiteFourierCoeff f ψ * ψ x‖ :=
          norm_sum_le _ _
    _ = ∑ ψ : AddChar G ℂ,
          ‖finiteFourierCoeff f ψ‖ * ‖ψ (-t) - 1‖ := by
      apply sum_congr rfl
      intro ψ _
      have hfactor :
          finiteFourierCoeff f ψ * ψ (x - t) -
              finiteFourierCoeff f ψ * ψ x =
            (finiteFourierCoeff f ψ * ψ x) * (ψ (-t) - 1) := by
        have hmap : ψ (x - t) = ψ x * ψ (-t) := by
          rw [sub_eq_add_neg, ψ.map_add_eq_mul]
        rw [hmap]
        ring
      rw [hfactor, norm_mul, norm_mul, AddChar.norm_apply, mul_one]

theorem norm_sub_translate_le_mul_fourierL1
    (f : G → ℂ) (t x : G) {delta : ℝ} (_hdelta : 0 ≤ delta)
    (hann : ∀ ψ : AddChar G ℂ, ‖ψ (-t) - 1‖ ≤ delta) :
    ‖f (x - t) - f x‖ ≤ delta * fourierL1 f := by
  classical
  calc
    ‖f (x - t) - f x‖ ≤
        ∑ ψ : AddChar G ℂ,
          ‖finiteFourierCoeff f ψ‖ * ‖ψ (-t) - 1‖ :=
      norm_sub_translate_le_fourier_sum f t x
    _ ≤ ∑ ψ : AddChar G ℂ,
        ‖finiteFourierCoeff f ψ‖ * delta := by
      gcongr with ψ
      exact hann ψ
    _ = delta * fourierL1 f := by
      rw [fourierL1]
      calc
        Finset.univ.sum
            (fun ψ : AddChar G ℂ ↦ ‖finiteFourierCoeff f ψ‖ * delta) =
            Finset.univ.sum
              (fun ψ : AddChar G ℂ ↦ ‖finiteFourierCoeff f ψ‖) * delta :=
          (Finset.sum_mul _ _ _).symm
        _ = _ := mul_comm _ _

theorem norm_sub_translate_le_spectrum_cutoff
    (f : G → ℂ) (Omega : Finset (AddChar G ℂ)) (t x : G)
    {theta : ℝ} (_htheta : 0 ≤ theta)
    (hann : ∀ psi ∈ Omega, ‖psi (-t) - 1‖ ≤ theta) :
    ‖f (x - t) - f x‖ ≤
      theta * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
        ‖finiteFourierCoeff f psi‖ +
        2 * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff f psi‖ := by
  classical
  calc
    ‖f (x - t) - f x‖ ≤
        ∑ psi : AddChar G ℂ,
          ‖finiteFourierCoeff f psi‖ * ‖psi (-t) - 1‖ :=
      norm_sub_translate_le_fourier_sum f t x
    _ = ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
          ‖finiteFourierCoeff f psi‖ * ‖psi (-t) - 1‖ +
        ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff f psi‖ * ‖psi (-t) - 1‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun psi : AddChar G ℂ ↦ psi ∈ Omega)]
    _ ≤ ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
          ‖finiteFourierCoeff f psi‖ * theta +
        ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff f psi‖ * 2 := by
      gcongr with psi hpsi psi hpsi
      · exact hann psi (by simpa using hpsi)
      · calc
          ‖psi (-t) - 1‖ ≤ ‖psi (-t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by norm_num
    _ = theta * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
          ‖finiteFourierCoeff f psi‖ +
        2 * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff f psi‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring

theorem norm_sub_translate_le_of_uniform_approx_and_spectrum_cutoff
    (f p : G → ℂ) (Omega : Finset (AddChar G ℂ)) (t x : G)
    {delta theta : ℝ} (_hdelta : 0 ≤ delta) (htheta : 0 ≤ theta)
    (happrox : ∀ y, ‖p y - f y‖ ≤ delta)
    (hann : ∀ psi ∈ Omega, ‖psi (-t) - 1‖ ≤ theta) :
    ‖f (x - t) - f x‖ ≤
      2 * delta +
        theta * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
          ‖finiteFourierCoeff p psi‖ +
        2 * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff p psi‖ := by
  classical
  have hdecomp : f (x - t) - f x =
      (f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x) := by ring
  rw [hdecomp]
  calc
    ‖(f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x)‖ ≤
        ‖f (x - t) - p (x - t)‖ + ‖p (x - t) - p x‖ + ‖p x - f x‖ := by
      calc
        _ ≤ ‖(f (x - t) - p (x - t)) + (p (x - t) - p x)‖ +
            ‖p x - f x‖ := norm_add_le _ _
        _ ≤ ‖f (x - t) - p (x - t)‖ + ‖p (x - t) - p x‖ +
            ‖p x - f x‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ delta + ‖p (x - t) - p x‖ + delta := by
      gcongr
      · simpa only [norm_sub_rev] using happrox (x - t)
      · exact happrox x
    _ ≤ delta +
        (theta * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
            ‖finiteFourierCoeff p psi‖ +
          2 * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
            ‖finiteFourierCoeff p psi‖) + delta := by
      gcongr
      exact norm_sub_translate_le_spectrum_cutoff p Omega t x htheta hann
    _ = 2 * delta +
        theta * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∈ Omega),
          ‖finiteFourierCoeff p psi‖ +
        2 * ∑ psi ∈ Finset.univ.filter (fun psi ↦ psi ∉ Omega),
          ‖finiteFourierCoeff p psi‖ := by ring

omit [Fintype G] in

lemma norm_character_neg_sub_one [Finite G] (psi : AddChar G ℂ) (t : G) :
    ‖psi (-t) - 1‖ = ‖1 - psi t‖ := by
  rw [psi.map_neg_eq_inv]
  have hne : psi t ≠ 0 := by
    intro h
    have := AddChar.norm_apply psi t
    simp [h] at this
  calc
    ‖(psi t)⁻¹ - 1‖ = ‖(psi t)⁻¹ * (1 - psi t)‖ := by
      congr 1
      field_simp
    _ = ‖1 - psi t‖ := by
      rw [norm_mul, norm_inv, AddChar.norm_apply, inv_one, one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteImageMass {X H : Type*} [Fintype X] [DecidableEq H]
    (p : FiniteProbabilityWeights X) (Y : X → H) (z : H) : ℝ :=
  p.mean (fun x => if Y x = z then 1 else 0)

noncomputable def finiteImageCharacteristic {X H : Type*} [Fintype X] [AddCommGroup H]
    (p : FiniteProbabilityWeights X) (Y : X → H) (χ : AddChar H ℂ) : ℂ :=
  p.complexMean (fun x => χ (Y x))

theorem finiteImageCharacteristic_norm_le_one {X H : Type*} [Fintype X]
    [AddCommGroup H] [Fintype H] (p : FiniteProbabilityWeights X) (Y : X → H) (χ : AddChar H ℂ) :
    ‖finiteImageCharacteristic p Y χ‖ ≤ 1 := by
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by
    simp only [AddChar.norm_apply, p.mean_const])

theorem finiteImageFourier_inversion {X H : Type*} [Fintype X]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (p : FiniteProbabilityWeights X) (Y : X → H) (z : H) :
    (∑ χ : AddChar H ℂ, finiteImageCharacteristic p Y χ * star (χ z)) =
      (Fintype.card H : ℂ) * finiteImageMass p Y z := by
  classical
  calc
    _ = ∑ x, (p.weight x : ℂ) * (∑ χ : AddChar H ℂ, χ (Y x - z)) := by
      simp only [finiteImageCharacteristic, FiniteProbabilityWeights.complexMean, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [addChar_sub_star]
      ring
    _ = (Fintype.card H : ℂ) * finiteImageMass p Y z := by
      simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, finiteImageMass,
        FiniteProbabilityWeights.mean, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Y x = z <;> simp [hx, mul_comm]

theorem finiteImageFourier_truncation {X H : Type*} [Fintype X]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (p : FiniteProbabilityWeights X) (Y : X → H) (S : Finset (AddChar H ℂ)) (z : H)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    ‖(scale : ℂ) * finiteImageMass p Y z -
      ((scale : ℂ) / Fintype.card H) * ∑ χ ∈ S, finiteImageCharacteristic p Y χ * star (χ z)‖ ≤
      (scale / Fintype.card H) * spectrumTail S (fun χ => ‖finiteImageCharacteristic p Y χ‖) := by
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (scale : ℂ) * finiteImageMass p Y z = ((scale : ℂ) / Fintype.card H) *
      ∑ χ : AddChar H ℂ, finiteImageCharacteristic p Y χ * star (χ z) := by
    rw [finiteImageFourier_inversion]
    field_simp
  rw [he, ← mul_sub, norm_mul]
  have hn : ‖(scale : ℂ) / Fintype.card H‖ = scale / Fintype.card H := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hscale, Complex.norm_natCast]
  rw [hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact finite_series_truncation_le S _ (fun χ => star (χ z))
    (fun χ => by simp only [norm_star, AddChar.norm_apply, le_refl])

end Erdos3

end

section

open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal

namespace Erdos3.Chang

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def spectrumSum (A : Finset G) (psi : AddChar G ℂ) : ℂ :=
  ∑ x ∈ A, psi x

noncomputable def largeSpectrum (A : Finset G) (eta : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun psi ↦ eta * A.card ≤ ‖spectrumSum A psi‖

@[simp]
theorem mem_largeSpectrum {A : Finset G} {eta : ℝ} {psi : AddChar G ℂ} :
    psi ∈ largeSpectrum A eta ↔ eta * A.card ≤ ‖spectrumSum A psi‖ := by
  simp [largeSpectrum]

end Erdos3.Chang

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def additiveCharacterKernel (χ : AddChar G ℂ) : AddSubgroup G where
  carrier := {x | χ x = 1}
  zero_mem' := χ.map_zero_eq_one
  add_mem' := by
    intro x y hx hy
    change χ (x + y) = 1
    rw [AddChar.map_add_eq_mul, hx, hy, one_mul]
  neg_mem' := by
    intro x hx
    change χ (-x) = 1
    rw [AddChar.map_neg_eq_inv, hx, inv_one]

theorem additiveCharacterKernel_ne_top {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    additiveCharacterKernel χ ≠ ⊤ := by
  intro h
  apply hχ
  ext x
  change χ x = 1
  have hx : x ∈ additiveCharacterKernel χ := by rw [h]; trivial
  exact hx

variable [Fintype G]

theorem primePowerCharacter_kernel_index {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    p ≤ (additiveCharacterKernel χ).index := by
  have hd : (additiveCharacterKernel χ).index ∣ p ^ a := by
    rw [← hG, ← Nat.card_eq_fintype_card]
    exact (additiveCharacterKernel χ).index_dvd_card
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hbpos : 0 < b := by
    by_contra hn
    have hbzero : b = 0 := by omega
    rw [hbzero, pow_zero] at hb
    exact additiveCharacterKernel_ne_top hχ ((additiveCharacterKernel χ).index_eq_one.mp hb)
  rw [hb]
  simpa only [pow_one] using Nat.pow_le_pow_right hp.one_le hbpos

theorem primePowerCharacter_kernel_probability {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    (𝔼 x : G, if χ x = 1 then (1 : ℝ) else 0) ≤ (p : ℝ)⁻¹ := by
  classical
  let K := additiveCharacterKernel χ
  have hindex := primePowerCharacter_kernel_index hp hG hχ
  have hc : (Fintype.card K : ℝ) * K.index = Fintype.card G := by
    have h : Fintype.card K * K.index = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using K.card_mul_index
    exact_mod_cast h
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcard : (Finset.univ.filter (fun x : G => χ x = 1)).card = Fintype.card K := by
    simp [K, additiveCharacterKernel, Fintype.card_subtype]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_boole, hcard]
  apply (div_le_iff₀ hN).mpr
  have hi : (p : ℝ) ≤ K.index := by exact_mod_cast hindex
  calc
    _ ≤ (p : ℝ)⁻¹ * ((Fintype.card K : ℝ) * K.index) := by
      apply (le_inv_mul_iff₀ hp0).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
    _ = _ := by rw [hc]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def finiteSetAverage (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a ∈ A, f (x - a)

noncomputable def setFourierMultiplier (A : Finset G) (psi : AddChar G ℂ) : ℂ :=
  𝔼 a ∈ A, star (psi a)

theorem finiteFourierCoeff_translate (f : G → ℂ) (a : G) (psi : AddChar G ℂ) :
    finiteFourierCoeff (fun x => f (x - a)) psi = star (psi a) * finiteFourierCoeff f psi := by
  unfold finiteFourierCoeff
  calc
    (𝔼 x, f (x - a) * star (psi x)) = 𝔼 x, f x * star (psi (x + a)) := by
      apply Fintype.expect_equiv (Equiv.subRight a)
      intro x
      simp
    _ = star (psi a) * 𝔼 x, f x * star (psi x) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      rw [AddChar.map_add_eq_mul, star_mul]
      ring

theorem finiteFourierCoeff_finiteSetAverage
    (A : Finset G) (f : G → ℂ) (psi : AddChar G ℂ) :
    finiteFourierCoeff (finiteSetAverage A f) psi =
      setFourierMultiplier A psi * finiteFourierCoeff f psi := by
  unfold finiteFourierCoeff finiteSetAverage
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  change (𝔼 a ∈ A, finiteFourierCoeff (fun x => f (x - a)) psi) = _
  simp_rw [finiteFourierCoeff_translate]
  rw [← Finset.expect_mul]
  rfl

omit [Fintype G] in
theorem setFourierMultiplier_eq (A : Finset G) (psi : AddChar G ℂ) :
    setFourierMultiplier A psi = star (Chang.spectrumSum A psi) / (A.card : ℂ) := by
  simp only [setFourierMultiplier, Finset.expect_eq_sum_div_card, Chang.spectrumSum, star_sum]

omit [Fintype G] in
theorem norm_setFourierMultiplier (A : Finset G) (psi : AddChar G ℂ) :
    ‖setFourierMultiplier A psi‖ = ‖Chang.spectrumSum A psi‖ / A.card := by
  rw [setFourierMultiplier_eq, norm_div, norm_star, Complex.norm_natCast]

theorem norm_setFourierMultiplier_le_one {A : Finset G} (hA : A.Nonempty)
    (psi : AddChar G ℂ) : ‖setFourierMultiplier A psi‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  simp only [norm_star, AddChar.norm_apply, Finset.expect_const hA]
  exact le_rfl

theorem mem_largeSpectrum_iff_le_multiplier {A : Finset G} (hA : A.Nonempty)
    (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ Chang.largeSpectrum A eta ↔ eta ≤ ‖setFourierMultiplier A psi‖ := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [Chang.mem_largeSpectrum, norm_setFourierMultiplier, le_div_iff₀ hcard]

noncomputable def iteratedFiniteSetAverage (A : Finset G) (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | n + 1 => finiteSetAverage A (iteratedFiniteSetAverage A f n)

theorem finiteFourierCoeff_iteratedFiniteSetAverage
    (A : Finset G) (f : G → ℂ) (psi : AddChar G ℂ) (n : ℕ) :
    finiteFourierCoeff (iteratedFiniteSetAverage A f n) psi =
      setFourierMultiplier A psi ^ n * finiteFourierCoeff f psi := by
  induction n with
  | zero => simp [iteratedFiniteSetAverage]
  | succ n ih =>
      rw [iteratedFiniteSetAverage, finiteFourierCoeff_finiteSetAverage, ih, pow_succ]
      ring

end Erdos3

end

section

noncomputable section

open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal

namespace Erdos3.RelativeChangSanders

variable {G : Type*} [Fintype G] [AddCommGroup G]

def IsWeightedDissociated (mu : G → ℝ) (K : ℝ)
    (Delta : Finset (AddChar G ℂ)) : Prop :=
  ∀ u : AddChar G ℂ → ℂ,
    (∀ psi ∈ Delta, ‖u psi‖ ≤ 1) →
      ∑ x : G, mu x *
        ∏ psi ∈ Delta, (1 + (u psi * psi x).re) ≤ exp K

def weightedSpectrumSum (f : G → ℝ) (psi : AddChar G ℂ) : ℂ :=
  ∑ x : G, (f x : ℂ) * psi x

def relativeLargeSpectrum (mu f : G → ℝ) (eta : ℝ) :
    Finset (AddChar G ℂ) :=
    Finset.univ.filter fun psi ↦
    eta * (∑ x : G, f x * mu x) ≤
      ‖∑ x : G, (f x * mu x : ℝ) * psi x‖

@[simp] theorem mem_relativeLargeSpectrum {mu f : G → ℝ} {eta : ℝ}
    {psi : AddChar G ℂ} :
    psi ∈ relativeLargeSpectrum mu f eta ↔
      eta * (∑ x : G, f x * mu x) ≤
        ‖∑ x : G, (f x * mu x : ℝ) * psi x‖ := by
  simp [relativeLargeSpectrum]

end Erdos3.RelativeChangSanders

end

end

section

namespace Erdos3.Chang

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem spectrumSum_map_subRight (T : Finset G) (z : G) (psi : AddChar G ℂ) :
    spectrumSum (T.map (Equiv.subRight z).toEmbedding) psi =
      spectrumSum T psi * psi (-z) := by
  unfold spectrumSum
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.subRight_apply,
    sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [Finset.sum_mul]

theorem norm_spectrumSum_map_subRight (T : Finset G) (z : G) (psi : AddChar G ℂ) :
    ‖spectrumSum (T.map (Equiv.subRight z).toEmbedding) psi‖ = ‖spectrumSum T psi‖ := by
  rw [spectrumSum_map_subRight, norm_mul, AddChar.norm_apply, mul_one]

theorem mem_largeSpectrum_map_subRight_iff
    (T : Finset G) (z : G) (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ largeSpectrum (T.map (Equiv.subRight z).toEmbedding) eta ↔
      psi ∈ largeSpectrum T eta := by
  rw [mem_largeSpectrum, mem_largeSpectrum, Finset.card_map, norm_spectrumSum_map_subRight]

end Erdos3.Chang

end

section

open scoped BigOperators

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem iteratedFiniteSetAverage_translate_le
    {X : Finset G} (hX : X.Nonempty) (m : ℕ) (f : G → ℂ)
    {eta theta : ℝ} (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : G)
    (hphase : ∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) :
    ‖iteratedFiniteSetAverage X f m (x - t) - iteratedFiniteSetAverage X f m x‖ ≤
      (theta + 2 * eta ^ m) * fourierL1 f := by
  apply (norm_sub_translate_le_fourier_sum (iteratedFiniteSetAverage X f m) t x).trans
  calc
    (∑ psi : AddChar G ℂ,
        ‖finiteFourierCoeff (iteratedFiniteSetAverage X f m) psi‖ * ‖psi (-t) - 1‖) ≤
        ∑ psi : AddChar G ℂ, (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
      apply Finset.sum_le_sum
      intro psi _
      rw [finiteFourierCoeff_iteratedFiniteSetAverage, norm_mul, norm_pow,
        norm_character_neg_sub_one]
      have hmu := norm_setFourierMultiplier_le_one hX psi
      by_cases hlarge : eta ≤ ‖setFourierMultiplier X psi‖
      · have hpow : ‖setFourierMultiplier X psi‖ ^ m ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) hmu
        have hp := hphase psi ((mem_largeSpectrum_iff_le_multiplier hX eta psi).2 hlarge)
        calc
          ‖setFourierMultiplier X psi‖ ^ m * ‖finiteFourierCoeff f psi‖ * ‖1 - psi t‖ ≤
              1 * ‖finiteFourierCoeff f psi‖ * theta := by gcongr
          _ ≤ (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
            have hepow : 0 ≤ eta ^ m := pow_nonneg heta m
            have hf : 0 ≤ ‖finiteFourierCoeff f psi‖ := norm_nonneg _
            nlinarith
      · have htail : ‖setFourierMultiplier X psi‖ ^ m ≤ eta ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hlarge) m
        have hchord : ‖1 - psi t‖ ≤ 2 := by
          calc
            ‖1 - psi t‖ ≤ ‖(1 : ℂ)‖ + ‖psi t‖ := norm_sub_le _ _
            _ = 2 := by norm_num
        calc
          ‖setFourierMultiplier X psi‖ ^ m * ‖finiteFourierCoeff f psi‖ * ‖1 - psi t‖ ≤
              eta ^ m * ‖finiteFourierCoeff f psi‖ * 2 := by gcongr
          _ ≤ (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
            have hf : 0 ≤ ‖finiteFourierCoeff f psi‖ := norm_nonneg _
            nlinarith
    _ = (theta + 2 * eta ^ m) * fourierL1 f := by rw [fourierL1, Finset.mul_sum]

theorem translate_le_of_iteratedFiniteSetAverage_approx
    {X : Finset G} (hX : X.Nonempty) (m : ℕ) (f : G → ℂ)
    {delta eta theta : ℝ} (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : G)
    (happrox : ∀ y, ‖iteratedFiniteSetAverage X f m y - f y‖ ≤ delta)
    (hphase : ∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) :
    ‖f (x - t) - f x‖ ≤ 2 * delta + (theta + 2 * eta ^ m) * fourierL1 f := by
  let p := iteratedFiniteSetAverage X f m
  have hdecomp : f (x - t) - f x =
      (f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x) := by ring
  rw [hdecomp]
  calc
    ‖(f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x)‖ ≤
        ‖f (x - t) - p (x - t)‖ + ‖p (x - t) - p x‖ + ‖p x - f x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ delta + ((theta + 2 * eta ^ m) * fourierL1 f) + delta := by
      apply add_le_add
      · apply add_le_add
        · simpa only [norm_sub_rev] using happrox (x - t)
        · exact iteratedFiniteSetAverage_translate_le hX m f heta htheta t x hphase
      · exact happrox x
    _ = 2 * delta + (theta + 2 * eta ^ m) * fourierL1 f := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteConvolution
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def finiteConvolution (f g : H → ℂ) (x : H) : ℂ :=
  𝔼 y, f y * g (x - y)

theorem finiteConvolution_fourier (f g : H → ℂ) (x : H) :
    finiteConvolution f g x =
      ∑ χ : AddChar H ℂ, (finiteFourierCoeff f χ * finiteFourierCoeff g χ) * χ x := by
  symm
  have hχ (χ : AddChar H ℂ) :
      (finiteFourierCoeff f χ * finiteFourierCoeff g χ) * χ x =
        𝔼 y, f y * (finiteFourierCoeff g χ * χ (x - y)) := by
    rw [mul_assoc, finiteFourierCoeff, Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro y _
    rw [addChar_sub_star]
    ring
  simp_rw [hχ]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.mul_sum, finiteFourier_inversion]

theorem finiteConvolution_fourier_mass_sq (f g : H → ℂ) :
    (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff f χ * finiteFourierCoeff g χ‖) ^ 2 ≤
      (𝔼 x, ‖f x‖ ^ 2) * (𝔼 x, ‖g x‖ ^ 2) := by
  simp only [norm_mul]
  rw [← finiteFourier_parseval, ← finiteFourier_parseval]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EmbeddedFiniteConditioning
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def ofPositiveWeights {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) : FiniteProbabilityWeights X where
  weight x := w x / ∑ y, w y
  nonneg x := div_nonneg (hw x) hmass.le
  total := by rw [← Finset.sum_div, div_self hmass.ne']

theorem ofPositiveWeights_mean {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (f : X → ℝ) :
    (ofPositiveWeights w hw hmass).mean f = (∑ x, w x * f x) / ∑ x, w x := by
  simp only [mean, ofPositiveWeights, div_mul_eq_mul_div, Finset.sum_div]

theorem ofPositiveWeights_complexMean {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (f : X → ℂ) :
    (ofPositiveWeights w hw hmass).complexMean f =
      (∑ x, (w x : ℂ) * f x) / ((∑ x, w x : ℝ) : ℂ) := by
  simp only [complexMean, ofPositiveWeights, Complex.ofReal_div, div_mul_eq_mul_div, Finset.sum_div]

theorem ofPositiveWeights_weight_ne_zero {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (x : X) :
    (ofPositiveWeights w hw hmass).weight x ≠ 0 ↔ w x ≠ 0 := by
  change w x / (∑ y, w y) ≠ 0 ↔ w x ≠ 0
  constructor
  · intro h hx
    apply h
    rw [hx, zero_div]
  · intro hx
    exact div_ne_zero hx hmass.ne'

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem norm_complexMean_sub_le_weight_l1 {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.complexMean f - q.complexMean f‖ ≤ ∑ x, |p.weight x - q.weight x| := by
  simp only [complexMean, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans_eq (mul_one _)

theorem exists_positive_weight_norm_ge_mean {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (f : X → ℂ) :
    ∃ x, 0 < p.weight x ∧ ‖p.complexMean f‖ ≤ ‖f x‖ := by
  classical
  let A := Finset.univ.filter (fun x => 0 < p.weight x)
  have hA : A.Nonempty := by
    by_contra hn
    have hzero (x : X) : p.weight x = 0 := by
      apply le_antisymm _ (p.nonneg x)
      apply le_of_not_gt
      intro hx
      exact hn ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have ht := p.total
    simp only [hzero, Finset.sum_const_zero] at ht
    norm_num at ht
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun y => ‖f y‖) hA
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  apply (norm_sum_le _ _).trans
  calc
    (∑ y, ‖(p.weight y : ℂ) * f y‖) = ∑ y, p.weight y * ‖f y‖ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg y)]
    _ ≤ ∑ y, p.weight y * ‖f x‖ := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : 0 < p.weight y
      · exact mul_le_mul_of_nonneg_left (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)) hy.le
      · have hz : p.weight y = 0 := le_antisymm (le_of_not_gt hy) (p.nonneg y)
        simp only [hz, zero_mul, le_refl]
    _ = ‖f x‖ := by rw [← Finset.sum_mul, p.total, one_mul]

theorem exists_piece_discrepancy_of_weight_l1 {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (f g : X → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    {η : ℝ} (hweights : (∑ x, |p.weight x - q.weight x|) ≤ η) :
    ∃ x, 0 < p.weight x ∧ ‖p.complexMean f - q.complexMean g‖ - η ≤ ‖f x - g x‖ := by
  obtain ⟨x, hx, hnorm⟩ := p.exists_positive_weight_norm_ge_mean (fun y => f y - g y)
  have heq : p.complexMean (fun y => f y - g y) = p.complexMean f - p.complexMean g := by
    simp only [complexMean, mul_sub, Finset.sum_sub_distrib]
  rw [heq] at hnorm
  have hmove := (norm_complexMean_sub_le_weight_l1 p q g hg).trans hweights
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (p.complexMean f) (p.complexMean g) (q.complexMean g)
  exact ⟨x, hx, by linarith⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

theorem normalized_finite_weights_l1_le {X : Type*} [Fintype X] (f g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hfMass : 0 < ∑ x, f x) (hgMass : 0 < ∑ x, g x) :
    (∑ x, |f x / (∑ y, f y) - g x / (∑ y, g y)|) ≤
      2 * (∑ x, |f x - g x|) / (∑ x, f x) := by
  let I := ∑ x, f x
  let J := ∑ x, g x
  have hI : 0 < I := hfMass
  have hJ : 0 < J := hgMass
  have hm : |I - J| ≤ ∑ x, |f x - g x| := by
    dsimp only [I, J]
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hpoint (x : X) : |f x / I - g x / J| ≤
      |f x - g x| / I + g x * |1 / I - 1 / J| := by
    have heq : f x / I - g x / J = (f x - g x) / I + g x * (1 / I - 1 / J) := by ring
    rw [heq]
    simpa only [abs_div, abs_of_pos hI, abs_mul, abs_of_nonneg (hg x)] using
      abs_add_le ((f x - g x) / I) (g x * (1 / I - 1 / J))
  calc
    _ ≤ ∑ x, (|f x - g x| / I + g x * |1 / I - 1 / J|) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = (∑ x, |f x - g x|) / I + J * |1 / I - 1 / J| := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = (∑ x, |f x - g x|) / I + |I - J| / I := by
      rw [positive_mass_inverse_difference hI hJ]
    _ ≤ (∑ x, |f x - g x|) / I + (∑ x, |f x - g x|) / I :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hm hI.le)
    _ = 2 * (∑ x, |f x - g x|) / (∑ x, f x) := by dsimp only [I]; ring

theorem finite_weight_mass_pos_of_relative_error {X : Type*} [Fintype X]
    (f g : X → ℝ) (hfMass : 0 < ∑ x, f x) {δ : ℝ} (hδ : δ < 1)
    (herr : ∀ x, |g x - f x| ≤ δ * f x) : 0 < ∑ x, g x := by
  have hlower : (1 - δ) * (∑ x, f x) ≤ ∑ x, g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := (abs_le.mp (herr x)).1
    nlinarith
  exact (mul_pos (sub_pos.mpr hδ) hfMass).trans_le hlower

theorem normalized_finite_weights_l1_relative {X : Type*} [Fintype X] (f g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hfMass : 0 < ∑ x, f x) (hgMass : 0 < ∑ x, g x)
    {δ : ℝ} (herr : ∀ x, |g x - f x| ≤ δ * f x) :
    (∑ x, |f x / (∑ y, f y) - g x / (∑ y, g y)|) ≤ 2 * δ := by
  have he : (∑ x, |f x - g x|) ≤ δ * ∑ x, f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simpa only [abs_sub_comm] using herr x
  apply (normalized_finite_weights_l1_le f g hg hfMass hgMass).trans
  calc
    2 * (∑ x, |f x - g x|) / (∑ x, f x) ≤
        2 * (δ * ∑ x, f x) / (∑ x, f x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hfMass.le
    _ = 2 * δ := by field_simp

theorem normalized_finite_weights_pair_l1 {X : Type*} [Fintype X] (f g h : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hfMass : 0 < ∑ x, f x) (hgMass : 0 < ∑ x, g x) (hhMass : 0 < ∑ x, h x)
    {δ : ℝ} (hgerr : ∀ x, |g x - f x| ≤ δ * f x) (hherr : ∀ x, |h x - f x| ≤ δ * f x) :
    (∑ x, |g x / (∑ y, g y) - h x / (∑ y, h y)|) ≤ 4 * δ := by
  have hg' := normalized_finite_weights_l1_relative f g hg hfMass hgMass hgerr
  have hh' := normalized_finite_weights_l1_relative f h hh hfMass hhMass hherr
  have ht : (∑ x, |g x / (∑ y, g y) - h x / (∑ y, h y)|) ≤
      (∑ x, |f x / (∑ y, f y) - g x / (∑ y, g y)|) +
      (∑ x, |f x / (∑ y, f y) - h x / (∑ y, h y)|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    simpa only [abs_sub_comm] using
      abs_sub_le (g x / (∑ y, g y)) (f x / (∑ y, f y)) (h x / (∑ y, h y))
  linarith

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem eq_of_weight_eq {X : Type*} [Fintype X] {p q : FiniteProbabilityWeights X}
    (h : ∀ x, p.weight x = q.weight x) : p = q := by
  cases p with
  | mk wp hp tp =>
    cases q with
    | mk wq hq tq =>
      have he : wp = wq := funext h
      subst wq
      rfl

theorem ofPositiveWeights_probability {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X) :
    ofPositiveWeights p.weight p.nonneg (by rw [p.total]; norm_num) = p := by
  apply eq_of_weight_eq
  intro x
  change p.weight x / (∑ y, p.weight y) = p.weight x
  rw [p.total, div_one]

def restrictedWeight {X : Type*} [DecidableEq X] (w : X → ℝ) (G : Finset X) (x : X) : ℝ :=
  if x ∈ G then w x else 0

theorem restrictedWeight_nonneg {X : Type*} [DecidableEq X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (G : Finset X) (x : X) : 0 ≤ restrictedWeight w G x := by
  unfold restrictedWeight
  split_ifs
  · exact hw x
  · exact le_rfl

theorem restrictedWeight_total {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ) (G : Finset X) :
    (∑ x, restrictedWeight w G x) = ∑ x ∈ G, w x := by
  simp [restrictedWeight]

theorem ofPositiveWeights_mass {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (G : Finset X) :
    (ofPositiveWeights w hw hmass).mass G = (∑ x ∈ G, w x) / ∑ x, w x := by
  simp only [mass, ofPositiveWeights, Finset.sum_div]

noncomputable def conditionPositiveWeights {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (G : Finset X) (hG : 0 < ∑ x ∈ G, w x) :
    FiniteProbabilityWeights X :=
  (ofPositiveWeights w hw hmass).condition G (by
    rw [ofPositiveWeights_mass]
    exact div_pos hG hmass)

theorem conditionPositiveWeights_weight {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (G : Finset X) (hG : 0 < ∑ x ∈ G, w x) (x : X) :
    (conditionPositiveWeights w hw hmass G hG).weight x = restrictedWeight w G x / ∑ y ∈ G, w y := by
  unfold conditionPositiveWeights condition
  change (if x ∈ G then w x / (∑ y, w y) else 0) / (ofPositiveWeights w hw hmass).mass G =
    restrictedWeight w G x / ∑ y ∈ G, w y
  rw [ofPositiveWeights_mass]
  by_cases hx : x ∈ G
  · simp only [restrictedWeight, hx, ite_true]
    field_simp [hmass.ne', hG.ne']
  · simp only [restrictedWeight, hx, ite_false, zero_div]

theorem conditionPositiveWeights_eq_restricted {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (G : Finset X) (hG : 0 < ∑ x ∈ G, w x) :
    conditionPositiveWeights w hw hmass G hG =
      ofPositiveWeights (restrictedWeight w G) (restrictedWeight_nonneg w hw G)
        (by rw [restrictedWeight_total]; exact hG) := by
  apply eq_of_weight_eq
  intro x
  rw [conditionPositiveWeights_weight]
  change restrictedWeight w G x / (∑ y ∈ G, w y) =
    restrictedWeight w G x / (∑ y, restrictedWeight w G y)
  rw [restrictedWeight_total]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem ofPositiveWeights_complexMean_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (w : X → ℝ) (v : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (htotal : 0 < ∑ x, w x) (vtotal : 0 < ∑ y, v y) (he : ∀ x, w x = v (e x))
    (f : X → ℂ) (g : Y → ℂ) (hfg : ∀ x, f x = g (e x)) :
    (ofPositiveWeights w hw htotal).complexMean f = (ofPositiveWeights v hv vtotal).complexMean g := by
  rw [ofPositiveWeights_complexMean, ofPositiveWeights_complexMean]
  have hsum : (∑ x, w x) = ∑ y, v y := Fintype.sum_equiv e _ _ he
  have hnum : (∑ x, (w x : ℂ) * f x) = ∑ y, (v y : ℂ) * g y := by
    apply Fintype.sum_equiv e
    intro x
    rw [he x, hfg x]
  rw [hsum, hnum]

theorem ofPositiveWeights_mean_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (w : X → ℝ) (v : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (htotal : 0 < ∑ x, w x) (vtotal : 0 < ∑ y, v y) (he : ∀ x, w x = v (e x))
    (f : X → ℝ) (g : Y → ℝ) (hfg : ∀ x, f x = g (e x)) :
    (ofPositiveWeights w hw htotal).mean f = (ofPositiveWeights v hv vtotal).mean g := by
  have h := congrArg Complex.re (ofPositiveWeights_complexMean_equiv e w v hw hv htotal vtotal he
    (fun x => (f x : ℂ)) (fun y => (g y : ℂ)) (fun x => congrArg Complex.ofReal (hfg x)))
  simpa only [complexMean_re, Complex.ofReal_re] using h

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators Classical

def finiteEmbeddingRange {X Y : Type*} [Fintype Y] (e : Y ↪ X) : Finset X := Finset.univ.map e

theorem sum_finiteEmbeddingRange {X Y A : Type*} [Fintype Y] [AddCommMonoid A]
    (e : Y ↪ X) (f : X → A) : (∑ x ∈ finiteEmbeddingRange e, f x) = ∑ y, f (e y) := by
  rw [finiteEmbeddingRange, Finset.sum_map]

noncomputable def finiteEmbeddingRangeEquiv {X Y : Type*} [Fintype Y] (e : Y ↪ X) :
    Y ≃ ↥(finiteEmbeddingRange e) := Equiv.ofBijective
  (fun y => ⟨e y, Finset.mem_map.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩) (by
    constructor
    · intro y z h
      exact e.injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp x.property
      exact ⟨y, Subtype.ext hy⟩)

namespace FiniteProbabilityWeights

theorem total_pos_of_embedding {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (e : Y ↪ X) (h : 0 < ∑ y, w (e y)) : 0 < ∑ x, w x := by
  have hs : 0 < ∑ x ∈ finiteEmbeddingRange e, w x := by rw [sum_finiteEmbeddingRange]; exact h
  exact hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => hw x))

theorem conditionPositiveWeights_complexMean {X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x)
    (G : Finset X) (hG : 0 < ∑ x ∈ G, w x) (f : X → ℂ) :
    (conditionPositiveWeights w hw hmass G hG).complexMean f =
      (∑ x ∈ G, (w x : ℂ) * f x) / ((∑ x ∈ G, w x : ℝ) : ℂ) := by
  simp only [complexMean, conditionPositiveWeights_weight, Complex.ofReal_div,
    div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp [restrictedWeight, apply_ite, ite_mul]

noncomputable def conditionAlongEmbedding {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (e : Y ↪ X) (h : 0 < ∑ y, w (e y)) :
    FiniteProbabilityWeights X :=
  conditionPositiveWeights w hw (total_pos_of_embedding w hw e h) (finiteEmbeddingRange e)
    (by rw [sum_finiteEmbeddingRange]; exact h)

theorem conditionAlongEmbedding_complexMean {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (e : Y ↪ X) (h : 0 < ∑ y, w (e y)) (f : X → ℂ) :
    (conditionAlongEmbedding w hw e h).complexMean f =
      (ofPositiveWeights (fun y => w (e y)) (fun y => hw (e y)) h).complexMean (fun y => f (e y)) := by
  rw [conditionAlongEmbedding, conditionPositiveWeights_complexMean, ofPositiveWeights_complexMean,
    sum_finiteEmbeddingRange, sum_finiteEmbeddingRange]

theorem conditionAlongEmbedding_mean {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (e : Y ↪ X) (h : 0 < ∑ y, w (e y)) (f : X → ℝ) :
    (conditionAlongEmbedding w hw e h).mean f =
      (ofPositiveWeights (fun y => w (e y)) (fun y => hw (e y)) h).mean (fun y => f (e y)) := by
  have he := congrArg Complex.re (conditionAlongEmbedding_complexMean w hw e h (fun x => (f x : ℂ)))
  simpa only [complexMean_re, Complex.ofReal_re] using he

theorem uniform_condition_embedding_mean {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]
    (e : Y ↪ X) (h : 0 < (uniform X).mass (finiteEmbeddingRange e)) (f : X → ℝ) :
    ((uniform X).condition (finiteEmbeddingRange e) h).mean f = 𝔼 y, f (e y) := by
  rw [uniform_condition_mean]
  exact (Fintype.expect_equiv (finiteEmbeddingRangeEquiv e) (fun y => f (e y)) (fun x => f x.val)
    (fun _ => rfl)).symm

end FiniteProbabilityWeights

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxChartCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal ContDiff

noncomputable def coordinateBoxCutoff {ι : Type*} [Fintype ι]
    (χ : ℝ → ℝ) (r : ℝ) (v : ι → ℝ) : ℝ := ∏ i, χ (v i / r)

theorem coordinateBoxCutoff_range {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (r : ℝ) (v : ι → ℝ) :
    0 ≤ coordinateBoxCutoff χ r v ∧ coordinateBoxCutoff χ r v ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => (hχ _).1),
    Finset.prod_le_one₀ (fun index _ => (hχ _).1) (fun index _ => (hχ _).2)⟩

theorem coordinateBoxCutoff_eq_one {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, |x| ≤ 1 / 2 → χ x = 1) {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ r / 2) : coordinateBoxCutoff χ r v = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply hχ
  rw [abs_div, abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  linarith [hv i]

theorem coordinateBoxCutoff_eq_zero {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 3 / 4 ≤ |x| → χ x = 0) {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∃ i, 3 * r / 4 ≤ |v i|) : coordinateBoxCutoff χ r v = 0 := by
  classical
  obtain ⟨i, hi⟩ := hv
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply hχ
  rw [abs_div, abs_of_pos hr]
  apply (le_div_iff₀ hr).mpr
  linarith

theorem contDiff_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (r : ℝ) : ContDiff ℝ ∞ (coordinateBoxCutoff (ι := ι) χ r) := by
  unfold coordinateBoxCutoff
  apply contDiff_prod
  intro i _
  exact hχ.comp ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.div_const r)

theorem hasCompactSupport_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 3 / 4 ≤ |x| → χ x = 0) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (coordinateBoxCutoff (ι := ι) χ r) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ι → ℝ) (3 * r / 4))
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * r / 4)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  exact hv (coordinateBoxCutoff_eq_zero χ hχ hr v ⟨i, hi.le⟩)

theorem lipschitz_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ) (A r : ℝ≥0)
    (hr : 0 < r) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hLip : LipschitzWith A χ) :
    LipschitzWith (Fintype.card ι * A / r) (coordinateBoxCutoff (ι := ι) χ r) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have hr' : (0 : ℝ) < r := hr
  have hcoord (i) : |v i - w i| ≤ dist v w := by
    simpa only [Real.dist_eq] using dist_le_pi_dist v w i
  have hd (i) : |χ (v i / r) - χ (w i / r)| ≤ ((A : ℝ) / r) * dist v w := by
    have h := hLip.dist_le_mul (v i / r) (w i / r)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr'] at h
    apply h.trans
    calc
      (A : ℝ) * (|v i - w i| / r) = ((A : ℝ) / r) * |v i - w i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
  have hprod := abs_finset_prod_sub_prod_le Finset.univ (fun i => χ (v i / r))
    (fun i => χ (w i / r)) (B := 1) (δ := ((A : ℝ) / r) * dist v w) le_rfl (by positivity)
    (fun i _ => by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2)
    (fun i _ => by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2) (fun i _ => hd i)
  rw [Real.dist_eq]
  apply hprod.trans_eq
  simp only [Finset.card_univ, one_pow, mul_one, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  ring

theorem exists_smooth_box_cutoffs :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ {ι : Type*} [Fintype ι] (r : ℝ≥0), 0 < r →
      ∃ ψ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧
        (∀ v, (∀ i, |v i| ≤ (r : ℝ) / 2) → ψ v = 1) ∧
        (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) ∧
        LipschitzWith (Fintype.card ι * A / r) ψ := by
  obtain ⟨A, hA, χ, hsmooth, hχ, hone, hzero, hLip⟩ := exists_smooth_scalar_cutoff
  refine ⟨A, hA, ?_⟩
  intro ι _ r hr
  exact ⟨coordinateBoxCutoff χ r, contDiff_coordinateBoxCutoff χ hsmooth r,
    hasCompactSupport_coordinateBoxCutoff χ hzero hr,
    coordinateBoxCutoff_range χ hχ r, coordinateBoxCutoff_eq_one χ hone hr,
    coordinateBoxCutoff_eq_zero χ hzero hr, lipschitz_coordinateBoxCutoff χ A r hr hχ hLip⟩

end Erdos3

end

section

namespace Erdos3

open Set

theorem support_subset_box_of_cutoff {ι : Type*} [Fintype ι] (ψ : (ι → ℝ) → ℝ)
    {r : ℝ} (hr : 0 < r) (hzero : ∀ v, (∃ i, 3 * r / 4 ≤ |v i|) → ψ v = 0) :
    Function.support ψ ⊆ Metric.closedBall 0 (3 * r / 4) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * r / 4)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  exact hv (hzero v ⟨i, hi.le⟩)

theorem closedBox_subset_chart_source {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r}) :
    Metric.closedBall 0 (3 * r / 4) ⊆ φ.source := by
  intro v hv
  rw [hsource]
  intro i
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hi := (norm_le_pi_norm v i).trans hv
  rw [Real.norm_eq_abs] at hi
  linarith

theorem boxChartCutoff_support {ι X : Type*} [Fintype ι] [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) (ψ : (ι → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r})
    (hzero : ∀ v, (∃ i, 3 * r / 4 ≤ |v i|) → ψ v = 0) :
    HasCompactSupport (chartCutoff φ ψ) ∧ tsupport (chartCutoff φ ψ) ⊆ φ.target := by
  have hS := closedBox_subset_chart_source φ hr hsource
  have hsupport := support_subset_box_of_cutoff ψ hr hzero
  refine ⟨hasCompactSupport_chartCutoff φ ψ (isCompact_closedBall _ _) hS hsupport, ?_⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := tsupport_chartCutoff_subset φ ψ (isCompact_closedBall _ _) hS hsupport hx
  exact φ.map_source (hS hv)

theorem boxChartCutoff_eq_one {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) (ψ : (ι → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r})
    (hone : ∀ v, (∀ i, |v i| ≤ r / 2) → ψ v = 1) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ r / 2) : chartCutoff φ ψ (φ v) = 1 := by
  rw [chartCutoff_apply φ ψ (by rw [hsource]; intro i; linarith [hv i])]
  exact hone v hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BoundedSmoothTestDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_smooth_unit_uniform_approx (f : E → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (hbound : ∀ x, ‖f x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x, ‖g x - f x‖ ≤ 2 * δ := by
  obtain ⟨u, hu, hus, herr⟩ := exists_compact_smooth_uniform_approx f hf hs hδ
  have hd : 0 < 1 + δ := by linarith
  have hub (x : E) : ‖u x‖ ≤ 1 + δ := by
    calc
      ‖u x‖ = ‖(u x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖u x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ 1 + δ := by linarith [herr x, hbound x]
  have hgb (x : E) : ‖u x / (1 + δ)‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg hd.le]
    exact (div_le_one hd).mpr (hub x)
  refine ⟨fun x => u x / (1 + δ), hu.div_const _,
    hus.comp_left (g := fun y : ℝ => y / (1 + δ)) (zero_div _), hgb, ?_⟩
  intro x
  have hid : u x / (1 + δ) - u x = -δ * (u x / (1 + δ)) := by
    field_simp
    ring
  calc
    ‖u x / (1 + δ) - f x‖ ≤ ‖u x / (1 + δ) - u x‖ + ‖u x - f x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (u x / (1 + δ)) (u x) (f x)
    _ = δ * ‖u x / (1 + δ)‖ + ‖u x - f x‖ := by
      rw [hid, norm_mul, norm_neg, Real.norm_of_nonneg hδ.le]
    _ ≤ 2 * δ := by nlinarith [hgb x, herr x]

theorem exists_smooth_unit_test_l1 [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] [μ.Regular] (f : E → ℝ)
    (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      Integrable g μ ∧ (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  obtain ⟨v, hvc, hvs, hvb, hvi, herr⟩ := exists_continuous_unit_test_l1 μ f hf hbound (half_pos hε)
  let m := μ.real Set.univ
  have hm : 0 ≤ m := measureReal_nonneg
  let δ := ε / (4 * (m + 1))
  have hd : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hgc, hgs, hgb, hgv⟩ := exists_smooth_unit_uniform_approx v hvc hvs hvb hd
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).mono' hgc.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall hgb)
  refine ⟨g, hgc, hgs, hgb, hgi, ?_⟩
  have hpoint (x : E) : ‖f x - g x‖ ≤ ‖f x - v x‖ + 2 * δ := by
    have h : ‖f x - g x‖ ≤ ‖f x - v x‖ + ‖v x - g x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (f x) (v x) (g x)
    rw [norm_sub_rev (v x) (g x)] at h
    linarith [hgv x]
  have hi : Integrable (fun x => ‖f x - v x‖ + 2 * δ) μ :=
    (hfi.sub hvi).norm.add (integrable_const _)
  have hfv : Integrable (fun x => ‖f x - v x‖) μ := (hfi.sub hvi).norm
  have h := integral_mono (hfi.sub hgi).norm hi hpoint
  rw [integral_add hfv (integrable_const _), integral_const, smul_eq_mul] at h
  have hδeq : 4 * (m + 1) * δ = ε := by
    dsimp only [δ]
    field_simp
  have hcost : m * (2 * δ) ≤ ε / 2 := by nlinarith
  change (∫ x, ‖f x - g x‖ ∂μ) ≤ (∫ x, ‖f x - v x‖ ∂μ) + m * (2 * δ) at h
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonDenominatorMultiples
noncomputable section
namespace OAI

section

namespace Erdos3

theorem short_difference_card_of_density {H Q : ℕ} {ρ : ℝ}
    (hQ : 0 < Q) (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (D : Finset ℤ) (hsize : ρ * H ≤ (D.card : ℝ)) :
    2 * H / Q + 1 < D.card := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hdiv : ((2 * H / Q : ℕ) : ℝ) ≤ (2 * H : ℝ) / Q := by
    apply (le_div_iff₀ hQ').mpr
    exact_mod_cast Nat.div_mul_le_self (2 * H) Q
  have hquot : (2 * H : ℝ) / Q ≤ ρ * H / 2 := by
    apply (div_le_iff₀ hQ').mpr
    have h := mul_le_mul_of_nonneg_right hρQ (Nat.cast_nonneg (α := ℝ) H)
    nlinarith only [h]
  have hreal : ((2 * H / Q + 1 : ℕ) : ℝ) < D.card := by
    push_cast
    linarith
  exact_mod_cast hreal

theorem many_multiples_rational_approximation (D : Finset ℤ) (n : ℤ → ℤ)
    {H Q : ℕ} {α ε ρ : ℝ} (hH : 0 < H) (hQ : 0 < Q)
    (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hclose : ∀ h ∈ D, |(h : ℝ) * α - n h| ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |(q : ℝ) * α - p| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := exists_short_integer_difference D hQ hD
    (short_difference_card_of_density hQ hρQ hρH D hsize)
  let q := (y - x).toNat
  let p := n y - n x
  have hqcast : (q : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
  have hq : 0 < q := by omega
  have hqQ : q ≤ Q := by omega
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hqε : (q : ℝ) * ε ≤ Q * ε := mul_le_mul_of_nonneg_right hqQ' hε
  have hfirst : |(q : ℝ) * α - p| ≤ 2 * ε := by
    have hxc := abs_le.mp (hclose x hx)
    have hyc := abs_le.mp (hclose y hy)
    have hqr : (q : ℝ) = (y : ℝ) - x := by exact_mod_cast hqcast
    rw [hqr]
    simp only [p, Int.cast_sub]
    rw [abs_le]
    constructor <;> nlinarith only [hxc.1, hxc.2, hyc.1, hyc.2]
  let m : ℤ → ℤ := fun h => (q : ℤ) * n h - h * p
  have hphase : ∀ h ∈ D,
      |(h : ℝ) * ((q : ℝ) * α - p) - m h| ≤ (q : ℝ) * ε := by
    intro h hh
    have hid : (h : ℝ) * ((q : ℝ) * α - p) - m h =
        (q : ℝ) * ((h : ℝ) * α - n h) := by
      simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact mul_le_mul_of_nonneg_left (hclose h hh) (Nat.cast_nonneg q)
  have happrox := small_linear_phase_of_many_near_integers D m
    (Nat.cast_pos.mpr hH) hρ (mul_nonneg (Nat.cast_nonneg q) hε)
    (hqε.trans hcap) (by nlinarith only [hsmall, hqε])
    (hfirst.trans (by nlinarith only [mul_le_mul_of_nonneg_right hq' hε]))
    hsize (fun h hh => by exact_mod_cast hD h hh) hphase
  refine ⟨q, hq, hqQ, p, happrox.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (mul_nonneg hρ.le (Nat.cast_nonneg H))
  nlinarith only [hqε]

end Erdos3

end

section

namespace Erdos3

theorem exists_common_denominator_subset (D : Finset ℤ) (q : ℤ → ℕ) {K : ℕ}
    (hK : 0 < K) (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    {μ : ℝ} (hsize : (K : ℝ) * μ ≤ D.card) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ q₀ ≤ K ∧ ∃ E : Finset ℤ,
      E ⊆ D ∧ μ ≤ E.card ∧ ∀ h ∈ E, q h = q₀ := by
  have hmap : ∀ h ∈ D, q h ∈ Finset.Icc 1 K := by
    intro h hh
    exact Finset.mem_Icc.mpr ⟨(hq h hh).1, (hq h hh).2⟩
  have hnonempty : (Finset.Icc 1 K).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have hcard : (Finset.Icc 1 K).card = K := by simp
  obtain ⟨q₀, hq₀, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hmap hnonempty (by simpa only [hcard, nsmul_eq_mul] using hsize)
  refine ⟨q₀, (Finset.mem_Icc.mp hq₀).1, (Finset.mem_Icc.mp hq₀).2,
    D.filter (fun h => q h = q₀), Finset.filter_subset _ _, hlarge, ?_⟩
  intro h hh
  exact (Finset.mem_filter.mp hh).2

theorem varying_denominator_multiples_approximation (D : Finset ℤ)
    (q : ℤ → ℕ) (p : ℤ → ℤ) {H K Q : ℕ} {α ε ρ : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hQ : 0 < Q) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : (K : ℝ) * (ρ * H) ≤ D.card)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    (hclose : ∀ h ∈ D, |(q h : ℝ) * ((h : ℝ) * α) - p h| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q * K ∧ ∃ m : ℤ,
      |(r : ℝ) * α - m| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨q₀, hq₀, hq₀K, E, hED, hE, hconstant⟩ :=
    exists_common_denominator_subset D q hK hq hsize
  have hclose' : ∀ h ∈ E, |(h : ℝ) * ((q₀ : ℝ) * α) - p h| ≤ ε := by
    intro h hh
    have he := hclose h (hED hh)
    rw [hconstant h hh] at he
    rw [mul_left_comm]
    exact he
  obtain ⟨r, hr, hrQ, m, hm⟩ := many_multiples_rational_approximation E p
    hH hQ hρ hε hρQ hρH hsmall hcap hE (fun h hh => hD h (hED hh)) hclose'
  refine ⟨r * q₀, Nat.mul_pos hr hq₀, Nat.mul_le_mul hrQ hq₀K, m, ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialParameterContinuity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mvPolynomial_support_card_le_fintype {I : Type*} [Fintype I]
    (p : MvPolynomial I ℝ) {d : ℕ} (hd : ∀ i, p.degreeOf i ≤ d) :
    p.support.card ≤ (d + 1) ^ Fintype.card I := by
  classical
  let f : p.support → (I → Fin (d + 1)) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_iff.mp (hd i)) m.val m.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun hab i)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem mvPolynomial_unit_box_bound {I : Type*} [Fintype I]
    (p : MvPolynomial I ℝ) {d : ℕ} (hd : ∀ i, p.degreeOf i ≤ d)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ m, |p.coeff m| ≤ C)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |MvPolynomial.eval x p| ≤ (d + 1 : ℝ) ^ Fintype.card I * C := by
  have hcard : (p.support.card : ℝ) ≤ (d + 1 : ℝ) ^ Fintype.card I := by
    exact_mod_cast mvPolynomial_support_card_le_fintype p hd
  calc
    _ ≤ ∑ m ∈ p.support, |p.coeff m| := mvPolynomial_eval_abs_le_sum_coeff p x hx
    _ ≤ ∑ _m ∈ p.support, C := Finset.sum_le_sum (fun m _ => hc m)
    _ = (p.support.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hC

theorem mvPolynomial_pderiv_degreeOf_le {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j i : I) {d : ℕ} (hd : p.degreeOf i ≤ d) :
    (MvPolynomial.pderiv j p).degreeOf i ≤ d := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  have hc : p.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro hz
    apply MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv, hz, zero_mul]
  have hb := MvPolynomial.degreeOf_le_iff.mp hd _ (MvPolynomial.mem_support_iff.mpr hc)
  have hi : m i ≤ (m + Finsupp.single j 1 : I →₀ ℕ) i := by simp only [Finsupp.add_apply]; omega
  exact hi.trans hb

theorem mvPolynomial_pderiv_coeff_bound {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j : I) {d : ℕ} (hd : p.degreeOf j ≤ d)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ m, |p.coeff m| ≤ C) (m : I →₀ ℕ) :
    |(MvPolynomial.pderiv j p).coeff m| ≤ (d : ℝ) * C := by
  rw [MvPolynomial.coeff_pderiv]
  by_cases hz : p.coeff (m + Finsupp.single j 1) = 0
  · rw [hz, zero_mul, abs_zero]
    positivity
  · have hd' := MvPolynomial.degreeOf_le_iff.mp hd _ (MvPolynomial.mem_support_iff.mpr hz)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hd'
    have hdR : (m j + 1 : ℝ) ≤ d := by exact_mod_cast hd'
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m j + 1)]
    exact (mul_le_mul (hc _) hdR (by positivity) hC).trans_eq (mul_comm C d)

theorem mvPolynomial_pderiv_unit_box_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ) {d : ℕ} (hd : ∀ i, p.degreeOf i ≤ d)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ m, |p.coeff m| ≤ C)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (j : I) :
    |MvPolynomial.eval x (MvPolynomial.pderiv j p)| ≤
      (d + 1 : ℝ) ^ Fintype.card I * ((d : ℝ) * C) :=
  mvPolynomial_unit_box_bound _ (fun i => mvPolynomial_pderiv_degreeOf_le p j i (hd i))
    (by positivity) (mvPolynomial_pderiv_coeff_bound p j (hd j) hC hc) x hx

theorem mvPolynomial_second_pderiv_unit_box_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I ℝ) {d : ℕ} (hd : ∀ i, p.degreeOf i ≤ d)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ m, |p.coeff m| ≤ C)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (j k : I) :
    |MvPolynomial.eval x (MvPolynomial.pderiv k (MvPolynomial.pderiv j p))| ≤
      (d + 1 : ℝ) ^ Fintype.card I * ((d : ℝ) * ((d : ℝ) * C)) :=
  mvPolynomial_pderiv_unit_box_bound _ (fun i => mvPolynomial_pderiv_degreeOf_le p j i (hd i))
    (by positivity) (mvPolynomial_pderiv_coeff_bound p j (hd j) hC hc) x hx k

end Erdos3

end

section

namespace Erdos3

theorem polynomialOperator_fderiv_entry {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (A : (I → ℝ) → (J → ℝ) →L[ℝ] (O → ℝ)) (p : Matrix O J (MvPolynomial I ℝ))
    (hentry : ∀ y row col, A y (Pi.single col 1) row = MvPolynomial.eval y (p row col))
    (x : I → ℝ) (hA : DifferentiableAt ℝ A x) (j : I) (row : O) (col : J) :
    (fderiv ℝ A x (Pi.single j 1)) (Pi.single col 1) row =
      MvPolynomial.eval x (MvPolynomial.pderiv j (p row col)) := by
  have hscalar : (fun y => A y (Pi.single col 1) row) =
      (fun y => MvPolynomial.eval y (p row col)) := funext (fun y => hentry y row col)
  have hB : DifferentiableAt ℝ (fun y => A y (Pi.single col 1)) x :=
    hA.clm_apply (differentiableAt_const _)
  have hp := mvPolynomial_fderiv_coordinate (p row col) x j
  rw [← hscalar, fderiv_apply hB row, fderiv_clm_apply hA (differentiableAt_const _)] at hp
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply] at hp
  exact hp

theorem polynomialOperator_fderiv_norm_le {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (A : (I → ℝ) → (J → ℝ) →L[ℝ] (O → ℝ)) (p : Matrix O J (MvPolynomial I ℝ))
    (hentry : ∀ y row col, A y (Pi.single col 1) row = MvPolynomial.eval y (p row col))
    (x : I → ℝ) (hA : DifferentiableAt ℝ A x) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ row col j, |MvPolynomial.eval x (MvPolynomial.pderiv j (p row col))| ≤ M) :
    ‖fderiv ℝ A x‖ ≤ Fintype.card I * (Fintype.card J * M) := by
  apply clm_norm_le_card_mul_of_basis _ (mul_nonneg (Nat.cast_nonneg _) hM)
  intro j
  apply clm_norm_le_card_mul_of_entries _ hM
  intro col row
  rw [polynomialOperator_fderiv_entry A p hentry x hA j row col]
  exact hp row col j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mvPolynomial_mod_single_support {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j : I) {m : I →₀ ℕ}
    (hm : m ∈ (p.modMonomial (Finsupp.single j 1)).support) : m j = 0 := by
  by_contra hz
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  exact MvPolynomial.mem_support_iff.mp hm (MvPolynomial.coeff_modMonomial_of_le p hle)

theorem mvPolynomial_eval_update_of_support_zero {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j : I) (hp : ∀ m ∈ p.support, m j = 0)
    (x : I → ℝ) (t : ℝ) : MvPolynomial.eval (Function.update x j t) p = MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    rw [hp m hm, pow_zero, pow_zero]
  · rw [Function.update_of_ne hi]

theorem mvPolynomial_eval_sub_zero_coordinate {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j : I) (x : I → ℝ) :
    MvPolynomial.eval x p - MvPolynomial.eval (Function.update x j 0) p =
      x j * MvPolynomial.eval x (p.divMonomial (Finsupp.single j 1)) := by
  have h := congrArg (MvPolynomial.eval x) (p.divMonomial_add_modMonomial_single j)
  have h0 := congrArg (MvPolynomial.eval (Function.update x j 0))
    (p.divMonomial_add_modMonomial_single j)
  simp only [map_add, map_mul, MvPolynomial.eval_X, Function.update_self, zero_mul, zero_add] at h h0
  rw [mvPolynomial_eval_update_of_support_zero _ j
    (fun m hm => mvPolynomial_mod_single_support p j hm) x 0] at h0
  linarith

theorem mvPolynomial_div_single_degreeOf_le {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℝ) (j i : I) {d : ℕ} (hd : p.degreeOf i ≤ d) :
    (p.divMonomial (Finsupp.single j 1)).degreeOf i ≤ d := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  have hc : p.coeff (Finsupp.single j 1 + m) ≠ 0 := by
    simpa only [MvPolynomial.coeff_divMonomial] using MvPolynomial.mem_support_iff.mp hm
  have hb := MvPolynomial.degreeOf_le_iff.mp hd _ (MvPolynomial.mem_support_iff.mpr hc)
  have hi : m i ≤ (Finsupp.single j 1 + m : I →₀ ℕ) i := by simp only [Finsupp.add_apply]; omega
  exact hi.trans hb

theorem mvPolynomial_div_single_coeff_bound {I : Type*}
    (p : MvPolynomial I ℝ) (j : I) {C : ℝ} (hc : ∀ m, |p.coeff m| ≤ C) (m : I →₀ ℕ) :
    |(p.divMonomial (Finsupp.single j 1)).coeff m| ≤ C := by
  rw [MvPolynomial.coeff_divMonomial]
  exact hc _

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]

noncomputable def polynomialVectorMap (p : O → MvPolynomial I ℝ) (x : I → ℝ) (o : O) : ℝ :=
  MvPolynomial.eval x (p o)

omit [DecidableEq I] in
theorem polynomialVectorMap_contDiff (p : O → MvPolynomial I ℝ) :
    ContDiff ℝ ∞ (polynomialVectorMap p) := contDiff_pi.mpr (fun o => mvPolynomial_contDiff_eval (p o))

theorem polynomialVectorMap_fderiv_entry (p : O → MvPolynomial I ℝ) (x : I → ℝ) (i : I) (o : O) :
    fderiv ℝ (polynomialVectorMap p) x (Pi.single i 1) o =
      MvPolynomial.eval x (MvPolynomial.pderiv i (p o)) := by
  have hd := (polynomialVectorMap_contDiff p).differentiable (by norm_num) x
  have he := mvPolynomial_fderiv_coordinate (p o) x i
  change fderiv ℝ (fun y => polynomialVectorMap p y o) x (Pi.single i 1) = _ at he
  rw [fderiv_apply hd o] at he
  exact he

omit [DecidableEq I] in
theorem polynomialVectorMap_norm_bound (p : O → MvPolynomial I ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ‖polynomialVectorMap p x‖ ≤ (d + 1 : ℝ) ^ Fintype.card I * C := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro o
  exact mvPolynomial_unit_box_bound (p o) (hd o) hC (hc o) x hx

theorem polynomialVectorMap_fderiv_bound (p : O → MvPolynomial I ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ‖fderiv ℝ (polynomialVectorMap p) x‖ ≤
      Fintype.card I * ((d + 1 : ℝ) ^ Fintype.card I * ((d : ℝ) * C)) := by
  apply clm_norm_le_card_mul_of_entries _ (by positivity)
  intro i o
  rw [polynomialVectorMap_fderiv_entry]
  exact mvPolynomial_pderiv_unit_box_bound (p o) (hd o) hC (hc o) x hx i

theorem polynomialVectorMap_second_fderiv_bound [DecidableEq O]
    (p : O → MvPolynomial I ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ o m, |(p o).coeff m| ≤ C) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ (polynomialVectorMap p)) x‖ ≤
      Fintype.card I * (Fintype.card I *
        ((d + 1 : ℝ) ^ Fintype.card I * ((d : ℝ) * ((d : ℝ) * C)))) := by
  have hs : ContDiff ℝ 2 (polynomialVectorMap p) := (polynomialVectorMap_contDiff p).of_le (by norm_num)
  have hs' : ContDiff ℝ 1 (fderiv ℝ (polynomialVectorMap p)) := hs.fderiv_right (by norm_num)
  have hA := hs'.differentiable one_ne_zero x
  exact polynomialOperator_fderiv_norm_le _ (fun o i => MvPolynomial.pderiv i (p o))
    (fun y o i => polynomialVectorMap_fderiv_entry p y i o) x hA (by positivity)
    (fun o i j => mvPolynomial_second_pderiv_unit_box_bound (p o) (hd o) hC (hc o) x hx i j)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def polynomialBoxLip (n d : ℕ) (C : ℝ≥0) : ℝ≥0 :=
  n * ((d+1 : ℝ≥0)^n * (d*C))

theorem polynomialVectorMap_lipschitzOn_box {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (p : O → MvPolynomial I ℝ) {d : ℕ} (hd : ∀ o, (p o).totalDegree ≤ d)
    (C : ℝ≥0) (hc : ∀ o, realPolynomialMass (p o) ≤ C) :
    LipschitzOnWith (polynomialBoxLip (Fintype.card I) d C) (polynomialVectorMap p)
      (Metric.closedBall 0 1) := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (polynomialVectorMap_contDiff p).differentiable (by norm_num) x) _ (convex_closedBall 0 1)
  intro x hx
  have hx' : ∀ i, |x i| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    intro i
    exact (norm_le_pi_norm x i).trans hx
  have he := polynomialVectorMap_fderiv_bound p
    (fun o i => (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hd o)) C.coe_nonneg
    (fun o m => (realPolynomialMass_coeff_le (p o) m).trans (hc o)) x hx'
  change ‖fderiv ℝ (polynomialVectorMap p) x‖ ≤ (polynomialBoxLip (Fintype.card I) d C : ℝ)
  simpa only [polynomialBoxLip, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_one] using he

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

abbrev PolynomialParameter (Z I : Type*) := Option (Z ⊕ I)

def polynomialParameterPoint {Z I : Type*} (t : ℝ) (z : Z → ℝ) (x : I → ℝ) :
    PolynomialParameter Z I → ℝ := fun s => match s with
  | none => t
  | some (.inl j) => z j
  | some (.inr i) => x i

noncomputable def polynomialParameterInjection (Z I : Type*) [Fintype I] :
    (I → ℝ) →L[ℝ] (PolynomialParameter Z I → ℝ) :=
  ContinuousLinearMap.pi (fun s => match s with
    | none => 0
    | some (.inl _) => 0
    | some (.inr i) => ContinuousLinearMap.proj i)

theorem polynomialParameterPoint_affine {Z I : Type*} [Fintype I]
    (t : ℝ) (z : Z → ℝ) (x : I → ℝ) :
    polynomialParameterPoint t z x = polynomialParameterPoint t z 0 + polynomialParameterInjection Z I x := by
  ext s
  rcases s with _ | (j | i) <;> simp [polynomialParameterPoint, polynomialParameterInjection]

theorem polynomialParameterInjection_norm_le (Z I : Type*) [Fintype Z] [Fintype I] :
    ‖polynomialParameterInjection Z I‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro s
  rcases s with _ | (j | i)
  · simp [polynomialParameterInjection]
  · simp [polynomialParameterInjection]
  · simpa [polynomialParameterInjection] using norm_le_pi_norm x i

theorem polynomialParameterPoint_unit_box {Z I : Type*} {t : ℝ} (ht : |t| ≤ 1)
    {z : Z → ℝ} (hz : ∀ i, |z i| ≤ 1) {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (s : PolynomialParameter Z I) : |polynomialParameterPoint t z x s| ≤ 1 := by
  rcases s with _ | (j | i)
  · exact ht
  · exact hz j
  · exact hx i

noncomputable def parameterPolynomialMap {Z I O : Type*} [Fintype Z] [Fintype I] [Fintype O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) (t : ℝ) (z : Z → ℝ) (x : I → ℝ) : O → ℝ :=
  polynomialVectorMap p (polynomialParameterPoint t z x)

theorem parameterPolynomialMap_contDiff {Z I O : Type*} [Fintype Z] [Fintype I] [Fintype O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) (t : ℝ) (z : Z → ℝ) :
    ContDiff ℝ ∞ (parameterPolynomialMap p t z) := by
  have he : parameterPolynomialMap p t z =
      fun x => polynomialVectorMap p (polynomialParameterPoint t z 0 + polynomialParameterInjection Z I x) :=
    funext (fun x => congrArg (polynomialVectorMap p) (polynomialParameterPoint_affine t z x))
  rw [he]
  exact (polynomialVectorMap_contDiff p).comp (contDiff_const.add (polynomialParameterInjection Z I).contDiff)

theorem parameterPolynomialMap_sub_zero {Z I O : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] [Fintype O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) (t : ℝ) (z : Z → ℝ) (x : I → ℝ) :
    parameterPolynomialMap p t z x - parameterPolynomialMap p 0 z x =
      t • parameterPolynomialMap (fun o => (p o).divMonomial (Finsupp.single none 1)) t z x := by
  ext o
  have he : Function.update (polynomialParameterPoint t z x) none 0 = polynomialParameterPoint 0 z x := by
    funext s
    rcases s with _ | (j | i) <;> simp [polynomialParameterPoint]
  have ht := mvPolynomial_eval_sub_zero_coordinate (p o) none (polynomialParameterPoint t z x)
  rw [he] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators ContDiff

theorem realPolynomialMass_pderiv_degreeOf {I : Type*} (p : MvPolynomial I ℝ)
    (i : I) {d : ℕ} (hd : p.degreeOf i ≤ d) :
    realPolynomialMass (pderiv i p) ≤ (d : ℝ) * realPolynomialMass p := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ p.support, (d : ℝ) * |p.coeff m| := by
      apply Finset.sum_le_sum
      intro m hm
      rw [pderiv_monomial, realPolynomialMass_monomial, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (m i : ℝ) from Nat.cast_nonneg _)]
      have hmi : (m i : ℝ) ≤ d := by exact_mod_cast (monomial_le_degreeOf i hm).trans hd
      nlinarith [abs_nonneg (p.coeff m)]
    _ = _ := by rw [realPolynomialMass, Finset.mul_sum]

theorem polynomialVectorMap_mass_c2_bounds {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : O → MvPolynomial I ℝ) {d : ℕ} (hd : ∀ o i, (p o).degreeOf i ≤ d)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ o, realPolynomialMass (p o) ≤ C)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ‖polynomialVectorMap p x‖ ≤ C ∧
      ‖fderiv ℝ (polynomialVectorMap p) x‖ ≤ Fintype.card I * ((d : ℝ) * C) ∧
      ‖fderiv ℝ (fderiv ℝ (polynomialVectorMap p)) x‖ ≤
        Fintype.card I * (Fintype.card I * ((d : ℝ) * ((d : ℝ) * C))) := by
  have hfirst (o : O) (i : I) : realPolynomialMass (pderiv i (p o)) ≤ (d : ℝ) * C :=
    (realPolynomialMass_pderiv_degreeOf (p o) i (hd o i)).trans
      (mul_le_mul_of_nonneg_left (hmass o) (Nat.cast_nonneg _))
  have hsecond (o : O) (i j : I) :
      realPolynomialMass (pderiv j (pderiv i (p o))) ≤ (d : ℝ) * ((d : ℝ) * C) :=
    (realPolynomialMass_pderiv_degreeOf (pderiv i (p o)) j
      (mvPolynomial_pderiv_degreeOf_le (p o) i j (hd o j))).trans
      (mul_le_mul_of_nonneg_left (hfirst o i) (Nat.cast_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro o
    exact (mvPolynomial_eval_abs_le_sum_coeff (p o) x hx).trans (hmass o)
  · apply clm_norm_le_card_mul_of_entries _ (mul_nonneg (Nat.cast_nonneg _) hC)
    intro i o
    rw [polynomialVectorMap_fderiv_entry]
    exact (mvPolynomial_eval_abs_le_sum_coeff (pderiv i (p o)) x hx).trans (hfirst o i)
  · have hs : ContDiff ℝ 2 (polynomialVectorMap p) :=
      (polynomialVectorMap_contDiff p).of_le (by norm_num)
    have hs' : ContDiff ℝ 1 (fderiv ℝ (polynomialVectorMap p)) := hs.fderiv_right (by norm_num)
    exact polynomialOperator_fderiv_norm_le _ (fun o i => pderiv i (p o))
      (fun y o i => polynomialVectorMap_fderiv_entry p y i o) x (hs'.differentiable one_ne_zero x)
      (by positivity) (fun o i j =>
        (mvPolynomial_eval_abs_le_sum_coeff (pderiv j (pderiv i (p o))) x hx).trans (hsecond o i j))

noncomputable def polynomialMassC2Budget (N d : ℕ) (C : ℝ) : ℝ :=
  (1 + (N : ℝ) * d) ^ 2 * C

theorem polynomialMassC2Budget_nonneg (N d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ polynomialMassC2Budget N d C := by unfold polynomialMassC2Budget; positivity

theorem polynomialMassC2Budget_dominates (N d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    C ≤ polynomialMassC2Budget N d C ∧
      N * ((d : ℝ) * C) ≤ polynomialMassC2Budget N d C ∧
      N * (N * ((d : ℝ) * ((d : ℝ) * C))) ≤ polynomialMassC2Budget N d C := by
  have hx : 0 ≤ (N : ℝ) * d := by positivity
  have h0 : 1 ≤ (1 + (N : ℝ) * d)^2 := by nlinarith [sq_nonneg ((N : ℝ) * d)]
  have h1 : (N : ℝ) * d ≤ (1 + (N : ℝ) * d)^2 := by nlinarith [sq_nonneg ((N : ℝ) * d)]
  have h2 : ((N : ℝ) * d)^2 ≤ (1 + (N : ℝ) * d)^2 := by nlinarith
  unfold polynomialMassC2Budget
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right h0 hC
  · nlinarith [mul_le_mul_of_nonneg_right h1 hC]
  · nlinarith [mul_le_mul_of_nonneg_right h2 hC]

theorem polynomialMassC2Budget_le_exp (N d : ℕ) {C P Q : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hN : (N : ℝ) ≤ Real.exp P) (hCQ : C ≤ Real.exp Q) :
    polynomialMassC2Budget N d C ≤ Real.exp (2 * P + 2 * d + Q + 2) := by
  have hN1 := one_add_le_exp_succ hP hN
  have hd1 : (d : ℝ) + 1 ≤ Real.exp d := Real.add_one_le_exp _
  have hb : 1 + (N : ℝ) * d ≤ Real.exp (P + d + 1) := by
    calc
      _ ≤ (1 + (N : ℝ)) * ((d : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) d]
      _ ≤ Real.exp (P + 1) * Real.exp d := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp (P + d + 1))^2 * Real.exp Q := by
      unfold polynomialMassC2Budget
      gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem matrixSupCLM_sub {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    matrixSupCLM (A-B) = matrixSupCLM A-matrixSupCLM B := by
  ext x i
  exact congrFun (Matrix.sub_mulVec A B x) i

noncomputable def polynomialColumns {P I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → MvPolynomial P ℝ) (x : P → ℝ) : (J → ℝ) →L[ℝ] (I → ℝ) :=
  matrixSupCLM (fun i j => MvPolynomial.eval x (p i j))

theorem polynomialColumns_lipschitzOn_box {P I J : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [Fintype J] (p : I → J → MvPolynomial P ℝ) {d : ℕ}
    (hd : ∀ i j, (p i j).totalDegree ≤ d) (C : ℝ≥0) (hc : ∀ i j, realPolynomialMass (p i j) ≤ C) :
    LipschitzOnWith (Fintype.card J * polynomialBoxLip (Fintype.card P) d C)
      (polynomialColumns p) (Metric.closedBall 0 1) := by
  have hp := polynomialVectorMap_lipschitzOn_box (fun ij : I × J => p ij.1 ij.2)
    (fun ij => hd ij.1 ij.2) C (fun ij => hc ij.1 ij.2)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hE : 0 ≤ (polynomialBoxLip (Fintype.card P) d C : ℝ)*dist x y := by positivity
  have he (i) (j) : |MvPolynomial.eval x (p i j)-MvPolynomial.eval y (p i j)| ≤
      (polynomialBoxLip (Fintype.card P) d C : ℝ)*dist x y :=
    (dist_le_pi_dist (polynomialVectorMap (fun ij : I × J => p ij.1 ij.2) x)
      (polynomialVectorMap (fun ij : I × J => p ij.1 ij.2) y) (i,j)).trans (hp.dist_le_mul x hx y hy)
  let A : Matrix I J ℝ := fun i j => MvPolynomial.eval x (p i j)
  let B : Matrix I J ℝ := fun i j => MvPolynomial.eval y (p i j)
  rw [dist_eq_norm]
  change ‖matrixSupCLM A-matrixSupCLM B‖ ≤ _
  rw [← matrixSupCLM_sub]
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using
    matrixSupCLM_norm_le (A-B) hE he

end Erdos3

end

section

namespace Erdos3

noncomputable def centeredPolynomialVariable {Z I : Type*} (center : Z → ℝ) :
    Z ⊕ I → MvPolynomial (PolynomialParameter Z I) ℝ
  | .inl z => MvPolynomial.C (center z) +
      MvPolynomial.X none * MvPolynomial.X (some (.inl z))
  | .inr i => MvPolynomial.X (some (.inr i))

noncomputable def centeredPolynomial {Z I : Type*} (center : Z → ℝ)
    (p : MvPolynomial (Z ⊕ I) ℝ) : MvPolynomial (PolynomialParameter Z I) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (centeredPolynomialVariable center) p

theorem centeredPolynomialVariable_eval {Z I : Type*} (center : Z → ℝ)
    (t : ℝ) (z : Z → ℝ) (x : I → ℝ) (j : Z ⊕ I) :
    MvPolynomial.eval (polynomialParameterPoint t z x) (centeredPolynomialVariable center j) =
      Sum.elim (fun i => center i + t * z i) x j := by
  cases j <;> simp [centeredPolynomialVariable, polynomialParameterPoint]

theorem centeredPolynomial_eval {Z I : Type*} (center : Z → ℝ)
    (p : MvPolynomial (Z ⊕ I) ℝ) (t : ℝ) (z : Z → ℝ) (x : I → ℝ) :
    MvPolynomial.eval (polynomialParameterPoint t z x) (centeredPolynomial center p) =
      MvPolynomial.eval (Sum.elim (fun i => center i + t * z i) x) p := by
  unfold centeredPolynomial
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (MvPolynomial.eval (polynomialParameterPoint t z x)).comp MvPolynomial.C =
      RingHom.id ℝ := by ext a; simp
  rw [hc]
  congr 2
  funext j
  exact centeredPolynomialVariable_eval center t z x j

theorem centeredPolynomial_eval_zero {Z I : Type*} (center : Z → ℝ)
    (p : MvPolynomial (Z ⊕ I) ℝ) (z : Z → ℝ) (x : I → ℝ) :
    MvPolynomial.eval (polynomialParameterPoint 0 z x) (centeredPolynomial center p) =
      MvPolynomial.eval (Sum.elim center x) p := by
  simpa only [zero_mul, add_zero] using centeredPolynomial_eval center p 0 z x

theorem centeredPolynomialVariable_mass_le {Z I : Type*} (center : Z → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hc : ∀ z, |center z| ≤ A) (j : Z ⊕ I) :
    realPolynomialMass (centeredPolynomialVariable center j) ≤ A + 1 := by
  cases j with
  | inl z =>
    apply (realPolynomialMass_add_le _ _).trans
    apply add_le_add
    · simpa only [realPolynomialMass_C] using hc z
    · exact (realPolynomialMass_mul_le _ _).trans (by simp only [realPolynomialMass_X, one_mul, le_refl])
  | inr i => simpa only [centeredPolynomialVariable, realPolynomialMass_X] using (le_add_of_nonneg_left hA : (1 : ℝ) ≤ A + 1)

theorem centeredPolynomialVariable_totalDegree_le {Z I : Type*} (center : Z → ℝ) (j : Z ⊕ I) :
    (centeredPolynomialVariable center j).totalDegree ≤ 2 := by
  cases j with
  | inl z =>
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  | inr i => simp [centeredPolynomialVariable]

theorem centeredPolynomial_mass_le {Z I : Type*} (center : Z → ℝ)
    (p : MvPolynomial (Z ⊕ I) ℝ) {A : ℝ} (hA : 0 ≤ A) (hc : ∀ z, |center z| ≤ A)
    {d : ℕ} (hd : p.totalDegree ≤ d) :
    realPolynomialMass (centeredPolynomial center p) ≤ realPolynomialMass p * (A + 1) ^ d :=
  realPolynomialMass_substitution_le p _ (by linarith)
    (centeredPolynomialVariable_mass_le center hA hc) hd

theorem centeredPolynomial_totalDegree_le {Z I : Type*} (center : Z → ℝ)
    (p : MvPolynomial (Z ⊕ I) ℝ) {d : ℕ} (hd : p.totalDegree ≤ d) :
    (centeredPolynomial center p).totalDegree ≤ d * 2 :=
  polynomial_substitution_totalDegree_le p _ (centeredPolynomialVariable_totalDegree_le center) hd

end Erdos3

end

section

namespace Erdos3

theorem polynomialParameterPoint_continuous {Z I : Type*} (t : ℝ) :
    Continuous (fun p : (Z → ℝ) × (I → ℝ) => polynomialParameterPoint t p.1 p.2) := by
  apply continuous_pi
  intro s
  rcases s with _ | (j | i)
  · exact continuous_const
  · exact (continuous_apply j).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd

theorem parameterPolynomialMap_joint_continuous {Z I O : Type*}
    [Fintype Z] [Fintype I] [Fintype O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) (t : ℝ) :
    Continuous (fun y : (Z → ℝ) × (I → ℝ) => parameterPolynomialMap p t y.1 y.2) :=
  (polynomialVectorMap_contDiff p).continuous.comp (polynomialParameterPoint_continuous t)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LocalCoordinateDivergence
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem local_coordinate_vectorField_integration_by_parts
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → (ι → ℝ) → ℝ) (hQ : ∀ i, ContDiff ℝ 1 (Q i))
    (hs : ∀ i, HasCompactSupport (Q i)) (ψ : (ι → ℝ) → ℝ)
    (hψ : ∀ i x, x ∈ tsupport (Q i) → ContDiffAt ℝ 1 ψ x) :
    (∫ x, fderiv ℝ ψ x (fun i => Q i x)) = -∫ x, coordinateDivergence Q x * ψ x := by
  have hDQ (i : ι) : Continuous (fun x => fderiv ℝ (Q i) x (Pi.single i 1)) :=
    ((hQ i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hleft (i : ι) : Integrable (fun x => Q i x * fderiv ℝ ψ x (Pi.single i 1)) := by
    apply (continuous_mul_of_local_right (hQ i).continuous ?_).integrable_of_hasCompactSupport
      ((hs i).mul_right)
    intro x hx
    exact ((hψ i x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hright (i : ι) : Integrable (fun x => fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) := by
    apply (continuous_mul_of_local_right (hDQ i) ?_).integrable_of_hasCompactSupport
      (((hs i).fderiv_apply ℝ (Pi.single i 1)).mul_right)
    intro x hx
    exact (hψ i x ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) hx)).continuousAt
  have hprod (i : ι) : Integrable (fun x => Q i x * ψ x) :=
    (continuous_mul_of_local_right (hQ i).continuous (fun x hx => (hψ i x hx).continuousAt)).integrable_of_hasCompactSupport
      ((hs i).mul_right)
  have hibp (i : ι) : (∫ x, Q i x * fderiv ℝ ψ x (Pi.single i 1)) =
      -∫ x, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i) (hprod i)
      (fun x _ => (hQ i).differentiable (by norm_num) x)
      (fun x hx => (hψ i x hx).differentiableAt (by norm_num))
  calc
    (∫ x, fderiv ℝ ψ x (fun i => Q i x)) =
        ∫ x, ∑ i, Q i x * fderiv ℝ ψ x (Pi.single i 1) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact continuousLinearMap_coordinate_sum _ _
    _ = ∑ i, ∫ x, Q i x * fderiv ℝ ψ x (Pi.single i 1) :=
      integral_finsetSum _ (fun i _ => hleft i)
    _ = -(∑ i, ∫ x, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) := by
      simp only [hibp, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) := by
      rw [integral_finsetSum _ (fun i _ => hright i)]
    _ = -∫ x, coordinateDivergence Q x * ψ x := by simp only [coordinateDivergence, Finset.sum_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SelectedCoordinateMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem clm_coordinateInjection_matrix {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ℝ) →L[ℝ] (ι → ℝ)) (f : ι → κ) :
    A.comp (coordinateInjection f) =
      matrixSupCLM (fun row col => A (Pi.single (f col) 1) row) := by
  ext x row
  change A (coordinateInjection f x) row = _
  rw [coordinateInjection_apply, map_sum, Finset.sum_apply]
  change (∑ i, A (Pi.single (f i) (x i)) row) = ∑ i, A (Pi.single (f i) 1) row * x i
  apply Finset.sum_congr rfl
  intro i _
  have hs : Pi.single (f i) (x i) = (x i) • (Pi.single (f i) (1 : ℝ) : κ → ℝ) := by
    rw [← Pi.single_smul]
    simp
  rw [hs, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SigmaAxisOperator
noncomputable section
namespace OAI

section

namespace Erdos3

variable {D : Type*} [Fintype D] {I O P : D → Type*}
  [∀ d, Fintype (I d)] [∀ d, Fintype (O d)] [∀ d, Fintype (P d)]

noncomputable def sigmaAxisOperator (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ)) :
    ((Σ d, I d) → ℝ) →L[ℝ] ((Σ d, O d) → ℝ) :=
  ContinuousLinearMap.pi (fun s => (ContinuousLinearMap.proj s.2).comp
    ((A s.1).comp (sigmaAxisProjection I s.1)))

omit [Fintype D] [∀ d, Fintype (I d)] [∀ d, Fintype (O d)] in
theorem sigmaAxisOperator_apply (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ))
    (x : (Σ d, I d) → ℝ) (s : Σ d, O d) :
    sigmaAxisOperator A x s = A s.1 (sigmaAxisProjection I s.1 x) s.2 := rfl

omit [Fintype D] [∀ d, Fintype (I d)] [∀ d, Fintype (O d)] in
theorem sigmaAxisProjection_operator (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ))
    (x : (Σ d, I d) → ℝ) (d : D) :
    sigmaAxisProjection O d (sigmaAxisOperator A x) = A d (sigmaAxisProjection I d x) := rfl

omit [Fintype D] [∀ d, Fintype (I d)] [∀ d, Fintype (O d)] [∀ d, Fintype (P d)] in
theorem sigmaAxisOperator_comp (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ))
    (B : ∀ d, (O d → ℝ) →L[ℝ] (P d → ℝ)) :
    (sigmaAxisOperator B).comp (sigmaAxisOperator A) =
      sigmaAxisOperator (fun d => (B d).comp (A d)) := by
  ext x s
  rfl

omit [Fintype D] [∀ d, Fintype (I d)] in
theorem sigmaAxisOperator_id :
    sigmaAxisOperator (fun d => ContinuousLinearMap.id ℝ (I d → ℝ)) =
      ContinuousLinearMap.id ℝ ((Σ d, I d) → ℝ) := by
  ext x s
  rfl

theorem sigmaAxisOperator_norm_le (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ))
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ d, ‖A d‖ ≤ K) : ‖sigmaAxisOperator A‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg x))).mpr
  intro s
  calc
    ‖sigmaAxisOperator A x s‖ ≤ ‖A s.1 (sigmaAxisProjection I s.1 x)‖ := norm_le_pi_norm _ s.2
    _ ≤ ‖A s.1‖ * ‖sigmaAxisProjection I s.1 x‖ := (A s.1).le_opNorm _
    _ ≤ K * ‖x‖ := mul_le_mul (hA s.1) (sigmaAxisProjection_norm_apply_le I s.1 x)
      (norm_nonneg _) hK

omit [Fintype D] [∀ d, Fintype (I d)] in
theorem sigmaAxisOperator_inverse_spec (A : ∀ d, (I d → ℝ) →L[ℝ] (I d → ℝ))
    (hA : ∀ d, (A d).IsInvertible) :
    (sigmaAxisOperator A).IsInvertible ∧
      (sigmaAxisOperator A).inverse = sigmaAxisOperator (fun d => (A d).inverse) := by
  have hr : (sigmaAxisOperator A).comp (sigmaAxisOperator (fun d => (A d).inverse)) =
      ContinuousLinearMap.id ℝ ((Σ d, I d) → ℝ) := by
    ext x s
    change A s.1 ((A s.1).inverse (sigmaAxisProjection I s.1 x)) s.2 = x s
    rw [(hA s.1).self_apply_inverse]
    rfl
  have hl : (sigmaAxisOperator (fun d => (A d).inverse)).comp (sigmaAxisOperator A) =
      ContinuousLinearMap.id ℝ ((Σ d, I d) → ℝ) := by
    ext x s
    change (A s.1).inverse (A s.1 (sigmaAxisProjection I s.1 x)) s.2 = x s
    rw [(hA s.1).inverse_apply_self]
    rfl
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hr hl, ContinuousLinearMap.inverse_eq hr hl⟩

theorem sigmaAxisOperator_inverse_norm_le (A : ∀ d, (I d → ℝ) →L[ℝ] (I d → ℝ))
    (hA : ∀ d, (A d).IsInvertible) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ d, ‖(A d).inverse‖ ≤ K) :
    (sigmaAxisOperator A).IsInvertible ∧ ‖(sigmaAxisOperator A).inverse‖ ≤ K := by
  obtain ⟨hi, he⟩ := sigmaAxisOperator_inverse_spec A hA
  refine ⟨hi, ?_⟩
  rw [he]
  exact sigmaAxisOperator_norm_le _ hK hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteMassErrorSelection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_mass_error_point {X : Type*} [Fintype X] [Nonempty X]
    (A B : X → ℝ) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (hA : ∀ x, A x ≤ 1) (hB : ∀ x, 0 ≤ B x)
    (hmass : m ≤ 𝔼 x, A x) (herr : (𝔼 x, B x) ≤ ε) :
    ∃ x, m / 2 ≤ A x ∧ B x ≤ 2 * ε / m := by
  let c := m / (2 * ε)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcancel : c * ε = m / 2 := by
    dsimp [c]
    field_simp
  have hscore : m / 2 ≤ (𝔼 x, (A x - c * B x)) := by
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
    have hupper := mul_le_mul_of_nonneg_left herr hc.le
    rw [hcancel] at hupper
    linarith
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hscore
  refine ⟨x, ?_, ?_⟩
  · linarith [mul_nonneg hc.le (hB x)]
  · apply (mul_le_mul_iff_right₀ hc).mp
    calc
      c * B x ≤ 1 := by linarith [hA x]
      _ = c * (2 * ε / m) := by
        dsimp [c]
        field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeLieTreeCoefficientBounds
noncomputable section
namespace OAI

section

namespace Erdos3
variable {X : Type*}
attribute [local instance] LieRing.ofAssociativeRing

theorem wordPolynomialEmbedding_single (w : FreeSemigroup X) (r : ℚ) :
    wordPolynomialEmbedding (MonoidAlgebra.single w r) = r • freeWord w.toFreeMonoid := by
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid (MonoidAlgebra.single w r)) = _
  rw [MonoidAlgebra.mapDomain_single, freeWord_single_symm]

theorem freeSemigroup_toFreeMonoid_length (w : FreeSemigroup X) :
    w.toFreeMonoid.length = w.length := by
  cases w
  rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]
  rfl

theorem wordPolynomialEmbedding_truncation (s : ℕ) (p : WordPolynomial X) :
    wordPolynomialEmbedding (wordTruncation s p) = freeTruncation s (wordPolynomialEmbedding p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w r =>
    rw [wordTruncation_single, wordPolynomialEmbedding_single, map_smul, freeTruncation_word,
      freeSemigroup_toFreeMonoid_length]
    split_ifs <;> simp [wordPolynomialEmbedding_single]

theorem wordPolynomialEmbedding_freeLieExpansion (p : FreeLieAlgebra ℚ X) :
    wordPolynomialEmbedding (freeLieWordExpansion p) = freeLieAssociativeExpansion p :=
  DFunLike.congr_fun wordPolynomialEmbedding_comp_freeLie p

theorem lie_lift_eq_of_freeTruncation_eq {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    {p q : FreeLieAlgebra ℚ X}
    (h : freeTruncation s (freeLieAssociativeExpansion p) =
      freeTruncation s (freeLieAssociativeExpansion q)) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  apply lie_lift_eq_of_wordTruncation_eq f hnil
  apply wordPolynomialEmbedding_injective
  rw [wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_truncation,
    wordPolynomialEmbedding_freeLieExpansion, wordPolynomialEmbedding_freeLieExpansion]
  exact h

theorem freeTruncation_eq_of_scaled_series_eq {s : ℕ} {p q : FreeAlgebra ℚ X}
    (h : truncatedSeriesMk s (freeScaleSeries p) = truncatedSeriesMk s (freeScaleSeries q)) :
    freeTruncation s p = freeTruncation s q := by
  rw [freeTruncation_apply, freeTruncation_apply]
  apply Finset.sum_congr rfl
  intro n hn
  exact (truncatedSeriesMk_eq_iff s _ _).mp h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem lie_lift_eq_of_scaled_series_eq {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    {p q : FreeLieAlgebra ℚ X}
    (h : truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion p)) =
      truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion q))) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q :=
  lie_lift_eq_of_freeTruncation_eq f hnil (freeTruncation_eq_of_scaled_series_eq h)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def freeWordCoefficients : FreeAlgebra ℚ X →ₗ[ℚ] (FreeMonoid X →₀ ℚ) :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

theorem freeWordCoefficients_word (w : FreeMonoid X) :
    freeWordCoefficients (freeWord w) = Finsupp.single w 1 := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeWord w)).coeff = _
  rw [freeWord_coeff]
  rfl

theorem freeWordCoefficients_truncation (s : ℕ) (p : FreeAlgebra ℚ X) (w : FreeMonoid X) :
    freeWordCoefficients (freeTruncation s p) w =
      if w.length ≤ s then freeWordCoefficients p w else 0 := by
  classical
  apply freeAlgebra_linear_induction (fun p =>
    freeWordCoefficients (freeTruncation s p) w =
      if w.length ≤ s then freeWordCoefficients p w else 0)
  · simp
  · intro p q hp hq
    simp only [map_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  · intro r p hp
    simp only [map_smul, Finsupp.smul_apply, hp]
    split_ifs <;> simp
  · intro v
    rw [freeTruncation_word]
    by_cases hv : v = w
    · subst v
      split_ifs <;> simp
    · split_ifs <;> simp [freeWordCoefficients_word, hv]

theorem freeWordCoefficients_embedding (p : WordPolynomial X) (w : FreeSemigroup X) :
    freeWordCoefficients (wordPolynomialEmbedding p) w.toFreeMonoid = p.coeff w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid p))).coeff w.toFreeMonoid = _
  rw [AlgEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_apply_of_injective FreeSemigroup.toFreeMonoid_injective p.coeff w

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

theorem wordTruncation_homogeneous (s : ℕ) {n : ℕ} {p : WordPolynomial X}
    (hp : WordHomogeneous n p) :
    wordTruncation s p = if n ≤ s then p else 0 := by
  classical
  ext w
  rw [wordTruncation_coeff]
  by_cases hw : p.coeff w = 0
  · simp only [hw]
    split_ifs <;> simp [hw]
  · rw [hp w hw]
    split_ifs <;> rfl

theorem wordTruncation_freeLie_mem (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    wordTruncation s (freeLieWordExpansion p) ∈ lieWordSubalgebra := by
  apply freeLie_linear_induction (fun p =>
    wordTruncation s (freeLieWordExpansion p) ∈ lieWordSubalgebra)
  · simpa only [map_zero] using lieWordSubalgebra.zero_mem
  · intro p q hp hq
    rw [map_add, map_add]
    exact lieWordSubalgebra.add_mem hp hq
  · intro r p hp
    rw [map_smul, map_smul]
    exact lieWordSubalgebra.smul_mem r hp
  · intro t
    rw [freeLieWordExpansion_tree, wordTruncation_homogeneous s (commutatorTree_homogeneous t)]
    split_ifs
    · exact commutatorTree_mem_lieWordSubalgebra t
    · exact lieWordSubalgebra.zero_mem

noncomputable def freeLieTruncation (s : ℕ) : FreeLieAlgebra ℚ X →ₗ[ℚ] FreeLieAlgebra ℚ X :=
  (dynkinProjection (FreeLieAlgebra.of ℚ)).comp
    ((wordTruncation s).comp freeLieWordExpansion.toLinearMap)

theorem freeLieTruncation_expansion (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieWordExpansion (freeLieTruncation s p) = wordTruncation s (freeLieWordExpansion p) :=
  (lieWordProjection_eq_self_iff _).mpr (wordTruncation_freeLie_mem s p)

theorem freeLieTruncation_associativeExpansion (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieAssociativeExpansion (freeLieTruncation s p) =
      freeTruncation s (freeLieAssociativeExpansion p) := by
  rw [← wordPolynomialEmbedding_freeLieExpansion, freeLieTruncation_expansion,
    wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_freeLieExpansion]

theorem freeLieTruncation_idempotent (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieTruncation s (freeLieTruncation s p) = freeLieTruncation s p := by
  apply freeLieWordExpansion_injective
  rw [freeLieTruncation_expansion, freeLieTruncation_expansion, wordTruncation_idempotent]

theorem freeLieTruncation_support_length (s : ℕ) (p : FreeLieAlgebra ℚ X)
    {w : FreeSemigroup X} (hw : w ∈ (freeLieWordExpansion (freeLieTruncation s p)).coeff.support) :
    w.length ≤ s := by
  have h := Finsupp.mem_support_iff.mp hw
  rw [freeLieTruncation_expansion, wordTruncation_coeff] at h
  by_contra hlen
  exact h (ite_eq_right hlen)

theorem lift_freeLieTruncation {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (p : FreeLieAlgebra ℚ X) :
    FreeLieAlgebra.lift ℚ f (freeLieTruncation s p) = FreeLieAlgebra.lift ℚ f p := by
  rw [← dynkinProjection_lift, freeLieTruncation_expansion,
    dynkinProjection_wordTruncation f hnil, dynkinProjection_lift]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def freeWordSplits (w : FreeMonoid X) : Finset (FreeMonoid X × FreeMonoid X) := by
  classical
  exact (Finset.range (w.length + 1)).image (fun n =>
    (FreeMonoid.ofList (w.toList.take n), FreeMonoid.ofList (w.toList.drop n)))

theorem mem_freeWordSplits (w u v : FreeMonoid X) :
    (u, v) ∈ freeWordSplits w ↔ u * v = w := by
  classical
  unfold freeWordSplits
  constructor
  · intro h
    obtain ⟨n, _, hnv⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnv
    change FreeMonoid.ofList (w.toList.take n ++ w.toList.drop n) = w
    rw [List.take_append_drop]
  · intro h
    subst w
    apply Finset.mem_image.mpr
    refine ⟨u.length, Finset.mem_range.mpr ?_, ?_⟩
    · rw [FreeMonoid.length_mul]
      omega
    · change (FreeMonoid.ofList ((u.toList ++ v.toList).take u.toList.length),
        FreeMonoid.ofList ((u.toList ++ v.toList).drop u.toList.length)) = (u, v)
      simp only [List.take_left, List.drop_left]

theorem freeWordSplits_card_le (w : FreeMonoid X) : (freeWordSplits w).card ≤ w.length + 1 := by
  classical
  unfold freeWordSplits
  exact (Finset.card_image_le).trans_eq (Finset.card_range _)

theorem freeWordCoefficients_mul (p q : FreeAlgebra ℚ X) (w : FreeMonoid X) :
    freeWordCoefficients (p * q) w =
      ∑ uv ∈ freeWordSplits w, freeWordCoefficients p uv.1 * freeWordCoefficients q uv.2 := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p * q)).coeff w = _
  rw [map_mul]
  exact MonoidAlgebra.coeff_mul_antidiag _ _ _ _ (fun {uv} => mem_freeWordSplits w uv.1 uv.2)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

def FreeCoefficientBound (s D M : ℕ) (p : FreeAlgebra ℚ X) : Prop :=
  ∀ w, w.length ≤ s → ∃ a : ℤ,
    (a : ℚ) = (D : ℚ) * freeWordCoefficients p w ∧ a.natAbs ≤ M

namespace FreeCoefficientBound

variable {s D E M N : ℕ} {p q : FreeAlgebra ℚ X}

theorem mono (hp : FreeCoefficientBound s D M p) (hMN : M ≤ N) :
    FreeCoefficientBound s D N p := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  exact ⟨a, ha, hb.trans hMN⟩

theorem zero (s D M : ℕ) : FreeCoefficientBound (X := X) s D M 0 := by
  intro w _
  refine ⟨0, ?_, Nat.zero_le _⟩
  simp

theorem word (s : ℕ) (w : FreeMonoid X) : FreeCoefficientBound s 1 1 (freeWord w) := by
  classical
  intro v _
  by_cases hv : w = v
  · refine ⟨1, ?_, by simp⟩
    simp [freeWordCoefficients_word, hv]
  · refine ⟨0, ?_, by simp⟩
    simp [freeWordCoefficients_word, hv]

theorem one (s : ℕ) : FreeCoefficientBound (X := X) s 1 1 1 := by
  simpa only [map_one] using word s (1 : FreeMonoid X)

theorem neg (hp : FreeCoefficientBound s D M p) : FreeCoefficientBound s D M (-p) := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  refine ⟨-a, ?_, by simpa using hb⟩
  simp only [Int.cast_neg, map_neg, Finsupp.neg_apply, mul_neg, ha]

theorem add_same (hp : FreeCoefficientBound s D M p) (hq : FreeCoefficientBound s D N q) :
    FreeCoefficientBound s D (M + N) (p + q) := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  obtain ⟨b, he, hf⟩ := hq w hw
  refine ⟨a + b, ?_, (Int.natAbs_add_le _ _).trans (Nat.add_le_add hb hf)⟩
  simp only [Int.cast_add, map_add, Finsupp.add_apply, mul_add, ha, he]

theorem enlarge_denominator (hp : FreeCoefficientBound s D M p) (E : ℕ) :
    FreeCoefficientBound s (E * D) (E * M) p := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  refine ⟨(E : ℤ) * a, ?_, ?_⟩
  · push_cast
    rw [ha, mul_assoc]
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul_left E hb

theorem smul {r : ℚ} {a : ℤ} (hp : FreeCoefficientBound s D M p)
    (ha : (a : ℚ) = (E : ℚ) * r) (hbound : a.natAbs ≤ N) :
    FreeCoefficientBound s (E * D) (N * M) (r • p) := by
  intro w hw
  obtain ⟨b, hb, hbM⟩ := hp w hw
  refine ⟨a * b, ?_, ?_⟩
  · simp only [Int.cast_mul, Nat.cast_mul, map_smul, Finsupp.smul_apply, smul_eq_mul, ha, hb]
    ring
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul hbound hbM

theorem mul (hp : FreeCoefficientBound s D M p) (hq : FreeCoefficientBound s E N q) :
    FreeCoefficientBound s (D * E) ((s + 1) * M * N) (p * q) := by
  classical
  intro w hw
  have hlen : ∀ uv ∈ freeWordSplits w, uv.1.length ≤ s ∧ uv.2.length ≤ s := by
    intro uv huv
    have hmul := (mem_freeWordSplits w uv.1 uv.2).mp huv
    have h := congrArg FreeMonoid.length hmul
    rw [FreeMonoid.length_mul] at h
    omega
  choose a ha haM using fun uv : freeWordSplits w => hp uv.val.1 (hlen uv uv.property).1
  choose b hb hbN using fun uv : freeWordSplits w => hq uv.val.2 (hlen uv uv.property).2
  refine ⟨∑ uv, a uv * b uv, ?_, ?_⟩
  · push_cast
    simp_rw [ha, hb]
    rw [freeWordCoefficients_mul, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro uv _
    ring
  · calc
      _ ≤ ∑ uv, (a uv * b uv).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _uv : freeWordSplits w, M * N := by
        apply Finset.sum_le_sum
        intro uv _
        simpa only [Int.natAbs_mul] using Nat.mul_le_mul (haM uv) (hbN uv)
      _ = (freeWordSplits w).card * (M * N) := by simp
      _ ≤ (s + 1) * (M * N) := Nat.mul_le_mul_right _
        ((freeWordSplits_card_le w).trans (Nat.add_le_add_right hw 1))
      _ = _ := by ring

theorem pow (hp : FreeCoefficientBound s D M p) (n : ℕ) :
    FreeCoefficientBound s (D ^ n) (((s + 1) * M) ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using one s
  | succ n ih =>
    simpa only [pow_succ, mul_assoc, Nat.mul_left_comm] using ih.mul hp

theorem sum_finset {ι : Type*} (t : Finset ι) (f : ι → FreeAlgebra ℚ X)
    (hf : ∀ i ∈ t, FreeCoefficientBound s D M (f i)) :
    FreeCoefficientBound s D (t.card * M) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero s D 0
  | @insert i t hi ih =>
    have h := (hf i (Finset.mem_insert_self _ _)).add_same
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, one_mul, Nat.add_comm] using h

theorem list_prod (f : List (FreeAlgebra ℚ X)) (hf : ∀ p ∈ f, FreeCoefficientBound s D M p) :
    FreeCoefficientBound s (D ^ f.length) (((s + 1) * M) ^ f.length) f.prod := by
  induction f with
  | nil => simpa using one s
  | cons p ps ih =>
    have h := (hf p List.mem_cons_self).mul (ih (fun q hq => hf q (List.mem_cons_of_mem p hq)))
    simpa only [List.prod_cons, List.length_cons, pow_succ', mul_assoc] using h

theorem rationalHeight (hp : FreeCoefficientBound s D M p) (hD : 0 < D)
    (w : FreeMonoid X) (hw : w.length ≤ s) :
    RationalHeightLE (freeWordCoefficients p w) (max D M) := by
  obtain ⟨a, ha, hb⟩ := hp w hw
  have heq : freeWordCoefficients p w = (a : ℚ) / (D : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hD.ne')).mpr
    simpa only [Int.cast_natCast, mul_comm] using ha.symm
  rw [heq]
  apply rationalHeightLE_fraction a (D : ℤ) (by exact_mod_cast hD.ne')
  · exact hb.trans (le_max_right _ _)
  · simpa only [Int.natAbs_natCast] using le_max_left D M

end FreeCoefficientBound

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

theorem commutatorTree_coefficient_bound (s : ℕ) (a : FreeMagma X) :
    FreeCoefficientBound s 1 ((2 * (s + 1)) ^ (a.length - 1))
      (wordPolynomialEmbedding (commutatorTree a)) := by
  induction a using FreeMagma.rec with
  | of x =>
    simpa only [commutatorTree, wordPolynomialEmbedding_generator, freeWord_of,
      FreeMagma.length, Nat.sub_self, pow_zero] using
      FreeCoefficientBound.word s (FreeMonoid.of x)
  | mul a b ha hb =>
    have h := (ha.mul hb).add_same (hb.mul ha).neg
    have he : (s + 1) * (2 * (s + 1)) ^ (a.length - 1) * (2 * (s + 1)) ^ (b.length - 1) +
        (s + 1) * (2 * (s + 1)) ^ (b.length - 1) * (2 * (s + 1)) ^ (a.length - 1) =
        (2 * (s + 1)) ^ ((a * b).length - 1) := by
      have ha0 := a.length_pos
      have hb0 := b.length_pos
      rw [show (a * b).length - 1 = (a.length - 1) + (b.length - 1) + 1 by
        change a.length + b.length - 1 = _; omega, pow_succ, pow_add]
      ring
    simpa only [commutatorTree, FreeMagma.length, map_sub, map_add, map_neg, map_mul,
      one_mul, sub_eq_add_neg, he] using h

theorem commutatorTree_coefficient_height (s : ℕ) (a : FreeMagma X)
    (w : FreeSemigroup X) (hw : w.length ≤ s) :
    RationalHeightLE ((commutatorTree a).coeff w) ((2 * (s + 1)) ^ (a.length - 1)) := by
  have h := (commutatorTree_coefficient_bound s a).rationalHeight (by omega)
    w.toFreeMonoid (by simpa only [freeSemigroup_toFreeMonoid_length] using hw)
  have hpow : 1 ≤ (2 * (s + 1)) ^ (a.length - 1) := one_le_pow₀ (by omega)
  simpa only [freeWordCoefficients_embedding, max_eq_right hpow] using h

theorem commutatorTree_coefficient_integral (s : ℕ) (a : FreeMagma X)
    (w : FreeSemigroup X) (hw : w.length ≤ s) :
    ∃ z : ℤ, (z : ℚ) = (commutatorTree a).coeff w ∧ z.natAbs ≤ (2 * (s + 1)) ^ (a.length - 1) := by
  obtain ⟨z, hz, hbound⟩ := commutatorTree_coefficient_bound s a w.toFreeMonoid
    (by simpa only [freeSemigroup_toFreeMonoid_length] using hw)
  exact ⟨z, by simpa only [Nat.cast_one, one_mul, freeWordCoefficients_embedding] using hz, hbound⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.LieBCHContinuity
noncomputable section
namespace OAI

section

namespace Erdos3

open PowerSeries Finset

section Ring
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def nilpotentSeries (f : PowerSeries ℚ) (a : A) : A :=
  ∑ i ∈ range (nilpotencyClass a), coeff i f • a ^ i

theorem nilpotentSeries_eq_sum (f : PowerSeries ℚ) {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentSeries f a = ∑ i ∈ range k, coeff i f • a ^ i := by
  unfold nilpotentSeries
  have hle : nilpotencyClass a ≤ k := csInf_le' h
  apply sum_subset (range_mono hle)
  intro i hi hnot
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (by simpa using hnot))
    (pow_nilpotencyClass ⟨k, h⟩), smul_zero]

theorem nilpotentSeries_eq_finsum (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a) :
    nilpotentSeries f a = ∑ᶠ i : ℕ, coeff i f • a ^ i := by
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have he : a ^ i = 0 := pow_eq_zero_of_le
    (Nat.le_of_not_gt (by simpa using hn)) (pow_nilpotencyClass ha)
  exact hi (by simp [he])

theorem map_nilpotentSeries (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a)
    (φ : A →ₐ[ℚ] B) : φ (nilpotentSeries f a) = nilpotentSeries f (φ a) := by
  obtain ⟨k, hk⟩ := ha
  have hk' : (φ a) ^ k = 0 := by rw [← map_pow, hk, map_zero]
  simp [nilpotentSeries_eq_sum f hk, nilpotentSeries_eq_sum f hk']

theorem nilpotentSeries_exp (a : A) :
    nilpotentSeries (PowerSeries.exp ℚ) a = IsNilpotent.exp a := by
  simp [nilpotentSeries, IsNilpotent.exp, coeff_exp, one_div]

end Ring

section CommRing
variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem hasSubst_C_nilpotent {a : A} (ha : IsNilpotent a) :
    HasSubst (C a : PowerSeries A) := by
  change IsNilpotent (constantCoeff (C a))
  simpa only [constantCoeff_C] using ha

theorem subst_C_nilpotent_eq (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a) :
    f.subst (C a : PowerSeries A) = C (nilpotentSeries f a) := by
  ext n
  rw [coeff_subst' (hasSubst_C_nilpotent ha)]
  simp only [← map_pow, coeff_C]
  cases n with
  | zero => simp only [ite_true, nilpotentSeries_eq_finsum f ha]
  | succ n => simp

noncomputable def nilpotentSeriesHom {a : A} (ha : IsNilpotent a) :
    PowerSeries ℚ →ₐ[ℚ] A :=
  constantCoeff.toRatAlgHom.comp (substAlgHom (hasSubst_C_nilpotent ha))

theorem nilpotentSeriesHom_apply {a : A} (ha : IsNilpotent a) (f : PowerSeries ℚ) :
    nilpotentSeriesHom ha f = nilpotentSeries f a := by
  simp only [nilpotentSeriesHom, AlgHom.comp_apply, RingHom.toRatAlgHom_apply,
    coe_substAlgHom, subst_C_nilpotent_eq f ha, constantCoeff_C]

theorem nilpotentSeries_X {a : A} (ha : IsNilpotent a) :
    nilpotentSeries X a = a := by
  have h := subst_X (R := ℚ) (hasSubst_C_nilpotent ha)
  rw [subst_C_nilpotent_eq _ ha] at h
  exact C_injective h

theorem isNilpotent_nilpotentSeries {a : A} (ha : IsNilpotent a)
    {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    IsNilpotent (nilpotentSeries g a) := by
  have h := (HasSubst.of_constantCoeff_zero' hg).comp (hasSubst_C_nilpotent ha)
  change IsNilpotent (nilpotentSeriesHom ha g) at h
  rwa [nilpotentSeriesHom_apply] at h

theorem nilpotentSeries_subst {a : A} (ha : IsNilpotent a)
    (f : PowerSeries ℚ) {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    nilpotentSeries (f.subst g) a = nilpotentSeries f (nilpotentSeries g a) := by
  have h := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hg)
    (hasSubst_C_nilpotent ha) f
  rw [subst_C_nilpotent_eq _ ha, subst_C_nilpotent_eq _ ha,
    subst_C_nilpotent_eq _ (isNilpotent_nilpotentSeries ha hg)] at h
  exact C_injective h

end CommRing
end Erdos3

end

section

namespace Erdos3

open PowerSeries

section Ring
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def nilpotentLog (a : A) : A := nilpotentSeries (log ℚ) a

theorem nilpotentLog_eq_sum {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentLog a = ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ (i + 1) / i) • a ^ i := by
  rw [nilpotentLog, nilpotentSeries_eq_sum _ h]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hzero : i = 0
  · simp [hzero]
  · simp [coeff_log, hzero]

theorem nilpotentLog_zero : nilpotentLog (0 : A) = 0 := by
  simp [nilpotentLog_eq_sum (pow_one (0 : A))]

theorem map_nilpotentLog {a : A} (ha : IsNilpotent a) (φ : A →ₐ[ℚ] B) :
    φ (nilpotentLog a) = nilpotentLog (φ a) := map_nilpotentSeries _ ha φ

end Ring

section CommRing
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem isNilpotent_nilpotentLog_comm {a : A} (ha : IsNilpotent a) :
    IsNilpotent (nilpotentLog a) := isNilpotent_nilpotentSeries ha constantCoeff_log

theorem exp_nilpotentLog_comm {a : A} (ha : IsNilpotent a) :
    IsNilpotent.exp (nilpotentLog a) = 1 + a := by
  have h := nilpotentSeries_subst ha (exp ℚ) (g := log ℚ) constantCoeff_log
  rw [formal_exp_log, ← nilpotentSeriesHom_apply ha, map_add, map_one,
    nilpotentSeriesHom_apply, nilpotentSeries_X ha, nilpotentSeries_exp] at h
  exact h.symm

theorem nilpotentLog_exp_sub_one_comm {a : A} (ha : IsNilpotent a) :
    nilpotentLog (IsNilpotent.exp a - 1) = a := by
  have h := nilpotentSeries_subst ha (log ℚ) (g := exp ℚ - 1)
    (by simp [constantCoeff_exp])
  rw [formal_log_exp, nilpotentSeries_X ha, ← nilpotentSeriesHom_apply ha,
    map_sub, map_one, nilpotentSeriesHom_apply, nilpotentSeries_exp] at h
  exact h.symm

end CommRing

section Ring
variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem isNilpotent_nilpotentLog {a : A} (ha : IsNilpotent a) :
    IsNilpotent (nilpotentLog a) := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton ℚ a⟩
  have hx : IsNilpotent x :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp ha
  have h := (isNilpotent_nilpotentLog_comm hx).map S.val
  rwa [map_nilpotentLog hx S.val] at h

theorem exp_nilpotentLog {a : A} (ha : IsNilpotent a) :
    IsNilpotent.exp (nilpotentLog a) = 1 + a := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton ℚ a⟩
  have hx : IsNilpotent x :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp ha
  have h := congrArg S.val (exp_nilpotentLog_comm hx)
  rw [IsNilpotent.map_exp (isNilpotent_nilpotentLog_comm hx),
    map_nilpotentLog hx, map_add, map_one] at h
  exact h

theorem nilpotentLog_exp_sub_one {a : A} (ha : IsNilpotent a) :
    nilpotentLog (IsNilpotent.exp a - 1) = a := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton ℚ a⟩
  have hx : IsNilpotent x :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp ha
  have h := congrArg S.val (nilpotentLog_exp_sub_one_comm hx)
  rw [map_nilpotentLog (IsNilpotent.isNilpotent_exp_sub_one hx), map_sub, map_one,
    IsNilpotent.map_exp hx] at h
  exact h

theorem exp_injective_on_nilpotents {a b : A} (ha : IsNilpotent a)
    (hb : IsNilpotent b) (h : IsNilpotent.exp a = IsNilpotent.exp b) : a = b := by
  rw [← nilpotentLog_exp_sub_one ha, ← nilpotentLog_exp_sub_one hb, h]

end Ring
end Erdos3

end

section

namespace Erdos3

open PowerSeries Finset

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem nonUnitalSubalgebra_pow_mem (I : NonUnitalSubalgebra ℚ A) {a : A}
    (ha : a ∈ I) {n : ℕ} (hn : 0 < n) : a ^ n ∈ I := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  clear hn
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem ih ha

theorem nilpotentSeries_sub (f g : PowerSeries ℚ) (a : A) :
    nilpotentSeries (f - g) a = nilpotentSeries f a - nilpotentSeries g a := by
  simp [nilpotentSeries, sub_smul, sum_sub_distrib]

theorem nilpotentSeries_one {a : A} (ha : IsNilpotent a) :
    nilpotentSeries 1 a = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [nilpotentSeries_eq_sum _ (pow_eq_zero_of_le (Nat.le_succ k) hk)]
  simp [coeff_one]

theorem nilpotentSeries_mem (I : NonUnitalSubalgebra ℚ A) {a : A} (ha : a ∈ I)
    {f : PowerSeries ℚ} (hf : constantCoeff f = 0) : nilpotentSeries f a ∈ I := by
  apply I.sum_mem
  intro i hi
  by_cases hzero : i = 0
  · simp [hzero, coeff_zero_eq_constantCoeff, hf]
  · exact I.smul_mem _ (nonUnitalSubalgebra_pow_mem I ha (Nat.pos_of_ne_zero hzero))

theorem nilpotentLog_mem (I : NonUnitalSubalgebra ℚ A) {a : A} (ha : a ∈ I) :
    nilpotentLog a ∈ I := nilpotentSeries_mem I ha constantCoeff_log

theorem exp_sub_one_mem (I : NonUnitalSubalgebra ℚ A) {a : A}
    (ha : a ∈ I) (hna : IsNilpotent a) : IsNilpotent.exp a - 1 ∈ I := by
  rw [← nilpotentSeries_exp a, ← nilpotentSeries_one hna, ← nilpotentSeries_sub]
  exact nilpotentSeries_mem I ha (by simp [constantCoeff_exp])

theorem exp_mul_exp_sub_one_mem (I : NonUnitalSubalgebra ℚ A) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) (hna : IsNilpotent a) (hnb : IsNilpotent b) :
    IsNilpotent.exp a * IsNilpotent.exp b - 1 ∈ I := by
  have hpa := exp_sub_one_mem I ha hna
  have hpb := exp_sub_one_mem I hb hnb
  have hid : IsNilpotent.exp a * IsNilpotent.exp b - 1 =
      (IsNilpotent.exp a - 1) * (IsNilpotent.exp b - 1) +
        (IsNilpotent.exp a - 1) + (IsNilpotent.exp b - 1) := by noncomm_ring
  rw [hid]
  exact I.add_mem (I.add_mem (I.mul_mem hpa hpb) hpa) hpb

noncomputable def nilpotentBCH (a b : A) : A :=
  nilpotentLog (IsNilpotent.exp a * IsNilpotent.exp b - 1)

theorem nilpotentBCH_mem (I : NonUnitalSubalgebra ℚ A) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) (hna : IsNilpotent a) (hnb : IsNilpotent b) :
    nilpotentBCH a b ∈ I :=
  nilpotentLog_mem I (exp_mul_exp_sub_one_mem I ha hb hna hnb)

section NilAlgebra
variable (I : NonUnitalSubalgebra ℚ A) (hI : ∀ a ∈ I, IsNilpotent a)
include hI

theorem exp_nilpotentBCH {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    IsNilpotent.exp (nilpotentBCH a b) = IsNilpotent.exp a * IsNilpotent.exp b := by
  have hn := hI _ (exp_mul_exp_sub_one_mem I ha hb (hI _ ha) (hI _ hb))
  rw [nilpotentBCH, exp_nilpotentLog hn]
  abel

theorem nilpotentBCH_assoc {a b c : A} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    nilpotentBCH (nilpotentBCH a b) c = nilpotentBCH a (nilpotentBCH b c) := by
  have hab := nilpotentBCH_mem I ha hb (hI _ ha) (hI _ hb)
  have hbc := nilpotentBCH_mem I hb hc (hI _ hb) (hI _ hc)
  apply exp_injective_on_nilpotents
    (hI _ (nilpotentBCH_mem I hab hc (hI _ hab) (hI _ hc)))
    (hI _ (nilpotentBCH_mem I ha hbc (hI _ ha) (hI _ hbc)))
  rw [exp_nilpotentBCH I hI hab hc, exp_nilpotentBCH I hI ha hbc,
    exp_nilpotentBCH I hI ha hb, exp_nilpotentBCH I hI hb hc, mul_assoc]

end NilAlgebra

theorem nilpotentBCH_zero_left {a : A} (ha : IsNilpotent a) : nilpotentBCH 0 a = a := by
  simp only [nilpotentBCH, IsNilpotent.exp_zero, one_mul, nilpotentLog_exp_sub_one ha]

theorem nilpotentBCH_zero_right {a : A} (ha : IsNilpotent a) : nilpotentBCH a 0 = a := by
  simp only [nilpotentBCH, IsNilpotent.exp_zero, mul_one, nilpotentLog_exp_sub_one ha]

theorem nilpotentBCH_neg_left {a : A} (ha : IsNilpotent a) : nilpotentBCH (-a) a = 0 := by
  rw [nilpotentBCH, IsNilpotent.exp_neg_mul_exp_self ha, sub_self, nilpotentLog_zero]

theorem nilpotentBCH_neg_right {a : A} (ha : IsNilpotent a) : nilpotentBCH a (-a) = 0 := by
  rw [nilpotentBCH, IsNilpotent.exp_mul_exp_neg_self ha, sub_self, nilpotentLog_zero]

theorem nilpotentBCH_eq_add_of_commute {a b : A} (ha : IsNilpotent a)
    (hb : IsNilpotent b) (hab : Commute a b) : nilpotentBCH a b = a + b := by
  rw [nilpotentBCH, ← IsNilpotent.exp_add_of_commute hab ha hb,
    nilpotentLog_exp_sub_one (hab.isNilpotent_add ha hb)]

end Erdos3

end

section

namespace Erdos3

open IsNilpotent TensorProduct Module.End

variable {R M N P : Type*} [CommRing R] [Algebra ℚ R]
  [AddCommGroup M] [Module R M] [Module ℚ M] [IsScalarTower ℚ R M]
  [AddCommGroup N] [Module R N] [Module ℚ N] [IsScalarTower ℚ R N]
  [AddCommGroup P] [Module R P] [Module ℚ P] [IsScalarTower ℚ R P]

theorem nilpotentLog_intertwine
    {DM : Module.End R M} {DN : Module.End R N} {g : M →ₗ[R] N}
    (hM : IsNilpotent DM) (hN : IsNilpotent DN) (h : DN ∘ₗ g = g ∘ₗ DM) :
    nilpotentLog DN ∘ₗ g = g ∘ₗ nilpotentLog DM := by
  ext x
  obtain ⟨k, hk⟩ := hM
  obtain ⟨l, hl⟩ := hN
  have hmk : DM ^ max k l = 0 := pow_eq_zero_of_le (le_max_left k l) hk
  have hnl : DN ^ max k l = 0 := pow_eq_zero_of_le (le_max_right k l) hl
  have hp (i : ℕ) : (DN ^ i) (g x) = g ((DM ^ i) x) := by
    simpa using LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h i) x
  simp [nilpotentLog_eq_sum hmk, nilpotentLog_eq_sum hnl, hp, map_rat_smul]

theorem nilpotentExp_intertwine_injective
    {DM : Module.End R M} {DN : Module.End R N} {g : M →ₗ[R] N}
    (hM : IsNilpotent DM) (hN : IsNilpotent DN)
    (h : exp DN ∘ₗ g = g ∘ₗ exp DM) : DN ∘ₗ g = g ∘ₗ DM := by
  have hd : (exp DN - 1) ∘ₗ g = g ∘ₗ (exp DM - 1) := by
    ext x
    have hx := LinearMap.congr_fun h x
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
      using congrArg (fun y => y - g x) hx
  have hl := nilpotentLog_intertwine (isNilpotent_exp_sub_one hM)
    (isNilpotent_exp_sub_one hN) hd
  simpa only [nilpotentLog_exp_sub_one hM, nilpotentLog_exp_sub_one hN] using hl

omit [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] in
theorem nilpotentExp_bilinear_injective
    (b : M →ₗ[R] N →ₗ[R] P)
    (DM : Module.End R M) (DN : Module.End R N) (DP : Module.End R P)
    (hM : IsNilpotent DM) (hN : IsNilpotent DN) (hP : IsNilpotent DP)
    (hb : ∀ x y, exp DP (b x y) = b (exp DM x) (exp DN y)) (x : M) (y : N) :
    DP (b x y) = b (DM x) y + b x (DN y) := by
  let DL : Module.End R (M ⊗[R] N) := DM.rTensor N
  let DR : Module.End R (M ⊗[R] N) := DN.lTensor M
  have hL : IsNilpotent DL := hM.map (rTensorAlgHom R M N)
  have hR : IsNilpotent DR := hN.map (lTensorAlgHom R N M)
  have hc : Commute DL DR := by ext; simp [DL, DR]
  let m : M ⊗[R] N →ₗ[R] P := TensorProduct.lift b
  have heL : exp DL = (exp DM).rTensor N := (hM.map_exp (rTensorAlgHom R M N)).symm
  have heR : exp DR = (exp DN).lTensor M := (hN.map_exp (lTensorAlgHom R N M)).symm
  have he : exp DP ∘ₗ m = m ∘ₗ exp (DL + DR) := by
    ext x y
    simp [m, exp_add_of_commute hc hL hR, heL, heR, hb]
  have hd := nilpotentExp_intertwine_injective (hc.isNilpotent_add hL hR) hP he
  simpa [m, DL, DR] using LinearMap.congr_fun hd (x ⊗ₜ[R] y)

theorem nilpotentLog_bilinear
    (b : M →ₗ[R] N →ₗ[R] P)
    (FM : Module.End R M) (FN : Module.End R N) (FP : Module.End R P)
    (hM : IsNilpotent (FM - 1)) (hN : IsNilpotent (FN - 1))
    (hP : IsNilpotent (FP - 1))
    (hb : ∀ x y, FP (b x y) = b (FM x) (FN y)) (x : M) (y : N) :
    nilpotentLog (FP - 1) (b x y) =
      b (nilpotentLog (FM - 1) x) y + b x (nilpotentLog (FN - 1) y) := by
  apply nilpotentExp_bilinear_injective b _ _ _
    (isNilpotent_nilpotentLog hM) (isNilpotent_nilpotentLog hN)
    (isNilpotent_nilpotentLog hP) _ x y
  simpa only [exp_nilpotentLog hM, exp_nilpotentLog hN, exp_nilpotentLog hP,
    show 1 + (FM - 1) = FM by abel,
    show 1 + (FN - 1) = FN by abel,
    show 1 + (FP - 1) = FP by abel] using hb

end Erdos3

end

section

namespace Erdos3

variable {A : Type*} [Ring A] [Algebra ℚ A]

structure NilpotentBCHGroup (I : NonUnitalSubalgebra ℚ A)
    (_hI : ∀ a ∈ I, IsNilpotent a) where
  coord : A
  mem_coord : coord ∈ I

namespace NilpotentBCHGroup
variable {I : NonUnitalSubalgebra ℚ A} {hI : ∀ a ∈ I, IsNilpotent a}

@[ext]
theorem ext {a b : NilpotentBCHGroup I hI} (h : a.coord = b.coord) : a = b := by
  cases a
  cases b
  cases h
  rfl

noncomputable instance : Mul (NilpotentBCHGroup I hI) where
  mul a b := ⟨nilpotentBCH a.coord b.coord,
    nilpotentBCH_mem I a.mem_coord b.mem_coord (hI _ a.mem_coord) (hI _ b.mem_coord)⟩

instance : One (NilpotentBCHGroup I hI) where
  one := ⟨0, I.zero_mem⟩

instance : Inv (NilpotentBCHGroup I hI) where
  inv a := ⟨-a.coord, I.neg_mem a.mem_coord⟩

@[simp] theorem coord_mul (a b : NilpotentBCHGroup I hI) :
    (a * b).coord = nilpotentBCH a.coord b.coord := rfl
@[simp] theorem coord_one : (1 : NilpotentBCHGroup I hI).coord = 0 := rfl
@[simp] theorem coord_inv (a : NilpotentBCHGroup I hI) : (a⁻¹).coord = -a.coord := rfl

noncomputable instance : Group (NilpotentBCHGroup I hI) :=
  Group.ofLeftAxioms
    (fun a b c => ext (nilpotentBCH_assoc I hI a.mem_coord b.mem_coord c.mem_coord))
    (fun a => ext (nilpotentBCH_zero_left (hI _ a.mem_coord)))
    (fun a => ext (nilpotentBCH_neg_left (hI _ a.mem_coord)))

noncomputable def expHom : NilpotentBCHGroup I hI →* Aˣ where
  toFun a :=
    { val := IsNilpotent.exp a.coord
      inv := IsNilpotent.exp (-a.coord)
      val_inv := IsNilpotent.exp_mul_exp_neg_self (hI _ a.mem_coord)
      inv_val := IsNilpotent.exp_neg_mul_exp_self (hI _ a.mem_coord) }
  map_one' := by apply Units.ext; exact IsNilpotent.exp_zero
  map_mul' a b := by
    apply Units.ext
    exact exp_nilpotentBCH I hI a.mem_coord b.mem_coord

@[simp] theorem expHom_val (a : NilpotentBCHGroup I hI) :
    ↑(expHom a) = IsNilpotent.exp a.coord := rfl

theorem expHom_injective : Function.Injective (expHom (I := I) (hI := hI)) := by
  intro a b hab
  apply ext
  exact exp_injective_on_nilpotents (hI _ a.mem_coord) (hI _ b.mem_coord)
    (congrArg Units.val hab)

noncomputable def unipotentSubgroup (I : NonUnitalSubalgebra ℚ A)
    (hI : ∀ a ∈ I, IsNilpotent a) : Subgroup Aˣ := (expHom (I := I) (hI := hI)).range

theorem mem_unipotentSubgroup_iff (u : Aˣ) :
    u ∈ unipotentSubgroup I hI ↔ (u : A) - 1 ∈ I := by
  constructor
  · rintro ⟨a, rfl⟩
    exact exp_sub_one_mem I a.mem_coord (hI _ a.mem_coord)
  · intro hu
    let a : NilpotentBCHGroup I hI := ⟨nilpotentLog ((u : A) - 1), nilpotentLog_mem I hu⟩
    refine ⟨a, ?_⟩
    apply Units.ext
    change IsNilpotent.exp (nilpotentLog ((u : A) - 1)) = (u : A)
    rw [exp_nilpotentLog (hI _ hu)]
    abel

end NilpotentBCHGroup
end Erdos3

end

section

namespace Erdos3

open Finset

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def finiteExp (k : ℕ) (a : A) : A :=
  ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • a ^ i

noncomputable def finiteLog (k : ℕ) (a : A) : A :=
  ∑ i ∈ range k, ((-1 : ℚ) ^ (i + 1) / i) • a ^ i

theorem map_finiteExp (φ : A →ₐ[ℚ] B) (k : ℕ) (a : A) :
    φ (finiteExp k a) = finiteExp k (φ a) := by simp [finiteExp]

theorem map_finiteLog (φ : A →ₐ[ℚ] B) (k : ℕ) (a : A) :
    φ (finiteLog k a) = finiteLog k (φ a) := by simp [finiteLog]

theorem finiteExp_eq_exp {a : A} {k : ℕ} (h : a ^ k = 0) :
    finiteExp k a = IsNilpotent.exp a := (IsNilpotent.exp_eq_sum h).symm

theorem finiteLog_eq_log {a : A} {k : ℕ} (h : a ^ k = 0) :
    finiteLog k a = nilpotentLog a := (nilpotentLog_eq_sum h).symm

noncomputable def bchPolynomial (k : ℕ) : FreeAlgebra ℚ (Fin 2) :=
  finiteLog k (finiteExp k (FreeAlgebra.ι ℚ 0) * finiteExp k (FreeAlgebra.ι ℚ 1) - 1)

noncomputable def bchPolynomialEval (a b : A) : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] A :=
  FreeAlgebra.lift ℚ ![a, b]

theorem bchPolynomialEval_formula (k : ℕ) (a b : A) :
    bchPolynomialEval a b (bchPolynomial k) =
      finiteLog k (finiteExp k a * finiteExp k b - 1) := by
  simp [bchPolynomial, bchPolynomialEval, map_finiteLog, map_finiteExp]

theorem bchPolynomialEval_eq (I : NonUnitalSubalgebra ℚ A) {k : ℕ}
    (hI : ∀ a ∈ I, a ^ k = 0) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    bchPolynomialEval a b (bchPolynomial k) = nilpotentBCH a b := by
  have hna : IsNilpotent a := ⟨k, hI a ha⟩
  have hnb : IsNilpotent b := ⟨k, hI b hb⟩
  rw [bchPolynomialEval_formula, finiteExp_eq_exp (hI a ha), finiteExp_eq_exp (hI b hb),
    finiteLog_eq_log (hI _ (exp_mul_exp_sub_one_mem I ha hb hna hnb))]
  rfl

theorem map_nilpotentBCH (I : NonUnitalSubalgebra ℚ A)
    (hI : ∀ a ∈ I, IsNilpotent a) (φ : A →ₐ[ℚ] B) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) : φ (nilpotentBCH a b) = nilpotentBCH (φ a) (φ b) := by
  rw [nilpotentBCH, map_nilpotentLog (hI _
    (exp_mul_exp_sub_one_mem I ha hb (hI _ ha) (hI _ hb))), map_sub, map_mul, map_one,
    IsNilpotent.map_exp (hI _ ha), IsNilpotent.map_exp (hI _ hb), nilpotentBCH]

end Erdos3

end

section

namespace Erdos3
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

theorem nilpotentBCH_commuting_maps
    (I : NonUnitalSubalgebra ℚ A) (hI : ∀ a ∈ I, IsNilpotent a)
    (J : NonUnitalSubalgebra ℚ B) (hJ : ∀ b ∈ J, IsNilpotent b)
    (L R : A →ₐ[ℚ] B) (hL : ∀ a ∈ I, L a ∈ J) (hR : ∀ a ∈ I, R a ∈ J)
    (hcomm : ∀ a b, Commute (L a) (R b)) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    nilpotentBCH (L a + R a) (L b + R b) = L (nilpotentBCH a b) + R (nilpotentBCH a b) := by
  have hc := nilpotentBCH_mem I ha hb (hI _ ha) (hI _ hb)
  have hca := J.add_mem (hL _ ha) (hR _ ha)
  have hcb := J.add_mem (hL _ hb) (hR _ hb)
  apply exp_injective_on_nilpotents
    (hJ _ (nilpotentBCH_mem J hca hcb (hJ _ hca) (hJ _ hcb)))
    (hJ _ (J.add_mem (hL _ hc) (hR _ hc)))
  rw [exp_nilpotentBCH J hJ hca hcb,
    IsNilpotent.exp_add_of_commute (hcomm a a) (hJ _ (hL _ ha)) (hJ _ (hR _ ha)),
    IsNilpotent.exp_add_of_commute (hcomm b b) (hJ _ (hL _ hb)) (hJ _ (hR _ hb)),
    IsNilpotent.exp_add_of_commute (hcomm _ _) (hJ _ (hL _ hc)) (hJ _ (hR _ hc)),
    ← IsNilpotent.map_exp (hI _ ha) L, ← IsNilpotent.map_exp (hI _ ha) R,
    ← IsNilpotent.map_exp (hI _ hb) L, ← IsNilpotent.map_exp (hI _ hb) R,
    ← IsNilpotent.map_exp (hI _ hc) L, ← IsNilpotent.map_exp (hI _ hc) R,
    exp_nilpotentBCH I hI ha hb, map_mul, map_mul]
  exact (hcomm (IsNilpotent.exp b) (IsNilpotent.exp a)).symm.mul_mul_mul_comm _ _

end Erdos3

end

section

namespace Erdos3

variable (A : Type*) [Ring A] [Algebra ℚ A]

structure NilpotentAlgebraFiltration (s : ℕ) where
  layer : ℕ → Submodule ℚ A
  antitone : Antitone layer
  zero_eq_top : layer 0 = ⊤
  mul_mem : ∀ {i j : ℕ} {a b : A}, a ∈ layer i → b ∈ layer j → a * b ∈ layer (i + j)
  terminal : layer (s + 1) = ⊥

namespace NilpotentAlgebraFiltration
variable {A} {s : ℕ} (F : NilpotentAlgebraFiltration A s)

def layerAlgebra (i : ℕ) : NonUnitalSubalgebra ℚ A where
  carrier := F.layer i
  zero_mem' := (F.layer i).zero_mem
  add_mem' := (F.layer i).add_mem
  smul_mem' c _ hx := (F.layer i).smul_mem c hx
  mul_mem' ha hb := F.antitone (Nat.le_add_right i i) (F.mul_mem ha hb)

@[simp] theorem mem_layerAlgebra (i : ℕ) (a : A) : a ∈ F.layerAlgebra i ↔ a ∈ F.layer i :=
  Iff.rfl

theorem pow_mem {i : ℕ} {a : A} (ha : a ∈ F.layer i) (n : ℕ) :
    a ^ n ∈ F.layer (n * i) := by
  induction n with
  | zero => simp [F.zero_eq_top]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem ih ha

theorem pow_eq_zero {i : ℕ} (hi : 1 ≤ i) {a : A} (ha : a ∈ F.layer i) :
    a ^ (s + 1) = 0 := by
  have h := F.antitone (Nat.le_mul_of_pos_right (s + 1) hi) (F.pow_mem ha (s + 1))
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem isNilpotent_of_mem {i : ℕ} (hi : 1 ≤ i) {a : A} (ha : a ∈ F.layer i) :
    IsNilpotent a := ⟨s + 1, F.pow_eq_zero hi ha⟩

theorem positive_nilpotent : ∀ a ∈ F.layerAlgebra 1, IsNilpotent a :=
  fun _ ha => F.isNilpotent_of_mem le_rfl ha

abbrev Group := NilpotentBCHGroup (F.layerAlgebra 1) F.positive_nilpotent

theorem bchPolynomial_formula {a b : A} (ha : a ∈ F.layer 1) (hb : b ∈ F.layer 1) :
    bchPolynomialEval a b (bchPolynomial (s + 1)) = nilpotentBCH a b :=
  bchPolynomialEval_eq (F.layerAlgebra 1) (fun _ hx => F.pow_eq_zero le_rfl hx) ha hb

theorem bch_mem {i : ℕ} (hi : 1 ≤ i) {a b : A}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer i) : nilpotentBCH a b ∈ F.layer i :=
  nilpotentBCH_mem (F.layerAlgebra i) ha hb
    (F.isNilpotent_of_mem hi ha) (F.isNilpotent_of_mem hi hb)

def subgroup (i : ℕ) : Subgroup F.Group where
  carrier := {a | a.coord ∈ F.layer i}
  one_mem' := (F.layer i).zero_mem
  mul_mem' {a b} ha hb := by
    by_cases hi : 1 ≤ i
    · exact F.bch_mem hi ha hb
    · have he : i = 0 := by omega
      simp [he, F.zero_eq_top]
  inv_mem' ha := (F.layer i).neg_mem ha

theorem exp_sub_one_mem_layer {i : ℕ} {a : A} (ha : a ∈ F.layer i)
    (hna : IsNilpotent a) : IsNilpotent.exp a - 1 ∈ F.layer i :=
  exp_sub_one_mem (F.layerAlgebra i) ha hna

theorem ring_commutator_mem {i j : ℕ} {a b : A}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer j) : a * b - b * a ∈ F.layer (i + j) := by
  apply (F.layer (i + j)).sub_mem (F.mul_mem ha hb)
  simpa only [Nat.add_comm j i] using F.mul_mem hb ha

theorem mul_mem_right {i : ℕ} {a : A} (ha : a ∈ F.layer i) (b : A) :
    a * b ∈ F.layer i := by
  have hb : b ∈ F.layer 0 := by simp [F.zero_eq_top]
  simpa only [Nat.add_zero] using F.mul_mem ha hb

theorem exp_commutator_sub_one_mem {i j : ℕ} {a b : A}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer j) (hna : IsNilpotent a)
    (hnb : IsNilpotent b) :
    IsNilpotent.exp a * IsNilpotent.exp b * IsNilpotent.exp (-a) * IsNilpotent.exp (-b) - 1
      ∈ F.layer (i + j) := by
  have hab := F.ring_commutator_mem (F.exp_sub_one_mem_layer ha hna)
    (F.exp_sub_one_mem_layer hb hnb)
  have he : (IsNilpotent.exp a - 1) * (IsNilpotent.exp b - 1) -
      (IsNilpotent.exp b - 1) * (IsNilpotent.exp a - 1) =
      IsNilpotent.exp a * IsNilpotent.exp b - IsNilpotent.exp b * IsNilpotent.exp a := by
    noncomm_ring
  rw [he] at hab
  have h := F.mul_mem_right (F.mul_mem_right hab (IsNilpotent.exp (-a)))
    (IsNilpotent.exp (-b))
  have hcancel : IsNilpotent.exp b * IsNilpotent.exp a * IsNilpotent.exp (-a) *
      IsNilpotent.exp (-b) = 1 := by
    rw [mul_assoc (IsNilpotent.exp b), IsNilpotent.exp_mul_exp_neg_self hna, mul_one,
      IsNilpotent.exp_mul_exp_neg_self hnb]
  simpa only [sub_mul, hcancel] using h

theorem commutator_mem {i j : ℕ} {a b : F.Group}
    (ha : a.coord ∈ F.layer i) (hb : b.coord ∈ F.layer j) :
    (a * b * a⁻¹ * b⁻¹).coord ∈ F.layer (i + j) := by
  let c := a * b * a⁻¹ * b⁻¹
  have hc : IsNilpotent c.coord := F.positive_nilpotent _ c.mem_coord
  rw [← nilpotentLog_exp_sub_one hc]
  apply nilpotentLog_mem (F.layerAlgebra (i + j))
  have he : IsNilpotent.exp c.coord = IsNilpotent.exp a.coord * IsNilpotent.exp b.coord *
      IsNilpotent.exp (-a.coord) * IsNilpotent.exp (-b.coord) := by
    change (NilpotentBCHGroup.expHom c).val = _
    simp only [c, map_mul, Units.val_mul, NilpotentBCHGroup.expHom_val,
      NilpotentBCHGroup.coord_inv]
  change IsNilpotent.exp c.coord - 1 ∈ F.layer (i + j)
  rw [he]
  exact F.exp_commutator_sub_one_mem ha hb
    (F.positive_nilpotent _ a.mem_coord) (F.positive_nilpotent _ b.mem_coord)

theorem subgroup_one : F.subgroup 1 = ⊤ := by
  apply top_unique
  intro a _
  exact a.mem_coord

theorem subgroup_terminal : F.subgroup (s + 1) = ⊥ := by
  apply bot_unique
  intro a ha
  rw [Subgroup.mem_bot]
  apply NilpotentBCHGroup.ext
  change a.coord = 0
  change a.coord ∈ F.layer (s + 1) at ha
  simpa only [F.terminal, Submodule.mem_bot] using ha

theorem descendingCentralSeries :
    Subgroup.IsDescendingCentralSeries (fun n => F.subgroup (n + 1)) := by
  refine ⟨F.subgroup_one, ?_⟩
  intro a n ha b
  change (a * b * a⁻¹ * b⁻¹).coord ∈ F.layer (n + 1 + 1)
  exact F.commutator_mem ha b.mem_coord

theorem lowerCentralSeries_eq_bot :
    (⊤ : Subgroup F.Group).lowerCentralSeries s = ⊥ := by
  apply bot_unique
  exact (Subgroup.descending_central_series_ge_lower _ F.descendingCentralSeries s).trans
    F.subgroup_terminal.le

theorem isNilpotentGroup : _root_.Group.IsNilpotent F.Group :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, F.lowerCentralSeries_eq_bot⟩

theorem nilpotencyClass_le : _root_.Group.nilpotencyClass F.Group ≤ s := by
  have := F.isNilpotentGroup
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp F.lowerCentralSeries_eq_bot

end NilpotentAlgebraFiltration
end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

theorem seriesMap_commute (L R : A →ₐ[ℚ] B) (hcomm : ∀ a b, Commute (L a) (R b))
    (f g : PowerSeries A) : Commute (PowerSeries.mapAlgHom L f) (PowerSeries.mapAlgHom R g) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  conv_rhs => rw [← Finset.HasAntidiagonal.map_swap_antidiagonal]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro ij _
  exact (hcomm _ _).eq

theorem truncatedSeriesMap_commute (s : ℕ) (L R : A →ₐ[ℚ] B)
    (hcomm : ∀ a b, Commute (L a) (R b)) (p q : TruncatedSeries A s) :
    Commute (truncatedSeriesMap s L p) (truncatedSeriesMap s R q) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  exact (seriesMap_commute L R hcomm f g).map (truncatedSeriesMk s)

variable {X : Type*}

def TruncatedPrimitive {s : ℕ} (p : TruncatedSeries (FreeAlgebra ℚ X) s) : Prop :=
  truncatedSeriesMap s freeCoproduct p =
    truncatedSeriesMap s Algebra.TensorProduct.includeLeft p +
      truncatedSeriesMap s Algebra.TensorProduct.includeRight p

theorem TruncatedPrimitive.coeff {s : ℕ} {p : TruncatedSeries (FreeAlgebra ℚ X) s}
    (hp : TruncatedPrimitive p) (n : ℕ) (hn : n ≤ s) :
    FreePrimitive (truncatedSeriesCoeff s n hn p) := by
  have h := congrArg (truncatedSeriesCoeff s n hn) hp
  simpa only [FreePrimitive, truncatedSeriesCoeff_map, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] using h

theorem truncatedPrimitive_iff_coeff {s : ℕ} (p : TruncatedSeries (FreeAlgebra ℚ X) s) :
    TruncatedPrimitive p ↔ ∀ n (hn : n ≤ s), FreePrimitive (truncatedSeriesCoeff s n hn p) := by
  refine ⟨fun hp n hn => hp.coeff n hn, fun h => ?_⟩
  apply truncatedSeries_ext
  intro n hn
  simpa only [FreePrimitive, truncatedSeriesCoeff_map, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] using h n hn

theorem TruncatedPrimitive.bch {s : ℕ} {p q : TruncatedSeries (FreeAlgebra ℚ X) s}
    (hp : TruncatedPrimitive p) (hq : TruncatedPrimitive q)
    (hp0 : p ∈ truncatedSeriesPositive s) (hq0 : q ∈ truncatedSeriesPositive s) :
    TruncatedPrimitive (nilpotentBCH p q) := by
  let I := truncatedSeriesPositive (A := FreeAlgebra ℚ X) s
  let J := truncatedSeriesPositive (A := FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s
  let D : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s freeCoproduct
  let L : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s Algebra.TensorProduct.includeLeft
  let R : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s Algebra.TensorProduct.includeRight
  have hI : ∀ a ∈ I, IsNilpotent a := fun _ ha => truncatedSeriesPositive_nilpotent ha
  have hJ : ∀ a ∈ J, IsNilpotent a := fun _ ha => truncatedSeriesPositive_nilpotent ha
  change D (nilpotentBCH p q) = L (nilpotentBCH p q) + R (nilpotentBCH p q)
  calc
    D (nilpotentBCH p q) = nilpotentBCH (D p) (D q) :=
      map_nilpotentBCH (A := TruncatedSeries (FreeAlgebra ℚ X) s)
        (B := TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s)
        I hI D (a := p) (b := q) hp0 hq0
    _ = nilpotentBCH (L p + R p) (L q + R q) := congrArg₂ nilpotentBCH hp hq
    _ = L (nilpotentBCH p q) + R (nilpotentBCH p q) := ?_
  apply nilpotentBCH_commuting_maps (A := TruncatedSeries (FreeAlgebra ℚ X) s)
    (B := TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s) I hI J hJ L R
    (fun _ ha => truncatedSeriesMap_positive s _ ha)
    (fun _ ha => truncatedSeriesMap_positive s _ ha) _ hp0 hq0
  intro a b
  apply truncatedSeriesMap_commute
  intro u v
  change (u ⊗ₜ[ℚ] 1) * (1 ⊗ₜ[ℚ] v) = (1 ⊗ₜ[ℚ] v) * (u ⊗ₜ[ℚ] 1)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}
attribute [local instance] LieRing.ofAssociativeRing

noncomputable def scaledFreeGenerator (s : ℕ) (x : X) : TruncatedSeries (FreeAlgebra ℚ X) s :=
  truncatedSeriesMk s (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x))

theorem scaledFreeGenerator_positive (s : ℕ) (x : X) :
    scaledFreeGenerator s x ∈ truncatedSeriesPositive s := by
  rw [mem_truncatedSeriesPositive]
  change PowerSeries.constantCoeff (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x)) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
  rfl

theorem scaledFreeGenerator_primitive (s : ℕ) (x : X) :
    TruncatedPrimitive (scaledFreeGenerator s x) := by
  apply (truncatedPrimitive_iff_coeff _).mpr
  intro n hn
  change FreePrimitive (PowerSeries.coeff n (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x)))
  rw [PowerSeries.coeff_monomial]
  split_ifs
  · exact freePrimitive_generator x
  · simp [FreePrimitive]

theorem scaled_bchPolynomial (s : ℕ) :
    truncatedSeriesMk s (freeScaleSeries (bchPolynomial (s + 1))) =
      nilpotentBCH (scaledFreeGenerator s (0 : Fin 2)) (scaledFreeGenerator s (1 : Fin 2)) := by
  have h := bchPolynomialEval_eq (A := TruncatedSeries (FreeAlgebra ℚ (Fin 2)) s)
    (truncatedSeriesPositive s) (k := s + 1)
    (fun _ ha => truncatedSeriesPositive_pow ha)
    (a := scaledFreeGenerator s (0 : Fin 2)) (b := scaledFreeGenerator s (1 : Fin 2))
    (scaledFreeGenerator_positive s (0 : Fin 2)) (scaledFreeGenerator_positive s (1 : Fin 2))
  rw [bchPolynomialEval_formula] at h
  simpa only [bchPolynomial, map_finiteLog, map_sub, map_mul, map_one, map_finiteExp,
    freeScaleSeries_generator, scaledFreeGenerator] using h

theorem bchHomogeneousPart_primitive (s n : ℕ) (hn : n ≤ s) :
    FreePrimitive (freeHomogeneousPart n (bchPolynomial (s + 1))) := by
  have h := (scaledFreeGenerator_primitive s (0 : Fin 2)).bch
    (scaledFreeGenerator_primitive s (1 : Fin 2))
    (scaledFreeGenerator_positive s (0 : Fin 2)) (scaledFreeGenerator_positive s (1 : Fin 2))
  rw [← scaled_bchPolynomial] at h
  exact h.coeff n hn

theorem bchHomogeneousPart_mem (s n : ℕ) (hn : n ≤ s) :
    freeHomogeneousPart n (bchPolynomial (s + 1)) ∈ freeAssociativeLieSubalgebra :=
  (bchHomogeneousPart_primitive s n hn).mem

theorem bchTruncation_mem (s : ℕ) :
    freeTruncation s (bchPolynomial (s + 1)) ∈ freeAssociativeLieSubalgebra := by
  rw [freeTruncation_apply]
  apply freeAssociativeLieSubalgebra.sum_mem
  intro n hn
  exact bchHomogeneousPart_mem s n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

noncomputable def bchLiePolynomial (s : ℕ) : FreeLieAlgebra ℚ (Fin 2) :=
  Classical.choose (bchTruncation_mem s)

theorem bchLiePolynomial_expansion (s : ℕ) :
    freeLieAssociativeExpansion (bchLiePolynomial s) = freeTruncation s (bchPolynomial (s + 1)) :=
  Classical.choose_spec (bchTruncation_mem s)

theorem bchLiePolynomial_unique (s : ℕ) {p : FreeLieAlgebra ℚ (Fin 2)}
    (hp : freeLieAssociativeExpansion p = freeTruncation s (bchPolynomial (s + 1))) :
    p = bchLiePolynomial s :=
  freeLieAssociativeExpansion_injective (hp.trans (bchLiePolynomial_expansion s).symm)

noncomputable def lieBCH {L : Type*} [LieRing L] [LieAlgebra ℚ L] (s : ℕ) (a b : L) : L :=
  FreeLieAlgebra.lift ℚ ![a, b] (bchLiePolynomial s)

end Erdos3

end

section

namespace Erdos3

noncomputable def bchWordCoefficients (s : ℕ) : FreeSemigroup (Fin 2) →₀ ℚ :=
  (freeLieWordExpansion (bchLiePolynomial s)).coeff

noncomputable def bchBracketSupport (s : ℕ) : Finset (FreeSemigroup (Fin 2)) :=
  (bchWordCoefficients s).support

noncomputable def bchBracketCoefficient (s : ℕ) (w : FreeSemigroup (Fin 2)) : ℚ :=
  bchWordCoefficients s w / w.length

theorem bchWordExpansion_truncation (s : ℕ) :
    wordTruncation s (freeLieWordExpansion (bchLiePolynomial s)) =
      freeLieWordExpansion (bchLiePolynomial s) := by
  apply wordPolynomialEmbedding_injective
  rw [wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_freeLieExpansion,
    bchLiePolynomial_expansion, freeTruncation_idempotent]

theorem bchBracketSupport_length (s : ℕ) {w : FreeSemigroup (Fin 2)}
    (hw : w ∈ bchBracketSupport s) : w.length ≤ s := by
  have h := congrArg (fun p : WordPolynomial (Fin 2) => p.coeff w) (bchWordExpansion_truncation s)
  rw [wordTruncation_coeff] at h
  by_contra hgt
  rw [ite_eq_right hgt] at h
  exact (Finsupp.mem_support_iff.mp hw) h.symm

theorem lieBCH_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (a b : L) :
    lieBCH s a b = ∑ w ∈ bchBracketSupport s, bchBracketCoefficient s w • dynkinWord ![a, b] w := by
  rw [lieBCH, ← dynkinProjection_lift]
  change (bchWordCoefficients s).sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord ![a, b] w)) = _
  simp only [Finsupp.sum, bchBracketSupport, bchBracketCoefficient, smul_smul, div_eq_mul_inv]

noncomputable def bchCoefficientHeight (s : ℕ) : ℕ :=
  1 + (bchBracketSupport s).sup (fun w =>
    max (bchBracketCoefficient s w).num.natAbs (bchBracketCoefficient s w).den)

theorem bchCoefficientHeight_pos (s : ℕ) : 0 < bchCoefficientHeight s := by
  unfold bchCoefficientHeight
  omega

theorem bchBracketCoefficient_height (s : ℕ) {w : FreeSemigroup (Fin 2)}
    (hw : w ∈ bchBracketSupport s) : RationalHeightLE (bchBracketCoefficient s w) (bchCoefficientHeight s) := by
  have h := Finset.le_sup (f := fun w =>
    max (bchBracketCoefficient s w).num.natAbs (bchBracketCoefficient s w).den) hw
  constructor
  · exact (le_max_left _ _).trans (h.trans (Nat.le_add_left _ 1))
  · exact (le_max_right _ _).trans (h.trans (Nat.le_add_left _ 1))

theorem exists_bch_integer_coefficients (s : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ bchCoefficientHeight s ^ (bchBracketSupport s).card ∧
      ∃ c : (w : FreeSemigroup (Fin 2)) → w ∈ bchBracketSupport s → ℤ,
        (∀ w hw, (c w hw : ℚ) = (D : ℚ) * bchBracketCoefficient s w) ∧
        ∀ w hw, (c w hw).natAbs ≤ bchCoefficientHeight s ^ (bchBracketSupport s).card := by
  classical
  let q : bchBracketSupport s → ℚ := fun w => bchBracketCoefficient s w
  have hq : ∀ w, RationalHeightLE (q w) (bchCoefficientHeight s) :=
    fun w => bchBracketCoefficient_height s w.property
  obtain ⟨D, hD, hDb, c, hc, hcb⟩ := exists_bounded_integer_array q hq
  refine ⟨D, hD, ?_, (fun w hw => c ⟨w, hw⟩), ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hDb
  · intro w hw
    exact hc ⟨w, hw⟩
  · intro w hw
    simpa only [Fintype.card_coe] using hcb ⟨w, hw⟩

end Erdos3

end

section

namespace Erdos3
variable {X A : Type*} [Ring A] [Algebra ℚ A]
attribute [local instance] LieRing.ofAssociativeRing

namespace NilpotentAlgebraFiltration
variable {s : ℕ} (F : NilpotentAlgebraFiltration A s) (f : X → A)

theorem eval_freeWord_mem (hf : ∀ x, f x ∈ F.layer 1) (w : FreeMonoid X) :
    FreeAlgebra.lift ℚ f (freeWord w) ∈ F.layer w.length := by
  induction w using freeMonoid_induction_right with
  | h1 => simp [F.zero_eq_top, FreeMonoid.length]
  | hstep w x hw =>
    rw [map_mul, map_mul, freeWord_of, FreeAlgebra.lift_ι_apply,
      FreeMonoid.length_mul, FreeMonoid.length_of]
    exact F.mul_mem hw (hf x)

theorem eval_freeWord_eq_zero (hf : ∀ x, f x ∈ F.layer 1) (w : FreeMonoid X)
    (hw : s < w.length) : FreeAlgebra.lift ℚ f (freeWord w) = 0 := by
  have h := F.antitone (Nat.succ_le_of_lt hw) (F.eval_freeWord_mem f hf w)
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem eval_freeTruncation (hf : ∀ x, f x ∈ F.layer 1) (p : FreeAlgebra ℚ X) :
    FreeAlgebra.lift ℚ f (freeTruncation s p) = FreeAlgebra.lift ℚ f p := by
  apply freeAlgebra_linear_induction (fun p =>
    FreeAlgebra.lift ℚ f (freeTruncation s p) = FreeAlgebra.lift ℚ f p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    rw [freeTruncation_word]
    split_ifs with hw
    · rfl
    · rw [map_zero, F.eval_freeWord_eq_zero f hf w (Nat.lt_of_not_ge hw)]

end NilpotentAlgebraFiltration

theorem freeLieAssociativeExpansion_eval (f : X → A) (p : FreeLieAlgebra ℚ X) :
    FreeAlgebra.lift ℚ f (freeLieAssociativeExpansion p) = FreeLieAlgebra.lift ℚ f p := by
  have h : (FreeAlgebra.lift ℚ f).toLieHom.comp freeLieAssociativeExpansion = FreeLieAlgebra.lift ℚ f := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp [freeLieAssociativeExpansion]
  exact DFunLike.congr_fun h p

theorem NilpotentAlgebraFiltration.lieBCH_eq {s : ℕ} (F : NilpotentAlgebraFiltration A s)
    {a b : A} (ha : a ∈ F.layer 1) (hb : b ∈ F.layer 1) : lieBCH s a b = nilpotentBCH a b := by
  rw [lieBCH, ← freeLieAssociativeExpansion_eval, bchLiePolynomial_expansion,
    F.eval_freeTruncation ![a, b] (by intro x; fin_cases x <;> assumption)]
  exact F.bchPolynomial_formula ha hb

end Erdos3

end

section

namespace Erdos3

open Module

section General

variable {X Y L : Type*} [TopologicalSpace Y] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L]

omit [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L] in
theorem continuous_rightBracketList
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆))
    (f : X → Y → L) (hf : ∀ x, Continuous (f x)) (xs : List X)
    (a : Y → L) (ha : Continuous a) :
    Continuous (fun y => rightBracketList (fun x => f x y) xs (a y)) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (fun y => ⁅a y, f x y⁆) (hlie.comp (ha.prodMk (hf x)))

omit [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L] in
theorem continuous_dynkinWord
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆))
    (f : X → Y → L) (hf : ∀ x, Continuous (f x)) (w : FreeSemigroup X) :
    Continuous (fun y => dynkinWord (fun x => f x y) w) :=
  continuous_rightBracketList hlie f hf w.tail (f w.head) (hf w.head)

theorem continuous_lieBCH
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆)) (s : ℕ) :
    Continuous (fun z : L × L => lieBCH s z.1 z.2) := by
  simp only [lieBCH_bracket_formula]
  apply continuous_finsetSum
  intro w _
  apply Continuous.const_smul
  exact continuous_dynkinWord hlie (fun i (z : L × L) => ![z.1, z.2] i)
    (by intro i; fin_cases i; exact continuous_fst; exact continuous_snd) w

end General

section Real

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem continuous_lie_of_real_basis (e : Basis ι ℝ L) :
    Continuous (fun z : L × L => ⁅z.1, z.2⁆) := by
  classical
  have hcoord (i : ι) : Continuous (fun x : L => e.repr x i) :=
    (continuous_apply i).comp e.equivFunL.continuous
  have hformula (a b : L) : ⁅a, b⁆ =
      ∑ i, ∑ j, e.repr a i • e.repr b j • ⁅e i, e j⁆ := by
    conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  have heq : (fun z : L × L => ⁅z.1, z.2⁆) =
      (fun z => ∑ i, ∑ j, e.repr z.1 i • e.repr z.2 j • ⁅e i, e j⁆) :=
    funext (fun z => hformula z.1 z.2)
  rw [heq]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((hcoord i).comp continuous_fst).smul
    (((hcoord j).comp continuous_snd).smul continuous_const)

theorem continuous_lie_finiteDimensional [FiniteDimensional ℝ L] :
    Continuous (fun z : L × L => ⁅z.1, z.2⁆) :=
  continuous_lie_of_real_basis (Module.finBasis ℝ L)

end Real

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BooleanCubeCoordinateFrame
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

variable {α K R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

noncomputable def affineSite (root : K → R) (difference : α → K → R)
    (s : Finset α) : Option K → R
  | none => 1
  | some k => root k + ∑ i ∈ s, difference i k

noncomputable def frameCoordinate (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R) : Variable α K → MvPolynomial (Option K) R
  | none => X none
  | some (.inl i) => q i
  | some (.inr k) => X (some k) - C (root k) * X none - ∑ i, C (difference i k) * q i

noncomputable def liftCoordinate (root : K → R) (difference : α → K → R) :
    Option K → MvPolynomial (Variable α K) R
  | none => X none
  | some k => C (root k) * X none + ∑ i, C (difference i k) * X (some (.inl i)) + X (some (.inr k))

noncomputable def frameProjection (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R) :
    MvPolynomial (Variable α K) R →ₐ[R] MvPolynomial (Option K) R :=
  aeval (frameCoordinate root difference q)

noncomputable def frameLift (root : K → R) (difference : α → K → R) :
    MvPolynomial (Option K) R →ₐ[R] MvPolynomial (Variable α K) R :=
  aeval (liftCoordinate root difference)

omit [DecidableEq α] in
theorem frameProjection_lift (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R) (P : MvPolynomial (Option K) R) :
    frameProjection root difference q (frameLift root difference P) = P := by
  have he : (frameProjection root difference q).comp (frameLift root difference) = AlgHom.id R _ := by
    apply algHom_ext
    intro v
    cases v with
    | none => simp [frameProjection, frameLift, liftCoordinate, frameCoordinate]
    | some k =>
      simp only [AlgHom.comp_apply, frameLift, aeval_X, liftCoordinate, frameProjection,
        map_add, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, frameCoordinate, AlgHom.id_apply]
      ring
  exact AlgHom.congr_fun he P

omit [DecidableEq α] in
theorem liftCoordinate_homogeneous (root : K → R) (difference : α → K → R) (v : Option K) :
    (liftCoordinate root difference v).IsHomogeneous 1 := by
  cases v with
  | none => exact isHomogeneous_X R _
  | some k =>
    have hs : (∑ i, C (difference i k) * X (some (.inl i)) :
        MvPolynomial (Variable α K) R).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X R _).C_mul (difference i k))
    exact (((isHomogeneous_X R _).C_mul (root k)).add hs).add (isHomogeneous_X R _)

omit [DecidableEq α] in
theorem frameLift_homogeneous (root : K → R) (difference : α → K → R)
    {P : MvPolynomial (Option K) R} {h : ℕ} (hP : P.IsHomogeneous h) :
    (frameLift root difference P).IsHomogeneous h := by
  simpa only [frameLift, Nat.one_mul] using
    hP.aeval (liftCoordinate root difference) (liftCoordinate_homogeneous root difference)

omit [DecidableEq α] in
theorem frameCoordinate_homogeneous (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R) (hq : ∀ i, (q i).IsHomogeneous 1) (v : Variable α K) :
    (frameCoordinate root difference q v).IsHomogeneous 1 := by
  cases v with
  | none => exact isHomogeneous_X R _
  | some v =>
    cases v with
    | inl i => exact hq i
    | inr k =>
      apply ((isHomogeneous_X R _).sub ((isHomogeneous_X R _).C_mul (root k))).sub
      exact IsHomogeneous.sum _ _ _ (fun i _ => (hq i).C_mul (difference i k))

theorem frameCoordinate_eval (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R)
    (hq : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    (s : Finset α) (v : Variable α K) :
    eval (affineSite root difference s) (frameCoordinate root difference q v) = site s v := by
  cases v with
  | none => simp [frameCoordinate, affineSite, site]
  | some v =>
    cases v with
    | inl i => exact hq i s
    | inr k =>
      simp only [frameCoordinate, map_sub, map_mul, map_sum, eval_X, eval_C, affineSite,
        hq, mul_one, mul_ite, mul_zero, site]
      simp

theorem frameProjection_eval (root : K → R) (difference : α → K → R)
    (q : α → MvPolynomial (Option K) R)
    (hq : ∀ i s, eval (affineSite root difference s) (q i) = if i ∈ s then 1 else 0)
    (s : Finset α) (P : MvPolynomial (Variable α K) R) :
    eval (affineSite root difference s) (frameProjection root difference q P) = eval (site s) P := by
  have he : (aeval (affineSite root difference s)).comp (frameProjection root difference q) =
      aeval (site (β := K) s) := by
    apply algHom_ext
    intro v
    simpa only [AlgHom.comp_apply, frameProjection, aeval_X, aeval_eq_eval] using
      frameCoordinate_eval root difference q hq s v
  exact AlgHom.congr_fun he P

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ConjugationGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem conjugation_grid_allowance_le_exp (K s l D q : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hD : (D : ℝ) ≤ Real.exp ((p + K) ^ K))
    (hq : (q : ℝ) ≤ Real.exp p) :
    ((l * D * q ^ s : ℕ) : ℝ) ≤
      Real.exp ((p + (K + s + 5)) ^ (K + s + 5)) := by
  let J := K + s + 5
  let t := p + J
  have ht : 2 ≤ t := by
    dsimp [t, J]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) s]
  have hp_le : p ≤ t := by dsimp [t]; have := Nat.cast_nonneg (α := ℝ) J; linarith
  have hs_le : (s : ℝ) + 1 ≤ t := by dsimp [t, J]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hbig : (p + K) ^ K ≤ t ^ (J - 1) := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ p + K) (show p + K ≤ t by
      dsimp [t, J]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]) K).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [J]; omega)
  have hsmall : ((s : ℝ) + 1) * p ≤ t ^ (J - 1) := by
    apply (show ((s : ℝ) + 1) * p ≤ t ^ 2 by
      simpa only [pow_two] using mul_le_mul hs_le hp_le hp (by linarith : 0 ≤ t)).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [J]; omega)
  have hqpow : (q : ℝ) ^ s ≤ Real.exp ((s : ℝ) * p) := by
    simpa only [← Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg q) hq s
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp ((p + K) ^ K) * Real.exp ((s : ℝ) * p) :=
      mul_le_mul (mul_le_mul hl hD (by positivity) (by positivity)) hqpow (by positivity) (by positivity)
    _ = Real.exp ((p + K) ^ K + ((s : ℝ) + 1) * p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t ^ J) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 2 * t ^ (J - 1) := by linarith
        _ ≤ t * t ^ (J - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by dsimp [J]; omega)]
    _ = _ := by simp [t, J]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.IndependentProductTransport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem pmf_map_injective_at {X Y : Type*} (p : PMF X) (f : X → Y)
    (hf : Function.Injective f) (x : X) : p.map f (f x) = p x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    have hne : f x ≠ f y := fun h => hy (hf h).symm
    simp only [hne, ite_false]

theorem pmf_map_zero_off_range {X Y : Type*} (p : PMF X) (f : X → Y) (y : Y)
    (hy : y ∉ Set.range f) : p.map f y = 0 := by
  classical
  have hne (x) : y ≠ f x := fun h => hy ⟨x, h.symm⟩
  simp only [PMF.map_apply, hne, ite_false, tsum_zero]

theorem pmf_map_injective_expectation {X Y : Type*} (p : PMF X) (f : X → Y)
    (hf : Function.Injective f) (φ : Y → ℂ) :
    (∑' y, ((p.map f y).toReal : ℂ) * φ y) =
      ∑' x, ((p x).toReal : ℂ) * φ (f x) := by
  have hs : Function.support (fun y => ((p.map f y).toReal : ℂ) * φ y) ⊆ Set.range f := by
    intro y hy
    by_contra hn
    have hz := pmf_map_zero_off_range p f y hn
    exact hy (by simp only [hz, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul])
  have he := hf.tsum_eq hs
  simpa only [pmf_map_injective_at p f hf] using he.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem independentProductPMF_map {D X Y : Type*} [Fintype D]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : D → PMF X) (f : D → X → Y) :
    (independentProductPMF p).map (fun x i => f i (x i)) =
      independentProductPMF (fun i => (p i).map (f i)) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (fun (x : D → X) i => f i (x i)) _ (measurable_of_countable _)]
  simp only [independentProductPMF, Measure.toPMF_toMeasure]
  rw [Measure.pi_map_pi (fun i => (measurable_of_countable (f i)).aemeasurable)]
  congr 1
  funext i
  exact PMF.toMeasure_map (f i) (p i) (measurable_of_countable _)

def independentArrayRows {J I X : Type*} (z : J × I → X) : I → J → X :=
  fun i j => z (j, i)

theorem independentArrayRows_injective {J I X : Type*} :
    Function.Injective (independentArrayRows (J := J) (I := I) (X := X)) := by
  intro x y h
  funext ji
  exact congrFun (congrFun h ji.2) ji.1

theorem independentProductPMF_rows {J I X : Type*} [Fintype J] [Fintype I]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : J × I → PMF X) :
    (independentProductPMF p).map independentArrayRows =
      independentProductPMF (fun i => independentProductPMF (fun j => p (j, i))) := by
  ext y
  let z : J × I → X := fun ji => y ji.2 ji.1
  change (independentProductPMF p).map independentArrayRows (independentArrayRows z) = _
  rw [pmf_map_injective_at _ _ independentArrayRows_injective]
  simp only [independentProductPMF_apply, Fintype.prod_prod_type, z]
  exact Finset.prod_comm

theorem independentProductPMF_reindex {D E X : Type*} [Fintype D] [Fintype E]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : D ≃ E) (p : E → PMF X) :
    (independentProductPMF p).map (fun x d => x (e d)) =
      independentProductPMF (fun d => p (e d)) := by
  have hinj : Function.Injective (fun (x : E → X) d => x (e d)) := by
    intro x y h
    funext a
    simpa using congrFun h (e.symm a)
  ext y
  let z : E → X := fun a => y (e.symm a)
  have hz : (fun d => z (e d)) = y := by funext d; simp [z]
  rw [← hz, pmf_map_injective_at _ _ hinj]
  simp only [independentProductPMF_apply]
  exact (e.prod_comp (fun a => p a (z a))).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AnnihilatingCoordinateResidue
noncomputable section
namespace OAI

section

namespace Erdos3

theorem update_integerVector_sub {I : Type*} [DecidableEq I]
    (v : I → ℤ) (i : I) (x y : ℤ) :
    Function.update v i x - Function.update v i y = (x - y) • (Pi.single i 1 : I → ℤ) := by
  ext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

theorem annihilating_coordinate_difference_dvd {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (v : I → ℤ) (i : I) {x y : ℤ}
    (hxy : χ (Function.update v i x) = χ (Function.update v i y)) :
    (orderOf (latticeCharacterCoordinates χ i) : ℤ) ∣ x - y := by
  have hn : χ (Function.update v i y) ≠ 0 := (χ.val_isUnit _).ne_zero
  have hd : χ (Function.update v i x - Function.update v i y) = 1 := by
    rw [χ.map_sub_eq_div, hxy, div_self hn]
  rw [update_integerVector_sub, χ.map_zsmul_eq_zpow] at hd
  change latticeCharacterCoordinates χ i ^ (x - y) = 1 at hd
  let u := (χ.val_isUnit (Pi.single i 1)).unit
  have hu : (u : ℂ) = latticeCharacterCoordinates χ i := (χ.val_isUnit _).unit_spec
  have hpow : u ^ (x - y) = 1 := by
    apply Units.ext
    simpa only [Units.val_zpow_eq_zpow_val, hu, Units.val_one] using hd
  have hdiv := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  rwa [← orderOf_units, hu] at hdiv

theorem annihilating_coordinate_residue {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (v : I → ℤ) (i : I) :
    ∃ r : ℤ, ∀ x, χ (Function.update v i x) = 1 →
      x ≡ r [ZMOD (orderOf (latticeCharacterCoordinates χ i) : ℤ)] := by
  by_cases hex : ∃ r, χ (Function.update v i r) = 1
  · obtain ⟨r, hr⟩ := hex
    refine ⟨r, fun x hx => ?_⟩
    have hdiv := annihilating_coordinate_difference_dvd χ v i (hx.trans hr.symm)
    exact (show r ≡ x [ZMOD (orderOf (latticeCharacterCoordinates χ i) : ℤ)] from
      Int.modEq_iff_dvd.mpr hdiv).symm
  · exact ⟨0, fun x hx => False.elim (hex ⟨x, hx⟩)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TruncatedSeriesFiltration
noncomputable section
namespace OAI

section

namespace Erdos3
variable {A : Type*} [Ring A] [Algebra ℚ A]

noncomputable def truncatedSeriesLayer (s i : ℕ) : Submodule ℚ (TruncatedSeries A s) where
  carrier := {p | ∀ n (hn : n ≤ s), n < i → truncatedSeriesCoeff s n hn p = 0}
  zero_mem' n hn _ := map_zero _
  add_mem' hp hq n hn hi := by rw [map_add, hp n hn hi, hq n hn hi, zero_add]
  smul_mem' r p hp n hn hi := by rw [map_smul, hp n hn hi, smul_zero]

theorem truncatedSeriesLayer_mul {s i j : ℕ} {p q : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesLayer s i) (hq : q ∈ truncatedSeriesLayer s j) :
    p * q ∈ truncatedSeriesLayer s (i + j) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  intro n hn hij
  change PowerSeries.coeff n (f * g) = 0
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : ab.1 < i
  · change ∀ n (hn : n ≤ s), n < i → PowerSeries.coeff n f = 0 at hp
    rw [hp ab.1 (by omega) ha, zero_mul]
  · change ∀ n (hn : n ≤ s), n < j → PowerSeries.coeff n g = 0 at hq
    rw [hq ab.2 (by omega) (by omega), mul_zero]

noncomputable def truncatedSeriesFiltration (s : ℕ) : NilpotentAlgebraFiltration (TruncatedSeries A s) s where
  layer := truncatedSeriesLayer s
  antitone _ _ hij _ hp n hn hi := hp n hn (lt_of_lt_of_le hi hij)
  zero_eq_top := by ext p; simp [truncatedSeriesLayer]
  mul_mem := truncatedSeriesLayer_mul
  terminal := by
    apply le_antisymm
    · intro p hp
      rw [Submodule.mem_bot]
      apply truncatedSeries_ext
      intro n hn
      rw [map_zero]
      exact hp n hn (Nat.lt_succ_of_le hn)
    · exact bot_le

theorem truncatedSeriesLayer_one {s : ℕ} {p : TruncatedSeries A s} :
    p ∈ truncatedSeriesLayer s 1 ↔ p ∈ truncatedSeriesPositive s := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  constructor
  · intro h
    change PowerSeries.constantCoeff f = 0
    simpa only [truncatedSeriesCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le s) (by decide)
  · intro h n hn hi
    have hn0 : n = 0 := Nat.lt_one_iff.mp hi
    subst n
    change PowerSeries.coeff 0 f = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {ι L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def squarefreeCoefficients : VectorPolynomial ι ℚ L →ₗ[ℚ] (SquarefreeIndex ι → L) where
  toFun p a := coefficients p a.val
  map_add' p q := by ext a; simp only [map_add, Finsupp.add_apply, Pi.add_apply]
  map_smul' r p := by ext a; simp only [map_smul, Finsupp.smul_apply, Pi.smul_apply, RingHom.id_apply]

@[simp] theorem squarefreeCoefficients_apply (p : VectorPolynomial ι ℚ L) (a : SquarefreeIndex ι) :
    squarefreeCoefficients p a = coefficients p a.val := rfl

theorem squarefreeCoefficients_monomial_self (a : SquarefreeIndex ι) (v : L) :
    squarefreeCoefficients (monomial a.val v) a = v := by
  classical
  simp only [squarefreeCoefficients_apply, coefficients_monomial, Finsupp.single_eq_same]

theorem squarefreeCoefficients_monomial_ne (a b : SquarefreeIndex ι) (h : a ≠ b) (v : L) :
    squarefreeCoefficients (monomial a.val v) b = 0 := by
  classical
  simp only [squarefreeCoefficients_apply, coefficients_monomial]
  exact Finsupp.single_eq_of_ne (fun he => h (Subtype.ext he.symm))

theorem squarefreeCoefficients_surjective [Fintype ι] :
    Function.Surjective (squarefreeCoefficients (ι := ι) (L := L)) := by
  classical
  intro f
  refine ⟨∑ a : SquarefreeIndex ι, monomial a.val (f a), ?_⟩
  ext b
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact squarefreeCoefficients_monomial_self b (f b)
  · intro a _ h
    exact squarefreeCoefficients_monomial_ne a b h (f a)
  · simp

theorem monomial_mem_squarefreeKernel (a : ι →₀ ℕ) (ha : ¬SquarefreeExponent a) (v : L) :
    monomial a v ∈ LinearMap.ker (squarefreeCoefficients (ι := ι) (L := L)) := by
  classical
  change squarefreeCoefficients (monomial a v) = 0
  ext b
  simp only [squarefreeCoefficients_apply, coefficients_monomial, Pi.zero_apply]
  apply Finsupp.single_eq_of_ne
  intro he
  exact ha (he.symm ▸ b.property)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ElementaryCharacterTail
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_positiveOrders_eq_Ioc (f : ℕ → ℝ) (B R : ℕ) :
    (∑ a : Fin R, if B < a.val + 1 then f (a.val + 1) else 0) =
      ∑ a ∈ Finset.Ioc B R, f a := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases hBR : B ≤ R
    · rw [Finset.sum_Ioc_succ_top hBR]
      simp only [show B < R + 1 by omega, ite_true]
    · have hRB : R + 1 ≤ B := by omega
      simp [Finset.Ioc_eq_empty_of_le hRB, Finset.Ioc_eq_empty_of_le (by omega : R ≤ B),
        show ¬ B < R + 1 by omega]

theorem finite_positiveOrder_reciprocal_tail (B R : ℕ) (hB : 0 < B) :
    (∑ a : Fin R, if B < a.val + 1 then 1 / ((a.val + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
      1 / (B : ℝ) := by
  rw [sum_positiveOrders_eq_Ioc (fun a => 1 / (a : ℝ) ^ 2) B R]
  exact finite_reciprocal_square_tail (Finset.Ioc B R) hB
    (fun _ h => (Finset.mem_Ioc.mp h).1)

theorem character_root_power_cancel (a C : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    a ^ n * (C / a ^ (1 / (n : ℝ))) ^ (n * (n + 2)) =
      C ^ (n * (n + 2)) / a ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hroot : (a ^ (1 / (n : ℝ))) ^ n = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    rw [one_div_mul_cancel hn', Real.rpow_one]
  have hpow : (a ^ (1 / (n : ℝ))) ^ (n * (n + 2)) = a ^ (n + 2) := by
    rw [pow_mul, hroot]
  rw [div_pow, hpow, pow_add]
  field_simp

theorem finite_character_reciprocal_tail (B R n : ℕ) (hB : 0 < B) (hn : 0 < n)
    (C : ℝ) (hC : 0 ≤ C) :
    (∑ a : Fin R, if B < a.val + 1 then
      ((a.val + 1 : ℕ) : ℝ) ^ n *
        (C / ((a.val + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ (n * (n + 2)) else 0) ≤
      C ^ (n * (n + 2)) / (B : ℝ) := by
  have heq : (∑ a : Fin R, if B < a.val + 1 then
      ((a.val + 1 : ℕ) : ℝ) ^ n *
        (C / ((a.val + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ (n * (n + 2)) else 0) =
      C ^ (n * (n + 2)) *
        ∑ a : Fin R, if B < a.val + 1 then 1 / ((a.val + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : B < a.val + 1
    · simp only [h, ite_true]
      rw [character_root_power_cancel _ C (by positivity) n hn]
      ring
    · simp only [h, ite_false, mul_zero]
  rw [heq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (finite_positiveOrder_reciprocal_tail B R hB) (pow_nonneg hC _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnnihilatorIntervalBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem annihilatorInterval_card_le {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (v : I → ℤ) (i : I)
    (hi : 0 < orderOf (latticeCharacterCoordinates χ i)) (a b : ℤ) (hab : a ≤ b) :
    ((Finset.filter (fun x => χ (Function.update v i x) = 1) (Finset.Ico a b)).card : ℝ) ≤
      ((b - a : ℤ) : ℝ) / orderOf (latticeCharacterCoordinates χ i) + 1 := by
  classical
  obtain ⟨r, hr⟩ := annihilating_coordinate_residue χ v i
  have hsub : Finset.filter (fun x => χ (Function.update v i x) = 1) (Finset.Ico a b) ⊆
      Finset.filter (fun x => x ≡ r [ZMOD (orderOf (latticeCharacterCoordinates χ i) : ℤ)])
        (Finset.Ico a b) := by
    intro x hx
    obtain ⟨hxb, hχx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxb, hr x hχx⟩
  have hc : ((Finset.filter (fun x => χ (Function.update v i x) = 1) (Finset.Ico a b)).card : ℝ) ≤
      (Finset.filter (fun x => x ≡ r [ZMOD (orderOf (latticeCharacterCoordinates χ i) : ℤ)])
        (Finset.Ico a b)).card := by exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (by
    simpa only [Int.cast_natCast] using scalarResidue_card_real_le a b
      (orderOf (latticeCharacterCoordinates χ i) : ℤ) r hab (by exact_mod_cast hi))

theorem annihilatorInterval_probability_le {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (v : I → ℤ) (i : I)
    (hi : 0 < orderOf (latticeCharacterCoordinates χ i)) (a b : ℤ) (hab : a < b) :
    ((Finset.filter (fun x => χ (Function.update v i x) = 1) (Finset.Ico a b)).card : ℝ) /
        ((b - a : ℤ) : ℝ) ≤
      1 / (orderOf (latticeCharacterCoordinates χ i) : ℝ) + 1 / ((b - a : ℤ) : ℝ) := by
  have hlen : (0 : ℝ) < (b - a : ℤ) := by exact_mod_cast sub_pos.mpr hab
  have hd : (0 : ℝ) < orderOf (latticeCharacterCoordinates χ i) := by exact_mod_cast hi
  apply (div_le_div_of_nonneg_right (annihilatorInterval_card_le χ v i hi a b hab.le) hlen.le).trans_eq
  field_simp

theorem exists_annihilating_coordinate_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    ∃ i, ∀ (v : I → ℤ) (a b : ℤ), a < b →
      ((Finset.filter (fun x => χ (Function.update v i x) = 1) (Finset.Ico a b)).card : ℝ) /
          ((b - a : ℤ) : ℝ) ≤
        1 / (orderOf χ : ℝ) ^ (1 / (Fintype.card I : ℝ)) + 1 / ((b - a : ℤ) : ℝ) := by
  obtain ⟨i, hi, hroot⟩ := exists_coordinate_order_rpow_ge χ hχ
  refine ⟨i, fun v a b hab => ?_⟩
  apply (annihilatorInterval_probability_le χ v i hi a b hab).trans
  exact add_le_add
    (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hχ) _) hroot) le_rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteCoordinateSlice
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_le_of_coordinate_slices {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X] (i : I) (f : (I → X) → ℝ) (C : ℝ)
    (hslice : ∀ x : I → X, (𝔼 a : X, f (Function.update x i a)) ≤ C) :
    (𝔼 x : I → X, f x) ≤ C := by
  classical
  let e := Equiv.funSplitAt i X
  have he := Fintype.expect_equiv e f (fun p => f (e.symm p)) (fun x => by simp)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  let x : I → X := e.symm (Classical.choice inferInstance, r)
  have hupdate (a : X) : e.symm (a, r) = Function.update x i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, x, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  simpa only [hupdate] using hslice x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.IntegerBoxCharacterBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem integerInterval_indicator_expect (a b : ℤ) (hab : a ≤ b) (E : ℤ → Prop)
    [DecidablePred E] :
    (𝔼 x : Finset.Ico a b, if E x then (1 : ℝ) else 0) =
      ((Finset.filter E (Finset.Ico a b)).card : ℝ) / ((b - a : ℤ) : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card,
    Finset.sum_coe_sort (Finset.Ico a b) (fun x : ℤ => if E x then (1 : ℝ) else 0),
    Fintype.card_coe]
  have hcard : ((Finset.Ico a b).card : ℝ) = ((b - a : ℤ) : ℝ) := by
    exact_mod_cast Int.card_Ico_of_le a b hab
  rw [hcard]
  congr 1
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem integerBox_character_expect_le {I K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K]
    (e : I → K) (he : Function.Injective e) (a b : ℤ) (hab : a < b)
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    (𝔼 x : K → Finset.Ico a b, if χ (fun i => (x (e i) : ℤ)) = 1 then (1 : ℝ) else 0) ≤
      1 / (orderOf χ : ℝ) ^ (1 / (Fintype.card I : ℝ)) + 1 / ((b - a : ℤ) : ℝ) := by
  classical
  let : Nonempty (Finset.Ico a b) := ⟨⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩⟩
  obtain ⟨i, hi⟩ := exists_annihilating_coordinate_bound χ hχ
  apply expect_le_of_coordinate_slices (e i)
  intro x
  have hupdate (y : Finset.Ico a b) :
      (fun j => (Function.update x (e i) y (e j) : ℤ)) =
        Function.update (fun j => (x (e j) : ℤ)) i (y : ℤ) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, he.ne hji]
  simp_rw [hupdate]
  rw [integerInterval_indicator_expect a b hab.le
    (fun y => χ (Function.update (fun j => (x (e j) : ℤ)) i y) = 1)]
  exact hi _ a b hab

theorem integerBox_character_probability_le {I K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K]
    (e : I → K) (he : Function.Injective e) (a b : ℤ) (hab : a < b)
    (p : FiniteProbabilityWeights (K → Finset.Ico a b)) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ x, p.weight x ≤ C * (Fintype.card (K → Finset.Ico a b) : ℝ)⁻¹)
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    p.eventProbability (fun x => χ (fun i => (x (e i) : ℤ)) = 1) ≤
      C * (1 / (orderOf χ : ℝ) ^ (1 / (Fintype.card I : ℝ)) + 1 / ((b - a : ℤ) : ℝ)) := by
  classical
  let : Nonempty (Finset.Ico a b) := ⟨⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩⟩
  let u := FiniteProbabilityWeights.uniform (K → Finset.Ico a b)
  have h := p.eventProbability_le_of_weight_le u C hw
    (fun x => χ (fun i => (x (e i) : ℤ)) = 1)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  unfold FiniteProbabilityWeights.eventProbability
  rw [FiniteProbabilityWeights.uniform_mean]
  exact integerBox_character_expect_le e he a b hab χ hχ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LargeCokernelReciprocalBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem largeCokernel_reciprocal_probability_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (column : ∀ j, Ω j → I → ℤ)
    (B R : ℕ) (hB : 0 < B) (C : ℝ) (hC : 0 ≤ C)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2))
    (hsingle : ∀ (a : ℕ), B < a → a ≤ R → ∀ χ : AddChar (I → ℤ) ℂ,
      orderOf χ = a → ∀ j, (p j).eventProbability (fun x => χ (column j x) = 1) ≤
        C / (a : ℝ) ^ (1 / (Fintype.card I : ℝ))) :
    (FiniteProbabilityWeights.pi p).eventProbability (largeCokernelEvent column B R) ≤
      C ^ Fintype.card J / (B : ℝ) := by
  have h := largeCokernel_probability_le p column B R
    (fun a => C / (a : ℝ) ^ (1 / (Fintype.card I : ℝ)))
    (fun a => div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg a) _)) hsingle
  rw [hJ] at h ⊢
  exact h.trans (finite_character_reciprocal_tail B R (Fintype.card I) hB
    Fintype.card_pos C hC)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductDomination
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem pi_weight_le {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p q : ∀ j, FiniteProbabilityWeights (Ω j)) (C : J → ℝ)
    (hw : ∀ j x, (p j).weight x ≤ C j * (q j).weight x) (x : ∀ j, Ω j) :
    (pi p).weight x ≤ (∏ j, C j) * (pi q).weight x := by
  change (∏ j, (p j).weight (x j)) ≤ (∏ j, C j) * (∏ j, (q j).weight (x j))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => (p j).nonneg (x j)) (fun j _ => hw j (x j))

theorem pi_eventProbability_le {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p q : ∀ j, FiniteProbabilityWeights (Ω j)) (C : J → ℝ)
    (hw : ∀ j x, (p j).weight x ≤ C j * (q j).weight x) (E : (∀ j, Ω j) → Prop) :
    (pi p).eventProbability E ≤ (∏ j, C j) * (pi q).eventProbability E :=
  eventProbability_le_of_weight_le _ _ _ (pi_weight_le p q C hw) E

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentFiniteConditioning
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem ext_weight {Ω : Type*} [Fintype Ω] {p q : FiniteProbabilityWeights Ω}
    (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem mass_inter_pos_of_condition {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G R : Finset Ω) (hG : 0 < p.mass G)
    (hR : 0 < (p.condition G hG).mass R) : 0 < p.mass (G ∩ R) := by
  rw [condition_mass] at hR
  exact (div_pos_iff_of_pos_right hG).mp hR

theorem condition_condition {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G R : Finset Ω) (hG : 0 < p.mass G)
    (hR : 0 < (p.condition G hG).mass R) :
    (p.condition G hG).condition R hR =
      p.condition (G ∩ R) (mass_inter_pos_of_condition p G R hG hR) := by
  have hw : ((p.condition G hG).condition R hR).weight =
      (p.condition (G ∩ R) (mass_inter_pos_of_condition p G R hG hR)).weight := by
    funext x
    change (if x ∈ R then (if x ∈ G then p.weight x else 0) / p.mass G else 0) /
        (p.condition G hG).mass R =
      (if x ∈ G ∩ R then p.weight x else 0) / p.mass (G ∩ R)
    rw [condition_mass]
    by_cases hxG : x ∈ G <;> by_cases hxR : x ∈ R <;>
      simp [hxG, hxR, div_div_div_cancel_right₀ hG.ne']
  exact ext_weight hw

theorem uniform_condition_condition_mean {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (G R : Finset Ω) (hG : 0 < (uniform Ω).mass G)
    (hR : 0 < ((uniform Ω).condition G hG).mass R) (f : Ω → ℝ) :
    (((uniform Ω).condition G hG).condition R hR).mean f = 𝔼 x : ↥(G ∩ R), f x := by
  rw [condition_condition]
  exact uniform_condition_mean _ _ f

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem eventProbability_mem {X : Type*} [Fintype X] [DecidableEq X]
    (p : FiniteProbabilityWeights X) (G : Finset X) :
    p.eventProbability (fun x => x ∈ G) = p.mass G := by
  classical
  simp [eventProbability, mean, mass, mul_ite]

variable {J : Type*} [Fintype J] [DecidableEq J]
  {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]

def piRestrictionSet (G : ∀ j, Finset (Ω j)) : Finset (∀ j, Ω j) :=
  Finset.univ.filter (fun x => ∀ j, x j ∈ G j)

theorem mem_piRestrictionSet (G : ∀ j, Finset (Ω j)) (x : ∀ j, Ω j) :
    x ∈ piRestrictionSet G ↔ ∀ j, x j ∈ G j := by
  simp only [piRestrictionSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem piRestriction_mass (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (G : ∀ j, Finset (Ω j)) : (pi p).mass (piRestrictionSet G) = ∏ j, (p j).mass (G j) := by
  classical
  rw [← eventProbability_mem]
  have hE : (fun x : ∀ j, Ω j => x ∈ piRestrictionSet G) =
      (fun x => ∀ j, x j ∈ G j) := by
    funext x
    exact propext (mem_piRestrictionSet G x)
  rw [hE, eventProbability_pi]
  exact Finset.prod_congr rfl (fun j _ => eventProbability_mem (p j) (G j))

theorem piRestriction_mass_pos (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (G : ∀ j, Finset (Ω j)) (hG : ∀ j, 0 < (p j).mass (G j)) :
    0 < (pi p).mass (piRestrictionSet G) := by
  rw [piRestriction_mass]
  exact Finset.prod_pos (fun j _ => hG j)

theorem pi_condition (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (G : ∀ j, Finset (Ω j)) (hG : ∀ j, 0 < (p j).mass (G j)) :
    pi (fun j => (p j).condition (G j) (hG j)) =
      (pi p).condition (piRestrictionSet G) (piRestriction_mass_pos p G hG) := by
  classical
  apply ext_weight
  funext x
  change (∏ j, (if x j ∈ G j then (p j).weight (x j) else 0) / (p j).mass (G j)) =
    (if x ∈ piRestrictionSet G then ∏ j, (p j).weight (x j) else 0) /
      (pi p).mass (piRestrictionSet G)
  rw [piRestriction_mass, Finset.prod_div_distrib]
  congr 1
  by_cases hx : ∀ j, x j ∈ G j
  · simp only [hx, ite_true, (mem_piRestrictionSet G x).mpr hx]
  · rw [ite_eq_right ((mem_piRestrictionSet G x).not.mpr hx)]
    obtain ⟨j, hj⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BoxCokernelProbability
noncomputable section
namespace OAI

section

namespace Erdos3

theorem reciprocal_interval_error_absorb (a l C D : ℝ) (ha : 0 < a) (hl : 0 < l)
    (hC : 0 ≤ C) (hscale : a ≤ D * l) :
    C * (1 / a + 1 / l) ≤ C * (1 + D) / a := by
  have h : 1 / l ≤ D / a := by
    apply (div_le_div_iff₀ hl ha).mpr
    simpa using hscale
  calc
    _ ≤ C * (1 / a + D / a) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hC
    _ = _ := by ring

theorem boxCokernel_probability_le {I J K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    (e : I → K) (he : Function.Injective e) (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (p : ∀ j, FiniteProbabilityWeights (K → Finset.Ico (lo j) (hi j)))
    (B R : ℕ) (hB : 0 < B) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 2))
    (hw : ∀ j x, (p j).weight x ≤
      C * (Fintype.card (K → Finset.Ico (lo j) (hi j)) : ℝ)⁻¹)
    (hscale : ∀ j, (R : ℝ) ^ (1 / (Fintype.card I : ℝ)) ≤
      D * ((hi j - lo j : ℤ) : ℝ)) :
    (FiniteProbabilityWeights.pi p).eventProbability
        (largeCokernelEvent (fun _j x i => (x (e i) : ℤ)) B R) ≤
      (C * (1 + D)) ^ Fintype.card J / (B : ℝ) := by
  apply largeCokernel_reciprocal_probability_le p _ B R hB (C * (1 + D))
    (mul_nonneg hC (by positivity)) hJ
  intro a haB haR χ hχ j
  have ha : 0 < a := by omega
  have hχpos : 0 < orderOf χ := by omega
  have h := integerBox_character_probability_le e he (lo j) (hi j) (hlen j)
    (p j) C hC (hw j) χ hχpos
  rw [hχ] at h
  apply h.trans
  apply reciprocal_interval_error_absorb _ _ C D
    (Real.rpow_pos_of_pos (by exact_mod_cast ha) _) (by exact_mod_cast sub_pos.mpr (hlen j)) hC
  exact (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast haR) (by positivity)).trans
    (hscale j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BinomialMomentAmplification
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pow_le_choose_block (R n : ℕ) :
    (R : ℝ) ^ n ≤ (((R + 1) * n).choose n : ℝ) := by
  have hchoose := Nat.pow_le_choose (α := ℝ) n ((R + 1) * n)
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hbase : R * n ≤ (R + 1) * n + 1 - n := by
    rw [Nat.add_mul, one_mul]
    omega
  have hbaseR : (R : ℝ) * n ≤ (((R + 1) * n + 1 - n : ℕ) : ℝ) := by exact_mod_cast hbase
  have hfirst : (R : ℝ) ^ n ≤
      ((((R + 1) * n + 1 - n : ℕ) : ℝ) ^ n) / (n.factorial : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < n.factorial)).mpr
    calc
      (R : ℝ) ^ n * (n.factorial : ℝ) ≤ (R : ℝ) ^ n * (n : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = ((R : ℝ) * n) ^ n := (mul_pow _ _ _).symm
      _ ≤ (((R + 1) * n + 1 - n : ℕ) : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbaseR n
  exact hfirst.trans hchoose

theorem expect_one_add_pow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (N : ℕ) :
    (𝔼 x ∈ s, (1 + f x) ^ N) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (𝔼 x ∈ s, f x ^ k) := by
  have hpow (x : ι) : (1 + f x) ^ N =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * f x ^ k := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hpow]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_expect]

theorem expect_one_add_pow_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k) {n N : ℕ} (hn : n ≤ N) :
    (N.choose n : ℝ) * (𝔼 x ∈ s, f x ^ n) ≤ 𝔼 x ∈ s, (1 + f x) ^ N := by
  rw [expect_one_add_pow_eq]
  exact Finset.single_le_sum
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hmom k)) (Finset.mem_range.mpr (by omega))

theorem expect_one_add_pow_block_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k) (R n : ℕ) :
    (R : ℝ) ^ n * (𝔼 x ∈ s, f x ^ n) ≤ 𝔼 x ∈ s, (1 + f x) ^ ((R + 1) * n) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_choose_block R n) (hmom n)).trans
  apply expect_one_add_pow_lower s f hmom
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialColumnSupport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem polynomialColumns_norm_le_on_box {P I J : Type*} [Fintype P] [Fintype I] [Fintype J]
    (p : I → J → MvPolynomial P ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i j, realPolynomialMass (p i j) ≤ C) (x : P → ℝ) (hx : ‖x‖ ≤ 1) :
    ‖polynomialColumns p x‖ ≤ Fintype.card J * C := by
  apply matrixSupCLM_norm_le _ hC
  intro i j
  exact (mvPolynomial_eval_abs_le_sum_coeff (p i j) x
    (fun k => (norm_le_pi_norm x k).trans hx)).trans (hc i j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FlatWeightedComparison
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

variable {ι : Type*}

noncomputable def finiteSetLp (s : Finset ι) (f : ι → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 0 else (𝔼 i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ))

theorem finiteSetLp_of_pos (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p = (𝔼 i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ)) := by
  simp only [finiteSetLp, hp.ne', ite_false]

theorem finiteSetLp_nonneg (s : Finset ι) (f : ι → ℝ) (p : ℕ) :
    0 ≤ finiteSetLp s f p := by
  unfold finiteSetLp
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Finset.expect_nonneg (fun _ _ => by positivity)) _

theorem finiteSetLp_pow (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p ^ p = 𝔼 i ∈ s, |f i| ^ p := by
  rw [finiteSetLp_of_pos s f hp, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.expect_nonneg (fun _ _ => by positivity))]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [one_div_mul_cancel hpR, Real.rpow_one]

theorem finiteSetLp_eq_sum (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p =
      (∑ i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ)) / (s.card : ℝ) ^ (1 / (p : ℝ)) := by
  rw [finiteSetLp_of_pos s f hp, Finset.expect_eq_sum_div_card,
    Real.div_rpow (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)]

theorem finiteSetLp_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s (fun _ => c) p = |c| := by
  rw [finiteSetLp_of_pos s (fun _ => c) hp, Finset.expect_const hs]
  simpa only [one_div] using Real.pow_rpow_inv_natCast (abs_nonneg c) hp.ne'

theorem finiteSetLp_mono_abs (s : Finset ι) (f g : ι → ℝ) {p : ℕ} (hp : 0 < p)
    (hfg : ∀ i ∈ s, |f i| ≤ |g i|) :
    finiteSetLp s f p ≤ finiteSetLp s g p := by
  rw [finiteSetLp_of_pos s f hp, finiteSetLp_of_pos s g hp]
  apply Real.rpow_le_rpow (Finset.expect_nonneg (fun _ _ => by positivity))
  · exact Finset.expect_le_expect (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hfg i hi) p)
  · positivity

theorem finiteSetLp_le_of_bound {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, |f i| ≤ M) : finiteSetLp s f p ≤ M := by
  have h := finiteSetLp_mono_abs s f (fun _ => M) hp
    (fun i hi => by simpa only [abs_of_nonneg hM] using hf i hi)
  simpa only [finiteSetLp_const hs M hp, abs_of_nonneg hM] using h

theorem finiteSetLp_add_le (s : Finset ι) (f g : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s (fun i => f i + g i) p ≤ finiteSetLp s f p + finiteSetLp s g p := by
  simp only [finiteSetLp_eq_sum s _ hp]
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.Lp_add_le s f g hpR
  simp only [Real.rpow_natCast] at h
  have hd : 0 ≤ (s.card : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [add_div] using div_le_div_of_nonneg_right h hd

theorem finiteSetLp_le_of_uniform_error {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ i ∈ s, |f i - g i| ≤ epsilon) :
    finiteSetLp s f p ≤ finiteSetLp s g p + epsilon := by
  have h := finiteSetLp_add_le s g (fun i => f i - g i) hp
  have heq : (fun i => g i + (f i - g i)) = f := by funext i; ring
  rw [heq] at h
  exact h.trans (add_le_add le_rfl (finiteSetLp_le_of_bound hs _ hp hepsilon herror))

end Erdos3


namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def convolution (L : Finset G) (f g : G → ℝ) (t : G) : ℝ :=
  (∑ x, f x * g (t - x)) / L.card

noncomputable def correlation (L : Finset G) (f g : G → ℝ) (t : G) : ℝ :=
  (∑ x, f (x + t) * g x) / L.card

noncomputable def sumMoment (S : Finset G) (f : G → ℝ) (j : ℕ) : ℝ :=
  𝔼 s ∈ S, 𝔼 t ∈ S, f (s + t) ^ j

noncomputable def differenceMoment (S : Finset G) (f : G → ℝ) (j : ℕ) : ℝ :=
  𝔼 s ∈ S, 𝔼 t ∈ S, f (s - t) ^ j

noncomputable def momentVector (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) : ℝ :=
  𝔼 s ∈ S, ∏ i, f (s - v i)

noncomputable def plusMomentVector (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) : ℝ :=
  𝔼 s ∈ S, ∏ i, f (s + v i)

theorem convolution_add (L : Finset G) (f g : G → ℝ) (s t : G) :
    convolution L f g (s + t) = (∑ x, f (s - x) * g (t + x)) / L.card := by
  unfold convolution
  congr 1
  apply Fintype.sum_equiv (Equiv.subLeft s)
  intro x
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  congr 1
  congr 1
  abel

theorem correlation_sub (L : Finset G) (f g : G → ℝ) (s t : G) :
    correlation L f g (s - t) = (∑ x, f (s - x) * g (t - x)) / L.card := by
  unfold correlation
  congr 1
  apply Fintype.sum_equiv (Equiv.subLeft t)
  intro x
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  congr 1
  congr 1
  abel

omit [Fintype G] in
theorem plusMomentVector_eq_neg (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) :
    plusMomentVector S f j v = momentVector S f j (-v) := by
  simp only [plusMomentVector, momentVector, Pi.neg_apply, sub_neg_eq_add]

theorem sum_momentVector_mul (S : Finset G) (f g : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, momentVector S f j v * momentVector S g j v) =
      𝔼 s ∈ S, 𝔼 t ∈ S, (∑ x : G, f (s - x) * g (t - x)) ^ j := by
  unfold momentVector
  simp_rw [Finset.expect_mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro t _
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

theorem sum_momentVector_mul_plus (S : Finset G) (f g : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, momentVector S f j v * plusMomentVector S g j v) =
      𝔼 s ∈ S, 𝔼 t ∈ S, (∑ x : G, f (s - x) * g (t + x)) ^ j := by
  unfold momentVector plusMomentVector
  simp_rw [Finset.expect_mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro t _
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

theorem sum_sq_plusMomentVector (S : Finset G) (f : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, plusMomentVector S f j v ^ 2) =
      ∑ v : Fin j → G, momentVector S f j v ^ 2 := by
  simp_rw [plusMomentVector_eq_neg]
  exact Fintype.sum_equiv (Equiv.neg (Fin j → G)) _ _ (fun _ => rfl)

theorem differenceMoment_correlation_eq (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    differenceMoment S (correlation L f g) j =
      (∑ v : Fin j → G, momentVector S f j v * momentVector S g j v) / (L.card : ℝ) ^ j := by
  unfold differenceMoment
  simp_rw [correlation_sub, div_pow, ← Finset.expect_div]
  rw [sum_momentVector_mul]

theorem sumMoment_convolution_eq (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    sumMoment S (convolution L f g) j =
      (∑ v : Fin j → G, momentVector S f j v * plusMomentVector S g j v) / (L.card : ℝ) ^ j := by
  unfold sumMoment
  simp_rw [convolution_add, div_pow, ← Finset.expect_div]
  rw [sum_momentVector_mul_plus]

theorem differenceMoment_self_nonneg (L S : Finset G) (f : G → ℝ) (j : ℕ) :
    0 ≤ differenceMoment S (correlation L f f) j := by
  rw [differenceMoment_correlation_eq]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (by positivity)

theorem sumMoment_convolution_sq_le (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    sumMoment S (convolution L f g) j ^ 2 ≤
      differenceMoment S (correlation L f f) j * differenceMoment S (correlation L g g) j := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (momentVector S f j) (plusMomentVector S g j)
  rw [sum_sq_plusMomentVector] at hCS
  have h := div_le_div_of_nonneg_right hCS (sq_nonneg ((L.card : ℝ) ^ j))
  rw [sumMoment_convolution_eq, differenceMoment_correlation_eq, differenceMoment_correlation_eq]
  simpa only [div_pow, pow_two, div_mul_div_comm] using h

end Erdos3.LocalConvolution


namespace Erdos3

open scoped BigOperators

variable {ι : Type*}

theorem expect_tail_mul_pow_le (S : Finset ι) (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    t ^ q * (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) ≤ 𝔼 i ∈ S, |f i| ^ q := by
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro i _
  by_cases hi : t < |f i|
  · simpa only [hi, ite_true, mul_one] using pow_le_pow_left₀ ht hi.le q
  · simp only [hi, ite_false, mul_zero]
    positivity

theorem finiteSetLp_tail_le (S : Finset ι) (f : ι → ℝ) {q : ℕ} (hq : 0 < q)
    {delta t : ℝ} (ht : 0 < t) (hLp : finiteSetLp S f q ≤ delta) :
    (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) ≤ (delta / t) ^ q := by
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos ht q)).mpr
  calc
    _ = t ^ q * (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) := mul_comm _ _
    _ ≤ 𝔼 i ∈ S, |f i| ^ q := expect_tail_mul_pow_le S f ht.le q
    _ = finiteSetLp S f q ^ q := (finiteSetLp_pow S f hq).symm
    _ ≤ delta ^ q := pow_le_pow_left₀ (finiteSetLp_nonneg S f q) hLp q

theorem finiteSetLp_double_tail_le (S : Finset ι) (f : ι → ℝ) {q : ℕ} (hq : 0 < q)
    {delta : ℝ} (hdelta : 0 < delta) (hLp : finiteSetLp S f q ≤ delta) :
    (𝔼 i ∈ S, if 2 * delta < |f i| then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ q := by
  have h := finiteSetLp_tail_le S f hq (show 0 < 2 * delta by positivity) hLp
  have heq : delta / (2 * delta) = (1 / 2 : ℝ) := by field_simp
  simpa only [heq] using h

end Erdos3


namespace Erdos3.LocalConvolution

open scoped BigOperators

noncomputable def momentAmplificationFactor (delta : ℝ) : ℕ := ⌈2 / delta⌉₊ + 1

noncomputable def momentAmplificationGain (delta : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / (momentAmplificationFactor delta : ℝ)) - 1

theorem momentAmplificationFactor_pos (delta : ℝ) : 0 < momentAmplificationFactor delta := by
  unfold momentAmplificationFactor
  omega

theorem momentAmplificationGain_pos (delta : ℝ) : 0 < momentAmplificationGain delta := by
  have hR : (0 : ℝ) < momentAmplificationFactor delta := by
    exact_mod_cast momentAmplificationFactor_pos delta
  have h := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < 1 / (momentAmplificationFactor delta : ℝ))
  unfold momentAmplificationGain
  linarith

theorem momentAmplificationGain_le_one (delta : ℝ) : momentAmplificationGain delta ≤ 1 := by
  have hR : (1 : ℝ) ≤ momentAmplificationFactor delta := by
    exact_mod_cast momentAmplificationFactor_pos delta
  have hinv : 1 / (momentAmplificationFactor delta : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr hR
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv
  rw [Real.rpow_one] at h
  unfold momentAmplificationGain
  linarith

theorem momentAmplificationGain_pow (delta : ℝ) :
    (1 + momentAmplificationGain delta) ^ momentAmplificationFactor delta = 2 := by
  unfold momentAmplificationGain
  rw [← add_sub_assoc, add_sub_cancel_left, one_div]
  exact Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) (momentAmplificationFactor_pos delta).ne'

theorem finiteSetLp_unbalance {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {delta : ℝ} (hdelta : 0 < delta) {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k)
    (hlarge : delta ≤ finiteSetLp s f n) :
    1 + momentAmplificationGain delta ≤
      finiteSetLp s (fun x => 1 + f x) (momentAmplificationFactor delta * n) := by
  let R : ℕ := ⌈2 / delta⌉₊
  have hR : 2 ≤ (R : ℝ) * delta :=
    (div_le_iff₀ hdelta).mp (Nat.le_ceil (2 / delta))
  have hmoment : delta ^ n ≤ 𝔼 x ∈ s, f x ^ n := by
    have h := pow_le_pow_left₀ hdelta.le hlarge n
    rw [finiteSetLp_pow s f hn] at h
    simpa only [heven.pow_abs] using h
  have hN : 0 < momentAmplificationFactor delta * n :=
    Nat.mul_pos (momentAmplificationFactor_pos delta) hn
  have hmomentLarge : (2 : ℝ) ^ n ≤
      𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) := by
    calc
      (2 : ℝ) ^ n ≤ ((R : ℝ) * delta) ^ n := pow_le_pow_left₀ (by norm_num) hR n
      _ = (R : ℝ) ^ n * delta ^ n := mul_pow _ _ _
      _ ≤ (R : ℝ) ^ n * (𝔼 x ∈ s, f x ^ n) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ ≤ 𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) :=
        expect_one_add_pow_block_lower s f hmom R n
  apply le_of_pow_le_pow_left₀ hN.ne' (finiteSetLp_nonneg _ _ _)
  calc
    (1 + momentAmplificationGain delta) ^ (momentAmplificationFactor delta * n) = (2 : ℝ) ^ n := by
      rw [pow_mul, momentAmplificationGain_pow]
    _ ≤ 𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) := hmomentLarge
    _ ≤ 𝔼 x ∈ s, |1 + f x| ^ (momentAmplificationFactor delta * n) := by
      apply Finset.expect_le_expect
      intro x _
      simpa only [abs_pow] using le_abs_self ((1 + f x) ^ (momentAmplificationFactor delta * n))
    _ = finiteSetLp s (fun x => 1 + f x) (momentAmplificationFactor delta * n) ^
        (momentAmplificationFactor delta * n) := (finiteSetLp_pow _ _ hN).symm

end Erdos3.LocalConvolution


namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def sumLp (S : Finset G) (f : G → ℝ) (p : ℕ) : ℝ :=
  finiteSetLp (S ×ˢ S) (fun x => f (x.1 + x.2)) p

noncomputable def differenceLp (S : Finset G) (f : G → ℝ) (p : ℕ) : ℝ :=
  finiteSetLp (S ×ˢ S) (fun x => f (x.1 - x.2)) p

theorem sumLp_nonneg (S : Finset G) (f : G → ℝ) (p : ℕ) : 0 ≤ sumLp S f p :=
  finiteSetLp_nonneg _ _ _

theorem differenceLp_nonneg (S : Finset G) (f : G → ℝ) (p : ℕ) : 0 ≤ differenceLp S f p :=
  finiteSetLp_nonneg _ _ _

theorem sumLp_pow (S : Finset G) (f : G → ℝ) {p : ℕ} (hp : 0 < p) (heven : Even p) :
    sumLp S f p ^ p = sumMoment S f p := by
  rw [sumLp, finiteSetLp_pow _ _ hp, Finset.expect_product]
  simp only [heven.pow_abs, sumMoment]

theorem differenceLp_pow (S : Finset G) (f : G → ℝ) {p : ℕ} (hp : 0 < p) (heven : Even p) :
    differenceLp S f p ^ p = differenceMoment S f p := by
  rw [differenceLp, finiteSetLp_pow _ _ hp, Finset.expect_product]
  simp only [heven.pow_abs, differenceMoment]

theorem sumLp_le_of_uniform_error {S : Finset G} (hS : S.Nonempty) (f g : G → ℝ)
    {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ s ∈ S, ∀ t ∈ S, |f (s + t) - g (s + t)| ≤ epsilon) :
    sumLp S f p ≤ sumLp S g p + epsilon := by
  apply finiteSetLp_le_of_uniform_error (hS.product hS) _ _ hp hepsilon
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hx
  exact herror x.1 hs x.2 ht

theorem differenceLp_le_of_uniform_error {S : Finset G} (hS : S.Nonempty) (f g : G → ℝ)
    {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ s ∈ S, ∀ t ∈ S, |f (s - t) - g (s - t)| ≤ epsilon) :
    differenceLp S f p ≤ differenceLp S g p + epsilon := by
  apply finiteSetLp_le_of_uniform_error (hS.product hS) _ _ hp hepsilon
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hx
  exact herror x.1 hs x.2 ht

theorem convolution_sumLp_sq_le [Fintype G] (L S : Finset G) (f g : G → ℝ)
    {m : ℕ} (hm : 0 < m) :
    sumLp S (convolution L f g) (2 * m) ^ 2 ≤
      differenceLp S (correlation L f f) (2 * m) * differenceLp S (correlation L g g) (2 * m) := by
  have hp : 0 < 2 * m := by omega
  have heven : Even (2 * m) := ⟨m, by omega⟩
  have hCS := sumMoment_convolution_sq_le L S f g (2 * m)
  rw [← sumLp_pow S (convolution L f g) hp heven,
    ← differenceLp_pow S (correlation L f f) hp heven,
    ← differenceLp_pow S (correlation L g g) hp heven] at hCS
  apply le_of_pow_le_pow_left₀ hp.ne'
    (mul_nonneg (differenceLp_nonneg _ _ _) (differenceLp_nonneg _ _ _))
  calc
    (sumLp S (convolution L f g) (2 * m) ^ 2) ^ (2 * m) =
        (sumLp S (convolution L f g) (2 * m) ^ (2 * m)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    _ ≤ _ := hCS
    _ = _ := (mul_pow _ _ _).symm

end Erdos3.LocalConvolution


namespace Erdos3

open scoped BigOperators

theorem flat_weighted_pointwise_le {A B d epsilon delta W M : ℝ}
    (hA : 0 ≤ A ∧ A ≤ W) (hB : 0 ≤ B ∧ B ≤ W) (hd : 0 ≤ d ∧ d ≤ M)
    (hepsilon : 0 ≤ epsilon) (hdelta : 0 ≤ delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta)) :
    (A - (1 + epsilon) * B) * d ≤ (1 + 2 * delta) * (A - B) +
      W * (M + 2) * (if 2 * delta < |d - 1| then (1 : ℝ) else 0) := by
  by_cases hbad : 2 * delta < |d - 1|
  · simp only [hbad, ite_true, mul_one]
    have hW : 0 ≤ W := hA.1.trans hA.2
    have hAd : A * d ≤ W * M := mul_le_mul hA.2 hd.2 hd.1 hW
    have hBweight : (1 + 2 * delta) * B ≤ 2 * W :=
      mul_le_mul (by linarith) hB.2 hB.1 (by norm_num)
    have hAnonneg : 0 ≤ (1 + 2 * delta) * A := mul_nonneg (by linarith) hA.1
    have hnegative : 0 ≤ ((1 + epsilon) * B) * d :=
      mul_nonneg (mul_nonneg (by linarith) hB.1) hd.1
    nlinarith
  · simp only [hbad, ite_false, mul_zero, add_zero]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (le_of_not_gt hbad)
    have hAd : A * d ≤ A * (1 + 2 * delta) := mul_le_mul_of_nonneg_left (by linarith) hA.1
    have hBd : (1 + epsilon) * B * (1 - 2 * delta) ≤ (1 + epsilon) * B * d :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hB.1)
    have hBcoeff := mul_le_mul_of_nonneg_right hcoeff hB.1
    nlinarith

theorem flat_weighted_average_le {ι : Type*} (S : Finset ι) (A B d : ι → ℝ)
    {q : ℕ} (hq : 0 < q) {epsilon delta W M eta : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ i ∈ S, 0 ≤ A i ∧ A i ≤ W) (hB : ∀ i ∈ S, 0 ≤ B i ∧ B i ≤ W)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ M)
    (hLp : finiteSetLp S (fun i => d i - 1) q ≤ delta)
    (hmean : (𝔼 i ∈ S, (A i - B i)) ≤ eta) :
    (𝔼 i ∈ S, (A i - (1 + epsilon) * B i) * d i) ≤
      (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q := by
  have htail := finiteSetLp_double_tail_le S (fun i => d i - 1) hq hdelta hLp
  calc
    _ ≤ 𝔼 i ∈ S, ((1 + 2 * delta) * (A i - B i) +
        W * (M + 2) * (if 2 * delta < |d i - 1| then (1 : ℝ) else 0)) := by
      apply Finset.expect_le_expect
      intro i hi
      exact flat_weighted_pointwise_le (hA i hi) (hB i hi) (hd i hi)
        hepsilon hdelta.le hdelta2 hcoeff
    _ = (1 + 2 * delta) * (𝔼 i ∈ S, (A i - B i)) +
        W * (M + 2) * (𝔼 i ∈ S, if 2 * delta < |d i - 1| then (1 : ℝ) else 0) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity))
      (mul_le_mul_of_nonneg_left htail (by positivity))

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PeelingDecomposition
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

theorem abs_expect_le_of_bound {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) {epsilon : ℝ} (hf : ∀ x ∈ S, |f x| ≤ epsilon) :
    |𝔼 x ∈ S, f x| ≤ epsilon := by
  have h := RCLike.norm_expect_le (K := ℝ) (s := S) (f := f)
  calc
    _ ≤ 𝔼 x ∈ S, |f x| := by simpa only [Real.norm_eq_abs] using h
    _ ≤ 𝔼 _x ∈ S, epsilon := Finset.expect_le_expect hf
    _ = epsilon := Finset.expect_const hS epsilon

theorem abs_expect_sub_expect_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) {epsilon : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ epsilon) :
    |(𝔼 x ∈ S, f x) - 𝔼 x ∈ S, g x| ≤ epsilon := by
  rw [← Finset.expect_sub_distrib]
  exact abs_expect_le_of_bound S hS _ hfg

theorem abs_weighted_expect_sub_le {ι : Type*} (S : Finset ι)
    (u f g : ι → ℝ) (hu : ∀ x ∈ S, 0 ≤ u x) {epsilon : ℝ}
    (hfg : ∀ x ∈ S, |f x - g x| ≤ epsilon) :
    |(𝔼 x ∈ S, u x * f x) - 𝔼 x ∈ S, u x * g x| ≤ epsilon * (𝔼 x ∈ S, u x) := by
  rw [← Finset.expect_sub_distrib]
  have h := RCLike.norm_expect_le (K := ℝ) (s := S) (f := fun x => u x * f x - u x * g x)
  calc
    _ ≤ 𝔼 x ∈ S, |u x * f x - u x * g x| := by simpa only [Real.norm_eq_abs] using h
    _ ≤ 𝔼 x ∈ S, epsilon * u x := by
      apply Finset.expect_le_expect
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hu x hx)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hfg x hx) (hu x hx)
    _ = _ := (Finset.mul_expect S u epsilon).symm

end Erdos3


namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

def remainder (C : Finset G) (f : G → ℝ) (x : G) : ℝ := if x ∈ C then 0 else f x

def slice (C : Finset G) (f : G → ℝ) (x : G) : ℝ := if x ∈ C then f x else 0

noncomputable def positiveSupport (f : G → ℝ) : Finset G := Finset.univ.filter (fun x => 0 < f x)

omit [Fintype G] in
theorem remainder_nonneg (C : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ remainder C f x := by
  by_cases hx : x ∈ C <;> simp [remainder, hx, hf x]

omit [Fintype G] in
theorem remainder_le (C : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (x : G) :
    remainder C f x ≤ f x := by
  by_cases hx : x ∈ C <;> simp [remainder, hx, hf x]

omit [Fintype G] in
theorem remainder_supported (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) : ∀ x, x ∉ B → remainder C f x = 0 := by
  intro x hx
  simp [remainder, hf x hx]

omit [Fintype G] in
theorem remainder_add_slice (C : Finset G) (f : G → ℝ) (x : G) :
    remainder C f x + slice C f x = f x := by
  by_cases hx : x ∈ C <;> simp [remainder, slice, hx]

theorem sum_slice (C : Finset G) (f : G → ℝ) : (∑ x, slice C f x) = ∑ x ∈ C, f x := by
  simp [slice]

theorem sum_remainder_add (C : Finset G) (f : G → ℝ) :
    (∑ x, remainder C f x) + ∑ x ∈ C, f x = ∑ x, f x := by
  rw [← sum_slice C f, ← Finset.sum_add_distrib]
  simp only [remainder_add_slice]

omit [DecidableEq G] in
theorem expect_eq_total_div (B : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) : (𝔼 x ∈ B, f x) = (∑ x, f x) / B.card := by
  rw [Finset.expect_eq_sum_div_card]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hf x hx)

theorem expect_remainder (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) :
    (𝔼 x ∈ B, remainder C f x) =
      (𝔼 x ∈ B, f x) - (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) := by
  have hsum := sum_remainder_add C f
  have hC : (C.card : ℝ) * (𝔼 x ∈ C, f x) = ∑ x ∈ C, f x := Finset.card_mul_expect C f
  rw [expect_eq_total_div B (remainder C f) (remainder_supported B C f hf), expect_eq_total_div B f hf]
  have hrem : (∑ x, remainder C f x) = (∑ x, f x) - ∑ x ∈ C, f x := by linarith
  rw [hrem, ← hC]
  ring

theorem positiveSupport_remainder_subset (C : Finset G) (f : G → ℝ) :
    positiveSupport (remainder C f) ⊆ positiveSupport f := by
  intro x hx
  have hpos : 0 < remainder C f x := (Finset.mem_filter.mp hx).2
  by_cases hxC : x ∈ C
  · simp [remainder, hxC] at hpos
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [remainder, hxC] using hpos⟩

theorem positiveSupport_remainder_card_lt (C : Finset G) (f : G → ℝ)
    (hmean : 0 < 𝔼 x ∈ C, f x) :
    (positiveSupport (remainder C f)).card < (positiveSupport f).card := by
  have hC : C.Nonempty := by
    by_contra h
    have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hmean
  obtain ⟨x, hx, hfx⟩ := Finset.exists_lt_of_lt_expect hC hmean
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨positiveSupport_remainder_subset C f, ?_⟩
  intro heq
  have hmem : x ∈ positiveSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
  rw [← heq] at hmem
  have hpos : 0 < remainder C f x := (Finset.mem_filter.mp hmem).2
  simp only [remainder, hx, ite_true, lt_self_iff_false] at hpos

end Erdos3.Peeling


namespace Erdos3

open scoped BigOperators

namespace Peeling

theorem expect_slice_scale {G : Type*} [Fintype G] [DecidableEq G]
    (B D : Finset G) (f : G → ℝ) (hf : ∀ x, x ∉ B → f x = 0) :
    (𝔼 x ∈ B, slice D f x) = (D.card : ℝ) / B.card * (𝔼 x ∈ D, f x) := by
  have hs : ∀ x, x ∉ B → slice D f x = 0 := by
    intro x hx
    simp [slice, hf x hx]
  rw [expect_eq_total_div B (slice D f) hs, sum_slice, ← Finset.card_mul_expect D f]
  ring

end Peeling

namespace CellRefinement

variable {G : Type*} [AddCommGroup G]

noncomputable def bilinearIntegral (A B : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, f x * g y * a (x + y)

theorem bilinearIntegral_swap (A B : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a f g = bilinearIntegral B A a g f := by
  unfold bilinearIntegral
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro x _
  rw [add_comm x y, mul_comm (f x) (g y)]

theorem bilinearIntegral_le (A B : Finset G) (a f g : G → ℝ) {M : ℝ}
    (ha : ∀ x, a x ≤ M) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bilinearIntegral A B a f g ≤ M * (𝔼 x ∈ A, f x) * (𝔼 y ∈ B, g y) := by
  calc
    _ ≤ 𝔼 x ∈ A, 𝔼 y ∈ B, f x * g y * M := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      exact mul_le_mul_of_nonneg_left (ha _) (mul_nonneg (hf x) (hg y))
    _ = _ := by
      simp_rw [← Finset.expect_mul]
      rw [← Finset.expect_mul_expect]
      ring

variable [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem bilinearIntegral_peeling (A B D : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a f g =
      bilinearIntegral A B a (Peeling.remainder D f) g +
        bilinearIntegral A B a (Peeling.slice D f) g := by
  unfold bilinearIntegral
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro y _
  rw [← add_mul, ← add_mul, Peeling.remainder_add_slice]

theorem bilinearIntegral_slice_scale (A B D : Finset G) (a f g : G → ℝ)
    (hf : ∀ x, x ∉ A → f x = 0) :
    bilinearIntegral A B a (Peeling.slice D f) g =
      (D.card : ℝ) / A.card * bilinearIntegral D B a f g := by
  have hs : ∀ x, x ∉ A → (𝔼 y ∈ B, f x * g y * a (x + y)) = 0 := by
    intro x hx
    simp [hf x hx]
  have hpoint (x : G) :
      (𝔼 y ∈ B, Peeling.slice D f x * g y * a (x + y)) =
        Peeling.slice D (fun x => 𝔼 y ∈ B, f x * g y * a (x + y)) x := by
    by_cases hx : x ∈ D <;> simp [Peeling.slice, hx]
  unfold bilinearIntegral
  simp_rw [hpoint]
  exact Peeling.expect_slice_scale A D _ hs

end CellRefinement
end Erdos3


namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convolution_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (t : G) :
    0 ≤ convolution L f g t :=
  div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hf x) (hg (t - x)))) (Nat.cast_nonneg _)

theorem convolution_le_of_mass (L : Finset G) (f g : G → ℝ) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ M)
    (hmass : (∑ x, f x) / (L.card : ℝ) = 1) (t : G) : convolution L f g t ≤ M := by
  unfold convolution
  calc
    _ ≤ (∑ x, f x * M) / (L.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hg (t - x)) (hf x))
    _ = ((∑ x, f x) / (L.card : ℝ)) * M := by rw [← Finset.sum_mul]; ring
    _ = M := by rw [hmass, one_mul]

omit [AddCommGroup G] in
theorem normalized_mass_one (L : Finset G) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {u : ℝ} (hu : 0 < u)
    (hmean : (𝔼 x ∈ L, f x) = u) : (∑ x, f x / u) / (L.card : ℝ) = 1 := by
  have hmass : (∑ x, f x) / (L.card : ℝ) = u := by
    rw [← Peeling.expect_eq_total_div L f hsupport]
    exact hmean
  rw [← Finset.sum_div]
  calc
    _ = ((∑ x, f x) / (L.card : ℝ)) / u := by ring
    _ = 1 := by rw [hmass, div_self hu.ne']

end Erdos3.LocalConvolution


namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

inductive Chain (B : Finset G) (Admissible : Finset G → Prop) (K kappa : ℝ) :
    (G → ℝ) → (G → ℝ) → List (Finset G) → Prop
  | nil (f : G → ℝ) : Chain B Admissible K kappa f f []
  | step {f g : G → ℝ} {cs : List (Finset G)} (C : Finset G)
      (active : kappa ≤ 𝔼 x ∈ B, f x)
      (admissible : Admissible C)
      (concentrated : K * (𝔼 x ∈ B, f x) < 𝔼 x ∈ C, f x)
      (tail : Chain B Admissible K kappa (remainder C f) g cs) :
      Chain B Admissible K kappa f g (C :: cs)

namespace Chain

variable {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
  {f g : G → ℝ} {cs : List (Finset G)}

omit [Fintype G] in
theorem bounds (h : Chain B Admissible K kappa f g cs) :
    (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ g x ∧ g x ≤ f x := by
  induction h with
  | nil f => intro hf x; exact ⟨hf x, le_rfl⟩
  | @step f g cs C _ _ _ _ ih =>
    intro hf x
    obtain ⟨hg, hgf⟩ := ih (remainder_nonneg C f hf) x
    exact ⟨hg, hgf.trans (remainder_le C f hf x)⟩

omit [Fintype G] in
theorem supported (h : Chain B Admissible K kappa f g cs)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    ∀ x, x ∉ B → g x = 0 := by
  intro x hx
  have hb := h.bounds hf x
  have hz := hsupport x hx
  linarith

omit [Fintype G] in
theorem admissible_mem (h : Chain B Admissible K kappa f g cs) : ∀ C ∈ cs, Admissible C := by
  induction h with
  | nil f => simp
  | step C _ hC _ _ ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hC
    · exact ih D hD

omit [Fintype G] in
theorem final_eq_foldl (h : Chain B Admissible K kappa f g cs) :
    g = cs.foldl (fun u C => remainder C u) f := by
  induction h with
  | nil f => rfl
  | step C _ _ _ _ ih => simpa only [List.foldl_cons] using ih

theorem length_le_support (h : Chain B Admissible K kappa f g cs)
    (hK : 0 < K) (hkappa : 0 < kappa) : cs.length ≤ (positiveSupport f).card := by
  induction h with
  | nil f => simp
  | @step f g cs C hactive _ hconc _ ih =>
    have hu : 0 < 𝔼 x ∈ B, f x := hkappa.trans_le hactive
    have hC : 0 < 𝔼 x ∈ C, f x := (mul_pos hK hu).trans hconc
    have hdrop := positiveSupport_remainder_card_lt C f hC
    simp only [List.length_cons]
    omega

end Chain
end Erdos3.Peeling


namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem exists_terminal_chain (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f : G → ℝ) :
    ∃ g cs, Chain B Admissible K kappa f g cs ∧
      ((𝔼 x ∈ B, g x) < kappa ∨ ∀ C, Admissible C → (𝔼 x ∈ C, g x) ≤ K * (𝔼 x ∈ B, g x)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ f : G → ℝ, (positiveSupport f).card = n →
      ∃ g cs, Chain B Admissible K kappa f g cs ∧
        ((𝔼 x ∈ B, g x) < kappa ∨ ∀ C, Admissible C → (𝔼 x ∈ C, g x) ≤ K * (𝔼 x ∈ B, g x)) by
    exact h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hsize
    by_cases htiny : (𝔼 x ∈ B, f x) < kappa
    · exact ⟨f, [], Chain.nil f, Or.inl htiny⟩
    by_cases hfree : ∀ C, Admissible C → (𝔼 x ∈ C, f x) ≤ K * (𝔼 x ∈ B, f x)
    · exact ⟨f, [], Chain.nil f, Or.inr hfree⟩
    push Not at hfree
    obtain ⟨C, hC, hconc⟩ := hfree
    have hactive : kappa ≤ 𝔼 x ∈ B, f x := le_of_not_gt htiny
    have hmean : 0 < 𝔼 x ∈ C, f x := (mul_pos hK (hkappa.trans_le hactive)).trans hconc
    have hdrop : (positiveSupport (remainder C f)).card < n := by
      rw [← hsize]
      exact positiveSupport_remainder_card_lt C f hmean
    obtain ⟨g, cs, hchain, hterminal⟩ := ih _ hdrop (remainder C f) rfl
    exact ⟨g, C :: cs, Chain.step C hactive hC hconc hchain, hterminal⟩

theorem exists_bounded_terminal_chain (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    ∃ g cs, Chain B Admissible K kappa f g cs ∧
      cs.length ≤ (positiveSupport f).card ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ (∀ x, x ∉ B → g x = 0) ∧
      ((𝔼 x ∈ B, g x) < kappa ∨ ∀ C, Admissible C → (𝔼 x ∈ C, g x) ≤ K * (𝔼 x ∈ B, g x)) := by
  obtain ⟨g, cs, hchain, hterminal⟩ := exists_terminal_chain B Admissible hK hkappa f
  exact ⟨g, cs, hchain, hchain.length_le_support hK hkappa, hchain.bounds hf,
    hchain.supported hf hsupport, hterminal⟩

end Erdos3.Peeling


namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def removedWeight : (G → ℝ) → List (Finset G) → G → ℝ
  | _, [], _ => 0
  | f, C :: cs, x => slice C f x + removedWeight (remainder C f) cs x

omit [Fintype G] in
theorem Chain.decomposition {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs) (x : G) :
    g x + removedWeight f cs x = f x := by
  induction h with
  | nil f => simp [removedWeight]
  | @step f g cs C _ _ _ _ ih =>
    have hslice := remainder_add_slice C f x
    simp only [removedWeight]
    linarith

omit [Fintype G] in
theorem removedWeight_nonneg (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (cs : List (Finset G)) (x : G) :
    0 ≤ removedWeight f cs x := by
  induction cs generalizing f with
  | nil => simp [removedWeight]
  | cons C cs ih =>
    have hslice : 0 ≤ slice C f x := by
      by_cases hx : x ∈ C <;> simp [slice, hx, hf x]
    exact add_nonneg hslice (ih (remainder C f) (remainder_nonneg C f hf))

theorem Chain.sum_mul_decomposition {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs) (w : G → ℝ) :
    (∑ x, f x * w x) = (∑ x, g x * w x) + ∑ x, removedWeight f cs x * w x := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← add_mul, h.decomposition x]

end Erdos3.Peeling

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LieCoordinateSmooth
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped ContDiff

variable {ι X E L : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LieRing L] [LieAlgebra ℝ L] {n : ℕ∞ω}

theorem lie_coordinate_formula_real (e : Basis ι ℝ L) (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ i, ∑ j, e.repr a i * e.repr b j * e.repr ⁅e i, e j⁆ k := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contDiff_lie_coordinates (e : Basis ι ℝ L) (f g : E → L)
    (hf : ∀ i, ContDiff ℝ n (fun x => e.repr (f x) i))
    (hg : ∀ i, ContDiff ℝ n (fun x => e.repr (g x) i)) (k : ι) :
    ContDiff ℝ n (fun x => e.repr ⁅f x, g x⁆ k) := by
  have heq : (fun x => e.repr ⁅f x, g x⁆ k) =
      (fun x => ∑ i, ∑ j, e.repr (f x) i * e.repr (g x) j * e.repr ⁅e i, e j⁆ k) :=
    funext (fun x => lie_coordinate_formula_real e (f x) (g x) k)
  rw [heq]
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    ((hf i).mul (hg j)).mul contDiff_const))

variable [LieAlgebra ℚ L]

theorem contDiff_rightBracketList_coordinates (e : Basis ι ℝ L) (f : X → E → L)
    (hf : ∀ x i, ContDiff ℝ n (fun y => e.repr (f x y) i)) (xs : List X)
    (a : E → L) (ha : ∀ i, ContDiff ℝ n (fun y => e.repr (a y) i)) (k : ι) :
    ContDiff ℝ n (fun y => e.repr (rightBracketList (fun x => f x y) xs (a y)) k) := by
  induction xs generalizing a with
  | nil => exact ha k
  | cons x xs ih =>
    exact ih (fun y => ⁅a y, f x y⁆) (contDiff_lie_coordinates e a (f x) ha (hf x))

theorem contDiff_dynkinWord_coordinates (e : Basis ι ℝ L) (f : X → E → L)
    (hf : ∀ x i, ContDiff ℝ n (fun y => e.repr (f x y) i))
    (w : FreeSemigroup X) (k : ι) :
    ContDiff ℝ n (fun y => e.repr (dynkinWord (fun x => f x y) w) k) :=
  contDiff_rightBracketList_coordinates e f hf w.tail (f w.head) (hf w.head) k

variable [IsScalarTower ℚ ℝ L]

theorem contDiff_lieBCH_coordinates (e : Basis ι ℝ L) (s : ℕ) (f g : E → L)
    (hf : ∀ i, ContDiff ℝ n (fun x => e.repr (f x) i))
    (hg : ∀ i, ContDiff ℝ n (fun x => e.repr (g x) i)) (k : ι) :
    ContDiff ℝ n (fun x => e.repr (lieBCH s (f x) (g x)) k) := by
  change ContDiff ℝ n (fun x => e.coord k (lieBCH s (f x) (g x)))
  simp only [lieBCH_bracket_formula, map_sum, LinearMap.map_smul_of_tower,
    Algebra.smul_def, Basis.coord_apply]
  apply ContDiff.sum
  intro w _
  apply contDiff_const.mul
  exact contDiff_dynkinWord_coordinates e (fun i x => ![f x, g x] i)
    (by intro i k; fin_cases i; exact hf k; exact hg k) w k

theorem contDiff_coordinateBCH (e : Basis ι ℝ L) (s : ℕ) :
    ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (lieBCH s (e.equivFun.symm z.1) (e.equivFun.symm z.2))) := by
  apply contDiff_pi.mpr
  intro k
  apply contDiff_lieBCH_coordinates e s
  · intro i
    change ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (e.equivFun.symm z.1) i)
    simp only [LinearEquiv.apply_symm_apply]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst
  · intro i
    change ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (e.equivFun.symm z.2) i)
    simp only [LinearEquiv.apply_symm_apply]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteEventUnion
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

theorem eventProbability_or_le {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (E F : Ω → Prop) :
    p.eventProbability (fun x => E x ∨ F x) ≤ p.eventProbability E + p.eventProbability F := by
  classical
  unfold eventProbability
  calc
    _ ≤ p.mean (fun x => (if E x then 1 else 0) + (if F x then 1 else 0)) := by
      apply p.mean_mono
      intro x
      by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF]
    _ = _ := p.mean_add _ _

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialStarCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

def spatialStar {I R : Type*} [Add R] (v : (Unit ⊕ I) → R) : (Unit ⊕ I) → R :=
  Sum.elim (fun _ => v (.inl ())) (fun i => v (.inl ()) + v (.inr i))

def spatialUnstar {I R : Type*} [Sub R] (v : (Unit ⊕ I) → R) : (Unit ⊕ I) → R :=
  Sum.elim (fun _ => v (.inl ())) (fun i => v (.inr i) - v (.inl ()))

theorem spatialUnstar_star {I R : Type*} [AddCommGroup R] (v : (Unit ⊕ I) → R) :
    spatialUnstar (spatialStar v) = v := by
  funext i
  cases i with
  | inl i => cases i; rfl
  | inr i => simp [spatialUnstar, spatialStar]

theorem spatialStar_unstar {I R : Type*} [AddCommGroup R] (v : (Unit ⊕ I) → R) :
    spatialStar (spatialUnstar v) = v := by
  funext i
  cases i with
  | inl i => cases i; rfl
  | inr i => simp [spatialUnstar, spatialStar]

theorem spatialUnstar_lipschitz (I : Type*) [Fintype I] :
    LipschitzWith 2 (spatialUnstar (I := I) (R := ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  cases i with
  | inl i =>
    have h := dist_le_pi_dist v w (.inl ())
    change dist (v (.inl ())) (w (.inl ())) ≤ _
    norm_num only [NNReal.coe_ofNat]
    linarith [dist_nonneg (x := v) (y := w)]
  | inr i =>
    have h := dist_sub_sub_le (v (.inr i)) (v (.inl ())) (w (.inr i)) (w (.inl ()))
    have h1 := dist_le_pi_dist v w (.inr i)
    have h0 := dist_le_pi_dist v w (.inl ())
    change dist (v (.inr i) - v (.inl ())) (w (.inr i) - w (.inl ())) ≤ _
    norm_num only [NNReal.coe_ofNat]
    linarith

theorem spatialUnstar_scaled_star {I : Type*} (v : (Unit ⊕ I) → ℤ) (H : ℝ) :
    spatialUnstar (fun i => ((spatialStar v i : ℤ) : ℝ) / H) = fun i => (v i : ℝ) / H := by
  funext i
  cases i with
  | inl i => cases i; rfl
  | inr i => simp [spatialUnstar, spatialStar, Int.cast_add, add_div]

theorem spatialUnstar_residue_star {I : Type*} (v : (Unit ⊕ I) → ℤ) (m : ℕ) :
    spatialUnstar (fun i => ((spatialStar v i : ℤ) : ZMod m)) = integerResidueMap (Unit ⊕ I) m v := by
  funext i
  cases i with
  | inl i => cases i; rfl
  | inr i => simp [spatialUnstar, spatialStar, integerResidueMap]

def spatialStarVertex {I : Type*} : (Unit ⊕ I) → Finset I :=
  Sum.elim (fun _ => ∅) (fun i => {i})

theorem spatialStar_vertex {I R : Type*} [AddCommMonoid R] (v : (Unit ⊕ I) → R) (i : Unit ⊕ I) :
    spatialStar v i = v (.inl ()) + ∑ j ∈ spatialStarVertex i, v (.inr j) := by
  cases i with
  | inl i => cases i; simp [spatialStar, spatialStarVertex]
  | inr i => simp [spatialStar, spatialStarVertex]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedRightInverseMinor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem submatrix_columns_injective_of_det_ne_zero {I J : Type*}
    [Fintype I] [DecidableEq I] (A : Matrix I J ℝ) (p : I → J)
    (hp : (A.submatrix id p).det ≠ 0) : Function.Injective p := by
  intro i j hij
  by_contra hne
  apply hp
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hij])

theorem boundedRightInverse_exists_minor {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (B : Matrix J I ℝ) (hAB : A * B = 1)
    {Q : ℝ} (hQ : 0 < Q) (hB : ∀ j i, |B j i| ≤ Q) :
    ∃ p : I → J, Function.Injective p ∧
      1 / ((Fintype.card (I → J) : ℝ) * Q ^ Fintype.card I) ≤
        |(A.submatrix id p).det| := by
  classical
  have hM : (0 : ℝ) < Fintype.card (I → J) := by exact_mod_cast Fintype.card_pos
  have hpow : 0 < Q ^ Fintype.card I := pow_pos hQ _
  have hsum : 1 ≤ ∑ p : I → J, |(A.submatrix id p).det| * Q ^ Fintype.card I := by
    calc
      1 = |∑ p : I → J, (A.submatrix id p).det * ∏ i, B (p i) i| := by
        rw [← rectangular_det_expansion, hAB, Matrix.det_one, abs_one]
      _ ≤ ∑ p : I → J, |(A.submatrix id p).det * ∏ i, B (p i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul, Finset.abs_prod]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hprod : (∏ i : I, |B (p i) i|) ≤ ∏ _i : I, Q :=
          Finset.prod_le_prod₀ (fun index _ => abs_nonneg (B (p index) index))
            (fun index _ => hB (p index) index)
        simpa only [Finset.prod_const, Finset.card_univ] using hprod
  have hconstant : (∑ _p : I → J, (Fintype.card (I → J) : ℝ)⁻¹) = 1 := by
    simp
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (hconstant.trans_le hsum)
  have hdet : 1 / ((Fintype.card (I → J) : ℝ) * Q ^ Fintype.card I) ≤
      |(A.submatrix id p).det| := by
    have := (div_le_iff₀ hpow).mpr hp
    simpa only [one_div, mul_inv_rev, div_eq_mul_inv, one_mul, mul_comm] using this
  refine ⟨p, submatrix_columns_injective_of_det_ne_zero A p ?_, hdet⟩
  exact abs_pos.mp ((by positivity : 0 <
    1 / ((Fintype.card (I → J) : ℝ) * Q ^ Fintype.card I)).trans_le hdet)

theorem boundedRightInverse_exists_controlled_pivot {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (B : Matrix J I ℝ) (hAB : A * B = 1)
    {H Q : ℝ} (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H)
    (hQ : 0 < Q) (hB : ∀ j i, |B j i| ≤ Q) :
    ∃ p : I → J, Function.Injective p ∧
      (matrixSupCLM (A.submatrix id p)).IsInvertible ∧
      ‖(matrixSupCLM (A.submatrix id p)).inverse‖ ≤
        Fintype.card I * (((Fintype.card I).factorial * H ^ (Fintype.card I - 1)) /
          (1 / ((Fintype.card (I → J) : ℝ) * Q ^ Fintype.card I))) := by
  obtain ⟨p, hp, hd⟩ := boundedRightInverse_exists_minor A B hAB hQ hB
  have hM : (0 : ℝ) < Fintype.card (I → J) := by exact_mod_cast Fintype.card_pos
  refine ⟨p, hp, matrixSupCLM_inverse_norm_le (A.submatrix id p) hH
    (fun i j => hA i (p j)) (by positivity) hd⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.UniformSelectedCoefficientProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ENNReal Classical

theorem pmf_map_injective_cap {X Y : Type*} (p : PMF X) (f : X → Y)
    (hf : Function.Injective f) {C : ℝ≥0∞} (hp : ∀ x, p x ≤ C) (y : Y) :
    p.map f y ≤ C := by
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [pmf_map_injective_at p f hf]
    exact hp x
  · rw [pmf_map_zero_off_range p f y hy]
    exact bot_le

theorem pmf_bind_point_cap {X Y : Type*} (p : PMF X) (q : X → PMF Y)
    {C : ℝ≥0∞} (y : Y) (hq : ∀ x, q x y ≤ C) : p.bind q y ≤ C := by
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' x, p x * C := ENNReal.tsum_le_tsum (fun x => by gcongr; exact hq x)
    _ = C := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem pmf_bind_injective_toReal_cap {X Y Z : Type*} (p : PMF X) (q : PMF Y)
    (f : Y → X → Z) (hf : ∀ y, Function.Injective (f y))
    {C : ℝ} (hC : 0 ≤ C) (hp : ∀ x, (p x).toReal ≤ C) (z : Z) :
    ((q.bind (fun y => p.map (f y))) z).toReal ≤ C := by
  have hp' (x : X) : p x ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
    exact ENNReal.ofReal_le_ofReal (hp x)
  have h := pmf_bind_point_cap q (fun y => p.map (f y)) z
    (fun y => pmf_map_injective_cap p (f y) (hf y) hp' z)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

theorem pmf_map_toReal_indicator {X Y : Type*} [DecidableEq Y] (p : PMF X) (f : X → Y) (y : Y) :
    (p.map f y).toReal = ∑' x, (p x).toReal * (if f x = y then 1 else 0) := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro x
    by_cases h : y = f x
    · simp [h]
    · simp [h, Ne.symm h]
  · intro x
    split_ifs <;> first | exact p.apply_ne_top x | exact ENNReal.zero_ne_top

theorem pmf_point_indicator_norm {X Y : Type*} [DecidableEq Y] (p : PMF X) (f : X → Y) (y : Y) :
    ‖∑' x, ((p x).toReal : ℂ) * (if f x = y then 1 else 0)‖ = (p.map f y).toReal := by
  calc
    _ = ‖((∑' x, (p x).toReal * (if f x = y then 1 else 0) : ℝ) : ℂ)‖ := by
      simp only [Complex.ofReal_tsum, Complex.ofReal_mul, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
    _ = _ := by rw [← pmf_map_toReal_indicator, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def baseArrayJoin {K I X : Type*} (tail : K × I → X) (base : I → X) : Option K × I → X :=
  fun z => match z.1 with | none => base z.2 | some k => tail (k,z.2)

theorem baseArrayJoin_injective {K I X : Type*} (tail : K × I → X) :
    Function.Injective (baseArrayJoin tail) := by
  intro b c he
  funext i
  exact congrFun he (none,i)

theorem baseArrayJoin_eta {K I X : Type*} (z : Option K × I → X) :
    baseArrayJoin (fun k => z (some k.1,k.2)) (fun i => z (none,i)) = z := by
  funext k
  rcases k with ⟨k,i⟩
  cases k <;> rfl

theorem independentProductPMF_base_split {K I X : Type*} [Fintype K] [Fintype I]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Option K × I → PMF X) :
    independentProductPMF p =
      (independentProductPMF (fun k : K × I => p (some k.1,k.2))).bind
        (fun tail => (independentProductPMF (fun i => p (none,i))).map (baseArrayJoin tail)) := by
  ext z
  let tail := fun k : K × I => z (some k.1,k.2)
  let base := fun i : I => z (none,i)
  have hz : baseArrayJoin tail base = z := baseArrayJoin_eta z
  rw [← hz, PMF.bind_apply, tsum_eq_single tail]
  · rw [pmf_map_injective_at _ _ (baseArrayJoin_injective tail)]
    simp only [independentProductPMF_apply, Fintype.prod_prod_type, Fintype.prod_option, baseArrayJoin]
    exact mul_comm _ _
  · intro other hother
    have hr : baseArrayJoin tail base ∉ Set.range (baseArrayJoin other) := by
      rintro ⟨b, he⟩
      apply hother
      funext k
      exact congrFun he (some k.1,k.2)
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

theorem independentProductPMF_base_cap {K I X Y : Type*} [Fintype K] [Fintype I]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Option K × I → PMF X) (f : (Option K × I → X) → Y)
    (hf : ∀ tail, Function.Injective (fun base => f (baseArrayJoin tail base)))
    (C : I → ℝ) (hC : ∀ i, 0 ≤ C i) (hp : ∀ i x, (p (none,i) x).toReal ≤ C i) (y : Y) :
    ((independentProductPMF p).map f y).toReal ≤ ∏ i, C i := by
  rw [independentProductPMF_base_split, PMF.map_bind]
  simp_rw [PMF.map_comp]
  apply pmf_bind_injective_toReal_cap _ _ _ hf (Finset.prod_nonneg (fun i _ => hC i))
  intro base
  rw [independentProductPMF_toReal]
  exact Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) (fun i _ => hp i (base i))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

abbrev SelectedCoefficientComplement {A J : Type*} (e : A ↪ J) :=
  {j : J // j ∉ Set.range e}

noncomputable def selectedCoefficientComplementFill {A J X : Type*}
    (e : A ↪ J) (x0 : X) (tail : SelectedCoefficientComplement e → X) : J → X :=
  Function.extend Subtype.val tail (fun _ => x0)

noncomputable def selectedCoefficientJoin {A J X : Type*}
    (e : A ↪ J) (x0 : X) (tail : SelectedCoefficientComplement e → X)
    (selected : A → X) : J → X :=
  Function.extend e selected (selectedCoefficientComplementFill e x0 tail)

@[simp] theorem selectedCoefficientJoin_selected {A J X : Type*}
    (e : A ↪ J) (x0 : X) (tail : SelectedCoefficientComplement e → X)
    (selected : A → X) (a : A) :
    selectedCoefficientJoin e x0 tail selected (e a) = selected a :=
  e.injective.extend_apply _ _ _

@[simp] theorem selectedCoefficientJoin_complement {A J X : Type*}
    (e : A ↪ J) (x0 : X) (tail : SelectedCoefficientComplement e → X)
    (selected : A → X) (k : SelectedCoefficientComplement e) :
    selectedCoefficientJoin e x0 tail selected k.val = tail k := by
  rw [selectedCoefficientJoin, Function.extend_apply' _ _ _ k.property]
  exact Subtype.val_injective.extend_apply _ _ k

theorem selectedCoefficientJoin_injective {A J X : Type*}
    (e : A ↪ J) (x0 : X) (tail : SelectedCoefficientComplement e → X) :
    Function.Injective (selectedCoefficientJoin e x0 tail) := by
  intro b c he
  funext a
  have h := congrFun he (e a)
  simpa only [selectedCoefficientJoin_selected] using h

theorem selectedCoefficientJoin_eta {A J X : Type*}
    (e : A ↪ J) (x0 : X) (z : J → X) :
    selectedCoefficientJoin e x0 (fun k => z k.val) (fun a => z (e a)) = z := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hj
    exact selectedCoefficientJoin_selected e x0 _ _ a
  · exact selectedCoefficientJoin_complement e x0 _ _ ⟨j, hj⟩

theorem prod_selected_complement {A J M : Type*} [Fintype A] [Fintype J]
    [CommMonoid M] (e : A ↪ J) (f : J → M) :
    (∏ j, f j) = (∏ k : SelectedCoefficientComplement e, f k.val) * ∏ a, f (e a) := by
  let : Fintype {j : J // j ∈ Set.range e} := Subtype.fintype (fun j => j ∈ Set.range e)
  have he : (∏ a, f (e a)) = ∏ k : {j : J // j ∈ Set.range e}, f k.val :=
    Fintype.prod_equiv (Equiv.ofInjective e e.injective) _ _ (fun _ => rfl)
  rw [he, mul_comm]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ Set.range e) f).symm

theorem independentProductPMF_selected_split {A J X : Type*}
    [Fintype A] [Fintype J] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : A ↪ J) (x0 : X) (p : J → PMF X) :
    independentProductPMF p =
      (independentProductPMF (fun k : SelectedCoefficientComplement e => p k.val)).bind
        (fun tail => (independentProductPMF (fun a => p (e a))).map
          (selectedCoefficientJoin e x0 tail)) := by
  ext z
  let tail := fun k : SelectedCoefficientComplement e => z k.val
  let selected := fun a : A => z (e a)
  have hz : selectedCoefficientJoin e x0 tail selected = z :=
    selectedCoefficientJoin_eta e x0 z
  rw [← hz, PMF.bind_apply, tsum_eq_single tail]
  · rw [pmf_map_injective_at _ _ (selectedCoefficientJoin_injective e x0 tail)]
    simp only [independentProductPMF_apply]
    rw [prod_selected_complement e]
    simp only [selectedCoefficientJoin_complement, selectedCoefficientJoin_selected]
  · intro other hother
    have hr : selectedCoefficientJoin e x0 tail selected ∉
        Set.range (selectedCoefficientJoin e x0 other) := by
      rintro ⟨b, he⟩
      apply hother
      funext k
      have h := congrFun he k.val
      simpa only [selectedCoefficientJoin_complement] using h
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem independentProductPMF_uniform {J X : Type*}
    [Fintype J] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    independentProductPMF (fun _ : J => PMF.uniformOnFinite X) =
      PMF.uniformOnFinite (J → X) := by
  ext x
  simp only [independentProductPMF_apply, PMF.uniformOnFinite_apply,
    Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

theorem uniformOfFintype_selected_split {A J X : Type*}
    [Fintype A] [Fintype J] [Fintype X] [Nonempty X]
    (e : A ↪ J) (x0 : X) :
    PMF.uniformOnFinite (J → X) =
      (PMF.uniformOnFinite (SelectedCoefficientComplement e → X)).bind
        (fun tail => (PMF.uniformOnFinite (A → X)).map
          (selectedCoefficientJoin e x0 tail)) := by
  let : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have h := independentProductPMF_selected_split e x0 (fun _ => PMF.uniformOnFinite X)
  simp only [independentProductPMF_uniform] at h
  convert h using 1
  congr 1
  congr 1
  exact Subsingleton.elim _ _

theorem uniformZMod_selected_split {A J : Type*}
    [Fintype A] [Fintype J] (N : ℕ) [NeZero N] (e : A ↪ J) :
    PMF.uniformOnFinite (J → ZMod N) =
      (PMF.uniformOnFinite (SelectedCoefficientComplement e → ZMod N)).bind
        (fun tail => (PMF.uniformOnFinite (A → ZMod N)).map
          (selectedCoefficientJoin e (0 : ZMod N) tail)) :=
  uniformOfFintype_selected_split e 0

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedLoweringGroup
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem weightedSupportLT_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLT w d) : p ∈ weightedSupportLT w e :=
  fun _ ha => lt_of_lt_of_le (hp ha) hde

theorem weightedSupportLT_le {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLT w d) : p ∈ weightedSupportLE w d :=
  fun _ ha => le_of_lt (show _ < d from hp ha)

theorem weightedSupportLT_succ_le {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLT w (d + 1)) : p ∈ weightedSupportLE w d :=
  fun _ ha => Nat.lt_succ_iff.mp (hp ha)

theorem weightedSupportLT_zero_eq {w : σ → ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLT w 0) : p = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro a
  by_contra ha
  exact Nat.not_lt_zero _ (hp (MvPolynomial.mem_support_iff.mpr ha))

theorem weightedLowering_preserves_degree (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    F p ∈ weightedSupportLE w d := by
  rw [MvPolynomial.aeval_unique F]
  apply weightedSupportLE_aeval w w _ _ hp
  intro i
  simpa only [sub_add_cancel, Function.comp_apply] using (weightedSupportLE w (w i)).add_mem
    (weightedSupportLT_le (hF i)) (weightedSupportLE_X w i)

theorem weightedLowering_mul_bounds (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (p q : MvPolynomial σ R) (d e : ℕ)
    (hp : p ∈ weightedSupportLE w d)
    (hFp : F p ∈ weightedSupportLE w d) (hFq : F q ∈ weightedSupportLE w e)
    (hdp : F p - p ∈ weightedSupportLT w d)
    (hdq : F q - q ∈ weightedSupportLT w e) :
    F (p * q) ∈ weightedSupportLE w (d + e) ∧
      F (p * q) - p * q ∈ weightedSupportLT w (d + e) := by
  refine ⟨by rw [map_mul]; exact weightedSupportLE_mul hFp hFq, ?_⟩
  rw [map_mul, show F p * F q - p * q = (F p - p) * F q + p * (F q - q) by ring]
  exact (weightedSupportLT w (d + e)).add_mem (weightedSupportLT_mul_LE hdp hFq)
    (weightedSupportLE_mul_LT hp hdq)

theorem weightedLowering_monomial_one (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) (a : σ →₀ ℕ) :
    F (monomial a 1) - monomial a 1 ∈ weightedSupportLT w (Finsupp.weight w a) := by
  classical
  have hsingle (i : σ) (n : ℕ) :
      F (monomial (Finsupp.single i n) 1) - monomial (Finsupp.single i n) 1 ∈
        weightedSupportLT w (n * w i) := by
    induction n with
    | zero =>
        simp only [Finsupp.single_zero, zero_mul]
        change F 1 - 1 ∈ _
        rw [map_one, sub_self]
        exact Submodule.zero_mem _
    | succ n ih =>
        have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
        simp only [Finsupp.weight_single, smul_eq_mul] at hp
        have hh := weightedLowering_mul_bounds w F (monomial (Finsupp.single i n) 1)
          (X i) (n * w i) (w i) hp (weightedLowering_preserves_degree w F hF hp)
          (weightedLowering_preserves_degree w F hF (weightedSupportLE_X w i)) ih (hF i)
        simpa only [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, Nat.succ_mul]
          using hh.2
  induction a using Finsupp.induction with
  | zero =>
      change F 1 - 1 ∈ weightedSupportLT w 0
      rw [map_one, sub_self]
      exact Submodule.zero_mem _
  | @single_add i n a hi hn ih =>
      have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
      have hq := weightedSupportLE_monomial w a (1 : R)
      have hh := weightedLowering_mul_bounds w F (monomial (Finsupp.single i n) 1)
        (monomial a 1) (Finsupp.weight w (Finsupp.single i n)) (Finsupp.weight w a)
        hp (weightedLowering_preserves_degree w F hF hp)
        (weightedLowering_preserves_degree w F hF hq)
        (by simpa only [Finsupp.weight_single, smul_eq_mul] using hsingle i n) ih
      simpa only [monomial_mul_monomial, one_mul, map_add] using hh.2

theorem weightedLowering_monomial (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) (a : σ →₀ ℕ) (r : R) :
    F (monomial a r) - monomial a r ∈ weightedSupportLT w (Finsupp.weight w a) := by
  have hc : F (C r) = C r := F.commutes r
  have hm : C r * monomial a (1 : R) = monomial a r := by
    change monomial 0 r * monomial a 1 = monomial a r
    rw [monomial_mul_monomial, zero_add, mul_one]
  rw [← hm, map_mul, hc, ← mul_sub]
  simpa only [zero_add] using weightedSupportLE_mul_LT (weightedSupportLE_C w 0 r)
    (weightedLowering_monomial_one w F hF a)

theorem weightedLowering_difference (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    F p - p ∈ weightedSupportLT w d := by
  classical
  change (F.toLinearMap - (LinearMap.id : Module.End R (MvPolynomial σ R))) p ∈
    weightedSupportLT w d
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLT w d).sum_mem
  intro a ha
  exact weightedSupportLT_mono (hp ha) (weightedLowering_monomial w F hF a (p.coeff a))

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialHomDifference
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) : Module.End R (MvPolynomial σ R) :=
  F.toLinearMap - LinearMap.id

theorem polynomialHomDifference_pow_eq_zero (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) :
    (polynomialHomDifference F ^ (d + 1)) p = 0 := by
  induction d generalizing p with
  | zero =>
      rw [pow_one]
      exact weightedSupportLT_zero_eq (weightedLowering_difference w F hF hp)
  | succ d ih =>
      rw [pow_succ, Module.End.mul_apply]
      exact ih (weightedSupportLT_succ_le (weightedLowering_difference w F hF hp))

theorem weightedLowering_eq_zero_of_degree (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) (hz : F p = 0) :
    p = 0 := by
  induction d generalizing p with
  | zero =>
      have h := weightedLowering_difference w F hF hp
      rw [hz, zero_sub] at h
      exact neg_eq_zero.mp (weightedSupportLT_zero_eq h)
  | succ d ih =>
      have h := weightedLowering_difference w F hF hp
      rw [hz, zero_sub] at h
      have hlow : p ∈ weightedSupportLT w (d + 1) := by
        simpa only [neg_neg] using (weightedSupportLT w (d + 1)).neg_mem h
      exact ih (weightedSupportLT_succ_le hlow) hz

theorem weightedLowering_injective (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) : Function.Injective F := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply weightedLowering_eq_zero_of_degree w F hF
    ((mem_weightedSupportLE_iff w ((p - q).weightedTotalDegree w) (p - q)).mpr le_rfl)
  rw [map_sub, hpq, sub_self]

theorem weightedLowering_preimage_degree (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) :
    ∃ q, q ∈ weightedSupportLE w d ∧ F q = p := by
  induction d generalizing p with
  | zero =>
      exact ⟨p, hp, sub_eq_zero.mp (weightedSupportLT_zero_eq
        (weightedLowering_difference w F hF hp))⟩
  | succ d ih =>
      have hdiff := weightedSupportLT_succ_le (weightedLowering_difference w F hF hp)
      obtain ⟨q, hq, heq⟩ := ih hdiff
      refine ⟨p - q, (weightedSupportLE w (d + 1)).sub_mem hp
        (weightedSupportLE_mono (Nat.le_succ d) hq), ?_⟩
      rw [map_sub, heq]
      abel

theorem weightedLowering_bijective (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) : Function.Bijective F := by
  refine ⟨weightedLowering_injective w F hF, ?_⟩
  intro p
  obtain ⟨q, _, hq⟩ := weightedLowering_preimage_degree w F hF
    ((mem_weightedSupportLE_iff w (p.weightedTotalDegree w) p).mpr le_rfl)
  exact ⟨q, hq⟩

noncomputable def weightedLoweringEquiv (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofBijective F (weightedLowering_bijective w F hF)

theorem weightedLoweringEquiv_apply (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) (p : MvPolynomial σ R) :
    weightedLoweringEquiv w F hF p = F p := rfl

theorem weightedLoweringEquiv_inverse_degree (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i))
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) :
    (weightedLoweringEquiv w F hF).symm p ∈ weightedSupportLE w d := by
  obtain ⟨q, hq, heq⟩ := weightedLowering_preimage_degree w F hF hp
  have he : weightedLoweringEquiv w F hF q = p := heq
  rw [← he, AlgEquiv.symm_apply_apply]
  exact hq

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

def weightedLoweringSubgroup (w : σ → ℕ) :
    Subgroup (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  carrier := {e | ∀ i, e (X i) - X i ∈ weightedSupportLT w (w i)}
  one_mem' := by
    intro i
    change X i - X i ∈ weightedSupportLT w (w i)
    rw [sub_self]
    exact Submodule.zero_mem _
  mul_mem' := by
    intro e f he hf i
    have hp := weightedLowering_preserves_degree w f.toAlgHom hf (weightedSupportLE_X w i)
    have h := weightedLowering_difference w e.toAlgHom he hp
    change e (f (X i)) - f (X i) ∈ weightedSupportLT w (w i) at h
    change e (f (X i)) - X i ∈ weightedSupportLT w (w i)
    simpa only [sub_add_sub_cancel] using (weightedSupportLT w (w i)).add_mem h (hf i)
  inv_mem' := by
    intro e he i
    obtain ⟨q, hq, hqe⟩ := weightedLowering_preimage_degree w e.toAlgHom he
      (weightedSupportLE_X w i)
    change e q = X i at hqe
    have heq : e.symm (X i) = q := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hqe.symm
    change e.symm (X i) - X i ∈ weightedSupportLT w (w i)
    rw [heq]
    have h := weightedLowering_difference w e.toAlgHom he hq
    change e q - q ∈ weightedSupportLT w (w i) at h
    rw [hqe] at h
    simpa only [neg_sub] using (weightedSupportLT w (w i)).neg_mem h

abbrev WeightedLoweringAut (w : σ → ℕ) (R : Type*) [CommRing R] :=
  ↥(weightedLoweringSubgroup (R := R) w)

theorem weightedLoweringEquiv_mem (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) :
    weightedLoweringEquiv w F hF ∈ weightedLoweringSubgroup w := hF

noncomputable def WeightedLoweringAut.ofHom (w : σ → ℕ)
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (hF : ∀ i, F (X i) - X i ∈ weightedSupportLT w (w i)) : WeightedLoweringAut w R :=
  ⟨weightedLoweringEquiv w F hF, weightedLoweringEquiv_mem w F hF⟩

theorem WeightedLoweringAut.preserves_degree {w : σ → ℕ} (e : WeightedLoweringAut w R)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) :
    e.val p ∈ weightedSupportLE w d :=
  weightedLowering_preserves_degree w e.val.toAlgHom e.property hp

theorem WeightedLoweringAut.difference_lower {w : σ → ℕ} (e : WeightedLoweringAut w R)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ weightedSupportLE w d) :
    e.val p - p ∈ weightedSupportLT w d :=
  weightedLowering_difference w e.val.toAlgHom e.property hp

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearCoefficientMap
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

noncomputable def mapPolynomialCoefficients {I R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (L : S →ₗ[R] R) (P : MvPolynomial I S) : MvPolynomial I R :=
  ∑ d ∈ P.support, monomial d (L (P.coeff d))

theorem mapPolynomialCoefficients_coeff {I R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (L : S →ₗ[R] R) (P : MvPolynomial I S) (d : I →₀ ℕ) :
    (mapPolynomialCoefficients L P).coeff d = L (P.coeff d) := by
  by_cases hd : d ∈ P.support
  · simp [mapPolynomialCoefficients, coeff_monomial, hd]
  · simp [mapPolynomialCoefficients, coeff_monomial, hd, notMem_support_iff.mp hd]

theorem mapPolynomialCoefficients_degree {I R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (L : S →ₗ[R] R) (P : MvPolynomial I S) :
    (mapPolynomialCoefficients L P).totalDegree ≤ P.totalDegree := by
  unfold mapPolynomialCoefficients
  apply totalDegree_finsetSum_le
  intro d hd
  exact (totalDegree_monomial_le d _).trans (le_totalDegree hd)

theorem mapPolynomialCoefficients_eval {I R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (L : S →ₗ[R] R) (P : MvPolynomial I S) (x : I → R) :
    eval x (mapPolynomialCoefficients L P) = L (eval (fun i => algebraMap R S (x i)) P) := by
  unfold mapPolynomialCoefficients
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro d _
  have he : P.coeff d * d.prod (fun i n => (algebraMap R S) (x i) ^ n) =
      (d.prod (fun i n => x i ^ n)) • P.coeff d := by
    simp only [Finsupp.prod, Algebra.smul_def, map_prod, map_pow]
    exact mul_comm _ _
  rw [he, map_smul, smul_eq_mul, mul_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarExtensionSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem aeval_polynomial_totalDegree_le {I J R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : MvPolynomial I R) (f : I → MvPolynomial J S) {d e : ℕ}
    (hP : P.totalDegree ≤ d) (hf : ∀ i, (f i).totalDegree ≤ e) :
    (aeval f P).totalDegree ≤ d * e := by
  rw [aeval_def, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  apply (totalDegree_mul _ _).trans
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * e := Finset.sum_le_sum (fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i)))
    _ = (a.sum fun _ n => n) * e := by rw [← Finset.sum_mul]; rfl
    _ ≤ d * e := Nat.mul_le_mul_right _ ((le_totalDegree ha).trans hP)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedSupportDropRename
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def weightedSupportDrop (w : σ → ℕ) (n r : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {a | Finsupp.weight w a + r ≤ n}

theorem mem_weightedSupportDrop_iff (w : σ → ℕ) (n r : ℕ) (P : MvPolynomial σ R) :
    P ∈ weightedSupportDrop w n r ↔ ∀ a ∈ P.support, Finsupp.weight w a + r ≤ n := Iff.rfl

theorem weightedSupportDrop_zero (w : σ → ℕ) (n : ℕ) :
    weightedSupportDrop (R := R) w n 0 = weightedSupportLE w n := by
  ext P
  simp only [mem_weightedSupportDrop_iff, Nat.add_zero]
  rfl

theorem weightedSupportDrop_one (w : σ → ℕ) (n : ℕ) :
    weightedSupportDrop (R := R) w n 1 = weightedSupportLT w n := by
  ext P
  simp only [mem_weightedSupportDrop_iff, Nat.add_one_le_iff]
  rfl

theorem weightedSupportDrop_mono {w : σ → ℕ} {n m r : ℕ} {P : MvPolynomial σ R}
    (hnm : n ≤ m) (hP : P ∈ weightedSupportDrop w n r) : P ∈ weightedSupportDrop w m r :=
  fun _ ha => (hP ha).trans hnm

theorem weightedSupportDrop_antitone {w : σ → ℕ} {n r s : ℕ} {P : MvPolynomial σ R}
    (hrs : r ≤ s) (hP : P ∈ weightedSupportDrop w n s) : P ∈ weightedSupportDrop w n r := by
  intro a ha
  change Finsupp.weight w a + r ≤ n
  exact (Nat.add_le_add_left hrs _).trans (hP ha)

theorem weightedSupportDrop_le {w : σ → ℕ} {n r : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ weightedSupportDrop w n r) : P ∈ weightedSupportLE w n := by
  rw [← weightedSupportDrop_zero]
  exact weightedSupportDrop_antitone (Nat.zero_le _) hP

theorem weightedSupportDrop_eq_zero {w : σ → ℕ} {n r : ℕ} {P : MvPolynomial σ R}
    (hnr : n < r) (hP : P ∈ weightedSupportDrop w n r) : P = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro a
  by_contra ha
  have h : Finsupp.weight w a + r ≤ n := hP (MvPolynomial.mem_support_iff.mpr ha)
  omega

theorem weightedSupportDrop_mul {w : σ → ℕ} {d e r s : ℕ} {P Q : MvPolynomial σ R}
    (hP : P ∈ weightedSupportDrop w d r) (hQ : Q ∈ weightedSupportDrop w e s) :
    P * Q ∈ weightedSupportDrop w (d + e) (r + s) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q ha)
  have h1 : Finsupp.weight w b + r ≤ d := hP hb
  have h2 : Finsupp.weight w c + s ≤ e := hQ hc
  change Finsupp.weight w (b + c) + (r + s) ≤ d + e
  rw [map_add]
  omega

theorem weightedSupportDrop_mul_LE {w : σ → ℕ} {d e r : ℕ} {P Q : MvPolynomial σ R}
    (hP : P ∈ weightedSupportDrop w d r) (hQ : Q ∈ weightedSupportLE w e) :
    P * Q ∈ weightedSupportDrop w (d + e) r := by
  rw [← weightedSupportDrop_zero] at hQ
  simpa only [Nat.add_zero] using weightedSupportDrop_mul hP hQ

theorem weightedSupportLE_mul_drop {w : σ → ℕ} {d e r : ℕ} {P Q : MvPolynomial σ R}
    (hP : P ∈ weightedSupportLE w d) (hQ : Q ∈ weightedSupportDrop w e r) :
    P * Q ∈ weightedSupportDrop w (d + e) r := by
  rw [mul_comm, Nat.add_comm d e]
  exact weightedSupportDrop_mul_LE hQ hP

end Erdos3


namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportDrop_rename {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → τ) (hf : ∀ i, v (f i) = w i)
    {n r : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ weightedSupportDrop w n r) :
    rename f P ∈ weightedSupportDrop v n r := by
  classical
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have hweight : Finsupp.weight v (Finsupp.mapDomain f b) = Finsupp.weight w b := by
    change Finsupp.linearCombination ℕ v (Finsupp.mapDomain f b) =
      Finsupp.linearCombination ℕ w b
    rw [Finsupp.linearCombination_mapDomain]
    congr 2
    exact funext hf
  change Finsupp.weight v (Finsupp.mapDomain f b) + r ≤ n
  rw [hweight]
  exact hP hb

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedDerivationDrop
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem weightedDerivation_mul (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (P Q : MvPolynomial σ R) (d e k : ℕ)
    (hP : P ∈ weightedSupportLE w d) (hQ : Q ∈ weightedSupportLE w e)
    (hDP : D P ∈ weightedSupportDrop w d k) (hDQ : D Q ∈ weightedSupportDrop w e k) :
    D (P * Q) ∈ weightedSupportDrop w (d + e) k := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  apply (weightedSupportDrop w (d + e) k).add_mem (weightedSupportLE_mul_drop hP hDQ)
  simpa only [Nat.add_comm e d] using weightedSupportLE_mul_drop hQ hDP

theorem weightedDerivation_monomial_one (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (k : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k) (a : σ →₀ ℕ) :
    D (monomial a 1) ∈ weightedSupportDrop w (Finsupp.weight w a) k := by
  classical
  have hsingle (i : σ) (n : ℕ) :
      D (monomial (Finsupp.single i n) 1) ∈ weightedSupportDrop w (n * w i) k := by
    induction n with
    | zero =>
        simp only [Finsupp.single_zero, zero_mul]
        change D 1 ∈ _
        rw [D.map_one_eq_zero]
        exact Submodule.zero_mem _
    | succ n ih =>
        have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
        simp only [Finsupp.weight_single, smul_eq_mul] at hp
        have hh := weightedDerivation_mul w D (monomial (Finsupp.single i n) 1)
          (X i) (n * w i) (w i) k hp (weightedSupportLE_X w i) ih (hD i)
        simpa only [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, Nat.succ_mul]
          using hh
  induction a using Finsupp.induction with
  | zero =>
      change D 1 ∈ weightedSupportDrop w 0 k
      rw [D.map_one_eq_zero]
      exact Submodule.zero_mem _
  | @single_add i n a hi hn ih =>
      have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
      have hq := weightedSupportLE_monomial w a (1 : R)
      have hh := weightedDerivation_mul w D (monomial (Finsupp.single i n) 1)
        (monomial a 1) (Finsupp.weight w (Finsupp.single i n)) (Finsupp.weight w a) k hp hq
        (by simpa only [Finsupp.weight_single, smul_eq_mul] using hsingle i n) ih
      simpa only [monomial_mul_monomial, one_mul, map_add] using hh

theorem weightedDerivation_monomial (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (k : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k) (a : σ →₀ ℕ) (c : R) :
    D (monomial a c) ∈ weightedSupportDrop w (Finsupp.weight w a) k := by
  have hm : C c * monomial a (1 : R) = monomial a c := by
    change monomial 0 c * monomial a 1 = monomial a c
    rw [monomial_mul_monomial, zero_add, mul_one]
  rw [← hm, D.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]
  simpa only [zero_add] using weightedSupportLE_mul_drop (weightedSupportLE_C w 0 c)
    (weightedDerivation_monomial_one w D k hD a)

theorem weightedDerivation_apply (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (k : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k)
    {n r : ℕ} {P : MvPolynomial σ R} (hP : P ∈ weightedSupportDrop w n r) :
    D P ∈ weightedSupportDrop w n (r + k) := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportDrop w n (r + k)).sum_mem
  intro a ha
  have hm := weightedDerivation_monomial w D k hD a (P.coeff a)
  intro b hb
  have h1 : Finsupp.weight w b + k ≤ Finsupp.weight w a := hm hb
  have h2 : Finsupp.weight w a + r ≤ n := hP ha
  change Finsupp.weight w b + (r + k) ≤ n
  omega

theorem weightedDerivation_apply_le (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (k : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k)
    {n : ℕ} {P : MvPolynomial σ R} (hP : P ∈ weightedSupportLE w n) :
    D P ∈ weightedSupportDrop w n k := by
  rw [← weightedSupportDrop_zero] at hP
  simpa only [Nat.zero_add] using weightedDerivation_apply w D k hD hP

theorem weightedDerivation_bracket (w : σ → ℕ)
    (D E : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (a b : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) a)
    (hE : ∀ i, E (X i) ∈ weightedSupportDrop w (w i) b) (i : σ) :
    ⁅D, E⁆ (X i) ∈ weightedSupportDrop w (w i) (a + b) := by
  rw [Derivation.commutator_apply]
  apply (weightedSupportDrop w (w i) (a + b)).sub_mem
  · simpa only [Nat.add_comm b a] using weightedDerivation_apply w D a hD (hE i)
  · exact weightedDerivation_apply w E b hE (hD i)

theorem weightedDerivation_pow (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (k : ℕ)
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) k)
    {n r : ℕ} {P : MvPolynomial σ R} (hP : P ∈ weightedSupportDrop w n r) (m : ℕ) :
    (D.toLinearMap ^ m) P ∈ weightedSupportDrop w n (r + m * k) := by
  induction m with
  | zero => simpa only [pow_zero, Module.End.one_apply, Nat.zero_mul, Nat.add_zero] using hP
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      change D ((D.toLinearMap ^ m) P) ∈ weightedSupportDrop w n (r + (m + 1) * k)
      simpa only [Nat.succ_mul, Nat.add_assoc] using weightedDerivation_apply w D k hD ih

theorem weightedDerivation_pow_eq_zero (w : σ → ℕ)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hD : ∀ i, D (X i) ∈ weightedSupportDrop w (w i) 1)
    {n : ℕ} {P : MvPolynomial σ R} (hP : P ∈ weightedSupportLE w n) :
    (D.toLinearMap ^ (n + 1)) P = 0 := by
  rw [← weightedSupportDrop_zero] at hP
  have h := weightedDerivation_pow w D 1 hD hP (n + 1)
  simp only [Nat.mul_one, Nat.zero_add] at h
  exact weightedSupportDrop_eq_zero (Nat.lt_succ_self n) h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTranslationSeries
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*}

noncomputable def polynomialExponentialPath (x : σ → ℚ) (P : MvPolynomial σ ℚ) :
    Polynomial (MvPolynomial σ ℚ) :=
  polynomialPrimitive (polynomialTranslationPath x P)

@[simp] theorem polynomialExponentialPath_derivative (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (polynomialExponentialPath x P).derivative = polynomialTranslationPath x P :=
  polynomialPrimitive_derivative _

@[simp] theorem polynomialExponentialPath_eval_zero (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) : (polynomialExponentialPath x P).eval 0 = 0 :=
  polynomialPrimitive_eval_zero _

theorem polynomialExponentialPath_unique (x : σ → ℚ) (P : MvPolynomial σ ℚ)
    {F : Polynomial (MvPolynomial σ ℚ)}
    (hderiv : F.derivative = polynomialTranslationPath x P) (hzero : F.eval 0 = 0) :
    polynomialExponentialPath x P = F :=
  polynomialPrimitive_unique hderiv hzero

theorem polynomialExponentialPath_potential [Fintype σ] (x : σ → ℚ)
    (V : MvPolynomial σ ℚ) :
    polynomialExponentialPath x (scalarDirectionalDerivative x V) =
      Polynomial.C V - polynomialTranslationPath x V := by
  apply polynomialExponentialPath_unique
  · rw [Polynomial.derivative_sub, Polynomial.derivative_C,
      polynomialTranslationPath_derivative, zero_sub, neg_neg]
  · simp

theorem polynomialExponentialPath_eval_potential [Fintype σ] (x : σ → ℚ)
    (V : MvPolynomial σ ℚ) (t : ℚ) :
    (polynomialExponentialPath x (scalarDirectionalDerivative x V)).eval (C t) =
      V - polynomialTranslate (fun i => -(t * x i)) V := by
  rw [polynomialExponentialPath_potential, Polynomial.eval_sub, Polynomial.eval_C,
    polynomialTranslationPath_eval]

noncomputable def polynomialExponentialCoordinate (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  (polynomialExponentialPath x P).eval 1

theorem polynomialExponentialCoordinate_formula (x : σ → ℚ) (P : MvPolynomial σ ℚ) :
    polynomialExponentialCoordinate x P =
      ∑ n ∈ (polynomialTranslationPath x P).support,
        (((n + 1 : ℕ) : ℚ)⁻¹ • (polynomialTranslationPath x P).coeff n) := by
  classical
  simp only [polynomialExponentialCoordinate, polynomialExponentialPath,
    polynomialPrimitive, Polynomial.sum_def, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, one_pow, mul_one]

theorem polynomialExponentialCoordinate_potential [Fintype σ] (x : σ → ℚ)
    (V : MvPolynomial σ ℚ) :
    polynomialExponentialCoordinate x (scalarDirectionalDerivative x V) =
      V - polynomialTranslate (-x) V := by
  have h := polynomialExponentialPath_eval_potential x V 1
  have hx : (fun i => -(1 * x i)) = -x := by funext i; simp
  rw [map_one, hx] at h
  exact h

theorem weightedPolynomialPotential_exponentialCoordinate [Fintype σ]
    (w : σ → ℕ) {d : ℕ} (hd : 0 < d) (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (hclosed : ∀ i j, pderiv i (P j) = pderiv j (P i)) (x : σ → ℚ) :
    polynomialExponentialCoordinate x (∑ i, x i • P i) =
      weightedPolynomialPotential w d P -
        polynomialTranslate (-x) (weightedPolynomialPotential w d P) := by
  have h := polynomialExponentialCoordinate_potential x (weightedPolynomialPotential w d P)
  simpa only [scalarDirectionalDerivative_apply,
    weightedPolynomialPotential_pderiv w hd P hweight hhom hclosed] using h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

@[simp] theorem polynomialTranslationPath_zero (P : MvPolynomial σ ℚ) :
    polynomialTranslationPath (0 : σ → ℚ) P = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

@[simp] theorem polynomialExponentialPath_C (x : σ → ℚ) (c : ℚ) :
    polynomialExponentialPath x (C c) = Polynomial.C (C c) * Polynomial.X := by
  apply polynomialExponentialPath_unique <;> simp

@[simp] theorem polynomialExponentialPath_zero (P : MvPolynomial σ ℚ) :
    polynomialExponentialPath (0 : σ → ℚ) P = Polynomial.C P * Polynomial.X := by
  apply polynomialExponentialPath_unique <;> simp

@[simp] theorem polynomialExponentialCoordinate_C (x : σ → ℚ) (c : ℚ) :
    polynomialExponentialCoordinate x (C c) = C c := by
  simp [polynomialExponentialCoordinate]

@[simp] theorem polynomialExponentialCoordinate_zero (P : MvPolynomial σ ℚ) :
    polynomialExponentialCoordinate (0 : σ → ℚ) P = P := by
  simp [polynomialExponentialCoordinate]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem polynomialTranslationPath_translate_reflection (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (polynomialTranslationPath x P).map (polynomialTranslate x).toRingHom =
      (polynomialTranslationPath (-x) P).comp (1 - Polynomial.X) := by
  have hX (i : σ) :
      (polynomialTranslationPath x (X i)).map (polynomialTranslate x).toRingHom =
      (polynomialTranslationPath (-x) (X i)).comp (1 - Polynomial.X) := by
    simp only [polynomialTranslationPath_X, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      polynomialTranslate_X, polynomialTranslate_C, Polynomial.sub_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Pi.neg_apply,
      map_neg, map_add, Polynomial.neg_comp]
    ring
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.mul_comp, hp, hX]


theorem polynomialExponentialPath_translate_reflection (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (polynomialExponentialPath x P).map (polynomialTranslate x).toRingHom =
      Polynomial.C (polynomialExponentialCoordinate (-x) P) -
        (polynomialExponentialPath (-x) P).comp (1 - Polynomial.X) := by
  apply polynomial_eq_of_derivative_of_eval_zero
  · rw [Polynomial.derivative_map, polynomialExponentialPath_derivative,
      polynomialTranslationPath_translate_reflection, Polynomial.derivative_sub,
      Polynomial.derivative_C, Polynomial.derivative_comp_one_sub_X,
      polynomialExponentialPath_derivative, zero_sub, neg_neg]
  · have hz := Polynomial.eval_map_apply (p := polynomialExponentialPath x P)
        (polynomialTranslate x).toRingHom 0
    simp only [map_zero, polynomialExponentialPath_eval_zero] at hz
    rw [hz]
    simp [polynomialExponentialCoordinate, Polynomial.eval_comp]

theorem polynomialTranslate_exponentialCoordinate (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    polynomialTranslate x (polynomialExponentialCoordinate x P) =
      polynomialExponentialCoordinate (-x) P := by
  have h := congrArg (fun Q : Polynomial (MvPolynomial σ ℚ) => Q.eval 1)
    (polynomialExponentialPath_translate_reflection x P)
  have he := Polynomial.eval_map_apply (p := polynomialExponentialPath x P)
    (polynomialTranslate x).toRingHom 1
  simp only [map_one] at he
  rw [he] at h
  simpa [polynomialExponentialCoordinate, Polynomial.eval_comp] using h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem polynomialTranslate_comp (h k : σ → ℚ) (V : MvPolynomial σ ℚ) :
    polynomialTranslate h (polynomialTranslate k V) = polynomialTranslate (h + k) V := by
  induction V using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, polynomialTranslate_X, map_add, polynomialTranslate_C,
      Pi.add_apply]
    rw [add_assoc]

@[ext] structure PolynomialTranslationGroup (σ : Type*) where
  base : σ → ℚ
  polynomial : MvPolynomial σ ℚ

namespace PolynomialTranslationGroup

noncomputable instance : Mul (PolynomialTranslationGroup σ) where
  mul a b := ⟨a.base + b.base, polynomialTranslate (-b.base) a.polynomial + b.polynomial⟩

noncomputable instance : One (PolynomialTranslationGroup σ) where
  one := ⟨0, 0⟩

noncomputable instance : Inv (PolynomialTranslationGroup σ) where
  inv a := ⟨-a.base, -polynomialTranslate a.base a.polynomial⟩

@[simp] theorem base_mul (a b : PolynomialTranslationGroup σ) :
    (a * b).base = a.base + b.base := rfl

@[simp] theorem polynomial_mul (a b : PolynomialTranslationGroup σ) :
    (a * b).polynomial = polynomialTranslate (-b.base) a.polynomial + b.polynomial := rfl

@[simp] theorem base_one : (1 : PolynomialTranslationGroup σ).base = 0 := rfl
@[simp] theorem polynomial_one : (1 : PolynomialTranslationGroup σ).polynomial = 0 := rfl
@[simp] theorem base_inv (a : PolynomialTranslationGroup σ) : (a⁻¹).base = -a.base := rfl
@[simp] theorem polynomial_inv (a : PolynomialTranslationGroup σ) :
    (a⁻¹).polynomial = -polynomialTranslate a.base a.polynomial := rfl

noncomputable instance : Group (PolynomialTranslationGroup σ) :=
  Group.ofLeftAxioms
    (by
      intro a b c
      apply PolynomialTranslationGroup.ext
      · exact add_assoc _ _ _
      · simp only [polynomial_mul, base_mul, map_add, polynomialTranslate_comp,
          neg_add_rev, add_assoc])
    (by intro a; apply PolynomialTranslationGroup.ext <;> simp)
    (by
      intro a
      apply PolynomialTranslationGroup.ext
      · simp
      · simp [polynomialTranslate_comp])

noncomputable def potentialElement (V : MvPolynomial σ ℚ) (x : σ → ℚ) :
    PolynomialTranslationGroup σ := ⟨x, V - polynomialTranslate (-x) V⟩

@[simp] theorem potentialElement_base (V : MvPolynomial σ ℚ) (x : σ → ℚ) :
    (potentialElement V x).base = x := rfl

@[simp] theorem potentialElement_polynomial (V : MvPolynomial σ ℚ) (x : σ → ℚ) :
    (potentialElement V x).polynomial = V - polynomialTranslate (-x) V := rfl

@[simp] theorem potentialElement_zero (V : MvPolynomial σ ℚ) :
    potentialElement V 0 = 1 := by
  apply PolynomialTranslationGroup.ext <;> simp

theorem potentialElement_add (V : MvPolynomial σ ℚ) (x z : σ → ℚ) :
    potentialElement V (x + z) = potentialElement V x * potentialElement V z := by
  apply PolynomialTranslationGroup.ext
  · rfl
  · simp only [potentialElement_polynomial, polynomial_mul, potentialElement_base,
      map_sub, polynomialTranslate_comp, neg_add_rev]
    abel

theorem potentialElement_neg (V : MvPolynomial σ ℚ) (x : σ → ℚ) :
    potentialElement V (-x) = (potentialElement V x)⁻¹ := by
  apply PolynomialTranslationGroup.ext
  · rfl
  · simp only [potentialElement_polynomial, polynomial_inv, potentialElement_base,
      map_sub, polynomialTranslate_comp, neg_neg, add_neg_cancel, polynomialTranslate_zero]
    abel

noncomputable def potentialSubgroup (V : MvPolynomial σ ℚ) :
    Subgroup (PolynomialTranslationGroup σ) where
  carrier := {g | g = potentialElement V g.base}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a * b = potentialElement V (a * b).base
    rw [base_mul, potentialElement_add, ← ha, ← hb]
  inv_mem' := by
    intro a ha
    change a⁻¹ = potentialElement V a⁻¹.base
    rw [base_inv, potentialElement_neg, ← ha]

theorem mem_potentialSubgroup (V : MvPolynomial σ ℚ) (g : PolynomialTranslationGroup σ) :
    g ∈ potentialSubgroup V ↔ g.polynomial = V - polynomialTranslate (-g.base) V := by
  change (g = potentialElement V g.base) ↔ _
  constructor
  · intro h
    exact congrArg PolynomialTranslationGroup.polynomial h
  · intro h
    exact PolynomialTranslationGroup.ext rfl h

noncomputable def exponentialElement (x : σ → ℚ) (P : MvPolynomial σ ℚ) :
    PolynomialTranslationGroup σ := ⟨x, polynomialExponentialCoordinate x P⟩

theorem exponentialElement_potential [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ) :
    exponentialElement x (scalarDirectionalDerivative x V) = potentialElement V x := by
  apply PolynomialTranslationGroup.ext
  · rfl
  · exact polynomialExponentialCoordinate_potential x V

noncomputable def potentialFlow [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ)
    (t : ℚ) : PolynomialTranslationGroup σ :=
  ⟨t • x, (polynomialExponentialPath x (scalarDirectionalDerivative x V)).eval (C t)⟩

theorem potentialFlow_eq [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ) (t : ℚ) :
    potentialFlow x V t = potentialElement V (t • x) := by
  apply PolynomialTranslationGroup.ext
  · rfl
  · change (polynomialExponentialPath x (scalarDirectionalDerivative x V)).eval (C t) = _
    rw [polynomialExponentialPath_eval_potential, potentialElement_polynomial]
    congr 2

@[simp] theorem potentialFlow_zero [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ) :
    potentialFlow x V 0 = 1 := by
  rw [potentialFlow_eq, zero_smul, potentialElement_zero]

theorem potentialFlow_add [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ) (t u : ℚ) :
    potentialFlow x V (t + u) = potentialFlow x V t * potentialFlow x V u := by
  simp only [potentialFlow_eq, add_smul, potentialElement_add]

theorem potentialFlow_initial_tangent [Fintype σ] (x : σ → ℚ) (V : MvPolynomial σ ℚ) :
    (polynomialExponentialPath x (scalarDirectionalDerivative x V)).derivative.eval 0 =
      scalarDirectionalDerivative x V := by
  simp

theorem potential_identity_of_mem_closure [Fintype σ] (V : MvPolynomial σ ℚ)
    {S : Set (PolynomialTranslationGroup σ)}
    (hS : ∀ g ∈ S, ∃ x, g = exponentialElement x (scalarDirectionalDerivative x V))
    {g : PolynomialTranslationGroup σ} (hg : g ∈ Subgroup.closure S) :
    g.polynomial = V - polynomialTranslate (-g.base) V := by
  apply (mem_potentialSubgroup V g).mp
  apply ((Subgroup.closure_le _).mpr ?_ : Subgroup.closure S ≤ potentialSubgroup V) hg
  intro a ha
  obtain ⟨x, rfl⟩ := hS a ha
  rw [exponentialElement_potential]
  change potentialElement V x = potentialElement V (potentialElement V x).base
  rfl

end PolynomialTranslationGroup
end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

structure PolynomialPotentialRelation (σ : Type*) [Fintype σ] where
  space : Submodule ℚ ((σ → ℚ) × MvPolynomial σ ℚ)
  bracket_mem : ∀ x P z Q, (x, P) ∈ space → (z, Q) ∈ space →
    (0, scalarDirectionalDerivative x Q - scalarDirectionalDerivative z P) ∈ space
  pure_constant_zero : ∀ Q, (0, Q) ∈ space → Q.coeff 0 = 0

@[simp] theorem scalarDirectionalDerivative_zero (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (0 : σ → ℚ) P = 0 := by
  simp [scalarDirectionalDerivative_apply]

@[simp] theorem scalarDirectionalDerivative_single [DecidableEq σ] (i : σ)
    (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (Pi.single i 1) P = pderiv i P := by
  simp [scalarDirectionalDerivative_apply, Pi.single_apply]

namespace PolynomialPotentialRelation

variable [DecidableEq σ] (A : PolynomialPotentialRelation σ)
  (P : σ → MvPolynomial σ ℚ)
  (hlift : ∀ i, (Pi.single i 1, P i) ∈ A.space)

include hlift

theorem pure_eq_zero (Q : MvPolynomial σ ℚ) (hQ : (0, Q) ∈ A.space) : Q = 0 := by
  apply polynomial_eq_zero_of_pderiv_closed {Q | (0, Q) ∈ A.space} ?_ ?_ Q hQ
  · intro R hR i
    change (0, pderiv i R) ∈ A.space
    have h := A.bracket_mem (Pi.single i 1) (P i) 0 R (hlift i) hR
    simpa only [scalarDirectionalDerivative_single, scalarDirectionalDerivative_zero,
      sub_zero] using h
  · exact A.pure_constant_zero

theorem compatible_partials (i j : σ) : pderiv i (P j) = pderiv j (P i) := by
  have h := A.bracket_mem (Pi.single i 1) (P i) (Pi.single j 1) (P j) (hlift i) (hlift j)
  simp only [scalarDirectionalDerivative_single] at h
  exact sub_eq_zero.mp (A.pure_eq_zero P hlift _ h)

theorem linear_combination_mem (x : σ → ℚ) : (x, ∑ i, x i • P i) ∈ A.space := by
  have h : (∑ i, x i • (Pi.single i 1, P i)) ∈ A.space :=
    A.space.sum_mem (fun i _ => A.space.smul_mem (x i) (hlift i))
  have heq : (∑ i, x i • (Pi.single i 1, P i)) = (x, ∑ i, x i • P i) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rwa [heq] at h

theorem polynomial_eq_linear_combination (x : σ → ℚ) (Q : MvPolynomial σ ℚ)
    (hQ : (x, Q) ∈ A.space) : Q = ∑ i, x i • P i := by
  have h := A.space.sub_mem hQ (A.linear_combination_mem P hlift x)
  have hpure : (0, Q - ∑ i, x i • P i) ∈ A.space := by simpa using h
  exact sub_eq_zero.mp (A.pure_eq_zero P hlift _ hpure)

theorem weighted_potential_derivative (w : σ → ℕ) {d : ℕ} (hd : 0 < d)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (x : σ → ℚ) (Q : MvPolynomial σ ℚ) (hQ : (x, Q) ∈ A.space) :
    scalarDirectionalDerivative x (weightedPolynomialPotential w d P) = Q := by
  rw [scalarDirectionalDerivative_apply]
  simp only [weightedPolynomialPotential_pderiv w hd P hweight hhom
    (A.compatible_partials P hlift)]
  exact (A.polynomial_eq_linear_combination P hlift x Q hQ).symm

theorem exists_weighted_potential (w : σ → ℕ) {d : ℕ} (hd : 0 < d)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i)) :
    ∃ V : MvPolynomial σ ℚ, V.IsWeightedHomogeneous w d ∧
      ∀ x Q, (x, Q) ∈ A.space → scalarDirectionalDerivative x V = Q :=
  ⟨weightedPolynomialPotential w d P, weightedPolynomialPotential_homogeneous w d P hweight hhom,
    A.weighted_potential_derivative P hlift w hd hweight hhom⟩

theorem exponential_potential_identity (w : σ → ℕ) {d : ℕ} (hd : 0 < d)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (x : σ → ℚ) (Q : MvPolynomial σ ℚ) (hQ : (x, Q) ∈ A.space) :
    polynomialExponentialCoordinate x Q = weightedPolynomialPotential w d P -
      polynomialTranslate (-x) (weightedPolynomialPotential w d P) := by
  rw [← A.weighted_potential_derivative P hlift w hd hweight hhom x Q hQ]
  exact polynomialExponentialCoordinate_potential x _

end PolynomialPotentialRelation
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationGroup

open MvPolynomial
variable {σ : Type*}

noncomputable def actionHom (g : PolynomialTranslationGroup σ) :
    MvPolynomial (σ ⊕ Unit) ℚ →ₐ[ℚ] MvPolynomial (σ ⊕ Unit) ℚ :=
  aeval (Sum.elim (fun i => X (Sum.inl i) + C (g.base i))
    (fun u => X (Sum.inr u) + rename Sum.inl (polynomialTranslate g.base g.polynomial)))

@[simp] theorem actionHom_X_inl (g : PolynomialTranslationGroup σ) (i : σ) :
    actionHom g (X (Sum.inl i)) = X (Sum.inl i) + C (g.base i) := by simp [actionHom]

@[simp] theorem actionHom_X_inr (g : PolynomialTranslationGroup σ) (u : Unit) :
    actionHom g (X (Sum.inr u)) =
      X (Sum.inr u) + rename Sum.inl (polynomialTranslate g.base g.polynomial) := by simp [actionHom]

@[simp] theorem actionHom_C (g : PolynomialTranslationGroup σ) (r : ℚ) :
    actionHom g (C r) = C r := by simp [actionHom]

theorem actionHom_rename (g : PolynomialTranslationGroup σ) (P : MvPolynomial σ ℚ) :
    actionHom g (rename Sum.inl P) = rename Sum.inl (polynomialTranslate g.base P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP => simp only [map_mul,rename_X,actionHom_X_inl,hP,polynomialTranslate_X,
      map_add,rename_C]

@[simp] theorem actionHom_one (P : MvPolynomial (σ ⊕ Unit) ℚ) : actionHom 1 P = P := by
  have hh : actionHom (1 : PolynomialTranslationGroup σ) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp
  exact DFunLike.congr_fun hh P

theorem actionHom_mul (g h : PolynomialTranslationGroup σ)
    (P : MvPolynomial (σ ⊕ Unit) ℚ) :
    actionHom (g*h) P = actionHom g (actionHom h P) := by
  have hh : actionHom (g*h) = (actionHom g).comp (actionHom h) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i => simp [Pi.add_apply, add_assoc]
    | inr u =>
      simp only [actionHom_X_inr,base_mul,polynomial_mul,map_add,polynomialTranslate_comp,
        AlgHom.comp_apply,actionHom_rename]
      rw [show g.base + h.base + -h.base = g.base by abel]
      abel
  exact DFunLike.congr_fun hh P

noncomputable def action (g : PolynomialTranslationGroup σ) :
    MvPolynomial (σ ⊕ Unit) ℚ ≃ₐ[ℚ] MvPolynomial (σ ⊕ Unit) ℚ :=
  { actionHom g with
    invFun := actionHom g⁻¹
    left_inv := fun P => by
      change actionHom g⁻¹ (actionHom g P) = P
      rw [← actionHom_mul, inv_mul_cancel, actionHom_one]
    right_inv := fun P => by
      change actionHom g (actionHom g⁻¹ P) = P
      rw [← actionHom_mul, mul_inv_cancel, actionHom_one] }

noncomputable def actionMonoidHom : PolynomialTranslationGroup σ →*
    (MvPolynomial (σ ⊕ Unit) ℚ ≃ₐ[ℚ] MvPolynomial (σ ⊕ Unit) ℚ) where
  toFun := action
  map_one' := by apply AlgEquiv.ext; intro P; exact actionHom_one P
  map_mul' g h := by apply AlgEquiv.ext; intro P; exact actionHom_mul g h P

theorem actionMonoidHom_injective : Function.Injective (actionMonoidHom (σ := σ)) := by
  intro g h heq
  have hb : g.base = h.base := by
    funext i
    have hh := congrArg (fun f : MvPolynomial (σ ⊕ Unit) ℚ ≃ₐ[ℚ]
      MvPolynomial (σ ⊕ Unit) ℚ => f (X (Sum.inl i))) heq
    change actionHom g (X (Sum.inl i)) = actionHom h (X (Sum.inl i)) at hh
    rw [actionHom_X_inl,actionHom_X_inl] at hh
    exact MvPolynomial.C_injective (σ ⊕ Unit) ℚ (add_left_cancel hh)
  apply PolynomialTranslationGroup.ext hb
  have hh := congrArg (fun f : MvPolynomial (σ ⊕ Unit) ℚ ≃ₐ[ℚ]
    MvPolynomial (σ ⊕ Unit) ℚ => f (X (Sum.inr ()))) heq
  change actionHom g (X (Sum.inr ())) = actionHom h (X (Sum.inr ())) at hh
  rw [actionHom_X_inr,actionHom_X_inr] at hh
  have hp := MvPolynomial.rename_injective Sum.inl Sum.inl_injective (add_left_cancel hh)
  have hp' := congrArg (polynomialTranslate (-g.base)) hp
  simpa only [hb, polynomialTranslate_comp, neg_add_cancel, polynomialTranslate_zero] using hp'

end Erdos3.PolynomialTranslationGroup

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

@[simp] theorem scalarDirectionalDerivative_neg (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (-x) P = -scalarDirectionalDerivative x P := by
  simp only [scalarDirectionalDerivative_apply, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib]

theorem polynomialTranslationPath_neg_derivative (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (polynomialTranslationPath (-x) P).derivative =
      polynomialTranslationPath (-x) (scalarDirectionalDerivative x P) := by
  rw [polynomialTranslationPath_derivative, scalarDirectionalDerivative_neg, map_neg, neg_neg]

theorem polynomialTranslationPath_neg_coeff (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) (i : ℕ) :
    (polynomialTranslationPath (-x) P).coeff i =
      ((i.factorial : ℚ)⁻¹) • ((scalarDirectionalDerivative x).toLinearMap ^ i) P := by
  induction i generalizing P with
  | zero =>
      simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
        Module.End.one_apply, Polynomial.coeff_zero_eq_eval_zero]
        using polynomialTranslationPath_eval_zero (-x) P
  | succ i ih =>
      have hc := congrArg (fun Q : Polynomial (MvPolynomial σ ℚ) => Q.coeff i)
        (polynomialTranslationPath_neg_derivative x P)
      rw [Polynomial.coeff_derivative] at hc
      have hmul : ((i + 1 : ℕ) : ℚ) • (polynomialTranslationPath (-x) P).coeff (i + 1) =
          (polynomialTranslationPath (-x) (scalarDirectionalDerivative x P)).coeff i := by
        rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul']
        simpa only [Nat.cast_add, Nat.cast_one] using hc
      have hinv : (polynomialTranslationPath (-x) P).coeff (i + 1) =
          (((i + 1 : ℕ) : ℚ)⁻¹) •
            (polynomialTranslationPath (-x) (scalarDirectionalDerivative x P)).coeff i := by
        rw [← hmul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), one_smul]
      rw [hinv, ih, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
        pow_succ, Module.End.mul_apply]
      congr 1
      exact mul_comm _ _

theorem scalarDirectionalDerivative_pow_eq_zero_of_weightedSupport
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (x : σ → ℚ)
    {P : MvPolynomial σ ℚ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    ((scalarDirectionalDerivative x).toLinearMap ^ (n + 1)) P = 0 := by
  apply weightedDerivation_pow_eq_zero w _ _ hP
  intro i
  rw [scalarDirectionalDerivative_X, weightedSupportDrop_one]
  intro a ha
  have h : Finsupp.weight w a ≤ 0 := weightedSupportLE_C w 0 (x i) ha
  change Finsupp.weight w a < w i
  exact lt_of_le_of_lt h (hw i)

theorem polynomialTranslationPath_neg_support_of_nilpotent (x : σ → ℚ)
    {P : MvPolynomial σ ℚ} {n : ℕ}
    (hP : ((scalarDirectionalDerivative x).toLinearMap ^ (n + 1)) P = 0) :
    (polynomialTranslationPath (-x) P).support ⊆ Finset.range (n + 1) := by
  intro i hi
  apply Finset.mem_range.mpr
  by_contra hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
  have hz : ((scalarDirectionalDerivative x).toLinearMap ^ i) P = 0 := by
    rw [show i = j + (n + 1) by omega, pow_add, Module.End.mul_apply, hP, map_zero]
  exact Polynomial.mem_support_iff.mp hi (by
    rw [polynomialTranslationPath_neg_coeff, hz, smul_zero])

theorem polynomialExponentialCoordinate_neg_series_of_nilpotent (x : σ → ℚ)
    {P : MvPolynomial σ ℚ} {n : ℕ}
    (hP : ((scalarDirectionalDerivative x).toLinearMap ^ (n + 1)) P = 0) :
    polynomialExponentialCoordinate (-x) P =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1).factorial : ℚ)⁻¹) • ((scalarDirectionalDerivative x).toLinearMap ^ i) P := by
  classical
  rw [polynomialExponentialCoordinate_formula]
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        (((i + 1 : ℕ) : ℚ)⁻¹) • (polynomialTranslationPath (-x) P).coeff i := by
      apply Finset.sum_subset (polynomialTranslationPath_neg_support_of_nilpotent x hP)
      intro i hi hni
      rw [Polynomial.notMem_support_iff.mp hni, smul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [polynomialTranslationPath_neg_coeff, smul_smul, Nat.factorial_succ,
        Nat.cast_mul, mul_inv_rev]
      congr 1
      exact mul_comm _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductImageDecay
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]
  {H : J → Type*} [∀ j, AddCommGroup (H j)]

def finiteProductCharacter : (∀ j, AddChar (H j) ℂ) →* AddChar (∀ j, H j) ℂ where
  toFun χ := {
    toFun := fun y => ∏ j, χ j (y j)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro x y; simp only [Pi.add_apply, AddChar.map_add_eq_mul,
      Finset.prod_mul_distrib] }
  map_one' := by ext y; simp
  map_mul' χ ψ := by ext y; simp [Finset.prod_mul_distrib]

def finiteProductCharacterCoordinate (χ : AddChar (∀ j, H j) ℂ) (j : J) :
    AddChar (H j) ℂ where
  toFun x := χ (Pi.single j x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Pi.single_add, χ.map_add_eq_mul]

theorem finiteProductCharacter_single (χ : ∀ j, AddChar (H j) ℂ) (j : J) (x : H j) :
    finiteProductCharacter χ (Pi.single j x) = χ j x := by
  change (∏ i, χ i (Pi.single j x i)) = _
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, AddChar.map_zero_eq_one]
  · simp

theorem finiteProductCharacter_injective : Function.Injective
    (finiteProductCharacter (H := H)) := by
  intro χ ψ h
  funext j
  apply AddChar.ext
  intro x
  have := congrArg (fun θ : AddChar (∀ j, H j) ℂ => θ (Pi.single j x)) h
  simpa only [finiteProductCharacter_single] using this

theorem finiteProductCharacter_decomposition (χ : AddChar (∀ j, H j) ℂ) :
    finiteProductCharacter (finiteProductCharacterCoordinate χ) = χ := by
  ext x
  change (∏ j, χ (Pi.single j (x j))) = χ x
  have hsum : (∑ j, Pi.single j (x j)) = x := by
    ext i
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  have h := map_sum χ.toAddMonoidHom (fun j => Pi.single j (x j)) Finset.univ
  change χ (∑ j, Pi.single j (x j)) = ∏ j, χ (Pi.single j (x j)) at h
  exact (hsum ▸ h).symm

theorem finiteProductCharacter_order (χ : ∀ j, AddChar (H j) ℂ)
    (hcop : Pairwise (fun i j => Nat.Coprime (orderOf (χ i)) (orderOf (χ j)))) :
    orderOf (finiteProductCharacter χ) = ∏ j, orderOf (χ j) := by
  rw [orderOf_injective finiteProductCharacter finiteProductCharacter_injective χ,
    Pi.orderOf]
  exact Finset.lcm_eq_prod (fun i _ j _ hij => hcop hij)

variable [∀ j, Fintype (H j)] {X : J → Type*} [∀ j, Fintype (X j)]

omit [∀ j, Fintype (H j)] in

theorem finiteImageCharacteristic_product (p : ∀ j, FiniteProbabilityWeights (X j))
    (Y : ∀ j, X j → H j) (χ : ∀ j, AddChar (H j) ℂ) :
    finiteImageCharacteristic (FiniteProbabilityWeights.pi p)
      (fun x j => Y j (x j)) (finiteProductCharacter χ) =
      ∏ j, finiteImageCharacteristic (p j) (Y j) (χ j) :=
  FiniteProbabilityWeights.complexMean_pi_product p (fun j x => χ j (Y j x))

omit [∀ j, Fintype (H j)] in

theorem finiteImageCharacteristic_product_decay
    (p : ∀ j, FiniteProbabilityWeights (X j)) (Y : ∀ j, X j → H j)
    (χ : ∀ j, AddChar (H j) ℂ) (c : J → ℝ) (P₁ P : ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hcop : Pairwise (fun i j => Nat.Coprime (orderOf (χ i)) (orderOf (χ j))))
    (hdecay : ∀ j, ‖finiteImageCharacteristic (p j) (Y j) (χ j)‖ ≤
      c j ^ P₁ * (orderOf (χ j) : ℝ) ^ (-P)) :
    ‖finiteImageCharacteristic (FiniteProbabilityWeights.pi p)
      (fun x j => Y j (x j)) (finiteProductCharacter χ)‖ ≤
      (∏ j, c j) ^ P₁ * (orderOf (finiteProductCharacter χ) : ℝ) ^ (-P) := by
  rw [finiteImageCharacteristic_product, finiteProductCharacter_order χ hcop,
    Nat.cast_prod]
  exact modular_product_decay_budget Finset.univ c (fun j => orderOf (χ j))
    (fun j => finiteImageCharacteristic (p j) (Y j) (χ j)) P₁ P
    (fun j _ => hc j) (fun j _ => Nat.cast_nonneg _) (fun j _ => hdecay j)

omit [Fintype J] [∀ j, Fintype (H j)] in

theorem finiteProductCharacterCoordinate_order_dvd
    (χ : AddChar (∀ j, H j) ℂ) (q : J → ℕ)
    (hkill : ∀ j (x : H j), q j • x = 0) (j : J) :
    orderOf (finiteProductCharacterCoordinate χ j) ∣ q j := by
  apply orderOf_dvd_of_pow_eq_one
  ext x
  rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, hkill, AddChar.map_zero_eq_one,
    AddChar.one_apply]

omit [Fintype J] [∀ j, Fintype (H j)] in

theorem finiteProductCharacterCoordinate_coprime
    (χ : AddChar (∀ j, H j) ℂ) (q : J → ℕ)
    (hkill : ∀ j (x : H j), q j • x = 0)
    (hq : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    Pairwise (fun i j => Nat.Coprime (orderOf (finiteProductCharacterCoordinate χ i))
      (orderOf (finiteProductCharacterCoordinate χ j))) := by
  intro i j hij
  exact (hq hij).of_dvd (finiteProductCharacterCoordinate_order_dvd χ q hkill i)
    (finiteProductCharacterCoordinate_order_dvd χ q hkill j)

omit [∀ j, Fintype (H j)] in

theorem finiteImageCharacteristic_crt_decay {G : Type*} [AddCommGroup G] [Fintype G]
    (e : G ≃+ (∀ j, H j)) (p : ∀ j, FiniteProbabilityWeights (X j))
    (Y : ∀ j, X j → H j) (q : J → ℕ)
    (hkill : ∀ j (x : H j), q j • x = 0)
    (hq : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (c : J → ℝ) (P₁ P : ℝ) (hc : ∀ j, 0 ≤ c j)
    (hdecay : ∀ j (ψ : AddChar (H j) ℂ),
      ‖finiteImageCharacteristic (p j) (Y j) ψ‖ ≤ c j ^ P₁ * (orderOf ψ : ℝ) ^ (-P))
    (χ : AddChar G ℂ) :
    ‖finiteImageCharacteristic (FiniteProbabilityWeights.pi p)
      (fun x => e.symm (fun j => Y j (x j))) χ‖ ≤
      (∏ j, c j) ^ P₁ * (orderOf χ : ℝ) ^ (-P) := by
  let ψ := characterPullback e.symm.toAddMonoidHom χ
  have hord : orderOf ψ = orderOf χ :=
    characterPullback_order e.symm.toAddMonoidHom e.symm.surjective χ
  have h := finiteImageCharacteristic_product_decay p Y
    (finiteProductCharacterCoordinate ψ) c P₁ P hc
    (finiteProductCharacterCoordinate_coprime ψ q hkill hq)
    (fun j => hdecay j _)
  rw [finiteProductCharacter_decomposition, hord] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FiniteAffineClassAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    [Fintype H] [Fintype K]

theorem expect_affine_class_refinement (e : H →+ G) (d : K →+ H)
    (r : G) (f : G → ℂ) :
    (𝔼 y : H, 𝔼 x : K, f ((r + e y) + e (d x))) =
      𝔼 y : H, f (r + e y) := by
  rw [Finset.expect_comm]
  have hpoint (x : K) : (𝔼 y : H, f ((r + e y) + e (d x))) =
      𝔼 y : H, f (r + e y) := by
    calc
      _ = 𝔼 y : H, f (r + e (d x + y)) := by
        apply Finset.expect_congr rfl
        intro y _
        rw [map_add]
        congr 1
        abel
      _ = _ := expect_translate (fun y => f (r + e y)) (d x)
  simp only [hpoint, Fintype.expect_const]

theorem norm_affine_class_mean_le_of_refinement (e : H →+ G) (d : K →+ H)
    (r : G) (f : G → ℂ) (β : ℝ)
    (hbound : ∀ y : H, ‖𝔼 x : K, f ((r + e y) + e (d x))‖ ≤ β) :
    ‖𝔼 y : H, f (r + e y)‖ ≤ β := by
  rw [← expect_affine_class_refinement e d r f]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    ((Finset.expect_le_expect (fun y _ => hbound y)).trans_eq (Fintype.expect_const β))

def scalarTupleHom {I R : Type*} [CommRing R] (c : R) : (I → R) →+ (I → R) where
  toFun x i := c * x i
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp [mul_add]

theorem norm_scalar_affine_class_mean_le {I R : Type*} [Fintype I]
    [CommRing R] [Fintype R] (e d : R) (r : I → R) (f : (I → R) → ℂ) (β : ℝ)
    (hbound : ∀ t : I → R,
      ‖𝔼 x : I → R, f (fun i => t i + (e * d) * x i)‖ ≤ β) :
    ‖𝔼 y : I → R, f (fun i => r i + e * y i)‖ ≤ β := by
  apply norm_affine_class_mean_le_of_refinement (scalarTupleHom e) (scalarTupleHom d) r f β
  intro y
  change ‖𝔼 x : I → R, f (fun i => (r i + e * y i) + e * (d * x i))‖ ≤ β
  simpa only [mul_assoc] using hbound (fun i => r i + e * y i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ContinuousCosetMap
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

theorem continuous_cosetMap (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) (hcont : Continuous φ) : Continuous (cosetMap Γ Λ φ hφ) := by
  apply (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp hcont

theorem compactSpace_quotient_of_surjective_hom (Λ : Subgroup H) (φ : G →* H)
    (hcont : Continuous φ) (hsurj : Function.Surjective φ)
    [CompactSpace (G ⧸ Λ.comap φ)] : CompactSpace (H ⧸ Λ) :=
  Function.Surjective.compactSpace (continuous_cosetMap (Λ.comap φ) Λ φ le_rfl hcont)
    (cosetMap_surjective (Λ.comap φ) Λ φ le_rfl hsurj)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteBiasedSlice
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_biased_finite_slice {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (F : A → B → ℂ) {δ : ℝ} (hδ : δ ≤ ‖𝔼 a, 𝔼 b, F a b‖) :
    ∃ a, δ ≤ ‖𝔼 b, F a b‖ := by
  have hmean : δ ≤ 𝔼 a, ‖𝔼 b, F a b‖ := hδ.trans (RCLike.norm_expect_le (K := ℂ))
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  exact ⟨a, ha⟩

end Erdos3

end

end OAI
end

