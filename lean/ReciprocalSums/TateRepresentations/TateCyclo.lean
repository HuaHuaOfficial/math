import ReciprocalSums.TateRepresentations.TateRealBase
import ReciprocalSums.Frobenius.FrobLift

/-! Cyclotomic tests for absolute arithmetic Frobenius.
The congruence is proved in the specified prime quotient of the
algebraic integers, not inferred from an unspecified lift. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius NumberField
open scoped Classical
variable {σ : Γ ℚ} {n p : ℕ} {ζ : Ω ℚ}

def cyclo : Γ ℚ →* ℤ_[2]ˣ :=
  (cyclotomicCharacter (Ω ℚ) 2).comp
    (MulSemiringAction.toRingAut (Γ ℚ) (Ω ℚ))

theorem cyclo_fixed (hc : cyclo σ=1) (hζ : ζ ^ (2^(n+1))=1) : σ ζ=ζ := by
  have h := cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut (Γ ℚ) (Ω ℚ) σ)
    ζ hζ
  change σ ζ = ζ ^ ((PadicInt.toZModPow (n+1)) (cyclo σ).val).val at h
  let _ : Fact (1 < 2^(n+1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (by decide)⟩
  rwa [hc,Units.val_one,map_one,ZMod.val_one,pow_one] at h

theorem full_turn (hζ : ζ ^ (2^n)= -1) : ζ ^ (2^(n+1))=1 := by
  rw [pow_succ,pow_mul,hζ]
  norm_num

theorem minus_ne_one {A : Type*} [CommRing A] [CharP A p] (hp : 2 < p) :
    (-1:A)≠1 := by
  intro he
  have ht : ((2:ℕ):A)=0 := by
    rw [Nat.cast_ofNat,←one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  have hd := (CharP.cast_eq_zero_iff A p 2).mp ht
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

theorem frob_dyadic (hp : 2 < p) (hσ : AbsoluteFrob p σ)
    (hζ : ζ ^ (2^n)= -1) (hinv : σ ζ * ζ = 1) :
    2^(n+1) ∣ p+1 := by
  obtain ⟨Q,hQ,hchar,hQσ⟩ := hσ
  let _ : CharP (ZI ⧸ Q) p := hchar
  have hi : IsIntegral ℤ ζ := IsIntegral.of_pow (by positivity : 0 < 2^n)
    (by rw [hζ]; exact isIntegral_one.neg)
  let x : ZI := ⟨ζ,hi⟩
  let ρ := Ideal.Quotient.mk Q
  have hx : x^(2^n) = -1 := by
    apply RingOfIntegers.ext
    exact hζ
  have h₁ : (ρ x)^(2^n) ≠ 1 := by
    rw [←map_pow,hx,map_neg,map_one]
    exact minus_ne_one (p:=p) hp
  have h₂ : (ρ x)^(2^(n+1))=1 := by
    rw [pow_succ,pow_mul,←map_pow,hx,map_neg,map_one]
    norm_num
  have he : (σ • x)*x = 1 := by
    apply RingOfIntegers.ext
    exact hinv
  rw [←orderOf_eq_prime_pow h₁ h₂]
  apply orderOf_dvd_of_pow_eq_one
  change (Ideal.Quotient.mk Q x)^(p+1) = 1
  rw [pow_succ,←hQσ,←map_mul,he,map_one]

end ReciprocalSums.EllipticCurves.TateImage
