import ReciprocalSums.Diophantine.SwitchIteration

/-! Feed a strict local comparison through the square switches.
The strict determinant and the two evaluations have to be computed
on the same initial differential, cycle and functional. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Switch
open Matrix Center IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

def Certificate (L D p₀ : R) : Prop :=
  ∃ (n : ℕ) (d : Datum (Fin n) R) (u ℓ : Fin n → R) (c : R),
    d.Supported ∧ Associated L (D * (strict d.M u ℓ c).det) ∧
    Associated (d.g ⬝ᵥ u) p₀ ∧ Associated (ℓ ⬝ᵥ d.y) p₀

theorem Certificate.dvd [IsDomain R] {L D p₀ : R} (h : Certificate L D p₀) :
    L ∣ D * p₀^2 := by
  obtain ⟨n,d,u,ℓ,c,hs,hL,hg,hy⟩ := h
  have hv : (strict d.M u ℓ c).det ∣ p₀^2 := by
    rw [strict_det _ _ _ (singular_of_cycle d.hy d.hn),pow_two]
    exact (hs.integral.test u ℓ).trans (mul_dvd_mul hg.dvd hy.dvd)
  exact hL.dvd.trans (mul_dvd_mul (dvd_refl D) hv)

end ReciprocalSums.EllipticCurves.Switch
