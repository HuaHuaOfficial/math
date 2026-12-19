import ReciprocalSums.Ramification.Character
import ReciprocalSums.Ramification.Unit

/-! Passage through every finite dyadic level. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
open ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {p : ℕ} {τ : GI}

theorem dyadic_unit_pow (n : ℕ) (x : (ZMod (2^(n+1)))ˣ) : x^(2^n:ℕ)=1 := by
  have h : Fintype.card (ZMod (2^(n+1)))ˣ=2^n := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  rw [←h]
  exact pow_card_eq_one

theorem dyadic_inertia (hp : p.Prime) (ho : ¬p∣2) (ht : AtInertia p τ)
    (φ : GI →* ℤ_[2])
    (hφ : ∀ n, ∀ᶠ σ : GI in 𝓝 1, PadicInt.toZModPow n (φ σ)=1) :
    (φ τ)^(p-1)=1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
    exact @Subsingleton.elim (ZMod 1) inferInstance _ _
  | succ n =>
    let ψ := ((PadicInt.toZModPow (n+1)).toMonoidHom.comp φ).toHomUnits
    have hh : ∀ᶠ σ : GI in 𝓝 1, ψ σ=1 := by
      filter_upwards [hφ (n+1)] with σ h
      exact Units.ext h
    have he := inertia_character hp ho ht ψ hh (dyadic_unit_pow n _)
    rw [map_pow,map_one]
    exact congrArg Units.val he

theorem trivial_inertia (hp : p.Prime) (ho : ¬p∣2) (ht : AtInertia p τ)
    (φ : GI →* ℤ_[2])
    (hφ : ∀ n, ∀ᶠ σ : GI in 𝓝 1, PadicInt.toZModPow n (φ σ)=1)
    (h4 : PadicInt.toZModPow 2 (φ τ)=1) : φ τ=1 :=
  unit_torsion h4 (Nat.sub_pos_of_lt hp.one_lt) (dyadic_inertia hp ho ht φ hφ)

end ReciprocalSums.TameRamification
