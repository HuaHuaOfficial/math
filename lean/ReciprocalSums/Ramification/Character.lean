import ReciprocalSums.Ramification.Finite
import ReciprocalSums.Ramification.Field
import ReciprocalSums.Frobenius.InertiaRoots

/-! Any finite character of dyadic order sends odd inertia to a
    root of unity of order dividing p−1. No class field input. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
open ReciprocalSums.Frobenius NumberField Filter
open scoped Classical Topology
variable {B : Type*} [CommGroup B] [Finite B] {p n : ℕ} {τ : GI}

theorem inertia_character (hp : p.Prime) (ho : ¬p∣2) (ht : AtInertia p τ)
    (φ : GI →* B) (hφ : ∀ᶠ σ : GI in 𝓝 1, φ σ=1) (hn : (φ τ)^(2^n:ℕ)=1) :
    (φ τ)^(p-1)=1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,hf,hL,he⟩ := field_realization φ hφ
  let : NumberField L := NumberField.of_module_finite ℚ L
  let π : GI →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  have hker : π.ker=φ.ker := he
  obtain ⟨Q,hQ,hc,hτ⟩ := ht
  obtain ⟨σ,hσ⟩ := abs_frob_at (p:=p) Q
  let k := FractionRing (ZI ⧸ Q)
  let : CharP k p := IsFractionRing.charP (ZI ⧸ Q) p
  let κ := algebraMap (ZI ⧸ Q) k
  let ρ := (κ.comp (Ideal.Quotient.mk Q)).comp (algebraMap (𝓞 L) ZI)
  have h2 : (2:k)≠0 := by simpa using mt (CharP.cast_eq_zero_iff k p 2).mp ho
  have hg : ∀ x, ρ (sigmaInt (π τ) x)=ρ x := by
    intro x
    simp only [ρ,π,RingHom.comp_apply,restrict_integer,hτ]
  have hr : ∀ x, ρ (sigmaInt (π σ) x)=ρ x^p := by
    intro x
    simp only [ρ,π,RingHom.comp_apply,restrict_integer,hσ,map_pow]
  have hst : π σ*π τ=π τ*π σ := by
    rw [←map_mul,←map_mul,same_image φ hker,map_mul,map_mul,mul_comm]
  have ht' : (π τ)^(2^n:ℕ)=1 := by
    rw [←map_pow,←map_one π,same_image φ hker,map_pow,map_one,hn]
  rw [←map_pow,←map_one φ,←same_image φ hker,map_pow,map_one]
  exact finite_tame hp.pos h2 hr hg hst ht'

end ReciprocalSums.TameRamification
