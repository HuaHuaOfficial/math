import ReciprocalSums.Frobenius.FrobCharacter
import ReciprocalSums.Frobenius.FrobExtension

/-! Frobenius in an odd power of an arbitrary chosen automorphism.
    Taking a trace over even powers and using independence of characters
    avoids any prescribed-generator version of a density theorem. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Finset
variable {K : Type} [Field K] [NumberField K]

theorem sigmaInt_mul (σ τ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    sigmaInt (σ * τ) x = sigmaInt σ (sigmaInt τ x) :=
  RingOfIntegers.ext rfl

theorem sigmaInt_one (x : 𝓞 K) : sigmaInt (1:K ≃ₐ[ℚ] K) x = x :=
  RingOfIntegers.ext rfl

theorem orbit_sum_fixed (τ : K ≃ₐ[ℚ] K) {n : ℕ} (hn : τ^n = 1) (x : 𝓞 K) :
    sigmaInt τ (∑ i ∈ range n, sigmaInt (τ^i) x) =
      ∑ i ∈ range n, sigmaInt (τ^i) x := by
  let f := fun i : ℕ ↦ sigmaInt (τ^i) x
  have he : f n = f 0 := by simp only [f,hn,pow_zero]
  have hf := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  rw [he] at hf
  rw [map_sum]
  refine (sum_congr rfl ?_).trans (add_right_cancel hf)
  intro i _
  rw [← sigmaInt_mul, ← pow_succ']

theorem odd_power_frob (σ : K ≃ₐ[ℚ] K) (T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (ρ : 𝓞 K →+* k)
        (j : ℕ), j < orderOf (σ^2) ∧
        ∀ x : 𝓞 K, ρ (sigmaInt (σ^(2*j+1)) x) = (ρ x)^p := by
  let τ := σ^2
  let n := orderOf τ
  have hn : 0 < n := orderOf_pos τ
  obtain ⟨p,hp,hT,k,hk,hc,ρ,hρ⟩ := orbit_base_frob σ (max T n)
  have : Fact p.Prime := ⟨hp⟩
  let u := (frobenius k p).comp ρ
  let v := ρ.comp (sigmaInt σ).toRingHom
  let f := fun i : ℕ ↦ (u.comp (sigmaInt (τ^i)).toRingHom).toMonoidHom
  let g := fun i : ℕ ↦ (v.comp (sigmaInt (τ^i)).toRingHom).toMonoidHom
  have he : ∀ x, ∑ i ∈ range n, f i x = ∑ i ∈ range n, g i x := by
    intro x
    change ∑ i ∈ range n, u (sigmaInt (τ^i) x) =
      ∑ i ∈ range n, v (sigmaInt (τ^i) x)
    rw [← map_sum, ← map_sum]
    exact (hρ _ (orbit_sum_fixed τ (pow_orderOf_eq_one τ) x)).symm
  obtain ⟨j,hj,hfg⟩ := common_character hn ((le_max_right T n).trans_lt hT) f g he
  refine ⟨p,hp,(le_max_left T n).trans_lt hT,k,hk,hc,ρ,j,hj,?_⟩
  intro x
  have hx := DFunLike.congr_fun hfg x
  change (ρ (sigmaInt (τ^0) x))^p = ρ (sigmaInt σ (sigmaInt (τ^j) x)) at hx
  rw [pow_zero,sigmaInt_one,← sigmaInt_mul] at hx
  rw [pow_succ',pow_mul]
  exact hx.symm

end ReciprocalSums.Frobenius
