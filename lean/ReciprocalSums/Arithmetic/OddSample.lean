import ReciprocalSums.Arithmetic.OddSwitch

/-! A single choice of the dyadic switch for every member of the
prescribed finite set of odd primes and both rational sample radicals. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField

theorem sample_odd_switch {K : ℕ} {ε m : ℚ} (s : ReciprocalSums.EllipticCurves.Sample K ε m) :
    ∃ σ : GI, (∀ z : AA, z^2=2 → σ z= -z) ∧
      (∀ t : ℕ, Odd t → ∀ x : AA, x^2=(t:AA) → σ x=x) ∧
      (∀ r : AA, r^2=(m:AA) → σ r=r) ∧
      (∀ s : AA, s^2=((1-m:ℚ):AA) → σ s=s) := by
  obtain ⟨σ,hσ,h⟩ := odd_switch_all
  obtain ⟨D,R,T,hd,hr,ht,hD,hm,-⟩ := ReciprocalSums.Ordinary.sample_model s
  have hy : (D:AA) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hd (e ▸ dvd_zero _))
  have he : (m:AA)*(D:AA)=(T:AA) := by
    rw [hm]
    push_cast
    exact div_mul_cancel₀ _ hy
  have ho {u : ℕ} (hu : ¬2∣u) : Odd u := Nat.odd_iff.mpr (by omega)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (D:AA) (by decide : 0<2)
  have hu' := h _ (ho hd) u hu
  have hne : u≠0 := by intro e;rw [e,zero_pow (by decide)] at hu;exact hy hu.symm
  refine ⟨σ,hσ,h,fun r hrr => ?_,fun y hyy => ?_⟩
  · have hx := h _ (ho ht) (r*u) (by rw [mul_pow,hrr,hu,he])
    rw [map_mul,hu'] at hx
    exact mul_right_cancel₀ hne hx
  have he' : (D:AA)=(T:AA)+16*(R:AA) := by exact_mod_cast hD
  have hh : (y*u/4)^2=(R:AA) := by
    rw [div_pow,mul_pow,hyy,hu,Rat.cast_sub,Rat.cast_one]
    field_simp
    linear_combination he' - he
  have hx := h _ (ho hr) _ hh
  rw [map_div₀,map_mul,map_ofNat,hu'] at hx
  exact mul_right_cancel₀ hne ((div_left_inj₀ (by norm_num : (4:AA)≠0)).mp hx)

end ReciprocalSums.Frobenius
