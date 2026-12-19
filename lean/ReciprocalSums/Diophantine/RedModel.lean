import ReciprocalSums.Diophantine.IntegralPlace

/-! The reduction is the actual rational Legendre model.
One forbidden bound, independent of the choice of prime ideal,
excludes zero discriminant and all bad denominators. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius NumberField
open scoped Classical

def muBar (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : ZMod ℓ := (m.num:ZMod ℓ)/(m.den:ZMod ℓ)
def modelBound (m : ℚ) : ℕ := max m.den (denBound (E (ι ℚ m)).Δ⁻¹)

variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {σ : Γ ℚ} {m : ℚ} {x : AA} {u : ZMod ℓ} [Fact ℓ.Prime]

theorem Red.rat (ρ : ZI →+* k) (hb : m.den<ℓ) : Red ρ (ι ℚ m) (muBar m ℓ) := by
  have hd : (m.den:k)≠0 := by
    intro hh
    exact hb.not_ge (Nat.le_of_dvd m.den_pos ((CharP.cast_eq_zero_iff k ℓ m.den).mp hh))
  refine ⟨m.den,m.num,by simpa only [Int.cast_natCast] using hd,?_,?_⟩
  · have he : ι ℚ m=(m.num:AA)/(m.den:AA) := by
      simpa only [map_div₀,map_intCast,map_natCast] using (congrArg (ι ℚ) m.num_div_den).symm
    rw [map_intCast,Int.cast_natCast,he]
    exact (mul_div_cancel₀ _ (by exact_mod_cast m.den_ne_zero : (m.den:AA)≠0)).symm
  · rw [map_intCast,Int.cast_natCast,muBar,map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ hd]

theorem Red.delta (hr : Red ρ x u) : Red ρ (E x).Δ (E u).Δ := by
  have hn : Red ρ 16 (16:ZMod ℓ) := by simpa using Red.nat (ℓ:=ℓ) ρ 16
  rw [discriminant,discriminant]
  exact (hn.mul (hr.pow 2)).mul (((Red.one ρ).sub hr).pow 2)

theorem Residual.model (h : Residual ℓ σ ρ) (hm : m≠0) (hl : m≠1)
    (hb : modelBound m<ℓ) :
    Red ρ (ι ℚ m) (muBar m ℓ) ∧ (E (muBar m ℓ)).Δ≠0 := by
  obtain ⟨hd,hd'⟩ := max_lt_iff.mp hb
  have hr := Red.rat ρ hd
  have he : σ (ι ℚ m)=ι ℚ m := σ.commutes m
  have hf : σ (E (ι ℚ m)).Δ=(E (ι ℚ m)).Δ := by
    rw [discriminant,map_mul,map_mul,map_pow,map_pow,map_sub,map_one,he]
    have h16 : σ (16:AA)=16 := by simpa only [Nat.cast_ofNat] using map_natCast σ 16
    rw [h16]
  have hn : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hm)
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr hl)
  exact ⟨hr,(h.inv hf hd' hn hr.delta).1⟩

end ReciprocalSums.EllipticCurves.TateImage
