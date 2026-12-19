import ReciprocalSums.ComplexMultiplication.CMFirst

/-! Valuation comparison from equality of the first two level kernels. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

variable {x y : ℤ_[2]}

theorem digit_valuation (hx : x≠0) (n : ℕ) :
    digits n x=0 ↔ n≤x.valuation := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,
    ←PadicInt.mem_span_pow_iff_le_valuation x hx n]

theorem nontrivial_two (hx : digits 2 x≠0) : x≠0 ∧ x.valuation<2 := by
  have hn : x≠0 := fun ht => hx (by rw [ht,map_zero])
  exact ⟨hn,Nat.lt_of_not_ge (mt (digit_valuation hn 2).mpr hx)⟩

theorem same_valuation (hx : digits 2 x≠0) (hy : digits 2 y≠0)
    (hl : digits 1 x=0 ↔ digits 1 y=0) : x.valuation=y.valuation := by
  obtain ⟨hx',hx''⟩ := nontrivial_two hx
  obtain ⟨hy',hy''⟩ := nontrivial_two hy
  rw [digit_valuation hx',digit_valuation hy'] at hl
  omega

theorem mod_four_up_to_sign (hx : digits 2 x≠0) (hy : digits 2 y≠0)
    (hl : digits 1 x=0 ↔ digits 1 y=0) :
    digits 2 x=digits 2 y ∨ digits 2 x= -digits 2 y := by
  let f := ZMod.castHom (by decide : (2:ℕ)^1∣2^2) (ZMod (2^1))
  have hf (z : ℤ_[2]) : f (digits 2 z)=digits 1 z := by
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (digits 2 z)
    rw [←ha,map_intCast,←map_intCast (digits 1),digit_equal]
    exact (pow_dvd_pow _ (by decide : 1≤2)).trans
      (digit_equal.mp (by rw [map_intCast,ha]))
  have he : ∀ a b : ZMod (2^2), a≠0 → b≠0 → (f a=0 ↔ f b=0) →
      a=b ∨ a= -b := by dsimp only [f];decide
  exact he _ _ hx hy (by rw [hf,hf,hl])

end ReciprocalSums.CMCharacters
