import AstraTameOrbit

/-!
# Every local Galois element acts by a power of Frobenius on odd roots

The exponent works simultaneously on all roots of the prescribed
order. Its parity is then visible on the cube roots of unity.
-/
noncomputable section
namespace AstraTame
open AstraSelmer
open scoped Classical
variable {n : ℕ}

theorem orbit_power (hn : Odd n) {ζ : B2} (hz : IsPrimitiveRoot ζ n) (σ : Γ ℚ_[2]) :
    ∃ i : ℕ, integral2 σ ζ=ζ^(2^i) := by
  let := red2_char
  have hn0 : n≠0 := by obtain ⟨i,hi⟩ := hn;omega
  have : NeZero n := ⟨hn0⟩
  have hcast : (n:k2)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff k2 2]
    have := Nat.odd_iff.mp hn
    omega
  obtain ⟨i,hi⟩ := orbit_residue hn hz.pow_eq_one σ
  obtain ⟨e,_,he⟩ := hz.eq_pow_of_pow_eq_one
    (show (integral2 σ ζ)^n=1 by rw [←map_pow,hz.pow_eq_one,map_one])
  rw [←he,map_pow,map_pow] at hi
  have hr := reduce_primitive red2 hcast hz
  have hh := (hr.isOfFinOrder hn0).pow_eq_pow_iff_modEq.mp hi
  rw [←hr.eq_orderOf,hz.eq_orderOf] at hh
  exact ⟨i,he.symm.trans ((hz.isOfFinOrder hn0).pow_eq_pow_iff_modEq.mpr hh)⟩

theorem odd_frob (hn : Odd n) (σ : Γ ℚ_[2]) :
    ∃ i : ℕ, ∀ x : PadicAlgCl 2, x^n=1 → σ x=x^(2^i) := by
  have hn0 : n≠0 := by obtain ⟨i,hi⟩ := hn;omega
  have : NeZero n := ⟨hn0⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl 2) n
  have hnz : V2 ζ≤1 := by
    by_contra! h
    have ht := one_lt_pow₀ h hn0
    rw [←map_pow,hζ.pow_eq_one,map_one] at ht
    exact lt_irrefl _ ht
  let z : B2 := ⟨ζ,hnz⟩
  have hz : IsPrimitiveRoot z n :=
    IsPrimitiveRoot.of_map_of_injective (f:=algebraMap B2 (PadicAlgCl 2)) hζ
      (show Function.Injective (algebraMap B2 (PadicAlgCl 2)) from Subtype.val_injective)
  obtain ⟨i,hi⟩ := orbit_power hn hz σ
  have he : σ ζ=ζ^(2^i) := congrArg Subtype.val hi
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow,he,←pow_mul,mul_comm,pow_mul]

end AstraTame
#print axioms AstraTame.orbit_power
#print axioms AstraTame.odd_frob
