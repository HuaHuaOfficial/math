import ReciprocalSums.TameSymbols.FrobBit

/-!
# Simultaneous localization of the cyclotomic character and the radical 5

The comparison works for any field embedding into ℚ₂, using the actual
restriction map on absolute Galois groups.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer
open scoped Classical
variable {K : Type} [Field K] {r : ℕ} [hr : Fact r.Prime] {ζ : Ω K}

theorem local_exponent (ho : Odd r) (hζ : IsPrimitiveRoot ζ r) (F : K →+* ℚ_[2])
    (σ : Γ ℚ_[2]) :
    ∃ i : ℕ, (hζ.autToPow K (resGal F σ):ZMod r)=2^i ∧ bits urFive σ=(i:ZMod 2) := by
  obtain ⟨i,hi⟩ := odd_frob ((by decide : Odd 3).mul ho) σ
  obtain ⟨j,_,hj⟩ := compatible F
  have h (x : PadicAlgCl 2) (hx : x^3=1) : σ x=x^(2^i) :=
    hi x (by rw [pow_mul,hx,one_pow])
  have hz : (resGal F σ) ζ=ζ^(2^i) := by
    apply j.injective
    rw [hj,map_pow]
    apply hi
    rw [mul_comm 3 r,pow_mul,←map_pow,hζ.pow_eq_one,map_one,one_pow]
  have he := (hζ.isOfFinOrder hr.out.ne_zero).pow_eq_pow_iff_modEq.mp
    ((hζ.autToPow_spec K (resGal F σ)).trans hz)
  rw [←hζ.eq_orderOf,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
    Nat.cast_pow,Nat.cast_ofNat] at he
  exact ⟨i,he,frob_bit h⟩

end ReciprocalSums.TameSymbols
