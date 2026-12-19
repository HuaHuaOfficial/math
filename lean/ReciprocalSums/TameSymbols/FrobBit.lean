import ReciprocalSums.TameSymbols.FrobTwo
import ReciprocalSums.TameSymbols.Five

/-!
# The dyadic Frobenius parity is the Kummer character of 5

A primitive cube root gives the radical −3. Its ratio with 5 is a
square over ℚ₂, and successive squarings alternate the two cube roots.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open scoped Classical

theorem minus_three : Cuts (-3:ℚ_[2]) urFive := by
  obtain ⟨χ,hχ⟩ := cuts_exists (by norm_num : (-3:ℚ_[2])≠0)
  have h : IsSquare (-15:ℚ_[2]) := by
    have hh : PadicInt.toZModPow 3 (-15:ℤ_[2])=1 := by
      rw [map_neg,map_ofNat]
      decide
    have hs := ReciprocalSums.Arithmetic.Scalar.square_of_one_mod_eight hh
    change IsSquare ((-(15:ℕ):ℤ_[2]):ℚ_[2]) at hs
    rw [PadicInt.coe_neg,PadicInt.coe_natCast,Nat.cast_ofNat] at hs
    exact hs
  have he : χ=urFive := by
    apply (hχ.eq_iff five_cut).mpr
    rw [show (-3:ℚ_[2])/5=(-15:ℚ_[2])/5^2 by norm_num]
    exact h.div (IsSquare.sq _)
  exact he ▸ hχ

theorem sign_nat {K : Type} [Field K] (n : ℕ) : sgnB K (n:ZMod 2)=(-1)^n := by
  induction n with
  | zero => simp [sgnB]
  | succ i ih => rw [Nat.cast_succ,sgnB_add,ih,pow_succ];simp [sgnB]

theorem cubic_root {K : Type} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ 3) :
    (2*ζ+1)^2= -3 := by
  have he : ζ≠1 := by
    intro h
    have := hz.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    omega
  have h : ζ^2+ζ+1=0 := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by
    linear_combination hz.pow_eq_one)).resolve_left (sub_ne_zero.mpr he)
  linear_combination 4*h

theorem cubic_power {K : Type} [Field K] [CharZero K] {ζ : K}
    (hz : IsPrimitiveRoot ζ 3) (m : ℕ) :
    2*ζ^(2^m)+1=(-1)^m*(2*ζ+1) := by
  induction m with
  | zero => simp
  | succ i ih =>
    have he : (2*ζ^(2^i)+1)^2= -3 := by
      rw [ih,mul_pow,cubic_root hz,←pow_mul,mul_comm i,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    rw [pow_succ 2 i,pow_mul,pow_succ (-1),mul_right_comm,←ih]
    linear_combination he/2

theorem frob_bit {σ : Γ ℚ_[2]} {i : ℕ}
    (h : ∀ x : PadicAlgCl 2, x^3=1 → σ x=x^(2^i)) :
    bits urFive σ=(i:ZMod 2) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl 2) 3
  have he : (2*ζ+1)^2=ι ℚ_[2] (-3) := by rw [cubic_root hζ,map_neg,map_ofNat]
  have h0 : 2*ζ+1≠0 := by intro hz;rw [hz,zero_pow (by decide : 2≠0),map_neg,map_ofNat] at he;norm_num at he
  apply sgnB_inj (k:=ℚ_[2])
  apply mul_right_cancel₀ h0
  rw [bits_sign,←minus_three.action he,sign_nat,map_add,map_one,map_mul,map_ofNat,h ζ hζ.pow_eq_one,
    cubic_power hζ]

end ReciprocalSums.TameSymbols
