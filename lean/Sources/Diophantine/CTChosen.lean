import DotsPrimitiveDomain
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The chosen primitive root gives a faithful test over the chosen constants
No algebraic closure is chosen in place of the given character or coefficient embedding.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace DotsCurve.Horizontal
open scoped Classical nonZeroDivisors

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {F : Type} [Field F] {n : ℕ}

theorem signed_half {θ : AddChar (ZMod (2^(n+1))) F} (hθ : θ.IsPrimitive) :
    θ 1 ^ (2^n) + 1 = 0 := by
  have hp : θ 1 ^ (2^n) ≠ 1 := by
    rw [Ne,←AddChar.map_nsmul_eq_pow,AddChar.IsPrimitive.zmod_char_eq_one_iff _ hθ,
      nsmul_eq_mul,mul_one,CharP.cast_eq_zero_iff _ (2^(n+1))]
    exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hs : (θ 1 ^ (2^n))^2 = 1 := by
    rw [←pow_mul,←pow_succ,←AddChar.map_nsmul_eq_pow,
      AddChar.IsPrimitive.zmod_char_eq_one_iff _ hθ,nsmul_eq_mul,mul_one,
      CharP.cast_eq_zero_iff _ (2^(n+1))]
  apply (mul_eq_zero.mp (show (θ 1 ^ (2^n)-1)*(θ 1 ^ (2^n)+1)=0 by
    linear_combination hs)).resolve_left
  exact sub_ne_zero.mpr hp

theorem chosen_embedding (hi : Irreducible (2:O)) {κ : O →+* F}
    (hκ : Function.Injective κ) {θ : AddChar (ZMod (2^(n+1))) F} (hθ : θ.IsPrimitive) :
    ∃ π : RootRing O n →+* F, Function.Injective π ∧
      (∀ x : O, π (AdjoinRoot.of (shift O n) x) = κ x) ∧
      π (character O n) = θ 1 := by
  have hz : (shift O n).eval₂ κ (θ 1-1)=0 := by
    change ((1+Polynomial.X : Polynomial O)^(2^n)+1).eval₂ κ (θ 1-1)=0
    rw [Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_add,
      Polynomial.eval₂_one,Polynomial.eval₂_X,show 1+(θ 1-1)=θ 1 by ring]
    exact signed_half hθ
  let π : RootRing O n →+* F := AdjoinRoot.lift κ (θ 1-1) hz
  have he (x : O) : π (AdjoinRoot.of (shift O n) x)=κ x := AdjoinRoot.lift_of hz
  refine ⟨π,?_,he,?_⟩
  · let : IsDomain (RootRing O n) := character_domain hi n
    let : Algebra.IsIntegral O (RootRing O n) := AdjoinRoot.isIntegral_of_monic (shift_monic O n)
    rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
    intro x hx
    change π x=0 at hx
    change x=0
    by_contra hn
    obtain ⟨y,_,b,hb,hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=O) x).exists_ne_zero_eq_adjoin_mul
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    have h := congrArg π hy
    change π (x*y)=π (AdjoinRoot.of (shift O n) b) at h
    rw [map_mul,hx,zero_mul,he] at h
    exact hb (hκ (h.symm.trans (map_zero _).symm))
  rw [character,map_add,map_one,show π (AdjoinRoot.root (shift O n))=θ 1-1
    from AdjoinRoot.lift_root hz,show 1+(θ 1-1)=θ 1 by ring]

theorem chosen_dyadic {θ : AddChar (ZMod (2^(n+1))) ℂ_[2]} (hθ : θ.IsPrimitive) :
    ∃ π : RootRing ℤ_[2] n →+* ℂ_[2], Function.Injective π ∧
      (∀ x : ℤ_[2], π (AdjoinRoot.of (shift ℤ_[2] n) x) =
        algebraMap ℚ_[2] ℂ_[2] (algebraMap ℤ_[2] ℚ_[2] x)) ∧
      π (character ℤ_[2] n) = θ 1 := by
  have hh : Function.Injective (algebraMap ℤ_[2] ℚ_[2]) := fun _ _ h => Subtype.ext h
  have hi : Irreducible (2:ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)
  exact chosen_embedding hi
    (κ:=(algebraMap ℚ_[2] ℂ_[2]).comp (algebraMap ℤ_[2] ℚ_[2]))
    ((algebraMap ℚ_[2] ℂ_[2]).injective.comp hh) hθ

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.signed_half
#print axioms DotsCurve.Horizontal.chosen_embedding
#print axioms DotsCurve.Horizontal.chosen_dyadic
end