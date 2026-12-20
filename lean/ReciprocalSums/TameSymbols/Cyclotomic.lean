import ReciprocalSums.TameSymbols.Digits
import ReciprocalSums.Arithmetic.RamTransverse

/-!
# The cyclotomic comparison action

This is the ordinary cyclotomic action. Its low coefficients will be
compared with those of an anticyclotomic action using ramification.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {r : ℕ} [hr : Fact r.Prime]
    {ζ : Ω K} {χ : Quad K}

omit [CharZero K] in
theorem fixed_exponent (hζ : IsPrimitiveRoot ζ r) {σ : Γ K} (h : σ ζ=ζ) :
    hζ.autToPow K σ=1 := by
  have hh := (hζ.isOfFinOrder hr.out.ne_zero).pow_eq_pow_iff_modEq.mp
    (((hζ.autToPow_spec K σ).trans h).trans (pow_one ζ).symm)
  rw [←hζ.eq_orderOf,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_one] at hh
  exact Units.ext hh

theorem cyclotomic (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r) (hχ : Cuts (r:K) χ)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a) :
    ∃ P : Γ K → PS, ActTo 4 P ∧ (∀ σ, coeff 1 (P σ)=bits χ σ) ∧
      (∀ F : K →+* ℚ_[2], DyadicAction P F) ∧ ∀ σ, σ ζ=ζ → P σ=1 := by
  obtain ⟨g,e,hg,he,hq⟩ := cyclic_log hr8
  let E : (ZMod r)ˣ → ℕ := fun x => if x=1 then 0 else e x
  have hE (x : (ZMod r)ˣ) : g^(E x)=x := by
    by_cases hx : x=1
    · simp [E,hx]
    simp [E,hx,he]
  have hh := act_seven hr8 hζ hg hE
  refine ⟨tameAction hζ E,⟨hh.1,fun i hi => hh.2 i (by omega)⟩,
    act_linear hr8 hζ hE hq hχ,act_dyadic hr8 hζ hg hE hq ha,?_⟩
  intro σ hσ
  rw [tameAction,fixed_exponent hζ hσ]
  simp [E,twist]

omit [CharZero K] in
theorem cyclotomic_vanish {L : Type} [Field L] [Algebra K L]
    {P : Γ K → PS} (hζ : IsPrimitiveRoot ζ r) (hf : ∀ σ, σ ζ=ζ → P σ=1)
    (hs : ∃ z : L, IsPrimitiveRoot z r) (σ : Γ L) :
    P (resGal (algebraMap K L) σ)=1 := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨j,_,hj⟩ := compatible (algebraMap K L)
  have hi := hz.map_of_injective (ι L).injective
  obtain ⟨i,_,he⟩ := hi.eq_pow_of_pow_eq_one
    (show (j ζ)^r=1 by rw [←map_pow,hζ.pow_eq_one,map_one])
  apply hf
  apply j.injective
  rw [hj,←he,map_pow,AlgEquiv.commutes]

end ReciprocalSums.TameSymbols
