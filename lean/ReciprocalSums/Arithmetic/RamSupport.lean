import ReciprocalSums.ScalarActions.Valuation
import ReciprocalSums.TameSymbols.Radical

/-!
# Unramified finite extensions force even Kummer valuations

If a radical is a square in a finite extension and the chosen finite
place has ramification index one, its normalized valuation is even.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open IsDedekindDomain HeightOneSpectrum ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer
open scoped Classical WithZero
variable {A K L B : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B]
    [Field K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

theorem valuation_square (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] (he : w.asIdeal.ramificationIdx A=1)
    (u : Kˣ) (h : IsSquare (algebraMap K L (u:K))) :
    v.valuationOfNeZeroMod 2 (classMap K u)=1 := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp h
  have h0 : x≠0 := by
    intro hz
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr u.ne_zero
      (by rw [hx,hz,zero_pow (by decide : 2≠0)])
  let y := Units.mk0 x h0
  have hv : v.valuationOfNeZero u=(w.valuationOfNeZero y)^2 := by
    apply WithZero.coe_inj.mp
    rw [valuationOfNeZero_eq,WithZero.coe_pow,valuationOfNeZero_eq]
    have hh := valuation_liesOver L v w (u:K)
    rw [he,pow_one,hx,map_pow] at hh
    exact hh
  rw [val_mod_iff,hv,sq]
  exact ⟨(w.valuationOfNeZero y).toAdd,(two_mul _).symm⟩

theorem restrict_square {k l : Type} [Field k] [Field l] [CharZero k]
    [CharZero l] (F : k →+* l) (u : kˣ)
    (h : ∀ σ, ReciprocalSums.TameSymbols.bits (squareEquiv k (classMap k u)) (resGal F σ)=0) :
    IsSquare (F (u:k)) := by
  have ht : ReciprocalSums.Selmer.restrict F (character u)=1 := bits_ext h
  have hh := (((cuts_character u).restrict F).eq_iff cuts_one).mp ht
  rwa [div_one] at hh

end ReciprocalSums.TameSymbols
