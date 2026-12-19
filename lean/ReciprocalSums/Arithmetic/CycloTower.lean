import ReciprocalSums.Arithmetic.CycloIndex

/-!
# Adjoining tame roots preserves unramified places off the conductor
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField
variable {R L M : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R] [CharZero R]
    [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]
    [Algebra R (𝓞 L)] [Algebra R (𝓞 M)] [IsScalarTower R (𝓞 L) (𝓞 M)]
    [Module.IsTorsionFree R (𝓞 L)] [Module.IsTorsionFree R (𝓞 M)]
    [Module.Finite R (𝓞 L)] [Module.Finite R (𝓞 M)]
    {r : ℕ} [NeZero r] [IsCyclotomicExtension {r} L M]

theorem cyclo_tower {v : Ideal R} (hv : v≠⊥) (hr : (r:R)∉v)
    (hun : Algebra.IsUnramifiedIn (𝓞 L) v) : Algebra.IsUnramifiedIn (𝓞 M) v := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP hPv
  let u := under (𝓞 L) P
  have ho : P.LiesOver u := by rw [liesOver_iff]
  have hu : u.LiesOver v := by
    rw [liesOver_iff,show u=under (𝓞 L) P from rfl,under_under,←P.over_def v]
  have hu' : u.IsPrime := inferInstanceAs ((under (𝓞 L) P).IsPrime)
  have : P.IsMaximal := hP.isMaximal (ne_bot_of_liesOver_of_ne_bot hv P)
  have : u.IsMaximal := hu'.isMaximal (ne_bot_of_liesOver_of_ne_bot hv u)
  rw [mem_of_liesOver u v,map_natCast] at hr
  rw [ramificationIdx_tower u P,hun.ramificationIdx_eq_one hu,cyclo_index u hr P,one_mul]

end ReciprocalSums.TameSymbols
