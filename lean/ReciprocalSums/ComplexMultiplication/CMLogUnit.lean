import ReciprocalSums.LocalFields.OneFull
import ReciprocalSums.Descent.Digit

/-! Use the same normalized local logarithm as the CM translation
parameters for the Galois character. This fixes the unit ambiguity. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

def logarithm : ℤ_[2]ˣ →* ReciprocalSums.OnePlace.Dyadic where
  toFun u := Multiplicative.ofAdd (log4 u)
  map_one' := congrArg Multiplicative.ofAdd ((log4_spec _).trivial_iff.mpr (by simp))
  map_mul' u v := congrArg Multiplicative.ofAdd (log4_mul u v)

theorem logarithm_cont : Continuous logarithm := by
  change Continuous log4
  apply digit_cont
  intro n
  have he : (fun g => digits n (log4 g)) =
      (fun g => digit n (unitLevel n g)) := funext fun g => (digit_red n g).symm
  rw [he]
  exact (show Continuous (digit n) from continuous_of_discreteTopology).comp (unitLevel_cont n)

theorem logarithm_onto : Function.Surjective logarithm := by
  obtain ⟨v,hv⟩ := digit_onto 1 1
  obtain ⟨u,hu⟩ := redU_onto (by decide : 1≤1+2) v
  obtain ⟨Q,hQ,hc⟩ := prime_above Nat.prime_two
  obtain ⟨g,_,hg⟩ := cyc_at_inertia Q u
  have he : digits 1 (log4 (cyc g))=1 := by
    rw [hg]
    exact (digit_red _ u).symm.trans (by rw [hu,hv])
  have hs := onto_unit (s:=g) (logarithm.comp cyc) (logarithm_cont.comp cyc_cont)
    (unit_digit he)
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨cyc x,hx⟩

theorem logarithm_direction : UnitDirection logarithm := by
  refine ⟨logarithm_cont,logarithm_onto,?_⟩
  intro x n
  change red n (log4 x)=0 ↔ _
  rw [kernel]
  apply or_congr <;> constructor <;> intro h
  · exact congrArg Units.val h
  · exact Units.ext h
  · exact congrArg Units.val h
  · exact Units.ext h

variable {H : Subgroup GI} {S : Finset ℕ} {ω : ZI}
  {D : H →* ℤ_[2]ˣ} {θ : H →* ReciprocalSums.OnePlace.Dyadic}

theorem log_galois (h : Full ω D) (hu : UniversalDirection H) (hv : Visible H S θ) :
    Visible H S (logarithm.comp D) ∧ LocalFormula ω (logarithm.comp D) logarithm :=
  h.postcompose hu hv logarithm_direction

end ReciprocalSums.CMCharacters
