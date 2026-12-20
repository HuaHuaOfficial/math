import ReciprocalSums.Quantitative.Intersections
import ReciprocalSums.SimultaneousPrimes.CrossArc

/-! Preparation of one genuine frame. All old costs stay unchanged. The
angular chart, row index, size cutoff and ideal charge are chosen before
the enlarged progression, without any condition on the later prime tuple. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.CrossPrime
open ReciprocalSums.PrimesInNumberFields (orient)
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
set_option autoImplicit false
set_option maxHeartbeats 560000

namespace NormPlane

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}
variable {D : Frame κ}

theorem transportPlane {F F' : Forms κ} (N : NormPlane F e) (he : F' = F) :
    ∃ N' : NormPlane F' e, N'.index = N.index ∧ N'.charge = N.charge := by
  subst F'
  exact ⟨N,rfl,rfl⟩

theorem prepare_frame (N : NormPlane D.forms e) (h : Admissible D) :
    ∃ F : Frame κ, Refinement F D ∧ ∃ N' : NormPlane F.forms e, Prepared F N' := by
  let k := max (ReciprocalSums.Quantitative.Sieve.limit κ) (ReciprocalSums.Quantitative.Upper.cut D.forms)
  let L := N.index * N.charge * Nat.factorial k
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos N.index_pos N.pos) (Nat.factorial_pos _)
  obtain ⟨F,hF,hback,-,hl,hcost⟩ := h.prepare hL
  obtain ⟨N',hi,hc⟩ := N.transportPlane hback.forms
  refine ⟨F,hback,N',⟨⟨hF,?_,?_⟩,?_,?_⟩⟩
  · rw [hi]
    exact (show N.index ∣ L from dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hl
  · rw [bill,hc,mul_comm]
    exact (mul_dvd_mul (dvd_refl (G F none)) (show N.charge ∣ L from
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans (hcost none)
  · intro i
    exact (dvd_mul_right (G F (some i)) L).trans (hcost (some i))
  · intro p hp ho
    have hlp : k < p := by
      by_contra! he
      exact ho ((hF.support p).mpr ⟨hp,
        (show p ∣ L from dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos he) _).trans hl⟩)
    rw [hback.forms]
    exact ⟨((le_max_left _ _).trans hlp.le),(le_max_right _ _).trans_lt hlp⟩

end NormPlane

end ReciprocalSums.CrossKai
