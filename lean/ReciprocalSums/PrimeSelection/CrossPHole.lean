import ReciprocalSums.PrimeSelection.CrossPBinary
import ReciprocalSums.SimultaneousPrimes.CrossSingleCup

/-! Two rational reciprocity consequences. Both descend along the
actual negative character, and preserve the specified missing place. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {a c : Mark} {χ : Quad ℚ} {d : ℚ} {z : Function2}

theorem governs_at (hl : ∀ v t, localZero (plane a c) v t) :
    ∃ h, Governs a c h := by
  obtain ⟨χ,hχ⟩ := cuts_exists (by norm_num : (-1:ℚ)≠0)
  let H := Center.cutGroup χ
  have hH : IsClosed (H:Set G) := H.isClosed_of_isOpen (Center.cut_open χ)
  obtain ⟨x,ψ,b,hx,hb,e⟩ := recover_negative (by norm_num : (-1:ℚ)<0)
    hχ (plane_class a c) (quiet_plane a c hH) (fun v t => (hl v t).at_cut H)
  apply governs_of_split
  apply restore_split (b:=b) hb
  rw [e]
  apply cup_minus hχ hx
  intro v
  have hv := (localZero.adjusted (v:=v) (t:=1) hb).mpr (hl v 1)
  rw [e] at hv
  exact hv

theorem one_hole {ℓ : ℕ} [Fact ℓ.Prime] (hd : d<0) (hχ : Cuts d χ)
    (hc : ClassOn ⊤ z) (hu : BinaryCore (Center.cutGroup χ) z)
    (hl : ∀ v, v≠site ℓ → ∀ t, localZero z v t)
    (hs : ∀ t, localCut (Center.cutGroup χ) z (site ℓ) t) :
    ∀ t, localZero z (site ℓ) t := by
  have ht : ∀ v t, localCut (Center.cutGroup χ) z v t := by
    intro v t
    by_cases h : v=site ℓ
    · rw [h]; exact hs t
    exact (hl v h t).at_cut _
  obtain ⟨x,ψ,b,hx,hb,e⟩ := recover_negative hd hχ hc hu ht
  intro t
  apply (localZero.adjusted hb).mp
  rw [e]
  refine cup_one hχ hx (ℓ:=ℓ) ?_ t
  intro v hv
  have hw := (localZero.adjusted (v:=v) (t:=1) hb).mpr (hl v hv 1)
  rw [e] at hw
  exact hw

end ReciprocalSums.CrossPrime.Govern
