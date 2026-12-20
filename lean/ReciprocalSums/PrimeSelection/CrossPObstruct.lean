import ReciprocalSums.PrimeSelection.CrossPQuart
import ReciprocalSums.PrimeSelection.CrossPOther
import ReciprocalSums.SimultaneousPrimes.CrossLocalCup

/-! A twisted defect of either parity is impossible. The real place
and every conjugate decomposition group are accounted for. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 920000

variable {a c:Mark} {h:Γ ℚ→Scalar} {χ:Quad ℚ} {φ:UnitPlane} {T ℓ:ℕ} [hℓ:Fact ℓ.Prime]

theorem Prize.local_bit (hc:Prize a c h T ℓ) (t:Γ ℚ) :
    CharOn ⊤ (fun g:Γ ℚ_[ℓ] => h (atVertex ℓ t g)) := by
  refine ⟨hc.law.lc.pre (atVertex ℓ t).continuous,?_⟩
  intro g _ j _
  change h (atVertex ℓ t (g*j))=h (atVertex ℓ t g)+h (atVertex ℓ t j)
  rw [map_mul,hc.law.prod,plane,hc.vc t g]
  simp [br]

theorem Defect.cut_prime (H:Defect χ a c φ) (hc:Prize a c h T ℓ) (t:Γ ℚ) :
    Split (decomp (Center.cutGroup χ) (site ℓ) t) 4
      (Compass.localValue (site ℓ) t (correct χ h φ)) := by
  rw [H.local_formula h t (v:=site ℓ) (hc.va t) (hc.vc t)]
  apply split_identity
  intro g hg j _
  have he : χ (twistedRes (site ℓ) t g)=1 := hg
  simp only [bits,he,ite_true,zero_mul,ReciprocalSums.WeilPairing.Descent.encode]

theorem Prize.obstruct (hc:Prize a c h T ℓ) (hd:Cuts (-(ℓ:ℚ)) χ)
    (ht:2≤T) (H:Defect χ a c φ) (hs:SmallSplit ℓ φ) (hq:QuietAt T ℓ χ φ) : False := by
  have hn : -(ℓ:ℚ)<0 := neg_neg_of_pos (by exact_mod_cast hℓ.out.pos)
  obtain ⟨f,hf,eq⟩ := H.square h
  have hx := one_four hn hd (H.cycle hc.law) (H.core hc.law) hf eq
    (H.other hc hd ht hs hq) (H.cut_prime hc) 1
  rw [H.local_formula h 1 (v:=site ℓ) (hc.va 1) (hc.vc 1)] at hx
  have hoc : SplitOn ⊤ (fun g j:Γ ℚ_[ℓ] =>
      bits χ (twistedRes (site ℓ) 1 g) * h (atVertex ℓ 1 j)) :=
    decode_trim (F:=atSite (site ℓ)) isClosed_univ hx
  exact cup_at_prime hc.active.residue (hc.local_bit 1) (hc.found 1) χ hd 1
    (fun g hg => hc.inert _ hg) hoc

end ReciprocalSums.CrossPrime.Govern
