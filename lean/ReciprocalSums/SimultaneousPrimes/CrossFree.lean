import ReciprocalSums.WeilPairing.Full
import ReciprocalSums.WeilPairing.Odd

/-! On a single chosen branch one can test unramifiedness only on the
inertia subgroup for that branch. No uniformity over other primes above
the same place is assumed. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Repair ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.WeilPairing.Unramified ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Bank Finset
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem free_at_prime (p:ℕ) [Fact p.Prime] (ho:p≠2) (a:GI)
    {e:ℕ} {c:Γ ℚ_[p]→Γ ℚ_[p]→(Ω ℚ_[p])ˣ}
    (hc:Cycle ⊤ (2^e) c)
    (hz:∀ Q:Ideal ZI, ∀ [Q.IsPrime] [CharP (ZI ⧸ Q) p],
      ∀ i, Branch p a Q i → ∀ g, InQ Q (atVertex p a g) → ∀ f, c g f=1 ∧ c f g=1) :
    Split ⊤ (2^e) c:=by
  let U:Subgroup (Γ ℚ_[p]):=⊤
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=isOpen_univ
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨Q,hq,hp,i,hs⟩:=branch (r:=p) a
  let ε:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p a).continuous.comp continuous_subtype_val
  let I:Set U:={x|InQ Q (ε x)}
  have hr:Rings I:=prime_rings (p:=p) ε hε Q (fun g=>hs.stable g.val)
  obtain ⟨b,hb,hsum,hne,hb0⟩:=open_angle ho U ou a
  have hi (x:U) (hx:x∈I) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  exact free_split ou hr hb hsum hne (fun g hg=>hb0 g (hi g hg)) hc
    (fun g hg f=>hz Q i hs g.val hg f.val)

theorem free_at (p:ℕ) [Fact p.Prime] (ho:p≠2) (a:GI)
    {e:ℕ} {c:Γ ℚ_[p]→Γ ℚ_[p]→(Ω ℚ_[p])ˣ}
    (hc:Cycle ⊤ (2^e) c)
    (hz:∀ Q i, Branch p a Q i → ∀ g, InQ Q (atVertex p a g) → ∀ f, c g f=1 ∧ c f g=1) :
    Split ⊤ (2^e) c:=
  free_at_prime p ho a hc (fun Q _ _ => hz Q)

end ReciprocalSums.CrossPrime
end
