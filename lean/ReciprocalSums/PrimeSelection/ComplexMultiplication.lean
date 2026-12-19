import ReciprocalSums.PrimeSelection.CrossPJoint
import ReciprocalSums.PrimeSelection.CrossPOrders
import ReciprocalSums.Descent.Tame
import ReciprocalSums.Descent.SplitPrimes.Shape

/-! One actual wide-level CM choice. The principal subgroup, Opposed
tests, true Eisenstein unit and the cleared chart use the same prime.
Even the auxiliary odd prime may be taken after this prime if bounded. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (WithEis tame)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert (ClearAt clean_at_all)
open ReciprocalSums.EllipticCurves.TateImage (RealConj real_exists)
open Filter UpperHalfPlane
open scoped Classical ComplexConjugate

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T N q : ℕ} {M : Model}

theorem JointBase.eis [Fact p.Prime] [Fact q.Prime]
    (h : JointBase V τ T p χ (tame N)) (hN : 0<N) (hd : 2∣N)
    (ht : 4*N≤T) (h₂ : q≠2) (hT : q≤T) (hn : q.Coprime N) :
    letI := cut_number_field h.cut.cuts
    Nonempty (WithEis (cutField χ) p N q) :=
  h.cut.clean.with_eis h.cut.cuts h.above hN hd ht h₂ hT hn

theorem Packet.clear_base (P : Packet α β) (h : P.jammed)
    (ht : RealConj τ) (hN : 1<N)
    (he : ∀ᶠ z:ℍ in atImInfty, chart M N z 2≠0) :
    ∃ V : Axes (Geom α β), Four V τ ∧
      ∀ T:ℕ, ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ),
        JointBase V τ T p χ (tame N) ∧ ClearAt M N p := by
  obtain ⟨V,hV,hbase⟩ := P.joint_base h ht
  obtain ⟨B,hB⟩ := clean_at_all M hN he
  have hs : ∀q∈tame N,q.Prime ∧ ¬q∣2 := by
    intro q hq
    obtain ⟨h₂,h'⟩ := Finset.mem_erase.mp hq
    have hp := (Nat.mem_primeFactors.mp h').1
    exact ⟨hp,fun hd => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)⟩
  refine ⟨V,hV,?_⟩
  intro T
  obtain ⟨p,hp,χ,c⟩ := hbase (max T B) (tame N) hs
  exact ⟨p,hp,χ,c.mono (le_max_left T B),hB p ((le_max_right T B).trans_lt c.cut.clean.large) hp.out⟩

theorem Packet.cm_base (P : Packet α β) (h : P.jammed) (hN : 1<N) (hd : 2∣N)
    (he : ∀ᶠ z:ℍ in atImInfty, chart M N z 2≠0) :
    ∃ (τ:Γ ℚ) (ιc:AA→ₐ[ℚ]ℂ) (V:Axes (Geom α β)),
      (∀z:AA,ιc (τ z)=conj (ιc z)) ∧ Four V τ ∧
      ∀ (T q:ℕ) [Fact q.Prime], q≠2 → q.Coprime N →
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (c:JointBase V τ (T+q+4*N) p χ (tame N)),
        letI := cut_number_field c.cut.cuts
        ClearAt M N p ∧ Nonempty (WithEis (cutField χ) p N q) := by
  obtain ⟨τ,ht⟩ := real_exists
  obtain ⟨V,hV,hs⟩ := P.clear_base h ht hN he
  obtain ⟨ιc,hι⟩ := ht
  refine ⟨τ,ιc,V,hι,hV,?_⟩
  intro T q hq ho hn
  obtain ⟨p,hp,χ,c,hc⟩ := hs (T+q+4*N)
  exact ⟨p,hp,χ,c,hc,c.eis (by omega) hd (by omega) ho (by omega) hn⟩

end ReciprocalSums.CrossPrime.Triad
