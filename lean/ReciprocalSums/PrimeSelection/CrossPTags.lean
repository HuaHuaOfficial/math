import ReciprocalSums.PrimeSelection.CrossPTrail
import ReciprocalSums.LevelStructures.CrossKPay
import ReciprocalSums.Cohomology.CrossMDescent
import ReciprocalSums.CMForms.CMPulseRailTag

/-! The actual central and high tags come from a common admissible grid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Tate.DyadicMarker CM.Return CM.Return.Landing
open CM.AxisPair.Hilbert CM.AxisPair.Facing CM.AxisPair.PrincipalTest
open CM.Dyadic CM.QSeries CM.QSeries.Quay CM.QSeries.Jet
open ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical nonZeroDivisors
namespace Pulse
local notation "K₂" => ℂ_[2]
open Stream
open CM.AxisPair.Pulse (sectionAt cut_slice marker_pos layer_nice)
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π π':A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {x:ClassGroup A→ℤ_[2]ˣ} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {α β:ℚ} {J:Model}

theorem base_tame {r:ℕ} [Fact r.Prime] (o:Oriented A f) (e:A→+*ℤ_[2])
    (π π':A→+*ZMod N) (R:Reps A N q) (P:Split A r)
    (i:ClassGroup A) (t:(ZMod r)ˣ) (u:ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (α β:ℚ) (l:ℤ) :
    l • liveTrack o e π π' (CM.AxisPair.Angle.layer R P (i,t)) ιc J α β u 0=
      Angle.pay ιc J α β l o π' R P (i,t):=by
  simp only [liveTrack,CM.QSeries.Quay.layer,CM.AxisPair.Pulse.cut_zero,marker,ite_true,Angle.pay]

theorem high_tame {r:ℕ} [Fact r.Prime] (π π':A→+*ZMod N)
    (D:Fibre e o n) (R:Reps A N q) (P:Split A r) (i:ClassGroup A)
    (t:(ZMod r)ˣ) (x:ClassGroup A→ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (α β:ℚ) (l:ℤ) :
    l • liveTrack o e π π' (CM.AxisPair.Angle.layer R P (i,t)) ιc J α β (x i) (n+2)=
      Angle.raised ιc J α β l o π R P D (sectionAt n x i,t):=by
  unfold liveTrack CM.QSeries.Quay.layer
  rw [marker_pos,cut_slice P i t D R x]
  rfl


variable {χ:Quad ℚ} {g:ℤ_[2]ˣ→cutGroup χ} {r:ℕ} [Fact r.Prime]

theorem packet_at {Y:ℕ→Geom α β} (ι:AA→+*K₂) (δ:ℚ)
    (h1:g 1=1) (hn:admissible N n)
    (hs:∀s:Grid Bool,GridFits N s →
      (fun v=>Triad.tag ι (δ:K₂) (move α β (g (s.turn v)) (Y (s.atLevel v))))∈s.row) :
    ‖Triad.tag ι (δ:K₂) (Y n)‖≤1:=by
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^n)
  let s:Grid Bool:=⟨n,ζ,hζ,(fun t=>if t then n else 0),
    (fun t=>by split <;> omega),(fun _=>1),false⟩
  have hf:GridFits N s:=by
    refine ⟨rfl,rfl,?_⟩
    intro t
    cases t with
    | false => exact .inl rfl
    | true => exact hn
  have e':=packet_bound s.small (hs s hf) true
  change ‖Triad.tag ι (δ:K₂) (move α β (g 1) (Y n))‖≤1 at e'
  rw [h1] at e'
  rw [move_one] at e'
  exact e'

variable [Ring.HasFiniteQuotients A]

theorem actual_tags (hd:2∣N) (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hn:r.Coprime N) (ι:AA→+*K₂) (δ:ℚ)
    (h0:∀{B:AddSubgroup A},OddSpan B→covered π B→∀u:ℤ_[2]ˣ,∀j:ℕ,
      admissible N j → ‖Triad.tag ι (δ:K₂) (liveTrack o e π π' B ιc J α β u j)‖≤1) :
    (∀d,‖Triad.tag ι (δ:K₂) (Angle.pay ιc J α β 1 o π' R P d)‖≤1) ∧
    ∀{n:ℕ},admissible N (n+2)→∀D:Fibre e o n,∀d,
      ‖Triad.tag ι (δ:K₂) (Angle.raised ιc J α β 1 o π R P D d)‖≤1:=by
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨hw,hc⟩:=layer_nice (π:=π) hd R P hr hn (i,t)
    have e0:=base_tame o e π π' R P i t 1 ιc J α β 1
    rw [one_smul ℤ] at e0
    rw [←e0]
    exact h0 hw hc 1 0 (.inl rfl)
  intro n ha D
  rintro ⟨⟨i,u⟩,t⟩
  obtain ⟨hw,hc⟩:=layer_nice (π:=π) hd R P hr hn (i,t)
  have e0:=high_tame π π' D R P i t (fun _=>Tate.lift u) ιc J α β 1
  rw [one_smul ℤ,sectionAt,Tate.lift_spec] at e0
  rw [←e0]
  exact h0 hw hc _ _ ha

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
