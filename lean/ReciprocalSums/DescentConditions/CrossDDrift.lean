import ReciprocalSums.DescentConditions.CrossDSlab
import ReciprocalSums.GaloisActions.CrossGBeamPrice
import ReciprocalSums.LocalOperators.Rudder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave Branch old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open Radial (Strict Tape)
open OddBound (Vect)
open Triad.FixedOdd
open Artin (act)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Braid (subPlace Motion roll roll_value height_congr roll_first roll_second)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass.Lens Finset
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r N C:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {u:Oˣ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem moving_invoice (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂},
    (∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}, Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e X→
    ∀(Y:GI→Address n (height r)→Geom α β) (d:GI) (c:Q.space k),
      1≤C→Invoice (cutGroup χ) b e C (strand A i α β a X c) Y r d:=by
  obtain ⟨w,hw⟩:=eventually_atTop.1 (Moving.beam_price Q u hn hk e)
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb s v B F ha X hx Y d c hc
  obtain ⟨hbeam,hpay⟩:=hw (height r) hh
  have hvtx:=moving_vertex hχ ho hd hg d
  have hlive:Hand (b ∘ atVertex r d):=hb.rotor_at hvtx
  have h₂:r≠2:=fun h=>ho (dvd_of_eq h)
  have hα':(α:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r]) (Rat.castHom ℚ_[r]).injective).mpr hα
  have hm':(β:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hm
  have hl':(α:ℚ_[r])≠(β:ℚ_[r]):=(Rat.castHom ℚ_[r]).injective.ne hl
  have h₁ (y:Γ ℚ_[r]) (hy:atVertex r d y∈cutGroup χ):
      ((b ∘ atVertex r d) y).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n (atVertex r d y):=
    roll_first u n _ hy
  have h₀ (y:Γ ℚ_[r]) (z:cutGroup χ) (hy:atVertex r d y=z.val) (h:ψ z=1):
      ((b ∘ atVertex r d) y).2=0:=by
    change (roll θ r ψ u n (atVertex r d y)).2=0
    rw [roll_second u n _ z hy,h]
    rfl
  obtain ⟨bas⟩:=Q.register k
  have hcost:=hpay hα' hm' hl' h₂ (height_congr hr.out) d hθ hg hv ht hs hlive u
    (fun y hy=>Or.inl (h₁ y hy)) h₀ (dock A i r d hx)
    (dock_law A he hx hbeam hvtx hlive ha)
    (dock_near A hx bas)
  obtain ⟨y,hy⟩:=hcost
  refine ⟨1,0,hc,Or.inl ?_⟩
  rw [pow_one]
  exact pier A hx hbeam hlive ⟨y,fun g _=>hy g⟩ c


end ReciprocalSums.CrossPrime.Triad.Braid
end
