import ReciprocalSums.ModularForms.CrossHFlip
import ReciprocalSums.LocalRamification.RamTransform

/-! One integral polynomial for all prescribed adjacent true levels, tuned
at the original centre, and the same pair of signs on every shell. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Tate.DyadicMarker CM.Return CM.Return.Landing
open CM.AxisPair CM.AxisPair.Hilbert CM.AxisPair.Facing
open CM.Dyadic CM.Velu CM.QSeries CM.QSeries.Quay CM.QSeries.Jet
open Tube Tube.WireLog Filter UpperHalfPlane WeierstrassCurve
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.Selmer (Quad Cuts Γ ι)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical Topology nonZeroDivisors
namespace Stream
local notation "K₂" => ℂ_[2]
variable {α β δ:ℚ} {N p n j:ℕ} {M:Model} {z:ℍ} {χ:Quad ℚ}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

open CM.AxisPair.PrincipalTest CM.Tate.Wire.Coherent
variable {A:Type} [CommRing A] {f:Form p N}

def actualPhases (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (L:AddSubgroup A) (ιc:AA→+*ℂ) (M:Model) (u:ℤ_[2]ˣ) (g:ℤ_[2]ˣ→cutGroup χ)
    (G:Geom α β→+K₂) : Tracks :=
  fun n w=>G (move α β (g (Tate.lift w)) (liveTrack o e π π' L ιc M α β u (n+2)))

theorem amice_tracks [NeZero N] (D:ComplexFrame α β)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hN:1<N) (h4:4∣N)
    (support:Series.Supports (E α β) N)
    (pk:Packet α β) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:D.Match M N 0 δ) (hp:D.Param M hN 0 ((δ:ℂ)/D.r)) :
    ∃ B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
      [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
      [Module.Finite ℤ A] {p:ℕ} [Fact p.Prime] {f:Form p N}
      {π π':A→+*ZMod N} {L:AddSubgroup A} (o:Oriented A f) (S:DyadicAt p π)
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {χ:Quad ℚ} {G:Geom α β→+K₂}
      {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {g:ℤ_[2]ˣ→cutGroup χ},
      B<p → p%8=7 → ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ →
      (∀a,σ (o.i a)=incl (S.e a)) → (∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1) →
      g 1=1 → (∀w,Rotor ρ w (g w)) → Triad.Ray.Calibrated (σ.comp ιc) δ G →
      Reverse o π π' → OddSpan L → covered π L →
      ∀u:ℤ_[2]ˣ,∀H:Coherent,∀a:ℕ,0<a→admissible N (a+2) →
      ∀b l:ℕ,∃W:Wave, H.Agrees (actualPhases o S.e π π' L ιc M u g G)
        (G (liveTrack o S.e π π' L ιc M α β u 0)) a b l W := by
  obtain ⟨B₁,h₁⟩:=integral_tracks D hα hβ hab hN support pk hd hδ h hp
  obtain ⟨B₂,h₂⟩:=free_pair D hN hd h
  refine ⟨max B₁ B₂,?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' L o S σ ιc χ G k _ _ ρ g
    hb h7 hχ hσ hρ h1 hg hc hr hl hcov u H a ha ha' b l
  have hw : ClearAt M N p := (h₂ p (by omega) (Fact.out : p.Prime)).1
  let Y:=actualPhases o S.e π π' L ιc M u g G
  let C:=G (liveTrack o S.e π π' L ιc M α β u 0)
  refine H.simultaneous_moments (Y:=Y) (c:=C) ha ?_ ?_ b l
  · intro t
    have hx:=(h₁ o S (by omega) h7 hχ hσ hρ h1 hg hc hr hl hcov u (H.grid a t) (H.fits ha' t)).1
    convert hx using 1
    funext v
    rcases v with _|⟨d,v⟩
    · change C=G (move α β (g 1) (liveTrack o S.e π π' L ιc M α β u 0))
      rw [h1]
      unfold C
      apply congrArg G
      cases liveTrack o S.e π π' L ιc M α β u 0 <;> rfl
    rfl
  intro i hi w
  have hv:admissible N (i+2):=by
    refine Or.inr (fun j hj=>?_ )
    have ht:=(ha'.resolve_left (by omega)) j hj
    omega
  have hf:redU (i+2) (Tate.lift (flip i*w))=flip i*redU (i+2) (Tate.lift w):=by
    rw [Tate.lift_spec,Tate.lift_spec]
  have ht:=flip_track D S hr hN h4 hα hβ hab hp hw h7 hχ hσ hρ
    hl hcov u hv (hg _) (hg _) hf
  exact (congrArg G ht).trans (map_neg G _)


end Stream
end ReciprocalSums.CrossPrime.Triad
