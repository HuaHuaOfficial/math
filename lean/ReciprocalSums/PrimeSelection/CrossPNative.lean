import ReciprocalSums.PrimeSelection.CrossPAmplitude
import ReciprocalSums.PrimeSelection.CrossPPair

/-! A single threshold for the signed table on the given curve. It is
chosen before the discriminant, split prime and all tested depths. -/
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
open Stream CM.Tate.Wire.Coherent
open CM.AxisPair.Pulse (Test centralProduct mixedProduct FiniteSheet aligned
  unit_shift admissible_mono layer_nice)
section
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {α β δ:ℚ} {hα:α≠0} {hβ:β≠0} {hab:α≠β} {G:Geom α β→+K₂} {l:ℤ}
variable {x:ClassGroup A→ℤ_[2]ˣ} {g:ℤ_[2]ˣ→cutGroup χ} {c:ℤ_[2]ˣ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {σ:ℂ→+*K₂}

variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]

theorem from_rows (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hn:r.Coprime N)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,CM.AxisPair.Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hh:Odd (Fintype.card (ClassGroup A))) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (T:Angle.Table o π π' ιc S.e R P hα hβ hab J l z b L a ψ)
    (hG:Ray.Calibrated (σ.comp ιc) δ G)
    (D:∀n,Fibre S.e o n) (s t:ℕ) (hs':0<s) (hf:admissible N (s+2))
    (hw:∀g:ℤ_[2]ˣ→cutGroup χ,g 1=1→(∀w,Rotor ρ w (g w))→
      ∀{B:AddSubgroup A},OddSpan B→covered π B→∀u:ℤ_[2]ˣ,
      (∀j:ℕ,admissible N j→‖Triad.tag (σ.comp ιc) (δ:K₂) (liveTrack o S.e π π' B ιc J α β u j)‖≤1) ∧
      ∀H:Coherent,∀k:ℕ,∃W:Wave,H.Agrees (actualPhases o S.e π π' B ιc J u g G)
        (G (liveTrack o S.e π π' B ιc J α β u 0)) s t k W) :
    FiniteSheet s (s+t) h (centralProduct (bare0 o π' ιc J R P L a G))
      (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))):=by
  obtain ⟨c,hc⟩:=unit_shift o S ho hχ ιc hσ he hd hh hu ha hb
  obtain ⟨x,hx⟩:=aligned z
  obtain ⟨g,h1,hg⟩:=rotors ρ (Fact.out:p.Prime) ho hχ
  obtain ⟨H⟩:=Coherent.exists_coherent
  obtain ⟨hu',hh'⟩:=actual_tags (o:=o) (e:=S.e) (π:=π) (π':=π') (α:=α) (β:=β) (J:=J)
    (ιc:=ιc) hd R P hr hn (σ.comp ιc) δ
    (fun h' h'' u=>(hw g h1 hg h' h'' u).1)
  refine bare_sheet (c:=c) T hG hχ hs D hu'
    (fun n hns _=>hh' (admissible_mono hf hns) (D n)) hs' H.character ?_
  apply actual_amplitude o S ho hχ ιc hd R P hr hu R.hq ha hb hσ he hg
    (fun w=>hc w (g w) (hg w)) hx J G D H
  intro k j
  obtain ⟨h',h''⟩:=layer_nice (π:=π) hd R P hr hn j
  exact (hw g h1 hg h' h'' (x j.1)).2 H k

end

theorem native_strip {N:ℕ} {α β δ:ℚ} {J:Model} [NeZero N]
    (F:ComplexFrame α β) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (hN:1<N) (h4:4∣N) (support:Series.Supports (E α β) N)
    (pk:Packet α β) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (hM:F.Match J N 0 δ) (hp:F.Param J hN 0 ((δ:ℂ)/F.r)) :
    ∃ B:ℕ,∀{A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
      [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
      [Module.Finite ℤ A] {p:ℕ} [Fact p.Prime] {f:Form p N}
      {π π':A→+*ZMod N} (o:Oriented A f) (S:DyadicAt p π)
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {χ:Quad ℚ} {G:Geom α β→+K₂}
      {r q:ℕ} [Fact r.Prime] {R₀:Reps A N q} {R:Reps A N r} {P:Split A r}
      {z:ClassGroup A→ℤ_[2]} {b:cutGroup χ→*Multiplicative ℤ_[2]}
      {l:ℤ} {h:ℕ} {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
      {ψ:cutGroup χ→*Multiplicative (M h)},
      B<p → p%8=7 → Cuts (-(p:ℚ)) χ → IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) →
      (∀a,σ (o.i a)=incl (S.e a)) → Ray.Calibrated (σ.comp ιc) δ G →
      Reverse o π π' → Odd (Fintype.card (ClassGroup A)) → (∀x:A,IsUnit x→x=1 ∨ x= -1) →
      Odd r → r.Coprime N → R.rep=R₀.rep →
      Labels (e:=S.e) (o:=o) R₀ z → (∀w,CM.AxisPair.Ray.Law ιc o S.e π R₀ z w (b w).toAdd) →
      Angle.Table o π π' ιc S.e R P hα hβ hab J l z b L a ψ →
      ∀D:(∀n,Fibre S.e o n),∀s t:ℕ,0<s→admissible N (s+2)→
      FiniteSheet s (s+t) h (centralProduct (bare0 o π' ιc J R P L a G))
        (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))):=by
  obtain ⟨B₁,h₁⟩:=integral_tracks F hα hβ hab hN support pk hd hδ hM hp
  obtain ⟨B₂,h₂⟩:=amice_tracks F hα hβ hab hN h4 support pk hd hδ hM hp
  refine ⟨max B₁ B₂,?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' o S σ ιc χ G r q _ R₀ R P z b l h L a ψ
    hb h7 hχ hs hσ hc hπ hh hu hr hn hR hz hw T D s t hs' hf
  obtain ⟨k,hk,hk',ρ,hρ⟩:=residue_two σ ιc
  let : Field k:=hk
  let : CharP k 2:=hk'
  have hz':Labels (e:=S.e) (o:=o) R z:=by
    intro i
    rw [hR]
    exact hz i
  have hw':∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd:=by
    intro w n D'
    obtain ⟨τ,hτ⟩:=hw w n D'
    refine ⟨τ,fun d=>⟨(hτ d).1,?_⟩⟩
    unfold Fibre.genuine
    rw [hR]
    exact (hτ d).2
  refine from_rows o S h7 hχ ιc (dvd_trans (by decide:2∣4) h4) R P hr hu hn hz' hw'
    hσ hρ hh hs T hc D s t hs' hf ?_
  intro g h1 hg B hspan hcov u
  refine ⟨fun j hj=>?_,fun H k'=>h₂ o S (by omega) h7 hχ hσ hρ h1 hg hc hπ
    hspan hcov u H s hs' hf t k'⟩
  refine packet_at (Y:=liveTrack o S.e π π' B ιc J α β u) (σ.comp ιc) δ h1 hj (fun s' hs''=>?_)
  exact (h₁ o S (by omega) h7 hχ hσ hρ h1 hg hc hπ hspan hcov u s' hs'').2


end Pulse
end ReciprocalSums.CrossPrime.Triad
end
