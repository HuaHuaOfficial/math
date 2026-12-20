import ReciprocalSums.PrimeSelection.CrossPSee
import ReciprocalSums.LevelStructures.CrossKBalance

/-! On every genuine grid, before any order, use the same representatives
for the integral unscaled parameter, the adjusted offset and the logarithm. -/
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

open CM.AxisPair.PrincipalTest

def liveTrack {A:Type} [CommRing A] {f:Form p N}
    (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (L:AddSubgroup A) (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (u:ℤ_[2]ˣ) (n:ℕ) : Geom α β :=
  Triad.read ιc M α β (point (marker π π' n) o (Quay.layer o e L u n))

theorem integral_tracks [NeZero N] (D:ComplexFrame α β)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hN:1<N) (support:Series.Supports (E α β) N)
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
      ∀u:ℤ_[2]ˣ,∀{V:Type},∀s:Grid V,GridFits N s →
        let F := fun v=>move α β (g (s.turn v)) (liveTrack o S.e π π' L ιc M α β u (s.atLevel v))
        (fun v=>G (F v))∈s.row ∧ (fun v=>Triad.tag (σ.comp ιc) (δ:K₂) (F v))∈s.row := by
  have h2:=support.1
  have hm:=near_bound pk
  obtain ⟨j,d,hodd,hprod⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have heq:=hprod.trans (mul_comm _ _)
  have hdn:d∣N:=⟨_,heq⟩
  obtain ⟨P,hP,h₁⟩:=tag_test D hN hα hβ hab support pk.balanced hd hδ h heq hodd
  obtain ⟨Q,hQ,h₂⟩:=on_offset hN (adjusted M α) heq hodd
  obtain ⟨B₁,b₁⟩:=clean_uniform hP
  obtain ⟨B₂,b₂⟩:=clean_uniform hQ
  obtain ⟨B₃,b₃⟩:=free_pair D hN hd h
  refine ⟨max B₁ (max B₂ B₃),?_⟩
  intro A _ _ _ _ _ _ _ p _ f π π' L o S σ ιc χ G k _ _ ρ g
    hb h7 hχ hσ hρ h1 hg hc hr hl hcov u V s hs
  obtain ⟨τ,hτ⟩ :=Quay.action σ ιc g h1
  obtain ⟨z,hz⟩:=plates S hr hN h2 hl hcov u
  obtain ⟨Φ,hΦ,hb',hr'⟩:=actual_rows S hr h2 h7 hχ hσ hl u hg hρ hτ hs hz
  have hcleP:=b₁ o S hσ (by omega) h2 h7 hr hl hb' d hodd hdn
  have hcleQ:=b₂ o S hσ (by omega) h2 h7 hr hl hb' d hodd hdn
  have haway  := b₃ p (by omega) (Fact.out : p.Prime)
  let ι:=σ.comp ιc
  let φ:=fun v=>τ (s.turn v)
  let Z:=fun v=>z (s.atLevel v)
  let F:=fun v=>move α β (g (s.turn v)) (liveTrack o S.e π π' L ιc M α β u (s.atLevel v))
  let R:=fun v=>near pk ι (F v)
  have hw (v:V) : Wide (Quay.layer o S.e L u (s.atLevel v)) := wide_layer hl _ _
  have hyv (v:V):=haway.2 (hw v) (hz _ (hs.2.2 v)).first
  have hsv (v:V):=haway.1 (hw v) (hz _ (hs.2.2 v)).first
  have hval (v:V):=see pk D hp (algebraic_track S o ιc h7 hχ (hw v) (marker π π' (s.atLevel v)))
    ((hz _ (hs.2.2 v)).both hN) (hyv v) (hsv v) hτ (s.turn v) δ
  have htag:(fun v=>Triad.tag ι (δ:K₂) (F v))∈s.row := by
    convert h₁ s Φ φ Z hΦ hcleP hr' hyv using 1
    funext v
    exact (hval v).2.2.2
  have hrat:(fun v=>ratio (R v))∈s.row := (near_tag pk hd hδ htag).1
  have hthin (v:V):Thin (R v) := by
    have hu:‖ratio (R v)‖≤1:=packet_bound s.small hrat v
    obtain ⟨x,y,hx,hxy,hy⟩:=(hval v).1
    change R v=.some x y hx at hxy
    rw [hxy] at hu ⊢
    exact Thin.of_size hm hx hy hu
  have hoff (v:V):dist1 (R v)=φ v (offset (adjusted M α) N (Z v)) := (hval v).2.2.1
  have hA:(fun v=>dist1 (R v))∈s.row := by
    convert h₂ s Φ φ Z hΦ hcleQ hr' (fun v=>(hval v).2.1)
      (by rw [←hoff];exact ((hthin _).bounds hm).1) using 1
    exact funext hoff
  exact ⟨near_log pk hd hδ hc htag hthin hA,htag⟩

end Stream
end ReciprocalSums.CrossPrime.Triad
