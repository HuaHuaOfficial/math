import ReciprocalSums.PrimeSelection.CrossPTrail
import ReciprocalSums.PrimeSelection.CrossPHecke
import ReciprocalSums.Cohomology.CrossMDescent
import ReciprocalSums.LevelStructures.CrossKShadow
import ReciprocalSums.LocalRamification.RamSigned

/-! The signed turn on the new geometric row at the exact original lattice. -/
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
open CM.AxisPair.PrincipalTest
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.TateImage
variable {A:Type} [CommRing A] {N p n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}
    {α β:ℚ} {M:Model} {z:ℍ} {c:ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {γ γ':cutGroup χ} {s s':ℤ_[2]ˣ} {y w:A}

private theorem flip_analytic (F:ComplexFrame α β) {hN:1<N} {P:PairClass}
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hd:2∣N) (h:F.Param M hN 0 c)
    (ha:AlgebraicAt ιc P) (hj:dualJ P=bothJ hN z) (hs:Landing.chart M N z 2≠0)
    (hv:(ιc.comp γ.val.toRingHom) ∘ liftJ ιc P=bothJ hN (halfTurn z)) :
    move α β γ (Triad.read ιc M α β P) = -Triad.read ιc M α β P := by
  obtain ⟨hgood,hr⟩:=F.read_at hα hβ hab h ha hj hs
  let μ:=ιc.comp γ.val.toRingHom
  have he:μ ∘ coords M (liftJ ιc P) = coords M (bothJ hN (halfTurn z)):=by
    rw [coords_map];exact congrArg (coords M) hv
  have eα : μ (ι ℚ α)=(α:ℂ):=map_ratCast μ α
  have eβ : μ (ι ℚ β)=(β:ℂ):=map_ratCast μ β
  obtain ⟨ha₁,ha₂⟩:=Triad.project_map μ eα eβ hgood
  rw [he] at ha₁ ha₂
  have hmap (X:Geom α β) : Triad.plain ιc α β (move α β γ X)=G5.CTSk.onPoints μ (model_map μ eα eβ) X := by
    cases X <;> rfl
  apply plain_injective ιc α β
  rw [hmap,map_neg,hr,Triad.read,←ha₂,(h _).2 ha₁]
  change F.periodMap (c*Series.eichlerDisk (E α β) N 0 (qt (halfTurn z)))= -F.periodMap (c*Series.eichlerDisk (E α β) N 0 (qt z))
  rw [qt_halfTurn,Series.odd_eichler (E α β) hd,mul_neg,map_neg]

private theorem second_period [NeZero N] (hN:1<N) (hd:2∣N)
    (hy:IsUnit (π y)) (hw:π w=0) (hr:Runs L y w)
    (hi:o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) :
    invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π L)=jj (otherZ hN (halfTurn z)) := by
  obtain ⟨a,ha⟩:=hd
  have hy' := ((hr.at_level hy hw).swap.shear (a:ℤ)).swap
  apply Shape.j
  apply hy'.shape hi
  change o.i ((N:A)*y+((a:ℤ):A)*w)=o.i w*((N:ℂ)*((z:ℂ)+1/2))
  rw [map_add,map_mul,map_natCast,map_mul,map_intCast,hz]
  rw [show (N:ℂ)=2*a by exact_mod_cast ha]
  push_cast;ring

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A]

/-- True signed action on the actual CM point, including arbitrary odd-index
auxiliary lattices. The base turn may be either representative of a sign pair. -/
theorem half_action (F:ComplexFrame α β) (S:DyadicAt p π) (hr:Reverse o π π')
    (hN:1<N) (h4:4∣N) (hα:α≠0) (hβ:β≠0) (hab:α≠β) (h:F.Param M hN 0 c)
    (hs:ClearAt M N p) (h7:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hL:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N (n+2))
    (hg:Rotor ρ s γ) (hf:redU (n+2) s=CM.Tate.flip n) :
    move α β γ (liveTrack o S.e π π' L ιc M α β u (n+2))=
      -liveTrack o S.e π π' L ιc M α β u (n+2) := by
  have hd:2∣N:=dvd_trans (by decide:2∣4) h4
  let B:=Quay.layer o S.e L u (n+2)
  have hb:Wide B:=wide_layer hL _ _
  have hc' : covered π B := by
    have hh:=pushed_cover S hr hd hL hc u hn
    rw [marker,ite_eq_right (by omega:n+2≠0)] at hh
    exact hh
  obtain ⟨y,w,z,hy,hw,hnw,hw',hz⟩:=hb.basis o hN hc'
  have h₀:Shape o B z:=hnw.shape hw' hz
  have h₁:Shape o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B) (otherZ hN z) := by
    apply (hnw.at_level hy hw).shape hw'
    change o.i ((N:A)*y)=o.i w*((N:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  have hj : dualJ (point π o B)=bothJ hN z := by
    change ![invJ o B,invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B)]=_
    rw [show invJ o B=jj z from h₀.j,show invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B)=jj (otherZ hN z) from h₁.j]
    rfl
  have ha:ιc ∘ liftJ ιc (point π o B)=dualJ (point π o B) :=
    algebraic_track S o ιc h7 hχ hb π
  have hv₀:ιc (liftJ ιc (point π o B) 0)=jj z := congrFun (ha.trans hj) 0
  have hv₁:ιc (liftJ ιc (point π o B) 1)=invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B) := congrFun ha 1
  rw [liveTrack,marker,ite_eq_right (by omega:n+2≠0)]
  apply flip_analytic F hα hβ hab hd h ha hj (hs hb h₀)
  funext i
  fin_cases i
  · exact flip_first S hσ he h4 h7 hL u hy hw hnw hw' hz hg hf hv₀
  change ιc (γ.val (liftJ ιc (point π o B) 1))=jj (otherZ hN (halfTurn z))
  rw [flip_second S o hσ he hd h7 hL u hn hg hf hv₁,hv₁]
  exact second_period hN hd hy hw hnw hw' hz

theorem flip_track (F:ComplexFrame α β) (S:DyadicAt p π) (hr:Reverse o π π')
    (hN:1<N) (h4:4∣N) (hα:α≠0) (hβ:β≠0) (hab:α≠β) (h:F.Param M hN 0 c)
    (hs:ClearAt M N p) (h7:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hL:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N (n+2))
    (hg:Rotor ρ s γ) (hg':Rotor ρ s' γ')
    (hf:redU (n+2) s'=CM.Tate.flip n*redU (n+2) s) :
    move α β γ' (liveTrack o S.e π π' L ιc M α β u (n+2))=
      -move α β γ (liveTrack o S.e π π' L ιc M α β u (n+2)) := by
  have hv:redU (n+2) (s⁻¹*s')=CM.Tate.flip n := by
    rw [mul_comm,map_mul,map_inv,hf,mul_assoc,mul_inv_cancel,mul_one]
  have ht:=Stream.half_action F S hr hN h4 hα hβ hab h hs h7 hχ hσ he hL hc u hn (relative_rotor hg hg') hv
  have h' := congrArg (move α β γ) ht
  rw [←move_mul,map_neg] at h'
  have heq:γ*(γ⁻¹*γ')=γ':=mul_inv_cancel_left _ _
  rwa [heq] at h'

end Stream
end ReciprocalSums.CrossPrime.Triad
