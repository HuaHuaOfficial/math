import ReciprocalSums.PrimeSelection.CrossPAmice
import ReciprocalSums.PrimeSelection.CrossPTags
import ReciprocalSums.PrimeSelection.CrossPSpectrum
import ReciprocalSums.DescentConditions.CrossDBare
import ReciprocalSums.CMForms.CMPulseNativeAll

/-! The actual Fourier amplitude of the joint dyadic table is obtained by
the same dyadic orbit, with the true odd-prime translations intact. -/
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
open ReciprocalSums.CrossPrime.Triad.Stream CM.Tate.Wire.Coherent
open CM.AxisPair.Pulse (four0 Test transform Harmonic all_waves)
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

def mass (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (G:Geom α β→+K₂) (d:CM.AxisPair.Angle.Pair A r) : K₂:=
  G (liveTrack o e π π' (CM.AxisPair.Angle.layer R P d) ιc J α β (x d.1) 0)

def strand (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (g:ℤ_[2]ˣ→cutGroup χ) (G:Geom α β→+K₂)
    (d:CM.AxisPair.Angle.Pair A r) : Tracks:=
  actualPhases o e π π' (CM.AxisPair.Angle.layer R P d) ιc J (x d.1) g G

theorem actual_center (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N)
    (R:Reps A N r) (P:Split A r) (ιc:AA→+*ℂ) (J:Model)
    (x:ClassGroup A→ℤ_[2]ˣ) (G:Geom α β→+K₂) :
    four0 (mass o e π π' R P ιc J x G) (CM.AxisPair.Angle.address L a) =
      bare0 o π' ιc J R P L a G:=by
  funext η
  unfold four0 bare0 transform
  apply Finset.sum_congr rfl
  rintro ⟨i,t⟩ _
  have eq:=base_tame o e π π' R P i t (x i) ιc J α β 1
  rw [one_smul ℤ] at eq
  simp only [mass,Function.comp_apply,eq]

variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]

theorem actual_shell (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,CM.AxisPair.Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hg:∀w,Rotor ρ w (g w)) (hc:∀w,(b (g w)).toAdd=c.val*log4 w)
    (hx:∀i,log4 (x i)=z i) (J:Model) (G:Geom α β→+K₂)
    (D:Fibre S.e o n) (θ:Test n) (η:Test h) :
    CM.AxisPair.Pulse.four (strand o S.e π π' R P ιc J x g G) (CM.AxisPair.Angle.address L a) c n θ η =
      bare o π ιc J R P L a z G D θ η:=by
  have hray:=ray_spectrum o S ho hχ ιc hd R P hr hu hz ha hb hσ he D
    (s:=fun w=>g (Tate.lift w)) (fun w=>hg _) c (fun w=>hc _) hx J θ
    (fun i t=>η (CM.AxisPair.Angle.addr L a i t)) G 1
  dsimp only at hray
  refine Eq.trans ?_ (hray.trans ?_)
  · unfold CM.AxisPair.Pulse.four
    simp only [Wire.Coherent.moment,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _=>?_)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    have eq:=high_tame π π' D R P i t x ιc J α β 1
    rw [one_smul ℤ] at eq
    simp only [strand,actualPhases,eq,CM.AxisPair.Angle.address]
    ring
  unfold bare transform
  refine Finset.sum_congr rfl (fun j _=>?_)
  exact (mul_assoc _ _ _).symm


theorem actual_amplitude (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀w,CM.AxisPair.Ray.Law ιc o S.e π R z w (b w).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (hg:∀w,Rotor ρ w (g w)) (hc:∀w,(b (g w)).toAdd=c.val*log4 w)
    (hx:∀i,log4 (x i)=z i) (J:Model) (G:Geom α β→+K₂)
    (D:∀n,Fibre S.e o n) (H:Coherent) {s t:ℕ}
    (hw:∀k:ℕ,∀j:CM.AxisPair.Angle.Pair A r,∃W:Wave,
      H.Agrees (actualPhases o S.e π π' (CM.AxisPair.Angle.layer R P j) ιc J (x j.1) g G)
        (G (liveTrack o S.e π π' (CM.AxisPair.Angle.layer R P j) ιc J α β (x j.1) 0)) s t k W) :
    Harmonic s (s+t) h c H.ψ (bare0 o π' ιc J R P L a G)
      (fun n=>bare o π ιc J R P L a z G (D n)):=by
  have w:=all_waves (a:=s) (b:=t) c H (CM.AxisPair.Angle.address L a)
    (mass o S.e π π' R P ιc J x G) (strand o S.e π π' R P ιc J x g G) hw
  rw [actual_center] at w
  have ht:CM.AxisPair.Pulse.four (strand o S.e π π' R P ιc J x g G) (CM.AxisPair.Angle.address L a) c =
      fun n=>bare o π ιc J R P L a z G (D n):=by
    funext n θ η
    exact actual_shell o S ho hχ ιc hd R P hr hu hz ha hb hσ he hg hc hx J G (D n) θ η
  rwa [ht] at w


end Pulse
end ReciprocalSums.CrossPrime.Triad
end
