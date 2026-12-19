import ReciprocalSums.LevelStructures.CrossKPay
import ReciprocalSums.PrimeSelection.CrossPShift
import ReciprocalSums.CMForms.CMPulseOrbit

/-! Relabeling by the actual cut action, with the same permutation as the
reduced two-coordinate CM observation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Tate.DyadicMarker CM.Return CM.Return.Landing
open CM.AxisPair.PrincipalTest CM.Dyadic ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical nonZeroDivisors
namespace Pulse
local notation "K₂" => ℂ_[2]
open CM.AxisPair.Pulse (sectionAt sweep coefficient coefficient_weight)
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [Fact p.Prime] [NeZero N] [Fact r.Prime]
    {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {α β:ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {σ:ℂ→+*ℂ_[2]} {K:Type} [Field K] {x:ClassGroup A→ℤ_[2]ˣ}


theorem sweep_values (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (hx:∀i,log4 (x i)=z i) (i:ClassGroup A) (J:Model) (α β:ℚ) :
    ∃τ:Equiv.Perm (U n),∀w:U n,
      coord z (i,τ w)=red n (b (s w)).toAdd ∧
      move α β (s w) (Triad.read ιc J α β (D.genuine π R (sectionAt n x i)))=
        Triad.read ιc J α β (D.genuine π R (i,τ w)) ∧
      ∀t:(ZMod r)ˣ,∀l:ℤ,
      move α β (s w) (Angle.raised ιc J α β l o π R P D (sectionAt n x i,t))=
        Angle.raised ιc J α β l o π R P D ((i,τ w),t):=by
  obtain ⟨τ,hτ⟩:=sweep o S ho hχ ιc hd R P hr hu hz ha hb hσ he D hs i (redU (n+2) (x i))
  refine ⟨τ,fun w=>?_⟩
  obtain ⟨h₀,h₁,h₂⟩:=hτ w
  have hx':coord z (i,redU (n+2) (x i))=0:=by
    change red n (z i)-Dyadic.digit n (redU (n+2) (x i))=0
    rw [digit_red,hx,sub_self]
  rw [hx',zero_add] at h₀
  refine ⟨h₀,move_value J α β (g:=(s w).val) (P:=D.genuine π R (sectionAt n x i))
    (Q:=D.genuine π R (i,τ w)) h₁,fun t l=>?_⟩
  let V:=fun d=>point π o (CM.AxisPair.Angle.deep D R P (d,t))
  change move α β (s w) (l • Triad.read ιc J α β (V (sectionAt n x i))) =
    l • Triad.read ιc J α β (V (i,τ w))
  rw [map_zsmul]
  exact congrArg (l • ·) (move_value J α β (g:=(s w).val)
    (P:=V (sectionAt n x i)) (Q:=V (i,τ w)) (h₂ t))

theorem ray_spectrum (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (c:ℤ_[2]ˣ) (hc:∀w,(b (s w)).toAdd=c.val*log4 (Tate.lift w))
    (hx:∀i,log4 (x i)=z i) (J:Model) (θ:AddChar (M n) K)
    (η:ClassGroup A→(ZMod r)ˣ→K) (G:Geom α β→K) (l:ℤ) :
    let Y:=Angle.raised ιc J α β l o π R P D
    (∑w:U n,Tate.char (coefficient c θ) w *
       ∑i:ClassGroup A,∑t:(ZMod r)ˣ,η i t*G (move α β (s w) (Y (sectionAt n x i,t))))=
      ∑d:CM.Disk A n×(ZMod r)ˣ,θ (coord z d.1)*(η d.1.1 d.2*G (Y d)):=by
  intro Y
  simp only [Finset.mul_sum]
  unfold CM.Disk
  rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=>?_
  obtain ⟨τ,hτ⟩:=sweep_values o S ho hχ ιc hd R P hr hu hz ha hb hσ he D hs hx i J α β
  refine Eq.trans ?_ (Equiv.sum_comp τ (fun u=>∑t:(ZMod r)ˣ,
    θ (coord z (i,u))*(η i t*G (Y ((i,u),t)))))
  refine Finset.sum_congr rfl fun w _=>?_
  refine Finset.sum_congr rfl fun t _=>?_
  change Tate.char _ w * (η i t*G (move α β (s w)
    (Angle.raised ιc J α β l o π R P D (sectionAt n x i,t))))=_
  rw [(hτ w).2.2 t l,(hτ w).1,hc,map_mul,←digit_red,Tate.lift_spec,coefficient_weight] <;> rfl

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
