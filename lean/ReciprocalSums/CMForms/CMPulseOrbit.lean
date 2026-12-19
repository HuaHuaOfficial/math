import ReciprocalSums.CMForms.CMPulseColumns
import ReciprocalSums.CMForms.CMPulseCalibrate

/-! The same odd-axis lifts and the same inertia lifts
give every finite interpolation sum, including all auxiliary ray
characters at the primes allowed by the table. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open Tate.DyadicMarker Tate.Wire PrincipalTest
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
    {g g':cutGroup χ} {w w':ℤ_[2]ˣ}

variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p N n q:ℕ} [Fact p.Prime] [NeZero N]
    {π:A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {S:DyadicAt p π}
    {R:Reps A N q} {a:ClassGroup A→ℤ_[2]}
    {ιc:AA→+*ℂ} {σ:ℂ→+*K₂} {b:cutGroup χ→*Multiplicative ℤ_[2]}


theorem simultaneous (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1) (hd:2∣N)
    (hh:Odd (Fintype.card (ClassGroup A))) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (ha:Labels (e:=S.e) (o:=o) R a)
    (hb:∀u,Ray.Law ιc o S.e π R a u (b u).toAdd) :
    ∃ (c:ℤ_[2]ˣ) (x:ClassGroup A→ℤ_[2]ˣ) (t:ℤ_[2]ˣ→cutGroup χ),
    (∀i,log4 (x i)=a i) ∧ t 1=1 ∧ (∀w,Rotor ρ w (t w)) ∧
    (∀w,(b (t w)).toAdd=c.val*log4 w) ∧
    ∀ {n:ℕ} (D:Fibre S.e o n) (J:Model) (m:ℚ)
      (θ:AddChar (M n) K₂) (G:Geom m→K₂),
    let s:=fun u:U n=>t (Tate.lift u)
    let Y:=read ιc J m ∘ D.genuine π R
    let F:=fun (u:U n) d=>G (act m (s u).val (Y d))
    (∑u:U n,Tate.char (coefficient c θ) u*
       ∑i:ClassGroup A,(F u (sectionAt n x i)+F u (sectionAt n (-x) i)))=
      2*∑d:Disk A n,θ (coord a d)*G (Y d) ∧
    ∀ {r h:ℕ} [Fact r.Prime] {P:Split A r}
      {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {z:ClassGroup A→ZMod (2^h)}
      {ψ:cutGroup χ→*Multiplicative (ZMod (2^h))} {π₀:A→+*ZMod N}
      {R':Reps A N r} {hm:m≠0} {hl:m≠1} {l:ℤ} {v:cutGroup χ},
      Odd r → ReciprocalSums.RayClassGroups.Signed r v ψ →
      Angle.Table o π π₀ ιc S.e R' P hm hl J l a b L z ψ →
      ∀ η:M h→K₂,
        let Z:=Angle.raised ιc J m l o π R' P D
        let E:=fun d:Disk A n×(ZMod r)ˣ=>Angle.addr L z d.1.1 d.2
        let B:=fun (u:U n) d=>η (E d)*G (act m (s u).val (Z d))
        (∑u:U n,Tate.char (coefficient c θ) u*
          ∑i:ClassGroup A,∑j:(ZMod r)ˣ,(B u (sectionAt n x i,j)+B u (sectionAt n (-x) i,j)))=
         2*∑d:Disk A n×(ZMod r)ˣ,θ (coord a d.1)*(η (E d)*G (Z d)):=by
  obtain ⟨c,hc⟩:=unit_shift o S ho hχ ιc hσ he hd hh hu ha hb
  obtain ⟨x,hx⟩:=aligned a
  obtain ⟨t,h1,ht⟩:=rotors ρ (Fact.out:p.Prime) ho hχ
  have hs (u:ℤ_[2]ˣ): (b (t u)).toAdd=c.val*log4 u:=hc u _ (ht u)
  refine ⟨c,x,t,hx,h1,ht,hs,?_⟩
  intro n D J m θ G s Y F
  refine ⟨single_sum hb D J c s (fun u=>hs (Tate.lift u)) hx θ G,?_⟩
  intro r h _ P L z ψ π₀ R' hm hl l v hr hψ T η
  exact column_sum T D c s (fun u=>hs (Tate.lift u))
    (fun u=>(ht (Tate.lift u)).ray hr hψ) hx θ η G

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! A single sign is a genuine full orbit, with no
multiplicity and no inverse to 2 in the coefficient ring. This is
simultaneous for all tame labels at every conductor. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open Tate.DyadicMarker Tate.Wire PrincipalTest ReciprocalSums.EllipticCurves.Good
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [Fact p.Prime] [NeZero N] [Fact r.Prime]
    {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {σ:ℂ→+*ℂ_[2]} {K:Type} [Field K] {x:ClassGroup A→ℤ_[2]ˣ}

theorem sweep (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (i:ClassGroup A) (u:U n) :
    ∃τ:Equiv.Perm (U n),∀w:U n,
    coord z (i,τ w)=coord z (i,u)+red n (b (s w)).toAdd ∧
      (s w).val.toRingHom ∘ liftJ ιc (D.genuine π R (i,u))=liftJ ιc (D.genuine π R (i,τ w)) ∧
      ∀t:(ZMod r)ˣ,(s w).val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P ((i,u),t)))=
        liftJ ιc (point π o (Angle.deep D R P ((i,τ w),t))) :=by
  choose ν hν using fun w=>rigid o S ho hχ ιc hd R P hr hu hz ha (hb (s w)) (hs w).2.1 D
  let X:U n→U n:=fun w=>(ν w (i,u)).2
  have heq (w:U n):ν w (i,u)=(i,X w):=Prod.ext (hν w (i,u)).1 rfl
  have hX:Function.Injective X:=by
    intro w v hw
    have heq':ν w (i,u)=ν v (i,u):=by rw [heq,heq,hw]
    have hm:=congrFun (hν w (i,u)).2.2.1 0
    rw [heq'] at hm
    have h: redU (n+2) (Tate.lift w)=redU (n+2) (Tate.lift v):=by
      apply Units.ext
      apply (same_leg o S ho hχ ιc hσ he hd R D (i,u) (hs w) (hs v)).mp
      exact hm.trans (congrFun (hν v (i,u)).2.2.1 0).symm
    rwa [Tate.lift_spec,Tate.lift_spec] at h
  refine ⟨Equiv.ofBijective X (Finite.injective_iff_bijective.mp hX),fun w=>?_⟩
  have hw:=(hν w (i,u)).2
  rw [heq] at hw
  exact hw

theorem sweep_values (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (hx:∀i,log4 (x i)=z i) (i:ClassGroup A) (J:Model) (m:ℚ) :
    ∃τ:Equiv.Perm (U n),∀w:U n,
      coord z (i,τ w)=red n (b (s w)).toAdd ∧
      act m (s w).val (read ιc J m (D.genuine π R (sectionAt n x i)))=
        read ιc J m (D.genuine π R (i,τ w)) ∧
      ∀t:(ZMod r)ˣ,∀l:ℤ,
      act m (s w).val (Angle.raised ιc J m l o π R P D (sectionAt n x i,t))=
        Angle.raised ιc J m l o π R P D ((i,τ w),t):=by
  obtain ⟨τ,hτ⟩:=sweep o S ho hχ ιc hd R P hr hu hz ha hb hσ he D hs i (redU (n+2) (x i))
  refine ⟨τ,fun w=>?_⟩
  obtain ⟨h₀,h₁,h₂⟩:=hτ w
  have hx':coord z (i,redU (n+2) (x i))=0:=by
    change red n (z i)-Dyadic.digit n (redU (n+2) (x i))=0
    rw [digit_red,hx,sub_self]
  rw [hx',zero_add] at h₀
  refine ⟨h₀,move_value J m (g:=(s w).val) (P:=D.genuine π R (sectionAt n x i))
    (Q:=D.genuine π R (i,τ w)) h₁,fun t l=>?_⟩
  let V:=fun d=>point π o (Angle.deep D R P (d,t))
  change actHom m (s w).val (l • read ιc J m (V (sectionAt n x i))) =
    l • read ιc J m (V (i,τ w))
  rw [map_zsmul]
  exact congrArg (l • ·) (move_value J m (g:=(s w).val)
    (P:=V (sectionAt n x i)) (Q:=V (i,τ w)) (h₂ t))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! First Geometric Interpolation (M2), with one sign
only. Even the sum over the tame address may be projected by an
arbitrary function. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open Tate.DyadicMarker Tate.Wire PrincipalTest ReciprocalSums.EllipticCurves.Good
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [Fact p.Prime] [NeZero N] [Fact r.Prime]
    {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {σ:ℂ→+*ℂ_[2]} {K:Type} [Field K] {x:ClassGroup A→ℤ_[2]ˣ}

theorem old_spectrum (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (c:ℤ_[2]ˣ) (hc:∀w,(b (s w)).toAdd=c.val*log4 (Tate.lift w))
    (hx:∀i,log4 (x i)=z i) (J:Model) (θ:AddChar (M n) K) (G:Geom m→K) :
    let Y:=read ιc J m ∘ D.genuine π R
    (∑w:U n,Tate.char (coefficient c θ) w *
       ∑i:ClassGroup A,G (act m (s w).val (Y (sectionAt n x i))))=
      ∑d:Disk A n,θ (coord z d)*G (Y d):=by
  intro Y
  simp only [Finset.mul_sum]
  unfold Disk
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=>?_
  obtain ⟨τ,hτ⟩:=sweep_values o S ho hχ ιc hd R P hr hu hz ha hb hσ he D hs hx i J m
  refine Eq.trans ?_ (Equiv.sum_comp τ (fun u=>θ (coord z (i,u))*G (Y (i,u))))
  refine Finset.sum_congr rfl fun w _=>?_
  change Tate.char _ w * G (act m (s w).val (read ιc J m (D.genuine π R (sectionAt n x i))))=_
  rw [(hτ w).2.1,(hτ w).1,hc,map_mul,←digit_red,Tate.lift_spec,coefficient_weight] <;> rfl

theorem ray_spectrum (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z) (hb:∀g,Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1)
    (D:Fibre S.e o n) {s:U n→cutGroup χ} (hs:∀w,Rotor ρ (Tate.lift w) (s w))
    (c:ℤ_[2]ˣ) (hc:∀w,(b (s w)).toAdd=c.val*log4 (Tate.lift w))
    (hx:∀i,log4 (x i)=z i) (J:Model) (θ:AddChar (M n) K)
    (η:ClassGroup A→(ZMod r)ˣ→K) (G:Geom m→K) (l:ℤ) :
    let Y:=Angle.raised ιc J m l o π R P D
    (∑w:U n,Tate.char (coefficient c θ) w *
       ∑i:ClassGroup A,∑t:(ZMod r)ˣ,η i t*G (act m (s w).val (Y (sectionAt n x i,t))))=
      ∑d:Disk A n×(ZMod r)ˣ,θ (coord z d.1)*(η d.1.1 d.2*G (Y d)):=by
  intro Y
  simp only [Finset.mul_sum]
  unfold Disk
  rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=>?_
  obtain ⟨τ,hτ⟩:=sweep_values o S ho hχ ιc hd R P hr hu hz ha hb hσ he D hs hx i J m
  refine Eq.trans ?_ (Equiv.sum_comp τ (fun u=>∑t:(ZMod r)ˣ,
    θ (coord z (i,u))*(η i t*G (Y ((i,u),t)))))
  refine Finset.sum_congr rfl fun w _=>?_
  refine Finset.sum_congr rfl fun t _=>?_
  change Tate.char _ w * (η i t*G (act m (s w).val
    (Angle.raised ιc J m l o π R P D (sectionAt n x i,t))))=_
  rw [(hτ w).2.2 t l,(hτ w).1,hc,map_mul,←digit_red,Tate.lift_spec,coefficient_weight] <;> rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
