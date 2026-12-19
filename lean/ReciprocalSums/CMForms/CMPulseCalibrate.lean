import ReciprocalSums.CMForms.CMPulseRatioAll
import ReciprocalSums.LocalRamification.RamCommon
import ReciprocalSums.Descent.SplitPrimes.Roll

/-! Congruence of the actual dyadic inertia action is measured
on one genuine j, not by assuming its action on any label. -/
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

theorem rotor_mul (hg:Rotor ρ w g) (hg':Rotor ρ w' g') :
    Rotor ρ (w*w') (g*g'):=by
  have hi:Inertia ρ (g*g').val:=by
    intro x
    change ρ ((g.val*g'.val) • x)=ρ x
    rw [mul_smul,hg.1,hg'.1]
  let Q:=RingHom.ker ρ
  have hQ:Q.IsPrime:=RingHom.ker_isPrime ρ
  have hc:CharP (ZI ⧸ Q) 2:=by
    refine ⟨fun n=>?_⟩
    rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    change ρ (n:ZI)=0 ↔ 2∣n
    rw [map_natCast,CharP.cast_eq_zero_iff k 2]
  refine ⟨hi,⟨Q,hQ,hc,fun x=>?_⟩,?_⟩
  · apply Ideal.Quotient.eq.mpr
    change ρ ((g*g').val • x-x)=0
    rw [map_sub,hi,sub_self]
  · change cyc (g.val*g'.val)=_
    rw [map_mul,hg.2.2,hg'.2.2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p N n q:ℕ} [Fact p.Prime] [NeZero N]
    {π:A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {S:DyadicAt p π}
    {R:Reps A N q} {a:ClassGroup A→ℤ_[2]}
    {ιc:AA→+*ℂ} {σ:ℂ→+*K₂} {b:cutGroup χ→*Multiplicative ℤ_[2]}

theorem grid_cut (I:Ideal A) (D:Fibre S.e o n) (u:U n) :
    cut I.toAddSubgroup (Cross o S.e (Tate.lift u)) (n+2)=D.orbit I u:=by
  rw [←descendant_top o S.e I D u]
  ext x
  rw [cut_iff]
  rfl

theorem same_leg (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1) (hd:2∣N)
    (R:Reps A N q) (D:Fibre S.e o n) (d:Disk A n)
    (hg:Rotor ρ w g) (hg':Rotor ρ w' g') :
    g.val (liftJ ιc (D.genuine π R d) 0)=g'.val (liftJ ιc (D.genuine π R d) 0)
      ↔ red (n+2) w.val=red (n+2) w'.val:=by
  obtain ⟨k₀,hk,hcop,hI⟩:=Hilbert.coprime_scalar (R.rep d.1) ((R.hN d.1).smaller hd)
  let I:=(R.rep d.1).val
  have base:OddSpan I.toAddSubgroup:=
    ⟨k₀,Nat.coprime_two_left.mp hcop,fun x=>I.mul_mem_right x hI⟩
  let H:=D.orbit I d.2
  have hh:∀x:A,((2^(n+2)*k₀:ℕ):A)*x∈H:=by
    intro x
    rw [Nat.cast_mul,mul_assoc]
    exact D.conductor_mem (I.mul_mem_right x hI) d.2
  have hJ:ιc (coordJ ιc o H)=invJ o H:=
    congrFun (Hilbert.algebraic o S ho hχ ιc (Nat.mul_pos (by positivity) hk) hh) 0
  have hc:=grid_cut I D d.2
  have hc':ιc (coordJ ιc o (cut I.toAddSubgroup (Cross o S.e (Tate.lift d.2)) (n+2)))=
      invJ o (cut I.toAddSubgroup (Cross o S.e (Tate.lift d.2)) (n+2)):=by
    rw [hc]
    exact hJ
  have ht:=Rotor.same_j_iff S o hσ he hd ho base (Tate.lift d.2)
    (by omega:0<n+2) hg hg' hc'
  rw [hc] at ht
  exact ht

theorem same_digit (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (ha:Labels (e:=S.e) (o:=o) R a)
    (hb:∀u,Ray.Law ιc o S.e π R a u (b u).toAdd) (n:ℕ)
    (hg:Rotor ρ w g) (hg':Rotor ρ w' g')
    (hw:red (n+2) w.val=red (n+2) w'.val) :
    red n (b g).toAdd=red n (b g').toAdd:=by
  obtain ⟨D⟩:=fibre_exists o S.e hd n
  exact (hb g).identify (hb g') S ho hd hu ha D (1,1)
    ((same_leg o S ho hχ ιc hσ he hd R D (1,1) hg hg').mpr hw)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Count the four genuine order-eight conjugates with multiplicity.
Recover a single dyadic unit across all heights and all possible inertia
lifts, without picking an action of Θ on a labeling. -/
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


theorem rot_odd (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1) (hd:2∣N)
    (hh:Odd (Fintype.card (ClassGroup A)))
    (hb:∀u,Ray.Law ιc o S.e π R a u (b u).toAdd)
    {t:ℤ_[2]ˣ→cutGroup χ} (ht:∀u,Rotor ρ u (t u)) :
    ∃u,red 1 (b (t u)).toAdd≠0:=by
  by_contra! hev
  obtain ⟨D⟩:=fibre_exists o S.e hd 1
  let X:Disk A 1→AA:=fun d=>liftJ ιc (D.genuine π R d) 0
  let T:U 1→AA→AA:=fun u x=>(t (Tate.lift u)).val x
  apply orbit_not_quiet a hh X T
  · intro d u v
    apply (same_leg o S ho hχ ιc hσ he hd R D d
      (rotor_mul (ht (Tate.lift u)) (ht (Tate.lift v))) (ht (Tate.lift (u*v)))).mpr
    have e:redU (1+2) (Tate.lift u*Tate.lift v)=redU (1+2) (Tate.lift (u*v)):=by
      rw [map_mul,Tate.lift_spec,Tate.lift_spec,Tate.lift_spec]
    exact congrArg Units.val e
  · intro d u v huv
    have hv:= (same_leg o S ho hχ ιc hσ he hd R D d
      (ht (Tate.lift u)) (ht (Tate.lift v))).mp huv
    have eq:redU (1+2) (Tate.lift u)=redU (1+2) (Tate.lift v):=Units.ext hv
    rwa [Tate.lift_spec,Tate.lift_spec] at eq
  · intro u
    obtain ⟨τ,hτ⟩:=hb (t (Tate.lift u)) 1 D
    refine ⟨τ,fun d=>⟨?_,congrFun (hτ d).2 0⟩⟩
    rw [(hτ d).1,hev,add_zero]

theorem unit_shift (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (he:∀x:ZI,ρ x=0 ↔ ‖σ (ιc (algebraMap ZI AA x))‖<1) (hd:2∣N)
    (hh:Odd (Fintype.card (ClassGroup A))) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (ha:Labels (e:=S.e) (o:=o) R a)
    (hb:∀u,Ray.Law ιc o S.e π R a u (b u).toAdd) :
    ∃c:ℤ_[2]ˣ,∀(w:ℤ_[2]ˣ)(g:cutGroup χ),Rotor ρ w g→
      (b g).toAdd=c.val*log4 w:=by
  obtain ⟨t,_,ht⟩:=rotors ρ (Fact.out:p.Prime) ho hχ
  let B:ℤ_[2]ˣ→ℤ_[2]:=fun w=>(b (t w)).toAdd
  have hm:∀u v,B (u*v)=B u+B v:=by
    intro u v
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    have hm:=same_digit o S ho hχ ιc hσ he hd hu ha hb m
      (ht (u*v)) (rotor_mul (ht u) (ht v)) rfl
    rw [map_mul b] at hm
    exact hm
  have hc:∀m:ℕ,∀u v:ℤ_[2]ˣ,red (m+2) u.val=red (m+2) v.val→ red m (B u)=red m (B v):=
    fun m u v=>same_digit o S ho hχ ιc hσ he hd hu ha hb m (ht u) (ht v)
  obtain ⟨c,hc⟩:=calibrated hm hc (rot_odd o S ho hχ ιc hσ he hd hh hb ht)
  refine ⟨c,fun u s hs=>?_⟩
  rw [←hc]
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  exact same_digit o S ho hχ ιc hσ he hd hu ha hb m hs (ht u) rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
