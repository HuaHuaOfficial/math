import ReciprocalSums.CMForms.CMPulseBase
import ReciprocalSums.CMForms.CMPulsePaired
import ReciprocalSums.CMForms.CMUnwind
import ReciprocalSums.Descent.SplitPrimes.Limit
import ReciprocalSums.Descent.SplitPrimes.Roll
import ReciprocalSums.LocalRamification.RamOdd

/-! Full two-sign Gauss identity, with a single fixed old
unit in each class. The second character is arbitrary: the same identity
holds in each exact tame fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ} {K:Type*} [Field K] {x:ClassGroup A→ℤ_[2]ˣ}

omit [Fintype (ClassGroup A)] in
theorem aligned (z:ClassGroup A→ℤ_[2]) :
    ∃x:ClassGroup A→ℤ_[2]ˣ,∀i,log4 (x i)=z i:=by
  choose x hx using fun i=>common_lift (z i)
  exact ⟨x,hx⟩

theorem single_sum (hb:∀g,Ray.Law ιc o e π R z g (b g).toAdd)
    (D:Fibre e o n) (J:Model) (c:ℤ_[2]ˣ) (s:U n→cutGroup χ)
    (hs:∀u,(b (s u)).toAdd=c.val*log4 (Tate.lift u))
    (hx:∀i,log4 (x i)=z i) (θ:AddChar (M n) K) (G:Geom m→K) :
    let Y:=read ιc J m ∘ D.genuine π R
    let F:=fun (u:U n) d=>G (act m (s u).val (Y d))
    (∑u:U n,Tate.char (coefficient c θ) u*
       ∑i:ClassGroup A,(F u (sectionAt n x i)+F u (sectionAt n (-x) i)))=
      2*∑d:Disk A n,θ (coord z d)*G (Y d):=by
  intro Y F
  have h:=at_disk hb D J c s hs (fun k P=>coefficient c θ (-k)*G P)
  simp only [coefficient_apply,Equiv.apply_symm_apply] at h
  rw [two_mul]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun u _=>?_
  rw [←pair_disk hx (F u),Finset.mul_sum,coefficient_weight]
  exact Finset.sum_congr rfl fun d _=>by
    simp only [F,Y,mul_ite,mul_zero]
    rfl

variable {r h:ℕ} [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
    {ψ:cutGroup χ→*Multiplicative (ZMod (2^h))} {π₀:A→+*ZMod N}
    {R':Reps A N r} {hm:m≠0} {hl:m≠1} {J:Model} {l:ℤ}

theorem column_sum (T:Angle.Table o π π₀ ιc e R' P hm hl J l z b L a ψ)
    (D:Fibre e o n) (c:ℤ_[2]ˣ) (s:U n→cutGroup χ)
    (hs:∀u,(b (s u)).toAdd=c.val*log4 (Tate.lift u))
    (ht:∀u,ψ (s u)=1)
    (hx:∀i,log4 (x i)=z i) (θ:AddChar (M n) K) (η:M h→K) (G:Geom m→K) :
    let Y:=Angle.raised ιc J m l o π R' P D
    let E:=fun d:Disk A n×(ZMod r)ˣ=>Angle.addr L a d.1.1 d.2
    let F:=fun (u:U n) d=>η (E d)*G (act m (s u).val (Y d))
    (∑u:U n,Tate.char (coefficient c θ) u*
       ∑i:ClassGroup A,∑j:(ZMod r)ˣ,(F u (sectionAt n x i,j)+F u (sectionAt n (-x) i,j)))=
      2*∑d:Disk A n×(ZMod r)ˣ,θ (coord z d.1)*(η (E d)*G (Y d)):=by
  intro Y E F
  have e:=at_split T D c s hs ht (fun k t P=>coefficient c θ (-k)*(η t*G P))
  simp only [coefficient_apply,Equiv.apply_symm_apply] at e
  rw [two_mul]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun u _=>?_
  rw [←pair_split hx (F u),Finset.mul_sum,coefficient_weight]
  exact Finset.sum_congr rfl fun d _=>by
    simp only [F,Y,E,mul_ite,mul_zero]
    rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! True inertia at two fixes each old class and each tame
slope, not only their logarithms. Read the labels first on the
conductor-r row, then use the very same factors on the high disk. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open Tate.DyadicMarker PrincipalTest
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [Fact p.Prime] [NeZero N] [Fact r.Prime]
    {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ} {g:cutGroup χ}

omit [NeZero N] in
theorem fixed_layer (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hg:AtInertia 2 g.val) (i:Angle.Pair A r) :
    g.val (Angle.fibres o π R P ιc i 0)=Angle.fibres o π R P ιc i 0:=by
  obtain ⟨k,hk,hk',hi⟩:=Hilbert.coprime_scalar (R.rep i.1) ((R.hN i.1).smaller hd)
  have h:OddSpan (R.rep i.1).val.toAddSubgroup:=
    ⟨k,Nat.coprime_two_left.mp hk',fun x=>(R.rep i.1).val.mul_mem_right x hi⟩
  have h':OddSpan (Angle.layer R P i):=h.ker hr (Hilbert.form P (some i.2.val))
  obtain ⟨s,hs,hh⟩:=h'
  exact unramified_j o S ho hχ ιc hd g hg hs hh

theorem pair_fixed (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (hg:AtInertia 2 g.val) {i j:ClassGroup A} {t:(ZMod r)ˣ}
    (e:PrincipalTest.Double ιc o π P g.val t (R.rep i).val.toAddSubgroup (R.rep j).val.toAddSubgroup) :
    j=i ∧ t=1:=by
  have he:Angle.fibres o π R P ιc (j,t) 0=Angle.fibres o π R P ιc (i,1) 0:=by
    have ht:=congrFun (e.jj.2 1) 0
    rw [mul_one] at ht
    exact ht.symm.trans (fixed_layer o S ho hχ ιc hd R P hr hg (i,1))
  have h:(j,t)=(i,(1:(ZMod r)ˣ)):=Angle.separated o S ho hχ hu hz P ιc he
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem rigid (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (R:Reps A N q) (P:Split A r) (hr:Odd r)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hz:∀i,Clean (R.rep i).val r)
    (ha:Labels (e:=S.e) (o:=o) R z)
    (hb:Ray.Law ιc o S.e π R z g (b g).toAdd)
    (hg:AtInertia 2 g.val) (D:Fibre S.e o n) :
    ∃τ:Equiv.Perm (Disk A n),∀i:Disk A n,
    (τ i).1=i.1 ∧ coord z (τ i)=coord z i+red n (b g).toAdd ∧
      g.val.toRingHom ∘ liftJ ιc (D.genuine π R i)=liftJ ιc (D.genuine π R (τ i)) ∧
      ∀t:(ZMod r)ˣ,g.val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P (i,t)))=
        liftJ ιc (point π o (Angle.deep D R P (τ i,t))) :=by
  obtain ⟨j,B,d,w,_,hD,h⟩:=PrincipalTest.shift_all o S ho hχ ιc n P R hd hu hz ha g
  obtain ⟨τ,hτ⟩:=h n le_rfl D
  obtain ⟨ν,hν⟩:=hb n D
  refine ⟨τ,fun i=>?_⟩
  obtain ⟨h₁,_,h₃⟩:=hτ i
  obtain ⟨hi,hd'⟩:=pair_fixed o S ho hχ ιc hd R P hr hu hz hg (hD i.1)
  have hc:=Distinguish.label S ho hd hu ιc D R ha (τ i) (ν i)
    ((congrFun h₃.jj.1 0).symm.trans (congrFun (hν i).2 0))
  refine ⟨h₁.trans hi,hc.trans (hν i).1,h₃.jj.1,fun t=>?_⟩
  rw [hd'] at h₃
  have ht:=h₃.jj.2 t.val
  rw [Units.val_one,one_mul] at ht
  exact ht

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
