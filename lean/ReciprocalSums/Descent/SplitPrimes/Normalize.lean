import ReciprocalSums.Descent.SplitPrimes.Reflection
import ReciprocalSums.CMForms.CMUniversalTurn
import ReciprocalSums.Descent.SplitPrimes.Roll
import ReciprocalSums.RayClassGroups.Unique

/-! On an exact tame quotient a geometric translation may be compared
with the pre-existing signed character, not just some unrelated cyclic
character. The coefficient-index convention is fixed on both rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Derivative
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {r h:ℕ} {χ:Quad ℚ} {ρ ψ:cutGroup χ→*Digit h} {s:cutGroup χ}

theorem choose_power (ht:TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) r) s)
    (hs:ReciprocalSums.RayClassGroups.Signed r s ψ) (hc:IsLocallyConstant ρ)
    (hρ:Function.Surjective ρ) (hk:∀x∈ReciprocalSums.RayClassGroups.relations (cutGroup χ) r,ρ x=1) :
    ∃k:ℕ, (∀x,ψ x=ρ x^k) ∧ Function.Surjective (powMonoidHom k:Digit h→*Digit h) := by
  obtain ⟨d,hd⟩:=hs.all_powers ht hc.continuous hk
  obtain ⟨g,hg⟩:=hρ (Multiplicative.ofAdd 1)
  obtain ⟨k,hk'⟩:=ReciprocalSums.RayClassGroups.digit_spans hs.2.1 (ψ g)
  have he:ρ s^k=ψ s := by
    rw [←map_pow,hd,hk',←hd,hg,hs.2.1]
  let f:Digit h→*Digit h:=powMonoidHom k
  have h₀:ψ=f.comp ρ := by
    apply ReciprocalSums.RayClassGroups.determined ht hs.1 ((show Continuous f from continuous_of_discreteTopology).comp
      hc.continuous) hs.kills
    · intro x hx
      rw [MonoidHom.comp_apply,hk x hx,map_one]
    exact he.symm
  refine ⟨k,(fun x=>DFunLike.congr_fun h₀ x),?_⟩
  intro y
  obtain ⟨x,hx⟩:=hs.onto y
  exact ⟨ρ x,(DFunLike.congr_fun h₀ x).symm.trans hx⟩

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] [Fact r.Prime]
    {p N q n:ℕ} {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N} {P:Split A r} {R:Reps A N q}
    {ιc:AA→+*ℂ} {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)}
    {z:ClassGroup A→ℤ_[2]} {b:cutGroup χ→ℤ_[2]} {e:A→+*ℤ_[2]}

def normalized (L:(ZMod r)ˣ→*Digit h) (k:ℕ) := (powMonoidHom k).comp L
def scaled (a:ClassGroup A→ZMod (2^h)) (k:ℕ) (i:ClassGroup A) := (k:ZMod (2^h))*a i

theorem normal_lg (L:(ZMod r)ˣ→*Digit h) (k:ℕ) (t:(ZMod r)ˣ) :
    lg (normalized L k) t=(k:ZMod (2^h))*lg L t := by
  exact (show lg (normalized L k) t=lg L (t^k) from congrArg Multiplicative.toAdd
    (map_pow L t k).symm).trans (lg_pow L t k)

theorem normal_addr (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (k:ℕ)
    (i:ClassGroup A) (t:(ZMod r)ˣ) :
    addr (normalized L k) (scaled a k) i t=(k:ZMod (2^h))*addr L a i t := by
  rw [addr,scaled,normal_lg,addr,mul_sub]

theorem normal_based (ha:Based P R L a) (k:ℕ) :
    Based P R (normalized L k) (scaled a k) := by
  intro i
  obtain ⟨x,hx,t,ht,hc⟩:=ha i
  refine ⟨x,hx,t,ht,?_⟩
  rw [scaled,normal_lg,←hc,mul_left_comm]

theorem normal_step {g:cutGroup χ} {k:ℕ} (hk:ψ g=ρ g^k)
    (hg:Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) :
    Step (fibres o π R P ιc) (address (normalized L k) (scaled a k)) g (ψ g).toAdd := by
  obtain ⟨u,hu⟩:=hg
  refine ⟨u,fun i=>⟨?_,(hu i).2⟩⟩
  have hv:(ψ g).toAdd=(k:ZMod (2^h))*(ρ g).toAdd := by
    rw [hk]
    change k • (ρ g).toAdd=_
    rw [nsmul_eq_mul]
  change addr (normalized L k) (scaled a k) (u i).1 (u i).2 =
    addr (normalized L k) (scaled a k) i.1 i.2+(ψ g).toAdd
  rw [normal_addr,normal_addr,hv,←mul_add]
  exact congrArg ((k:ZMod (2^h))*·) (hu i).1

theorem normal_locked {g:cutGroup χ} {k:ℕ} (hk:ψ g=ρ g^k)
    {D:Fibre e o n} {t:ℤ_[2]}
    (hg:Locked o π R P ιc D L a z g t (ρ g).toAdd) :
    Locked o π R P ιc D (normalized L k) (scaled a k) z g t (ψ g).toAdd := by
  obtain ⟨u,hu⟩:=hg
  refine ⟨u,fun i=>⟨Prod.ext ?_ ?_,(hu i).2⟩⟩
  · have hfst:=congrArg Prod.fst (hu i).1
    exact hfst
  have hv:(ψ g).toAdd=(k:ZMod (2^h))*(ρ g).toAdd := by
    rw [hk]
    change k • (ρ g).toAdd=_
    rw [nsmul_eq_mul]
  change addr (normalized L k) (scaled a k) (u i).1.1 (u i).2 =
    addr (normalized L k) (scaled a k) i.1.1 i.2+(ψ g).toAdd
  rw [normal_addr,normal_addr,hv,←mul_add]
  have hsnd:=congrArg Prod.snd (hu i).1
  exact congrArg ((k:ZMod (2^h))*·) hsnd

variable [Fact p.Prime] [NeZero N] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem onto (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (hL:Function.Surjective (lg L))
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) :
    Function.Surjective ρ := by
  intro v
  obtain ⟨y,hy⟩:=hL (-v.toAdd)
  let i:ClassGroup A:=1
  obtain ⟨k,hk,hc,hI⟩:=Hilbert.coprime_scalar (R.rep i) (hr i)
  obtain ⟨g,hg⟩:=PrincipalTest.turn_j o S ho hχ ιc P hk
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc) y
  have h:= (hg (R.rep i).val.toAddSubgroup (fun x=>(R.rep i).val.mul_mem_right x hI)).2 1
  rw [mul_one] at h
  obtain ⟨u,hh⟩:=hρ g
  have hi:u (i,1)=(i,y):=separated o S ho hχ hu hr P ιc
    ((congrFun (hh (i,1)).2 0).symm.trans h)
  have hm:=(hh (i,1)).1
  rw [hi] at hm
  change a i-lg L y=a i-lg L 1+(ρ g).toAdd at hm
  have hz:lg L 1=0:=by unfold lg;rw [map_one];rfl
  rw [hy,hz,sub_zero,sub_neg_eq_add] at hm
  exact ⟨g,Multiplicative.toAdd.injective (add_left_cancel hm.symm)⟩

theorem transfer (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (he:Odd (Fintype.card (ClassGroup A)))
    (hL:Function.Surjective (lg L)) (ha:Based P R L a)
    (ht:TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) r) s) (hs:ReciprocalSums.RayClassGroups.Signed r s ψ)
    (hc:IsLocallyConstant ρ) (hsup:ReciprocalSums.RayClassGroups.Supported (r:ZI) ρ)
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (hD:∀(n:ℕ) (D:Fibre S.e o n) g,Locked o π R P ιc D L a z g (b g) (ρ g).toAdd) :
    ∃(L':(ZMod r)ˣ→*Digit h) (a':ClassGroup A→ZMod (2^h)),
      Function.Surjective (lg L') ∧ Based P R L' a' ∧
      (∀g,Step (fibres o π R P ιc) (address L' a') g (ψ g).toAdd) ∧
      ∀(n:ℕ) (D:Fibre S.e o n) g,Locked o π R P ιc D L' a' z g (b g) (ψ g).toAdd := by
  have hkill : ∀x∈ReciprocalSums.RayClassGroups.relations (cutGroup χ) r,ρ x=1 := by
    rintro x (hx|⟨u,hu',v,w,hw,rfl⟩)
    · exact hsup x hx
    rw [map_mul,outer o S ho hχ hd hu hr he ha hρ u hu' v w hw,mul_inv_cancel]
  obtain ⟨k,hk,hfull⟩:=choose_power ht hs hc (onto o S ho hχ hu hr hL hρ) hkill
  refine ⟨normalized L k,scaled a k,?_,normal_based ha k,
    fun g=>normal_step (hk g) (hρ g),fun n D g=>normal_locked (hk g) (hD n D g)⟩
  intro v
  obtain ⟨t,ht⟩:=hfull (Multiplicative.ofAdd v)
  obtain ⟨i,hi⟩:=hL t.toAdd
  have hi':L i=t:=Multiplicative.toAdd.injective hi
  refine ⟨i,?_⟩
  unfold lg normalized
  rw [MonoidHom.comp_apply,hi',ht]
  rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle

end


/-! Normalize the actual phase by testing inertia on a single order-r
lattice, not by assuming an Artin map or a signed CM reciprocity law. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Derivative
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors

variable {r h:ℕ} [Fact r.Prime] {χ:Quad ℚ} {ρ ψ:cutGroup χ→*Digit h} {s:cutGroup χ}
    {A:Type} [CommRing A] {P:Split A r}

theorem standard (P:Split A r) :
    PrincipalTest.std r A=Hilbert.slice P (⊤:Ideal A).toAddSubgroup (some 1) := by
  ext x
  rw [Hilbert.slice_mem,Hilbert.form_some,one_mul,sub_eq_zero]
  constructor
  · rintro ⟨z,y,_,rfl⟩
    refine ⟨by trivial,?_⟩
    simp
  · rintro ⟨_,hx⟩
    obtain ⟨z,hz⟩:=ZMod.intCast_surjective (P.l x)
    obtain ⟨y,hy⟩:=P.ker (x-z) (by rw [map_sub,map_intCast,hz,sub_self])
      (by rw [map_sub,map_intCast,hz,hx,sub_self])
    exact ⟨z,y,by simp,by rw [one_mul,←hy];abel⟩

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] {p N q:ℕ} {f:Form p N}
   {o:Oriented A f} {π:A→+*ZMod N} {R:Reps A N q} {ιc:AA→+*ℂ}
   {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)}

variable [Fact p.Prime] [NeZero N] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

private theorem lead (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (R:Reps A N q)
    (P:Split A r) (ιc:AA→+*ℂ) (i:ClassGroup A) (t:(ZMod r)ˣ) :
    fibres o π R P ιc (i,t) 0 =
    PrincipalTest.coordJ ιc o (Hilbert.slice P (R.rep i).val.toAddSubgroup (some t.val)) := by
  obtain ⟨k,hk,hi⟩:=wide P (R.rep i) t
  have he : ιc (fibres o π R P ιc (i,t) 0)=
      PrincipalTest.invJ o (Hilbert.slice P (R.rep i).val.toAddSubgroup (some t.val)) :=
    congrFun (Hilbert.algebraic o S ho hχ ιc hk hi) 0
  unfold PrincipalTest.coordJ
  rw [←he]
  exact (Function.leftInverse_invFun ιc.injective _).symm

theorem at_standard (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) {e:A→+*ℤ_[2]}
    (hd:2∣N) (hr:∀i,Clean (R.rep i).val r) (D:Fibre e o 0)
    (P:Split A r) (ιc:AA→+*ℂ) :
    ∃i:Pair A r, fibres o π R P ιc i 0=PrincipalTest.coordJ ιc o (PrincipalTest.std r A) := by
  have htop (m:ℕ) : Clean (1:(Ideal A)⁰).val m :=
    Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  obtain ⟨x,y,_,_,_,_,hl,hr',hy,hy',he⟩:=PrincipalTest.clear_joint P D
    (I:=1) (J:=R.rep 1) (htop 2) ((R.hN 1).smaller hd) (htop r) (hr 1)
    (by rw [map_one,R.at_class])
  have hx:x≠0:=fun h=>hl.ne_zero (by rw [h,map_zero])
  have hyn:y≠0:=fun h=>zero_ne_one (by rw [←hy,h,map_zero])
  let w:=hl.unit/hr'.unit
  have hw:Ratio P x w:=Ratio.ofUnits hl hr'
  have hh:=PrincipalTest.scale_slice P hl hw.1 hy hy' (PrincipalTest.scaled_ideal he) 1
  rw [mul_one] at hh
  have hv:=PrincipalTest.invJ_eq o hx hyn hh
  refine ⟨(1,w),?_⟩
  rw [lead o S ho hχ,standard P]
  unfold PrincipalTest.coordJ
  apply congrArg (Function.invFun ιc)
  change PrincipalTest.invJ o (Hilbert.slice P (R.rep 1).val.toAddSubgroup (some w.val)) =
    PrincipalTest.invJ o (Hilbert.slice P (⊤:Ideal A).toAddSubgroup (some 1))
  change PrincipalTest.invJ o (Hilbert.slice P (1:Ideal A).toAddSubgroup (some 1)) =
    PrincipalTest.invJ o (Hilbert.slice P (R.rep 1).val.toAddSubgroup (some w.val)) at hv
  rw [Ideal.one_eq_top] at hv
  exact hv.symm

def Quiet (o:Oriented A f) (r:ℕ) (χ:Quad ℚ) (ιc:AA→+*ℂ) :=
  ∀w:cutGroup χ,ReciprocalSums.RayClassGroups.Off (r:ZI) w.val→
     ∃(u:Γ ℚ) (t:cutGroup χ),t.val=u*w.val*u⁻¹ ∧
       (t^Fintype.card (ClassGroup A)).val (PrincipalTest.coordJ ιc o (PrincipalTest.std r A))=
         PrincipalTest.coordJ ιc o (PrincipalTest.std r A)

theorem supports (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (he:Odd (Fintype.card (ClassGroup A)))
    (ha:Based P R L a) (hq:Quiet o r χ ιc)
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd) :
    ReciprocalSums.RayClassGroups.Supported (r:ZI) ρ := by
  obtain ⟨D⟩:=fibre_exists o S.e hd 0
  obtain ⟨i,hi⟩:=at_standard o S ho hχ hd hr D P ιc
  intro w hw
  obtain ⟨u,t,ht,hf⟩:=hq w hw
  let c:=Fintype.card (ClassGroup A)
  obtain ⟨σ,hσ⟩:=hρ (t^c)
  have hH:σ i=i:=separated o S ho hχ hu hr P ιc
    ((congrFun (hσ i).2 0).symm.trans (by
      change (t^c).val (fibres o π R P ιc i 0)=fibres o π R P ιc i 0
      rw [hi]
      exact hf))
  have hv:=(hσ i).1
  rw [hH,map_pow] at hv
  have hx:(ρ t)^c=1:=by
    apply Multiplicative.toAdd.injective
    exact add_left_cancel (hv.symm.trans (add_zero _).symm)
  have hz:ρ t=1:=by
    apply Multiplicative.toAdd.injective
    apply (odd_unit h he).mul_left_cancel
    change (c:ZMod (2^h))*(ρ t).toAdd=(c:ZMod (2^h))*0
    rw [mul_zero,←nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd hx
  by_cases hv':u∈cutGroup χ
  · let v:cutGroup χ:=⟨u,hv'⟩
    have ht':t=v*w*v⁻¹:=Subtype.ext ht
    rw [ht',map_mul,map_mul,map_inv,mul_comm (ρ v),mul_assoc,mul_inv_cancel,mul_one] at hz
    exact hz
  rw [outer o S ho hχ hd hu hr he ha hρ u hv' w t ht,inv_eq_one] at hz
  exact hz

theorem tame_fiber (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (hL:Function.Surjective (lg L))
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    {z:ClassGroup A→ℤ_[2]} (hz:Labels (e:=S.e) (o:=o) R z)
    (b:cutGroup χ→*Multiplicative ℤ_[2]) (d:ℕ)
    (law:∀g,Ray.Law ιc o S.e π R z g (2^d*(b g).toAdd))
    (hr':2<r) (v:Digit h) :
    ∃g:cutGroup χ,b g=1 ∧ ρ g=v := by
  obtain ⟨y,hy⟩:=hL (-v.toAdd)
  let i:ClassGroup A:=1
  obtain ⟨k,hk,hc,hI⟩:=Hilbert.coprime_scalar (R.rep i) (hr i)
  obtain ⟨g,hg',hg⟩:=PrincipalTest.turn_kernel o S ho hχ ιc P R hd hu hz b d law hr' y
  have h:= (hg k hk ((Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc)
    (R.rep i).val.toAddSubgroup (fun x=>(R.rep i).val.mul_mem_right x hI)).2 1
  rw [mul_one] at h
  obtain ⟨u,hh⟩:=hρ g
  have hi:u (i,1)=(i,y):=separated o S ho hχ hu hr P ιc
    ((congrFun (hh (i,1)).2 0).symm.trans h)
  have hm:=(hh (i,1)).1
  rw [hi] at hm
  change a i-lg L y=a i-lg L 1+(ρ g).toAdd at hm
  have hz':lg L 1=0:=by unfold lg;rw [map_one];rfl
  rw [hy,hz',sub_zero,sub_neg_eq_add] at hm
  exact ⟨g,hg',Multiplicative.toAdd.injective (add_left_cancel hm.symm)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
