import ReciprocalSums.Descent.SplitPrimes.Class
import ReciprocalSums.Descent.SplitPrimes.Roll
import ReciprocalSums.CMForms.CMUnwind

/-! Before any trace at two: both ordered j coordinates are fixed separately,
even though the index of the level sublattice is even. The displacement is
detected on the *first* coordinate, whose index is odd. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open Tate Velu Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Good
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   [Ring.HasFiniteQuotients A] [CharZero A] {p N q r h k:ℕ}
   {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N}
   {R:Reps A N q} {χ:Quad ℚ} {ιc:AA→+*ℂ}

omit [CharZero A] in
theorem odd_covers (R:Reps A N q) (hd:2∣N) (i:ClassGroup A) :
    ∃ k:ℕ,Odd k ∧ ∀x:A,(k:A)*x ∈ (R.rep i).val.toAddSubgroup := by
  haveI : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  obtain ⟨k,_,hk,hi⟩:=Hilbert.coprime_scalar (R.rep i) ((R.hN i).smaller hd)
  exact ⟨k,Nat.coprime_two_left.mp hk,fun x=>(R.rep i).val.mul_mem_right x hi⟩

variable [Fact p.Prime] [NeZero N] [Fintype (ClassGroup A)]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] {w:cutGroup χ}

theorem old_j (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (ιc:AA→+*ℂ)
    (R:Reps A N q) (hw:AtInertia 2 w.val) (i:ClassGroup A) :
    w.val.toRingHom ∘ liftJ ιc (CM.base π o R i) = liftJ ιc (CM.base π o R i) := by
  obtain ⟨k,hk,hi⟩:=odd_covers R hd i
  have hf:=PrincipalTest.unramified_j o S ho hχ ιc hd w hw hk hi
  obtain ⟨j,hj⟩:=Hilbert.orbit o S ho hχ ιc R w
  have hE:PrincipalTest.coordJ ιc o (R.rep i).val.toAddSubgroup=
      PrincipalTest.coordJ ιc o (R.rep (j*i)).val.toAddSubgroup:=
    hf.symm.trans (congrFun (hj i) 0)
  obtain ⟨k',hk',hi'⟩:=odd_covers R hd (j*i)
  have h₁:0<k:=by obtain ⟨_,he⟩:=hk;omega
  have h₂:0<k':=by obtain ⟨_,he⟩:=hk';omega
  have hi₁:ιc (PrincipalTest.coordJ ιc o (R.rep i).val.toAddSubgroup)=
      PrincipalTest.invJ o (R.rep i).val.toAddSubgroup:=
    congrFun (Hilbert.algebraic o S ho hχ ιc h₁ hi) 0
  have hi₂:ιc (PrincipalTest.coordJ ιc o (R.rep (j*i)).val.toAddSubgroup)=
      PrincipalTest.invJ o (R.rep (j*i)).val.toAddSubgroup:=
    congrFun (Hilbert.algebraic o S ho hχ ιc h₂ hi') 0
  obtain ⟨x,y,hx,hy,he⟩:=PrincipalTest.invJ_scale o h₁ h₂ hi hi'
    (hi₁.symm.trans ((congrArg ιc hE).trans hi₂))
  have h₃ : Ideal.span ((R.rep i).val.toAddSubgroup:Set A)=(R.rep i).val:=Ideal.span_eq _
  have h₄ : Ideal.span ((R.rep (j*i)).val.toAddSubgroup:Set A)=(R.rep (j*i)).val:=Ideal.span_eq _
  have hh:i=j*i:=by simpa [R.at_class] using recover_ideal h₃ h₄ hx hy he
  rw [hj,←hh]

theorem old_pay (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (ιc:AA→+*ℂ)
    (R:Reps A N q) (hw:AtInertia 2 w.val) (i:ClassGroup A) (M:Model) (m:ℚ) :
    act m w.val (read ιc M m (CM.base π o R i))=read ιc M m (CM.base π o R i) :=
  move_value M m (g:=w.val) (P:=CM.base π o R i) (Q:=CM.base π o R i)
    (old_j o S ho hχ hd ιc R hw i)

variable [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
    {ρ:cutGroup χ→*Multiplicative (ZMod (2^h))}

theorem fixed_at_two (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (ho':Odd r)
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (hw:AtInertia 2 w.val) (i:Pair A r) :
    w.val.toRingHom ∘ fibres o π R P ιc i=fibres o π R P ιc i := by
  obtain ⟨k,hk,hi⟩:=odd_covers R hd i.1
  have hH (x:A) : ((r*k:ℕ):A)*x∈layer R P i := by
    rw [Nat.cast_mul,mul_assoc,←nsmul_eq_mul]
    refine ⟨(R.rep i.1).val.toAddSubgroup.nsmul_mem (hi x) _,
      show Hilbert.form P (some i.2.val) (r • ((k:A)*x))=0 from ?_⟩
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hf:=PrincipalTest.unramified_j o S ho hχ ιc hd w hw (ho'.mul hk) hH
  obtain ⟨τ,hτ⟩:=hρ w
  have hh:τ i=i:=separated o S ho hχ hu hr P ιc ((congrFun (hτ i).2 0).symm.trans hf)
  exact (hτ i).2.trans (congrArg (fibres o π R P ιc) hh)

theorem new_pay (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (ho':Odd r)
    (hρ:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (hw:AtInertia 2 w.val) (i:Pair A r) (M:Model) (m:ℚ) (u:ℤ) :
    act m w.val (pay ιc M m u o π R P i)=pay ιc M m u o π R P i := by
  change actHom m w.val (u • read ιc M m (point π o (layer R P i)))=_
  rw [map_zsmul]
  exact congrArg (u • ·) (move_value M m (g:=w.val)
    (P:=point π o (layer R P i)) (Q:=point π o (layer R P i))
    (fixed_at_two o S ho hχ hd hu hr ho' hρ hw i))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
