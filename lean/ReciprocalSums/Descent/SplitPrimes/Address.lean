import ReciprocalSums.Descent.SplitPrimes.Angle
import ReciprocalSums.Descent.SplitPrimes.Hilbert
import ReciprocalSums.Descent.Hull
import ReciprocalSums.CMForms.CMOneAction

/-! A genuine conductor-r class is distinguished by its first algebraic
j-coordinate alone. Consequently the common logarithmic displacement extracted
from a table action is uniquely defined, additive and locally constant. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N q r h:ℕ} [Fact r.Prime] {f:Form p N}
   {o:Oriented A f} {χ:Quad ℚ} {π:A→+*ZMod N} {P:Split A r} {R:Reps A N q}
   {ιc:AA→+*ℂ}

abbrev Pair (A:Type) [CommRing A] [IsDomain A] (r:ℕ) :=
  ClassGroup A × (ZMod r)ˣ

def layer (R:Reps A N q) (P:Split A r) (d:Pair A r) :=
  Hilbert.slice P (R.rep d.1).val.toAddSubgroup (some d.2.val)

def fibres (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r)
    (ιc:AA→+*ℂ) (d:Pair A r) :=
  liftJ ιc (point π o (layer R P d))

theorem span_layer (hr:∀i,Clean (R.rep i).val r) (P:Split A r) (d:Pair A r) :
    Ideal.span (layer R P d:Set A)=(R.rep d.1).val := by
  rw [layer,Hilbert.slice_ideal]
  exact P.vertical_span (hr _) d.2.ne_zero

theorem scale_layer (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hr:∀i,Clean (R.rep i).val r)
    {i j:Pair A r} {x y:A} (hx:x≠0) (hy:y≠0)
    (he:scale x (layer R P i)=scale y (layer R P j)) : i=j := by
  obtain ⟨i,t⟩:=i
  obtain ⟨j,u⟩:=j
  have h₁:=span_layer hr P (i,t)
  have h₂:=span_layer hr P (j,u)
  have e:i=j := by simpa [R.at_class] using recover_ideal h₁ h₂ hx hy he
  subst j
  have h₃:=recover_line hu h₁ h₂ hx he
  have h₄:some (t:ZMod r)=some (u:ZMod r) :=
    (Hilbert.Supplies.ideal P (hr i)).distinct h₃
  rw [Units.ext (Option.some.inj h₄)]

variable [Fintype (ClassGroup A)] [Fact p.Prime] [NeZero N] [Ring.HasFiniteQuotients A]
   [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem separated (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:∀i,Clean (R.rep i).val r) (P:Split A r) (ιc:AA→+*ℂ) :
    Function.Injective (fun i=>fibres o π R P ιc i 0) := by
  have hw (i:Pair A r) : Hilbert.Wide (layer R P i) := by
    have hw':Hilbert.Wide (R.rep i.1).val.toAddSubgroup :=
      ⟨_,Ideal.absNorm_pos_of_nonZeroDivisors (R.rep i.1),
        fun x=>(R.rep i.1).val.mul_mem_right x (Ideal.absNorm_mem _)⟩
    exact hw'.slice P _
  have hj (i:Pair A r) :
      ιc (fibres o π R P ιc i 0)=PrincipalTest.invJ o (layer R P i) := by
    obtain ⟨k,hk,hi⟩:=hw i
    exact congrFun (Hilbert.algebraic o S ho hχ ιc hk hi) 0
  intro i j he
  obtain ⟨k,hk,hi⟩:=hw i
  obtain ⟨t,ht,hj'⟩:=hw j
  obtain ⟨x,y,hx,hy,hxy⟩:=PrincipalTest.invJ_scale o hk ht hi hj'
    ((hj i).symm.trans ((congrArg ιc he).trans (hj j)))
  exact scale_layer hu hr hx hy hxy

section Generic
variable {B:Type} [Nonempty B] {X:B→Fin 2→AA} {c:B→ZMod (2^h)}
    {g w:cutGroup χ} {s t:ZMod (2^h)}

def Step (X:B→Fin 2→AA) (c:B→ZMod (2^h)) (g:cutGroup χ) (s:ZMod (2^h)) :=
  ∃τ:Equiv.Perm B,∀i,c (τ i)=c i+s ∧ g.val.toRingHom ∘ X i=X (τ i)

omit [Nonempty B] in
theorem Step.compose (hg:Step X c g s) (hw:Step X c w t) : Step X c (g*w) (s+t) := by
  obtain ⟨u,hu⟩:=hg
  obtain ⟨v,hv⟩:=hw
  refine ⟨v.trans u,fun i=>⟨?_,?_⟩⟩
  · rw [Equiv.trans_apply,(hu _).1,(hv _).1];abel
  rw [Equiv.trans_apply,←(hu _).2,←(hv _).2]
  rfl

omit [Nonempty B] in
theorem Step.identify (hx:Function.Injective (fun i=>X i 0)) (hg:Step X c g s)
    (hw:Step X c w t) (i:B) (he:g.val (X i 0)=w.val (X i 0)) : s=t := by
  obtain ⟨u,hu⟩:=hg
  obtain ⟨v,hv⟩:=hw
  have hi:u i=v i:=hx (((congrFun (hu i).2 0).symm.trans he).trans (congrFun (hv i).2 0))
  exact add_left_cancel (((hu i).1.symm.trans (congrArg c hi)).trans (hv i).1)

theorem law (hx:Function.Injective (fun i=>X i 0)) (hs:∀g:cutGroup χ,∃s,Step X c g s) :
    ∃ρ:cutGroup χ→*Multiplicative (ZMod (2^h)), IsLocallyConstant ρ ∧
      ∀g,Step X c g (ρ g).toAdd := by
  choose r hr using hs
  let i:B:=Classical.arbitrary _
  have hm (g w:cutGroup χ) : r (g*w)=r g+r w :=
    (hr _).identify hx ((hr g).compose (hr w)) i rfl
  let ρ:cutGroup χ→*Multiplicative (ZMod (2^h)) :=
    {toFun:=fun g=>Multiplicative.ofAdd (r g)
     map_one':=by
       have hh:=hm 1 1
       rw [mul_one] at hh
       exact congrArg Multiplicative.ofAdd (show r 1=0 from add_left_cancel
         (hh.symm.trans (add_zero (r 1)).symm))
     map_mul':=fun g w=>congrArg Multiplicative.ofAdd (hm g w)}
  refine ⟨ρ,?_,hr⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  let x:=X i 0
  let U:=MulAction.stabilizer (Γ ℚ) x
  have hU:IsOpen (U:Set (Γ ℚ)):=stabilizer_isOpen_of_isIntegral (K:=ℚ) x
  have hf:Tendsto (fun t:cutGroup χ=>(g⁻¹*t).val) (𝓝 g) (𝓝 (1:Γ ℚ)) := by
    simpa only [inv_mul_cancel,Subgroup.coe_one] using
      (show Continuous (fun t:cutGroup χ=>(g⁻¹*t).val) by fun_prop).tendsto g
  filter_upwards [hf.eventually (hU.mem_nhds U.one_mem)] with t ht
  change g.val.symm (t.val x)=x at ht
  exact congrArg Multiplicative.ofAdd ((hr t).identify hx (hr g) i (g.val.symm_apply_eq.mp ht))
end Generic

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
