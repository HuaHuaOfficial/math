import DotsCrossHClass

/-! Transfer the tame labels to the same prime on both old and new rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair.Angle (layer deep Step fibres address Locked both both_lc coord₂ lg Based retag synchronized discrete based)
open G5.AstraOnePlace (Digit)
open scoped DotsCurve.Center.System Topology

namespace Angle
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {α β:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}

section AtPrime
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}

theorem record (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (M:Model) (w:ℤ) (hb:Continuous b)
    (hc:IsLocallyConstant ρ) (hL:Function.Surjective (lg L)) (ha:Based P R L a)
    (hs:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (hD:∀(n:ℕ) (D:Fibre S.e o n) g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd) :
    Table o π π₀ ιc S.e R P hα hβ hab M w z b L a ρ := by
  have h₀:=retag o S S₀ ho hχ hd hu he ha hz hs
  exact ⟨hc,hL,ha,hs,h₀,hD,entry hα hβ hab hc h₀ M w,
    fun n D=>high_entry hα hβ hab hb hc D (hD n D) M w⟩

theorem assemble (o:Oriented A f) (S:DyadicAt p π) (S₀:DyadicAt p π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (he:Odd (Fintype.card (ClassGroup A))) (hz:Labels (e:=S.e) (o:=o) R z)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (M:Model) (w:ℤ) (hb:Continuous b)
    (H:∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd) (P:Split A r) (hh:2^h∣r-1) :
    ∃(L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h),
      Table o π π₀ ιc S.e R P hα hβ hab M w z b L a ρ := by
  obtain ⟨L,hL⟩:=discrete hh
  obtain ⟨a,ha⟩:=based P R L he R.hq
  obtain ⟨ρ,hc,hs,hD⟩:=synchronized o S ho hχ ιc P R hd hu R.hq hz he ha H
  exact ⟨L,a,ρ,record o S S₀ ho hχ hd hu he hz hα hβ hab M w hb hc hL ha hs hD⟩

def At (hα:α≠0) (hβ:β≠0) (o:Oriented A f) (π₀:A→+*ZMod N) (ιc:AA→+*ℂ)
    (R:Reps A N r) (P:Split A r) (hab:α≠β) (M:Model) (w:ℤ) (j:ℕ)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h)
    (x:(diagram α β).HSel χ) : Prop :=
  let D:=diagram α β
  let H:=fun t=>CM.AxisPair.Integral.halves (Triad.geometric_half hα hβ hab)
     (CM.AxisPair.Integral.pile (address L a) (pay ιc M α β w o π₀ R P) t) j
  ∃f:D.hcycles χ,(∀g:cutGroup χ,f.val g.val=∑s,CM.AxisPair.Integral.cob D ρ H g s) ∧ D.hcls χ f=x

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.augmented {hα:α≠0} {hβ:β≠0} {hab:α≠β} {e:A→+*ℤ_[2]}
    (T:Table o π π₀ ιc e R P hα hβ hab M w z b L a ρ)
    {j:ℕ} {x:(diagram α β).HSel χ}
    (hx:(diagram α β).HLevel χ (w • newTrace π₀ o R P (Triad.read ιc M α β)) j x) :
    At hα hβ o π₀ ιc R P hab M w j L a ρ x :=
  T.center.augmented j hx
end AtPrime

end Angle
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Angle.record
#print axioms DotsLift.CrossPrime.Triad.Angle.assemble
#print axioms DotsLift.CrossPrime.Triad.Angle.At
#print axioms DotsLift.CrossPrime.Triad.Angle.Table.augmented
