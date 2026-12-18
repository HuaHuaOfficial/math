import DotsCrossMTable
import DotsCrossPShift

/-! Actual base and transverse entries, before applying any character. -/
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
   {p N n q r h:ℕ} [Fact r.Prime] {f:Form p N} {o:Oriented A f} {π:A→+*ZMod N}
   {P:Split A r} {R:Reps A N q} {χ:Quad ℚ} {ιc:AA→+*ℂ} {e:A→+*ℤ_[2]} {α β:ℚ}
   {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
   {z:ClassGroup A→ℤ_[2]} {ρ:cutGroup χ→*Multiplicative (ZMod (2^h))}
   {b:cutGroup χ→*Multiplicative ℤ_[2]}

theorem base_sum (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N r)
    (P:Split A r) (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) :
    ∑i,pay ιc M α β w o π R P i=w • newTrace π o R P (Triad.read ιc M α β) := by
  unfold pay layer newTrace _root_.DotsCurve.Center.Receiver.CM.descend
  rw [←Finset.smul_sum,Fintype.sum_prod_type]
  apply congrArg (w • ·)
  refine Finset.sum_congr rfl fun i _=>?_
  simp_rw [CM.AxisPair.Hilbert.slice_ideal]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r//x≠0}=>Triad.read ιc M α β (point π o (P.sublat (R.rep i).val (some t.val))))

theorem entry {R:Reps A N r} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (hρ:IsLocallyConstant ρ)
    (hs:∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd)
    (M:Model) (w:ℤ) :
    Integral.Entry hα hβ hab ρ (address L a) (pay ιc M α β w o π R P)
      (w • newTrace π o R P (Triad.read ιc M α β)) := by
  refine Integral.register hα hβ hab ρ hρ _ _ (base_sum o π R P ιc M α β w) ?_
  intro g
  obtain ⟨τ,hτ⟩:=hs g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change move α β g (w • Triad.read ιc M α β (point π o (layer R P i))) =
    w • Triad.read ιc M α β (point π o (layer R P (τ i)))
  rw [map_zsmul]
  exact congrArg (w • ·) (move_value M α β (g:=g.val)
    (P:=point π o (layer R P i)) (Q:=point π o (layer R P (τ i))) (hτ i).2)

theorem high_entry (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hb:Continuous b) (hρ:IsLocallyConstant ρ)
    (D:Fibre e o n) (hs:∀g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd)
    (M:Model) (w:ℤ) :
    Integral.Entry hα hβ hab (both n b ρ) (coord₂ L a z)
      (raised ιc M α β w o π R P D)
      (w • ∑i:CM.Disk A n, Hilbert.descending o π P ιc M α β (D.orbit (R.rep i.1).val i.2)) := by
  refine Integral.register hα hβ hab _ (both_lc n hb hρ) _ _ ?_ ?_
  · unfold raised deep
    rw [←Finset.smul_sum,Fintype.sum_prod_type]
    apply congrArg (w • ·)
    refine Finset.sum_congr rfl fun i _=>?_
    exact Equiv.sum_comp unitsEquivNeZero
      (fun t:{x:ZMod r//x≠0}=>Triad.read ιc M α β (point π o
        (CM.AxisPair.Hilbert.slice P (D.orbit (R.rep i.1).val i.2) (some t.val))))
  intro g
  obtain ⟨τ,hτ⟩:=hs g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change move α β g (w • Triad.read ιc M α β (point π o (deep D R P i))) =
    w • Triad.read ιc M α β (point π o (deep D R P (τ i)))
  rw [map_zsmul]
  exact congrArg (w • ·) (move_value M α β (g:=g.val)
    (P:=point π o (deep D R P i)) (Q:=point π o (deep D R P (τ i))) (hτ i).2)

/-- Augment only the tame variable, before taking any dyadic Fourier component. -/
theorem tame_sum (o:Oriented A f) (π:A→+*ZMod N) (R:Reps A N q)
    (P:Split A r) (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) (D:Fibre e o n)
    (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))) (a:ClassGroup A→ZMod (2^h))
    (z:ClassGroup A→ℤ_[2]) (y:ZMod (2^n)) :
    ∑s:ZMod (2^h), CM.AxisPair.Integral.pile (coord₂ L a z) (raised ιc M α β w o π R P D) (y,s) =
    w • CM.AxisPair.Integral.pile (fun i:CM.Disk A n=>coord z i) (fun i:CM.Disk A n=>
      Hilbert.descending o π P ιc M α β (D.orbit (R.rep i.1).val i.2)) y := by
  unfold CM.AxisPair.Integral.pile
  rw [Finset.sum_comm,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases h₁:coord z i=y
  · rw [ite_eq_left h₁]
    simp only [coord₂,Prod.mk.injEq,h₁,true_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    unfold raised deep
    rw [←Finset.smul_sum]
    exact congrArg (w • ·) (Equiv.sum_comp unitsEquivNeZero
      (fun t:{x:ZMod r//x≠0}=>Triad.read ιc M α β (point π o
        (CM.AxisPair.Hilbert.slice P (D.orbit (R.rep i.1).val i.2) (some t.val)))))
  simp [coord₂,h₁]

end Angle
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Angle.base_sum
#print axioms DotsLift.CrossPrime.Triad.Angle.entry
#print axioms DotsLift.CrossPrime.Triad.Angle.high_entry
#print axioms DotsLift.CrossPrime.Triad.Angle.tame_sum
