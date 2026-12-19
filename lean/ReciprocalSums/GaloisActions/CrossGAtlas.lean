import ReciprocalSums.GaloisActions.CrossGOccupy
import ReciprocalSums.GaloisActions.CrossGFrames
import ReciprocalSums.LevelStructures.CrossKHecke

/-! No independent choice of cut, scale or model after the moving
chart is read.  The comparison family uses the recorded coefficients
of the original model and precisely the odd bad primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.ResidualRepresentations (divisors divisors_spec)
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.OnePlace (Visible)
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair.Ray (Law)
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open CM.AxisPair.Hilbert (ClearAt)
open CM.QSeries (effective effective_ne trim)
open CM.QSeries.Quay (wide)
open scoped Classical ComplexConjugate

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T N q : ℕ} {M : Model} {S : Finset ℕ}
theorem ComplexFrame.Frames.rootAtlas
    {D : ComplexFrame α β} {d : ℕ} {hd : 1<d} {hN : 1<d^2}
    {M' J : Model} {δ : ℚ}
    (F : D.Frames hd hN (Series.recorded (E α β)) M M' J δ) (P : Packet α β) (h : P.jammed)
    (hs : Series.Supports (E α β) d) :
    ∃ (τ:Γ ℚ) (ιc:AA→ₐ[ℚ]ℂ) (V:Axes (Geom α β)),
      (∀z:AA,ιc (τ z)=conj (ιc z)) ∧ Four V τ ∧
      ∀ (T q:ℕ) [Fact q.Prime], q≠2 → q.Coprime d →
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ)
        (c:JointBase V τ (T+q+4*d^2) p χ (tame d)),
        letI := cut_number_field c.cut.cuts
        letI := quadratic_order (cut_degree c.cut.cuts)
        letI : NeZero (d^2) := ⟨by omega⟩

        ClearAt M' (d^2) p ∧
          ∃ (X:WithEis (cutField χ) p (d^2) q) (j:ℕ),
            Pulse.Occupied P.radical (effective d δ) χ j X J M'
              ιc.toRingHom (tame d) := by
  letI : NeZero (d^2) := ⟨by omega⟩
  have hb := Series.allow_recorded (E α β) d
  have htrim : trim (Series.recorded (E α β)) [2] = Series.recorded (E α β) := by
    funext p
    by_cases hp:p=2 <;> simp [trim,Series.recorded,hp]
  have hcost : Pulse.CorrectAt α β (tame d) (Series.recorded (E α β)) := by
    intro q hq hq'
    have hq₂ := (Finset.mem_erase.mp hq).1
    have hq'':q∈tame (Series.level α β) := by
      rw [P.tame_eq (by omega) hs]; exact hq
    refine ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq'').2).2.1,?_⟩
    simp [Series.recorded,Series.aprime,hq₂,hq'.out]
  have hbad : divisors (Geometry.bad α β) ⊆ tame d := by
    change tame (Series.level α β) ⊆ tame d
    exact (P.tame_eq (by omega) hs).le
  obtain ⟨τ,ιc,V,hι,hV,H⟩ := F.port P h hs
  obtain ⟨hv,_,_,hM,hM',hpar,_⟩ := F
  have hM₁ : D.Param M hd (trim (Series.recorded (E α β)) [2]) ((δ:ℂ)/D.r) := by
    rw [htrim]; exact hM
  have hM₂ : D.Param M' hN (trim (Series.recorded (E α β)) [2]) ((δ:ℂ)/D.r) := by
    rw [htrim]; exact hM'
  refine ⟨τ,ιc,V,hι,hV,?_⟩
  intro T q hq ho' hn
  obtain ⟨p,hp,χ,c,hc,hc',hc'',X,hC⟩ := H T q ho' hn
  letI := cut_number_field c.cut.cuts
  letI := quadratic_order (cut_degree c.cut.cuts)
  have hm := c.cut.clean.residue
  have ho : p%8=7 := by omega
  have hu := (cut_arithmetic hp.out ho c.cut.cuts).2
  have hS : ∀s∈tame d,s.Prime ∧ ¬s∣2 := divisors_spec (n:=d)
  have supN := hs.raise_level (by decide : (2:ℕ)≠0)
  obtain ⟨j,hj⟩ := Pulse.docket (X:=X) (ιc:=ιc.toRingHom)
    P.radical V P h hN supN (effective_ne d hv) hpar c.cut c.cut.cuts c.above hc'' hu
    (by simpa only [tame_raise d (by decide : (2:ℕ)≠0)] using hC)
  rw [tame_raise d (by decide : (2:ℕ)≠0)] at hj
  have hdraw := hj.draw P ho c.cut.cuts rfl hb hs.1 hM₁ hc hM₂ hc' hpar hc'' hcost hu
  exact ⟨p,hp,χ,c,hc',X,j,hdraw.occupy P hp.out hm c.above c.cut.cuts hbad hS⟩

end ReciprocalSums.CrossPrime.Triad
end
