import ReciprocalSums.LevelStructures.CrossKAPrime

/-! The same packet is used for the dyadic square, for the rational
two-descent, and for the complex modular periods. The coefficient level
is that of the true curve; no assumption of a rational Legendre form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.ResidualRepresentations (divisors divisors_spec)
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.QSeries (effective)
open scoped Classical

theorem Packet.no_jam {α β:ℚ} (P:Packet α β)
    (hmod:OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem) :
    ¬P.jammed := by
  intro jam
  obtain ⟨hb,hba⟩:=P.positive
  have ha:=hb.trans hba
  obtain ⟨D⟩:=complex_frame ha.ne' hb.ne' hba.ne'
  obtain ⟨d,hd,hN,M,M',J,δ,h₂,hs,hb',F⟩:=D.from_modularity ha.ne' hb.ne' hba.ne' hmod
  obtain ⟨τ,ιc,V,_,_,A⟩:=F.rootAtlas P jam hs
  obtain ⟨q,hq,hq'⟩:=Nat.exists_infinite_primes (d+2)
  have ho:q≠2:=by omega
  have hqd:q.Coprime d:=hq'.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  letI : Fact q.Prime := ⟨hq'⟩
  obtain ⟨p,hp,χ,c,U⟩:=A 0 q ho hqd
  letI:=cut_number_field c.cut.cuts
  letI:=quadratic_order (cut_degree c.cut.cuts)
  letI : NeZero (d^2):=⟨by omega⟩
  obtain ⟨hc,X,j,hX⟩:=U
  have hres:=c.cut.clean.residue
  have h₇:p%8=7:=by omega
  have hu:=(cut_arithmetic hp.out h₇ c.cut.cuts).2
  have hS : ∀s∈tame d,s.Prime ∧ ¬s∣2 := divisors_spec (n:=d)
  have hbad : divisors (Geometry.bad α β) ⊆ tame d := by
    change tame (Series.level α β) ⊆ tame d
    exact (P.tame_eq (by omega) hs).le
  exact prime_sheet P.radical P D h₂ hb' F ho (hqd.pow_right 2) c.cut.cuts
    c.above hres c.real hbad hS hu hc X hX

theorem stiff_of_modularity
    (hmod:OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem) :
    ReciprocalSums.CrossX.StiffRule := tiny_gate.mpr fun P=>P.no_jam hmod

end ReciprocalSums.CrossPrime.Triad
end
