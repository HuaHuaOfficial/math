import ReciprocalSums.DescentConditions.CrossDTangent
import ReciprocalSums.ModularForms.CrossHEuler

/-! The local model supplied by a cluster of two roots. No point
trace from the unscaled ratio curve is substituted for the actual one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad.Nodal
open ReciprocalSums.WeilPairing.FixedOdd.Node WeierstrassCurve ReciprocalSums.EulerFactors.EC
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot (unit_of_bar)
open ReciprocalSums.Diophantine.Parity (Sq)
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime]
local notation "F" => ℚ_[p]
local notation "O" => ℤ_[p]

theorem shift_model {A B m a d l:F} (hm:A*m=B)
    (h:Chart m a d l) {r:F} (hr:r≠0) :
    ∃v:VariableChange F,v • E A B=E (r^2*(A*d)) (r^2*(A*d)*l) := by
  subst B
  let v : VariableChange F:=⟨(Units.mk0 _ hr)⁻¹,A*a,0,0⟩
  refine ⟨v,?_⟩
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,v,E,inv_inv,Units.val_mk0] <;> try ring1
  · linear_combination -(r^2*A)*h.sum
  · linear_combination r^4*A^2*h.cross - 2*a*r^4*A^2*h.sum
  · linear_combination r^6*A^3*h.root

theorem trace_formula {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:p≠2) {m:F} (hm:(α:F)*m=(β:F)) (N:Nest m)
    (he:Even ((α:F)*N.scale).valuation) :
    Series.pointTrace (E α β) p=(localSign (-((α:F)*N.scale)):ℤ) := by
  let D:=(α:F)*N.scale
  have hn:D≠0:=mul_ne_zero (Rat.cast_ne_zero.mpr ha) N.chart.scale
  obtain ⟨r,hr,hd⟩:=normalize hn he
  let d:O:=⟨r^2*D,hd.le⟩
  let l:O:=⟨N.gap,N.small.le⟩
  have hz:PadicInt.toZMod d≠0:=(Sq.mod_unit d).mpr hd
  have hg:PadicInt.toZMod l=0:=(Sq.mod_zero l).mpr N.small
  let M : WeierstrassCurve O := ⟨0,-(d+d*l),0,d*(d*l),0⟩
  have hm₀:M.map (algebraMap O F)=E (r^2*D) (r^2*D*N.gap):=by
    have h₁ : algebraMap O F d=r^2*D := rfl
    have h₂ : algebraMap O F l=N.gap := rfl
    ext <;> simp only [M,E,WeierstrassCurve.map,map_mul,map_add,map_zero,map_neg,h₁,h₂]
  have hm₁:M.map PadicInt.toZMod=E (PadicInt.toZMod d) 0:=by
    ext <;> simp [M,E,WeierstrassCurve.map,hg]
  have hc:IsUnit M.c₄:=unit_of_bar (by
    rw [←map_c₄,hm₁]
    exact nodal_c4 ho hz)
  have hc' : (E α β).baseChange F=E (α:F) (β:F):=by
    exact model_map (algebraMap ℚ F) (α:=α) (β:=β)
      (by simpa using (map_ratCast (algebraMap ℚ F) α))
      (by simpa using (map_ratCast (algebraMap ℚ F) β))
  obtain ⟨v,hv⟩:=shift_model hm N.chart hr
  have hi:IsModel ((E α β).baseChange F) M:=
    ⟨⟨v,by rw [hc',hm₀];exact hv⟩,economical_of_semistable _ (Or.inr hc)⟩
  have : (E α β).IsElliptic:=elliptic ha hb hab
  rw [Series.pointTrace,Series.reduced (W:=E α β) hi,hm₁,residue_pair (D:=D) ho hr (d:=d) rfl hz]

theorem local_factor {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:p≠2) {m:F} (hm:(α:F)*m=(β:F)) (N:Nest m)
    (he:Even ((α:F)*N.scale).valuation)
    (hd:p∣Geometry.bad α β) {B:Type} [CommRing B] (w:B) :
    Pulse.localEuler α β p w=(p:B)-((localSign (-((α:F)*N.scale)):ℤ):B)*w := by
  rw [Pulse.localEuler,if_pos hd,Pulse.badEuler,trace_formula ha hb hab ho hm N he,
    if_neg (Units.ne_zero _)]

end ReciprocalSums.CrossPrime.Triad.Nodal
end
