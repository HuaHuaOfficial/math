import DotsCrossHRead

/-! One unscaled cubic throughout the two-coordinate CM orbit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1040000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (ι Γ Quad)
open G5.AstraFrob (AA GI ZI)
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver.CM.Velu (Tables)
open DotsCurve.Center.Receiver.CM.Return (js raised JOrbit)
open DotsCurve.Center.Receiver.CM.Return.Landing (Model coords coords_map)
open DotsCurve.TameLine (inertiaOver)
open scoped Classical
variable {χ:Quad ℚ} {α β:ℚ} {k:Type} [Field k] {ρ:ZI→+*k}
    {ιc:AA→+*ℂ} {N q:ℕ} {T:Tables ιc N}

def move (α β:ℚ) (g:cutGroup χ) : AddMonoid.End (Geom α β) :=
  G5.CTSk.actHom (stable α β) g.val

def orbitTrace (g:cutGroup χ) (n:ℕ) (P:Geom α β) : Geom α β :=
  ∑ i∈Finset.range n, move α β (g^i) P

def image (M:Model) (α β:ℚ) (T:Tables ιc N) : Geom α β :=
  toPoint (coords M (js T))

def Regular (M:Model) (α β:ℚ) (T:Tables ιc N) : Prop :=
  (leg (ι ℚ α) (ι ℚ β)).Nonsingular (coords M (js T))

theorem transport (M:Model) {U:Tables ιc N} {g:GI}
    (hv:Regular M α β T) (hg:g ∘ js T=js U) :
    G5.CTSk.act (stable α β) g (image M α β T)=image M α β U := by
  have hx := (project_map g.toRingHom (g.commutes α) (g.commutes β) hv).2
  rw [coords_map,show g.toRingHom ∘ js T=js U from hg] at hx
  exact hx.symm

theorem cyclic_sum (M:Model) [Fact q.Prime] (hq:2<q) (hn:¬q∣N)
    {σ:inertiaOver χ ρ} (ho:JOrbit T hq hn σ)
    (hr:∀l,Regular M α β (raised T hq hn l)) (l:Option (ZMod q)) :
    move α β (σ.val^(q+1)) (image M α β (raised T hq hn l))=image M α β (raised T hq hn l) ∧
    orbitTrace σ.val (q+1) (image M α β (raised T hq hn l))=
      ∑ t:Option (ZMod q),image M α β (raised T hq hn t) := by
  obtain ⟨e,_,he,hc⟩ := ho l
  refine ⟨transport M (hr l) hc,?_⟩
  unfold orbitTrace
  rw [←Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_congr rfl (fun i _ => transport M (hr l) (he i))).trans
    (e.sum_comp fun t => image M α β (raised T hq hn t))

#print axioms transport
#print axioms cyclic_sum
end DotsLift.CrossPrime.Triad