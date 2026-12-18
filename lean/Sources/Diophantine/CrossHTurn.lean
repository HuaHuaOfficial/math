import DotsCrossGQuiet
import DotsLoomBill

/-! Moving a cleared invoice to any conjugate place within a fixed cut class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad.Braid
open AstraSelmer (Γ Quad resGal)
open DotsCurve (Site atSite placeMap)
open DotsCurve.Center (cutGroup)
open AstraRay (InQ)
open DotsCurve.Tower (twistedRes)
open G5.AstraFrob DotsCT.Tame Ideal MulAction DotsWeil
open DotsCT.Braid (Motion vertex_turn vertex_restore prime_turn shift_turn)
open scoped Classical Pointwise
variable {α β:ℚ} {I:Type} [AddCommGroup I] {b:GI→I} {X Y:GI→I→Geom α β}
    {H:Subgroup GI} {p e C:ℕ} [Fact p.Prime] {a z:GI}
private lemma vertex_turn_site (v:Site) (a z:GI) (g:Γ (atSite v)):
    twistedRes v (z*a) g*z=z*twistedRes v a g:=by
  change z*a*resGal (placeMap v) g*(z*a)⁻¹*z=z*(a*resGal (placeMap v) g*a⁻¹)
  group

lemma point_turn (v:Site) (a z:GI) (P:Geom α β):
    Triad.place α β v (z*a) (G5.CTSk.act (stable α β) z P)=Triad.place α β v a P:=by
  let D:=diagram α β
  change D.r v (D.ρ (z*a)⁻¹ (D.ρ z P))=D.r v (D.ρ a⁻¹ P)
  rw [←D.mul,show (z*a)⁻¹*z=a⁻¹ by group]

variable {v:Site}
lemma Thread.turn (hx:Thread H b e X) (hb:Motion H b) (hz:z∈H)
    {g:Γ (atSite v)} (hg:twistedRes v (z*a) g∈H) (j:I):
    restrictAt v (z*a) X g j=
      restrictAt v a X g (j+b z)+Triad.place α β v (z*a) (X z j)-
      G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (Triad.place α β v (z*a) (X z (j+b (twistedRes v a g)))):=by
  obtain ⟨h,he⟩:=shift_turn hb hz hg
  have h₁:=hx.law _ hg _ hz j
  rw [vertex_turn_site,hx.law _ hz _ h,he] at h₁
  have h₂:=congrArg (Triad.place α β v (z*a)) h₁
  have h₃ (P:Geom α β):Triad.place α β v (z*a) (G5.CTSk.act (stable α β) (twistedRes v (z*a) g) P)=
      G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (Triad.place α β v (z*a) P):=
    Triad.place_act v (z*a) g P
  rw [map_add,map_add,point_turn,h₃] at h₂
  apply (eq_sub_iff_add_eq).2
  exact (add_comm _ _).trans h₂.symm

theorem paid.turn (hx:Thread H b e X) (hb:Motion H b) (hz:z∈H)
    {R R':Set (Γ (atSite v))} (hr:R' ⊆ R)
    (h:paid (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a) e (restrictAt v a X) R):
    paid (H.comap (twistedRes v (z*a)).toMonoidHom) (b ∘ twistedRes v (z*a)) e
      (restrictAt v (z*a) X) R':=by
  obtain ⟨x,hl,hx'⟩:=h
  refine ⟨fun j=>x (j+b z)-Triad.place α β v (z*a) (X z j),fun j=>?_,?_⟩
  · rw [smul_sub,hl _,←map_nsmul,hx.apt _ hz _,map_zero,sub_zero]
  intro g hg hg'
  have ht:twistedRes v (z*a) g∈H:=hg
  obtain ⟨h₀,he⟩:=shift_turn hb hz ht
  have h₁:=hx' g h₀ (hr hg')
  funext j
  rw [Thread.turn hx hb hz ht,h₁]
  change (G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (x (j+b z+b (twistedRes v a g)))-x (j+b z))+
      Triad.place α β v (z*a) (X z j)-
      G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (Triad.place α β v (z*a) (X z (j+b (twistedRes v a g))))=
    G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (x (j+b (twistedRes v (z*a) g)+b z)-
      Triad.place α β v (z*a) (X z (j+b (twistedRes v (z*a) g))))-
        (x (j+b z)-Triad.place α β v (z*a) (X z j))
  rw [he,add_right_comm j (b z),show ∀P Q:Geom (placeMap v α) (placeMap v β),
    G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g (P-Q)=G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g P-G5.CTSk.act (stable (placeMap v α) (placeMap v β)) g Q from fun P Q=>map_sub (G5.CTSk.actHom (stable (placeMap v α) (placeMap v β)) g) P Q]
  abel

theorem cleared.turn (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (hz:z∈H) (h:cleared H b e X Y p a):cleared H b e X Y p (z*a):=by
  rcases h with h|⟨Q,hQ,hc,hs,h₁,h₂⟩
  · exact Or.inl (paid.turn (v:=vertex p) (a:=a) hx hb hz (Set.Subset.refl _) h)
  have hi:{g:Γ ℚ_[p]|InQ (z • Q) (atVertex p (z*a) g)} ⊆
      {g:Γ ℚ_[p]|InQ Q (atVertex p a g)}:=by
    intro g hg
    have hg':InQ (z • Q) (atVertex p (z*a) g):=hg
    have hr:=hg'.conj z⁻¹
    rw [inv_smul_smul,inv_inv,vertex_restore] at hr
    exact hr
  refine Or.inr ⟨z • Q,inferInstance,prime_turn Q z,?_,paid.turn (v:=vertex p) (a:=a) hx hb hz hi h₁,
    paid.turn (v:=vertex p) (a:=a) hy hb hz hi h₂⟩
  intro g
  change atVertex p (z*a) g • (z • Q)=z • Q
  rw [←mul_smul,vertex_turn,mul_smul,show atVertex p a g • Q=Q from hs g]

theorem Invoice.turn {χ:Quad ℚ} (hb:Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hz:χ z=χ a) (h:Invoice (cutGroup χ) b e C X Y p a):
    Invoice (cutGroup χ) b e C X Y p z:=by
  have hh:z*a⁻¹∈cutGroup χ:=by change χ (z*a⁻¹)=1;rw [map_mul,map_inv,hz,mul_inv_cancel]
  obtain ⟨l,k,hcost,h'⟩:=h
  refine ⟨l,k,hcost,?_⟩
  simpa only [inv_mul_cancel_right] using
    h'.turn hb (hx.times _) (hy.times _) hh

theorem Invoice.pair {χ:Quad ℚ} (hb:Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hneg:χ a≠1)
    (h:Invoice (cutGroup χ) b e C X Y p 1)
    (h':Invoice (cutGroup χ) b e C X Y p a) (z:GI):
    Invoice (cutGroup χ) b e C X Y p z:=by
  rcases Int.units_eq_one_or (χ z) with hz|hz
  · exact h.turn hb hx hy (hz.trans (map_one χ).symm)
  exact h'.turn hb hx hy (hz.trans ((Int.units_eq_one_or (χ a)).resolve_left hneg).symm)
end DotsLift.CrossPrime.Triad.Braid
#print axioms DotsLift.CrossPrime.Triad.Braid.point_turn
#print axioms DotsLift.CrossPrime.Triad.Braid.Thread.turn
#print axioms DotsLift.CrossPrime.Triad.Braid.paid.turn
#print axioms DotsLift.CrossPrime.Triad.Braid.cleared.turn
#print axioms DotsLift.CrossPrime.Triad.Braid.Invoice.turn
#print axioms DotsLift.CrossPrime.Triad.Braid.Invoice.pair
end
