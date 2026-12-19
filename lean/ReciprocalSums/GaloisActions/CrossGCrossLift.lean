import ReciprocalSums.GaloisActions.CrossGCrossCore
import ReciprocalSums.LocalConditions.Inertia
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ Ω ι Quad)
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open OddBound (Vect)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
section
variable {K:Type} [Field K] [CharZero K] {α β:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom α β} {x y:V→+Geom α β}

variable [Fintype J] (M:Dial J V)

lemma basis_unique (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0)
    (he:∀j,x (M.b j)=y (M.b j)):x=y:=by
  apply AddMonoidHom.ext
  intro v
  rw [←M.b.sum_repr v,map_sum,map_sum]
  exact sum_congr rfl fun j _=>by rw [scalar hx,scalar hy,he]

include M in
lemma basis_paid (ha:Wave e a) (hx:Thread H a b e X)
    {L:Set (Γ K)} (h0:∀g∈H,g∈L→b g=0)
    (hp:∀v:V,∃u:Geom α β,(2:ℕ)^e • u=0 ∧ ∀g∈H,g∈L→X g v=G5.CTSk.act (stable α β) g u-u):
    paid H a b e X L:=by
  choose u hu hw using fun j:J=>hp (M.b j)
  let z:V→ₗ[O]Vect α β e:=M.b.constr O (fun j=>⟨u j,hu j⟩)
  let t:V→+Geom α β:=AddMonoidHom.mk' (fun v=>(z v).val) (by
    intro v w
    rw [map_add]; rfl)
  have ht:∀v,(2:ℕ)^e • t v=0:=fun v=>(z v).property
  have hz (j:J):t (M.b j)=u j:=by
    change (M.b.constr O (fun j=> (⟨u j,hu j⟩:Vect α β e)) (M.b j)).val=u j
    rw [Module.Basis.constr_basis]
  refine ⟨t,ht,fun g hg hL=>?_⟩
  unfold slip
  apply basis_unique M (hx.apt g hg) (sub_cap (step_cap ht _ _) ht)
  intro j
  rw [AddMonoidHom.sub_apply,step_at,h0 g hg hL,ha.origin,one_mul,hz,hw j g hg hL]

lemma slip_zero (u:I→Geom α β) (g:Γ K) (h:b g=0):
    Braid.slip b u g 0=G5.CTSk.act (stable α β) g (u 0)-u 0:=by
  rw [Braid.slip,Pi.sub_apply,Braid.dot,h,zero_add]

lemma total_cost {A:Type} [Fintype A] (f:A→ℕ) (u:A→Geom α β)
    (hu:∀j,(2:ℕ)^e • u j=0): (2:ℕ)^e • (∑j,f j • u j)=0:=by
  rw [Braid.nat_sum]
  exact sum_eq_zero fun j _=>by rw [Braid.nat_comm,hu,Braid.nat_zero]

include M in
lemma combo_paid {R:Type} [CommRing R] [Fintype I]
    (ha:Wave e a) (hy:Thread H a (-b) e Y)
    {L:Set (Γ K)} (h0:∀g∈H,g∈L→b g=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (z:Γ K→I→Geom α β) (hz:Braid.paid H b e z L)
    (f:R→I→ℕ) (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,g∈L→∀t,Y g (T t)=
      (∑j,f t j • z g j) - (G5.CTSk.act (stable α β) g (w t)-w t)):
    paid H a (-b) e Y L:=by
  obtain ⟨u,hu,h⟩:=hz
  apply basis_paid M ha hy (L:=L) (fun g hg hL=>by rw [Pi.neg_apply,h0 g hg hL,neg_zero])
  intro v
  obtain ⟨t,rfl⟩:=ht v
  refine ⟨(∑j,f t j • u j)-w t,?_,fun g hg hL=>?_⟩
  · rw [nsmul_sub,total_cost (f t) u hu,hw,sub_self]
  have hj (j:I) : z g j=G5.CTSk.actHom (stable α β) g (u j)-u j:=by
    rw [h g hg hL,Braid.slip,Pi.sub_apply,Braid.dot,h0 g hg hL,add_zero]
    rfl
  rw [hyz g hg hL]
  change _=G5.CTSk.actHom (stable α β) g ((∑j,f t j • u j)-w t)-((∑j,f t j • u j)-w t)
  simp only [hj,nsmul_sub,sum_sub_distrib,map_sub,map_sum,map_nsmul]
  change (∑j,f t j • G5.CTSk.actHom (stable α β) g (u j)) - (∑j,f t j • u j) -
    (G5.CTSk.actHom (stable α β) g (w t)-w t)=_
  abel
end

section
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Unramified MulAction
open scoped Pointwise
variable {H:Subgroup (Γ ℚ)} {α β:ℚ} {J V I:Type} [Fintype J] [CommRing V]
    [Algebra O V] [AddCommGroup I] {e:ℕ} {a:I→V}
    {b:Γ ℚ→I} {X Y:Γ ℚ→V→+Geom α β} {p:ℕ} [Fact p.Prime]

theorem right_lift [Fintype I] (M:Dial J V) {R:Type} [CommRing R]
    (ha:Wave e a) (hy:Thread H a (-b) e Y)
    (d:GI) (L:Set (Γ ℚ_[p])) (h0:∀g∈ReciprocalSums.DescentCohomology.Braid.subPlace H p d,g∈L→b (atVertex p d g)=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (Z:GI→I→Geom α β) (hz:Braid.paid (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Triad.restrictAt (vertex p) d Z) L)
    (f:R→I→ℕ) (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,b g=0→∀t,Y g (T t)=(∑j,f t j • Z g j) - (G5.CTSk.act (stable α β) g (w t)-w t)):
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) a (-(b ∘ atVertex p d)) e (restrictAt (vertex p) d Y) L:=by
  let ψ:=Triad.place α β (vertex p) d
  refine combo_paid M ha (hy.at_place (vertex p) d) h0 T ht _ hz f (ψ.comp w) ?_ ?_
  · intro t
    rw [AddMonoidHom.comp_apply,←map_nsmul,hw,map_zero]
  intro g hg hL t
  change Triad.place α β (vertex p) d (Y (atVertex p d g) (T t)) = _
  rw [hyz (atVertex p d g) hg (h0 g hg hL),map_sub,map_sum,map_sub]
  simp only [map_nsmul]
  erw [Triad.place_act (vertex p) d g]
  rfl

theorem left_collect (M:Dial J V) (ha:Wave e a) (hx:Thread H a b e X)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) p]
    (h0:∀g∈ReciprocalSums.DescentCohomology.Braid.subPlace H p d,InQ P (atVertex p d g)→b (atVertex p d g)=0)
    (Z:GI→I→Geom α β)
    (hc:∀c:V,Braid.cleared H b e (fun g j=>X g (c*a j)) Z p d):
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) a (b ∘ atVertex p d) e (restrictAt (vertex p) d X)
      {g|InQ P (atVertex p d g)}:=by
  refine basis_paid M ha (hx.at_place (vertex p) d) (L:={g|InQ P (atVertex p d g)}) (fun g hg hL=>h0 g hg hL) ?_
  intro v
  have h:Braid.paid (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Triad.restrictAt (vertex p) d (fun g j=>X g (v*a j))) {g|InQ P (atVertex p d g)}:=by
    rcases hc v with ⟨u,hu,he⟩|⟨P',hP',hq',hs,⟨u,hu,he⟩,_⟩
    · exact ⟨u,hu,fun g hg _=>he g hg trivial⟩
    exact ⟨u,hu,fun g hg hL=>he g hg (ReciprocalSums.DescentCohomology.Weave.InQ_transfer (p:=p) (hs g) hL)⟩
  obtain ⟨u,hu,he⟩:=h
  refine ⟨u 0,hu 0,fun g hg hL=>?_⟩
  have h':=(congrFun (he g hg hL) 0).trans
    (slip_zero (b:=b ∘ atVertex p d) u g (h0 g hg hL))
  have h'' : Triad.place α β (vertex p) d (X (atVertex p d g) (v*a 0)) =
      Triad.place α β (vertex p) d (X (atVertex p d g) v) := by rw [ha.origin,mul_one]
  exact h''.symm.trans h'

theorem nonmoving [Fintype I] (M:Dial J V) {R:Type} [CommRing R]
    (ha:Wave e a) (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    (d:GI) (P:Ideal ZI) [hP:P.IsPrime] [hp:CharP (ZI ⧸ P) p]
    (hs:∀g:Γ ℚ_[p],atVertex p d g∈stabilizer GI P)
    (h0:∀g∈ReciprocalSums.DescentCohomology.Braid.subPlace H p d,InQ P (atVertex p d g)→b (atVertex p d g)=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (Z:GI→I→Geom α β) (hz:Braid.paid (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Triad.restrictAt (vertex p) d Z) {g|InQ P (atVertex p d g)})
    (f:R→I→ℕ) (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,b g=0→∀t,Y g (T t)=(∑j,f t j • Z g j) - (G5.CTSk.act (stable α β) g (w t)-w t))
    (hc:∀c:V,Braid.cleared H b e (fun g j=>X g (c*a j)) Z p d):
    cleared H a b e X Y p d:=by
  exact Or.inr ⟨P,hP,hp,hs,left_collect M ha hx d P h0 Z hc,
    right_lift M ha hy d _ h0 T ht Z hz f w hw hyz⟩

end
end ReciprocalSums.CrossPrime.Triad.Weave
end
