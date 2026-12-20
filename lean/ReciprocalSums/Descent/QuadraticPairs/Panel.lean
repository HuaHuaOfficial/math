import ReciprocalSums.Descent.QuadraticPairs.Order
import ReciprocalSums.Descent.QuadraticPairs.Lens

/-! Finite-index ordinary comparison, with both local clock actions left intact.
The labels are assigned to cochains, not cohomology classes. The two
principal-cocycle factors are counted separately and cancelled algebraically. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.Selmer ReciprocalSums.DescentCohomology Filter
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
section Normal
variable {A:Type} [AddCommGroup A] {e:ℕ} {R S:Mode A e}
  {V:Type} [AddCommGroup V]

def pointMap (R:Mode A e):A→+(G→A) := AddMonoidHom.mk' (point R) (by
  intro x y
  funext g
  simp only [point,map_add,Pi.add_apply]
  abel)

def stems (R:Mode A e) (F:V→+(G→A)): AddSubgroup (G→A):=F.range ⊔ (pointMap R).range

lemma stem_mem {x:G→A} {F:V→+(G→A)} :
    x∈stems R F ↔ ∃v p,x=F v+point R p:=by
  rw [stems,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,_,⟨p,rfl⟩,rfl⟩
    exact ⟨v,p,rfl⟩
  rintro ⟨v,p,rfl⟩
  exact ⟨_,⟨v,rfl⟩,_,⟨p,rfl⟩,rfl⟩

lemma stem_le {F:V→+(G→A)} (hf:∀v,One R (F v)) : stems R F≤cycles R:=by
  intro x hx
  obtain ⟨v,p,rfl⟩:=stem_mem.mp hx
  exact (hf v).added (from_point R p)

lemma stem_card [Finite A] {F:V→+(G→A)} [Finite (stems R F)]
    (U:Finset V) (hu:∀v∈U,∀w∈U,Exact R (F (v-w))→v=w) :
    U.card*Nat.card A ≤ Nat.card (stems R F) * Nat.card (fixed R):=by
  let T:=stems R F
  let f:(↥U×A)→T:=fun z=>⟨F z.1.val+point R z.2,stem_mem.mpr ⟨_,_,rfl⟩⟩
  let Z:=Set.range f
  choose q hq using (fun z:Z=>z.property)
  let r:(↥U×A)→(↥U×A):=fun z=>q ⟨f z,z,rfl⟩
  have hr (z:↥U×A) : f (r z)=f z:=hq _
  have hv (z:↥U×A) : z.1=(r z).1:=by
    have he:F z.1.val+pointMap R z.2=F (r z).1.val+pointMap R (r z).2:=
      congrArg Subtype.val (hr z).symm
    refine Subtype.ext (hu _ z.1.property _ (r z).1.property ⟨(r z).2-z.2,fun g=>?_⟩)
    change _=pointMap R ((r z).2-z.2) g
    rw [map_sub,map_sub]
    exact congrFun (sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))) g
  have hp' (z:↥U×A) : z.2-(r z).2∈fixed R:=by
    have he:F z.1.val+pointMap R z.2=F (r z).1.val+pointMap R (r z).2:=
      congrArg Subtype.val (hr z).symm
    rw [hv z] at he
    have eq:pointMap R (z.2-(r z).2)=0:=by rw [map_sub,add_left_cancel he,sub_self]
    intro g
    exact sub_eq_zero.mp (congrFun eq g)
  let l:(↥U×A)→T×fixed R:=fun z=>(f z,⟨z.2-(r z).2,hp' z⟩)
  have hl:Function.Injective l:=by
    intro z w h
    have hf:f z=f w:=congrArg Prod.fst h
    have he:r z=r w:=congrArg q (Subtype.ext hf)
    have hg:z.2-(r z).2=w.2-(r w).2:=congrArg (fun y:T×fixed R=>y.2.val) h
    rw [he] at hg
    exact Prod.ext ((hv z).trans ((congrArg Prod.fst he).trans (hv w).symm)) (sub_left_inj.mp hg)
  have hs:=Nat.card_le_card_of_injective _ hl
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥U),Fintype.card_coe] using hs

lemma labels {ι:Type} (X Y:AddSubgroup A) [Finite Y] (h:X≤Y)
    (z:ι→A) (hz:∀i,z i∈Y) {N:ℕ} (hc:Nat.card Y≤N*Nat.card X) :
    ∃φ:ι→Fin N,∀i j,φ i=φ j→z i-z j∈X:=by
  letI:Finite X:=sub_finite h
  let f:Y→A⧸X:=fun y=>QuotientAddGroup.mk' X y.val
  let L:=Set.range f
  letI:Finite L:=Finite.of_surjective (Set.rangeFactorization f)
    (fun y=>by obtain ⟨z,hz⟩:=y.property;exact ⟨z,Subtype.ext hz⟩)
  choose r hr using (fun l:L=>l.property)
  let p:L×X→Y:=fun t=>⟨(r t.1).val+t.2.val,Y.add_mem (r t.1).property (h t.2.property)⟩
  have hp (t:L×X):f (p t)=t.1.val:=by
    change QuotientAddGroup.mk' X ((r t.1).val+t.2.val)=_
    rw [map_add,show QuotientAddGroup.mk' X t.2.val=0 from
      (QuotientAddGroup.eq_zero_iff _).mpr t.2.property,add_zero]
    exact hr _
  have hi:Function.Injective p:=by
    intro u v he
    have hl:u.1=v.1:=Subtype.ext ((hp u).symm.trans ((congrArg f he).trans (hp v)))
    have he':(r u.1).val+u.2.val=(r v.1).val+v.2.val:=congrArg Subtype.val he
    rw [hl] at he'
    exact Prod.ext hl (Subtype.ext (add_left_cancel he'))
  have hh:Nat.card L≤N:=by
    have hx:0<Nat.card X:=Nat.card_pos
    have hu:=Nat.card_le_card_of_injective _ hi
    rw [Nat.card_prod] at hu
    exact (Nat.mul_le_mul_right_iff hx).mp (hu.trans hc)
  letI:=Fintype.ofFinite L
  let t:ι→L:=fun i=>⟨f ⟨z i,hz i⟩,_,rfl⟩
  have hk:Fintype.card L≤N:=by rwa [Nat.card_eq_fintype_card] at hh
  refine ⟨fun i=>Fin.castLE hk (Fintype.equivFin L (t i)),fun i j he=>?_⟩
  have he':t i=t j:=(Fintype.equivFin L).injective (Fin.ext (congrArg (fun t:Fin N=>t.val) he))
  exact QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Subtype.val he')

namespace Pair
variable [Finite A] (P:Pair R S)
  {F H:V→+(G→A)}

lemma ann_entry {x:G→A} (hx:One R x)
    (ht:∀v,neutral e (P.cup x (H v))) : x∈P.ann (stems S H):=by
  refine ⟨hx,?_⟩
  intro y hy
  obtain ⟨v,p,rfl⟩:=stem_mem.mp hy
  rw [show P.cup x (H v+point S p)=P.cup x (H v)+P.cup x (point S p) from by
    funext g f;simp only [cup,Pi.add_apply,map_add]]
  exact (ht v).add (P.exact_right hx ⟨p,fun _=>rfl⟩)

lemma stem_ann (hf:∀v,One R (F v)) (hh:∀v,One S (H v))
    (ho:∀u v,neutral e (P.cup (F u) (H v))) : stems R F≤P.ann (stems S H):=by
  intro x hx
  obtain ⟨u,p,rfl⟩:=stem_mem.mp hx
  exact (P.ann _).add_mem (P.ann_entry (hf u) (ho u))
    (P.ann_entry (from_point R p) (fun v=>P.exact_left ⟨p,fun _=>rfl⟩ (hh v)))

private lemma ledger (a u v p q x y l N:ℕ) (ha:0<a) (hy:0<y) (hp:0<p) (hq:0<q)
    (hu:u*a≤x*p) (hv:v*a≤y*q) (hl:l*y≤a*(a^2*p)) (ht:a*p^2*q≤N*u*v) : l≤N*x:=by
  apply Nat.le_of_mul_le_mul_right _ (show 0<y*(a^2*p*q) from by positivity)
  calc
    _ = l*y*(a^2*p*q):=by ring
    _ ≤ a*(a^2*p)*(a^2*p*q):=Nat.mul_le_mul_right _ hl
    _ = (a*p^2*q)*(a^2)^2:=by ring
    _ ≤ N*u*v*(a^2)^2:=Nat.mul_le_mul_right _ ht
    _ = N*((u*a)*(v*a))*a^2:=by ring
    _ ≤ N*((x*p)*(y*q))*a^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv))
    _ = _:=by ring

theorem taring {ι:Type} (z:ι→G→A)
    (hf:∀v,One R (F v)) (hh:∀v,One S (H v))
    (ho:∀u v,neutral e (P.cup (F u) (H v)))
    (hz:∀i,One R (z i)) (hs:∀i v,neutral e (P.cup (z i) (H v)))
    (U W:Finset V) (hu:∀v∈U,∀w∈U,Exact R (F (v-w))→v=w)
    (hw:∀v∈W,∀w∈W,Exact S (H (v-w))→v=w)
    {N:ℕ} (hc:Nat.card A*Nat.card (fixed R)^2*Nat.card (fixed S)≤N*U.card*W.card) :
    ∃φ:ι→Fin N,∀i j,φ i=φ j→∃v p,z i-z j=F v+point R p:=by
  letI:Finite (cycles R):=(actual P).2.2.1
  letI:Finite (cycles S):=(actual P.flip).2.2.1
  letI:Finite (stems R F):=sub_finite (stem_le hf)
  letI:Finite (stems S H):=sub_finite (stem_le hh)
  letI:Finite (P.ann (stems S H)):=sub_finite (Y:=cycles R) (fun _ h=>h.1)
  have hm:Nat.card (cycles S)≤(Nat.card A)^2*Nat.card (fixed R):=(actual P.flip).2.2.2
  have he:Nat.card (P.ann (stems S H))≤N*Nat.card (stems R F):=
    ledger _ _ _ _ _ _ _ _ _ Nat.card_pos Nat.card_pos Nat.card_pos Nat.card_pos
      (stem_card U hu) (stem_card W hw)
      ((P.volume _ (stem_le hh)).trans (Nat.mul_le_mul_left _ hm)) hc
  obtain ⟨φ,hφ⟩:=labels _ _ (P.stem_ann hf hh ho) z (fun i=>P.ann_entry (hz i) (hs i)) he
  exact ⟨φ,fun i j h=>stem_mem.mp (hφ i j h)⟩

end Pair
end Normal

lemma credit {u v p q a d c w r e:ℕ}
    (hu:2^((e-c)*d)≤u) (hv:2^((e-w)*r)≤v)
    (hp:p≤4^d) (hq:q≤4^d) (ha:a≤(4^e)^d) :
    a*p^2*q ≤ 2^(e*(d-r)+6*d+c*d+w*r)*u*v:=by
  have h₁:=Nat.mul_le_mul_left e (show d≤d-r+r by omega)
  have h₂:=Nat.mul_le_mul_right d (show e≤c+(e-c) by omega)
  have h₃:=Nat.mul_le_mul_right r (show e≤w+(e-w) by omega)
  rw [mul_add] at h₁
  rw [add_mul] at h₂ h₃
  calc
    _ ≤ (4^e)^d*(4^d)^2*4^d:=Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.pow_le_pow_left hp _)) hq
    _ = 2^(2*e*d+2*d*2+2*d):=by simp only [show (4:ℕ)=2^2 by decide,←pow_mul,pow_add]
    _ ≤ 2^(e*(d-r)+6*d+c*d+w*r)*2^((e-c)*d)*2^((e-w)*r):=by
      rw [←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_assoc 2 e d,show 2*d*2=4*d by ring]
      omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv

namespace Dial
open ReciprocalSums.DescentCohomology.Bank
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V]
  {J I:Type} [Fintype J] [Fintype I] [AddCommGroup I]
  {m:ℚ_[2]} {e:ℕ} {a:I→V} {s t:G→I} (M:Dial J V)

def voice (a:I→V) (D:Board m s e):V→+(G→Tangent V m e):=
  AddMonoidHom.mk' (fun v=>M.source a v D) (fun v w=>M.source_scaled a v w D)

theorem panel (hm:m≠0) (hl:m≠1) (ha:Wave e a)
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {g f:G} (hg:a (s (g*g))= -1) (hf:a (t (f*f))= -1)
    (D:Board m s e) (E:Board m t e)
    {r c w:ℕ} (U W:Finset V)
    (hU:2^((e-c)*Fintype.card J)≤U.card) (hW:2^((e-w)*r)≤W.card)
    (hu:∀v∈U,∀z∈U,Exact (rotor hm hl ha hs) (M.source a (v-z) D)→v=z)
    (hw:∀v∈W,∀z∈W,Exact (rotor hm hl ha ht) (M.source a (v-z) E)→v=z)
    {ι:Type} (x:ι→G→Tangent V m e) (hx:∀i,One (rotor hm hl ha hs) (x i))
    (he:∀i v,neutral e ((M.pair hm hl ha hs ht ho).cup (x i) (M.source a v E))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J-r)+6*Fintype.card J+c*Fintype.card J+w*r)),
      ∀i j,φ i=φ j→∃v p,x i-x j=M.source a v D+point (rotor hm hl ha hs) p:=by
  letI:=finite_tangent M.b hm hl e
  exact (M.pair hm hl ha hs ht ho).taring (F:=M.voice a D) (H:=M.voice a E) x
    (fun v=>M.source_one hm hl ha hs v D) (fun v=>M.source_one hm hl ha ht v E)
    (fun u v=>M.source_neutral hm hl ha hs ht ho u v D E) hx he U W hu hw
    (credit hU hW (fixed_count hm hl ha hs M.b hg)
      (fixed_count hm hl ha ht M.b hf) (order_tangent M.b hm hl e))

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
