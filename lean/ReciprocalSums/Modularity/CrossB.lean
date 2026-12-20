import ReciprocalSums.LocalConditions.Weave
import ReciprocalSums.LocalConditions.Inertia
import ReciprocalSums.PrincipalSeries.Price
import ReciprocalSums.LocalEstimates.Weft


/- Crossed local descent. Both rows are additive homs on the *lower*
   coefficient lattice. The slowly moving action on the second row is
   inverse; it cannot be treated as another copy of the first one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
section
variable {K:Type} [Field K] [CharZero K] {m:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom m} {x y:V→+Geom m}

def slip (a:I→V) (b:Γ K→I) (x:V→+Geom m) (g:Γ K):V→+Geom m:=
  step m (a (b g)) g x-x

lemma step_sub (α:V) (g:Γ K) (x y:V→+Geom m):
    step m α g (x-y)=step m α g x-step m α g y:=by
  apply AddMonoidHom.ext
  intro v
  exact map_sub (actHom m g) _ _

lemma sub_cap (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0):
    ∀v,(2:ℕ)^e • (x-y) v=0:=by
  intro v
  rw [AddMonoidHom.sub_apply,smul_sub,hx,hy,sub_self]

lemma slipped (ha:Wave e a) (hb:Braid.Motion H b) (hx:∀v,(2:ℕ)^e • x v=0):
    Thread H a b e (slip a b x):=by
  refine ⟨fun g _=>sub_cap (step_cap hx (a (b g)) g) hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hb.near g,ReciprocalSums.WeilPairing.Clock.loc_act (x (a (b g)*j)) g] with v hv h
    change act m v (x (a (b v)*j))-x j=act m g (x (a (b g)*j))-x j
    rw [hv,h]
  unfold slip
  rw [hb.plus g hg f hf,step_step ha hx,step_sub]
  abel

lemma Thread.minus (hx:Thread H a b e X) (hy:Thread H a b e Y):Thread H a b e (X-Y):=by
  refine ⟨fun g hg=>sub_cap (hx.apt g hg) (hy.apt g hg),fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hx.near j g,hy.near j g] with v hv hw
    exact congrArg₂ (·-·) hv hw
  simp only [Pi.sub_apply,hx.law g hg f hf,hy.law g hg f hf,step_sub]
  abel

def paid (H:Subgroup (Γ K)) (a:I→V) (b:Γ K→I) (e:ℕ)
    (X:Γ K→V→+Geom m) (R:Set (Γ K)):Prop:=
  ∃x:V→+Geom m,(∀v,(2:ℕ)^e • x v=0) ∧ ∀g∈H,g∈R→X g=slip a b x g

variable [Fintype J] (M:Dial J V) (hm:m≠0) (hl:m≠1)

lemma weave_left (ha:Wave e a) (hy:Thread H a (-b) e Y) (hx:∀v,(2:ℕ)^e • x v=0):
    Split H (2^e) (cup M hm hl e a b (slip a b x) Y):=by
  refine ⟨fun g=>line M hm hl e x (Y g),fun g=>?_,fun g hg=>
    ⟨line_root M hm hl hx (hy.apt g hg),fun f hf=>?_⟩⟩
  · filter_upwards [eventually_all.mpr (fun j:J=>hy.near (M.c j) g)] with u hu
    exact prod_congr rfl fun j _=>congrArg (pairing hm hl e (x (M.b j))) (hu j)
  change line M hm hl e (step m (a (b g)) g x-x) (step m (a (-b g)) g (Y f))=
    line M hm hl e x (Y g)*Units.map g.toRingHom.toMonoidHom (line M hm hl e x (Y f))/
      line M hm hl e x (Y (g*f))
  have hd:=step_cap (hy.apt f hf) (a (-b g)) g
  have he:=line_left M hm hl (sub_cap (step_cap hx (a (b g)) g) hx) hx hd
  rw [sub_add_cancel] at he
  rw [←wave_balance M hm hl ha hx (hy.apt f hf) (b g) g,hy.law g hg f hf,Pi.neg_apply,
    line_right M hm hl hx (hy.apt g hg) hd,he,mul_left_comm,mul_div_cancel_right]

lemma weave_right (ha:Wave e a) (hb:Braid.Motion H b) (hx:Thread H a b e X)
    (hy:∀v,(2:ℕ)^e • y v=0):
    Split H (2^e) (cup M hm hl e a b X (slip a (-b) y)):=by
  refine ⟨fun g=>(line M hm hl e (X g) (step m (a (-b g)) g y))⁻¹,
    fun g=>?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · have hn (j:J):∀ᶠ u in 𝓝 g,
        pairing hm hl e (X u (M.b j)) (step m (a (-b u)) u y (M.c j))=
        pairing hm hl e (X g (M.b j)) (step m (a (-b g)) g y (M.c j)):=by
      filter_upwards [hx.near (M.b j) g,hb.near g,
        ReciprocalSums.WeilPairing.Clock.loc_act (y (a (-b g)*M.c j)) g] with u hu hv hw
      rw [step_at,step_at,hu,hv,hw]
    filter_upwards [eventually_all.mpr hn] with u hu
    exact congrArg Inv.inv (prod_congr rfl fun j _=>hu j)
  · rw [inv_pow,line_root M hm hl (hx.apt g hg) (step_cap hy _ _),inv_one]
  change line M hm hl e (X g) (step m (a (-b g)) g (step m (a (-b f)) f y-y))=
    (line M hm hl e (X g) (step m (a (-b g)) g y))⁻¹*
    Units.map g.toRingHom.toMonoidHom (line M hm hl e (X f) (step m (a (-b f)) f y))⁻¹/
    (line M hm hl e (X (g*f)) (step m (a (-b (g*f))) (g*f) y))⁻¹
  have hyf:=step_cap hy (a (-b f)) f
  have hd:=step_cap hyf (a (-b g)) g
  have hyg:=step_cap hy (a (-b g)) g
  have he:=line_right M hm hl (hx.apt g hg) (sub_cap hd hyg) hyg
  rw [sub_add_cancel] at he
  rw [step_sub,map_inv,←wave_balance M hm hl ha (hx.apt f hf) hyf (b g) g,
    hx.law g hg f hf,hb.plus g hg f hf,neg_add,step_step ha hy,
    line_left M hm hl (hx.apt g hg) (step_cap (hx.apt f hf) (a (b g)) g) hd,he,
    div_inv_eq_mul,mul_assoc (line M hm hl e (X g) _),←mul_inv,
    mul_left_comm,inv_mul_cancel,mul_one]

theorem left_total (ha:Wave e a) (hy:Thread H a (-b) e Y) (h:paid H a b e X Set.univ):
    Split H (2^e) (cup M hm hl e a b X Y):=by
  obtain ⟨x,hx,he⟩:=h
  obtain ⟨p,hp,hp'⟩:=weave_left M hm hl ha hy hx
  refine ⟨p,hp,fun g hg=>⟨(hp' _ hg).1,fun f hf=>?_⟩⟩
  change line M hm hl e (X g) (step m (a (-b g)) g (Y f))=_
  rw [he g hg trivial]
  exact (hp' _ hg).2 f hf

theorem flat_at (a:I→V) (b:Γ K→I) (e:ℕ) (X Y:Γ K→V→+Geom m) {g:Γ K}
    (hx:X g=0) (hy:Y g=0) (f:Γ K):
    cup M hm hl e a b X Y g f=1 ∧ cup M hm hl e a b X Y f g=1:=by
  constructor
  · apply prod_eq_one
    intro j _
    rw [hx,AddMonoidHom.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  apply prod_eq_one
  intro j _
  rw [hy,step_at,AddMonoidHom.zero_apply,act_zero,pairing,Symbols.at_null]
  rfl

theorem clean (ha:Wave e a) (hb:Braid.Motion H b)
    (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    {R:Set (Γ K)} (hX:paid H a b e X R) (hY:paid H a (-b) e Y R)
    (hfree:∀c:Γ K→Γ K→(Ω K)ˣ,Cycle H (2^e) c→
      (∀g∈H,g∈R→∀f∈H,c g f=1 ∧ c f g=1)→Split H (2^e) c) :
    Split H (2^e) (cup M hm hl e a b X Y):=by
  obtain ⟨x,hlx,h₁⟩:=hX
  obtain ⟨y,hly,h₂⟩:=hY
  have hsl:=slipped ha hb hlx
  have hsr:=slipped ha (negative hb) hly
  have hx':=hx.minus hsl
  have hy':=hy.minus hsr
  have hzero:=hfree _ (cycle M hm hl ha hb hx' hy') (by
    intro g hg h f _
    exact flat_at M hm hl a b e _ _ (g:=g)
      (by rw [Pi.sub_apply,h₁ g hg h,sub_self]) (by rw [Pi.sub_apply,h₂ g hg h,sub_self]) f)
  have hright : Split H (2^e) (cup M hm hl e a b (X-slip a b x) Y):=by
    apply Braid.combine hzero (weave_right M hm hl ha hb hx' hly)
    intro g hg f hf
    have hh:=line_right M hm hl (hx'.apt g hg)
      (step_cap (hy'.apt f hf) (a (-b g)) g) (step_cap (hsr.apt f hf) (a (-b g)) g)
    rw [←step_add,Pi.sub_apply,Pi.sub_apply,sub_add_cancel] at hh
    exact hh
  apply Braid.combine hright (weave_left M hm hl ha hy hlx)
  intro g hg f hf
  have he:=line_left M hm hl (hx'.apt g hg) (hsl.apt g hg)
    (step_cap (hy.apt f hf) (a (-b g)) g)
  rw [Pi.sub_apply,sub_add_cancel] at he
  exact he
end

section
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Unramified MulAction
open scoped Pointwise
variable {H:Subgroup (Γ ℚ)} {m:ℚ} {J V I:Type} [Fintype J] [CommRing V]
    [Algebra O V] [AddCommGroup I] {e:ℕ} {a:I→V}
    {b:Γ ℚ→I} {X Y:Γ ℚ→V→+Geom m} {p:ℕ} [Fact p.Prime]

def cleared (H:Subgroup (Γ ℚ)) (a:I→V) (b:Γ ℚ→I) (e:ℕ) (X Y:Γ ℚ→V→+Geom m)
    (p:ℕ) [Fact p.Prime] (d:GI):Prop:=
  let U:=Braid.subPlace H p d
  let t:=b ∘ atVertex p d
  let C:=restrictAt (vertex p) d X
  let D:=restrictAt (vertex p) d Y
  (paid U a t e C Set.univ) ∨
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      (∀g:Γ ℚ_[p],atVertex p d g∈stabilizer GI Q) ∧
      paid U a t e C {g|InQ Q (atVertex p d g)} ∧ paid U a (-t) e D {g|InQ Q (atVertex p d g)}

variable (M:Dial J V) (hm:m≠0) (hl:m≠1)

theorem cleared.total (ha:Wave e a) (hb:Braid.Motion H b)
    (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    (oh:IsOpen (H:Set GI)) (ho:p≠2) (d:GI) (hc:cleared H a b e X Y p d):
    Split (Braid.subPlace H p d) (2^e) (localValue (vertex p) d (cup M hm hl e a b X Y)):=by
  let U:=Braid.subPlace H p d
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p d).continuous
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  rw [cup_at M hm hl (vertex p) d (place_ne_zero _ hm) (place_ne_one _ hl)]
  rcases hc with h|⟨Q,hq,hp,hs,h₁,h₂⟩
  · exact left_total M _ _ ha (hy.at_place (vertex p) d) h
  apply clean M _ _ ha (hb.at_place (vertex p) d) (hx.at_place (vertex p) d)
    (hy.at_place (vertex p) d) h₁ h₂
  intro c hcycle hz
  let ε:U→*GI:=(atVertex p d).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p d).continuous.comp continuous_subtype_val
  let J₀:Set U:={x|InQ Q (ε x)}
  have hr:Rings J₀:=prime_rings (p:=p) ε hε Q (fun g=>hs g.val)
  obtain ⟨d₀,hd,hsum,hne,hd0⟩:=open_angle ho U ou d
  have hi (x:U) (hx:x∈J₀) : AtInertia p (atVertex p d x.val):=⟨Q,hq,hp,hx⟩
  exact free_split ou hr hd hsum hne (fun g hg=>hd0 g (hi g hg)) hcycle
    (fun g hg f=>hz g.val g.property hg f.val f.property)

theorem paid_everywhere {χ:Quad ℚ} (ha:Wave e a)
    (hb:Braid.Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) a b e X)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀d:GI,cleared (cutGroup χ) a b e X Y r d):
    Compass.OddZero χ (2^e) (cup M hm hl e a b X Y):=by
  intro r hr ho d
  exact cleared.total M hm hl ha hb hx hy (Center.cut_open χ) ho d (h r ho d)

end
end ReciprocalSums.DescentCohomology.Weave
end

/- A hom on the lower lattice is recovered from its values on an
integral basis.  One upper *preimage* of a basis element is enough:
no equivariant splitting of a non-reduced coefficient ring is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
section
variable {K:Type} [Field K] [CharZero K] {m:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom m} {x y:V→+Geom m}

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
    (hp:∀v:V,∃u:Geom m,(2:ℕ)^e • u=0 ∧ ∀g∈H,g∈L→X g v=act m g u-u):
    paid H a b e X L:=by
  choose u hu hw using fun j:J=>hp (M.b j)
  let z:V→ₗ[O]Vect m e:=M.b.constr O (fun j=>⟨u j,hu j⟩)
  let t:V→+Geom m:=AddMonoidHom.mk' (fun v=>(z v).val) (by
    intro v w
    rw [map_add]; rfl)
  have ht:∀v,(2:ℕ)^e • t v=0:=fun v=>(z v).property
  have hz (j:J):t (M.b j)=u j:=by
    change (M.b.constr O (fun j=> (⟨u j,hu j⟩:Vect m e)) (M.b j)).val=u j
    rw [Module.Basis.constr_basis]
  refine ⟨t,ht,fun g hg hL=>?_⟩
  unfold slip
  apply basis_unique M (hx.apt g hg) (sub_cap (step_cap ht _ _) ht)
  intro j
  rw [AddMonoidHom.sub_apply,step_at,h0 g hg hL,ha.origin,one_mul,hz,hw j g hg hL]

lemma slip_zero (u:I→Geom m) (g:Γ K) (h:b g=0):
    Braid.slip b u g 0=act m g (u 0)-u 0:=by
  rw [Braid.slip,Pi.sub_apply,Braid.dot,h,zero_add]

lemma total_cost {A:Type} [Fintype A] (f:A→ℕ) (u:A→Geom m)
    (hu:∀j,(2:ℕ)^e • u j=0): (2:ℕ)^e • (∑j,f j • u j)=0:=by
  rw [Finset.smul_sum]
  exact sum_eq_zero fun j _=>by rw [smul_comm,hu,smul_zero]

include M in
lemma combo_paid {R:Type} [CommRing R] [Fintype I]
    (ha:Wave e a) (hy:Thread H a (-b) e Y)
    {L:Set (Γ K)} (h0:∀g∈H,g∈L→b g=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (z:Γ K→I→Geom m) (hz:Braid.paid H b e z L)
    (f:R→I→ℕ) (w:R→+Geom m) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,g∈L→∀t,Y g (T t)=
      (∑j,f t j • z g j) - (act m g (w t)-w t)):
    paid H a (-b) e Y L:=by
  obtain ⟨u,hu,h⟩:=hz
  apply basis_paid M ha hy (L:=L) (fun g hg hL=>by rw [Pi.neg_apply,h0 g hg hL,neg_zero])
  intro v
  obtain ⟨t,rfl⟩:=ht v
  refine ⟨(∑j,f t j • u j)-w t,?_,fun g hg hL=>?_⟩
  · rw [smul_sub,total_cost (f t) u hu,hw,sub_self]
  have hj (j:I) : z g j=actHom m g (u j)-u j:=by
    rw [h g hg hL,Braid.slip,Pi.sub_apply,Braid.dot,h0 g hg hL,add_zero]
    rfl
  rw [hyz g hg hL]
  change _=actHom m g ((∑j,f t j • u j)-w t)-((∑j,f t j • u j)-w t)
  simp only [hj,smul_sub,sum_sub_distrib,map_sub,map_sum,map_nsmul]
  change (∑j,f t j • actHom m g (u j)) - (∑j,f t j • u j) -
    (actHom m g (w t)-w t)=_
  abel
end

section
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Unramified MulAction
open scoped Pointwise
variable {H:Subgroup (Γ ℚ)} {m:ℚ} {J V I:Type} [Fintype J] [CommRing V]
    [Algebra O V] [AddCommGroup I] {e:ℕ} {a:I→V}
    {b:Γ ℚ→I} {X Y:Γ ℚ→V→+Geom m} {p:ℕ} [Fact p.Prime]

theorem right_lift [Fintype I] (M:Dial J V) {R:Type} [CommRing R]
    (ha:Wave e a) (hy:Thread H a (-b) e Y)
    (d:GI) (L:Set (Γ ℚ_[p])) (h0:∀g∈Braid.subPlace H p d,g∈L→b (atVertex p d g)=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (Z:GI→I→Geom m) (hz:Braid.paid (Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Braid.restrictAt (vertex p) d Z) L)
    (f:R→I→ℕ) (w:R→+Geom m) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,b g=0→∀t,Y g (T t)=(∑j,f t j • Z g j) - (act m g (w t)-w t)):
    paid (Braid.subPlace H p d) a (-(b ∘ atVertex p d)) e (restrictAt (vertex p) d Y) L:=by
  let ψ:=twistedPoint (vertex p) d m
  refine combo_paid M ha (hy.at_place (vertex p) d) h0 T ht _ hz f (ψ.comp w) ?_ ?_
  · intro t
    rw [AddMonoidHom.comp_apply,←map_nsmul,hw,map_zero]
  intro g hg hL t
  change twistedPoint (vertex p) d m (Y (atVertex p d g) (T t)) = _
  rw [hyz (atVertex p d g) hg (h0 g hg hL),map_sub,map_sum,map_sub]
  simp only [map_nsmul]
  erw [twisted_action (vertex p) d g]
  rfl

theorem left_collect (M:Dial J V) (ha:Wave e a) (hx:Thread H a b e X)
    (d:GI) (P:Ideal ZI) [P.IsPrime] [CharP (ZI ⧸ P) p]
    (h0:∀g∈Braid.subPlace H p d,InQ P (atVertex p d g)→b (atVertex p d g)=0)
    (Z:GI→I→Geom m)
    (hc:∀c:V,Braid.cleared H b e (fun g j=>X g (c*a j)) Z p d):
    paid (Braid.subPlace H p d) a (b ∘ atVertex p d) e (restrictAt (vertex p) d X)
      {g|InQ P (atVertex p d g)}:=by
  refine basis_paid M ha (hx.at_place (vertex p) d) (L:={g|InQ P (atVertex p d g)}) (fun g hg hL=>h0 g hg hL) ?_
  intro v
  have h:Braid.paid (Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Braid.restrictAt (vertex p) d (fun g j=>X g (v*a j))) {g|InQ P (atVertex p d g)}:=by
    rcases hc v with ⟨u,hu,he⟩|⟨P',hP',hq',hs,⟨u,hu,he⟩,_⟩
    · exact ⟨u,hu,fun g hg _=>he g hg trivial⟩
    exact ⟨u,hu,fun g hg hL=>he g hg (InQ_transfer (p:=p) (hs g) hL)⟩
  obtain ⟨u,hu,he⟩:=h
  refine ⟨u 0,hu 0,fun g hg hL=>?_⟩
  have h':=(congrFun (he g hg hL) 0).trans
    (slip_zero (b:=b ∘ atVertex p d) u g (h0 g hg hL))
  have h'' : twistedPoint (vertex p) d m (X (atVertex p d g) (v*a 0)) =
      twistedPoint (vertex p) d m (X (atVertex p d g) v) := by rw [ha.origin,mul_one]
  exact h''.symm.trans h'

theorem nonmoving [Fintype I] (M:Dial J V) {R:Type} [CommRing R]
    (ha:Wave e a) (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    (d:GI) (P:Ideal ZI) [hP:P.IsPrime] [hp:CharP (ZI ⧸ P) p]
    (hs:∀g:Γ ℚ_[p],atVertex p d g∈stabilizer GI P)
    (h0:∀g∈Braid.subPlace H p d,InQ P (atVertex p d g)→b (atVertex p d g)=0)
    (T:R→+*V) (ht:Function.Surjective T)
    (Z:GI→I→Geom m) (hz:Braid.paid (Braid.subPlace H p d) (b ∘ atVertex p d) e
      (Braid.restrictAt (vertex p) d Z) {g|InQ P (atVertex p d g)})
    (f:R→I→ℕ) (w:R→+Geom m) (hw:∀t,(2:ℕ)^e • w t=0)
    (hyz:∀g∈H,b g=0→∀t,Y g (T t)=(∑j,f t j • Z g j) - (act m g (w t)-w t))
    (hc:∀c:V,Braid.cleared H b e (fun g j=>X g (c*a j)) Z p d):
    cleared H a b e X Y p d:=by
  exact Or.inr ⟨P,hP,hp,hs,left_collect M ha hx d P h0 Z hc,
    right_lift M ha hy d _ h0 T ht Z hz f w hw hyz⟩

end
end ReciprocalSums.DescentCohomology.Weave
end

/- One moving-prime correction works on the entire additive row,
   not just on a single scalar orbit. The arithmetic cost is unchanged.
   The clock construction through hcost is that of Braid.moving_invoice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m:ℚ} {e n k r N C:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {u:Oˣ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem moving_all (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂},
    (∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{X:Tape (m:cutField χ) (Q.raised k)}, Strict (m:cutField χ) s v B F (Q.raised k) e X→
    ∀(Y:GI→Q.space k→+Geom m) (d:GI),
      1≤C→Weave.cleared (cutGroup χ) a b e (Weave.weft A i m ((2:ℕ)^C • X)) Y r d:=by
  obtain ⟨w,hw⟩:=eventually_atTop.1 (Q.beam_price u hn hk e)
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb s v B F ha X hx Y d hc
  obtain ⟨hbeam,hpay⟩:=hw (height r) hh
  have hvtx:=moving_vertex hχ ho hd hg d
  have hlive:Hand (b ∘ atVertex r d):=hb.rotor_at hvtx
  have h₂:r≠2:=fun h=>ho (dvd_of_eq h)
  have hm':(m:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hm
  have hl':(m:ℚ_[r])≠1:=(map_ne_one_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hl
  have h₁ (y:Γ ℚ_[r]) (hy:atVertex r d y∈cutGroup χ):
      ((b ∘ atVertex r d) y).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n (atVertex r d y):=
    roll_first u n _ hy
  have h₀ (y:Γ ℚ_[r]) (z:cutGroup χ) (hy:atVertex r d y=z.val) (h:ψ z=1):
      ((b ∘ atVertex r d) y).2=0:=by
    change (roll θ r ψ u n (atVertex r d y)).2=0
    rw [roll_second u n _ z hy,h]
    rfl
  obtain ⟨bas⟩:=Q.register k
  have hcost:=hpay hm' hl' h₂ (height_congr hr.out) d hθ hg hv ht hs hlive u
    (fun y hy=>Or.inl (h₁ y hy)) h₀ (dock A i r d hx)
    (dock_law A he hx hbeam hvtx hlive ha)
    (dock_near A hx bas)
  obtain ⟨y,hy⟩:=hcost
  let z:Q.space k→+Geom (m:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(y v).val) (by
    intro v w
    rw [map_add]; rfl)
  obtain ⟨l,hlc⟩:=Nat.exists_eq_add_of_le hc
  let z':Q.space k→+Geom (m:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(2:ℕ)^l • z v)
    (fun v w=>by rw [map_add,smul_add])
  refine Or.inl ⟨z',?_,?_⟩
  · intro v
    change (2:ℕ)^e • ((2:ℕ)^l • z v)=0
    rw [smul_comm,show (2:ℕ)^e • z v=0 from (y v).property,smul_zero]
  intro g hg _
  apply AddMonoidHom.ext
  intro v
  let φ : Geom m→+Geom (m:ℚ_[r]) := twistedPoint (vertex r) d m
  have hgy:(2:ℕ) • φ
      (abroad i m (X (A.pull (atVertex r d g)) v)) =
      act (m:ℚ_[r]) g (z (a (b (atVertex r d g))*v))-z v:=by
    have ht':=congrArg (fun f:Tangent (Q.space k) (m:ℚ_[r]) e=>(f v).val) (hy g).symm
    simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,rotary_at] at ht'
    exact ht'
  change φ
      (abroad i m (((2:ℕ)^C • X) (A.pull (atVertex r d g)) v))=
    act (m:ℚ_[r]) g ((2:ℕ)^l • z (a (b (atVertex r d g))*v)) -
      ((2:ℕ)^l • z v)
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,map_nsmul,hlc,add_comm 1 l,
    pow_add,pow_one,mul_smul,hgy,smul_sub]
  exact congrArg (fun t=>t-((2:ℕ)^l • z v))
    (map_nsmul (actHom (m:ℚ_[r]) g) ((2:ℕ)^l) _).symm

end ReciprocalSums.DescentCohomology.Braid
end

/- All fixed inertia payments precede the choice of e and the moving prime.
   Outside the old and moving sets the original Kummer table is quiet. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]


lemma old_gt (hS:∀q∈S,q.Prime ∧ ¬q∣2) (j:S):2<j.val:=
  lt_of_le_of_ne (hS j.val j.property).1.two_le
    (fun h=>(hS j.val j.property).2 (dvd_of_eq h.symm))

def table_floor (χ:Quad ℚ) (sm:Sample K ε m)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2):ℕ:=
  letI : ∀j:S,Fact j.val.Prime:=fun j=>⟨(hS _ j.property).1⟩
  ∑j:S, (vessel_price (χ:=χ) sm (old_gt hS j)).choose

lemma fixed_table {I:Type} [AddCommGroup I] [Finite I] {h C:ℕ}
    (sm:Sample K ε m) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hC:table_floor χ sm hS ≤ C)
    (hi:Nat.card I=2^h) {b:GI→I} (hb:Motion (cutGroup χ) b)
    (hs:q∈S) (z:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
    {j:AA→+*PadicAlgCl q} (H:Branch q z J j)
    (hv:∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g,InQ J (atVertex q z g)→b (atVertex q z g)=0)
    {D:I→Geom m} (hy:Thread (cutGroup χ) b e (shiftedPair m b D)):
    paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • shiftedPair m b D))
      {g | InQ J (atVertex q z g)}:=by
  let j₀:S:=⟨q,hs⟩
  have hj:=vessel_price (χ:=χ) sm (old_gt hS j₀)
  have hle:hj.choose≤C:=by
    apply le_trans _ hC
    letI : ∀i:S,Fact i.val.Prime:=fun i=>⟨(hS _ i.property).1⟩
    exact Finset.single_le_sum (f:=fun i:S=>(vessel_price (χ:=χ) sm (old_gt hS i)).choose)
      (fun _ _=>Nat.zero_le _) (mem_univ j₀)
  have hpay:=hj.choose_spec z J j H hi hb hv hz hy
  obtain ⟨l,hcl⟩:=Nat.exists_eq_add_of_le hle
  rw [hcl,add_comm,pow_add,mul_smul,restrict_times]
  exact hpay.times _

lemma cold_table (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (ho:¬q∣2) (hr:¬q∣r) (z:GI)
    (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q] (u:Oˣ) (n:ℕ)
    (g:Γ ℚ_[q]) (ha:g∈subPlace (cutGroup χ) q z)
    (hg:InQ J (atVertex q z g)):
    roll θ r ψ u n (atVertex q z g)=0:=by
  have hs:atVertex q z g∈cutGroup χ:=ha
  obtain ⟨ht,hv⟩:=old_zero ho hr hθ hψ hg hs
  rw [roll_value u n _ hs]
  change (PadicInt.toZModPow (n+1) (u.val*(θ ⟨_,hs⟩).toAdd),(ψ ⟨_,hs⟩).toAdd)=_
  rw [ht,hv]
  simp

theorem nonmoving_table {C:ℕ} (sm:Sample K ε m)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hC:table_floor χ sm hS≤C)
    (hρ:Function.Surjective ρ) (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (u:Oˣ) {b:GI→Address n (height r)} (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n)
    (ho:q≠2) (hn:¬q∣r) (z:GI) {D:Address n (height r)→Geom m}
    (hy:Thread (cutGroup χ) b e (shiftedPair m b D))
    (hQ:QuietOn χ r S (shiftedPair m b D)):
    ∃J:Ideal ZI,J.IsPrime ∧ CharP (ZI ⧸ J) q ∧
      (∀g:Γ ℚ_[q],atVertex q z g∈stabilizer GI J) ∧
      (∀g∈subPlace (cutGroup χ) q z,InQ J (atVertex q z g)→b (atVertex q z g)=0) ∧
      paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
        (restrictAt (vertex q) z ((2:ℕ)^C • shiftedPair m b D))
        {g|InQ J (atVertex q z g)}:=by
  subst b
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp ho
  obtain ⟨J,hJ,hq,j,H⟩:=branch (r:=q) z
  refine ⟨J,hJ,hq,H.stable,cold_table hθ hψ h2 hn z J u n,?_⟩
  by_cases h:q∈S
  · have hi:Nat.card (Address n (height r))=2^(n+1+height r):=by
      rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,ZMod.card,←pow_add]
    exact fixed_table sm hS hC hi hb h z J H
      (old_vertex (Center.cut_open χ) hθ h z)
      (fun g hg=>old_roll_zero hθ hψ h h2 hn z J g hg u n) hy
  rw [restrict_times]
  exact (paid_none z J (fun g hg=>hy.calm hQ hρ hS ho h hn hg)).times _

end ReciprocalSums.DescentCohomology.Braid
end

/- The lower row and the charged upper Kummer row are tested together
   before any choice of period at the dyadic place. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

open ReciprocalSums.EllipticCurves.Tower.Binary

theorem odd_cross {C:ℕ} {J:Type} [Fintype J] (M:Dial J (Q.space k))
    (sm:Sample K ε m) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m) ⊆ S)
    (hC:table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→ ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a→
    (∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂},
    (∀g∈cutGroup χ,a (b g)=Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{X X':Tape (m:cutField χ) (Q.raised k)},
    Strict (m:cutField χ) s v B F (Q.raised k) e X →
    X=(2:ℕ)^C • X' → Strict (m:cutField χ) s v B F (Q.raised k) e X' →
    ∀{D:Address n (height r)→Geom m},
      Thread (cutGroup χ) b e (shiftedPair m b D)→
    (∀c:Q.space k,∀z:ℕ,∀[Fact z.Prime],z≠2→∀d:GI,cleared (cutGroup χ) b e
        (strand A i m a X c) ((2:ℕ)^C • shiftedPair m b D) z d)→
    ∀{R:Type} [CommRing R] (T:R→+*Q.space k), Function.Surjective T→
    ∀{Y:GI→Q.space k→+Geom m},Weave.Thread (cutGroup χ) a (-b) e Y→
    ∀(f:R→Address n (height r)→ℕ) (W:R→+Geom m), (∀v,(2:ℕ)^e • W v=0) →
    (∀g∈cutGroup χ,b g=0→∀v,Y g (T v)=(∑j,f v j •
        ((2:ℕ)^C • shiftedPair m b D g j)) - (act m g (W v) - W v)) →
    Compass.OddZero χ (2^e) (Weave.cup M hm hl e a b (Weave.weft A i m X) Y):=by
  obtain ⟨w,hw⟩:=moving_all A Q (C:=C) hn hk e he hχ hθ hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb ha hz s v B F hph
    X X' hx hsx hx' D hD hcl R inst T hT Y hy f W hW hform
  have hxw:=Weave.weft_thread A he hx hph
  apply Weave.paid_everywhere M hm hl ha hb hxw hy
  intro q hq hq2 z
  by_cases hqr:q=r
  · subst q
    rw [hsx]
    exact hw hh ho hd hg hv ht hs hb hph hx' Y z hc
  have hnr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hr.out).mp hqr
  have hquiet:=opposite_quiet A sm hB _ hD hz
  obtain ⟨L,hL,hL',hstable,hz',hpay⟩:=
    nonmoving_table sm hS hC hρ hθ hs u hb rfl hq2 hnr z hD hquiet
  exact Weave.nonmoving M ha hxw hy z L hstable hz' T hT _ hpay f W hW hform
    (fun c=>hcl c q hq2 z)

end ReciprocalSums.DescentCohomology.Braid
end
