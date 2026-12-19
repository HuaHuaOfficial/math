import ReciprocalSums.DescentConditions.CrossDWeaver
import ReciprocalSums.GaloisActions.CrossGInvoice


/- Crossed local descent. Both rows are additive homs on the *lower*
   coefficient lattice. The slowly moving action on the second row is
   inverse; it cannot be treated as another copy of the first one. -/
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
open scoped Classical Topology
local notation "O" => ℤ_[2]
section
variable {K:Type} [Field K] [CharZero K] {α β:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom α β} {x y:V→+Geom α β}

def slip (a:I→V) (b:Γ K→I) (x:V→+Geom α β) (g:Γ K):V→+Geom α β:=
  step α β (a (b g)) g x-x

lemma step_sub (α₀:V) (g:Γ K) (x y:V→+Geom α β):
    step α β α₀ g (x-y)=step α β α₀ g x-step α β α₀ g y:=by
  apply AddMonoidHom.ext
  intro v
  exact map_sub (G5.CTSk.actHom (stable α β) g) _ _

lemma sub_cap (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0):
    ∀v,(2:ℕ)^e • (x-y) v=0:=by
  intro v
  rw [AddMonoidHom.sub_apply,nsmul_sub,hx,hy,sub_self]

lemma slipped (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion H b) (hx:∀v,(2:ℕ)^e • x v=0):
    Thread H a b e (slip a b x):=by
  refine ⟨fun g _=>sub_cap (step_cap hx (a (b g)) g) hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hb.near g,loc_move (x (a (b g)*j)) g] with v hv h
    change G5.CTSk.act (stable α β) v (x (a (b v)*j))-x j=G5.CTSk.act (stable α β) g (x (a (b g)*j))-x j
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
    (X:Γ K→V→+Geom α β) (R:Set (Γ K)):Prop:=
  ∃x:V→+Geom α β,(∀v,(2:ℕ)^e • x v=0) ∧ ∀g∈H,g∈R→X g=slip a b x g

variable [Fintype J] (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)

lemma weave_left (ha:Wave e a) (hy:Thread H a (-b) e Y) (hx:∀v,(2:ℕ)^e • x v=0):
    Split H (2^e) (cup M hα hm hl e a b (slip a b x) Y):=by
  refine ⟨fun g=>line M hα hm hl e x (Y g),fun g=>?_,fun g hg=>
    ⟨line_root M hα hm hl hx (hy.apt g hg),fun f hf=>?_⟩⟩
  · filter_upwards [eventually_all.mpr (fun j:J=>hy.near (M.c j) g)] with u hu
    exact prod_congr rfl fun j _=>congrArg (pairing hα hm hl e (x (M.b j))) (hu j)
  change line M hα hm hl e (step α β (a (b g)) g x-x) (step α β (a (-b g)) g (Y f))=
    line M hα hm hl e x (Y g)*Units.map g.toRingHom.toMonoidHom (line M hα hm hl e x (Y f))/
      line M hα hm hl e x (Y (g*f))
  have hd:=step_cap (hy.apt f hf) (a (-b g)) g
  have he:=line_left M hα hm hl (sub_cap (step_cap hx (a (b g)) g) hx) hx hd
  rw [sub_add_cancel] at he
  rw [←wave_balance M hα hm hl ha hx (hy.apt f hf) (b g) g,hy.law g hg f hf,Pi.neg_apply,
    line_right M hα hm hl hx (hy.apt g hg) hd,he,mul_left_comm,mul_div_cancel_right]

lemma weave_right (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion H b) (hx:Thread H a b e X)
    (hy:∀v,(2:ℕ)^e • y v=0):
    Split H (2^e) (cup M hα hm hl e a b X (slip a (-b) y)):=by
  refine ⟨fun g=>(line M hα hm hl e (X g) (step α β (a (-b g)) g y))⁻¹,
    fun g=>?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · have hn (j:J):∀ᶠ u in 𝓝 g,
        pairing hα hm hl e (X u (M.b j)) (step α β (a (-b u)) u y (M.c j))=
        pairing hα hm hl e (X g (M.b j)) (step α β (a (-b g)) g y (M.c j)):=by
      filter_upwards [hx.near (M.b j) g,hb.near g,
        loc_move (y (a (-b g)*M.c j)) g] with u hu hv hw
      rw [step_at,step_at,hu,hv,hw]
    filter_upwards [eventually_all.mpr hn] with u hu
    exact congrArg Inv.inv (prod_congr rfl fun j _=>hu j)
  · rw [inv_pow,line_root M hα hm hl (hx.apt g hg) (step_cap hy _ _),inv_one]
  change line M hα hm hl e (X g) (step α β (a (-b g)) g (step α β (a (-b f)) f y-y))=
    (line M hα hm hl e (X g) (step α β (a (-b g)) g y))⁻¹*
    Units.map g.toRingHom.toMonoidHom (line M hα hm hl e (X f) (step α β (a (-b f)) f y))⁻¹/
    (line M hα hm hl e (X (g*f)) (step α β (a (-b (g*f))) (g*f) y))⁻¹
  have hyf:=step_cap hy (a (-b f)) f
  have hd:=step_cap hyf (a (-b g)) g
  have hyg:=step_cap hy (a (-b g)) g
  have he:=line_right M hα hm hl (hx.apt g hg) (sub_cap hd hyg) hyg
  rw [sub_add_cancel] at he
  rw [step_sub,map_inv,←wave_balance M hα hm hl ha (hx.apt f hf) hyf (b g) g,
    hx.law g hg f hf,hb.plus g hg f hf,neg_add,step_step ha hy,
    line_left M hα hm hl (hx.apt g hg) (step_cap (hx.apt f hf) (a (b g)) g) hd,he,
    div_inv_eq_mul,mul_assoc (line M hα hm hl e (X g) _),←mul_inv,
    mul_left_comm,inv_mul_cancel,mul_one]

theorem left_total (ha:Wave e a) (hy:Thread H a (-b) e Y) (h:paid H a b e X Set.univ):
    Split H (2^e) (cup M hα hm hl e a b X Y):=by
  obtain ⟨x,hx,he⟩:=h
  obtain ⟨p,hp,hp'⟩:=weave_left M hα hm hl ha hy hx
  refine ⟨p,hp,fun g hg=>⟨(hp' _ hg).1,fun f hf=>?_⟩⟩
  change line M hα hm hl e (X g) (step α β (a (-b g)) g (Y f))=_
  rw [he g hg trivial]
  exact (hp' _ hg).2 f hf

theorem flat_at (a:I→V) (b:Γ K→I) (e:ℕ) (X Y:Γ K→V→+Geom α β) {g:Γ K}
    (hx:X g=0) (hy:Y g=0) (f:Γ K):
    cup M hα hm hl e a b X Y g f=1 ∧ cup M hα hm hl e a b X Y f g=1:=by
  constructor
  · apply prod_eq_one
    intro j _
    rw [hx,AddMonoidHom.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  apply prod_eq_one
  intro j _
  rw [hy,step_at,AddMonoidHom.zero_apply,G5.CTSk.act_zero,pairing,Symbols.at_null]
  rfl

theorem clean (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion H b)
    (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    {R:Set (Γ K)} (hX:paid H a b e X R) (hY:paid H a (-b) e Y R)
    (hfree:∀c:Γ K→Γ K→(Ω K)ˣ,Cycle H (2^e) c→
      (∀g∈H,g∈R→∀f∈H,c g f=1 ∧ c f g=1)→Split H (2^e) c) :
    Split H (2^e) (cup M hα hm hl e a b X Y):=by
  obtain ⟨x,hlx,h₁⟩:=hX
  obtain ⟨y,hly,h₂⟩:=hY
  have hsl:=slipped ha hb hlx
  have hsr:=slipped ha (negative hb) hly
  have hx':=hx.minus hsl
  have hy':=hy.minus hsr
  have hzero:=hfree _ (cycle M hα hm hl ha hb hx' hy') (by
    intro g hg h f _
    exact flat_at M hα hm hl a b e _ _ (g:=g)
      (by rw [Pi.sub_apply,h₁ g hg h,sub_self]) (by rw [Pi.sub_apply,h₂ g hg h,sub_self]) f)
  have hright : Split H (2^e) (cup M hα hm hl e a b (X-slip a b x) Y):=by
    apply ReciprocalSums.DescentCohomology.Braid.combine hzero (weave_right M hα hm hl ha hb hx' hly)
    intro g hg f hf
    have hh:=line_right M hα hm hl (hx'.apt g hg)
      (step_cap (hy'.apt f hf) (a (-b g)) g) (step_cap (hsr.apt f hf) (a (-b g)) g)
    rw [←step_add,Pi.sub_apply,Pi.sub_apply,sub_add_cancel] at hh
    exact hh
  apply ReciprocalSums.DescentCohomology.Braid.combine hright (weave_left M hα hm hl ha hy hlx)
  intro g hg f hf
  have he:=line_left M hα hm hl (hx'.apt g hg) (hsl.apt g hg)
    (step_cap (hy.apt f hf) (a (-b g)) g)
  rw [Pi.sub_apply,sub_add_cancel] at he
  exact he
end

section
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Unramified MulAction
open scoped Pointwise
variable {H:Subgroup (Γ ℚ)} {α β:ℚ} {J V I:Type} [Fintype J] [CommRing V]
    [Algebra O V] [AddCommGroup I] {e:ℕ} {a:I→V}
    {b:Γ ℚ→I} {X Y:Γ ℚ→V→+Geom α β} {p:ℕ} [Fact p.Prime]

def cleared (H:Subgroup (Γ ℚ)) (a:I→V) (b:Γ ℚ→I) (e:ℕ) (X Y:Γ ℚ→V→+Geom α β)
    (p:ℕ) [Fact p.Prime] (d:GI):Prop:=
  let U:=ReciprocalSums.DescentCohomology.Braid.subPlace H p d
  let t:=b ∘ atVertex p d
  let C:=restrictAt (vertex p) d X
  let D:=restrictAt (vertex p) d Y
  (paid U a t e C Set.univ) ∨
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      (∀g:Γ ℚ_[p],atVertex p d g∈stabilizer GI Q) ∧
      paid U a t e C {g|InQ Q (atVertex p d g)} ∧ paid U a (-t) e D {g|InQ Q (atVertex p d g)}

variable (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem cleared.total (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion H b)
    (hx:Thread H a b e X) (hy:Thread H a (-b) e Y)
    (oh:IsOpen (H:Set GI)) (ho:p≠2) (d:GI) (hc:cleared H a b e X Y p d):
    Split (ReciprocalSums.DescentCohomology.Braid.subPlace H p d) (2^e) (localValue (vertex p) d (cup M hα hm hl e a b X Y)):=by
  let U:=ReciprocalSums.DescentCohomology.Braid.subPlace H p d
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p d).continuous
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  rw [cup_at M hα hm hl (vertex p) d (place_ne_zero _ hα) (place_ne_zero _ hm) ((placeMap _).injective.ne hl)]
  rcases hc with h|⟨Q,hq,hp,hs,h₁,h₂⟩
  · exact left_total M _ _ _ ha (hy.at_place (vertex p) d) h
  apply clean M _ _ _ ha (hb.at_place (vertex p) d) (hx.at_place (vertex p) d)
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
    (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) a b e X)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀d:GI,cleared (cutGroup χ) a b e X Y r d):
    Compass.OddZero χ (2^e) (cup M hα hm hl e a b X Y):=by
  intro r hr ho d
  exact cleared.total M hα hm hl ha hb hx hy (Center.cut_open χ) ho d (h r ho d)

end
end ReciprocalSums.CrossPrime.Triad.Weave
end
