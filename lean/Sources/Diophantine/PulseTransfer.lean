import DotsCTRelative

/-! CP1425–1448. Relative continuous cochains for an arbitrary group, with
specified trivial inertia and one strict decomposition subgroup. The latter
slot is normalized by zero on that subgroup. No finiteness of the group,
Euler-characteristic equality or splitting of the coefficient module is used. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DotsCT.Block
open DotsCurve.Tower Filter
open scoped Classical Topology

structure Window (Γ : Type) [Group Γ] where
  outside : Set Γ
  strict : Subgroup Γ

variable {Γ X Y Z : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {D : Window Γ}

abbrev Action (Γ : Type) (X : Type) [Group Γ] [AddCommGroup X] :=
  Γ →* Module.End ℤ X

structure Admits (D:Window Γ) (A:Action Γ X) : Prop where
  fixed : ∀ g∈D.outside, A g=1
  near : ∀ x, Loc (fun g=>A g x)

structure One (D:Window Γ) (f:Γ→X) : Prop where
  near : Loc f
  strict : ∀ g∈D.strict, f g=0
  coset : ∀ g∈D.outside, ∀ h, f (g*h)=f h ∧ f (h*g)=f h

omit [IsTopologicalGroup Γ] in
theorem One.zero (D:Window Γ) : One D (0:Γ→X) :=
  ⟨fun _=>Eventually.of_forall (fun _=>rfl),fun _ _=>rfl,fun _ _ _=>⟨rfl,rfl⟩⟩

omit [IsTopologicalGroup Γ] in
theorem One.add {f g:Γ→X} (hf:One D f) (hg:One D g) : One D (f+g) := by
  refine ⟨fun s=>?_,fun s hs=>?_,fun s hs t=>?_⟩
  · filter_upwards [hf.near s,hg.near s] with t ht hu
    exact congrArg₂ (·+·) ht hu
  · rw [Pi.add_apply,hf.strict _ hs,hg.strict _ hs,add_zero]
  simp only [Pi.add_apply,(hf.coset _ hs t).1,(hg.coset _ hs t).1,
    (hf.coset _ hs t).2,(hg.coset _ hs t).2,and_self]

omit [IsTopologicalGroup Γ] in
theorem One.sub {f g:Γ→X} (hf:One D f) (hg:One D g) : One D (f-g) := by
  refine ⟨fun s=>?_,fun s hs=>?_,fun s hs t=>?_⟩
  · filter_upwards [hf.near s,hg.near s] with t ht hu
    exact congrArg₂ (·-·) ht hu
  · rw [Pi.sub_apply,hf.strict _ hs,hg.strict _ hs,sub_self]
  simp only [Pi.sub_apply,(hf.coset _ hs t).1,(hg.coset _ hs t).1,
    (hf.coset _ hs t).2,(hg.coset _ hs t).2,and_self]

omit [IsTopologicalGroup Γ] in
theorem One.post {f:Γ→X} (hf:One D f) (u:X→Y) (h:u 0=0) :
    One D (fun s=>u (f s)) := by
  refine ⟨fun s=>?_,fun s hs=>?_,fun s hs t=>?_⟩
  · filter_upwards [hf.near s] with t ht
    exact congrArg u ht
  · rw [hf.strict _ hs,h]
  exact ⟨congrArg u (hf.coset _ hs t).1,congrArg u (hf.coset _ hs t).2⟩

omit [IsTopologicalGroup Γ] in
theorem One.vanish {f:Γ→X} (hf:One D f) {s:Γ} (h:s∈D.outside) : f s=0 :=
  (show f s=f 1 by simpa only [mul_one] using (hf.coset s h 1).1).trans
    (hf.strict 1 D.strict.one_mem)

def delta (A:Action Γ X) : (Γ→X) →+ (Γ→Γ→X) where
  toFun f s t:=f s+A s (f t)-f (s*t)
  map_zero' := by funext s t; simp
  map_add' f g := by funext s t; simp only [Pi.add_apply,map_add]; abel

omit [IsTopologicalGroup Γ] in
theorem delta_apply (A:Action Γ X) (f:Γ→X) (s t:Γ) :
    delta A f s t=f s+A s (f t)-f (s*t) := rfl

structure Two (D:Window Γ) (A:Action Γ X) (c:Γ→Γ→X) : Prop where
  near : Loc (fun p:Γ×Γ=>c p.1 p.2)
  strict : ∀ g∈D.strict,∀h∈D.strict,c g h=0
  inert : ∀ g∈D.outside,∀h,c g h=0 ∧ c h g=0
  eqn : ∀ s t u,c s t + c (s*t) u=A s (c t u)+c s (t*u)

variable {A:Action Γ X} {B:Action Γ Y} {C:Action Γ Z}

omit [IsTopologicalGroup Γ] in
theorem Two.sub {c d:Γ→Γ→X} (hc:Two D A c) (hd:Two D A d) :
    Two D A (c-d) := by
  refine ⟨fun p=>?_,fun s hs t ht=>?_,fun s hs t=>?_,fun s t u=>?_⟩
  · filter_upwards [hc.near p,hd.near p] with q hq hq'
    exact congrArg₂ (·-·) hq hq'
  · simp only [Pi.sub_apply,hc.strict _ hs _ ht,hd.strict _ hs _ ht,sub_self]
  · simp only [Pi.sub_apply,(hc.inert _ hs t).1,(hc.inert _ hs t).2,
      (hd.inert _ hs t).1,(hd.inert _ hs t).2,sub_self,and_self]
  simp only [Pi.sub_apply,map_sub,sub_add_sub_comm (c s t),hc.eqn s t u,hd.eqn s t u]
  abel

theorem One.delta_two (hA:Admits D A) {f:Γ→X} (hf:One D f) :
    Two D A (delta A f) := by
  refine ⟨fun p=>?_,fun s hs t ht=>?_,fun s hs t=>?_,fun s t u=>?_⟩
  · filter_upwards [hf.near.pre continuous_fst p,hf.near.pre continuous_snd p,
      hf.near.pre (continuous_fst.mul continuous_snd) p,
      (hA.near (f p.2)).pre continuous_fst p] with q h1 h2 h3 h4
    change f q.1=f p.1 at h1
    change f q.2=f p.2 at h2
    change f (q.1*q.2)=f (p.1*p.2) at h3
    change A q.1 (f p.2)=A p.1 (f p.2) at h4
    rw [delta_apply,delta_apply,h1,h2,h3,h4]
  · rw [delta_apply,hf.strict _ hs,hf.strict _ ht,hf.strict _ (D.strict.mul_mem hs ht),
      map_zero,zero_add,sub_self]
  · rw [delta_apply,delta_apply,hf.vanish hs,(hf.coset _ hs _).1,(hf.coset _ hs _).2,
      hA.fixed _ hs,map_zero,zero_add,add_zero]
    exact ⟨sub_self _,sub_self _⟩
  simp only [delta_apply,map_mul,mul_apply_eq_comp,map_add,map_sub,mul_assoc]
  abel

abbrev First (D:Window Γ) (A:Action Γ X) := {f:Γ→X // One D f ∧ delta A f=0}
abbrev Second (D:Window Γ) (A:Action Γ X) := {c:Γ→Γ→X // Two D A c}

def Trivial (D:Window Γ) (A:Action Γ X) (c:Γ→Γ→X) : Prop :=
  ∃f:Γ→X,One D f ∧ delta A f=c

theorem trivial_sub {c d:Γ→Γ→X} (hc:Trivial D A c) (hd:Trivial D A d) :
    Trivial D A (c-d) := by
  obtain ⟨f,hf,rfl⟩:=hc
  obtain ⟨g,hg,rfl⟩:=hd
  exact ⟨f-g,hf.sub hg,map_sub ..⟩

def key (c:Second D A) : Set (Γ→Γ→X) := {d | Trivial D A (c.val-d)}

theorem key_eq {c d:Second D A} :
    key c=key d ↔ Trivial D A (c.val-d.val) := by
  constructor
  · intro h
    change d.val∈key c
    rw [h]
    exact ⟨0,One.zero D,by rw [map_zero,sub_self]⟩
  intro h
  apply Set.ext
  intro x
  constructor
  · intro t
    have hh:=trivial_sub (show Trivial D A (c.val-x) from t) h
    rwa [show c.val-x-(c.val-d.val)=d.val-x by abel] at hh
  intro t
  obtain ⟨f,hf,he⟩:=h
  obtain ⟨g,hg,hg'⟩:=t
  exact ⟨f+g,hf.add hg,by rw [map_add,he,hg'];abel⟩

abbrev Classes (D:Window Γ) (A:Action Γ X) := Set.range (key (D:=D) (A:=A))

structure Euler (D:Window Γ) (A:Action Γ X) : Prop where
  finite : Finite (First D A)
  label : Nonempty (Classes D A ↪ First D A)

def label (c:Second D A) : Classes D A := ⟨key c,c, rfl⟩

theorem label_eq {c d:Second D A} :
    label c=label d ↔ Trivial D A (c.val-d.val) :=
  Subtype.ext_iff.trans key_eq

instance first_inhabited : Inhabited (First D A) :=
  ⟨⟨0,One.zero D,map_zero _⟩⟩

#print axioms One.delta_two
#print axioms key_eq
end DotsCT.Block
end

/-! CP1449–1470. Comparison of continuous relative cochains for a genuine
short exact sequence. The chosen sections only preserve zero, and are
not required to respect the group action or addition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Block
open DotsCurve.Tower Filter
open scoped Classical Topology
variable {Γ X Y Z : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {D : Window Γ} {A:Action Γ X} {B:Action Γ Y} {C:Action Γ Z}

structure Short {Γ : Type} [Group Γ] (A:Action Γ X) (B:Action Γ Y) (C:Action Γ Z) where
  i : X→+Y
  p : Y→+Z
  inj : Function.Injective i
  sur : Function.Surjective p
  ker : ∀ y, p y=0 ↔ ∃x,i x=y
  left : ∀s x,i (A s x)=B s (i x)
  right : ∀s y,p (B s y)=C s (p y)

def row (i:X→+Y) : (Γ→X)→+(Γ→Y) where
  toFun f s := i (f s)
  map_zero' := funext fun _=>map_zero _
  map_add' _ _ := funext fun _=>map_add _ _ _

def box (i:X→+Y) : (Γ→Γ→X)→+(Γ→Γ→Y) where
  toFun c s t := i (c s t)
  map_zero' := funext fun _=>funext fun _=>map_zero _
  map_add' _ _ := funext fun _=>funext fun _=>map_add _ _ _

theorem One.row {f:Γ→X} (hf:One D f) (i:X→+Y) :
    One D (Block.row i f) := hf.post i (map_zero _)

omit [IsTopologicalGroup Γ] in
theorem Two.box {c:Γ→Γ→X} (hc:Two D A c) (p:X→+Y) (h:∀s x,p (A s x)=B s (p x)) :
    Two D B (Block.box p c) := by
  refine ⟨fun v=>?_,fun s hs t ht=>?_,fun s hs t=>?_,fun s t u=>?_⟩
  · filter_upwards [hc.near v] with z hz
    exact congrArg p hz
  · exact (congrArg p (hc.strict _ hs _ ht)).trans (map_zero _)
  · exact ⟨(congrArg p (hc.inert _ hs _).1).trans (map_zero _),
      (congrArg p (hc.inert _ hs _).2).trans (map_zero _)⟩
  change p (c s t)+p (c (s*t) u)=B s (p (c t u))+p (c s (t*u))
  rw [←map_add,hc.eqn,map_add,h]

omit [IsTopologicalGroup Γ] in
theorem natural (i:X→+Y) (h:∀s x,i (A s x)=B s (i x)) (f:Γ→X) :
    box i (delta A f)=delta B (row i f) := by
  funext s t
  change i (f s+A s (f t)-f (s*t))=i (f s)+B s (i (f t))-i (f (s*t))
  rw [map_sub,map_add,h]

namespace Short
variable (E:Short A B C)

omit [IsTopologicalGroup Γ] in
theorem row_inj : Function.Injective (row (Γ:=Γ) E.i) :=
  fun _ _ h=>funext fun s=>E.inj (congrFun h s)

omit [IsTopologicalGroup Γ] in
theorem box_inj : Function.Injective (box (Γ:=Γ) E.i) :=
  fun _ _ h=>funext fun s=>funext fun t=>E.inj (congrFun (congrFun h s) t)

omit [IsTopologicalGroup Γ] in
theorem annihilate (x:X) : E.p (E.i x)=0 := (E.ker _).mpr ⟨x,rfl⟩

theorem row_zero (f:Γ→X) : row E.p (row E.i f)=0 :=
  funext fun _=>E.annihilate _

theorem box_zero (c:Γ→Γ→X) : box E.p (box E.i c)=0 :=
  funext fun _=>funext fun _=>E.annihilate _

def pick (z:Z) : Y := if z=0 then 0 else (E.sur z).choose

omit [IsTopologicalGroup Γ] in
theorem pick_zero : E.pick 0=0 := ite_eq_left rfl

omit [IsTopologicalGroup Γ] in
theorem pick_spec (z:Z) : E.p (E.pick z)=z := by
  unfold pick
  split
  next h=>exact (map_zero _).trans h.symm
  exact (E.sur _).choose_spec

def lift (f:Γ→Z) : Γ→Y := fun s=>E.pick (f s)

theorem lift_one {f:Γ→Z} (hf:One D f) : One D (E.lift f) :=
  hf.post E.pick E.pick_zero

theorem lift_spec (f:Γ→Z) : row E.p (E.lift f)=f :=
  funext fun s=>E.pick_spec (f s)

theorem pre_one {f:Γ→X} (h:One D (row E.i f)) : One D f := by
  have he:Function.LeftInverse (Function.invFun E.i) E.i :=
    Function.leftInverse_invFun E.inj
  have hz:Function.invFun E.i 0=0:=by simpa only [map_zero] using he 0
  have hx:=h.post (Function.invFun E.i) hz
  rwa [show (fun s=>Function.invFun E.i (row E.i f s))=f from funext fun s=>he (f s)] at hx

omit [IsTopologicalGroup Γ] in
theorem pre_two {c:Γ→Γ→X} (h:Two D B (box E.i c)) : Two D A c := by
  refine ⟨fun v=>?_,fun s hs t ht=>?_,fun s hs t=>?_,fun s t u=>?_⟩
  · filter_upwards [h.near v] with z hz using E.inj hz
  · exact E.inj ((h.strict _ hs _ ht).trans (map_zero _).symm)
  · exact ⟨E.inj ((h.inert _ hs _).1.trans (map_zero _).symm),
      E.inj ((h.inert _ hs _).2.trans (map_zero _).symm)⟩
  apply E.inj
  rw [map_add,map_add,E.left]
  exact h.eqn s t u

theorem pull_one {g:Γ→Y} (hg:One D g) (hp:row E.p g=0) :
    ∃f:Γ→X,One D f ∧ row E.i f=g := by
  choose f hf using fun s=>(E.ker (g s)).mp (congrFun hp s)
  have he:row E.i f=g:=funext hf
  exact ⟨f,E.pre_one (he.symm ▸ hg),he⟩

theorem pull_two {g:Γ→Γ→Y} (hg:Two D B g) (hp:box E.p g=0) :
    ∃f:Second D A,box E.i f.val=g := by
  choose f hf using fun s t=>(E.ker (g s t)).mp (congrFun (congrFun hp s) t)
  have he:box E.i f=g:=funext fun s=>funext (hf s)
  exact ⟨⟨f,E.pre_two (he.symm ▸ hg)⟩,he⟩

def proj (g:First D B) : First D C :=
  ⟨row E.p g.val,g.property.1.row E.p,by
    rw [←natural E.p E.right,g.property.2,map_zero]⟩

def push (f:First D A) : First D B :=
  ⟨row E.i f.val,f.property.1.row E.i,by
    rw [←natural E.i E.left,f.property.2,map_zero]⟩

theorem push_inj : Function.Injective (E.push (D:=D)) :=
  fun _ _ h=>Subtype.ext (E.row_inj (congrArg Subtype.val h))

theorem descent (g h:First D B) (he:E.proj g=E.proj h) :
    ∃f:First D A, row E.i f.val=g.val-h.val := by
  obtain ⟨f,hf,hi⟩:=E.pull_one (g.property.1.sub h.property.1)
    ((map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val he)))
  refine ⟨⟨f,hf,E.box_inj ?_⟩,hi⟩
  rw [natural E.i E.left,hi,map_sub,g.property.2,h.property.2,sub_zero,map_zero]

include E in
theorem finiteness (hA:Finite (First D A)) (hC:Finite (First D C)) :
    Finite (First D B) := by
  let lib:=fun g:First D B=>Function.invFun E.proj (E.proj g)
  have eq (g:First D B) : E.proj g=E.proj (lib g):=
    (Function.invFun_eq ⟨g,rfl⟩).symm
  choose f hf using fun g:First D B=>E.descent g (lib g) (eq g)
  apply Finite.of_injective (fun g:First D B=>(E.proj g,f g))
  intro g h gh
  have h1:E.proj g=E.proj h:=congrArg Prod.fst gh
  have h2:f g=f h:=congrArg Prod.snd gh
  have h3:lib g=lib h:=congrArg (Function.invFun E.proj) h1
  have h4:=hf g
  rw [h2,h3,hf] at h4
  apply Subtype.ext
  rw [sub_eq_add_neg,sub_eq_add_neg] at h4
  exact (add_right_cancel h4).symm

#print axioms DotsCT.Block.Short.pull_two
#print axioms DotsCT.Block.Short.finiteness
end Short
end DotsCT.Block
end

/-! CP1471–1486. Exact relative counting, including the connecting morphism.
The proof packs three finite factors and does not appeal to H³, duality or
a rank formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Block
open DotsCurve.Tower Filter
open scoped Classical Topology
variable {Γ X Y Z : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {D : Window Γ} {A:Action Γ X} {B:Action Γ Y} {C:Action Γ Z}

def repr (c:Classes D A) : Second D A := c.property.choose

omit [IsTopologicalGroup Γ] in
theorem label_repr (c:Classes D A) : label (repr c)=c := Subtype.ext c.property.choose_spec

def base {U V:Type} (f:U→V) (x:U) : U :=
  (show ∃y,f y=f x from ⟨x,rfl⟩).choose

theorem base_spec {U V:Type} (f:U→V) (x:U) : f (base f x)=f x :=
  (show ∃y,f y=f x from ⟨x,rfl⟩).choose_spec

theorem base_eq {U V:Type} {f:U→V} {x y:U} (h:f x=f y) : base f x=base f y := by
  have get : ∀v:Set.range f,∃z,f z=v.val:=fun v=>v.property
  have hh:(⟨f x,x,rfl⟩:Set.range f)=⟨f y,y,rfl⟩:=Subtype.ext h
  exact congrArg (fun v=>(get v).choose) hh

namespace Short
variable (E:Short A B C)

def reduced (c:Classes D B) : Second D C :=
  ⟨box E.p (repr c).val,(repr c).property.box E.p E.right⟩

def dest (c:Classes D B) : Classes D C := label (E.reduced c)
def source (c:Classes D B) : Classes D B := base E.dest c

def diff (c:Classes D B) : Γ→Z :=
  (label_eq.mp (show label (E.reduced c)=label (E.reduced (E.source c))
    from (base_spec E.dest c).symm)).choose

theorem diff_spec (c:Classes D B) : One D (E.diff c) ∧
    delta C (E.diff c)=box E.p (repr c).val-box E.p (repr (E.source c)).val :=
  (label_eq.mp (show label (E.reduced c)=label (E.reduced (E.source c))
    from (base_spec E.dest c).symm)).choose_spec

abbrev Entry (D:Window Γ) (B:Action Γ Y) (C:Action Γ Z) := Classes D B × First D C

def wire (v:Entry D B C) : Γ→Y := E.lift (E.diff v.1+v.2.val)

theorem wire_one (v:Entry D B C) : One D (E.wire v) :=
  E.lift_one ((E.diff_spec v.1).1.add v.2.property.1)

theorem wire_id (v:Entry D B C) : row E.p (E.wire v)=E.diff v.1+v.2.val :=
  E.lift_spec _

variable {E} (hB:Admits D B)

theorem parcel_exists (E:Short A B C) (hB:Admits D B) (v:Entry D B C) :
    ∃f:Second D A, box E.i f.val=
      (repr v.1).val-(repr (E.source v.1)).val-delta B (E.wire v) := by
  apply E.pull_two (((repr v.1).property.sub (repr (E.source v.1)).property).sub
    (One.delta_two hB (E.wire_one v)))
  rw [map_sub,map_sub,natural E.p E.right,E.wire_id,map_add,(E.diff_spec _).2,
    v.2.property.2,add_zero,sub_self]

def parcel (E:Short A B C) (hB:Admits D B) (v:Entry D B C) : Second D A :=
  (E.parcel_exists hB v).choose

def stamp (E:Short A B C) (hB:Admits D B) (v:Entry D B C) : Classes D C × Classes D A :=
  (E.dest v.1,label (E.parcel hB v))

theorem equal_stamp (E:Short A B C) (hB:Admits D B) {v w:Entry D B C}
    (h:E.stamp hB v=E.stamp hB w) :
    ∃f:Γ→Y,One D f ∧ delta B f=(repr v.1).val-(repr w.1).val ∧
      row E.p f=(E.diff v.1+v.2.val)-(E.diff w.1+w.2.val) := by
  have hl:E.dest v.1=E.dest w.1:=congrArg Prod.fst h
  have hr:label (E.parcel hB v)=label (E.parcel hB w):=congrArg Prod.snd h
  obtain ⟨f,hf,he⟩:=label_eq.mp hr
  refine ⟨row E.i f+(E.wire v-E.wire w),(hf.row E.i).add ((E.wire_one v).sub (E.wire_one w)),?_,?_⟩
  · have hc:E.source v.1=E.source w.1:=base_eq hl
    rw [map_add,map_sub,←natural E.i E.left,he,map_sub]
    unfold parcel
    rw [(E.parcel_exists hB v).choose_spec,(E.parcel_exists hB w).choose_spec,hc]
    abel
  rw [map_add,E.row_zero,zero_add,map_sub,E.wire_id,E.wire_id]

theorem same_defect (E:Short A B C) (hB:Admits D B) {v w:Entry D B C}
    (h:E.stamp hB v=E.stamp hB w) : v.1=w.1 := by
  obtain ⟨f,hf,he,_⟩:=E.equal_stamp hB h
  exact (label_repr _).symm.trans ((label_eq.mpr ⟨f,hf,he⟩).trans (label_repr _))

theorem knot (E:Short A B C) (hB:Admits D B) (v:Entry D B C) :
    ∃z:First D B,row E.p z.val=v.2.val-(base (E.stamp hB) v).2.val := by
  let w:=base (E.stamp hB) v
  have hs:E.stamp hB v=E.stamp hB w:=(base_spec _ _).symm
  have hc:=E.same_defect hB hs
  obtain ⟨f,hf,he,hp⟩:=E.equal_stamp hB hs
  rw [hc,sub_self] at he
  refine ⟨⟨f,hf,he⟩,?_⟩
  change row E.p f=v.2.val-w.2.val
  rw [hp,hc]
  abel

def pack (E:Short A B C) (hB:Admits D B) (x:Entry D B C × First D A) :
    (Classes D C × Classes D A) × First D B :=
  let y:=(E.knot hB x.1).choose
  (E.stamp hB x.1,⟨y.val+row E.i x.2.val,y.property.1.add (x.2.property.1.row E.i),
    by rw [map_add,y.property.2,←natural E.i E.left,x.2.property.2,map_zero,add_zero]⟩)

theorem pack_inj (E:Short A B C) (hB:Admits D B) :
    Function.Injective (E.pack hB) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  have hs:E.stamp hB v=E.stamp hB w:=congrArg Prod.fst h
  have ht:(E.knot hB v).choose.val+row E.i x.val=(E.knot hB w).choose.val+row E.i y.val:=
    congrArg (fun z=>z.2.val) h
  have hp:=congrArg (row E.p (Γ:=Γ)) ht
  simp only [map_add,E.row_zero,add_zero] at hp
  have hq:=(E.knot hB v).choose_spec.symm.trans (hp.trans (E.knot hB w).choose_spec)
  rw [base_eq hs,sub_eq_add_neg,sub_eq_add_neg] at hq
  have hv:v=w:=Prod.ext (E.same_defect hB hs) (Subtype.ext (add_right_cancel hq))
  subst w
  exact Prod.ext rfl (Subtype.ext (E.row_inj (add_left_cancel ht)))

theorem euler (E:Short A B C) (hB:Admits D B) (hA:Euler D A) (hC:Euler D C) :
    Euler D B := by
  let _ : Finite (First D A):=hA.finite
  let _ : Finite (First D C):=hC.finite
  let _ : Finite (First D B):=E.finiteness hA.finite hC.finite
  obtain ⟨u⟩:=hC.label
  obtain ⟨v⟩:=hA.label
  let f:=fun q:Entry D B C × First D A=>
    let t:=E.pack hB q
    ((u t.1.1,v t.1.2),t.2)
  have hf:Function.Injective f:=by
    intro x y h
    have h2:=congrArg Prod.snd h
    apply E.pack_inj hB
    exact Prod.ext (Prod.ext (u.injective (congrArg (fun z=>z.1.1) h))
      (v.injective (congrArg (fun z=>z.1.2) h))) h2
  let g:=fun c:Classes D B=>f ((c,default),default)
  let _ : Finite (Classes D B):=Finite.of_injective g
    (fun _ _ h=>congrArg (fun z=>z.1.1) (hf h))
  let _ := Fintype.ofFinite (First D A)
  let _ := Fintype.ofFinite (First D C)
  let _ := Fintype.ofFinite (First D B)
  let _ := Fintype.ofFinite (Classes D B)
  have hl:=Fintype.card_le_of_injective _ hf
  simp only [Entry,Fintype.card_prod,mul_assoc] at hl
  rw [←mul_assoc (Fintype.card (First D C)),mul_comm (Fintype.card (First D C) *
    Fintype.card (First D A))] at hl
  exact ⟨inferInstance,Function.Embedding.nonempty_of_card_le
    ((Nat.mul_le_mul_right_iff (Nat.mul_pos Fintype.card_pos Fintype.card_pos)).mp hl)⟩

#print axioms DotsCT.Block.Short.pack_inj
#print axioms DotsCT.Block.Short.euler
end Short
end DotsCT.Block
end

/-! CP1487–1493. Stabilized H¹ kills every obstruction with exactly the same
change of coefficients. There is no unproved surjectivity of H² here. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCT.Block
open DotsCurve.Tower Filter
open scoped Classical Topology
variable {Γ X Y Z : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {D : Window Γ} {A:Action Γ X} {B:Action Γ Y} {C:Action Γ Z}

namespace Short
variable (E:Short A B C) (hB:Admits D B)

theorem lift_boundary (E:Short A B C) (hB:Admits D B) (x:First D C) :
    ∃ f:Second D A, box E.i f.val=delta B (E.lift x.val) := by
  apply E.pull_two (One.delta_two hB (E.lift_one x.property.1))
  rw [natural E.p E.right,E.lift_spec,x.property.2]

def connecting (E:Short A B C) (hB:Admits D B) (x:First D C) : Classes D A :=
  label (E.lift_boundary hB x).choose

theorem connect_injective (E:Short A B C) (hB:Admits D B)
    (h0:∀y:First D B,row E.p y.val=0) :
    Function.Injective (E.connecting hB) := by
  intro x z h
  unfold connecting at h
  obtain ⟨f,hf,he⟩:=label_eq.mp h
  have hz:delta B (E.lift x.val-E.lift z.val-row E.i f)=0:=by
    rw [map_sub,map_sub,←natural E.i E.left,he,map_sub,(E.lift_boundary hB x).choose_spec,
      (E.lift_boundary hB z).choose_spec,sub_self]
  have hb:=h0 ⟨_,((E.lift_one x.property.1).sub
    (E.lift_one z.property.1)).sub (hf.row E.i),hz⟩
  change row E.p (E.lift x.val-E.lift z.val-row E.i f)=0 at hb
  rw [map_sub,map_sub,E.lift_spec,E.lift_spec,E.row_zero,sub_zero] at hb
  exact Subtype.ext (sub_eq_zero.mp hb)

theorem transfer (E:Short A B C) (hB:Admits D B) (hA:Euler D A)
    (hl:First D A ↪ First D C) (h0:∀y:First D B,row E.p y.val=0) (c:Second D A) :
    Trivial D B (box E.i c.val) := by
  let _ : Finite (First D A):=hA.finite
  obtain ⟨j⟩:=hA.label
  let _ : Finite (Classes D A):=Finite.of_injective j j.injective
  obtain ⟨q,hq⟩:=Finite.surjective_of_injective
    ((E.connect_injective hB h0).comp (hl.injective.comp j.injective)) (label c)
  let x:=hl (j q)
  have h:label c=label (E.lift_boundary hB x).choose:=hq.symm
  obtain ⟨f,hf,he⟩:=label_eq.mp h
  refine ⟨row E.i f+E.lift x.val,(hf.row E.i).add (E.lift_one x.property.1),?_⟩
  rw [map_add,←natural E.i E.left,he,map_sub,(E.lift_boundary hB x).choose_spec,
    sub_add_cancel]

#print axioms DotsCT.Block.Short.connect_injective
#print axioms DotsCT.Block.Short.transfer
end Short
end DotsCT.Block
end
