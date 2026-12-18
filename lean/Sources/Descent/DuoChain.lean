import AstraScalarSlots
import AstraRestriction
import ReceiverLocalTransfer
import DotsWeilLabels

/-! Local duality for a finite 2-primary representation at an honest
dyadic place. Explicit locally constant cochains; no finiteness hypothesis
on the first cohomology or on any Brauer group. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil.Descent
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
abbrev OmegaAdd := Additive (Ω ℚ_[2])ˣ

structure Deep (H:Subgroup G) : Prop where
  visible : IsOpen (H:Set G)
  stable : H.Normal
  high : ∃n:ℕ,∀g:G,g^(2^n:ℕ)∈H

variable {H J:Subgroup G}

theorem Deep.total : Deep ⊤:=⟨isOpen_univ,inferInstance,0,fun _=>trivial⟩

theorem Deep.both (h:Deep H) (j:Deep J) : Deep (H ⊓ J):=by
  letI:=h.stable
  letI:=j.stable
  obtain ⟨n,h₁⟩:=h.high
  obtain ⟨m,h₂⟩:=j.high
  refine ⟨h.visible.inter j.visible,inferInstance,n+m,fun g=>?_⟩
  constructor
  · rw [pow_add,pow_mul]
    exact H.pow_mem (h₁ g) _
  rw [add_comm n m,pow_add,pow_mul]
  exact J.pow_mem (h₂ g) _

theorem Deep.from_index (hu:IsOpen (H:Set G)) (hn:H.Normal)
    (hi:∃n:ℕ,H.index=2^n) : Deep H:=by
  obtain ⟨k,hk⟩:=hi
  exact ⟨hu,hn,k,fun g=>by rw [←hk];exact H.pow_index_mem g⟩

theorem Deep.number (h:Deep H) : ∃n:ℕ,H.index=2^n:=by
  letI:=h.stable
  letI:Finite (G ⧸ H):=H.quotient_finite_of_isOpen h.visible
  obtain ⟨k,hk⟩:=h.high
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  exact QuotientGroup.induction_on y fun x=>⟨k,by
    rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff];exact hk x⟩

theorem Deep.core (h:Deep H) (ho:IsOpen (J:Set G)) (e:ℕ)
    (he:∀g∈H,g^(2^e:ℕ)∈J) : Deep J.normalCore:=by
  letI : Finite (G ⧸ J):=J.quotient_finite_of_isOpen ho
  letI : J.FiniteIndex:=J.finiteIndex_of_finite_quotient
  obtain ⟨n,hn⟩:=h.high
  refine ⟨J.normalCore.isOpen_of_isClosed_of_finiteIndex
    (J.normalCore_isClosed (J.isClosed_of_isOpen ho)),inferInstance,n+e,fun g j=>?_⟩
  rw [pow_add,pow_mul,←conj_pow]
  exact he _ (h.stable.conj_mem _ (hn g) j)

variable {A B:Type} [AddCommGroup A] [AddCommGroup B] {e:ℕ}

structure Mode (A:Type) [AddCommGroup A] (e:ℕ) where
  raw : G →* Multiplicative (AddAut A)
  nearRaw : Loc raw
  killed : ∀x:A, (2:ℕ)^e • x=0
  level : ∃H:Subgroup G,Deep H ∧ ∀g∈H,∀x:A,(raw g).toAdd x=x

variable (R:Mode A e) {S:Mode B e}

def Mode.run (R:Mode A e) (g:G):AddAut A:=(R.raw g).toAdd

lemma Mode.near (R:Mode A e) : Loc R.run:=
  fun g=>(R.nearRaw g).mono fun f h=>congrArg Multiplicative.toAdd h

def fixed : AddSubgroup A where
  carrier:={x|∀g:G,R.run g x=x}
  zero_mem':=fun _=>map_zero _
  add_mem':=fun hx hy g=>by rw [map_add,hx g,hy g]
  neg_mem':=fun hx g=>by rw [map_neg,hx g]

def defect (x:G→A) (g h:G):A:= x g+R.run g (x h)-x (g*h)
def point (x:A) (g:G):A:= R.run g x-x

structure One (x:G→A) : Prop where
  near : Loc x
  add : ∀g h:G,x (g*h)=x g+R.run g (x h)

def Exact (x:G→A) : Prop:= ∃a:A,∀g:G,x g=point R a g

structure Two (c:G→G→A) : Prop where
  near : Loc (fun p:G×G=>c p.1 p.2)
  add : ∀g h i:G,c g h+c (g*h) i=R.run g (c h i)+c g (h*i)
  level : ∃H:Subgroup G,Deep H ∧ ∀g∈H,∀h∈H,c g h=0

def Solved (c:G→G→A) : Prop:=∃b:G→A,Loc b ∧ ∀g h:G,c g h=defect R b g h

variable {R} {x y:G→A} {c d:G→G→A}

lemma mul_run (R:Mode A e) (g h:G) (a:A) : R.run (g*h) a=R.run g (R.run h a):=by
  unfold Mode.run
  rw [map_mul]
  rfl

lemma One.id (hx:One R x) : x 1=0:=by
  have h:=hx.add 1 1
  rw [one_mul,show R.run 1 (x 1)=x 1 from by unfold Mode.run;rw [map_one];rfl] at h
  exact add_left_cancel (show x 1+x 1=x 1+0 by rw [add_zero];exact h.symm)

lemma const_near (R:Mode A e) (a:A) : Loc (fun g:G=>R.run g a):=
  fun g=>(R.near g).mono fun f h=>congrArg (fun z:AddAut A=>z a) h

lemma from_point (R:Mode A e) (a:A) : One R (point R a):=by
  refine ⟨fun g=>((const_near R a) g).mono fun j h=>congrArg (·-a) h,?_⟩
  intro g h
  unfold point
  rw [mul_run,map_sub]
  abel

lemma One.added (hx:One R x) (hy:One R y) : One R (x+y):=by
  refine ⟨fun g=>((hx.near g).and (hy.near g)).mono fun j h=>congrArg₂ (·+·) h.1 h.2,?_⟩
  intro g h
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,hx.add,hy.add,map_add]
  abel

lemma One.sub (hx:One R x) (hy:One R y) : One R (x-y):=by
  refine ⟨fun g=>((hx.near g).and (hy.near g)).mono fun j h=>congrArg₂ (·-·) h.1 h.2,?_⟩
  intro g h
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hx.add,hy.add,map_sub]
  abel

lemma zero_one (R:Mode A e) : One R 0:=by
  simpa using (from_point R 0).sub (from_point R 0)

lemma Two.minus (hc:Two R c) (hd:Two R d) : Two R (c-d):=by
  obtain ⟨H,h,hc'⟩:=hc.level
  obtain ⟨J,j,hd'⟩:=hd.level
  refine ⟨fun g=>((hc.near g).and (hd.near g)).mono fun f a=>congrArg₂ (·-·) a.1 a.2,?_,
    H ⊓ J,h.both j,fun g hg f hf=>sub_eq_zero.mpr
      ((hc' g hg.1 f hf.1).trans (hd' g hg.2 f hf.2).symm)⟩
  intro g f i
  simp only [Pi.sub_apply,map_sub]
  rw [sub_add_sub_comm,hc.add,hd.add]
  abel

lemma zero_on (hx:Loc x) (h:Deep H) (he:∀g∈H,∀i∈H,defect R x g i=0) :
    ∃J:Subgroup G,Deep J ∧ ∀g∈J,x g=0:=by
  obtain ⟨J,hJ,hfix⟩:=R.level
  let W:=H ⊓ J
  have hW:Deep W:=h.both hJ
  have mul (g f:G) (hg:g∈W) (hf:f∈W) : x (g*f)=x g+x f:=by
    have h1:=he g hg.1 f hf.1
    rw [defect,show R.run g (x f)=x f from hfix g hg.2 _] at h1
    exact (sub_eq_zero.mp h1).symm
  have h₁:x 1=0:=by
    have h0:=mul 1 1 W.one_mem W.one_mem
    rw [one_mul] at h0
    exact add_left_cancel (show x 1+x 1=x 1+0 by rw [add_zero];exact h0.symm)
  let V:Subgroup G:={
    carrier:={g|g∈W ∧ x g=0}
    one_mem':=⟨W.one_mem,h₁⟩
    mul_mem':=fun {g f} hg hf=>⟨W.mul_mem hg.1 hf.1,by
      rw [mul g f hg.1 hf.1,hg.2,hf.2,zero_add]⟩
    inv_mem':=by
      rintro g ⟨hg,eg⟩
      have h0:=mul g⁻¹ g (W.inv_mem hg) hg
      rw [inv_mul_cancel,h₁,eg,add_zero] at h0
      exact ⟨W.inv_mem hg,h0.symm⟩}
  have ho:IsOpen (V:Set G):=by
    apply V.isOpen_of_mem_nhds (g:=1)
    filter_upwards [hW.visible.mem_nhds W.one_mem,hx 1] with g hg eg
    exact ⟨hg,eg.trans h₁⟩
  have pow (g:G) (hg:g∈W) (k:ℕ): x (g^k)=k • x g:=by
    induction k with
    | zero=>rw [pow_zero,h₁,zero_smul]
    | succ k ih=>rw [pow_succ,mul _ _ (W.pow_mem hg _) hg,ih,succ_nsmul]
  have hd:=hW.core ho e (fun g hg=>⟨W.pow_mem hg _,(pow g hg _).trans (R.killed _)⟩)
  exact ⟨_,hd,fun _ hg=>(V.normalCore_le hg).2⟩

lemma One.level (hx:One R x) : ∃J:Subgroup G,Deep J ∧ ∀g∈J,x g=0:=
  zero_on (R:=R) hx.near Deep.total (fun g _ i _=>by rw [defect,hx.add,sub_self])

lemma defect_cycle (hx:Loc x) (h:Deep H) (he:∀g∈H,x g=0) (R:Mode A e) :
    Two R (defect R x):=by
  refine ⟨?_,?_,H,h,fun g hg f hf=>by
    rw [defect,he _ hg,he _ hf,he _ (H.mul_mem hg hf),map_zero,add_zero,sub_zero]⟩
  · intro p
    filter_upwards [hx.pre continuous_fst p,hx.pre continuous_snd p,
      hx.pre (continuous_fst.mul continuous_snd) p,R.near.pre continuous_fst p] with q a b d u
    dsimp only [defect]
    change x (q.1*q.2)=x (p.1*p.2) at d
    rw [a,b,d,u]
  intro g f i
  simp only [defect,map_add,map_sub,mul_run,mul_assoc]
  abel

#print axioms Deep.number
#print axioms Two.minus
#print axioms zero_on
#print axioms One.level
#print axioms defect_cycle
end DotsCurve.Tower.Binary.Duo

end

/-! A cochain version of the local cup-product argument.  The same
precision is retained when passing to subquotients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil Descent
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]

variable {A B:Type} [AddCommGroup A] [AddCommGroup B] {e:ℕ} {R:Mode A e} {S:Mode B e}

structure Pair (R:Mode A e) (S:Mode B e) where
  eval : A →+ B →+ OmegaAdd
  commute : ∀g:G,∀x:A,∀y:B,eval (R.run g x) (S.run g y)=push g (eval x y)
  left : ∀x:A,(∀y:B,eval x y=0)→x=0
  right : ∀y:B,(∀x:A,eval x y=0)→y=0

def neutral (e:ℕ) (p:G→G→OmegaAdd) : Prop :=
  ∃b:G→OmegaAdd,Loc b ∧ (∀g,(2:ℕ)^e • b g=0) ∧ ∀g h,p g h=b g+push g (b h)-b (g*h)

theorem neutral_iff (e:ℕ) (p:G→G→OmegaAdd) :
    neutral e p ↔ Split ⊤ (2^e) (fun g h=>(p g h).toMul):=by
  constructor
  · rintro ⟨b,hb,he,h⟩
    exact ⟨fun g=>(b g).toMul,fun g=>(hb g).mono fun f x=>congrArg Additive.toMul x,
      fun g _=>⟨congrArg Additive.toMul (he g),fun f _=>congrArg Additive.toMul (h g f)⟩⟩
  rintro ⟨b,hb,h⟩
  exact ⟨fun g=>Additive.ofMul (b g),fun g=>(hb g).mono fun f x=>congrArg Additive.ofMul x,
    fun g=>congrArg Additive.ofMul (h g trivial).1,
    fun g f=>congrArg Additive.ofMul ((h g trivial).2 f trivial)⟩

variable {p q:G→G→OmegaAdd}

lemma neutral.zero (e:ℕ):neutral e 0:=by
  refine ⟨0,fun _=>Eventually.of_forall fun _=>rfl,fun g=>smul_zero _,fun g f=>?_⟩
  simp

lemma neutral.sub (hp:neutral e p) (hq:neutral e q) : neutral e (p-q):=by
  obtain ⟨a,ha,ha',hu⟩:=hp
  obtain ⟨b,hb,hb',hv⟩:=hq
  refine ⟨a-b,fun g=>((ha g).and (hb g)).mono fun j h=>congrArg₂ (·-·) h.1 h.2,?_,?_⟩
  · intro g
    have hs : (2:ℕ)^e • (a g-b g)=(2:ℕ)^e • a g-(2:ℕ)^e • b g := nsmul_sub _ _ _
    exact hs.trans (by rw [ha',hb',sub_zero])
  intro g f
  simp only [Pi.sub_apply,hu,hv,map_sub]
  abel

lemma neutral.neg (hp:neutral e p):neutral e (-p):=by simpa using (neutral.zero e).sub hp

lemma neutral.add (hp:neutral e p) (hq:neutral e q) : neutral e (p+q):=by
  simpa using hp.sub hq.neg

lemma neutral.shift (hp:neutral e (p-q)) (hq:neutral e q):neutral e p:=by
  simpa using hp.add hq

lemma neutral.mul (hp:neutral e p) (n:ℕ) : neutral e (n • p):=by
  induction n with
  | zero=>rw [zero_smul];exact neutral.zero _
  | succ n ih=>rw [succ_nsmul];exact ih.add hp

namespace Pair
variable (P:Pair R S)

def flip : Pair S R where
  eval:=P.eval.flip
  commute:=fun g x y=>P.commute g y x
  left:=P.right
  right:=P.left

lemma zero (y:B) : P.eval 0 y=0:=by rw [map_zero];rfl
lemma add (x x':A) (y:B) : P.eval (x+x') y=P.eval x y+P.eval x' y:=by rw [map_add];rfl
lemma sub (x x':A) (y:B) : P.eval (x-x') y=P.eval x y-P.eval x' y:=by rw [map_sub];rfl
lemma neg (x:A) (y:B) : P.eval (-x) y= -P.eval x y:=by rw [map_neg];rfl

lemma torsion (x:A) (y:B) : (2:ℕ)^e • P.eval x y=0:=by
  rw [←map_nsmul,S.killed,map_zero]

def cup (x:G→A) (y:G→B) (g h:G) : OmegaAdd:=P.eval (x g) (S.run g (y h))

lemma sub_left (x x':G→A) (y:G→B) : P.cup (x-x') y=P.cup x y-P.cup x' y:=
  funext fun g=>funext fun f=>P.sub _ _ _

lemma sub_right (x:G→A) (y y':G→B) : P.cup x (y-y')=P.cup x y-P.cup x y':=by
  funext g f
  simp only [cup,Pi.sub_apply,map_sub]

lemma turn {x:G→A} {y:G→B} (hx:One R x) (hy:One S y) :
    neutral e (P.cup x y+P.flip.cup y x):=by
  refine ⟨fun g=> -P.eval (x g) (y g),?_,?_,?_⟩
  · intro g
    filter_upwards [hx.near g,hy.near g] with f h h'
    rw [h,h']
  · intro g
    have h:=P.torsion (x g) (-(y g))
    rw [map_neg] at h
    exact h
  intro g f
  change P.eval (x g) (S.run g (y f))+P.eval (R.run g (x f)) (y g)=_
  dsimp only
  rw [map_neg,←P.commute,hx.add,hy.add,P.add,map_add,map_add]
  abel

lemma exact_left {x:G→A} {y:G→B} (hx:Exact R x) (hy:One S y) :
    neutral e (P.cup x y):=by
  obtain ⟨a,h⟩:=hx
  refine ⟨fun g=>P.eval a (y g),fun g=>(hy.near g).mono fun _ he=>congrArg (P.eval a) he,
    fun g=>P.torsion _ _,?_⟩
  intro g f
  dsimp only
  rw [cup,h,point,P.sub,←P.commute,hy.add,map_add]
  abel

lemma exact_right {x:G→A} {y:G→B} (hx:One R x) (hy:Exact S y) :
    neutral e (P.cup x y):=by
  obtain ⟨a,h⟩:=hy
  refine ⟨fun g=> -P.eval (x g) (S.run g a),?_,?_,?_⟩
  · intro g
    filter_upwards [hx.near g,const_near S a g] with f h h'
    rw [h,h']
  · intro g
    have h:=P.torsion (x g) (-(S.run g a))
    rw [map_neg] at h
    exact h
  intro g f
  dsimp only
  rw [cup,h,point,map_sub,map_sub,map_neg,←P.commute,hx.add,mul_run,P.add]
  abel

/-- If the second argument is a fixed covector, an actual
two-coboundary has zero evaluation against that covector. -/
lemma eval_solved {c:G→G→A} (hc:Solved R c) (y:B) (hy:y∈fixed S) :
    neutral e (fun g f=>P.eval (c g f) y):=by
  obtain ⟨b,hb,he⟩:=hc
  refine ⟨fun g=>P.eval (b g) y,fun g=>(hb g).mono fun _ h=>congrArg (fun a=>P.eval a y) h,
    fun _=>P.torsion _ _,?_⟩
  intro g f
  dsimp only
  rw [he,defect,P.sub,P.add,←P.commute,show S.run g y=y from hy g]

/-- The evaluation of the obstruction to lifting a one-cochain
is, modulo a coboundary, the cup against the connecting character. -/
lemma connect {x:G→A} (hx:Loc x) (b:B) :
    neutral e ((fun g f=>P.eval (defect R x g f) (S.run (g*f) b))-P.cup x (point S b)):=by
  refine ⟨fun g=>P.eval (x g) (S.run g b),?_,fun g=>P.torsion _ _,?_⟩
  · intro g
    filter_upwards [hx g,const_near S b g] with f h h'
    rw [h,h']
  intro g f
  dsimp only [Pi.sub_apply,defect,cup,point]
  rw [P.sub,P.add,mul_run,map_sub,map_sub,←P.commute]
  abel

end Pair
#print axioms neutral_iff
#print axioms Pair.turn
#print axioms Pair.exact_left
#print axioms Pair.exact_right
#print axioms Pair.eval_solved
#print axioms Pair.connect
end DotsCurve.Tower.Binary.Duo
end

/-! Actual binary Galois characters, their three-bit bound and the 
binary cup annihilator on the dyadic decomposition group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil Descent
open scoped Classical Topology
local notation "F" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {e:ℕ}

def light : Scalar →+ OmegaAdd where
  toFun i:=Additive.ofMul (encode F i)
  map_zero':=congrArg Additive.ofMul (show encode F 0=1 by simp [encode])
  map_add' a b:=congrArg Additive.ofMul (encode_add a b)

theorem light_inj : Function.Injective light:=by
  intro a b h
  exact injective_encode F (congrArg Additive.toMul h)

theorem light_fix (g:G) (a:Scalar) : push g (light a)=light a:=
  congrArg Additive.ofMul (encode_map g.toRingHom a)

lemma two_light (a:Scalar) : (2:ℕ) • light a=0:=
  congrArg Additive.ofMul (encode_order a)

theorem from_light {v:OmegaAdd} (hv:(2:ℕ) • v=0) :
    light (decode v.toMul)=v:=
  congrArg Additive.ofMul (encode_decode (congrArg Additive.toMul hv))

theorem not_half : light 1≠0:=by
  intro h
  exact one_ne_zero (light_inj (h.trans (map_zero light).symm))

theorem neutral_light {c:Local.Fn} (he:0<e) :
    neutral e (fun g f=>light (c g f)) ↔ SplitOn ⊤ c:=by
  constructor
  · intro h
    have r:= (neutral_iff _ _).mp h
    have qr (d:ℕ) (hd:0<d) (h:Split ⊤ (2^d) (fun g f=>encode F (c g f))) :
        Split ⊤ 2 (fun g f=>encode F (c g f)):=by
      induction d with
      | zero=>omega
      | succ d ih=>
        by_cases hd':d=0
        · subst d
          simpa using h
        apply ih (by omega)
        apply trim isClosed_univ (show 0<(2:ℕ)^d by positivity) _ (pow_succ (2:ℕ) d ▸ h)
        intro g _ f _
        obtain ⟨n,hn⟩:=dvd_pow_self (2:ℕ) hd'
        change encode F (c g f)^(2^d)=1
        rw [hn,pow_mul,encode_order,one_pow]
    obtain ⟨b,hb,hu⟩:=qr e he r
    have hu' (g:G) : encode F (decode (b g))=b g:=encode_decode (hu g trivial).1
    refine ⟨fun g=>decode (b g),fun g=>(hb g).mono fun _ h=>congrArg decode h,?_⟩
    intro g _ f _
    apply injective_encode F
    change encode F (c g f)=encode F (decode (b g)+decode (b f)-decode (b (g*f)))
    rw [encode_sub,encode_add,hu',hu',hu']
    have hw:actU g (b f)=b f:=fixed_two (hu _ trivial).1 _
    have hh:encode F (c g f)=Descent.boundary b g f:=(hu _ trivial).2 _ trivial
    rwa [Descent.boundary,hw] at hh
  rintro ⟨b,hb,hu⟩
  refine ⟨fun g=>light (b g),fun g=>(hb g).mono fun _ h=>congrArg light h,?_,?_⟩
  · intro g
    obtain ⟨n,hn⟩:=dvd_pow_self (2:ℕ) he.ne'
    rw [hn,mul_comm,mul_smul,two_light,smul_zero]
  intro g f
  change light (c g f)=_
  rw [hu g trivial f trivial,map_sub,map_add,light_fix]

def bits : AddSubgroup (G→Scalar) where
  carrier:= {q|CharOn ⊤ q}
  zero_mem':=⟨fun _=>Eventually.of_forall fun _=>rfl,fun _ _ _ _=>(zero_add _).symm⟩
  add_mem':=Local.joined
  neg_mem':=by
    intro q h
    have he:-q=q:=funext fun g=>(by decide : ∀a:Scalar,-a=a) (q g)
    rwa [he]

def signed (q:bits) : Quad F where
  toFun g:=if q.val g=0 then 1 else -1
  map_one':=by simp [(show CharOn ⊤ q.val from q.property).one]
  map_mul' g f:=by
    have h: ∀a b:Scalar, (if a+b=0 then (1:ℤˣ) else -1)=
        (if a=0 then 1 else -1)*(if b=0 then 1 else -1):=by decide

    rw [q.property.2 g trivial f trivial]
    exact h _ _
  continuous_toFun:=by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_const_nhds.congr'
    filter_upwards [q.property.1 g] with f h

    rw [h]

theorem signed_injective : Function.Injective signed:=by
  intro p q h
  apply Subtype.ext
  funext g
  have he:=congrArg (fun ψ:Quad F=>ψ g) h
  exact (by decide : ∀i j:Scalar,(if i=0 then (1:ℤˣ) else -1)=
    (if j=0 then (1:ℤˣ) else -1)→i=j) _ _ he

instance finite_bits : Finite bits:=
  Finite.of_injective _ (AstraScalar.bitMap_injective.comp
    ((squareEquiv F).symm.injective.comp signed_injective))

theorem bits_size : Nat.card bits ≤ 8:=by
  rw [←AstraScalar.slots_card]
  exact Nat.card_le_card_of_injective _ (AstraScalar.bitMap_injective.comp
    ((squareEquiv F).symm.injective.comp signed_injective))

def test (u v:G→Scalar) : Scalar:=if SplitOn ⊤ (Local.sym u v) then 0 else 1

lemma test_zero {u v:G→Scalar} : test u v=0 ↔ SplitOn ⊤ (Local.sym u v):=by
  unfold test
  split <;> simp_all

theorem test_flip {u v:G→Scalar} (hu:CharOn ⊤ u) (hv:CharOn ⊤ v) :
    test u v=test v u:=by
  have ht: SplitOn ⊤ (Local.sym u v) → SplitOn ⊤ (Local.sym v u):=fun h=>by
    simpa using Local.combine h (Local.gap hu hv)
  have hs: SplitOn ⊤ (Local.sym v u) → SplitOn ⊤ (Local.sym u v):=fun h=>by
    simpa using Local.combine h (Local.gap hv hu)
  simp only [test,show (SplitOn ⊤ (Local.sym u v))=(SplitOn ⊤ (Local.sym v u)) from propext ⟨ht,hs⟩]

theorem test_sub {u v w:G→Scalar} (hu:CharOn ⊤ u) (hv:CharOn ⊤ v) (hw:CharOn ⊤ w) :
    test (u-v) w=test u w-test v w:=by
  have id: Local.sym (u-v) w=Local.sym u w-Local.sym v w:=by
    funext g f
    exact sub_mul _ _ _
  unfold test
  rw [id]
  by_cases b:SplitOn ⊤ (Local.sym u w)
  · rw [ite_eq_left b]
    by_cases c:SplitOn ⊤ (Local.sym v w)
    · rw [ite_eq_left c,ite_eq_left (Local.combine b c),sub_zero]
    have h:¬SplitOn ⊤ (Local.sym u w-Local.sym v w):=fun h=>c (by
      simpa using Local.combine b h)
    rw [ite_eq_right c,ite_eq_right h]
    decide
  rw [ite_eq_right b]
  by_cases c:SplitOn ⊤ (Local.sym v w)
  · have h:¬SplitOn ⊤ (Local.sym u w-Local.sym v w):=fun h=>b (by
      simpa using Local.combine c (Local.combine Local.empty_split h))
    rw [ite_eq_left c,ite_eq_right h,sub_zero]
  rw [ite_eq_right c,ite_eq_left (Local.equal_column isOpen_univ hu hv hw b c),sub_self]

theorem test_sub' {u v w:G→Scalar} (hu:CharOn ⊤ u) (hv:CharOn ⊤ v) (hw:CharOn ⊤ w) :
    test w (u-v)=test w u-test w v:=by
  rw [test_flip hw (show CharOn ⊤ (u-v) from bits.sub_mem hu hv),test_sub hu hv hw,test_flip hu hw,test_flip hv hw]

theorem witness {x:G→Scalar} (hx:CharOn ⊤ x) (hne:x≠0) :
    ∃w:G→Scalar,CharOn ⊤ w ∧ test x w=1:=by
  obtain ⟨g,hg⟩:=Function.ne_iff.mp hne
  have hg':x g=1:=((by decide:∀v:Scalar,v=0 ∨ v=1) _).resolve_left hg
  obtain ⟨w,hw,he⟩:=Local.nontrivial isOpen_univ hx (Subgroup.mem_top _) hg'
  refine ⟨w,hw,?_⟩
  rw [test_flip hx hw,test,ite_eq_right he]

def opposed (S:AddSubgroup (G→Scalar)) (hs:S≤bits) {u:G→Scalar}
    (hu:CharOn ⊤ u) : AddSubgroup (G→Scalar) where
  carrier:={x|x∈S ∧ test x u=0}
  zero_mem':=⟨S.zero_mem,test_zero.mpr (by
    have h:Local.sym 0 u=0:=by funext g f;exact zero_mul _
    rw [h]
    exact Local.empty_split)⟩
  add_mem':=by
    intro x y hx hy
    refine ⟨S.add_mem hx.1 hy.1,?_⟩
    have he:x+y=x-y:=by
      funext g
      exact (by decide:∀v w:Scalar,v+w=v-w) _ _
    change test (x+y) u=0
    rw [he,test_sub (hs hx.1) (hs hy.1) hu,hx.2,hy.2,sub_zero]
  neg_mem':=by
    intro x hx
    have he:-x=x:=funext fun g=>(by decide:∀a:Scalar,-a=a) _
    rwa [he]

lemma bit_finite (S:AddSubgroup (G→Scalar)) (hs:S≤bits) : Finite S:=
  Finite.of_injective (fun x:S=>(⟨x.val,hs x.property⟩:bits))
    (fun _ _ h=>Subtype.ext (congrArg (fun v:bits=>v.val) h))

theorem avoid (S:AddSubgroup (G→Scalar)) (hs:S≤bits)
    (x:G→Scalar) (hx:CharOn ⊤ x) (hn:x∉S) :
    ∃w:G→Scalar,CharOn ⊤ w ∧ test x w=1 ∧ ∀y∈S,test y w=0:=by
  letI:Finite S:=bit_finite S hs
  by_cases he:∀u∈S,u=0
  · obtain ⟨w,hw,hw'⟩:=witness hx (fun h=>hn (h.symm ▸ S.zero_mem))
    exact ⟨w,hw,hw',fun y hy=>by rw [he y hy];exact (opposed S hs hw).zero_mem.2⟩
  push Not at he
  obtain ⟨u,hu,hun⟩:=he
  obtain ⟨v,hv,hv'⟩:=witness (hs hu) hun
  let T:=opposed S hs hv
  have hts:T≤S:=fun _ h=>h.1
  have hut:u∉T:=fun h=>one_ne_zero (hv'.symm.trans h.2)
  have hlt:Nat.card T<Nat.card S:=by
    letI:Finite T:=bit_finite T (hts.trans hs)
    letI:=Fintype.ofFinite T
    letI:=Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective (fun x:T=>(⟨x.val,hts x.property⟩:S))
      (fun _ _ h=>Subtype.ext (congrArg (fun v:S=>v.val) h)) fun h=>by
        obtain ⟨u',he⟩:=h ⟨u,hu⟩
        exact hut ((show u'.val=u from congrArg (fun v:S=>v.val) he) ▸ u'.property)
  obtain ⟨x',hx',hx'n,hx'v,hx's⟩:∃x':G→Scalar,CharOn ⊤ x' ∧ x'∉S ∧ test x' v=0 ∧ x-x'∈S:=by
    by_cases h:test x v=0
    · exact ⟨x,hx,hn,h,(sub_self x).symm ▸ S.zero_mem⟩
    have hh:test x v=1:=((by decide:∀a:Scalar,a=0 ∨ a=1) _).resolve_left h
    exact ⟨x-u,bits.sub_mem hx (hs hu),fun hh=>hn ((sub_add_cancel x u) ▸ S.add_mem hh hu),
      by rw [test_sub hx (hs hu) hv,hh,hv',sub_self],by rwa [sub_sub_cancel]⟩
  obtain ⟨w,hw,hxw,hwt⟩:=avoid T (hts.trans hs) x' hx' (fun h=>hx'n (hts h))
  obtain ⟨w',hw',huw',hxw',htw'⟩:∃w':G→Scalar,CharOn ⊤ w' ∧ test u w'=0 ∧
      test x' w'=1 ∧ ∀y∈T,test y w'=0:=by
    rcases (by decide:∀a:Scalar,a=0 ∨ a=1) (test u w) with h|h
    · exact ⟨w,hw,h,hxw,hwt⟩
    refine ⟨w-v,bits.sub_mem hw hv,?_,?_,?_⟩
    · rw [test_sub' hw hv (hs hu),h,hv',sub_self]
    · rw [test_sub' hw hv hx',hxw,hx'v,sub_zero]
    intro y hy
    rw [test_sub' hw hv (hs (hts hy)),hwt y hy,show test y v=0 from hy.2,sub_zero]
  have hsw' (y:G→Scalar) (hy:y∈S) : test y w'=0:=by
    rcases (by decide:∀a:Scalar,a=0 ∨ a=1) (test y v) with h|h
    · exact htw' y ⟨hy,h⟩
    have hh:=htw' (y-u) ⟨S.sub_mem hy hu,by rw [test_sub (hs hy) (hs hu) hv,h,hv',sub_self]⟩
    rwa [test_sub (hs hy) (hs hu) hw',huw',sub_zero] at hh
  refine ⟨w',hw',?_,hsw'⟩
  have h:=hsw' _ hx's
  rw [test_sub hx hx' hw',hxw',sub_eq_zero] at h
  exact h
termination_by Nat.card S

#print axioms neutral_light
#print axioms bits_size
#print axioms test_sub
#print axioms witness
#print axioms avoid
end DotsCurve.Tower.Binary.Duo
