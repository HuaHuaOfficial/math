import ReciprocalSums.Descent.QuadraticPairs.Chain

/-! A binary step of a pair of dual dyadic modules. The smaller module
is obtained by an invariant line, and the smaller dual by restriction.
No splitting of the module sequence or its Galois action is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Descent
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]

variable {A B C D:Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {e:ℕ} {R:Mode A e} {S:Mode B e} {T:Mode C e} {W:Mode D e}
    {P:Pair R S} {Q:Pair T W}

def Mode.of_family (e:ℕ) (f:G→A→+A) (hf:Loc f)
    (h₁:∀x,f 1 x=x) (h₂:∀g h x,f (g*h) x=f g (f h x))
    (hk:∀x:A,(2:ℕ)^e • x=0)
    (hv:∃H:Subgroup G,Deep H ∧ ∀g∈H,∀x:A,f g x=x) : Mode A e where
  raw:={
    toFun:=fun g=>Multiplicative.ofAdd (show A ≃+ A from
      { toFun:=f g,invFun:=f g⁻¹
        left_inv:=fun x=>by rw [←h₂,inv_mul_cancel,h₁]
        right_inv:=fun x=>by rw [←h₂,mul_inv_cancel,h₁]
        map_add':=map_add _ })
    map_one':=by apply Multiplicative.toAdd.injective;apply AddEquiv.ext; exact h₁
    map_mul':=fun g h=>by
      apply Multiplicative.toAdd.injective
      apply AddEquiv.ext
      exact h₂ g h }
  nearRaw:=by
    intro g
    filter_upwards [hf g] with j h
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    exact congrArg (fun t:A→+A=>t a) h
  killed:=hk
  level:=hv

lemma id_run (R:Mode A e) (x:A) : R.run 1 x=x:=by
  unfold Mode.run
  rw [map_one]
  rfl

lemma card_power (R:Mode A e) [Finite A] : ∃n:ℕ,Nat.card A=2^n:=by
  have h:IsPGroup 2 (Multiplicative A):=fun a=>⟨e,congrArg Multiplicative.ofAdd (R.killed a.toAdd)⟩
  have q:=IsPGroup.iff_card.mp h
  exact q

theorem line_element (R:Mode A e) [Finite A] [Nontrivial A] :
    ∃a:A,a≠0 ∧ a∈fixed R ∧ a+a=0:=by
  have hp:IsPGroup 2 R.raw.range:=by
    obtain ⟨H,hH,h⟩:=R.level
    obtain ⟨n,hn⟩:=hH.high
    rintro ⟨u,g,rfl⟩
    refine ⟨n,?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    change R.raw g^(2^n:ℕ)=1
    rw [←map_pow]
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    exact h _ (hn g)
  have hd:2∣Nat.card A:=by
    obtain ⟨n,hn⟩:=card_power R
    have h:1<Nat.card A:=Finite.one_lt_card
    rw [hn] at h ⊢
    exact dvd_pow_self _ (by intro he;rw [he,pow_zero] at h;omega)
  letI : MulAction R.raw.range A:={
    smul:=fun g=>g.val.toAdd
    one_smul:=fun _=>rfl
    mul_smul:=fun _ _ _=>rfl }
  have hf:(0:A)∈MulAction.fixedPoints R.raw.range A:=fun g=>map_zero g.val.toAdd
  obtain ⟨x,hx,hx'⟩:=hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd hf
  have hx'' : x∈fixed R:=fun g=>hx ⟨R.raw g,g,rfl⟩
  have hn:∃n:ℕ,(2:ℕ)^n • x=0:=⟨e,R.killed x⟩
  generalize hu:Nat.find hn=n
  have ho:(2:ℕ)^n • x=0:=hu ▸ Nat.find_spec hn
  cases n with
  | zero=>simp at ho;exact (hx' ho.symm).elim
  | succ n=>
    refine ⟨(2:ℕ)^n • x,Nat.find_min hn (by omega),?_,?_⟩
    · intro g
      rw [map_nsmul,show R.run g x=x from hx'' g]
    rw [pow_succ',mul_smul,two_smul] at ho
    exact ho

structure Step (P:Pair R S) (Q:Pair T W) where
  line : Scalar→+A
  proj : A→+C
  pick : D→+B
  side : B→+Scalar
  line_inj : Function.Injective line
  pick_inj : Function.Injective pick
  proj_onto : Function.Surjective proj
  side_onto : Function.Surjective side
  ker_proj : ∀x,proj x=0↔∃a,line a=x
  ker_side : ∀y,side y=0↔∃b,pick b=y
  line_eq : ∀g a,R.run g (line a)=line a
  side_eq : ∀g b,side (S.run g b)=side b
  proj_eq : ∀g x,proj (R.run g x)=T.run g (proj x)
  pick_eq : ∀g y,pick (W.run g y)=S.run g (pick y)
  agree : ∀x y,P.eval x (pick y)=Q.eval (proj x) y
  value : ∀a y,P.eval (line a) y=light (a*side y)

def small_line (a:A) (ha:a+a=0) : Scalar →+ A where
  toFun b:=if b=0 then 0 else a
  map_zero':=ite_eq_left rfl
  map_add':=by
    intro b c
    rcases (by decide:∀x:Scalar,x=0 ∨ x=1) b with h|h <;>
      rcases (by decide:∀x:Scalar,x=0 ∨ x=1) c with j|j <;>
      simp [h,j,show (1:Scalar)+1=0 by decide,ha]

lemma line_side (P:Pair R S) (a:A) (h:a≠0) (ha:a∈fixed R) (hb:a+a=0) :
    ∃s:B→+Scalar,Function.Surjective s ∧ (∀g y,s (S.run g y)=s y) ∧
      ∀b y,P.eval (small_line a hb b) y=light (b*s y):=by
  let z:B→Scalar:=fun y=>decode (P.eval a y).toMul
  have hz (y:B) : light (z y)=P.eval a y:=by
    apply from_light
    rw [two_smul,←P.add,hb,P.zero]
  let u:B→+Scalar:={
    toFun:=z
    map_zero':=light_inj (by rw [hz,map_zero,map_zero])
    map_add':=fun x y=>light_inj (by rw [hz,map_add light,hz,hz,map_add]) }
  have hv (y:B):light (u y)=P.eval a y:=hz _
  refine ⟨u,?_,?_,?_⟩
  · have hy:∃y:B,u y≠0:=by
      by_contra! hh
      exact h (P.left _ fun y=>by rw [←hv,hh,map_zero])
    obtain ⟨y,hy⟩:=hy
    intro b
    rcases (by decide:∀x:Scalar,x=0 ∨ x=1) b with he|he
    · exact ⟨0,(map_zero _).trans he.symm⟩
    exact ⟨y,(((by decide:∀x:Scalar,x=0 ∨ x=1) _).resolve_left hy).trans he.symm⟩
  · intro g y
    apply light_inj
    rw [hv,←light_fix g (u y),hv,←P.commute,show R.run g a=a from ha g]
  intro b y
  rcases (by decide:∀x:Scalar,x=0 ∨ x=1) b with he|he
  · rw [he,map_zero,P.zero,zero_mul,map_zero]
  rw [he,one_mul,hv]
  simp [small_line]

theorem factor_eval (P:Pair R S) {l:Scalar→+A} {s:B→+Scalar}
    (hs:Function.Surjective s) (hv:∀b y,P.eval (l b) y=light (b*s y))
    (x:A) (hx:∀y:B,s y=0→P.eval x y=0) : x∈l.range:=by
  obtain ⟨y,hy⟩:=hs 1
  have ht:(2:ℕ) • P.eval x y=0:=by
    rw [two_smul,←map_add]
    apply hx
    rw [map_add,hy]
    decide
  let u:=decode (P.eval x y).toMul
  have hu:light u=P.eval x y:=from_light ht
  refine ⟨u,sub_eq_zero.mp (P.left _ ?_)⟩
  intro w
  rw [P.sub,hv]
  rcases (by decide:∀x:Scalar,x=0 ∨ x=1) (s w) with he|he
  · rw [he,hx w he,mul_zero,map_zero,sub_zero]
  have ha:=hx (y-w) (by rw [map_sub,hy,he,sub_self])
  rwa [he,mul_one,hu,←map_sub]

def sub_run (S:Mode B e) {s:B→+Scalar} (hs:∀g y,s (S.run g y)=s y) :
    Mode s.ker e:=
  let f:G→s.ker→+s.ker:=fun g=> {
      toFun:=fun y=>⟨S.run g y.val,show s (S.run g y.val)=0 by rw [hs];exact y.property⟩
      map_zero':=Subtype.ext (map_zero _)
      map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
  Mode.of_family e f (fun g=>(S.near g).mono fun f' hf=>AddMonoidHom.ext fun y=>
      Subtype.ext (DFunLike.congr_fun hf y.val))
    (fun y=>Subtype.ext (id_run S y.val)) (fun g h y=>Subtype.ext (mul_run S g h y.val))
    (fun y=>Subtype.ext (S.killed y.val)) (by
      obtain ⟨H,h,hf⟩:=S.level
      exact ⟨H,h,fun g hg y=>Subtype.ext (hf g hg y.val)⟩)

def quot_run (R:Mode A e) {l:Scalar→+A} (hl:∀g b,R.run g (l b)=l b) :
    Mode (A ⧸ l.range) e:=
  let r:=QuotientAddGroup.mk' l.range
  let f:G→(A ⧸ l.range)→+(A ⧸ l.range):=fun g=>
    QuotientAddGroup.map l.range l.range (R.run g).toAddMonoidHom (by
      rintro _ ⟨b,rfl⟩
      exact ⟨b,(hl g b).symm⟩)
  Mode.of_family e f (by
    intro g
    filter_upwards [R.near g] with j hj
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
    exact congrArg r (DFunLike.congr_fun hj a))
    (by
      intro x
      obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      exact congrArg r (id_run R a))
    (by
      intro g h x
      obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      exact congrArg r (mul_run R g h a))
    (by
      intro x
      obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      rw [←map_nsmul,R.killed,map_zero])
    (by
      obtain ⟨H,h,hf⟩:=R.level
      refine ⟨H,h,fun g hg x=>?_⟩
      obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      exact congrArg r (hf g hg a))

structure DescentStep (P:Pair R S) where
  C : Type
  D : Type
  [ac : AddCommGroup C]
  [ad : AddCommGroup D]
  [fc : Finite C]
  [fd : Finite D]
  lifted : Mode C e
  reduced : Mode D e
  pair : Pair lifted reduced
  tower : Step P pair

attribute [instance] DescentStep.ac DescentStep.ad DescentStep.fc DescentStep.fd

theorem descend [Finite A] [Finite B] [Nontrivial A] (P:Pair R S) :
    Nonempty (DescentStep P):=by
  obtain ⟨a,h,ha,hb⟩:=line_element R
  let l:=small_line a hb
  have hl:∀g b,R.run g (l b)=l b:=by
    intro g b
    simp only [l,small_line,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split
    · exact map_zero _
    exact ha g
  obtain ⟨s,hs,hg,hv⟩:=line_side P a h ha hb
  let T:=quot_run R hl
  let W:=sub_run S hg
  let p:=QuotientAddGroup.mk' l.range
  let f:A→+s.ker→+OmegaAdd:= {
    toFun:=fun x=>(P.eval x).comp s.ker.subtype
    map_zero':=AddMonoidHom.ext fun _=>P.zero _
    map_add':=fun x y=>AddMonoidHom.ext fun _=>P.add _ _ _ }
  let q:(A ⧸ l.range)→+s.ker→+OmegaAdd:=
    QuotientAddGroup.lift l.range f (by
      rintro _ ⟨b,rfl⟩
      apply (AddMonoidHom.mem_ker).mpr
      apply AddMonoidHom.ext
      intro y
      change P.eval (l b) y.val=0
      rw [hv,show s y.val=0 from y.property,mul_zero,map_zero])
  have hq (x:A) (y:s.ker) : P.eval x y.val=q (p x) y:=rfl
  let Q:Pair T W:={
    eval:=q
    commute:=by
      intro g x y
      obtain ⟨u,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      exact P.commute g u y.val
    left:=by
      intro x h'
      obtain ⟨u,rfl⟩:=QuotientAddGroup.mk'_surjective l.range x
      exact (QuotientAddGroup.eq_zero_iff u).mpr
        (factor_eval P (l:=l) hs hv u fun y hy=>h' ⟨y,hy⟩)
    right:=fun y h'=>Subtype.ext (P.right y.val fun x=>h' (p x)) }
  refine ⟨{
    C:=A ⧸ l.range
    D:=s.ker
    lifted:=T
    reduced:=W
    pair:=Q
    tower:=⟨l,p,s.ker.subtype,s,?_,fun _ _ h'=>Subtype.ext h',QuotientAddGroup.mk'_surjective _,
      hs,fun x=>QuotientAddGroup.eq_zero_iff x,?_,hl,hg,fun _ _=>rfl,fun _ _=>rfl,hq,hv⟩ }⟩
  · intro u v hu
    by_cases hz:u-v=0
    · exact sub_eq_zero.mp hz
    have hh:l (u-v)=0:=by rw [map_sub,hu,sub_self]
    have h₁:l (u-v)=a:=ite_eq_right hz
    exact (h (h₁.symm.trans hh)).elim
  intro y
  exact ⟨fun hy=>⟨⟨y,hy⟩,rfl⟩,by rintro ⟨u,rfl⟩;exact u.property⟩

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
