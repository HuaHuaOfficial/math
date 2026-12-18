import ReceiverDuoLine

/-! A two-group step by actual cochains at the rational dyadic place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil Descent
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
variable {A B C D:Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {e:ℕ} {R:Mode A e} {S:Mode B e} {T:Mode C e} {W:Mode D e}
    {P:Pair R S} {Q:Pair T W}

lemma lift_near {π:A→+B} (hp:Function.Surjective π) {x:G→B} (hx:Loc x) :
    ∃f:G→A,Loc f ∧ (∀g,π (f g)=x g) ∧ ∀g,x g=0→f g=0:=by
  choose p h using hp
  let u:B→A:=fun b=>if b=0 then 0 else p b
  refine ⟨u ∘ x,fun g=>(hx g).mono fun j hj=>congrArg u hj,?_,?_⟩
  · intro g
    by_cases hz:x g=0 <;> simp [u,h,hz]
  intro g hg
  simp [u,hg]

lemma near_inj {X:Type} [TopologicalSpace X] {u:X→A} {v:A→B}
    (h:Function.Injective v) (hu:Loc (v ∘ u)) : Loc u:=
  fun g=>(hu g).mono fun _ hj=>h hj

lemma Two.admits {q:Local.Fn} {i:Scalar→+A} (hi:Function.Injective i)
    (hf:∀g x,R.run g (i x)=i x)
    (hc:Two R (fun g f=>i (q g f))) : Local.Admits q:=by
  obtain ⟨H,hH,hg⟩:=hc.level
  refine ⟨near_inj hi hc.near,?_,H,hH.visible,hH.stable,hH.number,?_⟩
  · intro g f j
    apply hi
    have h:=hc.add g f j
    rwa [map_add,map_add,←hf g (q f j)]
  intro g hg' f hf'
  exact hi ((hg g hg' f hf').trans (map_zero i).symm)

lemma One.push {π:A→+B} (h:∀g y,π (R.run g y)=S.run g (π y))
    {x:G→A} (hx:One R x) : One S (π ∘ x):=by
  refine ⟨fun g=>(hx.near g).mono fun j hj=>congrArg π hj,?_⟩
  intro g f
  simp only [Function.comp_apply,hx.add,map_add,h]

lemma One.pull {π:A→+B} (hi:Function.Injective π)
    (h:∀g y,π (R.run g y)=S.run g (π y))
    {x:G→A} (hx:One S (π ∘ x)) : One R x:=by
  refine ⟨near_inj hi hx.near,?_⟩
  intro g f
  apply hi
  rw [map_add,h]
  exact hx.add g f

lemma Two.push {π:A→+B} (h:∀g y,π (R.run g y)=S.run g (π y))
    {x:G→G→A} (hx:Two R x) : Two S (fun g f=>π (x g f)):=by
  obtain ⟨H,hH,h'⟩:=hx.level
  refine ⟨fun g=>(hx.near g).mono fun j hj=>congrArg π hj,?_,H,hH,?_⟩
  · intro g f j
    rw [←map_add,hx.add,map_add,h]
  intro g hg f hf
  exact (congrArg π (h' g hg f hf)).trans (map_zero _)

lemma Two.pull {π:A→+B} (hi:Function.Injective π)
    (h:∀g y,π (R.run g y)=S.run g (π y))
    {x:G→G→A} (hx:Two S (fun g f=>π (x g f))) : Two R x:=by
  obtain ⟨H,hH,h'⟩:=hx.level
  refine ⟨near_inj hi hx.near,?_,H,hH,?_⟩
  · intro g f j
    apply hi
    rw [map_add,map_add,h]
    exact hx.add g f j
  intro g hg f hf
  exact hi ((h' g hg f hf).trans (map_zero _).symm)

lemma Solved.sub {x y:G→G→A} (hx:Solved R x) (hy:Solved R y) : Solved R (x-y):=by
  obtain ⟨a,ha,h⟩:=hx
  obtain ⟨b,hb,h'⟩:=hy
  refine ⟨a-b,fun g=>((ha g).and (hb g)).mono fun j h=>congrArg₂ (·-·) h.1 h.2,?_⟩
  intro g f
  simp only [Pi.sub_apply,h,h',defect,map_sub]
  abel

lemma Solved.zero (R:Mode A e):Solved R 0:=
  ⟨0,fun _=>Eventually.of_forall fun _=>rfl,fun g f=>by simp [defect]⟩

lemma Solved.add {x y:G→G→A} (hx:Solved R x) (hy:Solved R y) : Solved R (x+y):=by
  simpa using hx.sub ((Solved.zero R).sub hy)

lemma Solved.shift {x y:G→G→A} (hx:Solved R (x-y)) (hy:Solved R y) : Solved R x:=by
  simpa using hx.add hy

lemma Solved.compose {π:A→+B} (h:∀g y,π (R.run g y)=S.run g (π y))
    {x:G→G→A} (hx:Solved R x) : Solved S (fun g f=>π (x g f)):=by
  obtain ⟨b,hb,hu⟩:=hx
  refine ⟨π ∘ b,fun g=>(hb g).mono fun j hj=>congrArg π hj,?_⟩
  intro g f
  simp only [hu,defect,Function.comp_apply,map_sub,map_add,h]

lemma Solved.of_line {q:Local.Fn} {i:Scalar→+A} (hf:∀g x,R.run g (i x)=i x)
    (hq:SplitOn ⊤ q) : Solved R (fun g f=>i (q g f)):=by
  obtain ⟨b,hb,hu⟩:=hq
  refine ⟨i ∘ b,fun g=>(hb g).mono fun j hj=>congrArg i hj,?_⟩
  intro g f
  change i (q g f)=_
  rw [hu g trivial f trivial,map_sub,map_add,defect,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,hf]

def Second (P:Pair R S) : Prop :=
  ∀c:G→G→A, Two R c→(∀y∈fixed S,neutral e (fun g f=>P.eval (c g f) y))→Solved R c

def First (P:Pair R S) : Prop :=
  ∀x:G→A,One R x→(∀y:G→B,One S y→neutral e (P.cup x y))→Exact R x

lemma First.flipped (h:First P.flip) {y:G→B} (hy:One S y)
    (ho:∀x:G→A,One R x→neutral e (P.cup x y)) : Exact S y:=by
  apply h _ hy
  intro x hx
  simpa using (P.turn hx hy).sub (ho x hx)

namespace Step
variable (s:Step P Q)
include s

lemma proj_line (b:Scalar) : s.proj (s.line b)=0:=(s.ker_proj _).mpr ⟨b,rfl⟩
lemma side_pick (u:D) : s.side (s.pick u)=0:=(s.ker_side _).mpr ⟨u,rfl⟩

lemma fixed_pick {y:D} (h:y∈fixed W) : s.pick y∈fixed S:=by
  intro g
  rw [←s.pick_eq,show W.run g y=y from h g]

lemma fixed_proj {a:A} (h:a∈fixed R) : s.proj a∈fixed T:=by
  intro g
  rw [←s.proj_eq,show R.run g a=a from h g]

lemma projected_cup (x:G→A) (y:G→D) :
    P.cup x (s.pick ∘ y)=Q.cup (s.proj ∘ x) y:=by
  funext g f
  simp only [Pair.cup,Function.comp_apply,←s.pick_eq,s.agree]

lemma pull_line {q:G→Scalar} (h:One R (s.line ∘ q)) : CharOn ⊤ q:=by
  refine ⟨near_inj s.line_inj h.near,?_⟩
  intro g _ f _
  apply s.line_inj
  rw [map_add,←s.line_eq g (q f)]
  exact h.add g f

lemma push_line {q:G→Scalar} (h:CharOn ⊤ q) : One R (s.line ∘ q):=by
  refine ⟨fun g=>(h.1 g).mono fun _ he=>congrArg s.line he,?_⟩
  intro g f
  simp only [Function.comp_apply,h.2 g trivial f trivial,map_add,s.line_eq]

lemma close_ker (x:G→A) (hx:One R x) (he:Exact T (s.proj ∘ x)) :
    ∃a:A,∃q:G→Scalar,CharOn ⊤ q ∧ s.line ∘ q=x-point R a:=by
  obtain ⟨b,hb⟩:=he
  obtain ⟨a,rfl⟩:=s.proj_onto b
  have h (g:G):∃u:Scalar,s.line u=(x-point R a) g:=by
    apply (s.ker_proj _).mp
    rw [Pi.sub_apply,map_sub,point,map_sub,s.proj_eq,sub_eq_zero]
    exact hb g
  choose q hq using h
  have h':s.line ∘ q=x-point R a:=funext hq
  exact ⟨a,q,s.pull_line (h'.symm ▸ hx.sub (from_point R a)),h'⟩

lemma obstruction (x:G→C) (hx:One T x) :
    ∃f:G→A,∃q:Local.Fn, Loc f ∧ s.proj ∘ f=x ∧ Local.Admits q ∧
      (fun g h=>s.line (q g h))=defect R f:=by
  obtain ⟨f,hf,hp,hz⟩:=lift_near s.proj_onto hx.near
  obtain ⟨H,hH,hx'⟩:=hx.level
  have hh:=defect_cycle hf hH (fun g hg=>hz g (hx' g hg)) R
  have hz' (g h:G) : ∃u:Scalar,s.line u=defect R f g h:=by
    apply (s.ker_proj _).mp
    rw [defect,map_sub,map_add,s.proj_eq,hp,hp,hp,hx.add,sub_self]
  choose q hq using hz'
  have hq':(fun g h=>s.line (q g h))=defect R f:=funext fun g=>funext (hq g)
  exact ⟨f,q,hf,funext hp,Two.admits s.line_inj s.line_eq (hq'.symm ▸ hh),hq'⟩

/-- Failure of a fixed parity-one vector is detected by the obstruction
of a lifted one-cocycle of the smaller module. -/
lemma missing (hi:First Q.flip) (h:¬∃y∈fixed S,s.side y=1) :
    ∃x:G→C,One T x ∧ ∃f:G→A,∃q:Local.Fn, Loc f ∧ s.proj ∘ f=x ∧ Local.Admits q ∧
      (fun g h=>s.line (q g h))=defect R f ∧ ¬SplitOn ⊤ q:=by
  obtain ⟨b,hb⟩:=s.side_onto 1
  have hh (g:G) : ∃v:D,s.pick v=point S b g:=by
    apply (s.ker_side _).mp
    rw [point,map_sub,s.side_eq,sub_self]
  choose z hz using hh
  have hz':s.pick ∘ z=point S b:=funext hz
  have hu:One W z:=One.pull s.pick_inj s.pick_eq (hz'.symm ▸ from_point S b)
  have hn:¬Exact W z:=by
    rintro ⟨v,hv⟩
    apply h
    refine ⟨b-s.pick v,?_,by rw [map_sub,hb,s.side_pick,sub_zero]⟩
    intro g
    have he:=hz g
    rw [hv,point,map_sub,s.pick_eq,point] at he
    rw [map_sub]
    rw [←sub_eq_zero,sub_sub_sub_comm,←he,sub_self]
  have he:∃x:G→C,One T x ∧ ¬neutral e (Q.cup x z):=by
    by_contra! hs
    exact hn (First.flipped hi hu hs)
  obtain ⟨x,hx,hx'⟩:=he
  obtain ⟨f,q,hf,hp,hq,hd⟩:=s.obstruction x hx
  refine ⟨x,hx,f,q,hf,hp,hq,hd,?_⟩
  intro hr
  have hlink:=P.connect hf b
  rw [←hz',s.projected_cup,hp] at hlink
  have heq : (fun g f'=>P.eval (defect R f g f') (S.run (g*f') b))=
      (fun g f'=>light (q g f')):=by
    funext g f'
    rw [←hd,s.value,s.side_eq,hb,mul_one]
  rw [heq] at hlink
  have hk:0<e:=by
    by_contra! h0
    have he0:e=0:=Nat.eq_zero_of_le_zero h0
    have ht:=S.killed b
    rw [he0,pow_zero,one_smul] at ht
    rw [ht,map_zero] at hb
    exact zero_ne_one hb
  exact hx' (by simpa using ((neutral_light hk).mpr hr).sub hlink)

lemma zero_parity {q:Local.Fn} (hi:First Q.flip)
    (hq:Local.Admits q)
    (he:∀y∈fixed S,neutral e (fun g f=>P.eval (s.line (q g f)) y)) :
    Solved R (fun g f=>s.line (q g f)):=by
  by_cases hr:SplitOn ⊤ q
  · exact Solved.of_line s.line_eq hr
  by_cases h:∃y∈fixed S,s.side y=1
  · obtain ⟨y,hf,hy⟩:=h
    have h':=he y hf
    simp only [s.value,hy,mul_one] at h'
    have hk:0<e:=by
      by_contra! h0
      have ht:=S.killed y
      rw [Nat.eq_zero_of_le_zero h0,pow_zero,one_smul] at ht
      rw [ht,map_zero] at hy
      exact zero_ne_one hy
    exact (hr ((neutral_light hk).mp h')).elim
  obtain ⟨_,_,f,b,hf,_,hb,hd,hn⟩:=s.missing hi h
  have hu:Solved R (fun g j=>s.line (b g j)):=⟨f,hf,fun g j=>congrFun (congrFun hd g) j⟩
  apply Solved.shift (y:=fun g j=>s.line (b g j)) _ hu
  have he':=Solved.of_line s.line_eq (Local.two_labels q b hq hb hr hn)
  simp only [map_sub] at he'
  exact he'

theorem second (hi:First Q.flip) (hv:Second Q) : Second P:=by
  intro c hc hu
  have hp:Solved T (fun g f=>s.proj (c g f)):=by
    refine hv _ (hc.push s.proj_eq) ?_
    intro y hy
    simpa only [s.agree] using hu _ (s.fixed_pick hy)
  obtain ⟨b,hb,h⟩:=hp
  obtain ⟨f,hf,hp,hz⟩:=lift_near s.proj_onto hb
  obtain ⟨H,hH,hc'⟩:=hc.level
  obtain ⟨J,hJ,hb'⟩:=zero_on hb hH (R:=T)
    (fun g hg j hj=>(h g j).symm.trans ((congrArg s.proj (hc' g hg j hj)).trans (map_zero _)))
  have h₁:=defect_cycle hf hJ (fun g hg=>hz _ (hb' g hg)) R
  have h₂ (g j:G):∃u:Scalar,s.line u=(c-defect R f) g j:=by
    apply (s.ker_proj _).mp
    have hh:s.proj (c g j)=defect T b g j:=h g j
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,defect,map_sub,map_add,s.proj_eq,hp,hp,hp,hh,
      defect,sub_self]
  choose q hq using h₂
  have ht:(fun g j=>s.line (q g j))=c-defect R f:=funext fun g=>funext (hq g)
  have hd:Solved R (defect R f):=⟨f,hf,fun _ _=>rfl⟩
  apply Solved.shift _ hd
  rw [←ht]
  refine s.zero_parity hi (Two.admits s.line_inj s.line_eq (ht.symm ▸ hc.minus h₁)) ?_
  intro y hy
  have hw:=(hu _ hy).sub (P.eval_solved hd y hy)
  simp only [hq,Pi.sub_apply,P.sub]
  exact hw

lemma connect_character (v:G→Scalar) (hv:CharOn ⊤ v)
    (hi:Second Q.flip)
    (ht:∀a:A,∀w:G→Scalar,s.line ∘ w=point R a→test w v=0) :
    ∃y:G→B,One S y ∧ s.side ∘ y=v:=by
  obtain ⟨j,hj,hp,hz⟩:=lift_near s.side_onto hv.1
  have hd (g h:G) : ∃z:D,s.pick z=defect S j g h:=by
    apply (s.ker_side _).mp
    rw [defect,map_sub,map_add,s.side_eq,hp,hp,hp,hv.2 g trivial h trivial,sub_self]
  choose c hc using hd
  have eq:(fun g h=>s.pick (c g h))=defect S j:=funext fun g=>funext (hc g)
  obtain ⟨H,hH,hg⟩:=(s.push_line hv).level
  have hu (g:G) (h:g∈H) : j g=0:=
    hz g (s.line_inj ((hg g h).trans (map_zero _).symm))
  have he:Two W c:=Two.pull s.pick_inj s.pick_eq
    (eq.symm ▸ defect_cycle hj hH hu S)
  have hs:Solved W c:=by
    refine hi c he ?_
    intro a ha
    obtain ⟨x,rfl⟩:=s.proj_onto a
    have hx (g:G):∃u:Scalar,s.line u=point R x g:=by
      apply (s.ker_proj _).mp
      rw [point,map_sub,s.proj_eq,show T.run g (s.proj x)=s.proj x from ha g,sub_self]
    choose w hw using hx
    have hw':s.line ∘ w=point R x:=funext hw
    have hw'':CharOn ⊤ w:=s.pull_line (hw'.symm ▸ from_point R x)
    have h0:0<e:=by
      by_contra! h0
      have hh:=R.killed (s.line 1)
      rw [show (2:ℕ)^e=1 by rw [Nat.eq_zero_of_le_zero h0,pow_zero],one_smul] at hh
      exact one_ne_zero (s.line_inj (hh.trans (map_zero _).symm))
    have hq:neutral e (P.flip.cup j (point R x)):=by
      have ht':test v w=0:=by rw [test_flip hv hw'',ht x w hw']
      have hh:= (neutral_light h0).mpr (test_zero.mp ht')
      have heq:P.flip.cup j (point R x)=(fun g f=>light (Local.sym v w g f)):=by
        funext g f
        change P.eval (R.run g (point R x f)) (j g)=light (v g*w f)
        rw [←hw,s.line_eq,s.value,hp,mul_comm]
      exact heq.symm ▸ hh
    have hh:=(P.flip.connect hj x).shift hq
    have heq:(fun g f=>P.flip.eval (defect S j g f) (R.run (g*f) x))=
        (fun g f=>Q.flip.eval (c g f) (s.proj x)):=by
      funext g f
      change P.eval (R.run (g*f) x) (defect S j g f)=Q.eval (s.proj x) (c g f)
      rw [←hc,s.agree,s.proj_eq,show T.run (g*f) (s.proj x)=s.proj x from ha _]
    exact heq ▸ hh
  obtain ⟨b,hb,he'⟩:=hs
  refine ⟨j-(s.pick ∘ b),⟨?_,?_⟩,?_⟩
  · intro g
    exact ((hj g).and (hb g)).mono fun f h=>congrArg₂ (fun u w=>u-s.pick w) h.1 h.2
  · intro g f
    have h:=hc g f
    rw [he',defect,map_sub,map_add,s.pick_eq,defect] at h
    simp only [Pi.sub_apply,Function.comp_apply,map_sub]
    calc
      _ = j g + S.run g (j f) - (j g+S.run g (j f)-j (g*f)) - s.pick (b (g*f)) := by abel
      _ = _ :=by rw [←h];abel
  funext g
  rw [Function.comp_apply,Pi.sub_apply,Function.comp_apply,map_sub,s.side_pick,hp,sub_zero]

def old : AddSubgroup (G→Scalar) where
  carrier:={q|∃a:A,s.line ∘ q=point R a}
  zero_mem':=by
    refine ⟨0,?_⟩
    funext g
    simp [point]
  add_mem':=by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,?_⟩
    funext g
    rw [Function.comp_apply,Pi.add_apply,map_add,show s.line (a g)=_ from congrFun hx g,
      show s.line (b g)=_ from congrFun hy g,point,point,point,map_add]
    abel
  neg_mem':=by
    rintro a ⟨x,hx⟩
    refine ⟨-x,?_⟩
    funext g
    rw [Function.comp_apply,Pi.neg_apply,map_neg,show s.line (a g)=_ from congrFun hx g,
      point,point,map_neg]
    abel

lemma old_bits : s.old≤bits:=by
  rintro q ⟨x,hx⟩
  apply s.pull_line
  rw [hx]
  exact from_point R _

theorem first (hi:First Q) (hv:Second Q.flip) : First P:=by
  intro x hx ht
  have he:Exact T (s.proj ∘ x):=by
    refine hi _ (hx.push s.proj_eq) ?_
    intro y hy
    rw [←s.projected_cup]
    exact ht _ (hy.push s.pick_eq)
  obtain ⟨a,q,hq,h⟩:=s.close_ker x hx he
  have hm:q∈s.old:=by
    by_contra hn
    obtain ⟨w,hw,hw',hzero⟩:=avoid s.old s.old_bits q hq hn
    obtain ⟨y,hy,hsy⟩:=s.connect_character w hw hv
      (fun a b hb=>hzero _ ⟨a,hb⟩)
    have hv':neutral e (P.cup (s.line ∘ q) y):=by
      rw [h,P.sub_left]
      exact (ht y hy).sub (P.exact_left ⟨a,fun _=>rfl⟩ hy)
    have heq:P.cup (s.line ∘ q) y=(fun g f=>light (Local.sym q w g f)):=by
      funext g f
      change P.eval (s.line (q g)) (S.run g (y f))=light (q g*w f)
      rw [s.value,s.side_eq,show s.side (y f)=w f from congrFun hsy f]
    have h0:0<e:=by
      by_contra! h0
      have hh:=R.killed (s.line 1)
      rw [show (2:ℕ)^e=1 by rw [Nat.eq_zero_of_le_zero h0,pow_zero],one_smul] at hh
      exact one_ne_zero (s.line_inj (hh.trans (map_zero _).symm))
    rw [heq,neutral_light h0] at hv'
    exact one_ne_zero (hw'.symm.trans (test_zero.mpr hv'))
  obtain ⟨b,hb⟩:=hm
  refine ⟨b+a,fun g=>?_⟩
  have hu:=congrFun (hb.symm.trans h) g
  rw [Pi.sub_apply] at hu
  rw [point,map_add,←sub_add_sub_comm]
  exact (eq_sub_iff_add_eq.mp hu).symm

end Step
#print axioms Two.admits
#print axioms Step.obstruction
#print axioms Step.missing
#print axioms Step.second
#print axioms Step.connect_character
#print axioms Step.first
end DotsCurve.Tower.Binary.Duo
end

/-! A two-group step by actual cochains at the rational dyadic place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DotsCurve.Tower.Binary.Duo
open AstraSelmer Filter DotsWeil Descent
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
variable {A B C D:Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {e:ℕ} {R:Mode A e} {S:Mode B e} {T:Mode C e} {W:Mode D e}
    {P:Pair R S} {Q:Pair T W}

/-- Here cocycles have *not* been divided by principal cocycles. -/
def cycles (R:Mode A e) : AddSubgroup (G→A) where
  carrier:={x|One R x}
  zero_mem':=zero_one R
  add_mem':=fun h u=>One.added h u
  neg_mem':=fun h=>by simpa using (zero_one R).sub h

def Meter (P:Pair R S) : Prop:=
  Finite (cycles R) ∧ Nat.card (cycles R) ≤ (Nat.card A)^2 * Nat.card (fixed S)

def Good (P:Pair R S) : Prop:=First P ∧ Second P ∧ Meter P

lemma card_zero [Subsingleton A] [Finite B] (P:Pair R S) : Good P:=by
  haveI : Subsingleton (cycles R):=inferInstanceAs (Subsingleton (Subtype _))
  haveI : Finite (cycles R):=Finite.of_subsingleton
  refine ⟨fun x _ _=>⟨0,fun _=>Subsingleton.elim _ _⟩,?_,inferInstance,?_⟩
  · intro c _ _
    exact ⟨0,fun _=>Eventually.of_forall fun _=>rfl,fun _ _=>Subsingleton.elim _ _⟩
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') Nat.card_pos.ne')

namespace Step
variable (s:Step P Q)
include s

theorem card_proj : Nat.card A=2*Nat.card C:=by
  let f:Scalar→s.proj.ker:=fun a=>⟨s.line a,s.proj_line a⟩
  have hf:Function.Bijective f:=⟨fun _ _ h=>s.line_inj (congrArg Subtype.val h),by
    intro x
    obtain ⟨a,h⟩:=(s.ker_proj _).mp x.property
    exact ⟨a,Subtype.ext h⟩⟩
  have h:=AddSubgroup.card_ker_mul_card_of_surjective s.proj_onto
  rw [←h,←Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,ZMod.card]

theorem card_pick : Nat.card B=2*Nat.card D:=by
  let f:D→s.side.ker:=fun a=>⟨s.pick a,s.side_pick a⟩
  have hf:Function.Bijective f:=⟨fun _ _ h=>s.pick_inj (congrArg Subtype.val h),by
    intro x
    obtain ⟨a,h⟩:=(s.ker_side _).mp x.property
    exact ⟨a,Subtype.ext h⟩⟩
  have h:=AddSubgroup.card_ker_mul_card_of_surjective s.side_onto
  rw [←h,←Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card (α:=Scalar),
    ZMod.card,mul_comm]

def route : cycles R→+cycles T where
  toFun x:=⟨s.proj ∘ x.val,One.push s.proj_eq x.property⟩
  map_zero':=Subtype.ext (funext fun _=>map_zero s.proj)
  map_add' x y:=Subtype.ext (funext fun j=>map_add s.proj _ _)

theorem thin : Finite s.route.ker ∧ Nat.card s.route.ker≤8:=by
  let f:bits→s.route.ker:=fun q=>⟨⟨s.line ∘ q.val,s.push_line q.property⟩,
    Subtype.ext (funext fun j=>s.proj_line (q.val j))⟩
  have hf:Function.Surjective f:=by
    intro x
    have h (g:G):∃a:Scalar,s.line a=x.val.val g:=by
      apply (s.ker_proj _).mp
      exact congrFun (congrArg (fun z:cycles T=>z.val)
        (show s.route x.val=0 from x.property)) g
    choose q hq using h
    have hq':s.line ∘ q=x.val.val:=funext hq
    refine ⟨⟨q,s.pull_line ?_⟩,Subtype.ext (Subtype.ext hq')⟩
    rw [hq']
    exact x.val.property
  exact ⟨Finite.of_surjective f hf,(Nat.card_le_card_of_surjective f hf).trans bits_size⟩

lemma fixed_base [Finite B] : Nat.card (fixed W)≤Nat.card (fixed S):=
  Nat.card_le_card_of_injective
    (fun y:fixed W=>(⟨s.pick y.val,s.fixed_pick y.property⟩:fixed S))
    (fun _ _ h=>Subtype.ext (s.pick_inj (congrArg Subtype.val h)))

lemma larger [Finite B] (h:∃y∈fixed S,s.side y=1) :
    2*Nat.card (fixed W)≤Nat.card (fixed S):=by
  obtain ⟨b,hb,he⟩:=h
  let t:Scalar→B:=fun i=>if i=0 then 0 else b
  have ht (i:Scalar) : t i∈fixed S:=by
    dsimp only [t]
    split
    · exact (fixed S).zero_mem
    exact hb
  have hp (i:Scalar):s.side (t i)=i:=by
    rcases (by decide:∀u:Scalar,u=0 ∨ u=1) i with h|h <;> simp [t,h,he]
  let f:Scalar×fixed W→fixed S:=fun x=>⟨t x.1+s.pick x.2.val,
    (fixed S).add_mem (ht x.1) (s.fixed_pick x.2.property)⟩
  have hin:Function.Injective f:=by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have heq:t i+s.pick u.val=t j+s.pick v.val:=congrArg Subtype.val h
    have hi:=congrArg s.side heq
    rw [map_add,map_add,s.side_pick,s.side_pick,hp,hp,add_zero,add_zero] at hi
    subst j
    exact Prod.ext rfl (Subtype.ext (s.pick_inj (add_left_cancel heq)))
  have H:=Nat.card_le_card_of_injective _ hin
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=Scalar),ZMod.card] at H

lemma proper (hi:First Q.flip) (h:¬∃y∈fixed S,s.side y=1) : s.route.range≠⊤:=by
  obtain ⟨x,hx,f,q,hf,hp,hq,hd,hn⟩:=s.missing hi h
  intro he
  obtain ⟨y,hy⟩:=(show (⟨x,hx⟩:cycles T)∈s.route.range from he.symm ▸ AddSubgroup.mem_top _)
  have hy':s.proj ∘ y.val=x:=congrArg Subtype.val hy
  have h₁ (g:G) : ∃u:Scalar,s.line u=(f-y.val) g:=by
    apply (s.ker_proj _).mp
    rw [Pi.sub_apply,map_sub,sub_eq_zero]
    exact congrFun (hp.trans hy'.symm) g
  choose b hb using h₁
  apply hn
  refine ⟨b,?_,?_⟩
  · intro g
    filter_upwards [hf g,(show One R y.val from y.property).near g] with i hu hv
    apply s.line_inj
    rw [hb,hb,Pi.sub_apply,Pi.sub_apply,hu,hv]
  intro g _ u _
  apply s.line_inj
  have hh:s.line (q g u)=defect R f g u:=congrFun (congrFun hd g) u
  rw [hh,map_sub,map_add,←s.line_eq g (b u),hb,hb,hb,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    map_sub,(show One R y.val from y.property).add,defect]
  abel

theorem meter [Finite B] (hi:First Q.flip) (hm:Meter Q) : Meter P:=by
  obtain ⟨hT,hb⟩:=hm
  letI:Finite (cycles T):=hT
  obtain ⟨hk,hs⟩:=s.thin
  refine ⟨(AddMonoidHom.finite_iff_finite_ker_range s.route).mpr ⟨hk,inferInstance⟩,?_⟩
  rw [←AddSubgroup.card_ker_mul_card_range s.route,s.card_proj]
  by_cases h:∃y∈fixed S,s.side y=1
  · calc
      _ ≤ 8 * ((Nat.card C)^2*Nat.card (fixed W)):=Nat.mul_le_mul hs
        ((Nat.card_le_card_of_injective _ (Subtype.val_injective :
          Function.Injective (fun x:s.route.range=>x.val))).trans hb)
      _ = (2*Nat.card C)^2*(2*Nat.card (fixed W)):=by ring
      _ ≤ _:=Nat.mul_le_mul_left _ (s.larger h)
  have he:2*Nat.card s.route.range≤Nat.card (cycles T):=by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (s.route.range.one_lt_index_of_ne_top
      (s.proper hi h))).trans_eq s.route.range.card_mul_index
  calc
    _ ≤ 8*Nat.card s.route.range:=Nat.mul_le_mul_right _ hs
    _ = 4*(2*Nat.card s.route.range):=by ring
    _ ≤ 4*((Nat.card C)^2*Nat.card (fixed W)):=Nat.mul_le_mul_left _ (he.trans hb)
    _ = (2*Nat.card C)^2*Nat.card (fixed W):=by ring
    _ ≤ _:=Nat.mul_le_mul_left _ s.fixed_base

theorem advance [Finite B] (hu:Good Q) (hv:Good Q.flip) : Good P:=
  ⟨s.first hu.1 hv.2.1,s.second hv.1 hu.2.1,s.meter hv.1 hu.2.2⟩
end Step

/-- Simultaneous induction for an ordered pair and dual pair.
In the nonsplit parity case the smaller cocycle range loses an
index-two factor exactly where the fixed subgroup does not grow. -/
theorem actual {A B:Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    {R:Mode A e} {S:Mode B e} (P:Pair R S) : Good P:=by
  by_cases hs:Subsingleton A
  · exact card_zero P
  letI : Nontrivial A:=not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨t⟩:=descend P
  have h₁:=t.tower.card_proj
  have h₂:=t.tower.card_pick
  have hh:0<Nat.card t.C:=Nat.card_pos
  have hu:=actual t.pair
  have hv:=actual t.pair.flip
  exact t.tower.advance hu hv
termination_by Nat.card A+Nat.card B
decreasing_by all_goals omega

#print axioms Step.proper
#print axioms Step.meter
#print axioms actual
end DotsCurve.Tower.Binary.Duo
