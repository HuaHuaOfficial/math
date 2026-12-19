import ReciprocalSums.LocalOperators.Core

/-! Refine any finite 2-quotient. The vertical direction
still moves at every depth inside the original kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


theorem odd_ker [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]
    {p:G→*Q} (hp:Loc p) (hq:IsPGroup 2 Q) : TopOdd G⊆p.ker := by
  intro g hg
  obtain ⟨d,hd,he⟩:=odd_nhds hg (hp 1)
  rw [map_pow,map_one] at he
  obtain ⟨n,hn⟩:=hq (p g)
  change p g=1
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←((Nat.coprime_two_right.mpr hd).pow_right n).gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one hn)

theorem twin_voice (h:Nat.card (voices G)=4) (x:G) :
    ∃a:G→*Sign,a∈voices G ∧ a x=1 ∧ ∃y,a y≠1 := by
  have bad:¬Function.Injective (fun f:voices G=>f.val x):=by
    intro hi
    have hn:=Nat.card_le_card_of_injective _ hi
    rw [h,show Nat.card Sign=2 from Nat.card_eq_fintype_card.trans (by decide)] at hn
    omega
  obtain ⟨a,b,he,hne⟩:=Function.not_injective_iff.mp bad
  refine ⟨a.val*b.val,mul_voice a.property b.property,?_,?_⟩
  · rw [MonoidHom.mul_apply,show a.val x=b.val x from he]
    exact (show ∀t:Sign,t*t=1 by decide) _
  by_contra! h
  apply hne
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  have h' : a.val y*b.val y=b.val y*b.val y := (h y).trans ((show ∀t:Sign,t*t=1 by decide) _).symm
  exact mul_right_cancel h'

theorem open_voice {a:G→*Sign} (ha:a∈voices G) : IsOpen (a.ker:Set G):=by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [ha x] with y hy
  exact hy.trans hx

variable [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]
namespace Spiral
variable (A:Spiral G)

theorem digit_two (n:ℕ) : IsPGroup 2 (Multiplicative (ZMod (2^n))) := by
  apply IsPGroup.iff_card.mpr
  exact ⟨n,(Nat.card_congr toAdd).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])⟩

theorem refine_kernel (h:RankTwo G) {p:G→*Q} (hp:Loc p) (hq:IsPGroup 2 Q) :
    ∃U:Subgroup G,IsOpen (U:Set G) ∧ U.Normal ∧ TopOdd G⊆U ∧ U≤p.ker ∧
      ∀m:ℕ,∃y∈A.H m,p y=1 ∧ y∉U := by
  obtain ⟨n,hn⟩:=hq (p A.f)
  let V:=p.ker ⊓ A.H n
  have hV:IsOpen (V:Set G):=by
    have hp':IsOpen (p.ker:Set G):=by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hp x] with y hy
      exact hy.trans hx
    exact hp'.inter (A.h_open n)
  let x:V:=⟨A.f^(2^n),by
    refine ⟨?_,(A.hop _ _).mpr dvd_rfl⟩
    change p (A.f ^ (2^n))=1
    rw [map_pow,hn]⟩
  obtain ⟨a,ha,hx,y,hy⟩:=twin_voice (h V hV) x
  let W:=a.ker.map V.subtype
  have hW:IsOpen (W:Set G):=hV.isOpenMap_subtype_val _ (open_voice ha)
  have hle:W≤V:=by
    rintro _ ⟨s,_,rfl⟩
    exact s.property
  have hodd:TopOdd G⊆W:=by
    intro g hg
    have hv:g∈V:=⟨odd_ker hp hq hg,odd_ker (A.near n) (digit_two n) hg⟩
    obtain ⟨d,⟨k,hk⟩,he⟩:=odd_nhds hg (hW.mem_nhds W.one_mem)
    obtain ⟨z,hz,hg'⟩:g^d∈W:=he
    have hs:(⟨g,hv⟩:V)^d=z:=Subtype.ext hg'.symm
    refine ⟨⟨g,hv⟩,?_,rfl⟩
    have ht:a ((⟨g,hv⟩:V)^d)=1:=by rw [hs];exact hz
    rw [map_pow,hk,pow_succ,mul_comm 2 k,pow_mul,
      show ∀t:Sign,t^2=1 by decide,one_mul] at ht
    exact ht
  let B:OpenSubgroup G:=⟨W,hW⟩
  have : Subgroup.FiniteIndex W:=finite_open_core B
  have hc:IsOpen (W.normalCore:Set G):=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed B.isClosed)
  refine ⟨W.normalCore,hc,inferInstance,fun _ hg v=>hodd (odd_conj hg v),
    fun _ hg=>(hle (W.normalCore_le hg)).1,?_⟩
  intro m
  obtain ⟨k,hk⟩:=A.reach (le_max_left n m) y.property.2
  let z:V:=x^k * y
  refine ⟨z.val,A.down m _ (le_max_right n m) hk,z.property.1,?_⟩
  intro hz
  obtain ⟨s,hs,he⟩:=W.normalCore_le hz
  have e:s=z:=Subtype.ext he
  have ht:a z=1:=by rw [←e]; exact hs
  rw [show z=x^k*y from rfl,map_mul,map_pow,hx,one_pow,one_mul] at ht
  exact hy ht

end Spiral
end ReciprocalSums.DescentCohomology.Tame
end

/-! Presentation window for a binary extension. The vertical
order in the finer quotient already absorbs one extra factor of two;
the horizontal order is absorbed by the depth of the chosen window. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


namespace Spiral
variable {P:Type} [Group P] (A:Spiral G)

structure Crossing (p:G→*Q) (q:G→*P) where
  t:G
  n:ℕ
  d:ℕ
  fOld: 2*orderOf (p A.f)∣2^n
  tOld: 2*orderOf (p t)∣orderOf (q t)
  fNew: q A.f ^ (2^n)=1
  move: q A.f*q t=q t^d*q A.f
  gen: ∀x∈A.H n,∃i:ℕ,q t^i=q x

theorem choose_turn [Finite P] {q:G→*P} {n:ℕ}
    (h:IsCyclic ((A.H n).map q)) : ∃t∈A.H n, ∀x∈A.H n,∃i:ℕ,q t^i=q x := by
  let C:=(A.H n).map q
  obtain ⟨s,hs⟩:=IsCyclic.exists_generator (α:=C)
  obtain ⟨t,ht,he⟩:=s.property
  refine ⟨t,ht,?_⟩
  intro x hx
  let y:C:=⟨q x,x,hx,rfl⟩
  have h':y∈Submonoid.powers s:=
    (isOfFinOrder_of_finite s).mem_powers_iff_mem_zpowers.mpr (hs y)
  obtain ⟨i,hi⟩:=h'
  refine ⟨i,?_⟩
  rw [he]
  have hh:=congrArg Subtype.val (show s^i=y from hi)
  exact hh

omit [TopologicalSpace G] in
theorem extra_order {q:G→*P} {p:G→*Q} {x:G}
    (hp:IsPGroup 2 Q) (hq:IsPGroup 2 P)
    (bad:∃k:ℕ,p x^k=1 ∧ q x^k≠1) :
    2*orderOf (p x)∣orderOf (q x) := by
  obtain ⟨a,ha⟩:=hp.exists_orderOf_eq_pow (p x)
  obtain ⟨b,hb⟩:=hq.exists_orderOf_eq_pow (q x)
  obtain ⟨k,hk,hn⟩:=bad
  have hn':¬orderOf (q x)∣k:=fun h=>hn (orderOf_dvd_iff_pow_eq_one.mp h)
  have ha':a<b:=by
    by_contra! h
    apply hn'
    rw [hb]
    exact (pow_dvd_pow 2 h).trans (by rw [←ha];exact orderOf_dvd_of_pow_eq_one hk)
  rw [ha,hb,mul_comm,←pow_succ]
  exact pow_dvd_pow _ ha'

variable [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]

omit [CompactSpace G] [ZeroDimensionalSpace G] in
theorem window [Finite P] {p:G→*Q} (hp:IsPGroup 2 Q) {q:G→*P} (hq:IsPGroup 2 P)
    (hl:Loc q) (hr:RankTwo G) (hv:q.ker≤p.ker)
    (hx:∀m:ℕ,∃y∈A.H m,p y=1 ∧ q y≠1) : Nonempty (A.Crossing p q) := by
  obtain ⟨e,he⟩:=A.eventually_constant q
  obtain ⟨a,ha⟩:=hp (p A.f)
  obtain ⟨b,hb⟩:=hq (q A.f)
  let n:=e+(a+1)+b
  have hc:=A.stable q hl hq hr (n:=n) ((he _ (by unfold n;omega)).trans (he _ (by unfold n;omega)).symm)
  obtain ⟨t,ht,gen⟩:=A.choose_turn hc
  obtain ⟨d,hd⟩:=gen (A.f*t*A.f⁻¹) ((inferInstance : (A.H n).Normal).conj_mem _ ht _)
  obtain ⟨y,hy,hy',hy''⟩:=hx n
  obtain ⟨k,hk⟩:=gen y hy
  have hkt:p t^k=1:=by
    rw [←map_pow]
    have e:t^k*y⁻¹∈q.ker:=by rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,hk,mul_inv_cancel]
    have e':p (t^k*y⁻¹)=1:=hv e
    simpa only [map_mul,map_inv,hy',inv_one,mul_one] using e'
  refine ⟨⟨t,n,d,?_,extra_order hp hq ⟨k,hkt,by rwa [hk]⟩,?_,?_,gen⟩⟩
  · rw [mul_comm]
    exact (mul_dvd_mul (orderOf_dvd_of_pow_eq_one ha) (dvd_refl 2)).trans
      (by rw [←pow_succ];exact pow_dvd_pow _ (by unfold n;omega))
  · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hb).trans
      (pow_dvd_pow 2 (by unfold n;omega)))
  rw [hd,map_mul,map_mul,map_inv,inv_mul_cancel_right]

end Spiral
end ReciprocalSums.DescentCohomology.Tame
end

/-! Ordered words and the splitting cochain for a vanishing
binary relation. The cochain is locally constant as it only depends on a
single finite quotient and a single digit of the spiral. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


theorem swing {E:Type} [Monoid E] {F T:E} {d:ℕ} (h:F*T=T^d*F) (i j:ℕ) :
    F^i*T^j=T^(d^i*j)*F^i := by
  have h1 (l:ℕ):F*T^l=T^(d*l)*F:=by
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [pow_succ,←mul_assoc,ih,mul_assoc,h,←mul_assoc,←pow_add,mul_add,mul_one]
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [pow_succ',mul_assoc,ih,←mul_assoc,h1,mul_assoc,pow_succ',mul_assoc d]

theorem join_word {E:Type} [Monoid E] {F T:E} {d:ℕ} (h:F*T=T^d*F) (a b i j:ℕ) :
    (T^i*F^a)*(T^j*F^b)=T^(i+d^a*j)*F^(a+b) := by
  rw [mul_assoc,←mul_assoc (F^a),swing h,pow_add,pow_add]
  simp only [mul_assoc]

namespace Spiral.Crossing
variable {P:Type} [Group P] {A:Spiral G} {p:G→*Q} {q:G→*P} (W:A.Crossing p q)
def hgt (g:G):ℕ:= (A.digit W.n g).toAdd.val

theorem hgt_mul (x y:G) : W.hgt (x*y) ≡ W.hgt x + W.hgt y [MOD 2^W.n] := by
  rw [←ZMod.natCast_eq_natCast_iff]
  unfold hgt
  rw [map_mul, Nat.cast_add, ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem foot (x:G) : x*(A.f^(W.hgt x))⁻¹ ∈ A.H W.n:=by
  rw [H,MonoidHom.mem_ker,map_mul,map_inv,map_pow,A.one,←ofAdd_nsmul,nsmul_one]
  unfold hgt
  rw [ZMod.natCast_zmod_val]
  exact mul_inv_cancel _

def indexOf (y:P) : ℕ:=if h:∃k:ℕ,(q W.t)^k=y then h.choose else 0
def cls (x:G) := W.indexOf (q (x*(A.f^(W.hgt x))⁻¹))

theorem word (x:G) : q W.t^W.cls x*q A.f^W.hgt x=q x := by
  have hh:=W.gen _ (W.foot x)
  unfold cls indexOf
  rw [dite_eq_left hh,hh.choose_spec,map_mul,map_inv,map_pow,inv_mul_cancel_right]

theorem cls_mul (x y:G) :
    W.cls (x*y) ≡ W.cls x+W.d^W.hgt x*W.cls y [MOD orderOf (q W.t)] := by
  rw [←pow_eq_pow_iff_modEq]
  have hh:q W.t ^ W.cls (x*y)*q A.f^W.hgt (x*y)=
      q W.t ^ (W.cls x+W.d^W.hgt x*W.cls y)*q A.f^W.hgt (x*y):=by
    rw [W.word,pow_eq_pow_of_modEq (W.hgt_mul x y) W.fNew,←join_word W.move,
      W.word,W.word,map_mul]
  exact mul_right_cancel hh

theorem moving {E:Type} [Monoid E] {F T:E}
    (h:F*T=T^W.d*F) (hf:F^(2^W.n)=1) (ht:T^orderOf (q W.t)=1) (x y:G) :
    T^W.cls (x*y)*F^W.hgt (x*y)=T^W.cls x*F^W.hgt x*(T^W.cls y*F^W.hgt y) := by
  rw [join_word h,pow_eq_pow_of_modEq (W.hgt_mul x y) hf,
    pow_eq_pow_of_modEq (W.cls_mul x y) ht]

omit [TopologicalSpace G] in
theorem at_p (hv:q.ker≤p.ker) {x y:G} (h:q x=q y) : p x=p y := by
  rw [←mul_inv_eq_one,←map_inv,←map_mul]
  exact hv (show x*y⁻¹∈q.ker by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel])

theorem fine (hv:q.ker≤p.ker) (x:G) : p W.t^W.cls x*p A.f^W.hgt x=p x := by
  rw [←map_pow,←map_pow,←map_mul]
  apply at_p hv
  rw [map_mul,map_pow,map_pow,W.word]

def sectionAt (C:Binary Q) (x:G) : C.Total :=
  C.lift (p W.t)^W.cls x * C.lift (p A.f)^W.hgt x

theorem section_near [IsTopologicalGroup G] (hq:Loc q) (C:Binary Q) :
    Loc (W.sectionAt C) := by
  intro x
  filter_upwards [hq x,A.near W.n x] with y hy h
  unfold sectionAt cls hgt
  rw [h,map_mul,map_mul,hy]

theorem split (hv:q.ker≤p.ker) [IsTopologicalGroup G] (hq:Loc q) (C:Binary Q)
    (hz:C.defect (p A.f) (p W.t) W.d=0) :
    ∃ u:G→ZMod 2,Loc u ∧ ∀x y:G,C.c (p x) (p y)=u (x*y)-u x-u y:=by
  have hm:p A.f*p W.t=p W.t^W.d*p A.f:=by
    rw [←map_pow,←map_mul,←map_mul]
    apply at_p hv
    rw [map_mul,map_mul,map_pow,W.move]
  have he (x:G):(W.sectionAt C x).atQ=p x:=by
    change (C.lift (p W.t)^_).atQ*(C.lift (p A.f)^_).atQ=p x
    rw [C.at_pow,C.at_pow,W.fine hv]
  refine ⟨fun x=>(W.sectionAt C x).angle,fun x=>?_,?_⟩
  · filter_upwards [W.section_near hq C x] with y hy
    exact congrArg Binary.Total.angle hy
  intro x y
  have e:W.sectionAt C (x*y)=W.sectionAt C x*W.sectionAt C y:=
    W.moving (C.lift_move hm hz) (C.absorb _ _ W.fOld) (C.absorb _ _ W.tOld) x y
  dsimp only
  rw [e,Binary.angular,he,he]
  abel

end Spiral.Crossing
end ReciprocalSums.DescentCohomology.Tame
end

/-! Either of two actual topological two-cocycles splits,
or their difference does. In particular there is at most one independent
local obstruction; no global duality theorem is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Tower Filter Multiplicative
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Repair
variable {G Q:Type} [Group G] [Group Q]
variable [TopologicalSpace G]


variable [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]

namespace Spiral
variable (A:Spiral G) {P:Type} [Group P] {p:G→*Q} {q:G→*P}

theorem Crossing.splits {c:G→G→ZMod 2} (W:A.Crossing p q) (hq:Loc q) (hv:q.ker≤p.ker)
    (C:Binary Q) (he:∀x y:G,C.c (p x) (p y)=c x y) (hz:C.defect (p A.f) (p W.t) W.d=0) :
    SplitOn ⊤ c := by
  obtain ⟨u,hu,hu'⟩:=W.split hv hq C hz
  refine ⟨fun x=>-u x,fun x=>?_,fun x _ y _=>?_⟩
  · filter_upwards [hu x] with y hy
    exact congrArg Neg.neg hy
  dsimp only
  rw [←he,hu',sub_neg_eq_add]
  ring

theorem Crossing.one_bit (W:A.Crossing p q) (hq:Loc q) (hv:q.ker≤p.ker)
    {c d:G→G→ZMod 2} (C D:Binary Q)
    (he:∀x y:G,C.c (p x) (p y)=c x y) (hf:∀x y:G,D.c (p x) (p y)=d x y) :
    SplitOn ⊤ c ∨ SplitOn ⊤ d ∨ SplitOn ⊤ (c-d) := by
  by_cases h:C.defect (p A.f) (p W.t) W.d=0
  · exact Or.inl (W.splits A hq hv C he h)
  by_cases h':D.defect (p A.f) (p W.t) W.d=0
  · exact Or.inr (Or.inl (W.splits A hq hv D hf h'))
  right;right
  apply W.splits A hq hv (C.delta D)
  · intro x y
    exact congrArg₂ (· - ·) (he x y) (hf x y)
  rw [Binary.defect_delta,sub_eq_zero]
  exact (show ∀x y:ZMod 2,x≠0→y≠0→x=y by decide) _ _ h h'

include A in
theorem dichotomy (hr:RankTwo G) {c d:G→G→ZMod 2} (hc:Form c) (hd:Form d) :
    SplitOn ⊤ c ∨ SplitOn ⊤ d ∨ SplitOn ⊤ (c-d) := by
  obtain ⟨U,hu,hn,ho,hc',hd'⟩:=joint hc hd
  let p:=QuotientGroup.mk' U
  have hu':U.FiniteIndex:=finite_open_core ⟨U,hu⟩
  have hp:IsPGroup 2 (G ⧸ U):=IsPGroup.iff_card.mpr (by
    rw [←Subgroup.index_eq_card];exact odd_index U hu ho)
  obtain ⟨C,he⟩:=descend hc (QuotientGroup.mk'_surjective U) (flat_mk hc')
  obtain ⟨D,hf⟩:=descend hd (QuotientGroup.mk'_surjective U) (flat_mk hd')
  obtain ⟨V,hv,hvn,hvo,hvu,hx⟩:=A.refine_kernel hr (mk_near hu) hp
  let q:=QuotientGroup.mk' V
  have hv':V.FiniteIndex:=finite_open_core ⟨V,hv⟩
  have hq:IsPGroup 2 (G ⧸ V):=IsPGroup.iff_card.mpr (by
    rw [←Subgroup.index_eq_card];exact odd_index V hv hvo)
  have hqp:q.ker≤p.ker:=fun _ hg=>hvu ((QuotientGroup.eq_one_iff _).mp hg)
  have hy:∀m:ℕ,∃y∈A.H m,p y=1 ∧ q y≠1:=by
    intro m
    obtain ⟨y,hy,hy',hy''⟩:=hx m
    exact ⟨y,hy,hy',fun e=>hy'' ((QuotientGroup.eq_one_iff _).mp e)⟩
  obtain ⟨W⟩:=A.window hp hq (mk_near hv) hr hqp hy
  exact W.one_bit A (mk_near hv) hqp C D he hf

end Spiral
end ReciprocalSums.DescentCohomology.Tame
end
