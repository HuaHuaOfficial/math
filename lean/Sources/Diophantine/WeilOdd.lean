import DotsPulseLoop
import DotsWeilRaise
import DotsWeilLow
import DotsPulseOuter

/- Red 152 / DotsWeilUnramified: static source joined before first elaboration. -/
/-! # Splitting an unramified multiplicative cup with the actual Galois action
The residue can be enlarged on the same local subgroup. A single lift
per binary digit kills the monodromy of the normalized cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DotsWeil.Unramified
open DotsCurve DotsCurve.Tower AstraSelmer DotsCT.Tame Filter Descent
open scoped Classical Topology

section
variable {G Q:Type} [Group G] [TopologicalSpace G] [Group Q] [Finite Q]

theorem ladder {I:Set G} (hr:Rings I)
    {b:G→ℤ_[2]} (hb:Continuous b) (ha:∀g h,b (g*h)=b g+b h)
    (hne:∃g,b g≠0) (hzero:∀x∈I,b x=0)
    (p:G→*Q) (hp:Loc p) (hs:Function.Surjective p) (hc:IsCyclic Q)
    (hi:I⊆p.ker) (a:ℕ) :
    ∃(P:Type) (_:Group P) (_:Finite P) (q:G→*P), Loc q ∧
      Function.Surjective q ∧ IsCyclic P ∧ I⊆q.ker ∧ q.ker≤p.ker ∧
      ∀s:G,(∀x:G,∃k:ℕ,q s^k=q x)→2^a*orderOf (p s) ∣ orderOf (q s):=by
  induction a with
  | zero=>exact ⟨Q,‹Group Q›,‹Finite Q›,p,hp,hs,hc,hi,le_rfl,fun _ _=>by simp⟩
  | succ a ih=>
    obtain ⟨R,hR,hfR,r,hl,_,_,hir,hrp,hord⟩:=ih
    obtain ⟨n,v,hv,hv₀,hx⟩:=ring_larger r hb ha hne
    let W:Set G:=(r.ker:Set G) ∩ (v.ker:Set G)
    have hw:IsOpen W:=by
      apply isOpen_iff_mem_nhds.mpr
      intro x h
      filter_upwards [hl x,hv x] with y hy hy'
      exact ⟨hy.trans h.1,hy'.trans h.2⟩
    obtain ⟨P,hP,hfP,q,hq,hqs,hyc,hiq,hqw⟩:=hr W hw
      (fun x hx=>⟨hir hx,hv₀ x (hzero x hx)⟩)
    have hqr:q.ker≤r.ker:=fun _ h=>(hqw h).1
    have hqv:q.ker≤v.ker:=fun _ h=>(hqw h).2
    refine ⟨P,hP,hfP,q,hq,hqs,hyc,hiq,hqr.trans hrp,fun s h=>?_⟩
    have hsr (x:G) : ∃k:ℕ,r s^k=r x:=by
      obtain ⟨k,hk⟩:=h x
      have he:s^k*x⁻¹∈q.ker:=by
        rw [MonoidHom.mem_ker,map_mul,map_pow,map_inv,hk,mul_inv_cancel]
      have H:=MonoidHom.mem_ker.mp (hqr he)
      rw [map_mul,map_pow,map_inv,mul_inv_eq_one] at H
      exact ⟨k,H⟩
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_dvd_mul_left _ (hord s hsr)).trans
      (order_refine (DotsCT.Tame.Spiral.digit_two n) hqr hqv s h hx)
end

variable {K:Type} [Field K] [CharZero K] {H:Subgroup (Γ K)}
variable {N:ℕ} {c:Γ K→Γ K→(Ω K)ˣ}
variable {P Q:Type} [Group P] [Group Q] {p:H→*Q}
def Flat (p:H→*Q) (c:Γ K→Γ K→(Ω K)ˣ):Prop:=
  ∀x∈p.ker,∀y:H,c x.val y.val=1∧c y.val x.val=1

lemma flat_open [CompactSpace H] (hc:Cycle H N c) :
    IsOpen {x:H|∀y:H,c x.val y.val=1 ∧ c y.val x.val=1}:=by
  let U:Set (H×H):={z|c z.1.val z.2.val=1 ∧ c z.2.val z.1.val=1}
  have ho:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h:Continuous (fun z:H×H=>(z.1.val,z.2.val)):=by fun_prop
    have h':Continuous (fun z:H×H=>(z.2.val,z.1.val)):=by fun_prop
    filter_upwards [(hc.1.pre h) z,(hc.1.pre h') z] with t ht ht'
    exact ⟨ht.trans hz.1,ht'.trans hz.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨u,v,hu,_,hx',hv,he⟩:=generalized_tube_lemma
    (show IsCompact ({x}:Set H) from isCompact_singleton)
    (show IsCompact (Set.univ:Set H) from isCompact_univ) ho
    (by
      rintro ⟨y,z⟩ ⟨hy,_⟩
      change y=x at hy
      subst y
      exact hx z)
  exact mem_of_superset (hu.mem_nhds (hx' (Set.mem_singleton x)))
    fun w hw y=>he (show (w,y)∈u ×ˢ v from ⟨hw,hv (Set.mem_univ y)⟩)

lemma right_shift (hc:Cycle H N c) (hp:Flat p c)
    (x y z:H) (h:p y=p z) : c x.val y.val=c x.val z.val:=by
  have hh:y⁻¹*z∈p.ker:=by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have he:= (hc.2 _ x.property _ y.property).2 _ (y⁻¹*z).property
  change c x.val y.val * c (x*y).val (y⁻¹*z).val=
    actU x.val (c y.val (y⁻¹*z).val)*c x.val (y*(y⁻¹*z)).val at he
  rwa [(hp _ hh (x*y)).2,(hp _ hh y).2,map_one,mul_one,one_mul,mul_inv_cancel_left] at he

lemma left_shift (hc:Cycle H N c) (hp:Flat p c)
    (x y z:H) (h:p x=p y) : c x.val z.val=c y.val z.val:=by
  have hh:x⁻¹*y∈p.ker:=by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have he:= (hc.2 _ x.property _ (x⁻¹*y).property).2 _ z.property
  change c x.val (x⁻¹*y).val * c (x*(x⁻¹*y)).val z.val=
    actU x.val (c (x⁻¹*y).val z.val)*c x.val (x⁻¹*y*z).val at he
  rw [(hp _ hh x).2,(hp _ hh z).1,map_one,one_mul,one_mul,mul_inv_cancel_left] at he
  exact (right_shift hc hp x z (x⁻¹*y*z)
    (by rw [map_mul,MonoidHom.mem_ker.mp hh,one_mul])).trans he.symm


def thread (c:Γ K→Γ K→(Ω K)ˣ) (s:H) : ℕ→(Ω K)ˣ
  | 0=>1
  | i+1=>thread c s i / c (s^i).val s.val

lemma thread_zero (c:Γ K→Γ K→(Ω K)ˣ) (s:H) : thread c s 0=1:=by rw [thread]
lemma thread_step (c:Γ K→Γ K→(Ω K)ˣ) (s:H) (i:ℕ) :
    thread c s (i+1)=thread c s i / c (s^i).val s.val:=by rw [thread]

lemma thread_pow (hc:Cycle H N c) (s:H) (i:ℕ) : thread c s i^N=1:=by
  induction i with
  | zero=>rw [thread,one_pow]
  | succ i ih=>rw [thread,div_pow,ih,(hc.2 _ (s^i).property _ s.property).1,div_one]

lemma smaller (hc:Cycle H N c) (hp:Flat p c) (s:H) (k:ℕ) :
    thread c s (orderOf (p s)+k)=thread c s (orderOf (p s))*thread c s k:=by
  induction k with
  | zero=>rw [Nat.add_zero,thread_zero c s,mul_one]
  | succ k ih=>
    rw [Nat.add_succ,thread_step c s (orderOf (p s)+k),thread_step c s k,ih,
      left_shift hc hp (s^(orderOf (p s)+k)) (s^k) s
        (by rw [map_pow,map_pow,pow_add,pow_orderOf_eq_one,one_mul]),mul_div_assoc]

lemma repeated (hc:Cycle H N c) (hp:Flat p c) (s:H) (i k:ℕ) :
    thread c s (i*orderOf (p s)+k)=thread c s (orderOf (p s))^i*thread c s k:=by
  induction i with
  | zero=>rw [zero_mul,zero_add,pow_zero,one_mul]
  | succ i ih=>
    rw [Nat.succ_mul,add_comm (i*orderOf (p s)),add_assoc,smaller hc hp s,
      ih,pow_succ',mul_assoc]

theorem thread_respects (hc:Cycle H N c) (hp:Flat p c) (s:H) {i j:ℕ}
    (h:i≡j [MOD N*orderOf (p s)]) : thread c s i=thread c s j:=by
  have inc (i j:ℕ) (hle:i≤j) (he:i≡j [MOD N*orderOf (p s)]) :
      thread c s i=thread c s j:=by
    obtain ⟨k,hk⟩:=(Nat.modEq_iff_dvd' hle).mp he
    have H:j=(k*N)*orderOf (p s)+i:=by
      rw [mul_assoc,mul_comm k,←hk,Nat.sub_add_cancel hle]
    rw [H,repeated hc hp s,mul_comm k,pow_mul,thread_pow hc,one_pow,one_mul]
  exact (le_total i j).elim (fun e=>inc _ _ e h) (fun e=>(inc _ _ e h.symm).symm)

theorem thread_value (hc:Cycle H N c) (hp:Flat p c) (s g:H) (i:ℕ)
    (hi:p s^i=p g) (j:ℕ) :
    c g.val (s^j).val=thread c s i * actU g.val (thread c s j) / thread c s (i+j):=by
  induction j with
  | zero=>
    rw [pow_zero,Nat.add_zero,thread_zero c s,map_one,mul_one,(hp _ p.ker.one_mem g).2]
    exact (div_eq_one.mpr rfl).symm
  | succ j ih=>
    have h:= (hc.2 _ g.property _ (s^j).property).2 _ s.property
    change c g.val (s^j).val*c (g*s^j).val s.val=
      actU g.val (c (s^j).val s.val)*c g.val (s^j*s).val at h
    have h' : c g.val (s^(j+1)).val=
        c g.val (s^j).val*c (g*s^j).val s.val / actU g.val (c (s^j).val s.val):=by
      rw [pow_succ,eq_div_iff_mul_eq'']
      exact h.symm
    rw [h',ih,left_shift hc hp (g*s^j) (s^(i+j)) s
      (by rw [map_mul,map_pow,map_pow,pow_add,hi]),←Nat.add_assoc i j 1,
      thread_step c s j,thread_step c s (i+j),map_div]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]


theorem relative_split (hc:Cycle H N c) (hp:Flat p c)
    [Finite P] [IsCyclic P] (q:H→*P) (hq:Loc q) (hs:Function.Surjective q)
    (hle:q.ker≤p.ker)
    (hord:∀s:H,(∀g:H,∃k:ℕ,q s^k=q g)→N*orderOf (p s)∣orderOf (q s)) :
    ∃b:H→(Ω K)ˣ,Loc b ∧ ∀g:H,b g^N=1 ∧ ∀f:H,c g.val f.val=b g*actU g.val (b f)/b (g*f):=by
  obtain ⟨s,h⟩:=ring_cover hs
  have hP (y:P):∃i:ℕ,q s^i=y:=by obtain ⟨g,rfl⟩:=hs y;exact h g
  choose u hu using hP
  have pu (g:H) : p s^(u (q g))=p g:=by
    have h₁:s^(u (q g))*g⁻¹∈q.ker:=by
      rw [MonoidHom.mem_ker,map_mul,map_pow,map_inv,hu,mul_inv_cancel]
    have he:=MonoidHom.mem_ker.mp (hle h₁)
    rwa [map_mul,map_pow,map_inv,mul_inv_eq_one] at he
  refine ⟨fun g=>thread c s (u (q g)),?_,fun g=>⟨thread_pow hc s _,fun f=>?_⟩⟩
  · intro g
    filter_upwards [hq g] with f hf
    rw [hf]
  have he:u (q g)+u (q f)≡u (q (g*f)) [MOD orderOf (q s)]:=by
    rw [←pow_eq_pow_iff_modEq,pow_add,hu,hu,hu,map_mul]
  rw [right_shift hc hp g f (s^(u (q f))) (by rw [map_pow,pu]),
    thread_value hc hp s g _ (pu g),thread_respects hc hp s (he.of_dvd (hord s h))]

theorem lift_relative (ho:IsOpen (H:Set (Γ K))) (b:H→(Ω K)ˣ) (hb:Loc b)
    (he:∀g:H,b g^N=1 ∧ ∀f:H,c g.val f.val=b g*actU g.val (b f)/b (g*f)) :
    Split H N c:=by
  let B:Γ K→(Ω K)ˣ:=fun g=>if hg:g∈H then b ⟨g,hg⟩ else 1
  have hb' (g:Γ K) (hg:g∈H):B g=b ⟨g,hg⟩:=dite_eq_left hg
  refine ⟨B,?_,fun g hg=>⟨(congrArg (fun x:(Ω K)ˣ=>x^N) (hb' g hg)).trans (he ⟨g,hg⟩).1,?_⟩⟩
  · intro g
    by_cases hg:g∈H
    · have he':IsOpenMap (Subtype.val:H→Γ K):=ho.isOpenMap_subtype_val
      have h':=he'.image_mem_nhds (hb ⟨g,hg⟩)
      filter_upwards [h'] with t ht
      rcases ht with ⟨f,hf,rfl⟩
      rw [hb' f.val f.property,hb' g hg]
      exact hf
    · filter_upwards [((H.isClosed_of_isOpen ho).isOpen_compl.mem_nhds hg)] with t ht
      simp only [B,dite_eq_right (show t∉H from ht),dite_eq_right hg]
  intro h hh
  rw [Descent.boundary,hb' g hg,hb' h hh,hb' _ (H.mul_mem hg hh)]
  exact (he ⟨g,hg⟩).2 ⟨h,hh⟩

theorem free_split (ho:IsOpen (H:Set (Γ K))) {I:Set H} (hr:Rings I)
    {b:H→ℤ_[2]} (hb:Continuous b) (ha:∀g h,b (g*h)=b g+b h)
    (hne:∃g,b g≠0) (hzero:∀x∈I,b x=0)
    {e:ℕ} (hc:Cycle H (2^e) c)
    (hz:∀x∈I,∀y:H,c x.val y.val=1 ∧ c y.val x.val=1) : Split H (2^e) c:=by
  letI:CompactSpace H:=isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
  obtain ⟨Q,hQ,hfQ,r,hl,hs,hyc,hi,hh⟩:=hr _ (flat_open hc) (fun _ hx=>hz _ hx)
  obtain ⟨P,hP,hfP,q,hq,hqs,hc',_,hle,hord⟩:=ladder hr hb ha hne hzero r hl hs hyc hi e
  have hh':Flat r c:=fun x hx=>hh hx
  obtain ⟨B,hB,he⟩:=relative_split hc hh' q hq hqs hle hord
  exact lift_relative ho B hB he

end DotsWeil.Unramified

#print axioms DotsWeil.Unramified.ladder
#print axioms DotsWeil.Unramified.thread_respects
#print axioms DotsWeil.Unramified.thread_value
#print axioms DotsWeil.Unramified.relative_split
#print axioms DotsWeil.Unramified.free_split
end

/- Red 153 / DotsWeilOdd: static source joined before first elaboration. -/
/-! # Odd places for the finite opposite clock cup
These statements concern the chosen actual conjugate of an odd place.
They do not require trivial action on the roots of unity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DotsWeil.Unramified
open G5.AstraFrob G5.AstraOnePlace AstraSelmer DotsCurve DotsCurve.Tower
open AstraRay AstraResidual DotsCT.Tame DotsCT.Repair Descent Clock DotsCT.Bank Finset
open scoped Classical Topology

theorem away_odd (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p]))) (a:GI)
    {e:ℕ} {c:Γ ℚ_[p]→Γ ℚ_[p]→(Ω ℚ_[p])ˣ}
    (hc:Cycle U (2^e) c)
    (hz:∀g∈U,AtInertia p (atVertex p a g)→∀f∈U,c g f=1 ∧ c f g=1) :
    Split U (2^e) c:=by
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨Q,hq,hp,hs⟩:=chosen_prime (p:=p) a
  let ε:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p a).continuous.comp continuous_subtype_val
  let I:Set U:={x|InQ Q (ε x)}
  have hr:Rings I:=prime_rings (p:=p) ε hε Q (fun g=>hs g.val)
  obtain ⟨b,hb,hsum,hne,hb0⟩:=open_angle ho U ou a
  have hi (x:U) (hx:x∈I) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  exact free_split ou hr hb hsum hne (fun g hg=>hb0 g (hi g hg)) hc
    (fun g hg f=>hz g.val g.property (hi g hg) f.val f.property)

theorem mix_flat {K:Type} [Field K] [CharZero K] {m:K} (hm:m≠0) (hl:m≠1)
    (s:Γ K→ℕ) (n e:ℕ) (C D:Row m) {g:Γ K} (hg:C g=0) (hf:D g=0) (f:Γ K) :
    mix hm hl s n e C D g f=1 ∧ mix hm hl s n e C D f g=1:=by
  constructor
  · rw [mix_prod,hg]
    refine prod_eq_one fun i _=>?_
    rw [Pi.zero_apply,pairing_flip,pairing,Symbols.at_null]
    change (1:(Ω K)ˣ)⁻¹=1
    exact inv_one
  rw [mix_prod,hf,map_zero]
  refine prod_eq_one fun i _=>?_
  rw [Pi.zero_apply,pairing,Symbols.at_null]
  rfl

theorem local_rows (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p]))) (a:GI)
    {m:ℚ_[p]} (hm:m≠0) (hl:m≠1) {t s:Γ ℚ_[p]→ℕ} {n e:ℕ}
    {C D:Row m}
    (hs:Dual U t s n e) (hc:Ready U t n e C) (hd:Ready U s n e D)
    (hz:∀g∈U,AtInertia p (atVertex p a g)→ C g=0 ∧ D g=0) :
    Split U (2^e) (mix hm hl s n e C D):=by
  refine away_odd p ho U ou a (mix_cycle hm hl hs hc hd) ?_
  intro g hg h f _
  exact mix_flat hm hl s n e C D (hz g hg h).1 (hz g hg h).2 f

theorem global_rows (p:ℕ) [Fact p.Prime] (ho:p≠2)
    {H:Subgroup G} (oh:IsOpen (H:Set G)) (a:GI)
    {m:ℚ} (hm:placeMap (vertex p) m≠0) (hl:placeMap (vertex p) m≠1)
    {t s:G→ℕ} {n e:ℕ} {C D:Row m}
    (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D)
    (hz:∀g∈H,AtInertia p g→ C g=0 ∧ D g=0) :
    Split (H.comap (twistedRes (vertex p) a).toMonoidHom) (2^e)
      (mix hm hl (s ∘ twistedRes (vertex p) a) n e (pass (vertex p) a C) (pass (vertex p) a D)):=by
  let U:Subgroup (Γ ℚ_[p]):=H.comap (atVertex p a).toMonoidHom
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p a).continuous
  refine local_rows p ho U ou a hm hl (hs.at_place (vertex p) a)
    (hc.at_place (vertex p) a) (hd.at_place (vertex p) a) ?_
  intro g hg he
  have hz' (x:Row m) (hx:x (twistedRes (vertex p) a g)=0) : pass (vertex p) a x g=0:=by
    funext j
    change twistedPoint (vertex p) a m (x (twistedRes (vertex p) a g) j)=0
    rw [hx,Pi.zero_apply,map_zero]
  exact ⟨hz' _ (hz (atVertex p a g) hg he).1,hz' _ (hz (atVertex p a g) hg he).2⟩

end DotsWeil.Unramified

#print axioms DotsWeil.Unramified.away_odd
#print axioms DotsWeil.Unramified.local_rows
#print axioms DotsWeil.Unramified.global_rows
end
