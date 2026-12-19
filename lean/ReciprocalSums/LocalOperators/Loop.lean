import ReciprocalSums.LocalOperators.Bridge
import ReciprocalSums.LocalOperators.Cyclo

/-! Killing a cocycle trivial on both faces of a residue
kernel. It is enough that the finite residue envelopes are cyclic
and admit an infinite dyadic logarithm. No unramified class field
theorem and no cohomological dimension axiom are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Repair Filter ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic Multiplicative
open scoped Classical Topology

variable {G Q P:Type} [Group G] [TopologicalSpace G] [Group Q] [Group P]

def Rings (I:Set G):Prop :=
  ∀V:Set G, IsOpen V → I⊆V →
    ∃(Q:Type) (_:Group Q) (_:Finite Q) (p:G→*Q), Loc p ∧
      Function.Surjective p ∧ IsCyclic Q ∧ I⊆p.ker ∧ (p.ker:Set G)⊆V

omit [TopologicalSpace G] in
theorem ring_cover [Finite P] [IsCyclic P] {q:G→*P} (hs:Function.Surjective q) :
    ∃s:G,∀x:G,∃k:ℕ,q s^k=q x := by
  obtain ⟨u,hu⟩:=IsCyclic.exists_generator (α:=P)
  obtain ⟨s,rfl⟩:=hs u
  exact ⟨s,fun x=>(isOfFinOrder_of_finite (q s)).mem_powers_iff_mem_zpowers.mpr (hu (q x))⟩

omit [TopologicalSpace G] in
theorem order_refine {p:G→*Q} {q:G→*P} {W:Type} [Group W] {v:G→*W}
    (h:IsPGroup 2 W) (e:q.ker≤p.ker) (f:q.ker≤v.ker)
    (s:G) (hs:∀x:G,∃k:ℕ,q s^k=q x) (hb:∃g:G,p g=1 ∧ v g≠1) :
    2*orderOf (p s) ∣ orderOf (q s) := by
  obtain ⟨g,hg,hg'⟩:=hb
  obtain ⟨k,hk⟩:=hs g
  have h0:s^k*g⁻¹∈q.ker:=by rw [MonoidHom.mem_ker,map_mul,map_pow,map_inv,hk,mul_inv_cancel]
  have hd:orderOf (p s)∣k:=by
    apply orderOf_dvd_of_pow_eq_one
    have t:=MonoidHom.mem_ker.mp (e h0)
    rwa [map_mul,map_inv,map_pow,hg,inv_one,mul_one] at t
  have hx:s^orderOf (q s)∈q.ker:=by rw [MonoidHom.mem_ker,map_pow,pow_orderOf_eq_one]
  have hq:orderOf (p s)∣orderOf (q s):=orderOf_dvd_of_pow_eq_one
    ((map_pow p s _).symm.trans (MonoidHom.mem_ker.mp (e hx)))
  obtain ⟨m,hm⟩:=hq
  by_cases he:Even m
  · rw [hm,mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
  have ho:=Nat.not_even_iff_odd.mp he
  have ht:v g=v s^k:=by
    have t:=MonoidHom.mem_ker.mp (f h0)
    rw [map_mul,map_inv,map_pow,mul_inv_eq_one] at t
    exact t.symm
  have h1:(v g)^m=1:=by
    rw [ht,←pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hr:orderOf (v s)∣orderOf (q s):=orderOf_dvd_of_pow_eq_one
      ((map_pow v s _).symm.trans (MonoidHom.mem_ker.mp (f hx)))
    exact hr.trans (by rw [hm]; exact mul_dvd_mul hd (dvd_refl m))
  obtain ⟨j,hj⟩:=h (v g)
  have hy:=Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one hj)
  rw [((Nat.coprime_two_right.mpr ho).pow_right j).gcd_eq_one] at hy
  exact (hg' (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hy))).elim

theorem ring_split [Finite P] [IsCyclic P] {p:G→*Q} {q:G→*P}
    (hq:Loc q) (hs:Function.Surjective q) (e:q.ker≤p.ker)
    {W:Type} [Group W] {v:G→*W} (h:IsPGroup 2 W) (f:q.ker≤v.ker)
    (hb:∃g:G,p g=1 ∧ v g≠1) (C:Binary Q) :
    SplitOn ⊤ (fun x y=>C.c (p x) (p y)) := by
  obtain ⟨s,hs'⟩:=ring_cover hs
  have hu (y:P):∃k:ℕ,q s^k=y:=by obtain ⟨x,rfl⟩:=hs y;exact hs' x
  choose a ha using hu
  let l (x:G):C.Total:=C.lift (p s)^a (q x)
  have le (x:G):(l x).atQ=p x:=by
    rw [show l x=C.lift (p s)^a (q x) from rfl,C.at_pow,←map_pow]
    apply Spiral.Crossing.at_p e
    rw [map_pow,ha]
  have hm (x y:G):l (x*y)=l x*l y:=by
    have hr:a (q (x*y)) ≡ a (q x)+a (q y) [MOD orderOf (q s)]:=by
      rw [←pow_eq_pow_iff_modEq,pow_add,ha,ha,ha,map_mul]
    unfold l
    rw [←pow_add]
    exact pow_eq_pow_of_modEq hr (C.absorb (p s) _ (order_refine h e f s hs' hb))
  refine ⟨fun x=> -(l x).angle,fun x=>?_,?_⟩
  · filter_upwards [hq x] with y hy
    unfold l
    rw [hy]
  intro x _ y _
  dsimp only
  rw [hm,Binary.angular,le,le]
  ring

theorem ring_larger [Finite Q] (p:G→*Q) {b:G→ℤ_[2]} (hb:Continuous b)
    (ha:∀g h,b (g*h)=b g+b h) (hne:∃g,b g≠0) :
    ∃(n:ℕ) (v:G→*Multiplicative (ZMod (2^n))), Loc v ∧
      (∀g,b g=0→v g=1) ∧ ∃g:G,p g=1 ∧ v g≠1 := by
  obtain ⟨g,hg⟩:=hne
  have hb1:b 1=0:=by
    have e:=ha 1 1
    rw [one_mul] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hp (k:ℕ):b (g^k)=k • b g:=by
    induction k with
    | zero=>rw [pow_zero,hb1,zero_smul]
    | succ k ih=>rw [pow_succ,ha,ih,add_smul,one_smul]
  let x:=g^Nat.card Q
  have hx:b x≠0:=by
    unfold x
    rw [hp,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hg
  obtain ⟨n,hn⟩:∃n:ℕ,red n (b x)≠0:=by
    by_contra! h
    apply hx
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change red n (b x)=red n 0
    rw [map_zero,h]
  let v:G→* Multiplicative (ZMod (2^n)) :=
    { toFun:=fun y=>ofAdd (red n (b y))
      map_one':=by simp [hb1]
      map_mul':=by intro i j;rw [ha,map_add,ofAdd_add] }
  refine ⟨n,v,?_,?_,x,?_,hn⟩
  · intro y
    have hc:Continuous (red n):=ReciprocalSums.OnePlace.shave_cont _
    exact ((hc.comp hb).tendsto y).eventually
      (isOpen_discrete ({red n (b y)}:Set (ZMod (2^n))) |>.eventually_mem
        (Set.mem_singleton _))
  · intro y hy
    change red n (b y)=0
    rw [hy,map_zero]
  · unfold x
    rw [map_pow];exact pow_card_eq_one'

variable [CompactSpace G] [IsTopologicalGroup G]
theorem ring_away {I:Set G} (hr:Rings I)
    {b:G→ℤ_[2]} (hb:Continuous b) (ha:∀g h,b (g*h)=b g+b h)
    (hne:∃g,b g≠0) (hzero:∀x∈I,b x=0)
    {c:G→G→ZMod 2} (hc:Form c) (hz:∀x∈I,∀y,c x y=0 ∧ c y x=0) :
    SplitOn ⊤ c := by
  obtain ⟨U,ho,hu,_,hu'⟩:=open_pair hc
  let r:=QuotientGroup.mk' U
  let V:Set G:={x | ∃y∈I,r x=r y}
  have hv:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,h⟩
    filter_upwards [mk_near ho x] with z he
    exact ⟨y,hy,he.trans h⟩
  obtain ⟨Q,hQ,hfQ,p,hp,hps,_,hip,hpv⟩:=hr V hv (fun x hx=>⟨x,hx,rfl⟩)
  have ht:Flat p.ker c:=by
    intro x hx z
    obtain ⟨y,hy,h⟩:=hpv hx
    have h1:x*y⁻¹∈U:=(QuotientGroup.eq_one_iff _).mp (show r (x*y⁻¹)=1 by rw [map_mul,map_inv,h,mul_inv_cancel])
    have h2:y⁻¹*x∈U:=(QuotientGroup.eq_one_iff _).mp (show r (y⁻¹*x)=1 by rw [map_mul,map_inv,h,inv_mul_cancel])
    rw [first_congr hc hu' h1,second_congr hc hu' h2]
    exact hz y hy z
  obtain ⟨C,hC⟩:=descend hc hps ht
  obtain ⟨n,v,hl,hk,hx⟩:=ring_larger p hb ha hne
  let W:Set G:=(p.ker:Set G) ∩ (v.ker:Set G)
  have hw:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x h
    filter_upwards [hp x,hl x] with y hy hy'
    exact ⟨hy.trans h.1,hy'.trans h.2⟩
  obtain ⟨P,hP,hfP,q,hq,hqs,hyc,_,hqw⟩:=hr W hw
    (fun x hx=>⟨hip hx,hk x (hzero x hx)⟩)
  have hqp:q.ker≤p.ker:=fun _ h=>(hqw h).1
  have hqv:q.ker≤v.ker:=fun _ h=>(hqw h).2
  rw [←show (fun x y=>C.c (p x) (p y))=c from funext fun x=>funext (hC x)]
  exact ring_split hq hqs hqp (Spiral.digit_two n) hqv hx C

end ReciprocalSums.DescentCohomology.Tame
end
