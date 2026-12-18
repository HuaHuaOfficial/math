import ReceiverQuadraticRelative
import ReceiverQuadraticPadic

/-! An explicit two-coset transfer on binary cochains.  The coefficient
field is the actual local field, with arbitrary open subgroups of its
absolute group.  Neither normality of the ground extension nor a
local perfect-pairing theorem is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace DotsCurve.Tower.Binary.Local
open AstraSelmer Filter IntermediateField
open scoped Classical Topology

local notation "F" => ℚ_[2]
local notation "Γ₂" => Γ F
abbrev Fn:=Γ₂→Γ₂→Scalar

def Cocy (H:Subgroup Γ₂) (c:Fn) : Prop:=
  Loc (fun p:Γ₂×Γ₂=>c p.1 p.2) ∧
    ∀x∈H,∀y∈H,∀z∈H,c x y+c (x*y) z=c y z+c x (y*z)

variable {H:Subgroup Γ₂} {q a r b:Γ₂→Scalar} {s g h:Γ₂} {c:Fn}

def sym (q r:Γ₂→Scalar) : Fn:=fun g h=>q g*r h
def rep (s:Γ₂) (e:Scalar) : Γ₂:=if e=0 then 1 else s
def step (q:Γ₂→Scalar) (s:Γ₂) (e:Scalar) (g:Γ₂):Γ₂:=
  rep s e*g*(rep s (e+q g))⁻¹

theorem rep_in (hs:s∈H) (e:Scalar) : rep s e∈H:=by
  unfold rep
  split
  · exact H.one_mem
  exact hs

theorem rep_eval (ha:CharOn H a) (hs:s∈H) (e:Scalar) :
    a (rep s e)=e*a s:=by
  rcases bit_dichotomy e with rfl|rfl <;> simp [rep,ha.one]

theorem step_eval (hq:CharOn H q) (ha:CharOn H a) (hs:s∈H) (e:Scalar) (hg:g∈H) :
    a (step q s e g)=a g-q g*a s:=by
  unfold step
  rw [ha.2 _ (H.mul_mem (rep_in hs e) hg) _ (H.inv_mem (rep_in hs _)),
    ha.inv (rep_in hs _),ha.2 _ (rep_in hs _) _ hg,rep_eval ha hs,rep_eval ha hs]
  ring

theorem step_in (hq:CharOn H q) (hs:s∈H) (he:q s=1) (e:Scalar) (hg:g∈H) :
    step q s e g∈cutOver hq:=
  ⟨H.mul_mem (H.mul_mem (rep_in hs e) hg) (H.inv_mem (rep_in hs _)),
    by rw [step_eval hq hq hs e hg,he,mul_one,sub_self]⟩

theorem step_over (q:Γ₂→Scalar) (s:Γ₂) (e:Scalar) (g:Γ₂) :
    step q s e g*rep s (e+q g)=rep s e*g:=by
  rw [step,inv_mul_cancel_right]

theorem step_prod (hq:CharOn H q) (e:Scalar) (hg:g∈H) (hh:h∈H) :
    step q s e g * step q s (e+q g) h=step q s e (g*h):=by
  unfold step
  rw [hq.2 _ hg _ hh,←add_assoc]
  group

theorem step_cont (hq:CharOn H q) (s:Γ₂) (e:Scalar) :
    Continuous (step q s e):=by
  have h:Continuous (fun g=>rep s (e+q g)):=by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun x=>(hq.1 x).mono fun y hy=>by rw [hy]
  exact (continuous_const.mul continuous_id).mul h.inv

def cor (q r:Γ₂→Scalar) (s:Γ₂) (g:Γ₂) : Scalar:=
  r (step q s 0 g)+r (step q s 1 g)

theorem rotate (f:Scalar→Scalar) (e:Scalar) :
    f (0+e)+f (1+e)=f 0+f 1:=by
  rcases bit_dichotomy e with rfl |rfl
  · rw [zero_add,add_zero]
  rw [zero_add,show (1:Scalar)+1=0 by rfl,add_comm]

theorem corestrict (hq:CharOn H q) (hs:s∈H) (he:q s=1) (hr:CharOn (cutOver hq) r):
    CharOn H (cor q r s):=by
  constructor
  · intro x
    exact ((hr.1.pre (step_cont hq s 0) x).and (hr.1.pre (step_cont hq s 1) x)).mono
      fun _ h=>congrArg₂ (·+·) h.1 h.2
  intro g hg h hh
  unfold cor
  have e:=rotate (fun i=>r (step q s i h)) (q g)
  rw [←step_prod hq 0 hg hh,←step_prod hq 1 hg hh,
    hr.2 _ (step_in hq hs he _ hg) _ (step_in hq hs he _ hh),
    hr.2 _ (step_in hq hs he _ hg) _ (step_in hq hs he _ hh)]
  linear_combination e

theorem cor_split (hq:CharOn H q) (hs:s∈H) (he:q s=1) (hr:CharOn (cutOver hq) r)
    (hg:g∈H) (hh:h∈H) :
    r (step q s 0 g)+r (step q s 0 h)-r (step q s 0 (g*h))=q g*cor q r s h:=by
  rw [←step_prod hq 0 hg hh,hr.2 _ (step_in hq hs he _ hg) _ (step_in hq hs he _ hh),
    zero_add]
  unfold cor
  rcases bit_dichotomy (q g) with hqg|hqg
  · rw [hqg,zero_mul,sub_self]
  rw [hqg,one_mul]
  linear_combination -twice_bit (r (step q s 1 h))

theorem extend_if (hq:CharOn H q) (hs:s∈H) (he:q s=1) (hr:CharOn (cutOver hq) r)
    (h0:∀g∈H,cor q r s g=0) :
    ∃u:Γ₂→Scalar,CharOn H u ∧ ∀g∈cutOver hq,u g=r g:=by
  refine ⟨fun x=>r (step q s 0 x),⟨hr.1.pre (step_cont hq _ _),?_⟩,?_⟩
  · intro x hx y hy
    have h:=cor_split hq hs he hr hx hy
    rw [h0 _ hy,mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  intro g hg
  simp [step,hg.2,rep]

def coin (q b:Γ₂→Scalar) (s:Γ₂) (c:Fn) (e:Scalar) (g:Γ₂) : Scalar:=
  c (step q s e g) (rep s (e+q g))-c (rep s e) g-b (step q s e g)

theorem coin_loc (hq:CharOn H q) (s:Γ₂) (hc:Cocy H c) (hb:Loc b) (e:Scalar) :
    Loc (coin q b s c e):=by
  have h:Continuous (fun g=>rep s (e+q g)):=by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun x=>(hq.1 x).mono fun y hy=>by rw [hy]
  have h1:Loc (fun g=>c (step q s e g) (rep s (e+q g))):=
    hc.1.pre ((step_cont hq s e).prodMk h)
  have h2:Loc (fun g=>c (rep s e) g):=hc.1.pre (continuous_const.prodMk continuous_id)
  intro x
  filter_upwards [h1 x,h2 x,hb.pre (step_cont hq s e) x] with y hy hz he
  unfold coin
  rw [hy,hz,he]

theorem coin_step (hq:CharOn H q) (hs:s∈H) (he:q s=1) (ha:CharOn H a)
    (hc:Cocy H c)
    (hb:∀x∈cutOver hq,∀y∈cutOver hq,c x y-a x*r y=b x+b y-b (x*y))
    (e:Scalar) (hg:g∈H) (hh:h∈H) :
    (a g-q g*a s)*r (step q s (e+q g) h)=
    c g h+coin q b s c e g+coin q b s c (e+q g) h-coin q b s c e (g*h):=by
  have hu:=step_in hq hs he e hg
  have hv:=step_in hq hs he (e+q g) hh
  have h1:=hc.2 _ (rep_in hs e) _ hg _ hh
  have h2:=hc.2 _ hu.1 _ (rep_in hs (e+q g)) _ hh
  have h3:=hc.2 _ hu.1 _ hv.1 _ (rep_in hs (e+q g+q h))
  have h4:=hb _ hu _ hv
  rw [step_over] at h2
  rw [step_over,step_prod hq e hg hh] at h3
  rw [step_eval hq ha hs e hg,step_prod hq e hg hh] at h4
  unfold coin
  rw [hq.2 _ hg _ hh,←add_assoc e]
  linear_combination h1-h2+h3-h4

theorem transfer (hq:CharOn H q) (hs:s∈H) (he:q s=1) (ha:CharOn H a)
    (hr:CharOn (cutOver hq) r) (hc:Cocy H c)
    (h:SplitOn (cutOver hq) (c-sym a r)) :
    SplitOn H (sym a (cor q r s)):=by
  obtain ⟨b,hb,hb'⟩:=h
  let w:=coin q b s c
  refine ⟨fun g=>w 0 g+w 1 g+a s*r (step q s 0 g),?_,?_⟩
  · intro x
    filter_upwards [coin_loc hq s hc hb 0 x,coin_loc hq s hc hb 1 x,
      hr.1.pre (step_cont hq s 0) x] with y e0 e1 e2
    unfold w
    rw [e0,e1,e2]
  intro x hx y hy
  have ht (e:Scalar):=(coin_step (a:=a) (r:=r) (b:=b) hq hs he ha hc hb' e hx hy)
  have h1:=ht 0
  have h2:=ht 1
  have h3:=rotate (fun e=>w e y) (q x)
  have h4:=rotate (fun e=>r (step q s e y)) (q x)
  have h5:=cor_split hq hs he hr hx hy
  dsimp only [w] at h3
  unfold w sym
  unfold cor at h5 ⊢
  linear_combination h1+h2+h3-(a x-q x*a s)*h4-a s*h5+twice_bit (c x y)

#print axioms corestrict
#print axioms extend_if
#print axioms transfer
end DotsCurve.Tower.Binary.Local
end

/-! All nonsplit elementary symbols on an open local subgroup represent
the same binary class. The transfer detects one nonzero such symbol
at each quadratic step. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace DotsCurve.Tower.Binary.Local
open AstraSelmer AstraScalar Filter IntermediateField InfiniteGalois
open scoped Classical Topology

local notation "F" => ℚ_[2]
local notation "Γ₂" => Γ F
variable {H:Subgroup Γ₂} {q a r b:Γ₂→Scalar} {s:Γ₂} {c d e:Fn}
    {x y:Ω F}

theorem combine (hc:SplitOn H c) (hd:SplitOn H d) : SplitOn H (c-d):=by
  obtain ⟨u,hu,he⟩:=hc
  obtain ⟨v,hv,hf⟩:=hd
  refine ⟨u-v,fun x=>((hu x).and (hv x)).mono fun y h=>congrArg₂ (·-·) h.1 h.2,?_⟩
  intro g hg k hk
  simp only [Pi.sub_apply,he _ hg _ hk,hf _ hg _ hk]
  ring

theorem chain (hc:SplitOn H (c-d)) (hd:SplitOn H (d-e)) : SplitOn H (c-e):=by
  have h:(c-d)-(d-e)=c-e:=by
    ext g k
    simp only [Pi.sub_apply]
    linear_combination twice_bit (e g k)-twice_bit (d g k)
  exact h ▸ (combine hc hd)

theorem norm_test (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hr:CharOn H r)
    (hx:Eigen H q x) (hy:Eigen H r y) :
    SplitOn H (sym q r) ↔ BinaryNorm (entry hx) (entry hy):=
  Iff.trans ⟨norm_of_split ho hq hr hx hy,split_of_norm hq hr hx hy⟩ (norm_entry_iff hx hy)

theorem joined (hq:CharOn H q) (hr:CharOn H r) : CharOn H (q+r):=by
  refine ⟨fun x=>((hq.1 x).and (hr.1 x)).mono fun y h=>congrArg₂ (·+·) h.1 h.2,?_⟩
  intro g hg k hk
  simp only [Pi.add_apply,hq.2 _ hg _ hk,hr.2 _ hg _ hk]
  abel

theorem cross (hx:Eigen H q x) (hy:Eigen H r y) : Eigen H (q+r) (x*y):=by
  refine ⟨mul_ne_zero hx.1 hy.1,?_⟩
  intro g hg
  rw [map_mul,hx.2 _ hg,hy.2 _ hg,Pi.add_apply,sgnB_add]
  ring

theorem gap (hq:CharOn H q) (hr:CharOn H r) :
    SplitOn H (sym q r-sym r q):=by
  refine ⟨fun t=> -q t*r t,?_,?_⟩
  · intro x
    filter_upwards [hq.1 x,hr.1 x] with y h1 h2
    rw [h1,h2]
  intro g hg k hk
  change q g*r k-r g*q k= -q g*r g + -q k*r k - -q (g*k)*r (g*k)
  rw [hq.2 _ hg _ hk,hr.2 _ hg _ hk]
  linear_combination -r g*twice_bit (q k)

theorem left_right (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hr:CharOn H r)
    (h:¬SplitOn H (sym q r)) : ¬SplitOn H (sym r q):=by
  obtain ⟨x,hx⟩:=char_eigen ho hq
  obtain ⟨y,hy⟩:=char_eigen ho hr
  exact fun e=>h ((norm_test ho hq hr hx hy).mpr (swap (entry_ne hx)
    ((norm_test ho hr hq hy hx).mp e)))

theorem equal_row (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hr:CharOn H r) (hb:CharOn H b)
    (h:¬SplitOn H (sym q r)) (h':¬SplitOn H (sym q b)) :
    SplitOn H (sym q r-sym q b):=by
  have : FiniteDimensional F (fixedField H):=fixed_finite ho
  obtain ⟨x,hx⟩:=char_eigen ho hq
  obtain ⟨y,hy⟩:=char_eigen ho hr
  obtain ⟨z,hz⟩:=char_eigen ho hb
  have hv:=mt (norm_test ho hq hr hx hy).mpr h
  have hw:=mt (norm_test ho hq hb hx hz).mpr h'
  have he:¬IsSquare (entry hx):=fun h=>hv (sq_left (entry_ne hx) h _)
  have hu:=(Branch.local_index 2 (fixedField H) _ (entry_ne hx) he).2
    _ _ (entry_ne hy) (entry_ne hz) hv hw
  have ht:sym q r-sym q b=sym q (r+b):=by
    ext g k
    change q g*r k-q g*b k=q g*(r k+b k)
    linear_combination -q g*twice_bit (b k)
  rw [ht]
  apply (norm_test ho hq (joined hr hb) hx (cross hy hz)).mpr
  rw [show entry (cross hy hz)=entry hy*entry hz from Subtype.ext (mul_pow y z 2)]
  exact hu

theorem equal_column (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (ha:CharOn H a)
    (hr:CharOn H r) (h:¬SplitOn H (sym q r)) (h':¬SplitOn H (sym a r)) :
    SplitOn H (sym q r-sym a r):=
  chain (gap hq hr) (chain
    (equal_row ho hr hq ha (left_right ho hq hr h) (left_right ho ha hr h')) (gap hr ha))

theorem between (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hr:CharOn H r)
    (ha:CharOn H a) (hb:CharOn H b)
    (h:¬SplitOn H (sym q r)) (h':¬SplitOn H (sym a b)) :
    SplitOn H (sym q r-sym a b):=by
  by_cases h1:SplitOn H (sym q b)
  · by_cases h2:SplitOn H (sym a r)
    · have hm:¬SplitOn H (sym q (r+b)):=by
        intro ht
        apply h
        convert combine ht h1 using 1
        ext g k
        change q g*r k=q g*(r k+b k)-q g*b k
        ring
      have hn:¬SplitOn H (sym a (r+b)):=by
        intro ht
        apply h'
        convert combine ht h2 using 1
        ext g k
        change a g*b k=a g*(r k+b k)-a g*r k
        ring
      have hu:=joined hr hb
      exact chain (equal_row ho hq hr hu h hm) (chain
        (equal_column ho hq ha hu hm hn) (equal_row ho ha hu hb hn h'))
    exact chain (equal_column ho hq ha hr h h2) (equal_row ho ha hr hb h2 h')
  exact chain (equal_row ho hq hr hb h h1) (equal_column ho hq ha hb h1 h')

theorem root_bit (d:fixedField H) (hd:d≠0) :
    ∃q:Γ₂→Scalar,CharOn H q ∧ ∃x:Ω F,Eigen H q x ∧ x^2=d.val:=by
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq d.val (show 0<2 by decide)
  have hr0:r≠0:=by intro e;apply hd;exact Subtype.ext (by rw [←hr,e];norm_num)
  let q:Γ₂→Scalar:=fun σ=>if σ r=r then 0 else 1
  have he:Eigen H q r:=by
    refine ⟨hr0,?_⟩
    intro σ hσ
    have hs:(σ r)^2=r^2:=by
      rw [←map_pow,hr,(mem_fixedField_iff H _).mp d.property σ hσ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · simp [q,h,sgnB]
    have hne:σ r≠r:=by
      intro he
      rw [he] at h
      apply hr0
      linear_combination (norm:=ring) h/2
    simpa only [q,if_neg hne,sgnB,one_ne_zero,↓reduceIte,neg_one_mul] using h
  refine ⟨q,⟨?_,?_⟩,r,he,hr⟩
  · intro σ
    have hu:=stabilizer_isOpen_of_isIntegral (K:=F) r
    have hs:Continuous (fun τ:Γ₂=>σ⁻¹*τ):=by fun_prop
    have ht:σ⁻¹*σ∈MulAction.stabilizer Γ₂ r:=by
      rw [inv_mul_cancel];exact Subgroup.one_mem _
    filter_upwards [(hs.continuousAt (x:=σ)).eventually (hu.mem_nhds ht)] with τ hτ
    have hv:(σ⁻¹*τ) r=r:=hτ
    have hw:τ r=σ r:=by
      simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg σ hv
    simp only [q,hw]
  intro σ hσ τ hτ
  apply sgnB_inj (k:=F)
  apply mul_right_cancel₀ hr0
  rw [←he.2 _ (H.mul_mem hσ hτ),AlgEquiv.mul_apply,he.2 _ hτ,map_mul,sgnB_map,
    he.2 _ hσ,sgnB_add]
  ring


theorem nontrivial (ho:IsOpen (H:Set Γ₂)) (hr:CharOn H r)
    {s:Γ₂} (hs:s∈H) (he:r s=1) :
    ∃a:Γ₂→Scalar,CharOn H a ∧ ¬SplitOn H (sym a r):=by
  have : FiniteDimensional F (fixedField H):=fixed_finite ho
  obtain ⟨x,hx⟩:=char_eigen ho hr
  obtain ⟨d,hd,h⟩:=(Branch.local_index 2 (fixedField H) _ (entry_ne hx)
    (entry_nonsquare hx hs he)).1
  obtain ⟨a,ha,y,hy,he⟩:=root_bit d hd
  refine ⟨a,ha,?_⟩
  have he':entry hy=d:=Subtype.ext he
  apply left_right ho hr ha
  rwa [norm_test ho hr ha hx hy,he']

theorem no_full (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hs:s∈H) (he:q s=1) :
    ∃r:Γ₂→Scalar,CharOn (cutOver hq) r ∧ ¬∃u:Γ₂→Scalar,CharOn H u ∧ ∀g∈cutOver hq,u g=r g:=by
  let K:=fixedField H
  let L:=fixedField (cutOver hq)
  have hf:FiniteDimensional F K:=fixed_finite ho
  have hh:FiniteDimensional F L:=fixed_finite (cutOver_open ho hq)
  have hKL:K≤L:=fun z hz=>(mem_fixedField_iff _ z).mpr
    (fun g hg=>(mem_fixedField_iff _ z).mp hz g hg.1)
  let f:K→ₐ[F]L:=IntermediateField.inclusion hKL
  let φ:=classPush f.toRingHom
  have hn:¬Function.Injective φ:=by
    obtain ⟨x,hx⟩:=char_eigen ho hq
    let z:=Units.mk0 (entry hx) (entry_ne hx)
    let y:L:=⟨x,(mem_fixedField_iff _ x).mpr (root_fixed hx hq)⟩
    have hs:IsSquare (f (entry hx)):=⟨y,Subtype.ext (sq x)⟩
    intro hi
    apply entry_nonsquare hx ‹s∈H› he
    apply (cls_one z).mp
    apply hi
    rw [map_one]
    exact (cls_one (Units.map f.toRingHom.toMonoidHom z)).mpr hs
  have hle:Nat.card (Classes K)≤Nat.card (Classes L):=by
    rw [Branch.count 2 K,Branch.count 2 L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Branch.finite_base _ two_ne_zero)
      (LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective))
  have hp':0<Nat.card (Classes K):=by
    rw [Branch.count 2 K]
    exact mul_pos (by decide) (pow_pos (Branch.finite_base _ two_ne_zero) _)
  have : Finite (Classes K):=Nat.finite_of_card_ne_zero hp'.ne'
  by_contra! h
  apply hn
  refine (Function.Surjective.bijective_of_nat_card_le (f:=φ) ?_ hle).1
  intro t
  obtain ⟨y,rfl⟩:=QuotientGroup.mk'_surjective (Squares L) t
  obtain ⟨r,hr,x,hx,hx'⟩:=root_bit (H:=cutOver hq) (y:L) y.ne_zero
  obtain ⟨u,hu,hu'⟩:=h r hr
  obtain ⟨w,hw⟩:=char_eigen ho hu
  let z:=Units.mk0 (entry hw) (entry_ne hw)
  refine ⟨classMap K z,?_⟩
  change classMap L (Units.map f.toRingHom.toMonoidHom z)=classMap L y
  apply (cls_eq _ _).mpr
  have hm:w*x∈L:=(mem_fixedField_iff _ _).mpr (by
    intro g hg
    rw [map_mul,hw.2 g hg.1,hx.2 g hg,hu' g hg]
    have h:=sgnB_sq (k:=F) (r g)
    linear_combination (w*x)*h)
  refine ⟨⟨w*x,hm⟩,Subtype.ext ?_⟩
  change w^2*(y:L).val=w*x*(w*x)
  rw [←hx']
  ring

theorem empty_split : SplitOn H 0:=
  ⟨fun _=>0,fun _=>Eventually.of_forall fun _=>rfl,by intros;simp⟩

theorem empty_cocy : Cocy H 0:=
  ⟨fun _=>Eventually.of_forall fun _=>rfl,by intros;simp⟩

theorem lost (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hs:s∈H) (he:q s=1)
    (hc:Cocy H c) :
    ∃a r:Γ₂→Scalar,CharOn (cutOver hq) a ∧ CharOn (cutOver hq) r ∧
      ¬SplitOn (cutOver hq) (sym a r) ∧ ¬SplitOn (cutOver hq) (c-sym a r):=by
  obtain ⟨r,hr,h⟩:=no_full ho hq hs he
  have ht:∃t∈H,cor q r s t=1:=by
    by_contra! hh
    exact h (extend_if hq hs he hr fun t ht=>(bit_dichotomy _).resolve_right (hh t ht))
  obtain ⟨t,ht,he'⟩:=ht
  obtain ⟨a,ha,hv⟩:=nontrivial ho (corestrict hq hs he hr) ht he'
  exact ⟨a,r,⟨ha.1,fun g hg k hk=>ha.2 g hg.1 k hk.1⟩,hr,
    fun e=>hv (transfer hq hs he ha hr empty_cocy (combine empty_split e)),
    fun e=>hv (transfer hq hs he ha hr hc e)⟩

#print axioms between
#print axioms nontrivial
#print axioms no_full
#print axioms lost
end DotsCurve.Tower.Binary.Local
end

/-! Binary local H² on the actual dyadic field, bounded by the one
universal nonsplit symbol. The induction uses only one quadratic
step in an arbitrary finite two-group quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace DotsCurve.Tower.Binary.Local
open AstraSelmer Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
local notation "Γ₂" => Γ F
variable {H J:Subgroup Γ₂} {q b:Γ₂→Scalar} {s:Γ₂} {c:Fn}

def adjust (c:Fn) (b:Γ₂→Scalar) : Fn:=fun σ τ=>c σ τ-(b σ+b τ-b (σ*τ))
def extendSection (q:Γ₂→Scalar) (s:Γ₂) (c:Fn) (b:Γ₂→Scalar) : Γ₂→Scalar:=
  fun σ=>if q σ=0 then b σ else b (σ*s⁻¹)-c (σ*s⁻¹) s

theorem bit_coset (hq:CharOn H q) (hs:s∈H) (he:q s=1)
    {u:Γ₂} (hu:u∈H) (hn:q u≠0) : u*s⁻¹∈cutOver hq:=
  char_coset hq hs he hu ((bit_dichotomy _).resolve_left hn)

theorem Cocy.pre {X : Type} [TopologicalSpace X] (hc:Cocy H c)
    {f g : X → Γ₂} (hf : Continuous f) (hg : Continuous g) :
    Loc (fun x => c (f x) (g x)) :=
  hc.1.pre (hf.prodMk hg)

theorem Cocy.change {c : Fn} (hc : Cocy H c)
    {b : Γ₂ → Scalar} (hb : Loc b) : Cocy H (adjust c b) := by
  constructor
  · intro p
    filter_upwards [hc.1 p,hb.pre continuous_fst p,hb.pre continuous_snd p,
      hb.pre continuous_mul p] with t e h₁ h₂ h₃
    unfold adjust
    rw [e,h₁,h₂,h₃]
  intro σ hσ τ hτ υ hυ
  unfold adjust
  rw [mul_assoc]
  linear_combination hc.2 σ hσ τ hτ υ hυ

theorem Cocy.extend_lc (hq : CharOn H q) (s : Γ₂) (hc : Cocy H c) (hb : Loc b) :
    Loc (extendSection q s c b) := by
  intro σ
  have hm : Continuous (fun x : Γ₂ => x*s⁻¹) := by fun_prop
  filter_upwards [hq.1 σ,hb σ,hb.pre hm σ,hc.pre hm (continuous_const (y:=s)) σ]
    with τ hq' e f g
  unfold extendSection
  rw [hq',e,f,g]

theorem Cocy.adjust_zero (hq : CharOn H q) (hs : s∈H) (hq1 : q s=1)
    (hc : Cocy H c)
    (he : ∀ σ ∈ cutOver hq, ∀ τ ∈ cutOver hq, c σ τ=b σ+b τ-b (σ*τ))
    {σ τ : Γ₂} (hσ : σ∈cutOver hq) (hτ : τ∈H) :
    adjust c (extendSection q s c b) σ τ=0 := by
  unfold adjust extendSection
  rw [ite_eq_left hσ.2,hq.2 _ hσ.1 _ hτ,hσ.2,zero_add]
  by_cases ht : q τ=0
  · rw [ite_eq_left ht,ite_eq_left ht,he σ hσ τ ⟨hτ,ht⟩,sub_self]
  rw [ite_eq_right ht,ite_eq_right ht,mul_assoc]
  have hh := he σ hσ (τ*s⁻¹) (bit_coset hq hs hq1 hτ ht)
  have eq := hc.2 σ hσ.1 (τ*s⁻¹) (bit_coset hq hs hq1 hτ ht).1 s hs
  rw [inv_mul_cancel_right] at eq
  linear_combination hh-eq

theorem Cocy.single_symbol (hq : CharOn H q) (hs : s∈H) (hq1 : q s=1)
    (hc : Cocy H c)
    (hz : ∀ σ ∈ cutOver hq, ∀ τ ∈ H, c σ τ=0) :
    CharOn H (c s) ∧ ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=sym q (c s) σ τ := by
  have he (σ : Γ₂) (hσ : σ∈H) (τ : Γ₂) (hτ : τ∈H) : c σ τ=q σ*c s τ := by
    by_cases hq0 : q σ=0
    · rw [hz _ ⟨hσ,hq0⟩ _ hτ,hq0,zero_mul]
    have hh := bit_coset hq hs hq1 hσ hq0
    have hh' := hc.2 (σ*s⁻¹) hh.1 s hs τ hτ
    rw [hz _ hh _ hs,hz _ hh _ (H.mul_mem hs hτ),inv_mul_cancel_right,zero_add,add_zero] at hh'
    rw [(bit_dichotomy _).resolve_left hq0,one_mul,hh']
  refine ⟨⟨hc.pre (continuous_const (y:=s)) continuous_id,?_⟩,he⟩
  intro σ hσ τ hτ
  have ht := hc.2 s hs σ hσ τ hτ
  rw [he _ (H.mul_mem hs hσ) _ hτ,he _ hσ _ hτ,hq.2 _ hs _ hσ,hq1] at ht
  linear_combination -ht

theorem push_up (hq:CharOn H q) (hs:s∈H) (he:q s=1)
    (hc:Cocy H c) (hv:SplitOn (cutOver hq) c) :
    ∃r:Γ₂→Scalar,CharOn H r ∧ SplitOn H (c-sym q r):=by
  obtain ⟨b,hb,e⟩:=hv
  have hu:=Cocy.extend_lc hq s hc hb
  have hd:=hc.change hu
  obtain ⟨hψ,heq⟩:=Cocy.single_symbol hq hs he hd
    (fun _ hσ _ hτ=>Cocy.adjust_zero hq hs he hc e hσ hτ)
  refine ⟨_,hψ,_,hu,?_⟩
  intro g hg k hk
  rw [Pi.sub_apply,Pi.sub_apply,←heq _ hg _ hk]
  unfold adjust
  abel

theorem erases (ho:IsOpen (H:Set Γ₂)) (hq:CharOn H q) (hs:s∈H) (he:q s=1)
    (hc:Cocy H c) {a r:Γ₂→Scalar} (ha:CharOn (cutOver hq) a)
    (hr:CharOn (cutOver hq) r) (h:SplitOn (cutOver hq) (c-sym a r)) :
    SplitOn (cutOver hq) c:=by
  by_cases hw:SplitOn (cutOver hq) (sym a r)
  · have ht:=chain (e:=0) h (by simpa using hw)
    simpa using ht
  obtain ⟨u,v,hu,hv,h₁,h₂⟩:=lost ho hq hs he hc
  exact (h₂ (chain h (between (cutOver_open ho hq) ha hr hu hv hw h₁))).elim

variable {Q:Type} [Group Q] [Finite Q]
def down (β:H→*Q) (h:J≤H) : J→*Q:=β.comp (Subgroup.inclusion h)

theorem down_loc {β:H→*Q} (h:J≤H) (hβ:Loc β) : Loc (down β h):=
  hβ.pre (show Continuous (Subgroup.inclusion h) from continuous_subtype_val.subtype_mk _)

theorem down_range (β:H→*Q) (h:J≤H) :
    (down β h).range≤β.range:=by
  rintro _ ⟨x,rfl⟩
  exact ⟨Subgroup.inclusion h x,rfl⟩


theorem shrink (ho:IsOpen (H:Set Γ₂)) (β:H→*Q) (hβ:Loc β)
    (hp:∃n:ℕ,Nat.card Q=2^n) (hn:∃x:H,β x≠1) :
    ∃q:Γ₂→Scalar,∃hq:CharOn H q,(∃s∈H,q s=1) ∧
      ∃h:cutOver hq≤H,Nat.card (down β h).range<Nat.card β.range:=by
  obtain ⟨q,hq,⟨s,hs,he⟩,hh⟩:=bit_of_image ho β hβ hp hn
  have h:cutOver hq≤H:=fun _ hx=>hx.1
  refine ⟨q,hq,⟨s,hs,he⟩,h,reduce_image _ _ (down_range β h) (s:=⟨s,hs⟩) ?_⟩
  intro z ez
  have e:=hh ⟨z.val,z.property.1⟩ ⟨s,hs⟩ ez
  exact zero_ne_one (z.property.2.symm.trans (e.trans he))

theorem express (hp:∃l:ℕ,Nat.card Q=2^l)
    (k:ℕ) (c:Fn) (H:Subgroup Γ₂) (ho:IsOpen (H:Set Γ₂))
    (hc:Cocy H c) (β:H→*Q) (hl:Loc β)
    (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0)
    (hk:Nat.card β.range<k) :
    ∃q r:Γ₂→Scalar,CharOn H q ∧ CharOn H r ∧ SplitOn H (c-sym q r):=by
  induction k generalizing H with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    by_cases hn:∃x:H,β x≠1
    · obtain ⟨q,hq,⟨s,hs,he⟩,h,hd⟩:=shrink ho β hl hp hn
      have hc':Cocy (cutOver hq) c:=
        ⟨hc.1,fun u hu v hv w hw=>hc.2 u hu.1 v hv.1 w hw.1⟩
      obtain ⟨a,r,ha,hr,w⟩:=ih (cutOver hq) (cutOver_open ho hq) hc' (down β h) (down_loc h hl)
        (fun u v=>hz (Subgroup.inclusion h u) (Subgroup.inclusion h v))
        (lt_of_lt_of_le hd (Nat.le_of_lt_succ hk))
      obtain ⟨b,hb,hu⟩:=push_up hq hs he hc (erases ho hq hs he hc ha hr w)
      exact ⟨q,b,hq,hb,hu⟩
    push Not at hn
    have h0:CharOn H (fun _=>0):=
      ⟨fun _=>Eventually.of_forall fun _=>rfl,by intros;simp⟩
    refine ⟨_,_,h0,h0,fun _=>0,fun _=>Eventually.of_forall fun _=>rfl,?_⟩
    intro u hu v hv
    simpa [sym] using hz ⟨u,hu⟩ ⟨v,hv⟩ (hn _) (hn _)

def Admits (c:Fn) : Prop:=
  Loc (fun z:Γ₂×Γ₂=>c z.1 z.2) ∧
    (∀σ τ υ,c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ)) ∧
    ∃U:Subgroup Γ₂,IsOpen (U:Set Γ₂) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀σ∈U,∀τ∈U,c σ τ=0

theorem generate (hc:Admits c) :
    ∃q r:Γ₂→Scalar,CharOn ⊤ q ∧ CharOn ⊤ r ∧ SplitOn ⊤ (c-sym q r):=by
  obtain ⟨hl,hc,U,hU,hn,⟨k,hk⟩,hz⟩:=hc
  letI : U.Normal:=hn
  have hf:Nat.card (Γ₂ ⧸ U)=2^k:=hk
  letI : Finite (Γ₂ ⧸ U):=Nat.finite_of_card_ne_zero (hf.symm ▸ pow_ne_zero k (by decide))
  let β: (⊤:Subgroup Γ₂)→*(Γ₂ ⧸ U):=(QuotientGroup.mk' U).comp (⊤:Subgroup Γ₂).subtype
  refine express ⟨k,hf⟩ (Nat.card β.range+1) c ⊤ isOpen_univ
    ⟨hl,fun g _ k _ u _=>hc g k u⟩ β ((digit_of_open U hU).pre continuous_subtype_val)
    ?_ (Nat.lt_succ_self _)
  exact fun u v hu hv=>hz _ ((QuotientGroup.eq_one_iff u.val).mp hu) _
    ((QuotientGroup.eq_one_iff v.val).mp hv)

theorem two_labels (c d:Fn) (hc:Admits c) (hd:Admits d)
    (hn:¬SplitOn ⊤ c) (hm:¬SplitOn ⊤ d) :
    SplitOn ⊤ (fun g h=>c g h-d g h):=by
  obtain ⟨a,r,ha,hr,h⟩:=generate hc
  obtain ⟨q,b,hq,hb,h'⟩:=generate hd
  have he:¬SplitOn ⊤ (sym a r):=fun e=>hn (by simpa only [sub_zero] using chain (e:=0) h (by simpa using e))
  have hf:¬SplitOn ⊤ (sym q b):=fun e=>hm (by simpa only [sub_zero] using chain (e:=0) h' (by simpa using e))
  have hv:SplitOn ⊤ (sym q b-d):=by
    simpa only [zero_sub,neg_sub] using combine empty_split h'
  change SplitOn ⊤ (c-d)
  exact chain h (chain (between (H:=⊤) isOpen_univ ha hr hq hb he hf) hv)

#print axioms push_up
#print axioms erases
#print axioms express
#print axioms two_labels
end DotsCurve.Tower.Binary.Local
