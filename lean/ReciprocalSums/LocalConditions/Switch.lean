import ReciprocalSums.Descent.LocalSpin

/-! Reciprocity away from a single finite place, permitted to vary with the inert
prime chosen for the next derivative. Adapted from ReceiverQuadratic{Hole,Approx,
Bridge,Global}. No decomposition image, squareclass or character is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField Fibre
open scoped Classical Topology

def mutable_missing (ℓ:ℕ) [Fact ℓ.Prime] (H:Subgroup G) (a:G) (v:Site) (b:G) : Prop :=
  v=(site ℓ) ∧ ∃t∈H,∃s:Γ (atSite (site ℓ)),b=t*a*resGal (placeMap (site ℓ)) s

variable {ℓ:ℕ} [Fact ℓ.Prime]
variable {H J:Subgroup G} {a b:G} {c:Function2} {q r:G→Scalar} {x y:Ω ℚ}

theorem mutable_same_corner (h:mutable_missing ℓ H a (site ℓ) b) :
    spot (localCopy H (site ℓ) b)=spot (localCopy H (site ℓ) a):=by
  obtain ⟨_,t,ht,s,rfl⟩:=h
  apply same.mpr
  refine ⟨s,?_⟩
  intro z
  have he:t⁻¹ z.val=z.val:=(mem_fixedField_iff H _).mp z.property _ (H.inv_mem ht)
  change s (atRoot (site ℓ) (t*a*resGal (placeMap (site ℓ)) s) z.val)=atRoot (site ℓ) a z.val
  simp only [atRoot,mul_inv_rev,AlgEquiv.mul_apply,he]
  rw [←over_act,←AlgEquiv.mul_apply,mul_inv_cancel]
  rfl

theorem mutable_keep_corner (hq:IsBit H q) {s:Γ (atSite (site ℓ))}
    (hs:s∈decomp H (site ℓ) a) (he:q (twistedRes (site ℓ) a s)=1) :
    ∀v b,mutable_missing ℓ H a v b→mutable_missing ℓ (cut hq) a v b:=by
  rintro _ _ ⟨rfl,t,ht,u,rfl⟩
  refine ⟨rfl,?_⟩
  by_cases hv:q t=0
  · exact ⟨t,⟨ht,hv⟩,u,rfl⟩
  have h':=bit_coset hq (show twistedRes (site ℓ) a s∈H from hs) he ht hv
  refine ⟨_,h',s*u,?_⟩
  change t*a*resGal _ u=t*(a*resGal _ s*a⁻¹)⁻¹*a*resGal _ (s*u)
  rw [map_mul]
  group

section
variable {Q:Type} [Group Q] {β:H→*Q}

def mutable_corner (ℓ:ℕ) [Fact ℓ.Prime] (H:Subgroup G) (a:G) : decomp H (site ℓ) a→*H where
  toFun s:=⟨twistedRes (site ℓ) a s.val,s.property⟩
  map_one':=Subtype.ext (map_one _)
  map_mul' s t:=Subtype.ext (map_mul _ _ _)

theorem mutable_corner_cont (H:Subgroup G) (a:G):Continuous (mutable_corner ℓ H a):=
  ((twistedRes (site ℓ) a).continuous.comp continuous_subtype_val).subtype_mk _

theorem mutable_drop_corner (hj:J≤H) (ha:Away (mutable_missing ℓ H a) H c)
    (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0)
    (ht:∀u:decomp H (site ℓ) a,β (mutable_corner ℓ H a u)=1) :
    Away (mutable_missing ℓ J a) J c:=by
  intro v b _
  by_cases he:mutable_missing ℓ H a v b
  · obtain ⟨rfl,t,ht',s,rfl⟩:=he
    have hc (σ:Γ (atSite (site ℓ))) (hσ:twistedRes (site ℓ) (t*a*resGal (placeMap (site ℓ)) s) σ∈J) :
        β ⟨_,hj hσ⟩=1:=by
      let w:=s*σ*s⁻¹
      have hw:twistedRes (site ℓ) a w=t⁻¹*twistedRes (site ℓ) (t*a*resGal (placeMap (site ℓ)) s) σ*t:=by
        change a*resGal _ (s*σ*s⁻¹)*a⁻¹=t⁻¹*((t*a*resGal _ s)*resGal _ σ*
          (t*a*resGal _ s)⁻¹)*t
        rw [map_mul,map_mul,map_inv]
        group
      have hw':w∈decomp H (site ℓ) a:=show twistedRes (site ℓ) a w∈H by
        rw [hw];exact H.mul_mem (H.mul_mem (H.inv_mem ht') (hj hσ)) ht'
      have hf:=ht ⟨w,hw'⟩
      let i:H:=⟨t,ht'⟩
      let j:H:=⟨_,hj hσ⟩
      rw [show mutable_corner ℓ H a ⟨w,hw'⟩=i⁻¹*j*i from Subtype.ext hw,
        map_mul,map_mul,map_inv] at hf
      change β j=1
      calc β j=β i*((β i)⁻¹*β j*β i)*(β i)⁻¹:=by group
           _=1:=by rw [hf,mul_one,mul_inv_cancel]
    refine ⟨fun _=>0,fun _=>Eventually.of_forall (fun _=>rfl),?_⟩
    intro σ hσ τ hτ
    rw [zero_add,sub_zero]
    exact hz _ _ (hc σ hσ) (hc τ hτ)
  obtain ⟨f,hf,h⟩:=ha v b he
  exact ⟨f,hf,fun σ hσ τ hτ=>h σ (hj hσ) τ (hj hτ)⟩

end

theorem mutable_verify_copy (ho:IsOpen (H:Set G)) (hq:IsBit H q) (hr:IsBit H r)
    (hx:Eigen H q x) (hy:Eigen H r y) (ha:Away (mutable_missing ℓ H a) H (Cup q r))
    (v:Site) (b:G) (hb:¬mutable_missing ℓ H a v b) :
    BinaryNorm (ingress (localCopy H v b) (entry hx))
      (ingress (localCopy H v b) (entry hy)):=by
  obtain ⟨u,w,hu,hw,e⟩:=norm_of_split (decomp_open ho v b)
    (char_at hq v b) (char_at hr v b) (root_at hx v b) (root_at hy v b) (ha v b hb)
  have hu':u∈hull (localCopy H v b):=by
    rw [copy_eq,generated_eq ho];exact (mem_fixedField_iff _ _).mpr hu
  have hw':w∈hull (localCopy H v b):=by
    rw [copy_eq,generated_eq ho];exact (mem_fixedField_iff _ _).mpr hw
  refine ⟨⟨u,hu'⟩,⟨w,hw'⟩,Subtype.ext ?_⟩
  change u^2-rootHom v b (x^2)*w^2=rootHom v b (y^2)
  rw [map_pow,map_pow]
  exact e

end ReciprocalSums.EllipticCurves.Tower.Binary

namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Selmer NumberField IsLocalRing IsDiscreteValuationRing
open scoped Classical nonZeroDivisors

variable {K:Type} [Field K] [NumberField K]

theorem mutable_close_square {R:Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {t:R} [HenselianRing R (Ideal.span {t})]
    (ht:¬IsUnit t) (z:R) : IsUnit (1+4*t*z) ∧ IsSquare (1+4*t*z) :=by
  have hu:IsUnit (1+4*t*z):=by
    have hu:IsUnit ((1+4*t*z)+t*(-4*z)):=by convert isUnit_one (M:=R) using 1;ring
    rcases isUnit_or_isUnit_of_isUnit_add hu with h|h
    · exact h
    exact (ht (isUnit_of_mul_isUnit_left h)).elim
  refine ⟨hu,(Disc.detected ht hu).mp ?_⟩
  rw [show Disc.red (4*t) (1+4*t*z)=Disc.red (4*t) 1 from
    Disc.same.mpr ⟨z,by ring⟩,map_one]
  exact ⟨1,(one_mul _).symm⟩

variable {ℓ:ℕ} [Fact ℓ.Prime]
theorem mutable_approximate_at (v:Place ℚ_[ℓ] K) (u:hull (head v)) (hu:u≠0) :
    ∃d:K,d≠0 ∧ IsSquare (ingress (head v) d*u) := by
  let x:=head v
  let A:=Integral x
  let f:=algebraMap A (hull x)
  have hn:¬IsUnit (ℓ:A):=(state x).2.2.1
  have : IsAdicComplete (Ideal.span {(ℓ:A)}) A:=(state x).2.1
  obtain ⟨a,b,hb,he⟩:=IsFractionRing.div_surjective A u
  have hb':b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb'':f b≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A (hull x))).mpr hb'
  have ha:a≠0:=by intro h;apply hu;rw [←he,h,map_zero,zero_div]
  have ht:4*(ℓ:A)*(a*b)≠0:=mul_ne_zero (mul_ne_zero (by norm_num)
    (Nat.cast_ne_zero.mpr (Fact.out (p:=ℓ.Prime)).ne_zero)) (mul_ne_zero ha hb')
  obtain ⟨π,hπ⟩:=exists_irreducible A
  obtain ⟨n,h⟩:=associated_pow_irreducible ht hπ
  have hp:π∣(ℓ:A):=Ideal.mem_span_singleton.mp (by rw [←hπ.maximalIdeal_eq];exact hn)
  obtain ⟨y,hy⟩:=lift_digits v n (a*b)
  have hy':(ℓ:A)^n∣send x y-a*b:=hy
  obtain ⟨z,hz⟩:=dvd_trans (dvd_trans h.dvd (pow_dvd_pow_of_dvd hp n)) hy'
  have hy₀:send x y=a*b*(1+4*(ℓ:A)*z):=by linear_combination hz
  obtain ⟨hs,t,ht'⟩:=mutable_close_square hn z
  refine ⟨(y:K),?_,?_⟩
  · intro e
    have h₀:send x y=0:=by rw [show y=0 by exact Subtype.ext e,map_zero]
    exact mul_ne_zero (mul_ne_zero ha hb') hs.ne_zero (hy₀.symm.trans h₀)
  change IsSquare (f (send x y)*u)
  change f a/f b=u at he
  rw [hy₀,ht',←he,map_mul,map_mul,map_mul]
  refine ⟨f a*f t,?_⟩
  field_simp

theorem mutable_approximate (x:View ℚ_[ℓ] K) (u:hull x) (hu:u≠0) :
    ∃d:K,d≠0 ∧ IsSquare (ingress x d*u):=by
  obtain ⟨g,hg⟩:=same.mp (realized (spot x))
  have hg' (a:K):g⁻¹ (x a)=head (spot x) a:=by rw [←hg];exact g.symm_apply_apply _
  let z:hull (head (spot x)):=⟨g⁻¹ u,mem_turn hg' u.property⟩
  have hz:z≠0:=by
    intro h
    have hu':g⁻¹ u=0:=congrArg Subtype.val h
    exact hu (Subtype.ext ((map_eq_zero_iff _ g.symm.injective).mp hu'))
  obtain ⟨d,hd,t,ht⟩:=mutable_approximate_at (spot x) z hz
  refine ⟨d,hd,⟨g t,mem_turn hg t.property⟩,Subtype.ext ?_⟩
  have e:=congrArg (fun a:hull (head (spot x))=>g a) ht
  change g (head (spot x) d*g⁻¹ u)=g ((t:Ω ℚ_[ℓ])*t) at e
  rw [map_mul,map_mul,hg,show g (g⁻¹ u)=u from g.apply_symm_apply _] at e
  exact e

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre

namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField Fibre InfiniteGalois
open scoped Classical Topology
variable {ℓ:ℕ} [Fact ℓ.Prime]
variable {H:Subgroup G} {a:G}

theorem mutable_match_bit (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    {r:Γ (atSite (site ℓ))→Scalar} (hr:CharOn (decomp H (site ℓ) a) r) :
    ∃q:G→Scalar,IsBit H q ∧ ∀s∈decomp H (site ℓ) a,q (twistedRes (site ℓ) a s)=r s:=by
  obtain ⟨y,hy⟩:=char_eigen (decomp_open ho (site ℓ) a) hr
  let j:=localCopy H (site ℓ) a
  have hj:hull j=fixedField (decomp H (site ℓ) a):=
    (copy_eq _ _ _).trans (generated_eq ho (site ℓ) a)
  let u:hull j:=⟨y^2,by rw [hj];exact (entry hy).property⟩
  have hu:u≠0:=by intro h;exact pow_ne_zero 2 hy.1 (congrArg Subtype.val h)
  obtain ⟨d,hd,z,hz⟩:=mutable_approximate (ℓ:=ℓ) (K:=fixedField H) j u hu
  obtain ⟨q,hq,x,hx,hxd⟩:=root_bit d hd
  refine ⟨q,hq,local_agree (root_at hx (site ℓ) a) hy z.val ?_ ?_⟩
  · exact (mem_fixedField_iff _ _).mp (hj ▸ z.property)
  have he:=congrArg (hull j).val hz
  change rootHom (site ℓ) a d.val*y^2=z.val*z.val at he
  change (rootHom (site ℓ) a x)^2*y^2=z.val^2
  rw [←map_pow,hxd]
  exact he.trans (sq z.val).symm

section
variable {H J:Subgroup G} {a:G} {c:Function2} {q:G→Scalar}
    {Q:Type} [Group Q] [Finite Q] {β:H→*Q}

omit [Finite Q] in
theorem mutable_down_corner (β:H→*Q) (h:J≤H) (a:G) :
    ((down β h).comp (mutable_corner ℓ J a)).range≤(β.comp (mutable_corner ℓ H a)).range:=by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h (show twistedRes (site ℓ) a x.val∈J from x.property)⟩,rfl⟩

def mutable_measure (ℓ:ℕ) [Fact ℓ.Prime] (a:G) (β:H→*Q) : ℕ :=
  Nat.card β.range+Nat.card (β.comp (mutable_corner ℓ H a)).range

theorem mutable_diminish (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    (hβ:Loc β) (hp:∃n:ℕ,Nat.card Q=2^n)
    (hn:∃x:H,β x≠1) (ha:Away (mutable_missing ℓ H a) H c)
    (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0) :
    ∃q:G→Scalar,∃hq:IsBit H q,(∃s∈H,q s=1) ∧ Away (mutable_missing ℓ (cut hq) a) (cut hq) c ∧
      mutable_measure ℓ a (down β (subcut hq)) < mutable_measure ℓ a β:=by
  by_cases h:∃u:decomp H (site ℓ) a,β (mutable_corner ℓ H a u)≠1
  · obtain ⟨r,hr,⟨s,hs,he⟩,hh⟩:=bit_of_image (k:=atSite (site ℓ))
      (decomp_open ho (site ℓ) a) (β.comp (mutable_corner ℓ H a)) (hβ.pre (mutable_corner_cont (ℓ:=ℓ) _ _)) hp h
    obtain ⟨q,hq,hqr⟩:=mutable_match_bit (ℓ:=ℓ) ho hr
    have hs':twistedRes (site ℓ) a s∈H:=hs
    have hq1:=(hqr s hs).trans he
    refine ⟨q,hq,⟨_,hs',hq1⟩,ha.on_subgroup (subcut hq) (mutable_keep_corner hq hs hq1),?_⟩
    refine Nat.add_lt_add_of_le_of_lt (no_gain _ _ (down_range β (subcut hq)))
      (reduce_image _ _ (mutable_down_corner (ℓ:=ℓ) β (subcut hq) a) (s:=⟨s,hs⟩) ?_)
    intro z ez
    have hu:twistedRes (site ℓ) a z.val∈cut hq:=z.property
    have e:=hh ⟨z.val,hu.1⟩ ⟨s,hs⟩ ez
    have e':(0:Scalar)=1:=hu.2.symm.trans ((hqr z.val hu.1).trans (e.trans he))
    exact zero_ne_one e'
  push Not at h
  obtain ⟨q,hq,⟨s,hs,he⟩,hh⟩:=bit_of_image ho β hβ hp hn
  have hq':IsBit H q:=hq
  refine ⟨q,hq',⟨s,hs,he⟩,mutable_drop_corner (subcut hq') ha hz h,?_⟩
  refine Nat.add_lt_add_of_lt_of_le
    (reduce_image _ _ (down_range β (subcut hq')) (s:=⟨s,hs⟩) ?_)
    (no_gain _ _ (mutable_down_corner (ℓ:=ℓ) β (subcut hq') a))
  intro z ez
  have e:=hh ⟨z.val,z.property.1⟩ ⟨s,hs⟩ ez
  exact zero_ne_one (z.property.2.symm.trans (e.trans he))

end
end ReciprocalSums.EllipticCurves.Tower.Binary

namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer NumberField Divisor Filter Finset
open scoped Classical
variable {K:Type} [Field K] [NumberField K] {a b:K}
variable {ℓ:ℕ} [Fact ℓ.Prime]
theorem mutable_recover (h:DefectZero K) (ha:a≠0) (hb:b≠0)
    (w:Place ℚ_[ℓ] K)
    (ho:∀p:ℕ,∀ [hp₁:Fact p.Prime],p≠ℓ→∀v:Place ℚ_[p] K,localSign v a b=0)
    (ht:∀v:Place ℚ_[ℓ] K,v≠w→localSign v a b=0) : localSign w a b=0:=by
  obtain ⟨n,hn,hs⟩:=((eventually_gt_atTop (ℓ:ℕ)).and (h a b ha hb)).exists
  unfold subtotal at hs
  rw [Finset.sum_eq_single_of_mem ℓ (mem_range.mpr hn),byPrime_at,price,
    Finset.sum_eq_single_of_mem w (mem_univ _) (fun v _ hv=>ht v hv)] at hs
  · exact hs
  intro p _ hp
  by_cases he:p.Prime
  · have : Fact p.Prime:=⟨he⟩
    rw [byPrime_at,price]
    exact sum_eq_zero fun v _=>ho p hp v
  rw [byPrime,dif_neg he]

theorem mutable_hasse [IsTotallyComplex K] (h:DefectZero K) (ha:a≠0) (hb:b≠0) (w:Place ℚ_[ℓ] K)
    (ho:∀p:ℕ,∀ [hp₁:Fact p.Prime],p≠ℓ→∀v:Place ℚ_[p] K,localSign v a b=0)
    (ht:∀v:Place ℚ_[ℓ] K,v≠w→localSign v a b=0) : BinaryNorm a b:=by
  apply hasse_all h ha hb
  intro p _ v
  apply zero_iff.mp
  by_cases hp:p=ℓ
  · subst p
    by_cases hv:v=w
    · subst v;exact mutable_recover h ha hb w ho ht
    exact ht v hv
  exact ho p hp v

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre

namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField NumberField Fibre
open scoped Classical Topology

variable {ℓ:ℕ} [Fact ℓ.Prime]
variable {H:Subgroup G} {a:G} {c:Function2} {q r:G→Scalar}

theorem mutable_cup_global (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    [IsTotallyComplex (fixedField H)] (h:DefectZero (fixedField H))
    (hq:IsBit H q) (hr:IsBit H r) (hv:Away (mutable_missing ℓ H a) H (Cup q r)) :
    SplitOn H (Cup q r):=by
  obtain ⟨x,hx⟩:=char_eigen ho hq
  obtain ⟨y,hy⟩:=char_eigen ho hr
  apply (cup_norm_iff ho hq hr hx hy).mpr
  apply (norm_entry_iff hx hy).mpr
  apply Fibre.mutable_hasse (ℓ:=ℓ) h (entry_ne hx) (entry_ne hy) (spot (localCopy H (site ℓ) a))
  · intro p _ hp v
    obtain ⟨b,hb⟩:=exhaust (site p) (head v)
    have he:¬mutable_missing ℓ H a (site p) b:=fun e=>hp
      (congrArg (fun t:Nat.Primes=>t.val) (Option.some.inj e.1))
    apply zero_iff.mpr
    have hm:=mutable_verify_copy ho hq hr hx hy hv (site p) b he
    rw [hb] at hm
    exact hm
  intro v hn
  obtain ⟨b,hb⟩:=exhaust (site ℓ) (head v)
  have he:¬mutable_missing ℓ H a (site ℓ) b:=by
    intro e
    have ht:=mutable_same_corner e
    rw [hb] at ht
    exact hn ((realized v).symm.trans ht)
  apply zero_iff.mpr
  have hm:=mutable_verify_copy ho hq hr hx hy hv (site ℓ) b he
  rw [hb] at hm
  exact hm

theorem mutable_climb {Q:Type} [Group Q] [Finite Q] (hp:∃l:ℕ,Nat.card Q=2^l)
    (k:ℕ) (a:G) (c:Function2) (H:Subgroup G) (ho:IsOpen (H:Set G))
    [NumberField (fixedField H)] [IsTotallyComplex (fixedField H)]
    (h:DefectZero (fixedField H)) (hc:ClassOn H c) (hv:Away (mutable_missing ℓ H a) H c)
    (β:H→*Q) (hl:Loc β) (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0)
    (hk:mutable_measure ℓ a β<k) : SplitOn H c:=by
  induction k generalizing H with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    by_cases hn:∃x:H,β x≠1
    · obtain ⟨q,hq,⟨s,hs,he⟩,ha,hd⟩:=mutable_diminish ho hl hp hn hv hz
      have hO:=cut_open ho hq
      have : FiniteDimensional ℚ (fixedField (cut hq)):=fixed_finite hO
      letI : NumberField (fixedField (cut hq)):=NumberField.of_module_finite ℚ _
      obtain ⟨hcomp,hh⟩:=advance ho hq hs he h
      letI : IsTotallyComplex (fixedField (cut hq)):=hcomp
      refine from_quadratic hq hs he hc hv ?_ (fun r hr hv'=>mutable_cup_global ho h hq hr hv')
      refine ih (cut hq) hO hh (hc.on_subgroup (subcut hq)) ha
        (down β (subcut hq)) (down_loc _ hl) ?_ (lt_of_lt_of_le hd (Nat.le_of_lt_succ hk))
      intro u v hu hv'
      exact hz (Subgroup.inclusion (subcut hq) u) (Subgroup.inclusion (subcut hq) v) hu hv'
    push Not at hn
    refine ⟨fun _=>0,fun _=>Eventually.of_forall fun _=>rfl,?_⟩
    intro u hu v hv'
    simpa using hz ⟨u,hu⟩ ⟨v,hv'⟩ (hn _) (hn _)

theorem mutable_binary_hasse {d:ℚ} {χ:Quad ℚ} (hd:d<0) (hχ:Cuts d χ) (a:G)
    (c:Function2) (hl:Loc (fun z:G×G=>c z.1 z.2))
    (hc:∀σ∈Center.cutGroup χ,∀τ∈Center.cutGroup χ,∀υ∈Center.cutGroup χ,
      c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ))
    (hp:∃U:Subgroup (Center.cutGroup χ), IsOpen (U:Set (Center.cutGroup χ)) ∧
      U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧ ∀σ∈U,∀τ∈U,c σ.val τ.val=0)
    (hv:Away (mutable_missing ℓ (Center.cutGroup χ) a) (Center.cutGroup χ) c) :
    SplitOn (Center.cutGroup χ) c:=by
  let H:=Center.cutGroup χ
  have ho:=Center.cut_open χ
  have : FiniteDimensional ℚ (fixedField H):=fixed_finite ho
  letI : NumberField (fixedField H):=NumberField.of_module_finite ℚ _
  obtain ⟨hcomp,h⟩:=start hd hχ
  letI : IsTotallyComplex (fixedField H):=hcomp
  obtain ⟨U,hU,hn,⟨k,hk⟩,hz⟩:=hp
  letI : U.Normal:=hn
  have hf:Nat.card (H ⧸ U)=2^k:=hk
  letI : Finite (H ⧸ U):=Nat.finite_of_card_ne_zero (hf.symm ▸ pow_ne_zero k (by decide))
  let β:H→*(H ⧸ U):=QuotientGroup.mk' U
  refine mutable_climb (ℓ:=ℓ) ⟨k,hf⟩ (mutable_measure ℓ a β+1) a c H ho h ⟨hl,hc⟩ hv β (digit_of_open U hU)
    ?_ (Nat.lt_succ_self _)
  exact fun u v hu hv'=>hz u ((QuotientGroup.eq_one_iff u).mp hu) v
    ((QuotientGroup.eq_one_iff v).mp hv')


end ReciprocalSums.EllipticCurves.Tower.Binary

namespace ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology
variable {χ:Quad ℚ} {d:ℚ} {e ℓ:ℕ} [Fact ℓ.Prime] {c:G→G→(Ω ℚ)ˣ}

/-- The local nontriviality is at the very prime to be omitted. -/
def InertPlace (χ:Quad ℚ) (ℓ:ℕ) [Fact ℓ.Prime] : Prop :=
  ∃s:Γ (atSite (site ℓ)), χ (twistedRes (site ℓ) 1 s) ≠ 1

theorem unique_over (h:InertPlace χ ℓ) (v:G) :
    mutable_missing ℓ (cutGroup χ) 1 (site ℓ) v:=by
  obtain ⟨s,hs⟩:=h
  change χ (1*resGal (placeMap (site ℓ)) s*1⁻¹)≠1 at hs
  rw [one_mul,inv_one,mul_one] at hs
  refine ⟨rfl,?_⟩
  by_cases hv:χ v=1
  · exact ⟨v,hv,1,by rw [map_one,mul_one,mul_one]⟩
  have he:χ v=χ (resGal (placeMap (site ℓ)) s):=
    ((Int.units_eq_one_or _).resolve_left hv).trans ((Int.units_eq_one_or _).resolve_left hs).symm
  refine ⟨v*(resGal (placeMap (site ℓ)) s)⁻¹,?_,s,by group⟩
  change χ (v*(resGal (placeMap (site ℓ)) s)⁻¹)=1
  rw [map_mul,map_inv,he,mul_inv_cancel]

def AwayInert (χ:Quad ℚ) (ℓ N:ℕ) (c:G→G→(Ω ℚ)ˣ) : Prop :=
  ∀p:ℕ,∀ [hp:Fact p.Prime],p≠ℓ→∀a:G,
    Split (decomp (cutGroup χ) (site p) a) N (localValue (site p) a c)

/-- Obtain the global splitting itself, not just a local value at one embedding. -/
theorem inert_global (hd:d<0) (hχ:Cuts d χ) (hin:InertPlace χ ℓ)
    (hc:Cycle (cutGroup χ) (2^e) c) (hu:Core (cutGroup χ) c)
    (ho:AwayInert χ ℓ (2^e) c) : Split (cutGroup χ) (2^e) c:=by
  have hcl:=(cutGroup χ).isClosed_of_isOpen (Center.cut_open χ)
  have hB:ReciprocalSums.WeilPairing.Descent.Binary (mutable_missing ℓ (cutGroup χ) 1) (cutGroup χ):=
    mutable_binary_hasse (ℓ:=ℓ) hd hχ 1
  refine binary_powers hcl hB e c hc hu ?_
  rintro (_|⟨p,hp⟩) z hz
  · exact blank hc none z (real_bot hd hχ z)
  have : Fact p.Prime:=⟨hp⟩
  refine ho p ?_ z
  intro he
  subst p
  exact hz (unique_over hin z)

end ReciprocalSums.EllipticCurves.Tower.Binary.Compass
end
