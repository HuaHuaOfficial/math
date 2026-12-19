import ReciprocalSums.Descent.QuadraticForms.Hole
import ReciprocalSums.Descent.QuadraticForms.Product
import ReciprocalSums.Descent.QuadraticForms.Germ

/-! A prescribed local squareclass at one dyadic place is represented
over the original number field. The only approximation is the actual
projection of the integral diagonal modulo 2 followed by digit lifting. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Selmer NumberField IsLocalRing IsDiscreteValuationRing
open scoped Classical nonZeroDivisors

variable {K:Type} [Field K] [NumberField K]

theorem lift_digits {p:ℕ} [Fact p.Prime] (v:Place ℚ_[p] K)
    (n:ℕ) (z:Integral (head v)) :
    ∃y:𝓞 K,(p:Integral (head v))^n∣send (head v) y-z:=by
  induction n generalizing z with
  | zero => exact ⟨0,by rw [pow_zero];exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨y,q,hq⟩:=lift v z
    obtain ⟨y',t,ht⟩:=ih q
    refine ⟨y-(p:𝓞 K)*y',-t,?_⟩
    rw [map_sub,map_mul,map_natCast,pow_succ]
    linear_combination hq-(p:Integral (head v))*ht

theorem close_square {R:Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianRing R (Ideal.span {(2:R)})]
    (ht:¬IsUnit (2:R)) (z:R) : IsUnit (1+8*z) ∧ IsSquare (1+8*z) :=by
  have hu:IsUnit (1+8*z):=by
    have hu:IsUnit ((1+8*z)+2*(-4*z)):=by convert isUnit_one (M:=R) using 1;ring
    rcases isUnit_or_isUnit_of_isUnit_add hu with h|h
    · exact h
    exact (ht (isUnit_of_mul_isUnit_left h)).elim
  refine ⟨hu,(Disc.detected ht hu).mp ?_⟩
  rw [show Disc.red (4*(2:R)) (1+8*z)=Disc.red (4*(2:R)) 1 from
    Disc.same.mpr ⟨z,by ring⟩,map_one]
  exact ⟨1,(one_mul _).symm⟩

local notation "L" => ℚ_[2]
theorem approximate_at (v:Place L K) (u:hull (head v)) (hu:u≠0) :
    ∃d:K,d≠0 ∧ IsSquare (ingress (head v) d*u) := by
  let x:=head v
  let A:=Integral x
  let f:=algebraMap A (hull x)
  have hn:¬IsUnit (2:A):=by simpa only [Nat.cast_ofNat] using (state x).2.2.1
  have : IsAdicComplete (Ideal.span {(2:A)}) A:=by
    simpa only [Nat.cast_ofNat] using (state x).2.1
  obtain ⟨a,b,hb,he⟩:=IsFractionRing.div_surjective A u
  have hb':b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb'':f b≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A (hull x))).mpr hb'
  have ha:a≠0:=by intro h;apply hu;rw [←he,h,map_zero,zero_div]
  have ht:(8:A)*(a*b)≠0:=mul_ne_zero (by norm_num) (mul_ne_zero ha hb')
  obtain ⟨π,hπ⟩:=exists_irreducible A
  obtain ⟨n,h⟩:=associated_pow_irreducible ht hπ
  have hp:π∣(2:A):=Ideal.mem_span_singleton.mp (by rw [←hπ.maximalIdeal_eq];exact hn)
  obtain ⟨y,hy⟩:=lift_digits v n (a*b)
  have hy':(2:A)^n∣send x y-a*b:=by simpa only [Nat.cast_ofNat] using hy
  obtain ⟨z,hz⟩:=dvd_trans (dvd_trans h.dvd (pow_dvd_pow_of_dvd hp n)) hy'
  have hy₀:send x y=a*b*(1+8*z):=by linear_combination hz
  obtain ⟨hs,t,ht'⟩:=close_square hn z
  refine ⟨(y:K),?_,?_⟩
  · intro e
    have h₀:send x y=0:=by rw [show y=0 by exact Subtype.ext e,map_zero]
    exact mul_ne_zero (mul_ne_zero ha hb') hs.ne_zero (hy₀.symm.trans h₀)
  change IsSquare (f (send x y)*u)
  change f a/f b=u at he
  rw [hy₀,ht',←he,map_mul,map_mul,map_mul]
  refine ⟨f a*f t,?_⟩
  field_simp

theorem approximate (x:View L K) (u:hull x) (hu:u≠0) :
    ∃d:K,d≠0 ∧ IsSquare (ingress x d*u):=by
  obtain ⟨g,hg⟩:=same.mp (realized (spot x))
  have hg' (a:K):g⁻¹ (x a)=head (spot x) a:=by rw [←hg];exact g.symm_apply_apply _
  let z:hull (head (spot x)):=⟨g⁻¹ u,mem_turn hg' u.property⟩
  have hz:z≠0:=by
    intro h
    have hu':g⁻¹ u=0:=congrArg Subtype.val h
    exact hu (Subtype.ext ((map_eq_zero_iff _ g.symm.injective).mp hu'))
  obtain ⟨d,hd,t,ht⟩:=approximate_at (spot x) z hz
  refine ⟨d,hd,⟨g t,mem_turn hg t.property⟩,Subtype.ext ?_⟩
  have e:=congrArg (fun a:hull (head (spot x))=>g a) ht
  change g (head (spot x) d*g⁻¹ u)=g ((t:Ω L)*t) at e
  rw [map_mul,map_mul,hg,show g (g⁻¹ u)=u from g.apply_symm_apply _] at e
  exact e

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! A local bit on one genuine decomposition subgroup is the
restriction of a bit on the absolute group of the given field.
This is one-place approximation, not global class field theory. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField Fibre InfiniteGalois
open scoped Classical Topology

variable {H:Subgroup G} {a:G}

theorem root_bit (d:fixedField H) (hd:d≠0) :
    ∃q:G→Scalar,IsBit H q ∧ ∃x:Ω ℚ,Eigen H q x ∧ x^2=d.val:=by
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq d.val (show 0<2 by decide)
  have hr0:r≠0:=by intro e;apply hd;exact Subtype.ext (by rw [←hr,e];norm_num)
  let q:G→Scalar:=fun σ=>if σ r=r then 0 else 1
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
    have hu:=stabilizer_isOpen_of_isIntegral (K:=ℚ) r
    have hs:Continuous (fun τ:G=>σ⁻¹*τ):=by fun_prop
    have ht:σ⁻¹*σ∈MulAction.stabilizer G r:=by
      rw [inv_mul_cancel];exact Subgroup.one_mem _
    filter_upwards [(hs.continuousAt (x:=σ)).eventually (hu.mem_nhds ht)] with τ hτ
    have hv:(σ⁻¹*τ) r=r:=hτ
    have hw:τ r=σ r:=by
      simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg σ hv
    simp only [q,hw]
  intro σ hσ τ hτ
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ hr0
  rw [←he.2 _ (H.mul_mem hσ hτ),AlgEquiv.mul_apply,he.2 _ hτ,map_mul,sgnB_map,
    he.2 _ hσ,sgnB_add]
  ring

theorem local_agree {k:Type} [Field k] [CharZero k]
    {J:Subgroup (Γ k)} {q r:Γ k→Scalar} {x y:Ω k}
    (hx:Eigen J q x) (hy:Eigen J r y) (z:Ω k)
    (hz:Fixed J z) (he:x^2*y^2=z^2) :
    ∀s∈J,q s=r s:=by
  have hw:Fixed J (x*y):=by
    rw [←mul_pow] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with t|t
    · rw [t];exact hz
    intro s hs
    rw [t,map_neg,hz _ hs]
  intro s hs
  have ht:=hw s hs
  rw [map_mul,hx.2 _ hs,hy.2 _ hs] at ht
  apply sgnB_inj (k:=k)
  apply mul_right_cancel₀ (mul_ne_zero hx.1 hy.1)
  calc
    sgnB k (q s)*(x*y)=(sgnB k (q s)*x)*(sgnB k (r s)*y)*sgnB k (r s):=by
      have he':=sgnB_sq (k:=k) (r s)
      linear_combination -(sgnB k (q s)*x*y)*he'
    _=sgnB k (r s)*(x*y):=by rw [ht,mul_comm]

theorem match_bit (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    {r:Γ (atSite dyad)→Scalar} (hr:CharOn (decomp H dyad a) r) :
    ∃q:G→Scalar,IsBit H q ∧ ∀s∈decomp H dyad a,q (twistedRes dyad a s)=r s:=by
  obtain ⟨y,hy⟩:=char_eigen (decomp_open ho dyad a) hr
  let j:=localCopy H dyad a
  have hj:hull j=fixedField (decomp H dyad a):=
    (copy_eq _ _ _).trans (generated_eq ho dyad a)
  let u:hull j:=⟨y^2,by rw [hj];exact (entry hy).property⟩
  have hu:u≠0:=by intro h;exact pow_ne_zero 2 hy.1 (congrArg Subtype.val h)
  obtain ⟨d,hd,z,hz⟩:=approximate (K:=fixedField H) j u hu
  obtain ⟨q,hq,x,hx,hxd⟩:=root_bit d hd
  refine ⟨q,hq,local_agree (root_at hx dyad a) hy z.val ?_ ?_⟩
  · exact (mem_fixedField_iff _ _).mp (hj ▸ z.property)
  have he:=congrArg (hull j).val hz
  change rootHom dyad a d.val*y^2=z.val*z.val at he
  change (rootHom dyad a x)^2*y^2=z.val^2
  rw [←map_pow,hxd]
  exact he.trans (sq z.val).symm

end ReciprocalSums.EllipticCurves.Tower.Binary
end

/-! Decrease the sum of two actual finite image orders. As long as
the exceptional local image is nontrivial use a bit nontrivial on it.
Only when that image is already trivial take an arbitrary global bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField Fibre
open scoped Classical Topology

variable {H J:Subgroup G} {a:G} {c:Function2} {q:G→Scalar}
    {Q:Type} [Group Q] [Finite Q] {β:H→*Q}

theorem subcut (hq:IsBit H q) : cut hq≤H:=fun _ hx=>hx.1

def down (β:H→*Q) (h:J≤H) : J→*Q:=β.comp (Subgroup.inclusion h)

omit [Finite Q] in
theorem down_loc (h:J≤H) (hβ:Loc β) : Loc (down β h):=
  hβ.pre (show Continuous (Subgroup.inclusion h) from continuous_subtype_val.subtype_mk _)

omit [Finite Q] in
theorem down_range (β:H→*Q) (h:J≤H) :
    (down β h).range≤β.range:=by
  rintro _ ⟨x,rfl⟩
  exact ⟨Subgroup.inclusion h x,rfl⟩

omit [Finite Q] in
theorem down_corner (β:H→*Q) (h:J≤H) (a:G) :
    ((down β h).comp (corner J a)).range≤(β.comp (corner H a)).range:=by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h (show twistedRes dyad a x.val∈J from x.property)⟩,rfl⟩

def measure (a:G) (β:H→*Q) : ℕ :=
  Nat.card β.range+Nat.card (β.comp (corner H a)).range

theorem diminish (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    (hβ:Loc β) (hp:∃n:ℕ,Nat.card Q=2^n)
    (hn:∃x:H,β x≠1) (ha:Away (missing H a) H c)
    (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0) :
    ∃q:G→Scalar,∃hq:IsBit H q,(∃s∈H,q s=1) ∧ Away (missing (cut hq) a) (cut hq) c ∧
      measure a (down β (subcut hq)) < measure a β:=by
  by_cases h:∃u:decomp H dyad a,β (corner H a u)≠1
  · obtain ⟨r,hr,⟨s,hs,he⟩,hh⟩:=bit_of_image (k:=atSite dyad)
      (decomp_open ho dyad a) (β.comp (corner H a)) (hβ.pre (corner_cont _ _)) hp h
    obtain ⟨q,hq,hqr⟩:=match_bit ho hr
    have hs':twistedRes dyad a s∈H:=hs
    have hq1:=(hqr s hs).trans he
    refine ⟨q,hq,⟨_,hs',hq1⟩,ha.on_subgroup (subcut hq) (keep_corner hq hs hq1),?_⟩
    refine Nat.add_lt_add_of_le_of_lt (no_gain _ _ (down_range β (subcut hq)))
      (reduce_image _ _ (down_corner β (subcut hq) a) (s:=⟨s,hs⟩) ?_)
    intro z ez
    have hu:twistedRes dyad a z.val∈cut hq:=z.property
    have e:=hh ⟨z.val,hu.1⟩ ⟨s,hs⟩ ez
    have e':(0:Scalar)=1:=hu.2.symm.trans ((hqr z.val hu.1).trans (e.trans he))
    exact zero_ne_one e'
  push Not at h
  obtain ⟨q,hq,⟨s,hs,he⟩,hh⟩:=bit_of_image ho β hβ hp hn
  have hq':IsBit H q:=hq
  refine ⟨q,hq',⟨s,hs,he⟩,drop_corner (subcut hq') ha hz h,?_⟩
  refine Nat.add_lt_add_of_lt_of_le
    (reduce_image _ _ (down_range β (subcut hq')) (s:=⟨s,hs⟩) ?_)
    (no_gain _ _ (down_corner β (subcut hq') a))
  intro z ez
  have e:=hh ⟨z.val,z.property.1⟩ ⟨s,hs⟩ ez
  exact zero_ne_one (z.property.2.symm.trans (e.trans he))

end ReciprocalSums.EllipticCurves.Tower.Binary
