import ReciprocalSums.LocalOperators.OddBound
import ReciprocalSums.LocalOperators.SignsAll
import ReciprocalSums.TateRepresentations.TateReal

/-! Transport through the same marked absolute Galois
equivalence; the global extension is locally constant but need only
satisfy the central cocycle identity on the original cut itself. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Carrier
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField cut_fixing cut_open)
open ReciprocalSums.EllipticCurves.Tower Filter ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology

variable {X:Type} [Group X] [TopologicalSpace X] {H:Subgroup G}
  {χ:Quad ℚ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}

def pin (U:Subgroup X) (x:X):U:=if h:x∈U then ⟨x,h⟩ else 1
omit [TopologicalSpace X] in
theorem pin_of (U:Subgroup X) (x:X) (h:x∈U) : pin U x=⟨x,h⟩:=by
  simp only [pin,dite_eq_left h]

theorem near_pin [IsTopologicalGroup X] (U:Subgroup X) (h:IsOpen (U:Set X)) :
    Continuous (pin U) := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx:x∈U
  · have hc:ContinuousAt (fun y:X=>y) x:=continuousAt_id
    apply hc.congr
    filter_upwards [h.mem_nhds hx] with y hy
    exact (congrArg Subtype.val (pin_of U y hy)).symm
  have hc:ContinuousAt (fun _:X=>(1:X)) x:=continuousAt_const
  apply hc.congr
  filter_upwards [(U.isClosed_of_isOpen h).isOpen_compl.mem_nhds hx] with y hy
  change 1=(pin U y).val
  rw [pin,dite_eq_right (show y∉U from hy)];rfl

theorem change_cut {i:AA≃ₐ[cutField χ]Ω (cutField χ)}
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) :
    ∃b:cutGroup χ≃*Γ (cutField χ),Continuous b ∧ Continuous b.symm ∧
      ∀x:cutGroup χ,(ρ (b x)).val=x.val:=by
  let t:=MulEquiv.ofBijective ρ he.bijective
  have ht:Continuous t:=hc
  have hs:Continuous t.symm:=by
    let v:=Continuous.homeoOfEquivCompactToT2 (f:=t.toEquiv) ht
    exact v.symm.continuous
  let u:cutGroup χ≃*(cutField χ).fixingSubgroup:=MulEquiv.subgroupCongr (cut_fixing χ).symm
  have hu:Continuous u:=by
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val
  have hv:Continuous u.symm:=by
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val
  refine ⟨u.trans t.symm,hs.comp hu,hv.comp ht,?_⟩
  intro x
  have h:=congrArg Subtype.val (t.apply_symm_apply (u x))
  exact h

structure Kept (H:Subgroup G) (c:Function2):Prop where
  near:Loc (fun z:G×G=>c z.1 z.2)
  eqn:∀x∈H,∀y∈H,∀z∈H,c x y+c (x*y) z=c y z+c x (y*z)
  power:∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧
    (∃k:ℕ,U.index=2^k) ∧ ∀x∈U,∀y∈U,c x.val y.val=0

def copy (b:H≃*X) (c:X→X→Scalar):Function2:=
  fun x y=>c (b (pin H x)) (b (pin H y))

omit [TopologicalSpace X] in
theorem copy_on (b:H≃*X) (c:X→X→Scalar) (x y:H) :
    copy b c x.val y.val=c (b x) (b y):=by
  unfold copy
  rw [pin_of _ _ x.property,pin_of _ _ y.property]

theorem lift_cut (h:IsOpen (H:Set G)) (b:H≃*X) (hb:Continuous b)
    {c:X→X→Scalar} (hc:Form c):Kept H (copy b c):=by
  have hc':Form (along b.toMonoidHom c):=along_form (e:=b.toMonoidHom) hb hc
  have hcl:IsClosed (H:Set G):=H.isClosed_of_isOpen h
  have :CompactSpace H:=isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨U,hu,hn,hi,he⟩:=open_split hc' (by exact Set.Subset.rfl)
  refine ⟨hc'.near.pre ((near_pin H h).prodMap (near_pin H h)),?_,U,hu,hn,hi,?_⟩
  · intro x hx y hy z hz
    unfold copy
    rw [pin_of _ _ hx,pin_of _ _ hy,pin_of _ _ hz,
      pin_of _ _ (H.mul_mem hx hy),pin_of _ _ (H.mul_mem hy hz)]
    exact hc'.eqn ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
  intro x hx y _
  rw [copy_on]
  exact he _ hx _

theorem recover_cut (b:H≃*X) (hb:Continuous b.symm)
    {c:X→X→Scalar} (hc:SplitOn H (copy b c)) : SplitOn ⊤ c:=by
  obtain ⟨z,hz,he⟩:=hc
  refine ⟨fun x=>z (b.symm x).val,hz.pre (continuous_subtype_val.comp hb),?_⟩
  intro x _ y _
  have h:=he _ (b.symm x).property _ (b.symm y).property
  rw [copy_on,b.apply_symm_apply,b.apply_symm_apply] at h
  dsimp only
  rw [map_mul]
  exact h

def localMap (b:H≃*X) {Y:Type} [Group Y] [TopologicalSpace Y]
    (ψ:Y→ₜ*G) : H.comap ψ.toMonoidHom→*X where
  toFun x:=b ⟨ψ x.val,x.property⟩
  map_one':=by
    exact (congrArg b (show (⟨ψ (1:Y),(show ψ 1∈H by rw [map_one];exact H.one_mem)⟩:H)=1
      from Subtype.ext (map_one ψ))).trans (map_one b)
  map_mul' x y:=by
    rw [←map_mul]
    exact congrArg b (Subtype.ext (map_mul ψ _ _))

theorem local_near (b:H≃*X) (hb:Continuous b) {Y:Type} [Group Y] [TopologicalSpace Y]
    (ψ:Y→ₜ*G) : Continuous (localMap b ψ):=
  hb.comp ((ψ.continuous.comp continuous_subtype_val).subtype_mk _)

omit [TopologicalSpace X] in
theorem carry_local (h:IsOpen (H:Set G)) (b:H≃*X) {Y:Type} [Group Y]
    [TopologicalSpace Y] [IsTopologicalGroup Y] (ψ:Y→ₜ*G)
    {c:X→X→Scalar} (hc:SplitOn ⊤ (along (localMap b ψ) c)) :
    SplitOn (H.comap ψ.toMonoidHom) (fun x y=>copy b c (ψ x) (ψ y)):=by
  let U:=H.comap ψ.toMonoidHom
  have ou:IsOpen (U:Set Y):=h.preimage ψ.continuous
  obtain ⟨z,hz,he⟩:=hc
  refine ⟨fun y=>z (pin U y),hz.pre (near_pin U ou),?_⟩
  intro x hx y hy
  dsimp only [copy]
  rw [pin_of U _ hx,pin_of U _ hy,pin_of U _ (U.mul_mem hx hy),
    pin_of H _ (show ψ x∈H from hx),pin_of H _ (show ψ y∈H from hy)]
  exact he ⟨x,hx⟩ trivial ⟨y,hy⟩ trivial

end ReciprocalSums.DescentCohomology.Carrier
end

/-! One representative suffices on each actual double
coset. The identity for a conjugated cocycle is only applied inside
the quadratic cut; the real decomposition group intersects it
trivially, as one sees from the chosen imaginary square root. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Carrier
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {H:Subgroup G} {c:Function2} {Y:Type} [Group Y] [TopologicalSpace Y]

def exactAt (H:Subgroup G) (c:Function2) (u:Y→ₜ*G):Prop:=
  SplitOn (H.comap u.toMonoidHom) (fun x y=>c (u x) (u y))

theorem Kept.change (h:Kept H c) {a x y:G} (ha:a∈H) (hx:x∈H) (hy:y∈H) :
    c (a*x*a⁻¹) (a*y*a⁻¹)=c x y+
      (c (a*x*a⁻¹) a-c a x)+(c (a*y*a⁻¹) a-c a y)-
      (c (a*(x*y)*a⁻¹) a-c a (x*y)):=by
  have hx':=H.mul_mem (H.mul_mem ha hx) (H.inv_mem ha)
  have hy':=H.mul_mem (H.mul_mem ha hy) (H.inv_mem ha)
  have h₁:=h.eqn a ha x hx y hy
  have h₂:=h.eqn _ hx' _ ha _ hy
  have h₃:=h.eqn _ hx' _ hy' _ ha
  rw [inv_mul_cancel_right] at h₂
  rw [inv_mul_cancel_right,show a*x*a⁻¹*(a*y*a⁻¹)=a*(x*y)*a⁻¹ by group] at h₃
  linear_combination h₁-h₂+h₃

omit [Group Y] in
theorem Kept.pre (h:Kept H c) {f g:Y→G} (hf:Continuous f) (hg:Continuous g):
    Loc (fun x=>c (f x) (g x)):=h.near.pre (hf.prodMk hg)

theorem Kept.translate (h:Kept H c) {t:G} (ht:t∈H)
    {u v:Y→ₜ*G} (hu:exactAt H c u)
    (e:∀x,v x=t*u x*t⁻¹):exactAt H c v:=by
  obtain ⟨b,hb,hc⟩:=hu
  refine ⟨fun x=>b x+(c (v x) t-c t (u x)),?_,?_⟩
  · intro x
    filter_upwards [hb x,h.pre v.continuous (continuous_const (y:=t)) x,
      h.pre (continuous_const (y:=t)) u.continuous x] with y he h₁ h₂
    exact congrArg₂ (·+·) he (congrArg₂ (·-·) h₁ h₂)
  have pre (x:Y) (hx:v x∈H) : u x∈H:=by
    have he:=H.mul_mem (H.mul_mem (H.inv_mem ht) hx) ht
    rwa [e,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at he
  intro x hx y hy
  have hx':=pre x hx
  have hy':=pre y hy
  have hxy:c (u x) (u y)=b x+b y-b (x*y):=hc x hx' y hy'
  simp only [e,map_mul]
  rw [h.change ht hx' hy',hxy]
  ring

theorem Kept.double (h:Kept H c) (v:Site) (a:G)
    (ha:exactAt H c (twistedRes v a)) {t:G} (ht:t∈H) (s:Γ (atSite v)):
    exactAt H c (twistedRes v (t*a*resGal (placeMap v) s)):=by
  let u:Γ (atSite v)→ₜ*G:={
    toFun x:=twistedRes v a (s*x*s⁻¹)
    map_one':=by rw [mul_one,mul_inv_cancel,map_one]
    map_mul' x y:=by rw [←map_mul];congr 1;group
    continuous_toFun:=by fun_prop }
  have hu:exactAt H c u:=by
    obtain ⟨b,hb,he⟩:=ha
    refine ⟨fun x=>b (s*x*s⁻¹),hb.pre (by fun_prop),?_⟩
    intro x hx y hy
    dsimp only
    rw [show s*(x*y)*s⁻¹=s*x*s⁻¹*(s*y*s⁻¹) by group]
    exact he _ (show twistedRes v a (s*x*s⁻¹)∈H from hx)
      _ (show twistedRes v a (s*y*s⁻¹)∈H from hy)
  apply h.translate ht hu
  intro x
  let r:=resGal (placeMap v)
  change (t*a*r s)*r x*(t*a*r s)⁻¹=t*(a*r (s*x*s⁻¹)*a⁻¹)*t⁻¹
  rw [map_mul,map_mul,map_inv]
  group

theorem fixes_span {x:Ω ℝ} {d:ℚ} (hd:d<0)
    (hx:x^2=(d:Ω ℝ)) {g:Γ ℝ} (hg:g x=x) : g=1:=by
  let e:Ω ℝ→ₐ[ℝ]ℂ:=IsAlgClosed.lift
  have hi:(e x).im≠0:=by
    intro h
    have hsq:=congrArg (fun z:Ω ℝ=>(e z).re) hx
    simp only [pow_two,map_mul,Complex.mul_re,h,mul_zero,sub_zero,
      map_ratCast,Complex.ratCast_re] at hsq
    have neg:(d:ℝ)<0:=by exact_mod_cast hd
    nlinarith [sq_nonneg (e x).re]
  apply AlgEquiv.ext
  intro y
  let b:ℝ:=(e y).im/(e x).im
  let a:ℝ:=(e y).re-b*(e x).re
  have hy:y=algebraMap ℝ (Ω ℝ) a+algebraMap ℝ (Ω ℝ) b*x:=by
    apply e.injective
    change e y=e (algebraMap ℝ (Ω ℝ) a+algebraMap ℝ (Ω ℝ) b*x)
    rw [map_add,map_mul,e.commutes,e.commutes]
    change e y=(a:ℂ)+(b:ℂ)*e x
    apply Complex.ext
    · simp [a]
    · simp [b,hi]
  change g y=y
  rw [hy,map_add,map_mul,g.commutes,g.commutes,hg]

theorem real_cap {χ:Quad ℚ} {d:ℚ} (hd:d<0) (hχ:Cuts d χ) (a:G)
    (x:Γ (atSite none)) (hx:twistedRes none a x∈cutGroup χ):x=1:=by
  let r:=resGal (placeMap none)
  have hh:χ (a*r x*a⁻¹)=1:=hx
  rw [map_mul,map_mul,map_inv,mul_comm (χ a) (χ (r x)),mul_inv_cancel_right] at hh
  obtain ⟨z,_,hz,ht⟩:=hχ
  have hh':=ht (r x)
  rw [hh,sign_one,one_mul] at hh'
  obtain ⟨i,_,hi⟩:=compatible (placeMap none)
  have hzz:i z ^ 2 = (d:Ω (atSite none)):=by
    rw [←map_pow,hz]
    have he:ι ℚ d=(d:Ω ℚ):=by simp [ι]
    rw [he,map_ratCast]
  exact fixes_span (g:=x) (x:=i z) hd hzz ((hi x z).symm.trans (congrArg i hh'))

theorem real_split {χ:Quad ℚ} {d:ℚ} (hd:d<0) (hχ:Cuts d χ) (a:G)
    (h:c 1 1=0) : exactAt (cutGroup χ) c (twistedRes none a):=by
  refine ⟨fun _=>0,fun _=>Eventually.of_forall (fun _=>rfl),?_⟩
  intro x hx y hy
  dsimp only
  rw [real_cap hd hχ a x hx,real_cap hd hχ a y hy,map_one,h,add_zero,sub_zero]

end ReciprocalSums.DescentCohomology.Carrier
end
