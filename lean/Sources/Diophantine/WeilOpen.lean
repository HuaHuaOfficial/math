import DotsPulseCore
import DotsWeilSkew
import DotsWeilLow
import DotsCTOddPrice

/- Red 154 / DotsWeilTransfer: static source joined before first elaboration. -/
/-! # Transport at an arbitrary open local subgroup
The parameter is the very same scalar in the fixed field of the subgroup.
The fixed points are counted before extension to any clock cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank DotsCT.Tame
open scoped Classical Topology
variable {L : Type} [Field L] [CharZero L] {H : Subgroup (Γ L)}
variable {m : L} {e a c : ℕ}

def Charge (m:L) (H:Subgroup (Γ L)) (e a:ℕ) : Prop :=
  ∀z:Γ L→Geom m, (∀g∈H,∀f∈H,z (g*f)=z g+act m g (z f)) →
    (∀g∈H,(2:ℕ)^e • z g=0) → Loc z →
      ∃x:Geom m,(2:ℕ)^e • x=0 ∧ ∀g∈H,act m g x-x=(2:ℕ)^a • z g

abbrev Fixed (m:L) (H:Subgroup (Γ L)) (e:ℕ) :=
  {x:Cap (Geom m) e // ∀g∈H,act m g x.val=x.val}

section
variable {K : Type} [Field K] [CharZero K] {m' : K}

private def geometric (i:Ω L ≃+* Ω K) (h:i (ι L m)=ι K m') :
    Geom m ≃+ Geom m' where
  toFun:=onPoints i.toRingHom h
  invFun:=onPoints i.symm.toRingHom (i.symm_apply_eq.mpr h.symm)
  left_inv:=by
    intro P
    cases P with
    | zero=>rfl
    | some x y hx=>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨i.symm_apply_apply x,i.symm_apply_apply y⟩
  right_inv:=by
    intro P
    cases P with
    | zero=>rfl
    | some x y hx=>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨i.apply_symm_apply x,i.apply_symm_apply y⟩
  map_add':=onPoints_add i.toRingHom h

variable {ρ:Γ K→*H} {u:Geom m≃+Geom m'}

lemma fixed_size (hr:Function.Surjective ρ)
    (hu:∀g P,u (act m (ρ g).val P)=act m' g (u P)) (e:ℕ) :
    Nat.card (Fixed m H e)=
      Nat.card {x:Cap (Geom m') e // ∀g:Γ K,act m' g x.val=x.val}:=by
  have fw (x:Fixed m H e) : (2:ℕ)^e • u x.val.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val.val=0 from x.val.property,map_zero]
  have bw (x:Cap (Geom m') e) : (2:ℕ)^e • u.symm x.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]
  apply Nat.card_congr
  exact {
    toFun:=fun x=>⟨⟨u x.val.val,fw x⟩,fun g=>(hu g _).symm.trans
      (congrArg u (x.property _ (ρ g).property))⟩
    invFun:=fun x=>⟨⟨u.symm x.val.val,bw _⟩,by
      intro g hg
      change act m g (u.symm x.val.val)=u.symm x.val.val
      obtain ⟨f,hf⟩:=hr ⟨g,hg⟩
      apply u.injective
      rw [←show (ρ f).val=g from congrArg Subtype.val hf,hu,u.apply_symm_apply]
      exact x.property f⟩
    left_inv:=fun x=>Subtype.ext (Subtype.ext (u.symm_apply_apply x.val.val))
    right_inv:=fun x=>Subtype.ext (Subtype.ext (u.apply_symm_apply x.val.val)) }

lemma charge_back (hρ:Continuous ρ) (hr:Function.Surjective ρ)
    (hu:∀g P,u (act m (ρ g).val P)=act m' g (u P))
    (ha:∀z:Γ K→Geom m', (∀g h,z (g*h)=z g+act m' g (z h)) →
      (∀g,(2:ℕ)^e • z g=0) → Loc z →
      ∃x:Geom m',(2:ℕ)^e • x=0 ∧ ∀g,act m' g x-x=(2:ℕ)^a • z g) :
    Charge m H e a:=by
  intro z hz hk hloc
  let w:Γ K→Geom m':=fun g=>u (z (ρ g).val)
  have hw (g h:Γ K):w (g*h)=w g+act m' g (w h):=by
    change u (z (ρ (g*h)).val)=_
    rw [map_mul,Subgroup.coe_mul,hz _ (ρ g).property _ (ρ h).property,map_add,hu]
  have he (g:Γ K):(2:ℕ)^e • w g=0:=by
    unfold w
    rw [←map_nsmul,hk _ (ρ g).property,map_zero]
  have hl:Loc w:=fun g=>(hloc.pre (continuous_subtype_val.comp hρ) g).mono
    fun _ h=>congrArg u h
  obtain ⟨x,hx,eq⟩:=ha w hw he hl
  refine ⟨u.symm x,by rw [←map_nsmul,hx,map_zero],fun g hg=>?_⟩
  obtain ⟨f,hf⟩:=hr ⟨g,hg⟩
  apply u.injective
  rw [←show (ρ f).val=g from congrArg Subtype.val hf,map_sub,map_nsmul,
    hu,u.apply_symm_apply]
  exact eq f
end

theorem pulled (K:IntermediateField L (Ω L)) (m:L) :
    ∃ (ρ:Γ K→*K.fixingSubgroup) (u:Geom m≃+Geom (algebraMap L K m)),
      Continuous ρ ∧ Function.Bijective ρ ∧
      ∀(g:Γ K) (P:Geom m),u (act m (ρ g).val P)=act _ g (u P):=by
  obtain ⟨i,ρ,hi,hρ,hb⟩:=pull_absolute K
  have hm:i.toRingHom (ι L m)=ι K (algebraMap L K m):=by
    rw [←IsScalarTower.algebraMap_apply]
    exact (i.restrictScalars L).commutes m
  let u:Geom m≃+Geom (algebraMap L K m):=geometric i.toRingEquiv hm
  have hu (g:Γ K) (P:Geom m) : u (act m (ρ g).val P)=act _ g (u P):=by
    cases P with
    | zero=>rfl
    | some x y h=>
      change onPoints i.toRingHom hm (act m (ρ g).val (.some x y h))=
        act _ g (onPoints i.toRingHom hm (.some x y h))
      rw [act_some,onPoints_some,onPoints_some,act_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hi g x,hi g y⟩
  exact ⟨ρ,u,hρ,hb,hu⟩

theorem open_charge (oh:IsOpen (H:Set (Γ L))) (hc:Nat.card (Fixed m H e)≤c)
    (solve:∀K:IntermediateField L (Ω L),FiniteDimensional L K →
      let t:=algebraMap L K m
      Nat.card {x:Cap (Geom t) e // ∀g:Γ K,act t g x.val=x.val}≤c →
      ∀z:Γ K→Geom t, (∀g h,z (g*h)=z g+act t g (z h)) →
        (∀g,(2:ℕ)^e • z g=0) → Loc z →
        ∃x:Geom t,(2:ℕ)^e • x=0 ∧ ∀g,act t g x-x=(2:ℕ)^a • z g) :
    Charge m H e a:=by
  let K:=IntermediateField.fixedField H
  have hd:K.fixingSubgroup=H:=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen oh⟩
  have hK:FiniteDimensional L K:=(InfiniteGalois.isOpen_iff_finite K).mp
    (by rw [hd];exact oh)
  obtain ⟨ρ,u,hρ,hb,hu⟩:=pulled K m
  rw [←hd] at hc ⊢
  rw [fixed_size hb.2 hu] at hc
  exact charge_back hρ hb.2 hu (solve K hK hc)

end DotsWeil.Clock

#print axioms DotsWeil.Clock.fixed_size
#print axioms DotsWeil.Clock.charge_back
#print axioms DotsWeil.Clock.pulled
#print axioms DotsWeil.Clock.open_charge
end

/- Red 155 / DotsWeilCharge: static source joined before first elaboration. -/
/-! # A uniform price for the entire finite clock
No ramified clock extension is taken. All equations and the boundary
witness are on the original open subgroup at the original precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e a:ℕ}
variable {x:ℕ→Geom m} {C D:Row m}

lemma Fit.scale {A:Type} [AddCommGroup A] {y:ℕ→A}
    (hy:Fit n e y) (b:ℕ):Fit n e (b • y):=by
  refine ⟨fun j hj=>?_,fun j=>?_⟩
  · change b • y j=0
    rw [hy.tail _ hj,smul_zero]
  change ((2:ℕ)^e) • (b • y j)=0
  rw [smul_comm,hy.kill,smul_zero]

lemma Ready.scale (hd:Ready H s n e D) (b:ℕ) : Ready H s n e (b • D):=by
  refine ⟨fun g hg=>(hd.support g hg).scale b,fun i g=>?_,fun g hg f hf=>?_⟩
  · exact (hd.loc i g).mono fun _ h=>congrArg (fun p:Geom m=>b • p) h
  change b • D (g*f)=skew m s n g (b • D f)+b • D g
  rw [hd.law g hg f hf,smul_add,map_nsmul]

lemma Ready.subtract (hc:Ready H s n e C) (hd:Ready H s n e D) :
    Ready H s n e (C-D):=by
  refine ⟨fun g hg=>(hc.support g hg).sub (hd.support g hg),fun i g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hc.loc i g,hd.loc i g] with _ h k
    exact congrArg₂ (·-·) h k
  change C (g*f)-D (g*f)=skew m s n g (C f-D f)+(C g-D g)
  rw [hc.law g hg f hf,hd.law g hg f hf,map_sub]
  abel

lemma Dual.ready_edge (hs:Dual H t s n e) (hx:Fit n e x):
    Ready H s n e (DotsCT.Bank.edge m s n x):=by
  refine ⟨fun g _=>(hx.skewed s g).sub hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · have hl:=loc_skew (g:=fun g=>g) (f:=fun _=>x) continuous_id hs.loc
      (fun _ _=>Eventually.of_forall fun _=>rfl) n j
    exact (hl g).mono fun _ h=>congrArg (fun z=>z-x j) h
  rw [DotsCT.Bank.edge_apply,DotsCT.Bank.edge_apply,DotsCT.Bank.edge_apply,hs.multiply hg hf hx,map_sub]
  abel

private theorem from_top {l:ℕ} (hn:l<n) (hx:∀i,l < i → x i=0)
    (s:Γ K→ℕ) (g:Γ K) (j:ℕ) (hj:l≤j) :
    skew m s n g x j=act m g (x j):=by
  rw [skew_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Nat.choose_zero_right,one_smul,add_zero]
  intro i _ hi
  rw [hx (j+i) (by omega),act_zero,smul_zero]

private theorem shorten (hs:Dual H t s n e) (hd:Ready H s n e D)
    (ha:Charge m H e a) {l:ℕ} (hl:l<n)
    (hz:∀g∈H,∀i,l < i → D g i=0) :
    ∃x:ℕ→Geom m,Fit n e x ∧ Ready H s n e (((2:ℕ)^a) • D-DotsCT.Bank.edge m s n x) ∧
      ∀g∈H,∀i,l ≤ i → (((2:ℕ)^a) • D-DotsCT.Bank.edge m s n x) g i=0:=by
  have hv (g:Γ K) (hg:g∈H) (f:Γ K) (hf:f∈H) :
      D (g*f) l=D g l+act m g (D f l):=by
    rw [hd.law g hg f hf,Pi.add_apply,from_top hl (hz f hf) s g l le_rfl,add_comm]
  obtain ⟨P,hp,eq⟩:=ha (fun g=>D g l) hv
    (fun g hg=>(hd.support g hg).kill l) (hd.loc l)
  let y:ℕ→Geom m:=fun i=>if i=l then P else 0
  have hy (i:ℕ) (hi:l < i) : y i=0:=if_neg hi.ne'
  have hfy:Fit n e y:=by
    refine ⟨fun i hi=>hy i (by omega),fun i=>?_⟩
    by_cases h:i=l
    · simpa only [y,if_pos h] using hp
    rw [show y i=0 from if_neg h,smul_zero]
  refine ⟨y,hfy,(hd.scale _).subtract (hs.ready_edge hfy),fun g hg i hi=>?_⟩
  change (2:ℕ)^a • D g i- (skew m s n g y i-y i)=0
  rw [from_top hl hy s g i hi]
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [show y l=P from if_pos rfl,eq g hg,sub_self]
  rw [hy i h,hz g hg i h,smul_zero,act_zero,sub_zero,sub_zero]

theorem partial_charge (hs:Dual H t s n e) (ha:Charge m H e a)
    {l:ℕ} (hl:l≤n) (hd:Ready H s n e D) (hz:∀g∈H,∀i,l ≤ i → D g i=0) :
    ∃x:ℕ→Geom m,Fit n e x ∧
      ∀g∈H,skew m s n g x-x=((2:ℕ)^(l*a)) • D g:=by
  induction l generalizing D with
  | zero=>
    refine ⟨0,Fit.zero,fun g hg=>?_⟩
    have hy:D g=0:=funext fun j=>hz g hg j (Nat.zero_le _)
    rw [hy,smul_zero,map_zero,sub_zero]
  | succ l ih=>
    obtain ⟨x,hx,hw,hw'⟩:=shorten hs hd ha (show l<n from hl) hz
    obtain ⟨y,hy,eq⟩:=ih (by omega) hw hw'
    refine ⟨y+((2:ℕ)^(l*a)) • x,hy.add (hx.scale _),fun g hg=>?_⟩
    have H':=eq g hg
    change skew m s n g y-y=(2:ℕ)^(l*a) • (((2:ℕ)^a) • D g-(skew m s n g x-x)) at H'
    rw [Nat.succ_mul,pow_add,mul_smul,map_add,map_nsmul]
    rw [smul_sub,smul_sub] at H'
    calc
      _=skew m s n g y-y+
        ((2:ℕ)^(l*a) • skew m s n g x-(2:ℕ)^(l*a) • x):=by abel
      _=_:=by rw [H',sub_add_cancel]

theorem charge_row (hs:Dual H t s n e) (hd:Ready H s n e D) (ha:Charge m H e a) :
    ∃x:ℕ→Geom m,Fit n e x ∧ ∀g∈H,
      ((2:ℕ)^(n*a)) • D g=skew m s n g x-x:=by
  obtain ⟨x,hx,h⟩:=partial_charge hs ha le_rfl hd (fun g hg=>(hd.support g hg).tail)
  exact ⟨x,hx,fun g hg=>(h g hg).symm⟩

theorem charge_cup (hm:m≠0) (hl:m≠1) (hs:Dual H t s n e)
    (hc:Ready H t n e C) (hd:Ready H s n e D)
    (ha:Charge m H e a) {b:ℕ} (hb:n*a≤b) :
    Split H (2^e) (mix hm hl s n e C (((2:ℕ)^b) • D)):=by
  obtain ⟨x,hx,h⟩:=charge_row hs hd ha
  apply wall_right hm hl hs hc (hx.scale ((2:ℕ)^(b-n*a)))
  intro g hg
  change ((2:ℕ)^b) • D g=_
  rw [map_nsmul,←smul_sub,←h g hg,←mul_smul,←pow_add,Nat.sub_add_cancel hb]

end DotsWeil.Clock

#print axioms DotsWeil.Clock.Ready.scale
#print axioms DotsWeil.Clock.Dual.ready_edge
#print axioms DotsWeil.Clock.partial_charge
#print axioms DotsWeil.Clock.charge_row
#print axioms DotsWeil.Clock.charge_cup
end

/- Red 156 / DotsWeilOpen: static source joined before first elaboration. -/
/-! # Fixed and varying odd places, on the actual local subgroups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank DotsCT.Tame DotsCT.OddBound
open scoped Classical Topology

variable (p:ℕ) [Fact p.Prime] (ho:p≠2)
variable {H:Subgroup (Γ ℚ_[p])} (oh:IsOpen (H:Set (Γ ℚ_[p])))
variable {m:ℚ_[p]} (hm:m≠0) (hl:m≠1)

include ho oh hm hl in
theorem open_price {e c:ℕ} (hc:Nat.card (Fixed m H e)≤c) :
    Charge m H e (c^2):=by
  refine open_charge oh hc fun K hK=>?_
  have ht:algebraMap ℚ_[p] K m≠0:=fun h=>hm
    ((algebraMap ℚ_[p] K).injective (h.trans (map_zero _).symm))
  have hu:algebraMap ℚ_[p] K m≠1:=fun h=>hl
    ((algebraMap ℚ_[p] K).injective (h.trans (map_one _).symm))
  exact fun h=>local_price ht hu p ho h

include ho oh hm hl in
theorem finite_price : ∃c:ℕ,∀e:ℕ,Nat.card (Fixed m H e)≤c:=by
  let K:=IntermediateField.fixedField H
  have hd:K.fixingSubgroup=H:=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen oh⟩
  have hK:FiniteDimensional ℚ_[p] K:=(InfiniteGalois.isOpen_iff_finite K).mp
    (by rw [hd];exact oh)
  have ht:algebraMap ℚ_[p] K m≠0:=fun h=>hm
    ((algebraMap ℚ_[p] K).injective (h.trans (map_zero _).symm))
  have hu:algebraMap ℚ_[p] K m≠1:=fun h=>hl
    ((algebraMap ℚ_[p] K).injective (h.trans (map_one _).symm))
  obtain ⟨c,hc⟩:=max_fixed ht hu p ho
  obtain ⟨ρ,u,_,hb,he⟩:=pulled K m
  refine ⟨c,fun e=>?_⟩
  rw [←hd,fixed_size hb.2 he]
  exact hc e

include ho oh hm hl in
theorem open_uniform : ∃a:ℕ,∀e:ℕ,Charge m H e a:=by
  obtain ⟨c,hc⟩:=finite_price p ho oh hm hl
  exact ⟨c^2,fun e=>open_price p ho oh hm hl (hc e)⟩

include ho oh hm hl in
theorem uniform_rows (n:ℕ) :
    ∃a:ℕ,∀(e:ℕ) (t s:Γ ℚ_[p]→ℕ) (D:Row m),Dual H t s n e→Ready H s n e D→
      ∃x:ℕ→Geom m,Fit n e x ∧ ∀g∈H,
        ((2:ℕ)^a) • D g=skew m s n g x-x:=by
  obtain ⟨a,ha⟩:=open_uniform p ho oh hm hl
  exact ⟨n*a,fun e _ _ _ ht hd=>charge_row ht hd (ha e)⟩

end DotsWeil.Clock

#print axioms DotsWeil.Clock.open_price
#print axioms DotsWeil.Clock.finite_price
#print axioms DotsWeil.Clock.open_uniform
#print axioms DotsWeil.Clock.uniform_rows
end
