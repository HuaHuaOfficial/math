import ReciprocalSums.LocalConditions.Island
import ReciprocalSums.LocalConditions.Gather
import ReciprocalSums.Modularity.ContactC

/-! Old switches: the *total* row is tested at the old arithmetic
Frobenius square. Neither row is assumed unramified at an old switch.
A factor 2 on the left pays all such places at once. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace NumberField ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.TameLine
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.WeilPairing
open ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open MulAction Filter IntermediateField Ideal
open scoped Classical Topology Pointwise
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {p e:ℕ} [Fact p.Prime] {Q:Ideal ZI}
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] {γ:GI}

abbrev block (Q:Ideal ZI) (χ:Quad ℚ) := stabilizer GI Q ⊓ cutGroup χ

structure TraceAt (p:ℕ) (Q:Ideal ZI) (χ:Quad ℚ) (γ:GI) : Prop where
  res : ∀x:ZI,Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^p
  outside : γ∉cutGroup χ
  sat : ∀ (g : GI), InQ Q g → g ∈ cutGroup χ

theorem TraceAt.hit (ht:TraceAt p Q χ γ) {A:Type} {f:GI→A}
    (hn:Loc f) (hfix:∀g∈block Q χ,f (g*γ^2)=f g)
    {g:GI} (hg:g∈block Q χ) : ∃t,InQ Q t ∧ f t=f g := by
  have hγQ:γ∈stabilizer GI Q:=Previous.stable_frob (p:=p) Q ht.res
  have hγ₂:γ^2∈cutGroup χ:=(TateImage.squareAt χ γ).property
  have hγ₂':γ^2∈block Q χ:=⟨(stabilizer GI Q).pow_mem hγQ 2,hγ₂⟩
  let D:=stabilizer GI Q
  let : CompactSpace D:=isCompact_iff_compactSpace.mp (Previous.closed_group Q).isCompact
  let W:Set D:={u|u.val∈cutGroup χ ∧ ∃t,InQ Q t ∧ f t=f u.val}
  have hw:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    intro u h
    obtain ⟨hu,t,ht',he⟩:=h
    filter_upwards [(continuous_subtype_val.tendsto u).eventually ((Center.cut_open χ).eventually_mem hu),
      (continuous_subtype_val.tendsto u).eventually (hn u.val)] with z hz he'
    exact ⟨hz,t,ht',he.trans he'.symm⟩
  have hv:{u:D|InQ Q (D.subtype u)}⊆W:=fun u h=>⟨ht.sat _ h,u,h,rfl⟩
  obtain ⟨n,hn'⟩:=Previous.prime_powers (p:=p) D.subtype continuous_subtype_val Q
    (fun u=>u.property) ⟨γ,hγQ⟩ ht.res W hw hv ⟨g,hg.1⟩
  change g*(γ^n)⁻¹∈cutGroup χ ∧ ∃t,InQ Q t ∧ f t=f (g*(γ^n)⁻¹) at hn'
  have hgn:γ^n∈cutGroup χ:=by
    have hk:=(cutGroup χ).mul_mem ((cutGroup χ).inv_mem hn'.1) hg.2
    rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at hk
  obtain ⟨k,rfl⟩:Even n:=by
    rcases Nat.even_or_odd n with h|⟨k,hk⟩
    · exact h
    exfalso
    rw [hk,pow_succ,pow_mul] at hgn
    exact ht.outside (((cutGroup χ).mul_mem_cancel_left ((cutGroup χ).pow_mem hγ₂ k)).mp hgn)
  have hpow (u:GI) (hu:u∈block Q χ) (j:ℕ) : f (u*(γ^2)^j)=f u:=by
    induction j with
    | zero => rw [pow_zero,mul_one]
    | succ j ih =>
      rw [pow_succ,←mul_assoc,hfix _ ((block Q χ).mul_mem hu ((block Q χ).pow_mem hγ₂' j)),ih]
  obtain ⟨t,ht',he⟩:=hn'.2
  rw [←two_mul,pow_mul] at he
  have hk := hpow (g*((γ^2)^k)⁻¹) ((block Q χ).mul_mem hg
    ((block Q χ).inv_mem ((block Q χ).pow_mem hγ₂' k))) k
  rw [inv_mul_cancel_right] at hk
  exact ⟨t,ht',he.trans hk.symm⟩

omit [Fact p.Prime] [Q.IsPrime] [CharP (ZI ⧸ Q) p] in
theorem inertia_block (ht:TraceAt p Q χ γ) {g:GI} (hg:InQ Q g) : g∈block Q χ := by
  refine ⟨?_,ht.sat g hg⟩
  change g • Q=Q
  apply SetLike.ext
  intro t
  rw [mem_pointwise_smul_iff_inv_smul_mem,←Ideal.Quotient.eq_zero_iff_mem,
    ←Ideal.Quotient.eq_zero_iff_mem,hg.inv t]

theorem TraceAt.split_square (ht:TraceAt p Q χ γ) (ho:¬p∣2)
    {c:GI→GI→UnitsA} (hc:Cycle (cutGroup χ) (2^e) c)
    (h1:∀g∈block Q χ,∀x∈block Q χ,∀y∈block Q χ,c g (x*y)=c g x*c g y)
    (h2:∀g∈block Q χ,∀x∈block Q χ,∀y∈block Q χ,c (x*y) g=c x g*c y g)
    (hz:∀g∈block Q χ,c g (γ^2)=1 ∧ c (γ^2) g=1) :
    Split (block Q χ) (2^e) (fun g f=>c g f ^ 2) := by
  have hγ₂:γ^2∈block Q χ:=⟨(stabilizer GI Q).pow_mem
    (Previous.stable_frob (p:=p) Q ht.res) 2,(TateImage.squareAt χ γ).property⟩
  have hL (g:GI) : Loc (c g) := hc.1.pre (continuous_const.prodMk continuous_id)
  have hR (g:GI) : Loc (fun x=>c x g) := hc.1.pre (continuous_id.prodMk continuous_const)
  have hD (g:GI) : Loc (fun x=>c g x / c x g) :=
    fun x=>((hL g x).and (hR g x)).mono fun _ h=>congrArg₂ (·/·) h.1 h.2
  have reach (g x:GI) (hg:g∈block Q χ) (hx:x∈block Q χ) :
      ∃t,InQ Q t ∧ c g t/c t g=c g x/c x g :=
    ht.hit (hD g) (fun u hu=>by
      rw [h1 g hg u hu _ hγ₂,h2 g hg u hu _ hγ₂,(hz _ hg).1,(hz _ hg).2,mul_one,mul_one]) hx
  have h1' (g:GI) (hg:InQ Q g) : Bit Q e (c g) := by
    have h:=inertia_block ht hg
    exact ⟨hL g,fun x y hx hy=>h1 _ h _ (inertia_block ht hx) _ (inertia_block ht hy),
      fun x hx=>(hc.2 g h.2 x (ht.sat _ hx)).1⟩
  have h2' (g:GI) (hg:InQ Q g) : Bit Q e (fun x=>c x g) := by
    have h:=inertia_block ht hg
    exact ⟨hR g,fun x y hx hy=>h2 _ h _ (inertia_block ht hx) _ (inertia_block ht hy),
      fun x hx=>(hc.2 x (ht.sat _ hx) g h.2).1⟩
  have sym (g x:GI) (hg:g∈block Q χ) (hx:x∈block Q χ) : c g x=c x g:=by
    obtain ⟨u,hu,he⟩:=reach g x hg hx
    obtain ⟨v,hv,he'⟩:=reach u g (inertia_block ht hu) hg
    rw [symmetric ho h1' h2' hu hv,div_self'] at he'
    rw [div_eq_one.mp he'.symm,div_self'] at he
    exact div_eq_one.mp he.symm
  refine ⟨fun g=>(c g g)⁻¹,fun g=>((hc.1.pre (continuous_id.prodMk continuous_id)) g).mono
    fun _ h=>congrArg Inv.inv h,fun g hg=>⟨?_,fun x hx=>?_⟩⟩
  · rw [inv_pow,(hc.2 g hg.2 g hg.2).1,inv_one]
  have he:=(hc.2 g hg.2 x hx.2).2 x hx.2
  rw [h2 x hx g hg x hx,h1 g hg x hx x hx] at he
  have ha:actU g (c x x)=c x x:=by
    suffices actU g (c x x)*(c g x*c g x)=c x x*(c g x*c g x) from mul_right_cancel this
    exact he.symm.trans (by ac_rfl)
  rw [Descent.boundary,map_inv,ha,h2 _ ((block Q χ).mul_mem hg hx) _ hg _ hx,
    h1 _ hg _ hg _ hx,h1 _ hx _ hg _ hx,sym x g hx hg]
  rw [←mul_inv,div_inv_eq_mul,eq_inv_mul_iff_mul_eq]
  change c g g * c x x * (c g x ^ 2)=_
  rw [pow_two]
  ac_rfl

variable {m:ℚ} {I R J:Type} [AddCommGroup I] [CommRing R] [Algebra O R]
    [Fintype J] (M:Dial J R) (hm:m≠0) (hl:m≠1)
    {a:I→R} {b:GI→I} {X Y:GI→R→+Geom m}

/-- The new row has zero old Frobenius value even after reversing its
address by the *new* conjugator α. -/
theorem Thread.reverse_old {α:GI} (hα:α∉cutGroup χ) (hγ:γ∉cutGroup χ)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hy:Thread (cutGroup χ) a b e Y) (hφ:b (γ^2)=0)
    (hfy:∀P:Geom m,(2:ℕ)^e • P=0→act m (γ^2) P=P)
    (hy₀:∀v,Y (γ^2) v=0) (v w:R) :
    shiftBy v (against α Y) (γ^2) w=0 := by
  let u:=α*γ⁻¹
  have hu:u∈cutGroup χ:=by
    have ea:χ α= -1:=(Int.units_eq_one_or (χ α)).resolve_left hα
    have eg:χ γ= -1:=(Int.units_eq_one_or (χ γ)).resolve_left hγ
    change χ (α*γ⁻¹)=1
    rw [map_mul,map_inv,ea,eg]
    decide
  have hi:=(cutGroup χ).inv_mem hu
  have hγ₂:γ^2∈cutGroup χ:=(TateImage.squareAt χ γ).property
  have he:Y (γ^2*u⁻¹)=Y u⁻¹:=by
    apply AddMonoidHom.ext
    intro t
    rw [hy.at_zero ha hb hγ₂ hi hφ,hy₀,zero_add,hfy _ (hy.apt _ hi _)]
  rw [shiftBy_at,against_at,show α*γ^2*α⁻¹=u*(γ^2*u⁻¹) by unfold u;rw [pow_two];group,
    hy.law _ hu _ ((cutGroup χ).mul_mem hγ₂ hi),he,←hy.law _ hu _ hi,mul_inv_cancel,
    hy.identity ha hb,act_zero]

/-- Two transverse rows are allowed. Their arithmetic Frobenius values
must vanish but nothing is required about their inertia values. -/
theorem TraceAt.orthogonal (ht:TraceAt p Q χ γ) (ho:¬p∣2)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (hφ:b (γ^2)=0) (hquiet:∀g,InQ Q g→b g=0)
    (hfy:∀P:Geom m,(2:ℕ)^e • P=0→act m (γ^2) P=P)
    (hfix:∀g,InQ Q g→∀P:Geom m,(2:ℕ)^e • P=0→act m g P=P)
    (hx₀:∀v,X (γ^2) v=0) (hy₀:∀v,Y (γ^2) v=0) (z:GI) :
    Split (decomp (cutGroup χ) (site p) z) (2^e)
      (localValue (site p) z (cup M hm hl e a b ((2:ℕ) • X) Y)) := by
  have hγ₂:γ^2∈cutGroup χ:=(TateImage.squareAt χ γ).property
  have hz (g:GI) (hg:g∈block Q χ) : b g=0:=by
    obtain ⟨t,hi,he⟩:=ht.hit hb.near
      (fun u hu=>by rw [hb.plus _ hu.2 _ hγ₂,hφ,add_zero]) hg
    exact he.symm.trans (hquiet _ hi)
  have hr (g:GI) (hg:g∈block Q χ) (P:Geom m) (hP:(2:ℕ)^e • P=0) :
      act m g P=P := by
    obtain ⟨t,hi,he⟩:=ht.hit (ReciprocalSums.WeilPairing.Clock.loc_act P)
      (fun u _=>by rw [act_mul,hfy _ hP]) hg
    exact he.symm.trans (hfix _ hi _ hP)
  have hs (g:GI) (hg:g∈block Q χ) {t:I} (ht:t=0)
      {Z:R→+Geom m} (hc:∀v,(2:ℕ)^e • Z v=0) : step m (a t) g Z=Z:=by
    apply AddMonoidHom.ext
    intro v
    rw [step_at,ht,ha.origin,one_mul,hr g hg _ (hc _)]
  let c:=cup M hm hl e a b X Y
  have he (g:GI) (hg:g∈block Q χ) (x:GI) (hx':x∈cutGroup χ) :
      c g x=line M hm hl e (X g) (Y x):=by
    unfold c cup
    rw [hs g hg (neg_eq_zero.mpr (hz _ hg)) (hy.apt _ hx')]
  have hc:=cycle M hm hl ha hb hx hy
  have h0:Split (block Q χ) (2^e) (fun g x=>c g x^2):=by
    apply ht.split_square (c:=c) ho hc
    · intro g hg x hxx y hyy
      rw [he _ hg _ ((cutGroup χ).mul_mem hxx.2 hyy.2),he _ hg _ hxx.2,he _ hg _ hyy.2,
        hy.law _ hxx.2 _ hyy.2,Pi.neg_apply,hs x hxx (neg_eq_zero.mpr (hz _ hxx)) (hy.apt _ hyy.2)]
      exact line_right M hm hl (hx.apt _ hg.2) (hy.apt _ hxx.2) (hy.apt _ hyy.2)
    · intro g hg x hxx y hyy
      rw [he _ ((block Q χ).mul_mem hxx hyy) _ hg.2,he _ hxx _ hg.2,he _ hyy _ hg.2,
        hx.law _ hxx.2 _ hyy.2,hs x hxx (hz _ hxx) (hx.apt _ hyy.2)]
      exact line_left M hm hl (hx.apt _ hxx.2) (hx.apt _ hyy.2) (hy.apt _ hg.2)
    · intro g hg
      have hγ':γ^2∈block Q χ:=⟨(stabilizer GI Q).pow_mem
        (Previous.stable_frob (p:=p) Q ht.res) 2,hγ₂⟩
      rw [he _ hg _ hγ₂,he _ hγ' _ hg.2]
      unfold line
      constructor
      · exact Finset.prod_eq_one fun j _=>by rw [hy₀,pairing,Symbols.at_null]; rfl
      exact Finset.prod_eq_one fun j _=>by
        rw [hx₀,pairing_flip,pairing,Symbols.at_null]
        exact inv_one
  refine Previous.all_places (p:=p) Q (cycle M hm hl ha hb (hx.multiplied 2) hy)
    (Previous.stable_frob (p:=p) Q ht.res) ht.outside ?_ z
  obtain ⟨d,hd,hv⟩:=h0
  exact ⟨d,hd,fun g hg=>⟨(hv g hg).1,fun x hxx=>
    (cup_nsmul M hm hl hx hy hg.2 hxx.2 2).trans ((hv _ hg).2 x hxx)⟩⟩

end ReciprocalSums.DescentCohomology.Weave
end
