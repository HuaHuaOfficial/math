import ReciprocalSums.LocalConditions.Chord

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]

section Compact
variable {K:Type} [Field K] [CharZero K] {m:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom m}

theorem negative (hb:Braid.Motion H b) : Braid.Motion H (-b) := by
  refine ⟨fun g=>(hb.near g).mono (fun y hy=>congrArg Neg.neg hy),fun g hg f hf=>?_,hb.stop⟩
  rw [Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,hb.plus g hg f hf,neg_add]

theorem Thread.at_zero (hx:Thread H a b e X) (ha:Wave e a)
    (hb:Braid.Motion H b) {g f:Γ K} (hg:g∈H) (hf:f∈H) (hz:b g=0) (v:V):
    X (g*f) v=X g v+act m g (X f v):=by
  rw [hx.law g hg f hf,AddMonoidHom.add_apply,step_at,hz,ha.origin,one_mul]

theorem Thread.identity (hx:Thread H a b e X) (ha:Wave e a)
    (hb:Braid.Motion H b) (v:V):X 1 v=0:=by
  have h:=hx.at_zero ha hb H.one_mem H.one_mem hb.id v
  rw [one_mul,act_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable (hm:m≠0) (hl:m≠1)
include hm hl in
theorem Thread.empty (hx:Thread H a b e X) (ha:Wave e a) (hb:Braid.Motion H b)
    {g:Γ K} (hg:g∈H) (hz:b g=0) (v:V) (r:ℕ) (hr:(2:ℕ)^r • X g v=0):
    X (g^(2^r:ℕ)) v=0:=by
  induction r generalizing g with
  | zero=>simpa using hr
  | succ r ih=>
    rw [pow_succ',pow_mul]
    apply ih (H.pow_mem hg 2) (by rw [hb.pow hg,hz,smul_zero])
    rw [pow_two,hx.at_zero ha hb hg hg hz,smul_add]
    have h₂:(2:ℕ) • ((2:ℕ)^r • X g v)=0:=by rw [←mul_smul,←pow_succ'];exact hr
    change (2:ℕ)^r • X g v+(2:ℕ)^r • actHom m g (X g v)=0
    rw [←map_nsmul (actHom m g)]
    change (2:ℕ)^r • X g v + act m g ((2:ℕ)^r • X g v)=0
    rw [geom_fixed_of_two hm hl _ ((two_smul ℕ _).symm.trans h₂),←two_smul ℕ,h₂]

variable [Fintype J] (M:Dial J V)

include M hm hl in
theorem Thread.small (hx:Thread H a b e X) (ha:Wave e a)
    (hb:Braid.Motion H b) (hc:IsClosed (H:Set (Γ K))):
    ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃d:ℕ,U.index=2^d) ∧
      ∀g∈U,∀v,X g.val v=0:=by
  let : CompactSpace H:=isCompact_iff_compactSpace.mp hc.isCompact
  let U:Subgroup H:={
    carrier:={g|b g.val=0 ∧ ∀v,X g.val v=0}
    one_mem':=⟨hb.id,hx.identity ha hb⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      change b (g.val*f.val)=0 ∧ ∀v,X (g.val*f.val) v=0
      rw [hb.plus _ g.property _ f.property,hg,hf,add_zero]
      exact ⟨rfl,fun j=>by rw [hx.at_zero ha hb g.property f.property hg,ef,act_zero,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨he,eg⟩
      have hi:=(g⁻¹).property
      have hz:=hb.plus _ hi _ g.property
      change b (g.val⁻¹*g.val)=_ at hz
      rw [inv_mul_cancel,hb.id,he,add_zero] at hz
      refine ⟨hz.symm,fun j=>?_⟩
      have hu:=hx.at_zero ha hb hi g.property hz.symm j
      rw [eg,act_zero,add_zero] at hu
      change X (g.val⁻¹*g.val) j=_ at hu
      rw [inv_mul_cancel,hx.identity ha hb] at hu
      exact hu.symm }
  have ho:IsOpen (U:Set H):=by
    apply U.isOpen_of_mem_nhds (g:=1)
    have hg:Loc (fun g:H=>b g.val):=hb.near.pre continuous_subtype_val
    have he (i:J):Loc (fun g:H=>X g.val (M.b i)):=(hx.near _).pre continuous_subtype_val
    filter_upwards [hg 1,eventually_all.mpr (fun i=>he i 1)] with g h h'
    refine ⟨h.trans hb.id,fun v=>?_⟩
    rw [←M.b.sum_repr v,map_sum]
    exact sum_eq_zero fun j _=>by rw [scalar (hx.apt _ g.property),(h' j).trans
      (hx.identity ha hb _),smul_zero]
  let : Finite (H ⧸ U):=U.quotient_finite_of_isOpen ho
  let : U.FiniteIndex:=U.finiteIndex_of_finite_quotient
  refine ⟨U.normalCore,U.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.normalCore_isClosed (U.isClosed_of_isOpen ho)),inferInstance,?_,
    fun g hg=>(U.normalCore_le hg).2⟩
  obtain ⟨w,hw⟩:=hb.stop
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  refine QuotientGroup.induction_on y (fun x=>⟨w+e,?_⟩)
  rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  intro z
  rw [←conj_pow,pow_add,pow_mul]
  let f:=z*x*z⁻¹
  have hg:=H.pow_mem f.property (2^w:ℕ)
  have hs:b (f.val^(2^w:ℕ))=0:=(hb.pow f.property _).trans (hw _)
  change b ((f.val^(2^w:ℕ))^(2^e:ℕ))=0 ∧ ∀v,X ((f.val^(2^w:ℕ))^(2^e:ℕ)) v=0
  exact ⟨by rw [hb.pow hg,hs,smul_zero],fun v=>hx.empty hm hl ha hb hg hs v e (hx.apt _ hg v)⟩

theorem core (ha:Wave e a) (hb:Braid.Motion H b) (hy:Thread H a (-b) e Y)
    (hc:IsClosed (H:Set (Γ K))) : Core H (cup M hm hl e a b X Y):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=hy.small hm hl M ha (negative hb) hc
  refine ⟨U,ho,hn,hi,fun g _ f hf=>?_⟩
  unfold cup line
  apply prod_eq_one
  intro j _
  rw [step_at,hz _ hf,act_zero,pairing,Symbols.at_null]
  rfl
end Compact

variable {I V J:Type} [AddCommGroup I] [CommRing V] [Algebra O V] [Fintype J]
    (M:Dial J V) {χ:Quad ℚ} {m:ℚ} (hm:m≠0) (hl:m≠1)
    {X Y:Γ ℚ→V→+Geom m} {a:I→V} {b:Γ ℚ→I} {e:ℕ}

theorem Thread.at_place {H:Subgroup (Γ ℚ)} (hx:Thread H a b e X)
    (v:Site) (d:Γ ℚ) :
    Thread (H.comap (twistedRes v d).toMonoidHom) a (b ∘ twistedRes v d) e
      (restrictAt v d X):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf=>?_⟩
  · change (2:ℕ)^e • twistedPoint v d m (X (twistedRes v d g) j)=0
    rw [←map_nsmul,hx.apt (twistedRes v d g) hg,map_zero]
  · exact (((hx.near j).pre (twistedRes v d).continuous) g).mono
      fun f h=>congrArg (twistedPoint v d m) h
  apply AddMonoidHom.ext
  intro t
  change twistedPoint v d m (X (twistedRes v d (g*f)) t)=_
  rw [map_mul,hx.law (twistedRes v d g) hg (twistedRes v d f) hf,
    AddMonoidHom.add_apply,step_at,map_add,twisted_action]
  rfl

theorem connect {d:ℚ} (hd:d<0) (hχ:Cuts d χ) {w z:Γ ℚ}
    (hi:∀g,twistedRes dyad z g∈cutGroup χ) (hn:χ w≠χ z)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (hod:OddZero χ (2^e) (cup M hm hl e a b X Y))
    (hz:∀g v,restrictAt dyad z X g v=0)
    {u t:G₂→I} (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0)
    (hr:b ∘ twistedRes dyad w=u)
    (X₀ Y₀:G₂→Tangent V (m:k₂) e)
    (hX:∀g v,restrictAt dyad w X g v=(X₀ g v).val)
    (hY:∀g v,restrictAt dyad w Y g v=(Y₀ g v).val) :
    neutral e ((M.pair (place_ne_zero dyad hm) (place_ne_one dyad hl) ha hu ht ho).cup X₀ Y₀):=by
  have hh : Split ⊤ (2^e) (localValue dyad w (cup M hm hl e a b X Y)):=by
    apply one_branch hd hχ hi hn (cycle M hm hl ha hb hx hy)
      (core hm hl M ha hb hy ((cutGroup χ).isClosed_of_isOpen (Center.cut_open χ))) hod
    rw [cup_at M hm hl dyad z (place_ne_zero dyad hm) (place_ne_one dyad hl)]
    refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g _=>⟨one_pow _,fun f _=>?_⟩⟩
    rw [show Descent.boundary (fun _:Γ (atSite dyad)=>(1:(Ω (atSite dyad))ˣ)) g f=1 by simp [Descent.boundary,actU]]
    unfold cup line
    apply prod_eq_one
    intro j _
    rw [hz,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  rw [cup_at M hm hl dyad w (place_ne_zero dyad hm) (place_ne_one dyad hl),hr] at hh
  rw [neutral_iff]
  suffices he:(fun g f=>((M.pair (place_ne_zero dyad hm) (place_ne_one dyad hl) ha hu ht ho).cup
      X₀ Y₀ g f).toMul)=cup M (place_ne_zero dyad hm) (place_ne_one dyad hl) e a u
        (restrictAt dyad w X) (restrictAt dyad w Y) by rw [he]; exact hh
  funext g f
  let hne:(m:k₂)≠0:=place_ne_zero dyad hm
  let hne':(m:k₂)≠1:=place_ne_one dyad hl
  change (M.chord hne hne' e (X₀ g)
    (spin a t (m:k₂) e g (Y₀ f))).toMul=_
  unfold cup line
  rw [M.chord_value,toMul_sum]
  refine prod_congr rfl fun j _=>?_
  have heq:-u g=t g:=(eq_neg_of_add_eq_zero_right (ho g)).symm
  erw [step_at,hX,hY,heq]
  rfl

end ReciprocalSums.DescentCohomology.Weave
end
