import ReciprocalSums.WeilPairing.Circle
import ReciprocalSums.Descent.LocalSpin
import ReciprocalSums.Descent.QuadraticPairs.Source

/-! Keep both actual finite coordinates on the same
permutation orbit. The integral pairing is the sum over this orbit,
without a diagonalization or division by its cardinality. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open Filter Finset
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ}
    {X Y:Γ K→I→Geom m}

structure Motion (H:Subgroup (Γ K)) (b:Γ K→I) : Prop where
  near : Loc b
  plus : ∀g∈H,∀f∈H,b (g*f)=b g+b f
  stop : ∃w:ℕ,∀i:I,(2:ℕ)^w • i=0

structure Thread (H:Subgroup (Γ K)) (b:Γ K→I) (e:ℕ)
    (X:Γ K→I→Geom m) : Prop where
  apt : ∀g∈H,∀j,(2:ℕ)^e • X g j=0
  near : ∀j,Loc (fun g=>X g j)
  law : ∀g∈H,∀f∈H,∀j,X (g*f) j=act m g (X f (j+b g))+X g j

lemma Motion.id (hb:Motion H b):b 1=0:=by
  have h:=hb.plus 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma Motion.pow (hb:Motion H b) {g:Γ K} (hg:g∈H) (i:ℕ) :
    b (g^i)=i • b g:=by
  induction i with
  | zero=>rw [pow_zero,hb.id,zero_smul]
  | succ i ih=>rw [pow_succ,hb.plus _ (H.pow_mem hg i) _ hg,ih,add_smul,one_smul]

lemma Thread.id (hx:Thread H b e X) (hb:Motion H b) (j:I):X 1 j=0:=by
  have h:=hx.law 1 H.one_mem 1 H.one_mem j
  rw [one_mul,hb.id,add_zero,act_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable (hm:m≠0) (hl:m≠1)

include hm hl in
lemma Thread.empty (hx:Thread H b e X) (hb:Motion H b) {g:Γ K}
    (hg:g∈H) (hz:b g=0) (j:I) (r:ℕ) (hr:(2:ℕ)^r • X g j=0):
    X (g^(2^r:ℕ)) j=0:=by
  induction r generalizing g with
  | zero=>simpa using hr
  | succ r ih=>
    rw [pow_succ',pow_mul]
    apply ih (H.pow_mem hg 2) (by rw [hb.pow hg,hz,smul_zero])
    rw [pow_two,hx.law _ hg _ hg,hz,add_zero,smul_add]
    have h₂:(2:ℕ) • ((2:ℕ)^r • X g j)=0:=by rw [←mul_smul,←pow_succ'];exact hr
    change (2:ℕ)^r • actHom m g (X g j)+(2:ℕ)^r • X g j=0
    rw [←map_nsmul]
    change act m g _+_=0
    rw [geom_fixed_of_two hm hl _ ((two_smul ℕ _).symm.trans h₂),←two_smul ℕ,h₂]

variable [Fintype I]

include hm hl in
theorem Thread.small (hx:Thread H b e X) (hb:Motion H b) (hc:IsClosed (H:Set (Γ K))):
    ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃d:ℕ,U.index=2^d) ∧
      ∀g∈U,∀j,X g.val j=0:=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hc.isCompact
  let U:Subgroup H:={
    carrier:={g|b g.val=0 ∧ ∀j,X g.val j=0}
    one_mem':=⟨hb.id,hx.id hb⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      change b (g.val*f.val)=0 ∧ ∀j,X (g.val*f.val) j=0
      rw [hb.plus _ g.property _ f.property,hg,hf,add_zero]
      exact ⟨rfl,fun j=>by rw [hx.law _ g.property _ f.property,ef,act_zero,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨he,eg⟩
      have hi:=(g⁻¹).property
      have hz:=hb.plus _ hi _ g.property
      change b (g.val⁻¹*g.val)=_ at hz
      rw [inv_mul_cancel,hb.id,he,add_zero] at hz
      refine ⟨hz.symm,fun j=>?_⟩
      have hu:=hx.law _ hi _ g.property j
      rw [eg,act_zero,zero_add] at hu
      change X (g.val⁻¹*g.val) j=_ at hu
      rw [inv_mul_cancel,hx.id hb] at hu
      exact hu.symm }
  have ho:IsOpen (U:Set H):=by
    apply U.isOpen_of_mem_nhds (g:=1)
    have hg:Loc (fun g:H=>b g.val):=hb.near.pre continuous_subtype_val
    have he (i:I):Loc (fun g:H=>X g.val i):=(hx.near i).pre continuous_subtype_val
    filter_upwards [hg 1,eventually_all.mpr (fun i=>he i 1)] with g h h'
    exact ⟨h.trans hb.id,fun j=>(h' j).trans (hx.id hb j)⟩
  letI : Finite (H ⧸ U):=U.quotient_finite_of_isOpen ho
  letI : U.FiniteIndex:=U.finiteIndex_of_finite_quotient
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
  change b ((f.val^(2^w:ℕ))^(2^e:ℕ))=0 ∧ ∀j,X ((f.val^(2^w:ℕ))^(2^e:ℕ)) j=0
  exact ⟨by rw [hb.pow hg,hs,smul_zero],fun j=>hx.empty hm hl hb hg hs j e (hx.apt _ hg j)⟩

def line (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom m) (g f:Γ K) (j:I) :=
  pairing hm hl e (X g j) (act m g (Y f (j+b g)))

def braid (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom m) (g f:Γ K) :=
  ∏j,line hm hl b e X Y g f j

lemma actuated (g:Γ K) {x:Geom m} (h:(2:ℕ)^e • x=0) :
    (2:ℕ)^e • act m g x=0:=by
  change (2:ℕ)^e • actHom m g x=0
  rw [←map_nsmul,h,map_zero]

omit [Fintype I] in
lemma cross (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    {g f k:Γ K} (hg:g∈H) (hf:f∈H) (hk:k∈H) (j:I):
    line hm hl b e X Y g f j*line hm hl b e X Y (g*f) k j=
    Units.map g.toRingHom.toMonoidHom (line hm hl b e X Y f k (j+b g))*
      line hm hl b e X Y g (f*k) j:=by
  have h₁:=actuated g (hx.apt f hf (j+b g))
  have h₂:=actuated g (actuated f (hy.apt k hk (j+b g+b f)))
  have h₃:=actuated g (hy.apt f hf (j+b g))
  unfold line
  rw [hx.law g hg f hf,hy.law f hf k hk,hb.plus g hg f hf,←add_assoc j,
    act_mul,act_add,bi_left hm hl h₁ (hx.apt _ hg j) h₂,
    equivariant,bi_right hm hl (hx.apt _ hg j) h₂ h₃]
  ac_rfl

theorem cycle (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y):
    Cycle H (2^e) (braid hm hl b e X Y):=by
  refine ⟨?_,fun g hg f hf=>⟨?_,fun k hk=>?_⟩⟩
  · rintro ⟨g,f⟩
    have hn (j:I):∀ᶠ u in 𝓝 (g,f),
        line hm hl b e X Y u.1 u.2 j=line hm hl b e X Y g f j:=by
      have hs:Tendsto (Prod.fst:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 g):=continuous_fst.tendsto _
      have ht:Tendsto (Prod.snd:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 f):=continuous_snd.tendsto _
      filter_upwards [hs.eventually (hx.near j g),hs.eventually (hb.near g),
        ht.eventually (hy.near (j+b g) f),
        hs.eventually (ReciprocalSums.WeilPairing.Clock.loc_act (Y f (j+b g)) g)] with u ha hc hd he
      rw [line,line,ha,hc,hd,he]
    filter_upwards [eventually_all.mpr hn] with u hu
    exact prod_congr rfl fun j _=>hu j
  · rw [braid,←prod_pow]
    exact prod_eq_one fun j _=>ReciprocalSums.WeilPairing.root hm hl (hx.apt _ hg j)
      (actuated g (hy.apt _ hf (j+b g)))
  unfold braid
  rw [←Equiv.prod_comp (Equiv.addRight (b g)) (line hm hl b e X Y f k),
    map_prod,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun j _=>cross hm hl hb hx hy hg hf hk j

theorem core (hb:Motion H b) (hy:Thread H b e Y) (hc:IsClosed (H:Set (Γ K))) :
    Core H (braid hm hl b e X Y):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=hy.small hm hl hb hc
  refine ⟨U,ho,hn,hi,fun g _ f hf=>?_⟩
  apply prod_eq_one
  intro j _
  rw [line,hz _ hf,act_zero,pairing,Symbols.at_null]
  rfl

end ReciprocalSums.DescentCohomology.Braid
end

/-! Geometric global product to local integral conductor.
The local source is evaluated on the right, using exactly one free
coordinate, not d independent coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound Filter Finset
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] [Fintype I] {e:ℕ}
section Place
variable {m:ℚ} (hm:m≠0) (hl:m≠1) {X Y:Γ ℚ→I→Geom m}
  {χ:Quad ℚ} {b:Γ ℚ→I}

def restrictAt (v:Site) (a:Γ ℚ) (X:Γ ℚ→I→Geom m)
    (g:Γ (atSite v)) (j:I):=twistedPoint v a m (X (twistedRes v a g) j)

theorem braid_at (v:Site) (a:Γ ℚ) (ht:placeMap v m≠0) (hu:placeMap v m≠1) :
    localValue v a (braid hm hl b e X Y)=braid ht hu (b ∘ twistedRes v a) e
      (restrictAt v a X) (restrictAt v a Y):=by
  funext g f
  change Units.map (twistedMap v a).toMonoidHom
    (braid hm hl b e X Y (twistedRes v a g) (twistedRes v a f))=_
  rw [braid,braid,map_prod]
  refine prod_congr rfl fun j _=>?_
  rw [line,line,twisted_pair hm hl v a ht hu,twisted_action]
  rfl

theorem strict_zero {K:Type} [Field K] [CharZero K] {m':K} (ht:m'≠0) (hu:m'≠1)
    (w:Γ K→I) (A B:Γ K→I→Geom m') (hA:∀g j,A g j=0):
    Split ⊤ (2^e) (braid ht hu w e A B):=by
  refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g _=>⟨one_pow _,fun f _=>?_⟩⟩
  rw [show Descent.boundary (fun _:Γ K=>(1:(Ω K)ˣ)) g f=1 by simp [Descent.boundary,actU]]
  apply prod_eq_one
  intro j _
  rw [line,hA,pairing_flip,pairing,Symbols.at_null]
  exact inv_one

theorem to_other {d:ℚ} (hd:d<0) (hχ:Cuts d χ) {a z:Γ ℚ}
    (ht:∀σ,twistedRes dyad z σ∈cutGroup χ) (hn:χ a≠χ z)
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (ho:OddZero χ (2^e) (braid hm hl b e X Y))
    (hz:∀g j,restrictAt dyad z X g j=0):
    Split ⊤ (2^e)
      (braid (place_ne_zero dyad hm) (place_ne_one dyad hl) (b ∘ twistedRes dyad a)
        e (restrictAt dyad a X) (restrictAt dyad a Y)):=by
  rw [←braid_at hm hl dyad a (place_ne_zero dyad hm) (place_ne_one dyad hl)]
  apply one_branch hd hχ ht hn (cycle hm hl hb hx hy)
    (core hm hl hb hy ((cutGroup χ).isClosed_of_isOpen (Center.cut_open χ))) ho
  rw [braid_at hm hl dyad z (place_ne_zero dyad hm) (place_ne_one dyad hl)]
  exact strict_zero _ _ _ _ _ hz
end Place

local notation "G₂" => Γ ℚ_[2]
local notation "k₂" => ℚ_[2]
variable {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J]
    (M:Dial J V) {m:k₂} (hm:m≠0) (hl:m≠1)
    {a:I→V} {s t:G₂→I}

theorem expanding (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G₂→Tangent V m e) (c:V) (D:Board m t e) :
    (fun g h=>((M.pair hm hl ha hs ht ho).cup X (M.source a c D) g h).toMul)=
      braid hm hl s e (fun g j=>(X g (c*a j)).val) (shifted m t D.val):=by
  funext g h
  change (M.chord hm hl e (X g) (spin a t m e g (M.source a c D h))).toMul=_
  rw [M.spin_source ha,map_sum,toMul_sum,braid]
  refine prod_congr rfl fun j _=>?_
  rw [M.right_atom hm hl]
  have hh:j-t g=j+s g:=by rw [sub_eq_add_neg,eq_neg_of_add_eq_zero_left (ho g)]
  rw [hh]
  rfl

theorem local_receipt (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G₂→Tangent V m e) (c:V) (D:Board m t e)
    (h:Split ⊤ (2^e) (braid hm hl s e (fun g j=>(X g (c*a j)).val) (shifted m t D.val))):
    neutral e ((M.pair hm hl ha hs ht ho).cup X (M.source a c D)):=by
  rw [neutral_iff,expanding M hm hl ha hs ht ho]
  exact h

end ReciprocalSums.DescentCohomology.Braid
end
