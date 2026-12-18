import DotsCrossMThread
import DotsCrossKActual

/-! A genuine continuous Weil cocycle with a normal kernel of two-power index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology
open DotsCT.Braid (Motion)
open DotsCurve.Tower (Loc)
open DotsWeil (Symbols)
open DotsWeil.Descent (Cycle Core)
variable {K:Type} [Field K] [CharZero K] {α β:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ}
    {X Y:Γ K→I→Geom α β}
lemma Thread.id (hx:Thread H b e X) (hb:Motion H b) (j:I):X 1 j=0:=by
  have h:=hx.law 1 H.one_mem 1 H.one_mem j
  have he (P:Geom α β) : G5.CTSk.act (stable α β) 1 P = P := by cases P <;> rfl
  rw [one_mul,hb.id,add_zero,he] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable (hα:α≠0) (hm:β≠0) (hl:α≠β)

include hα hm hl in
lemma Thread.empty (hx:Thread H b e X) (hb:Motion H b) {g:Γ K}
    (hg:g∈H) (hz:b g=0) (j:I) (r:ℕ) (hr:(2:ℕ)^r • X g j=0):
    X (g^(2^r:ℕ)) j=0:=by
  induction r generalizing g with
  | zero=>simpa using hr
  | succ r ih=>
    rw [pow_succ',pow_mul]
    apply ih (H.pow_mem hg 2) (by rw [hb.pow hg,hz,smul_zero])
    rw [pow_two,hx.law _ hg _ hg,hz,add_zero,nsmul_add]
    have h₂:(2:ℕ) • ((2:ℕ)^r • X g j)=0:=by rw [←mul_smul,←pow_succ'];exact hr
    change (2:ℕ)^r • G5.CTSk.actHom (stable α β) g (X g j)+(2:ℕ)^r • X g j=0
    rw [←map_nsmul]
    change G5.CTSk.act (stable α β) g _+_=0
    rw [geom_fixed_of_two hα hm hl _ ((two_smul ℕ _).symm.trans h₂),←two_smul ℕ,h₂]

variable [Fintype I]

include hα hm hl in
theorem Thread.small (hx:Thread H b e X) (hb:Motion H b) (hc:IsClosed (H:Set (Γ K))):
    ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃d:ℕ,U.index=2^d) ∧
      ∀g∈U,∀j,X g.val j=0:=by
  let : CompactSpace H:=isCompact_iff_compactSpace.mp hc.isCompact
  let U:Subgroup H:={
    carrier:={g|b g.val=0 ∧ ∀j,X g.val j=0}
    one_mem':=⟨hb.id,hx.id hb⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      change b (g.val*f.val)=0 ∧ ∀j,X (g.val*f.val) j=0
      rw [hb.plus _ g.property _ f.property,hg,hf,add_zero]
      exact ⟨rfl,fun j=>by rw [hx.law _ g.property _ f.property,ef,G5.CTSk.act_zero,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨he,eg⟩
      have hi:=(g⁻¹).property
      have hz:=hb.plus _ hi _ g.property
      change b (g.val⁻¹*g.val)=_ at hz
      rw [inv_mul_cancel,hb.id,he,add_zero] at hz
      refine ⟨hz.symm,fun j=>?_⟩
      have hu:=hx.law _ hi _ g.property j
      rw [eg,G5.CTSk.act_zero,zero_add] at hu
      change X (g.val⁻¹*g.val) j=_ at hu
      rw [inv_mul_cancel,hx.id hb] at hu
      exact hu.symm }
  have ho:IsOpen (U:Set H):=by
    apply U.isOpen_of_mem_nhds (g:=1)
    have hg:Loc (fun g:H=>b g.val):=hb.near.pre continuous_subtype_val
    have he (i:I):Loc (fun g:H=>X g.val i):=(hx.near i).pre continuous_subtype_val
    filter_upwards [hg 1,eventually_all.mpr (fun i=>he i 1)] with g h h'
    exact ⟨h.trans hb.id,fun j=>(h' j).trans (hx.id hb j)⟩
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
  change b ((f.val^(2^w:ℕ))^(2^e:ℕ))=0 ∧ ∀j,X ((f.val^(2^w:ℕ))^(2^e:ℕ)) j=0
  exact ⟨by rw [hb.pow hg,hs,smul_zero],fun j=>hx.empty hα hm hl hb hg hs j e (hx.apt _ hg j)⟩

def line (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom α β) (g f:Γ K) (j:I) :=
  pairing hα hm hl e (X g j) (G5.CTSk.act (stable α β) g (Y f (j+b g)))

def braid (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom α β) (g f:Γ K) :=
  ∏j,line hα hm hl b e X Y g f j

lemma actuated (g:Γ K) {x:Geom α β} (h:(2:ℕ)^e • x=0) :
    (2:ℕ)^e • G5.CTSk.act (stable α β) g x=0:=by
  change (2:ℕ)^e • G5.CTSk.actHom (stable α β) g x=0
  rw [←map_nsmul,h,map_zero]

omit [Fintype I] in
lemma cup_cross (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    {g f k:Γ K} (hg:g∈H) (hf:f∈H) (hk:k∈H) (j:I):
    line hα hm hl b e X Y g f j*line hα hm hl b e X Y (g*f) k j=
    Units.map g.toRingHom.toMonoidHom (line hα hm hl b e X Y f k (j+b g))*
      line hα hm hl b e X Y g (f*k) j:=by
  have h₁:=actuated g (hx.apt f hf (j+b g))
  have h₂:=actuated g (actuated f (hy.apt k hk (j+b g+b f)))
  have h₃:=actuated g (hy.apt f hf (j+b g))
  unfold line
  rw [hx.law g hg f hf,hy.law f hf k hk,hb.plus g hg f hf,←add_assoc j,
    G5.CTSk.act_mul,G5.CTSk.act_add,bi_left hα hm hl h₁ (hx.apt _ hg j) h₂,
    equivariant,bi_right hα hm hl (hx.apt _ hg j) h₂ h₃]
  ac_rfl

theorem braid_cycle (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y):
    Cycle H (2^e) (braid hα hm hl b e X Y):=by
  refine ⟨?_,fun g hg f hf=>⟨?_,fun k hk=>?_⟩⟩
  · rintro ⟨g,f⟩
    have hn (j:I):∀ᶠ u in 𝓝 (g,f),
        line hα hm hl b e X Y u.1 u.2 j=line hα hm hl b e X Y g f j:=by
      have hs:Tendsto (Prod.fst:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 g):=continuous_fst.tendsto _
      have ht:Tendsto (Prod.snd:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 f):=continuous_snd.tendsto _
      filter_upwards [hs.eventually (hx.near j g),hs.eventually (hb.near g),
        ht.eventually (hy.near (j+b g) f),
        hs.eventually (loc_move (Y f (j+b g)) g)] with u ha hc hd he
      rw [line,line,ha,hc,hd,he]
    filter_upwards [eventually_all.mpr hn] with u hu
    exact prod_congr rfl fun j _=>hu j
  · rw [braid,←prod_pow]
    exact prod_eq_one fun j _=>DotsLift.CrossPrime.Triad.root hα hm hl (hx.apt _ hg j)
      (actuated g (hy.apt _ hf (j+b g)))
  unfold braid
  rw [←Equiv.prod_comp (Equiv.addRight (b g)) (line hα hm hl b e X Y f k),
    map_prod,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun j _=>cup_cross hα hm hl hb hx hy hg hf hk j

theorem braid_core (hb:Motion H b) (hy:Thread H b e Y) (hc:IsClosed (H:Set (Γ K))) :
    Core H (braid hα hm hl b e X Y):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=hy.small hα hm hl hb hc
  refine ⟨U,ho,hn,hi,fun g _ f hf=>?_⟩
  apply prod_eq_one
  intro j _
  rw [line,hz _ hf,G5.CTSk.act_zero,pairing,Symbols.at_null]
  rfl

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Thread.empty
#print axioms DotsLift.CrossPrime.Triad.Thread.small
#print axioms DotsLift.CrossPrime.Triad.cup_cross
#print axioms DotsLift.CrossPrime.Triad.braid_cycle
#print axioms DotsLift.CrossPrime.Triad.braid_core
