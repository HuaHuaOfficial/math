import Mathlib.GroupTheory.Sylow
import DotsRelativeGate

/-! The scalar obstruction need only satisfy the cocycle identity on
the selected field. Neither extension of that identity to the full
absolute group nor triviality at the last dyadic place is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace DotsCurve.Tower.Binary
open AstraSelmer Filter
open scoped Classical Topology

def ClassOn (H:Subgroup G) (c:Function2) : Prop :=
  Loc (fun p:G×G=>c p.1 p.2) ∧
  ∀σ∈H,∀τ∈H,∀υ∈H,c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ)

def Away (D:Site→G→Prop) (H:Subgroup G) (c:Function2) : Prop :=
  ∀v a,¬D v a→SplitOn (H.comap (twistedRes v a).toMonoidHom)
    (fun σ τ=>c (twistedRes v a σ) (twistedRes v a τ))

variable {H J:Subgroup G} {D E:Site→G→Prop} {q:G→Scalar} {c d:Function2}
    {s:G} {b:G→Scalar}

theorem ClassOn.on_subgroup (hc:ClassOn H c) (h:J≤H) : ClassOn J c :=
  ⟨hc.1,fun a ha u hu v hv=>hc.2 a (h ha) u (h hu) v (h hv)⟩

theorem Away.on_subgroup (hc:Away D H c) (h:J≤H) (he:∀v a,D v a→E v a) :
    Away E J c:=by
  intro v a hv
  obtain ⟨b,hb,e⟩:=hc v a (mt (he v a) hv)
  exact ⟨b,hb,fun σ hσ τ hτ=>e σ (h hσ) τ (h hτ)⟩

theorem Away.eq_on (h : ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=d σ τ) (hs : Away D H c) :
    Away D H d := by
  intro v a hv
  obtain ⟨b,hb,e⟩ := hs v a hv
  exact ⟨b,hb,fun σ hσ τ hτ => (h _ hσ _ hτ).symm.trans (e σ hσ τ hτ)⟩

theorem ClassOn.pre {X : Type} [TopologicalSpace X] (hc:ClassOn H c)
    {f g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Loc (fun x => c (f x) (g x)) :=
  hc.1.pre (hf.prodMk hg)

theorem ClassOn.change {c : Function2} (hc : ClassOn H c)
    {b : G → Scalar} (hb : Loc b) : ClassOn H (adjust c b) := by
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

theorem Away.change {c : Function2} (hc : Away D H c)
    {b : G → Scalar} (hb : Loc b) : Away D H (adjust c b) := by
  intro v a hv
  obtain ⟨u,hu,h⟩ := hc v a hv
  let t := twistedRes v a
  refine ⟨fun σ => u σ-b (t σ),?_,?_⟩
  · intro σ
    filter_upwards [hu σ,hb.pre t.continuous σ] with τ e₁ e₂
    exact congrArg₂ (· - ·) e₁ e₂
  intro σ hσ τ hτ
  change adjust c b (t σ) (t τ)=_
  unfold adjust
  have he : c (t σ) (t τ)=u σ+u τ-u (σ*τ) := h σ hσ τ hτ
  rw [←map_mul,he]
  ring

theorem ClassOn.extend_lc (hq : IsBit H q) (s : G) (hc : ClassOn H c) (hb : Loc b) :
    Loc (extendSection q s c b) := by
  intro σ
  have hm : Continuous (fun x : G => x*s⁻¹) := by fun_prop
  filter_upwards [hq.1 σ,hb σ,hb.pre hm σ,hc.pre hm (continuous_const (y:=s)) σ]
    with τ hq' e f g
  unfold extendSection
  rw [hq',e,f,g]

theorem ClassOn.adjust_zero (hq : IsBit H q) (hs : s∈H) (hq1 : q s=1)
    (hc : ClassOn H c)
    (he : ∀ σ ∈ cut hq, ∀ τ ∈ cut hq, c σ τ=b σ+b τ-b (σ*τ))
    {σ τ : G} (hσ : σ∈cut hq) (hτ : τ∈H) :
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

theorem ClassOn.single_symbol (hq : IsBit H q) (hs : s∈H) (hq1 : q s=1)
    (hc : ClassOn H c)
    (hz : ∀ σ ∈ cut hq, ∀ τ ∈ H, c σ τ=0) :
    IsBit H (c s) ∧ ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=Cup q (c s) σ τ := by
  have he (σ : G) (hσ : σ∈H) (τ : G) (hτ : τ∈H) : c σ τ=q σ*c s τ := by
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

theorem from_quadratic (hq:IsBit H q) (hs:s∈H) (he:q s=1)
    (hc:ClassOn H c) (hv:Away D H c) (h0:SplitOn (cut hq) c)
    (hn:∀r:G→Scalar,IsBit H r→Away D H (Cup q r)→SplitOn H (Cup q r)) :
    SplitOn H c:=by
  obtain ⟨b,hb,e⟩ := h0
  have hu := ClassOn.extend_lc hq s hc hb
  have hd := hc.change hu
  obtain ⟨hψ,heq⟩ := ClassOn.single_symbol hq hs he hd
    (fun _ hσ _ hτ => ClassOn.adjust_zero hq hs he hc e hσ hτ)
  have hw := Away.eq_on heq (hv.change hu)
  have hr := hn _ hψ hw
  exact restore_split hu (SplitOn.replace (fun σ hσ τ hτ => (heq σ hσ τ hτ).symm) hr)

#print axioms ClassOn.adjust_zero
#print axioms ClassOn.single_symbol
#print axioms from_quadratic
end DotsCurve.Tower.Binary
end

/-! A bit detecting a proper layer in a finite 2-group image.
The image need not be abelian, and need not be the whole target.
Characters are extended as locally constant functions, never as
homomorphisms outside the subgroup on which they were built. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace DotsCurve.Tower.Binary
open AstraSelmer Filter
open scoped Classical Topology

theorem sign_index {Q:Type} [Group Q] (B:Subgroup Q) (he:B.index=2) :
    ∃f:Q→Scalar,(∃x,f x=1) ∧ ∀x y,f (x*y)=f x+f y:=by
  obtain ⟨a,ha,hw⟩:=Subgroup.index_eq_two_iff_exists_notMem_and.mp he
  refine ⟨fun x=>if x∈B then 0 else 1,⟨a,ite_eq_right ha⟩,?_⟩
  intro x y
  dsimp only
  by_cases hx:x∈B
  · rw [ite_eq_left hx,zero_add,B.mul_mem_cancel_left hx]
  rw [ite_eq_right hx]
  by_cases hy:y∈B
  · rw [ite_eq_left hy,add_zero,B.mul_mem_cancel_right hy,ite_eq_right hx]
  have hxy:x*y∈B:=by
    have h1:=(hw x).resolve_right hx
    have h2:=(hw y⁻¹).resolve_right (mt B.inv_mem_iff.mp hy)
    simpa only [mul_inv_rev,inv_inv,←mul_assoc,mul_inv_cancel_right] using
      B.mul_mem h1 (B.inv_mem h2)
  rw [ite_eq_left hxy,ite_eq_right hy]
  rfl

theorem finite_bit {Q:Type} [Group Q] [Finite Q]
    (hp:∃k:ℕ,Nat.card Q=2^k) (hn:∃x:Q,x≠1) :
    ∃f:Q→Scalar,(∃x,f x=1) ∧ ∀x y,f (x*y)=f x+f y:=by
  obtain ⟨n,h⟩:=hp
  cases n with
  | zero =>
    have : Subsingleton Q:=(Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨x,hx⟩:=hn
    exact (hx (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨B,hB⟩:=Sylow.exists_subgroup_card_pow_prime (G:=Q) 2
      (n:=n) (by rw [h,pow_succ];exact dvd_mul_right _ _)
    apply sign_index B
    exact Nat.eq_of_mul_eq_mul_left (show 0<Nat.card B from Nat.card_pos)
      (by rw [B.card_mul_index,h,hB,pow_succ])

theorem extend_loc {X V:Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] {H:Subgroup X} (ho:IsOpen (H:Set X))
    {f:H→V} (hl:Loc f) (z:V) :
    Loc (fun x:X=>if hx:x∈H then f ⟨x,hx⟩ else z):=by
  intro x
  by_cases hx:x∈H
  · have he:=hl ⟨x,hx⟩
    rw [nhds_subtype_eq_comap,Filter.eventually_comap] at he
    filter_upwards [ho.mem_nhds hx,he] with y hy h
    change y∈H at hy
    rw [dite_eq_left hx,dite_eq_left hy]
    exact h ⟨y,hy⟩ rfl
  filter_upwards [(H.isClosed_of_isOpen ho).isOpen_compl.mem_nhds hx] with y hy
  change y∉H at hy
  rw [dite_eq_right hx,dite_eq_right hy]

variable {k:Type} [Field k] [CharZero k]
    {H:Subgroup (Γ k)} {Q:Type} [Group Q] [Finite Q]

theorem bit_of_image (ho:IsOpen (H:Set (Γ k))) (β:H→*Q) (hl:Loc β)
    (hp:∃n:ℕ,Nat.card Q=2^n) (hn:∃x:H,β x≠1) :
    ∃q:Γ k→Scalar,CharOn H q ∧ (∃s∈H,q s=1) ∧
      ∀x y:H,β x=β y→q x.val=q y.val:=by
  obtain ⟨n,hn'⟩:=hp
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card β.range∣2^n from by rw [←hn'];exact β.range.card_subgroup_dvd_card)
  obtain ⟨x,hx⟩:=hn
  obtain ⟨f,⟨y,hy⟩,hm⟩:=finite_bit (Q:=β.range) ⟨j,hj⟩
    ⟨β.rangeRestrict x,fun e=>hx (congrArg Subtype.val e)⟩
  let q:Γ k→Scalar:=fun σ=>if hσ:σ∈H then f (β.rangeRestrict ⟨σ,hσ⟩) else 0
  have eq (x:H):q x.val=f (β.rangeRestrict x):=dite_eq_left x.property
  have hl':Loc (fun x=>f (β.rangeRestrict x)):=by
    intro a
    exact (hl a).mono fun b hb=>congrArg f (Subtype.ext hb)
  refine ⟨q,⟨extend_loc ho hl' 0,?_⟩,?_,?_⟩
  · intro σ hσ τ hτ
    let x:H:=⟨σ,hσ⟩
    let y:H:=⟨τ,hτ⟩
    change q (x*y).val=q x.val+q y.val
    rw [eq,eq,eq,map_mul,hm]
  · obtain ⟨z,rfl⟩:=β.rangeRestrict_surjective y
    exact ⟨z.val,z.property,(eq z).trans hy⟩
  intro x y e
  rw [eq,eq]
  exact congrArg f (Subtype.ext e)

theorem reduce_image {X Y:Type} [Group X] [Group Y]
    (α:X→*Q) (β:Y→*Q) (h:α.range≤β.range) {s:Y}
    (hs:∀x:X,α x≠β s) : Nat.card α.range<Nat.card β.range :=
  Set.ncard_lt_ncard (s:=(α.range:Set Q)) (t:=(β.range:Set Q))
    ⟨h,fun he=>by
      obtain ⟨x,hx⟩:=he (show β s∈β.range from ⟨s,rfl⟩)
      exact hs x hx⟩

theorem no_gain {X Y:Type} [Group X] [Group Y]
    (α:X→*Q) (β:Y→*Q) (h:α.range≤β.range) : Nat.card α.range≤Nat.card β.range :=
  Set.ncard_le_ncard (s:=(α.range:Set Q)) (t:=(β.range:Set Q)) h

theorem digit_of_open {X:Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (U:Subgroup X) [U.Normal] (ho:IsOpen (U:Set X)) : Loc (QuotientGroup.mk' U):=by
  intro x
  have hs:Continuous (fun y:X=>x⁻¹*y):=by fun_prop
  have ht:x⁻¹*x∈U:=by rw [inv_mul_cancel];exact U.one_mem
  filter_upwards [(hs.continuousAt (x:=x)).eventually (ho.mem_nhds ht)] with y hy
  exact (QuotientGroup.eq.mpr hy).symm

#print axioms finite_bit
#print axioms bit_of_image
#print axioms reduce_image
#print axioms digit_of_open
end DotsCurve.Tower.Binary
