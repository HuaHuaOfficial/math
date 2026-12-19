import ReciprocalSums.TameSymbols.Five

/-!
# A true dyadic local bound for the first two anti-cyclotomic coefficients

Coordinates are (a,b) with action (a,b) ↦ (a,b+θ(σ)a).
We keep the actual continuous cocycles, not their classes. A nonzero θ
excludes half of the three-bit diagonal coordinate by the Hilbert symbol;
within that coordinate two possible b's differ by a plain quadratic
character. Thus the whole dyadic target costs five bits, not six.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Two
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter
open scoped Classical Topology

abbrev Fib (K : Type) [Field K] := (Γ K → ZMod 2) × (Γ K → ZMod 2)
variable {K : Type} [Field K]

def cells (θ : Γ K → ZMod 2) : AddSubgroup (Fib K) where
  carrier := {x | CharOn ⊤ x.1 ∧ Loc x.2 ∧
    ∀ σ τ, θ σ*x.1 τ=x.2 σ+x.2 τ-x.2 (σ*τ)}
  zero_mem' := by
    refine ⟨⟨fun _ => Eventually.of_forall fun _ => rfl,fun _ _ _ _ => ?_⟩,
      fun _ => Eventually.of_forall fun _ => rfl,fun _ _ => ?_⟩ <;> simp
  add_mem' := by
    intro x y hx hy
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro σ
      filter_upwards [hx.1.1 σ,hy.1.1 σ] with τ hx' hy'
      simp only [Prod.fst_add,Pi.add_apply,hx',hy']
    · intro σ hσ τ hτ
      simp only [Prod.fst_add,Pi.add_apply,hx.1.2 σ hσ τ hτ,hy.1.2 σ hσ τ hτ]
      abel
    · intro σ
      filter_upwards [hx.2.1 σ,hy.2.1 σ] with τ hx' hy'
      simp only [Prod.snd_add,Pi.add_apply,hx',hy']
    intro σ τ
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,hx.2.2 σ τ,hy.2.2 σ τ]
    abel
  neg_mem' := by
    intro x hx
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro σ
      filter_upwards [hx.1.1 σ] with τ hx'
      simp only [Prod.fst_neg,Pi.neg_apply,hx']
    · intro σ hσ τ hτ
      simp only [Prod.fst_neg,Pi.neg_apply,hx.1.2 σ hσ τ hτ]
      abel
    · intro σ
      filter_upwards [hx.2.1 σ] with τ hx'
      simp only [Prod.snd_neg,Pi.neg_apply,hx']
    intro σ τ
    simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,mul_neg,hx.2.2 σ τ]
    abel

abbrev Cell (θ : Γ K → ZMod 2) := ↥(cells θ)

def localize (θ : Γ K → ZMod 2) (F : K →+* ℚ_[2]) :
    Cell θ →+ Cell (fun σ => θ (resGal F σ)) where
  toFun x := ⟨(fun σ => x.val.1 (resGal F σ),fun σ => x.val.2 (resGal F σ)),
    ⟨x.property.1.1.pre (resGal F).continuous,fun σ _ τ _ => by
      dsimp only
      rw [map_mul]
      exact x.property.1.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩,
    x.property.2.1.pre (resGal F).continuous,fun σ τ => by
      dsimp only
      rw [map_mul]
      exact x.property.2.2 _ _⟩
  map_add' _ _ := rfl
  map_zero' := rfl

def pair (v w : Slots) : ZMod 2 :=
  v.toAdd.2.1 * w.toAdd.2.1 + v.toAdd.1 * w.toAdd.2.2 + w.toAdd.1 * v.toAdd.2.2

abbrev Plane (v : Slots) := {w : Slots // pair v w=0}

theorem plane_le (v : Slots) (hv : v≠1) : Nat.card (Plane v)≤4 := by
  obtain ⟨j,hj⟩ := (by decide : ∀ z : Slots, z≠1 → ∃ j, pair z j=1) v hv
  let a (p : Plane v × Bool) := if p.2 then j*p.1.val else p.1.val
  have hp (p : Plane v) : pair v (j*p.val)=1 := by
    rw [show pair v (j*p.val)=pair v j+pair v p.val by
      simp only [pair,toAdd_mul,Prod.fst_add,Prod.snd_add]
      ring,hj,p.property,add_zero]
  have hi : Function.Injective a := by
    rintro ⟨p,b⟩ ⟨q,c⟩ h
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext h) rfl
    · have ht : p.val=j*q.val := h
      exact (zero_ne_one (p.property.symm.trans ((congrArg (pair v) ht).trans (hp q)))).elim
    · have ht : j*p.val=q.val := h
      exact (one_ne_zero ((hp p).symm.trans ((congrArg (pair v) ht).trans q.property))).elim
    exact Prod.ext (Subtype.ext (mul_left_cancel (show j*p.val=j*q.val from h))) rfl
  have hn := Nat.card_le_card_of_injective a hi
  rw [Nat.card_prod,slots_card,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card];decide] at hn
  omega

local notation "Q" => ℚ_[2]

theorem valid {z w : Classes Q}
    (h : CupZero (squareEquiv Q z) (squareEquiv Q w)) : pair (bitMap z) (bitMap w)=0 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Squares Q) z
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Squares Q) w
  have hn : ReciprocalSums.HilbertSymbols.H (x:Q) (y:Q)≠1 := by
    intro he
    exact cup_obstruction (cuts_character x) (cuts_character y) (RingHom.id Q) he h
  rw [ReciprocalSums.HilbertSymbols.H_two] at hn
  exact (by decide : ∀ b : ZMod 2, b≠1 → b=0) _ hn

variable {θ : Γ Q → ZMod 2}

def low (x : Cell θ) : Classes Q := (bits_class x.property.1).choose

theorem read_low (x : Cell θ) (σ : Γ Q) :
    x.val.1 σ=ReciprocalSums.TameSymbols.bits (squareEquiv Q (low x)) σ :=
  (bits_class x.property.1).choose_spec σ

theorem plane_mem {z : Classes Q}
    (hz : ∀ σ, θ σ=ReciprocalSums.TameSymbols.bits (squareEquiv Q z) σ)
    (x : Cell θ) : pair (bitMap z) (bitMap (low x))=0 := by
  apply valid
  refine ⟨x.val.2,x.property.2.1,fun σ _ τ _ => ?_⟩
  dsimp only
  rw [←hz,←read_low]
  exact x.property.2.2 σ τ

def base (x : Cell θ) := Function.invFun (low (θ:=θ)) (low x)

theorem correction (x : Cell θ) :
    CharOn ⊤ (fun σ => x.val.2 σ - (base x).val.2 σ) := by
  have he : low (base x)=low x := Function.invFun_eq ⟨x,rfl⟩
  constructor
  · intro σ
    filter_upwards [x.property.2.1 σ,(base x).property.2.1 σ] with τ hx hy
    rw [hx,hy]
  intro σ _ τ _
  have h := (base x).property.2.2 σ τ
  rw [read_low,he,←read_low,x.property.2.2] at h
  linear_combination -h

def high (x : Cell θ) : Classes Q := (bits_class (correction x)).choose

theorem read_high (x : Cell θ) (σ : Γ Q) :
    x.val.2 σ - (base x).val.2 σ=ReciprocalSums.TameSymbols.bits (squareEquiv Q (high x)) σ :=
  (bits_class (correction x)).choose_spec σ

def encoding {z : Classes Q}
    (hz : ∀ σ, θ σ=ReciprocalSums.TameSymbols.bits (squareEquiv Q z) σ) (x : Cell θ) :
    Plane (bitMap z) × Slots := (⟨bitMap (low x),plane_mem hz x⟩,bitMap (high x))

theorem encode_inj {z : Classes Q}
    (hz : ∀ σ, θ σ=ReciprocalSums.TameSymbols.bits (squareEquiv Q z) σ) : Function.Injective (encoding hz) := by
  intro x y h
  have e : low x=low y := bitMap_injective (congrArg (fun p => p.1.val) h)
  have f : high x=high y := bitMap_injective (congrArg Prod.snd h)
  apply Subtype.ext
  apply Prod.ext
  · funext σ
    rw [read_low,read_low,e]
  funext σ
  have hb : base x=base y := congrArg (Function.invFun (low (θ:=θ))) e
  have hc := read_high x σ
  rw [f,hb,←read_high] at hc
  simpa only [sub_add_cancel] using congrArg (fun b => b+(base y).val.2 σ) hc

theorem five {θ : Γ Q → ZMod 2} (hθ : CharOn ⊤ θ) (hne : ∃ σ, θ σ≠0) :
    Finite (Cell θ) ∧ Nat.card (Cell θ) ≤ 32 := by
  obtain ⟨z,hz⟩ := bits_class hθ
  have hv : bitMap z≠1 := by
    intro h
    have he : z=1 := bitMap_injective (h.trans bitMap.map_one.symm)
    obtain ⟨σ,hσ⟩ := hne
    exact hσ ((hz σ).trans ((bits_trivial z).mpr he σ))
  have hi := encode_inj hz
  have hn := Nat.card_le_card_of_injective (encoding hz) hi
  rw [Nat.card_prod,slots_card] at hn
  have := plane_le _ hv
  exact ⟨Finite.of_injective _ hi,by omega⟩

end ReciprocalSums.DescentCohomology.Two

/-! A quadratic two-coordinate induction with the strict trivialization retained. -/
namespace ReciprocalSums.DescentCohomology.Two
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K : Type} [Field K] {θ : Γ K → ZMod 2}
variable {s : Γ K}

def sec (s : Γ K) (i : ZMod 2) := if i=0 then (1:Γ K) else s

theorem sec_read (i : ZMod 2) (hθ : CharOn ⊤ θ) (hs : θ s=1) :
    θ (sec s i)=i := by
  rcases bit_dichotomy i with rfl | rfl <;> simp [sec,hθ.one,hs]

def word (θ : Γ K → ZMod 2) (s : Γ K) (i : ZMod 2) (σ : Γ K) :=
  (sec s i)⁻¹*σ*sec s (i-θ σ)

theorem inside (i : ZMod 2) (σ : Γ K) (hθ : CharOn ⊤ θ) (hs : θ s=1) :
    word θ s i σ∈cutOver hθ := by
  refine ⟨Subgroup.mem_top _,?_⟩
  have h (a b : Γ K) := hθ.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _)
  rw [word,h,h,hθ.inv (Subgroup.mem_top _),sec_read _ hθ hs,sec_read _ hθ hs]
  abel

set_option maxHeartbeats 900000 in
theorem induce (hθ : CharOn ⊤ θ) (hs : θ s=1)
    {q : Γ K → ZMod 2} (hq : CharOn (cutOver hθ) q) :
    ∃ x : Cell θ, ∀ σ, θ σ=0 → x.val.2 σ=q σ := by
  let r := fun i σ => q (word θ s i σ)
  have hr (i : ZMod 2) : Loc (r i) := by
    intro σ
    have hc : Continuous (fun τ : Γ K => (sec s i)⁻¹*τ*sec s (i-θ σ)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    filter_upwards [hθ.1 σ,hq.1.pre hc σ] with τ hτ h
    change q (word θ s i τ)=q (word θ s i σ)
    rw [word,hτ]
    exact h
  have law (i : ZMod 2) (σ τ : Γ K) :
      r i (σ*τ)=r i σ + r (i-θ σ) τ := by
    unfold r
    rw [←hq.2 _ (inside i σ hθ hs) _ (inside _ τ hθ hs)]
    congr 1
    unfold word
    rw [hθ.2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),sub_add_eq_sub_sub]
    group
  have h1 : -(1:ZMod 2)=1 := by decide
  refine ⟨⟨(fun σ => r 0 σ + r 1 σ,r 0),⟨?_,?_⟩,hr 0,?_⟩,?_⟩
  · intro σ
    filter_upwards [hr 0 σ,hr 1 σ] with τ h h'
    exact congrArg₂ (·+·) h h'
  · intro σ _ τ _
    change r 0 (σ*τ)+r 1 (σ*τ)=r 0 σ+r 1 σ+(r 0 τ+r 1 τ)
    rw [law,law]
    rcases bit_dichotomy (θ σ) with h|h <;>
      simp only [h,sub_zero,sub_self,zero_sub,h1] <;> abel
  · intro σ τ
    change θ σ * (r 0 τ+r 1 τ)=r 0 σ+r 0 τ-r 0 (σ*τ)
    rw [law]
    rcases bit_dichotomy (θ σ) with h|h
    · rw [h,zero_mul,sub_zero,sub_self]
    rw [h,one_mul,zero_sub,h1,sub_add_eq_sub_sub,add_sub_cancel_left,sub_eq_add_neg,
        show -r 1 τ=r 1 τ from (by decide : ∀ b : ZMod 2, -b=b) _]
  intro σ hσ
  change q (word θ s 0 σ)=q σ
  simp [word,sec,hσ]

def edge (hθ : CharOn ⊤ θ) (d : ZMod 2) : Cell θ :=
  ⟨(0,fun σ => d*θ σ),⟨fun _ => Eventually.of_forall fun _ => rfl,by simp⟩,
    (fun σ => by filter_upwards [hθ.1 σ] with τ ht;exact congrArg (d*·) ht),
    fun σ τ => by
      change θ σ*0=d*θ σ+d*θ τ-d*θ (σ*τ)
      rw [mul_zero,hθ.2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),mul_add,sub_self]⟩

def quiet (I : Set (Γ K)) (x : Cell θ) : Prop :=
  ∀ σ∈I, x.val.1 σ=0 ∧ x.val.2 σ=0

theorem quiet_of_restriction {I : Set (Γ K)}
    (hs : θ s=1)
    (hn : ∀ σ ∈ I, θ σ=0 ∧ s*σ*s⁻¹∈I)
    (x : Cell θ) (qx : ∀ σ ∈ I, x.val.2 σ=0) : quiet I x := by
  intro σ hσ
  obtain ⟨h0,hc⟩ := hn σ hσ
  have ha := x.property.2.2 s σ
  have hb := x.property.2.2 (s*σ*s⁻¹) s
  rw [(hn _ hc).1,zero_mul,qx _ hc,zero_add,inv_mul_cancel_right] at hb
  rw [hs,one_mul,qx _ hσ,add_zero,←hb] at ha
  exact ⟨ha,qx σ hσ⟩

theorem both {I : Set (Γ K)}
    (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hn : ∀ σ ∈ I, θ σ=0 ∧ s*σ*s⁻¹∈I)
    {q : Γ K → ZMod 2} (hq : CharOn (cutOver hθ) q) (h0 : ∀ σ ∈ I, q σ=0) :
    ∃ x : Cell θ, quiet I x ∧ ∀ σ, θ σ=0 → x.val.2 σ=q σ := by
  obtain ⟨x,hx⟩ := induce hθ hs hq
  exact ⟨x,quiet_of_restriction hs hn x
    (fun σ hσ => (hx σ (hn σ hσ).1).trans (h0 σ hσ)),hx⟩

theorem family {Z : Type} {I : Set (Γ K)}
    (hθ : CharOn ⊤ θ) (hs : θ s=1)
    (hn : ∀ σ ∈ I, θ σ=0 ∧ s*σ*s⁻¹∈I)
    (q : Z → Γ K → ZMod 2)
    (hq : ∀ z, CharOn (cutOver hθ) (q z)) (h0 : ∀ z σ, σ ∈ I → q z σ=0)
    (hi : ∀ z w, (∀ σ, θ σ=0 → q z σ=q w σ) → z=w) :
    ∃ x : Z × ZMod 2 → Cell θ, Function.Injective x ∧ ∀ p, quiet I (x p) := by
  choose y hy hz using fun z => both hθ hs hn (hq z) (h0 z)
  refine ⟨fun p => y p.1 + edge hθ p.2,?_,?_⟩
  · rintro ⟨z,a⟩ ⟨w,b⟩ h
    have hw : z=w := by
      apply hi
      intro σ hσ
      have ht := congrArg (fun x : Cell θ => x.val.2 σ) h
      change (y z).val.2 σ + a*θ σ=(y w).val.2 σ+b*θ σ at ht
      simpa only [hσ,mul_zero,add_zero,hz z σ hσ,hz w σ hσ] using ht
    subst w
    have ht : a*θ s=b*θ s :=
      congrArg (fun x : Cell θ => x.val.2 s)
        (add_left_cancel (show y z+edge hθ a=y z+edge hθ b from h))
    rw [hs,mul_one,mul_one] at ht
    exact Prod.ext rfl ht
  intro p σ hσ
  change (y p.1).val.1 σ + 0=0 ∧ (y p.1).val.2 σ+p.2*θ σ=0
  rw [(hy p.1 σ hσ).1,(hy p.1 σ hσ).2,(hn σ hσ).1,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

end ReciprocalSums.DescentCohomology.Two
