import ReciprocalSums.DescentCohomology.CTTame

/-!
# Exact local cost for longer anticyclotomic tests

Let P be any of the actual unipotent local systems over Q₂ with
nontrivial linear digit. Cocycles truncated after degree r have at
most 2^(2r+3) possible restrictions, including their coboundaries.
Indeed the first digit, whenever a second is present, lies in the
orthogonal plane of the linear character. Removing a representative
and dividing by X opens the very same problem one order lower.
No local quotient by coboundaries is taken.
-/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Quartet
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter PowerSeries
open ReciprocalSums.DescentCohomology.First
open scoped Classical Topology

variable {K : Type} [Field K] {P : Γ K → PS} {r : ℕ}

def chunks (P : Γ K → PS) (r : ℕ) : AddSubgroup (Γ K → PS) where
  carrier := {x | CocTo r P x ∧ ∀ σ i, r < i → coeff i (x σ)=0}
  zero_mem' := by
    refine ⟨fun i _ => ⟨fun _ => Eventually.of_forall fun _ => rfl,?_⟩,?_⟩ <;> simp
  add_mem' := by
    intro x y hx hy
    refine ⟨fun i hi => ⟨?_,?_⟩,fun σ j hj => ?_⟩
    · intro σ
      filter_upwards [(hx.1 i hi).1 σ,(hy.1 i hi).1 σ] with τ e f
      simp only [Pi.add_apply,map_add,e,f]
    · intro σ τ
      simp only [Pi.add_apply,map_add,mul_add,(hx.1 i hi).2 σ τ,(hy.1 i hi).2 σ τ]
      abel
    simp only [Pi.add_apply,map_add,hx.2 _ _ hj,hy.2 _ _ hj,add_zero]
  neg_mem' := by
    intro x hx
    refine ⟨fun i hi => ⟨?_,?_⟩,fun σ j hj => ?_⟩
    · intro σ
      filter_upwards [(hx.1 i hi).1 σ] with τ e
      simp only [Pi.neg_apply,map_neg,e]
    · intro σ τ
      rw [Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,mul_neg,←neg_add,map_neg,map_neg,(hx.1 i hi).2]
    simp only [Pi.neg_apply,map_neg,hx.2 _ _ hj,neg_zero]

abbrev Chunk (P : Γ K → PS) (r : ℕ) := ↥(chunks P r)

def loc (P : Γ K → PS) (r : ℕ) (F : K →+* ℚ_[2]) :
    Chunk P r →+ Chunk (fun σ => P (resGal F σ)) r where
  toFun x := ⟨fun σ => x.val (resGal F σ),
    fun i hi => ⟨(x.property.1 i hi).1.pre (resGal F).continuous,fun σ τ => by
      dsimp only
      rw [map_mul]
      exact (x.property.1 i hi).2 _ _⟩,fun σ j h => x.property.2 _ _ h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem peel (x : Chunk P (r+1)) (h : ∀ σ, coeff 0 (x.val σ)=0) :
    ∃ y : Chunk P r, ∀ σ, x.val σ=X*y.val σ := by
  have hc (σ) : (X:PS)^1 ∣ x.val σ := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [show j=0 from by omega,h]
  choose y hy using hc
  have hyd (σ) (j : ℕ) : coeff (j+1) (x.val σ)=coeff j (y σ) := by
    rw [hy,coeff_X_pow_mul]
  refine ⟨⟨y,fun i hi => ⟨?_,?_⟩,fun σ j hj => ?_⟩,fun σ => by rw [hy,pow_one]⟩
  · intro σ
    filter_upwards [(x.property.1 (i+1) (by omega)).1 σ] with τ e
    exact (hyd τ i).symm.trans (e.trans (hyd σ i))
  · intro σ τ
    have hxy := (x.property.1 (i+1) (by omega)).2 σ τ
    rwa [hyd,hy σ,hy τ,mul_left_comm (P σ),←mul_add,coeff_X_pow_mul] at hxy
  exact (hyd σ j).symm.trans (x.property.2 _ _ (by omega))

local notation "Q" => ℚ_[2]
namespace Local
variable {P : Γ Q → PS} {n : ℕ}
    {z : Classes Q}

def tag (h : ActTo n P) (x : Chunk P r) : Classes Q :=
  (bits_class (coc_constant h x.prop.1)).choose

theorem value (h : ActTo n P) (x : Chunk P r) (σ : Γ Q) :
    coeff 0 (x.val σ)=ReciprocalSums.TameSymbols.bits (squareEquiv Q (tag h x)) σ :=
  (bits_class (coc_constant h x.prop.1)).choose_spec σ

theorem leading (h : ActTo n P)
    (hz : ∀ σ, coeff 1 (P σ)=ReciprocalSums.TameSymbols.bits (squareEquiv Q z) σ)
    (x : Chunk P (r+1)) : Two.pair (bitMap z) (bitMap (tag h x))=0 :=
  Two.valid (coc_cup h x.prop.1 (by omega) hz (value h x))

theorem initial (h : ActTo n P) : Finite (Chunk P 0) ∧ Nat.card (Chunk P 0)≤8 := by
  let f : Chunk P 0 → Slots := fun x => bitMap (tag h x)
  have hi : Function.Injective f := by
    intro x y e
    have ht : tag h x=tag h y := bitMap_injective e
    apply Subtype.ext
    funext σ
    ext i
    rcases i with _|i
    · rw [value h x,value h y,ht]
    rw [x.prop.2 _ _ (Nat.succ_pos _),y.prop.2 _ _ (Nat.succ_pos _)]
  exact ⟨Finite.of_injective f hi,(Nat.card_le_card_of_injective f hi).trans
    (le_of_eq slots_card)⟩

theorem step (h : ActTo n P)
    (hz : ∀ σ, coeff 1 (P σ)=ReciprocalSums.TameSymbols.bits (squareEquiv Q z) σ)
    (r : ℕ) :
    ∃ f : Chunk P (r+1) → Two.Plane (bitMap z) × Chunk P r, Function.Injective f := by
  let b := fun x : Chunk P (r+1) =>
    Function.invFun (fun u : Chunk P (r+1) => tag h u) (tag h x)
  have hb (x) : tag h (b x)=tag h x := Function.invFun_eq ⟨x,rfl⟩
  have hm (x : Chunk P (r+1)) (σ : Γ Q) : coeff 0 ((x-b x).val σ)=0 := by
    change coeff 0 (x.val σ-(b x).val σ)=0
    rw [map_sub,value h x,value h (b x),hb,sub_self]
  choose w hw using fun x => peel (x-b x) (hm x)
  refine ⟨fun x => (⟨bitMap (tag h x),leading h hz x⟩,w x),?_⟩
  intro x y e
  have ht : tag h x=tag h y := bitMap_injective (congrArg (fun p => p.1.val) e)
  have he : b x=b y :=
    congrArg (Function.invFun (fun u : Chunk P (r+1) => tag h u)) ht
  have hx : w x=w y := congrArg Prod.snd e
  have hr : x-b x=y-b y := by
    apply Subtype.ext
    funext σ
    rw [hw x,hw y,hx]
  rw [he] at hr
  simpa only [sub_add_cancel] using congrArg (fun u => u+b y) hr

theorem bound (h : ActTo n P)
    (hc : CharOn ⊤ (fun σ => coeff 1 (P σ))) (hn : ∃ σ, coeff 1 (P σ)≠0)
    (r : ℕ) : Finite (Chunk P r) ∧ Nat.card (Chunk P r) ≤ 8*4^r := by
  obtain ⟨z,hz⟩ := bits_class hc
  have hv : bitMap z≠1 := by
    intro e
    have he : z=1 := bitMap_injective (e.trans bitMap.map_one.symm)
    obtain ⟨σ,hσ⟩ := hn
    exact hσ ((hz σ).trans ((bits_trivial z).mpr he σ))
  induction r with
  | zero => simpa only [pow_zero,mul_one] using initial h
  | succ r ih =>
    obtain ⟨hf,hh⟩ := ih
    obtain ⟨f,hi⟩ := step h hz r
    refine ⟨Finite.of_injective f hi,(Nat.card_le_card_of_injective f hi).trans ?_⟩
    rw [Nat.card_prod,pow_succ]
    exact (Nat.mul_le_mul (Two.plane_le _ hv) hh).trans (le_of_eq (by ring))

end Local

open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic} {F : K →+* ℚ_[2]}
    {S : Finset ℕ} {n N : ℕ}

theorem actual (hρ : Continuous ρ) (hu : Function.Bijective ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hz : Separated ρ F)
    (hn : 2≤n) :
    let L := Chunk (fun σ => series (dir ρ θ n) (resGal F σ)) 3
    Finite L ∧ Nat.card L ≤ 512 := by
  have ha := action_to (show Continuous (dir ρ θ n) from
    (shave_cont n).comp (hθ.1.comp hρ)) (show 3<2^n from Nat.lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) hn))
  have hb := first_bit hρ hθ
  obtain ⟨σ,hσ⟩ := first_nonzero hu hθ
  let P := fun σ => series (dir ρ θ n) (resGal F σ)
  have hact : ActTo 3 P := by
    refine ⟨fun σ => ha.1 _,fun j hj => ⟨(ha.2 j hj).1.pre (resGal F).continuous,?_⟩⟩
    intro g t
    unfold P
    rw [map_mul]
    exact (ha.2 j hj).2 _ _
  have he : (fun σ => coeff 1 (P σ))=(fun σ => bit ρ θ (resGal F σ)) :=
    funext fun σ => shave_bit (by omega : 0<n) _
  refine Local.bound hact ?_ ?_ 3
  · rw [he]
    exact loc_bits hb _
  obtain ⟨g,hg⟩ := First.local_nonzero hz hb hσ (first_unram hθ)
  exact ⟨g,ne_of_eq_of_ne (congrFun he g) hg⟩

/-- An injection family of unramified *cocycles* pays this bound only
once when imposing the strict zero restriction at the chosen dyadic place. -/
theorem fibers {Z : Type} [Nonempty Z]
    (hρ : Continuous ρ) (hu : Function.Bijective ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hz : Separated ρ F)
    (hn : 2≤n)
    (x : Z → Chunk (series (dir ρ θ n)) 3) (hi : Function.Injective x)
    (hx : ∀ z, ∀ σ∈away ρ N, (x z).val σ=0)
    [Finite (Scalar 3 (series (dir ρ θ n)) ρ N F)] :
    Nat.card Z ≤ Nat.card (Scalar 3 (series (dir ρ θ n)) ρ N F)*512 := by
  let P := series (dir ρ θ n)
  let f := fun z => loc P 3 F (x z)
  let b := fun z => Function.invFun f (f z)
  have hb (z : Z) : loc P 3 F (x (b z))=loc P 3 F (x z) :=
    Function.invFun_eq (f:=f) (b:=f z) ⟨z,rfl⟩
  let a (z : Z) : Scalar 3 P ρ N F := ⟨(x z-x (b z)).val,(x z-x (b z)).prop.1,
    fun σ h => by
      change (x z).val σ-(x (b z)).val σ=0
      rw [hx _ _ h,hx _ _ h,sub_self],
    fun σ => by
      have he : loc P 3 F (x z-x (b z))=0 := by rw [map_sub,hb,sub_self]
      exact congrArg (fun t => t.val σ) he,(x z-x (b z)).prop.2⟩
  have hin : Function.Injective (fun z => (a z,f z)) := by
    intro z w h
    have he : b z=b w := congrArg (Function.invFun f) (congrArg Prod.snd h)
    have hd : x z-x (b z)=x w-x (b w) :=
      Subtype.ext (congrArg (fun p => p.1.val) h)
    rw [he] at hd
    apply hi
    simpa only [sub_add_cancel] using congrArg (fun t => t+x (b w)) hd
  obtain ⟨hfin,hle⟩ := actual hρ hu hθ hz hn
  have ha := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_prod] at ha
  exact ha.trans (Nat.mul_le_mul_left _ hle)

end ReciprocalSums.DescentCohomology.Quartet
end
