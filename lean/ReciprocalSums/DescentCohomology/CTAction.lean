import ReciprocalSums.DescentCohomology.CTClock

/-!
# Genuine Galois action at each simultaneous integral precision

The slot consists of geometric points of the actual curve, not a
surrogate split representation. Its coefficients are killed by 2^a.
The upper cutoffs b and n apply to the t- and u-degrees respectively.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace
open scoped Classical

variable {K : Type} [Field K] {m D : K} {a b n h : ℕ}

def support (m D : K) (a b n : ℕ) : AddSubgroup (Board m D) where
  carrier := {x | (∀ i j, (2:ℕ)^a • x i j=0) ∧ (∀ i j, b < i ∨ n < j → x i j=0)}
  zero_mem' := ⟨fun _ _ => smul_zero _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨h,g⟩ ⟨h',g'⟩
    constructor
    · intro i j
      rw [Pi.add_apply,Pi.add_apply,smul_add,h,h',zero_add]
    intro i j e
    rw [Pi.add_apply,Pi.add_apply,g _ _ e,g' _ _ e,zero_add]
  neg_mem' := by
    rintro x ⟨h,g⟩
    constructor
    · intro i j
      rw [Pi.neg_apply,Pi.neg_apply,smul_neg,h,neg_zero]
    intro i j e
    rw [Pi.neg_apply,Pi.neg_apply,g _ _ e,neg_zero]

abbrev Slot (m D : K) (a b n : ℕ) := ↥(support m D a b n)
abbrev EndSlot (m D : K) (a b n : ℕ) := Module.End ℤ (Slot m D a b n)

def view (i j : ℕ) : Slot m D a b n →+ Geom m D where
  toFun x := x.val i j
  map_zero' := rfl
  map_add' _ _ := rfl

def σact (σ : Γ K) : EndSlot m D a b n :=
  AddMonoidHom.toIntLinearMap {
    toFun x := ⟨fun i j => act m D σ (x.val i j),by
      let f : Geom m D →+ Geom m D := {
        toFun := act m D σ
        map_zero' := act_zero _
        map_add' := act_add _ }
      constructor
      · intro i j
        change (2:ℕ)^a • f (x.val i j)=0
        rw [←map_nsmul,x.property.1,map_zero]
      intro i j e
      exact (congrArg (act m D σ) (x.property.2 _ _ e)).trans (act_zero σ)⟩
    map_zero' := rfl
    map_add' x y := Subtype.ext (funext fun _ => funext fun _ => act_add _ _ _) }

def shift (i j : ℕ) : EndSlot m D a b n :=
  AddMonoidHom.toIntLinearMap {
    toFun x := ⟨fun r k => x.val (r+i) (k+j),
      fun _ _ => x.property.1 _ _,fun _ _ e => x.property.2 _ _ (by omega)⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

def S : EndSlot m D a b n := shift 1 0
def W : EndSlot m D a b n := shift 0 1

theorem S_eval (x : Slot m D a b n) (r i j : ℕ) :
    view i j ((S^r) x)=view (i+r) j x := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change view (i+1) j ((S^r) x)=_
    rw [ih,show i+1+r=i+(r+1) by omega]

theorem W_eval (x : Slot m D a b n) (r i j : ℕ) :
    view i j ((W^r) x)=view i (j+r) x := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change view i (j+1) ((W^r) x)=_
    rw [ih,show j+1+r=j+(r+1) by omega]

theorem S_nil (x : Slot m D a b n) : (S^(b+1)) x=0 := by
  apply Subtype.ext
  funext i j
  exact (S_eval x _ _ _).trans (x.property.2 _ _ (Or.inl (by omega)))

theorem W_nil (x : Slot m D a b n) : (W^(n+1)) x=0 := by
  apply Subtype.ext
  funext i j
  exact (W_eval x _ _ _).trans (x.property.2 _ _ (Or.inr (by omega)))

theorem slot_kill (x : Slot m D a b n) : (2:ℕ)^a • x=0 :=
  Subtype.ext (funext fun i => funext fun j => x.property.1 i j)

def project (ξ : Γ K →* Digit h) (σ : Γ K) := (ξ σ).toAdd.val

theorem project_mul (ξ : Γ K →* Digit h) (σ τ : Γ K) :
    project ξ (σ*τ) ≡ project ξ σ + project ξ τ [MOD 2^h] := by
  rw [←ZMod.natCast_eq_natCast_iff]
  simp only [project,Nat.cast_add,ZMod.natCast_zmod_val,map_mul]
  rfl

theorem spin (ξ : Γ K →* Digit h) (Y : EndSlot m D a b n) {c : ℕ}
    (hn : ∀ x : Slot m D a b n, (Y^c) x=0) (hh : a+c ≤ h) (σ τ : Γ K) :
    (1+Y)^(project ξ (σ*τ))=(1+Y)^(project ξ σ)*(1+Y)^(project ξ τ) := by
  rw [←pow_add]
  apply LinearMap.ext
  exact fun x => clock_mod Y x hh (slot_kill x) (hn x) (project_mul ξ σ τ)

def orbit (ξ ζ : Γ K →* Digit h) (hh : a+(b+1)≤h) (hn : a+(n+1)≤h) :
    Γ K →* EndSlot m D a b n where
  toFun σ := (1+S)^project ξ σ * ((1+W)^project ζ σ * σact σ)
  map_one' := by
    have q (ξ : Γ K →* Digit h) : project ξ 1=0 := by
      rw [project,map_one];exact ZMod.val_zero
    rw [q,q,pow_zero,pow_zero,one_mul,one_mul]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext i j
    exact act_one (x.val i j)
  map_mul' σ τ := by
    have hs : Commute (σact σ : EndSlot m D a b n) S := rfl
    have hw : Commute (σact σ : EndSlot m D a b n) W := rfl
    have hsw : Commute (W : EndSlot m D a b n) S := rfl
    have cs := ((Commute.one_right _).add_right hs).pow_right (project ξ τ)
    have cw := ((Commute.one_right _).add_right hw).pow_right (project ζ τ)
    have csw := (((Commute.one_left _).add_left
      ((Commute.one_right _).add_right hsw)).pow_left (project ζ σ)).pow_right (project ξ τ)
    have ha : (σact (σ*τ) : EndSlot m D a b n)=σact σ*σact τ := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext i j
      exact act_mul σ τ (x.val i j)
    rw [spin ξ _ S_nil hh,spin ζ _ W_nil hn,ha]
    simp only [mul_assoc]
    rw [cs.left_comm,cw.left_comm,csw.left_comm]

theorem orbit_apply (ξ ζ : Γ K →* Digit h) (hh : a+(b+1)≤h) (hn : a+(n+1)≤h)
    (σ : Γ K) (x : Slot m D a b n) :
    (orbit ξ ζ hh hn σ x).val=wave (project ξ) (project ζ) b n σ x.val := by
  funext i j
  change view i j (((1+S)^project ξ σ) (((1+W)^project ζ σ) (σact σ x)))=_
  rw [wave_apply,clip _ _ (S_nil _),map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_nsmul,S_eval,clip _ _ (W_nil _),map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_nsmul,W_eval]
  rfl

end ReciprocalSums.DescentCohomology.Artin
