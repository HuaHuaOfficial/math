import DotsCrossGJets
import DotsCTClock
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Actual two-variable strict cocycles on geometric torsion

The entry (i,j) of a board is the coefficient of t^(b-i)u^(n-j).
Entries outside the bounds are zero. The two translations thus multiply
by t and u. The twist at a Galois element is the binomial expansion
(1+t)^s (1+u)^v on this board. No field or auxiliary group is replaced
when the precision changes.
-/
set_option autoImplicit false
noncomputable section
namespace DotsLift.CrossPrime.Triad.Artin
open AstraSelmer (Γ resGal)
open Residual
open AstraTame DotsCurve.Tower PowerSeries Filter DotsLift.CrossPrime.Triad.Wires
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

abbrev act (m D : K) := G5.CTSk.act (DotsLift.CrossPrime.Triad.stable m D)
@[simp] theorem act_zero (σ : Γ K) : act m D σ 0=0 := rfl
theorem act_add (σ : Γ K) (P Q : Geom m D) :
    act m D σ (P+Q)=act m D σ P+act m D σ Q :=
  G5.CTSk.act_add (h:=DotsLift.CrossPrime.Triad.stable m D) σ P Q
theorem act_one (P : Geom m D) : act m D 1 P=P := by cases P <;> rfl
theorem act_mul (σ τ : Γ K) (P : Geom m D) :
    act m D (σ*τ) P=act m D σ (act m D τ P) :=
  G5.CTSk.act_mul (h:=DotsLift.CrossPrime.Triad.stable m D) σ τ P
theorem act_stabilizer (P : Geom m D) : ∀ᶠ σ : Γ K in 𝓝 1, act m D σ P=P :=
  G5.CTSk.act_stabilizer (DotsLift.CrossPrime.Triad.stable m D) P

abbrev Board (m D : K) := ℕ → ℕ → Geom m D

private theorem choice_add {A : Type} [AddCommGroup A] (b n u v:ℕ) (x y : ℕ → ℕ → A) :
    (∑ k ∈ Finset.range (b+1), u.choose k • ∑ l ∈ Finset.range (n+1), v.choose l • (x k l + y k l)) =
    (∑ k ∈ Finset.range (b+1), u.choose k • ∑ l ∈ Finset.range (n+1), v.choose l • x k l) +
    (∑ k ∈ Finset.range (b+1), u.choose k • ∑ l ∈ Finset.range (n+1), v.choose l • y k l) := by
  simp only [smul_add, Finset.sum_add_distrib]

def wave (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) : Board m D →+ Board m D where
  toFun x i j := ∑ k ∈ Finset.range (b+1), (s σ).choose k •
    ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m D σ (x (i+k) (j+l))
  map_zero' := by funext i j;simp
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,act_add]
    exact choice_add b n (s σ) (v σ) (fun k l=>act m D σ (x (i+k) (j+l)))
      (fun k l=>act m D σ (y (i+k) (j+l)))

theorem wave_apply (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) (x : Board m D) (i j : ℕ) :
    wave s v b n σ x i j=∑ k ∈ Finset.range (b+1), (s σ).choose k •
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m D σ (x (i+k) (j+l)) := rfl

def rows (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : AddSubgroup (Γ K → Board m D) where
  carrier := {x |
    (∀ (σ : Γ K) i j, (2:ℕ)^a • x σ i j=0) ∧
    (∀ (σ : Γ K) i j, b < i ∨ n < j → x σ i j=0) ∧
    (∀ i j, Loc (fun σ => x σ i j)) ∧
    (∀ σ ∈ I, x σ=0) ∧ (∀ σ, x (resGal F σ)=0) ∧
    (∀ σ τ, x (σ*τ)=x σ+wave s v b n σ (x τ))}
  zero_mem' := by
    refine ⟨?_,fun _ _ _ _ => rfl, fun _ _ _ => Eventually.of_forall (fun _ => rfl),
      fun _ _ => rfl,fun _ => rfl,?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨hx,tx,cx,ux,fx,wx⟩ ⟨hy,ty,cy,uy,fy,wy⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.add_apply,smul_add,hx,hy,add_zero]
    · simp only [Pi.add_apply,tx _ _ _ h,ty _ _ _ h,add_zero]
    · filter_upwards [cx i j σ,cy i j σ] with τ he he'
      exact congrArg₂ (·+·) he he'
    · simp only [Pi.add_apply,ux _ h,uy _ h,add_zero]
    · simp only [Pi.add_apply,fx,fy,add_zero]
    simp only [Pi.add_apply,wx,wy,map_add]
    rw [add_add_add_comm]
  neg_mem' := by
    rintro x ⟨hx,tx,cx,ux,fx,wx⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.neg_apply,smul_neg,hx,neg_zero]
    · simp only [Pi.neg_apply,tx _ _ _ h,neg_zero]
    · filter_upwards [cx i j σ] with τ he
      exact congrArg Neg.neg he
    · simp only [Pi.neg_apply,ux _ h,neg_zero]
    · simp only [Pi.neg_apply,fx,neg_zero]
    simp only [Pi.neg_apply,wx,map_neg,neg_add_rev,add_comm]

abbrev Strict (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := ↥(rows m D s v I F a b n)

variable (x : Strict m D s v I F a b n)

theorem killed : (2:ℕ)^a • x=0 := by
  apply Subtype.ext
  funext σ i j
  exact x.property.1 σ i j

def slide (r q : ℕ) : Module.End ℤ (Strict m D s v I F a b n) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := ⟨fun σ i j => x.val σ (r+i) (q+j),by
      obtain ⟨hx,tx,cx,ux,fx,wx⟩ := x.property
      refine ⟨fun _ _ _ => hx _ _ _,fun σ i j h => tx _ _ _ (by omega),
        fun _ _ => cx _ _,fun σ h => ?_,fun σ => ?_,fun σ τ => ?_⟩
      · simp only [ux σ h,Pi.zero_apply]; rfl
      · simp only [fx σ,Pi.zero_apply]; rfl
      funext i j
      simp only [wx,Pi.add_apply,wave_apply,Nat.add_assoc]⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

def T : Module.End ℤ (Strict m D s v I F a b n) := slide 1 0
def U : Module.End ℤ (Strict m D s v I F a b n) := slide 0 1

theorem t_apply (σ : Γ K) (i j : ℕ) : (T x).val σ i j=x.val σ (i+1) j := by
  change x.val σ (1+i) (0+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 i]

theorem u_apply (σ : Γ K) (i j : ℕ) : (U x).val σ i j=x.val σ i (j+1) := by
  change x.val σ (0+i) (1+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 j]

theorem commute : T (U x)=U (T x) := by
  apply Subtype.ext
  funext σ i j
  rw [t_apply,u_apply,u_apply,t_apply]

theorem t_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((T^r) x).val σ i j=x.val σ (i+r) j := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,t_apply,ih]
    rw [show i+1+r=i+(r+1) by omega]

theorem u_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((U^r) x).val σ i j=x.val σ i (j+r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,u_apply,ih]
    rw [show j+1+r=j+(r+1) by omega]

theorem t_zero : (T : Module.End ℤ (Strict m D s v I F a b n))^(b+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [t_power]
  exact y.property.2.1 σ _ j (Or.inl (by omega))

theorem u_zero : (U : Module.End ℤ (Strict m D s v I F a b n))^(n+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [u_power]
  exact y.property.2.1 σ i _ (Or.inr (by omega))

end DotsLift.CrossPrime.Triad.Artin
#print axioms DotsLift.CrossPrime.Triad.Artin.killed
#print axioms DotsLift.CrossPrime.Triad.Artin.commute
#print axioms DotsLift.CrossPrime.Triad.Artin.t_zero
#print axioms DotsLift.CrossPrime.Triad.Artin.u_zero

namespace DotsLift.CrossPrime.Triad.Artin
open AstraSelmer (Γ)
open G5.AstraOnePlace
open DotsCT.Artin (clock_mod clip)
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

end DotsLift.CrossPrime.Triad.Artin
#print axioms DotsLift.CrossPrime.Triad.Artin.spin
#print axioms DotsLift.CrossPrime.Triad.Artin.orbit
#print axioms DotsLift.CrossPrime.Triad.Artin.orbit_apply