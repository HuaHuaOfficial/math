import DotsCrossGStrict
import DotsCTInertia

/-!
# The finite strict jet space on actual residual two-torsion

An element has zero dyadic trivialization. Tails are zeroed, not counted.
A strict character probe tests the first nonvanishing coefficient:
both coordinates on the split two-torsion are invariant. No
bound on the number of maps from an infinite group to a finite set
is used.
-/
set_option autoImplicit false
noncomputable section
namespace DotsLift.CrossPrime.Triad.Wires
open AstraSelmer (Γ resGal Ω Cuts ι cuts_exists Quad)
open DotsCT.Wires (Detect)
open Residual AstraRay AstraTame DotsCurve.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {n : ℕ}

/-- The strict cocycles with dyadic trivialization already subtracted. -/
def jets (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :
    AddSubgroup (Γ K → Residual.Vector m D) where
  carrier := {c | (c,0)∈cycles m D P I F n ∧ ∀ σ i, n < i → c σ i=0}
  zero_mem' := ⟨(cycles m D P I F n).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hut⟩ ⟨hv,hvt⟩
    have h := (cycles m D P I F n).add_mem hu hv
    refine ⟨?_,fun σ i hi => ?_⟩
    · change (u+v,(0 : Residual.Vector m D)+0) ∈ cycles m D P I F n at h
      rw [add_zero] at h
      exact h
    change u σ i + v σ i=0
    rw [hut _ _ hi,hvt _ _ hi,zero_add]
  neg_mem' := by
    intro v hv
    rw [show -v=v from funext fun _ => funext fun _ => vector_self _]
    exact hv

abbrev Jet (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :=
  ↥(jets m D P I F n)

theorem mem_jets {x : Γ K → Residual.Vector m D} :
    x∈jets m D P I F n ↔ Cocycle n P x ∧
      (∀ τ∈I, ∀ l ≤ n, x τ l=0) ∧ (∀ σ, ∀ l ≤ n, x (resGal F σ) l=0) ∧
      ∀ σ i, n < i → x σ i=0 := by
  change ((Cocycle n P x ∧ _ ∧
    ∀ σ, ∀ i ≤ n, x (resGal F σ) i=boundary P 0 (resGal F σ) i) ∧ _) ↔ _
  simp only [boundary,turn_zero,Pi.zero_apply,sub_zero,and_assoc]

theorem first_turn (hp : ∀ σ, coeff 0 (P σ)=1) (σ : Γ K)
    (x : Residual.Vector m D) (j : ℕ) (hz : ∀ i < j, x i=0) :
    turn P σ x j=Residual.move σ (x j) := by
  rw [turn,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [hp,Nat.sub_zero,ZMod.val_one,one_smul]
  intro i hi₀ hi
  have him := Finset.mem_range.mp hi₀
  rw [hz (j-i) (by omega),map_zero,smul_zero]

variable {J : Type} {a : J → Γ K}

theorem Detect.both [CharZero K] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠D) (hd : D≠0) (y : Γ K → Residual.fiber m D)
    (hc : Loc y) (hσ : ∀ σ τ, y (σ*τ) = y σ + Residual.move σ (y τ))
    (hu : ∀ τ∈I, y τ=0) (hf : ∀ σ, y (resGal F σ)=0)
    (hz : ∀ i, y (a i)=0) :
    ∀ σ, y σ=0 := by
  intro σ
  apply Residual.eq_all hm hl hd
  intro f
  rw [map_zero]
  have h' : ∀ τ, f (y τ)=0 := by
    refine ha (fun τ => f (y τ)) ⟨⟨?_,?_⟩,?_,?_⟩ ?_
    · intro t
      filter_upwards [hc t] with r hr
      rw [hr]
    · intro t _ r _
      dsimp only
      rw [hσ,Residual.move_fixed hm hl hd,map_add]
    · intro τ hτ
      dsimp only
      rw [hu τ hτ,map_zero]
    · intro τ
      dsimp only
      rw [hf,map_zero]
    intro i
    rw [hz,map_zero]
  exact h' σ

theorem Detect.inject [CharZero K] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠D) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Function.Injective (fun c : Jet m D P I F n =>
      fun j : J => fun i : Fin (n+1) => c.val (a j) i) := by
  intro x y h
  let c := x-y
  obtain ⟨hc,hu,hf,ht⟩ := mem_jets.mp c.property
  have hv (i : ℕ) : ∀ σ, c.val σ i=0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i≤n
      · refine Detect.both ha hm hl hd (fun σ => c.val σ i) (hc i hi).1 ?_
          (fun τ hτ => hu τ hτ i hi) (fun σ => hf σ i hi) ?_
        · intro σ τ

          rw [(hc i hi).2,first_turn hp σ (c.val τ) i (fun j hj => ih j hj τ)]
        intro j
        change x.val (a j) i - y.val (a j) i=0
        exact sub_eq_zero.mpr (congrFun (congrFun h j) ⟨i,Nat.lt_succ_of_le hi⟩)
      exact fun σ => ht σ i (by omega)
  exact sub_eq_zero.mp (Subtype.ext (funext (fun σ => funext (fun i => hv i σ))))

theorem Detect.finite [CharZero K] [Finite J] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠D) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Finite (Jet m D P I F n) := by
  have : Finite (Residual.fiber m D) := Finite.of_injective _ (Residual.frame_injective hm hl hd)
  exact Finite.of_injective _ (Detect.inject ha hm hl hd hp n)

/-- The normalized class is not an enlargement or merely a dimension
estimate. Here is the comparison with the original two-slot quotient. -/
def toCycle : Jet m D P I F n →+ cycles m D P I F n where
  toFun c := ⟨(c.val,0),c.property.1⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add _).symm)

def toH : Jet m D P I F n →+ StrictH1 m D P I F n :=
  (QuotientAddGroup.mk' ((boundaries m D P n).addSubgroupOf (cycles m D P I F n))).comp toCycle

theorem norm_injective : Function.Injective (toH (m:=m) (D:=D) (P:=P) (I:=I) (F:=F) (n:=n)) := by
  intro c d he
  have hz : toH (c-d)=(0 : StrictH1 m D P I F n) := by rw [map_sub,he,sub_self]
  change QuotientAddGroup.mk (toCycle (c-d))=(0 : StrictH1 m D P I F n) at hz
  rw [QuotientAddGroup.eq_zero_iff] at hz
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤n
  · have hb : (c-d).val σ i=boundary P 0 σ i := hz σ i hi
    rw [boundary,turn_zero,Pi.zero_apply,sub_zero] at hb
    exact hb
  exact (c-d).property.2 σ i (by omega)

theorem norm_surjective (hb : boundaries m D P n ≤ cycles m D P I F n) :
    Function.Surjective (toH (m:=m) (D:=D) (P:=P) (I:=I) (F:=F) (n:=n)) := by
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro x
  let z := x.val - (boundary P x.val.2,x.val.2)
  have hz : z∈cycles m D P I F n :=
    (cycles m D P I F n).sub_mem x.property (hb (show
      (boundary P x.val.2,x.val.2)∈boundaries m D P n from fun _ _ _ => rfl))
  have hz0 : z.2=0 := sub_self _
  let c := fun σ j => if j≤n then z.1 σ j else 0
  have hc (σ) (j : ℕ) (hj : j≤n) : c σ j=z.1 σ j := ite_eq_left hj
  have hc' : c∈jets m D P I F n := by
    refine mem_jets.mpr ⟨fun j hj => ⟨?_,?_⟩,?_,?_,fun _ _ hj => ite_eq_right (not_le.mpr hj)⟩
    · intro σ
      filter_upwards [(hz.1 j hj).1 σ] with τ hτ
      exact (hc τ j hj).trans (hτ.trans (hc σ j hj).symm)
    · intro σ τ

      rw [hc _ j hj,hc _ j hj,turn_agree P σ (hc τ) j hj]
      exact (hz.1 j hj).2 σ τ
    · exact fun τ hτ j hj => (hc τ j hj).trans (hz.2.1 τ hτ j hj)
    intro σ j hj

    rw [hc _ j hj,hz.2.2 σ j hj,hz0,boundary,turn_zero,Pi.zero_apply,sub_zero]
  let d : Jet m D P I F n := ⟨c,hc'⟩
  refine ⟨d,Eq.symm (sub_eq_zero.mp ?_)⟩
  change QuotientAddGroup.mk x - QuotientAddGroup.mk (toCycle d)=(0 : StrictH1 m D P I F n)
  rw [←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  intro σ j hj
  change x.val.1 σ j - c σ j=boundary P (x.val.2-0) σ j
  rw [sub_zero,hc _ j hj]
  change x.val.1 σ j - (x.val.1 σ j - boundary P x.val.2 σ j)=_
  exact sub_sub_cancel _ _

def normalization (hb : boundaries m D P n ≤ cycles m D P I F n) :
    Jet m D P I F n ≃+ StrictH1 m D P I F n :=
  AddEquiv.ofBijective toH ⟨norm_injective,norm_surjective hb⟩

end DotsLift.CrossPrime.Triad.Wires
#print axioms DotsLift.CrossPrime.Triad.Wires.Detect.inject
#print axioms DotsLift.CrossPrime.Triad.Wires.Detect.finite
#print axioms DotsLift.CrossPrime.Triad.Wires.normalization


noncomputable section
namespace DotsLift.CrossPrime.Triad.Wires
open AstraSelmer (Γ resGal)
open DotsCT.Wires (Detect)
open Residual AstraTame DotsCurve.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {n : ℕ}

/-- The truncated right shift, the action of the local parameter u. -/
def rise (n : ℕ) (v : Residual.Vector m D) : Residual.Vector m D
  | 0 => 0
  | j+1 => if j < n then v j else 0

theorem turn_rise (σ : Γ K) (v : Residual.Vector m D) (j : ℕ) (h : j < n) :
    turn P σ (rise n v) (j+1)=turn P σ v j := by
  rw [turn,Finset.sum_range_succ,Nat.sub_self,rise,map_zero,smul_zero,add_zero,turn]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show j+1-i=j-i+1 by omega,rise,ite_eq_left (by omega : j-i < n)]

def forward : Jet m D P I F n →+ Jet m D P I F n where
  toFun v := ⟨fun σ => rise n (v.val σ),by
    obtain ⟨hc,hu,hf,_⟩ := mem_jets.mp v.property
    refine mem_jets.mpr ⟨?_,?_,?_,?_⟩
    · rintro (_|j) hj
      · refine ⟨fun _ => Eventually.of_forall (fun _ => rfl),?_⟩
        intro σ τ
        simp [turn,rise]
      have h : j < n := hj
      refine ⟨?_,?_⟩
      · intro σ
        filter_upwards [(hc j h.le).1 σ] with τ hτ
        rw [rise,rise,ite_eq_left h,ite_eq_left h,hτ]
      intro σ τ
      change rise n (v.val (σ*τ)) (j+1)=rise n (v.val σ) (j+1)+turn P σ (rise n (v.val τ)) (j+1)
      rw [rise,rise,ite_eq_left h,ite_eq_left h,turn_rise _ _ j h]
      exact (hc j h.le).2 σ τ
    · rintro τ hτ (_|j) hj
      · rfl
      rw [rise,ite_eq_left (by omega : j < n),hu _ hτ _ (by omega)]
    · rintro σ (_|j) hj
      · rfl
      rw [rise,ite_eq_left (by omega : j < n),hf _ _ (by omega)]
    rintro σ (_|j) hj
    · omega
    rw [rise,ite_eq_right (by omega : ¬j < n)]⟩
  map_zero' := by
    apply Subtype.ext
    funext σ j
    change rise n (0 : Residual.Vector m D) j=0
    cases j <;> simp [rise]
  map_add' v w := by
    apply Subtype.ext
    funext σ j
    change rise n (v.val σ + w.val σ) j=rise n (v.val σ) j + rise n (w.val σ) j
    cases j with
    | zero => simp [rise]
    | succ j => rw [rise,rise,rise];split <;> simp

theorem forward_zero (v : Jet m D P I F n) (σ : Γ K) : (forward v).val σ 0=0 := rfl

theorem forward_succ (v : Jet m D P I F n) (σ : Γ K) (j : ℕ) (hj : j < n) :
    (forward v).val σ (j+1)=v.val σ j := ite_eq_left hj

/-- A trajectory (v₀,...,v_d), forward v₀=0, forward vᵢ₊₁=vᵢ, has
precisely the digits of its last jet read off from the top slot.
The formula does not need the first equation. -/
theorem coupled (v : ℕ → Jet m D P I F n)
    (hv : ∀ j < n, forward (v (j+1))=v j) (σ : Γ K) (i : ℕ) (hi : i≤n) :
    (v i).val σ n=(v n).val σ i := by
  have h (j : ℕ) (hj : i+j≤n) :
      (v i).val σ n=(v (i+j)).val σ (n-j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega),←hv (i+j) (by omega),
        show n-j=n-(j+1)+1 by omega,forward_succ _ _ _ (by omega),Nat.add_assoc]
  simpa only [Nat.add_sub_of_le hi,Nat.sub_sub_self hi] using h (n-i) (by omega)

theorem first_kernel {v : Jet m D P I F n} (h : forward v=0)
    (hz : ∀ σ, v.val σ n=0) : v=0 := by
  apply Subtype.ext
  funext σ i
  rcases lt_trichotomy i n with hl|he|hg
  · exact (forward_succ v σ i hl).symm.trans
      (congrArg (fun z : Jet m D P I F n => z.val σ (i+1)) h)
  · subst i
    exact hz σ
  exact v.property.2 _ _ hg

scoped instance jetModule : Module (ZMod 2) (Jet m D P I F n) :=
  AddCommGroup.zmodModule (fun v => by
    rw [two_smul]
    apply Subtype.ext
    funext σ i
    exact Subtype.ext ((v.val σ i).property))

def up : Module.End (ZMod 2) (Jet m D P I F n) := forward.toZModLinearMap 2

theorem up_pow (v : Jet m D P I F n) (σ : Γ K) (k i : ℕ) (hi : i≤n) :
    ((up^k) v).val σ i=if k ≤ i then v.val σ (i-k) else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (forward ((up^k) v)).val σ i=_
    cases i with
    | zero => rw [forward_zero,ite_eq_right (by omega : ¬k+1≤0)]
    | succ i =>
      rw [forward_succ _ _ i (by omega),ih i (by omega),Nat.succ_sub_succ]
      simp only [Nat.succ_le_succ_iff]

theorem up_zero (h : ∀ v : Jet m D P I F n, ∀ σ, v.val σ 0=0) :
    (up : Module.End (ZMod 2) (Jet m D P I F n)) ^ n=0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤n
  · change ((up^n) v).val σ i=0
    rw [up_pow _ _ _ _ hi,Nat.sub_eq_zero_of_le hi,h,ite_self]
  exact ((up^n) v).property.2 σ i (by omega)

variable {J : Type} {a : J → Γ K}

/-- Uniform number of coordinates: the index set used here is exactly
the probe of the same labelled outside and distinguished-place condition. -/
theorem Detect.rank [CharZero K] [Finite J] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠D) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Module.finrank (ZMod 2) (Jet m D P I F n) ≤ 2*(n+1)*Nat.card J := by
  let := Fintype.ofFinite J
  let b := Residual.frame hm hl hd
  let β : Jet m D P I F n →+ (J → Fin (n+1) → ZMod 2 × ZMod 2) := {
    toFun v j i := b (v.val (a j) i)
    map_zero' := by funext _ _; exact map_zero b
    map_add' _ _ := by funext _ _; exact map_add b _ _ }
  have hβ : Function.Injective (β.toZModLinearMap 2) := by
    intro x y h
    apply Detect.inject ha hm hl hd hp n
    funext j i
    exact Residual.frame_injective hm hl hd (congrFun (congrFun h j) i)
  apply (LinearMap.finrank_le_finrank_of_injective hβ).trans
  simp only [Module.finrank_pi_fintype,Module.finrank_prod,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.card_eq_fintype_card,smul_eq_mul]
  exact le_of_eq (by ring)

end DotsLift.CrossPrime.Triad.Wires
#print axioms DotsLift.CrossPrime.Triad.Wires.Detect.rank
#print axioms DotsLift.CrossPrime.Triad.Wires.coupled
#print axioms DotsLift.CrossPrime.Triad.Wires.first_kernel
#print axioms DotsLift.CrossPrime.Triad.Wires.up_zero
