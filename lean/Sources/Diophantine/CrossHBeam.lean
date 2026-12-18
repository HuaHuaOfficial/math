import DotsCrossHOverflow
import DotsPulseCapture

/-! CP1494–1511. Successive exact coefficient sequences in the *actual*
u direction. A slot at index n has n+1 coordinates, numbered 0 through n. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

abbrev Beam (m D:K) (n:ℕ):=Artin.Slot m D 1 0 n

def micro (m D:K) (ξ ζ:Γ K→*Digit h) (hn:1+(n+1)≤h) : Action (Γ K) (Beam m D n) :=
  orbit ξ ζ (by omega:1+(0+1)≤h) hn

theorem micro_apply (hn:1+(n+1)≤h) (g:Γ K) (x:Beam m D n) :
    ((micro m D ξ ζ hn) g x).val=wave (project ξ) (project ζ) 0 n g x.val :=
  orbit_apply _ _ _ _ _ _

def inclusion (h:n≤l) : Beam m D n →+ Beam m D l where
  toFun x:=⟨x.val,x.property.1,fun i j he=>x.property.2 i j (by omega)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inclusion_inj (h:n≤l) : Function.Injective (inclusion (m:=m) (D:=D) h) :=
  fun _ _ e=>by have he:=congrArg Subtype.val e;exact Subtype.ext he

def tail (d l:ℕ) : Beam m D (d+l) →+ Beam m D l where
  toFun x:=⟨fun i j=>x.val i (d+j),fun i j=>x.property.1 _ _,
    fun i j he=>x.property.2 _ _ (by omega)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tail_onto (d l:ℕ) : Function.Surjective (tail (m:=m) (D:=D) d l) := by
  intro x
  let y:Board m D:=fun i j=>if d≤j then x.val i (j-d) else 0
  have hy:y∈support m D 1 0 (d+l):=by
    constructor
    · intro i j
      unfold y
      split
      · exact x.property.1 _ _
      exact smul_zero _
    intro i j he
    unfold y
    split
    · exact x.property.2 _ _ (by omega)
    rfl
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  funext i j
  change y i (d+j)=x.val i j
  rw [show y i (d+j)=(if d≤d+j then x.val i (d+j-d) else 0) from rfl,
    ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem tail_ker (x:Beam m D (n+1+l)) :
    tail (n+1) l x=0 ↔ ∃y:Beam m D n,inclusion (by omega) y=x := by
  constructor
  · intro hx
    have hz (i j:ℕ) (he:0 < i ∨ n<j) : x.val i j=0:=by
      rcases he with hi|hj
      · exact x.property.2 _ _ (Or.inl hi)
      have z:x.val i (n+1+(j-(n+1)))=0:=
        congrArg (fun y:Beam m D l=>y.val i (j-(n+1))) hx
      rwa [Nat.add_sub_of_le hj] at z
    exact ⟨⟨x.val,x.property.1,hz⟩,rfl⟩
  rintro ⟨y,rfl⟩
  apply Subtype.ext
  funext i j
  exact y.property.2 i (n+1+j) (Or.inr (by omega))

theorem tail_commute (hl:1+(d+l+1)≤h) (g:Γ K) (x:Beam m D (d+l)) :
    tail d l (micro m D ξ ζ hl g x)=
      micro m D ξ ζ (by omega:1+(l+1)≤h) g (tail d l x) := by
  apply Subtype.ext
  funext i j
  change (micro m D ξ ζ hl g x).val i (d+j)=_
  rw [micro_apply,micro_apply,wave_eq (n:=l) (l:=d+l) g (by omega)
    (fun s t ht=>(tail d l x).property.2 s t (Or.inr ht))]
  rw [wave_apply,wave_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.add_assoc d j q]
  rfl

def beam_short (hl:1+(n+1+l+1)≤h) :
    Short (micro m D ξ ζ (by omega:1+(n+1)≤h)) (micro m D ξ ζ hl)
      (micro m D ξ ζ (by omega:1+(l+1)≤h)) where
  i := inclusion (by omega)
  p := tail _ _
  inj := inclusion_inj _
  sur := tail_onto _ _
  ker := tail_ker
  left g x := by
    apply Subtype.ext
    change (micro m D ξ ζ (by omega:1+(n+1)≤h) g x).val=_
    rw [micro_apply,micro_apply]
    exact wave_eq g (by omega) (fun i j hj=>x.property.2 i j (Or.inr hj))
  right := tail_commute hl

#print axioms DotsLift.CrossPrime.Triad.Repair.tail_ker
#print axioms DotsLift.CrossPrime.Triad.Repair.beam_short
end DotsLift.CrossPrime.Triad.Repair
end

/-! Every point of the genuine two-torsion representation is now rational. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

def point : Beam m D 0 →+ Residual.fiber m D where
  toFun x:=⟨x.val 0 0,by
    change x.val 0 0 + x.val 0 0=0
    simpa only [pow_one,two_smul] using x.property.1 0 0⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem point_bijective : Function.Bijective (point (m:=m) (D:=D)) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i j
    by_cases h:0 < i ∨ 0<j
    · rw [x.property.2 i j h,y.property.2 i j h]
    obtain ⟨rfl,rfl⟩:(i=0∧j=0):=by omega
    have heq:=congrArg Subtype.val he
    exact heq
  intro p
  let y:Board m D:=fun i j=>if i=0∧j=0 then p.val else 0
  have hy:y∈support m D 1 0 0:=by
    constructor
    · intro i j
      unfold y
      split
      · rw [pow_one,two_smul]
        exact p.property
      exact smul_zero _
    intro i j he
    exact ite_eq_right (by omega:¬(i=0∧j=0))
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  change y 0 0=p.val
  simp [y]

def point_equiv : Beam m D 0 ≃+ Residual.fiber m D :=
  AddEquiv.ofBijective point point_bijective

theorem point_natural (hh:1+(0+1)≤h) (g:Γ K) (x:Beam m D 0) :
    point_equiv (micro m D ξ ζ hh g x)=Residual.move g (point_equiv x) := by
  apply Subtype.ext
  change (micro m D ξ ζ hh g x).val 0 0=Artin.act m D g (x.val 0 0)
  rw [micro_apply,wave_apply]
  simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_zero_right,one_smul]

open DotsCT.Repair (binary)
section
variable [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0)

include hm hl hd in
theorem frame_bijective : Function.Bijective (Residual.frame hm hl hd) := by
  have hi:=Residual.frame_injective hm hl hd
  letI : Fintype (Residual.fiber m D):=Fintype.ofInjective _ hi
  have he : Nat.card (Residual.fiber m D) = Nat.card (ZMod 2 × ZMod 2) := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
    exact torsion_card (AstraSelmer.emb_zero hm) (AstraSelmer.emb_zero hd) ((ι K).injective.ne hl)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,he⟩

def access : Beam m D 0 ≃+ ZMod 2 × ZMod 2 :=
  point_equiv.trans (AddEquiv.ofBijective (Residual.frame hm hl hd) (frame_bijective hm hl hd))

theorem access_move (hh:1+(0+1)≤h) (g:Γ K) (x:Beam m D 0) :
    access hm hl hd (micro m D ξ ζ hh g x)= access hm hl hd x := by
  simp only [access,AddEquiv.trans_apply,point_natural,Residual.move_fixed hm hl hd]

def binary_steps (hm:m≠0) (hl:m≠D) (hd:D≠0) (hh:1+(0+1)≤h) :
    Short (binary K) (micro m D ξ ζ hh) (binary K) where
  i := (access hm hl hd).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  p := (AddMonoidHom.snd _ _).comp (access hm hl hd).toAddMonoidHom
  inj := by
    intro x y e
    have hx : (access hm hl hd).symm (x,0)=(access hm hl hd).symm (y,0):=e
    exact congrArg Prod.fst ((access hm hl hd).symm.injective hx)
  sur := by
    intro y
    refine ⟨(access hm hl hd).symm (0,y),?_⟩
    exact congrArg Prod.snd ((access hm hl hd).apply_symm_apply (0,y))
  ker := by
    intro y
    change (access hm hl hd y).2=0 ↔ ∃x,(access hm hl hd).symm (x,0)=y
    constructor
    · intro hy
      exact ⟨(access hm hl hd y).1,(access hm hl hd).injective
        (((access hm hl hd).apply_symm_apply _).trans (Prod.ext rfl hy.symm))⟩
    rintro ⟨x,rfl⟩
    exact congrArg Prod.snd ((access hm hl hd).apply_symm_apply _)
  left := by
    intro g x
    change (access hm hl hd).symm (x,0)=
      micro m D ξ ζ hh g ((access hm hl hd).symm (x,0))
    apply (access hm hl hd).injective
    rw [access_move hm hl hd,AddEquiv.apply_symm_apply]
  right g y := by
    have he:=congrArg Prod.snd (access_move hm hl hd (ξ:=ξ) (ζ:=ζ) hh g y)
    exact he
end

theorem beam_euler [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0) (h0:Euler R (binary K))
    (hs:∀j:ℕ,∀b:1+(j+1)≤h,Admits R (micro m D ξ ζ b)) (hn:1+(n+1)≤h) :
    Euler R (micro m D ξ ζ hn) := by
  have base (hh:1+(0+1)≤h):Euler R (micro m D ξ ζ hh) :=
    (binary_steps hm hl hd hh).euler (hs _ hh) h0 h0
  induction n with
  | zero => exact base hn
  | succ j ih =>
    exact (beam_short (n:=j) (l:=0) hn).euler (hs _ hn) (ih (by omega)) (base (by omega))

#print axioms DotsLift.CrossPrime.Triad.Repair.point_bijective
#print axioms DotsLift.CrossPrime.Triad.Repair.binary_steps
#print axioms DotsLift.CrossPrime.Triad.Repair.beam_euler
end DotsLift.CrossPrime.Triad.Repair
end
