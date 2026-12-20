import ReciprocalSums.LocalOperators.Transfer
import ReciprocalSums.DescentCohomology.CTStage

/-! Successive exact coefficient sequences in the *actual*
u direction. A slot at index n has n+1 coordinates, numbered 0 through n. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

abbrev Beam (m D:K) (n:ℕ):=Slot m D 1 0 n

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

end ReciprocalSums.DescentCohomology.Repair
end

/-! Base change through the nonsplit two-torsion action.
No identification of J[2] with a trivial two-dimensional module. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

def point : Beam m D 0 →+ ReciprocalSums.ResidualRepresentations.fiber m D where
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

def point_equiv : Beam m D 0 ≃+ ReciprocalSums.ResidualRepresentations.fiber m D :=
  AddEquiv.ofBijective point point_bijective

theorem point_natural (hh:1+(0+1)≤h) (g:Γ K) (x:Beam m D 0) :
    point_equiv (micro m D ξ ζ hh g x)=ReciprocalSums.ResidualRepresentations.move g (point_equiv x) := by
  apply Subtype.ext
  change (micro m D ξ ζ hh g x).val 0 0=ReciprocalSums.SelmerCompanions.act m D g (x.val 0 0)
  rw [micro_apply,wave_apply]
  simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_zero_right,one_smul]

abbrev binary (K:Type) [Field K] : Action (Γ K) (ZMod 2) := 1

theorem binary_admits (R:Window (Γ K)) : Admits R (binary K) :=
  ⟨fun _ _=>rfl,fun _ _=>Eventually.of_forall (fun _=>rfl)⟩

section
variable [CharZero K] (hm:m≠0) (hl:m≠1) (hd:D≠0) {r:Ω K} (hr:r^2=ι K m)
    {κ:Quad K} (hκ:Cuts m κ)

def access : Beam m D 0 ≃+ ZMod 2 × ZMod 2 :=
  point_equiv.trans (ReciprocalSums.ResidualRepresentations.basis hm hl hd hr)

include hκ in
theorem access_move (hh:1+(0+1)≤h) (g:Γ K) (x:Beam m D 0) :
    access hm hl hd hr (micro m D ξ ζ hh g x)=
      ((access hm hl hd hr x).1+ReciprocalSums.TameSymbols.bits κ g*(access hm hl hd hr x).2,
        (access hm hl hd hr x).2) := by
  unfold access
  rw [AddEquiv.trans_apply,point_natural]
  exact ReciprocalSums.ResidualRepresentations.frame_move hm hl hd hr hκ g (point_equiv x)

def binary_steps (hm:m≠0) (hl:m≠1) (hd:D≠0) {r:Ω K} (hr:r^2=ι K m)
    {κ:Quad K} (hκ:Cuts m κ) (hh:1+(0+1)≤h) :
    Short (binary K) (micro m D ξ ζ hh) (binary K) where
  i := (access hm hl hd hr).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  p := (AddMonoidHom.snd _ _).comp (access hm hl hd hr).toAddMonoidHom
  inj := by
    intro x y e
    have hx : (access hm hl hd hr).symm (x,0)=(access hm hl hd hr).symm (y,0):=e
    exact congrArg Prod.fst ((access hm hl hd hr).symm.injective hx)
  sur := by
    intro y
    refine ⟨(access hm hl hd hr).symm (0,y),?_⟩
    exact congrArg Prod.snd ((access hm hl hd hr).apply_symm_apply (0,y))
  ker := by
    intro y
    change (access hm hl hd hr y).2=0 ↔ ∃x,(access hm hl hd hr).symm (x,0)=y
    constructor
    · intro hy
      exact ⟨(access hm hl hd hr y).1,(access hm hl hd hr).injective
        (((access hm hl hd hr).apply_symm_apply _).trans (Prod.ext rfl hy.symm))⟩
    rintro ⟨x,rfl⟩
    exact congrArg Prod.snd ((access hm hl hd hr).apply_symm_apply _)
  left := by
    intro g x
    change (access hm hl hd hr).symm (x,0)=
      micro m D ξ ζ hh g ((access hm hl hd hr).symm (x,0))
    apply (access hm hl hd hr).injective
    rw [access_move hm hl hd hr hκ,AddEquiv.apply_symm_apply,mul_zero,add_zero]
  right g y := by
    have he:=congrArg Prod.snd (access_move hm hl hd hr hκ (ξ:=ξ) (ζ:=ζ) hh g y)
    exact he
end

theorem beam_euler [CharZero K] (hm:m≠0) (hl:m≠1) (hd:D≠0) {r:Ω K} (hr:r^2=ι K m)
    {κ:Quad K} (hκ:Cuts m κ) (h0:Euler R (binary K))
    (hs:∀j:ℕ,∀b:1+(j+1)≤h,Admits R (micro m D ξ ζ b)) (hn:1+(n+1)≤h) :
    Euler R (micro m D ξ ζ hn) := by
  have base (hh:1+(0+1)≤h):Euler R (micro m D ξ ζ hh) :=
    (binary_steps hm hl hd hr hκ hh).euler (hs _ hh) h0 h0
  induction n with
  | zero => exact base hn
  | succ j ih =>
    exact (beam_short (n:=j) (l:=0) hn).euler (hs _ hn) (ih (by omega)) (base (by omega))

end ReciprocalSums.DescentCohomology.Repair
end

/-! The genuine eight-step drop gives *zero* obstruction
transfer from every residual window of width ≥8 into the next window.
Only the scalar relative Euler bound, not a bound on the lifted curves,
is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}

variable {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  (hI:I⊆R.outside) (hF:∀s:Γ ℚ_[2],resGal F s∈R.strict)

theorem first_eqn {Γ X:Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [AddCommGroup X] {R:Window Γ} {A:Action Γ X} (f:First R A) (g h:Γ) :
    f.val (g*h)=f.val g+A g (f.val h) :=
  (sub_eq_zero.mp (show f.val g + A g (f.val h)-f.val (g*h)=0 from
    congrFun (congrFun f.property.2 g) h)).symm

include hI hF in
theorem as_rows (hn:1+(n+1)≤h) (hg:n≤l) (u:First R (micro m D ξ ζ hn)) :
    (fun g=>(u.val g).val)∈rows m D (project ξ) (project ζ) I F 1 0 l := by
  refine ⟨fun g=>(u.val g).property.1,fun g i j he=>(u.val g).property.2 i j (by omega),
    fun i j g=>?_,fun g hi=>?_,fun s=>?_,fun g t=>?_⟩
  · filter_upwards [u.property.1.near g] with s es
    exact congrArg (fun x:Beam m D n=>x.val i j) es
  · dsimp only
    rw [u.property.1.vanish (hI hi)]
    rfl
  · dsimp only
    rw [u.property.1.strict _ (hF s)]
    rfl
  dsimp only
  rw [first_eqn u g t,AddSubgroup.coe_add,micro_apply,
    wave_eq g hg (fun i j hj=>(u.val t).property.2 i j (Or.inr hj))]

include hI hF in
theorem first_short (hl:8≤l) (hd:Drops m D (project ζ) I F l)
    (hn:1+(n+1)≤h) (hg:n≤l) (u:First R (micro m D ξ ζ hn)) (g:Γ K) (i j:ℕ)
    (hj:8≤j) : (u.val g).val i j=0 :=
  support_bound hl hd
    (⟨_,as_rows hI hF hn hg u⟩:Cell m D (project ξ) (project ζ) I F 1 0 l)
    g i j hj

def drop_map (hI:I⊆R.outside) (hF:∀s:Γ ℚ_[2],resGal F s∈R.strict)
    (hl:8≤l) (hd:Drops m D (project ζ) I F l)
    (hn:1+(n+1)≤h) (hg:n≤l) (ht:7≤n) :
    First R (micro m D ξ ζ hn) ↪ First R (micro m D ξ ζ (by omega:1+(7+1)≤h)) where
  toFun u:=by
    let v:Γ K→Beam m D 7:=fun g=>⟨(u.val g).val,(u.val g).property.1,fun i j e=>
      e.elim (fun hi=>(u.val g).property.2 i j (Or.inl hi)) (first_short hI hF hl hd hn hg u g i j)⟩
    refine ⟨v,⟨fun g=>?_,fun g he=>?_,fun g he t=>?_⟩,?_⟩
    · filter_upwards [u.property.1.near g] with s es
      have he:=congrArg Subtype.val es
      exact Subtype.ext he
    · have h0:=congrArg Subtype.val (u.property.1.strict g he)
      exact Subtype.ext h0
    · have h0:=congrArg Subtype.val (u.property.1.coset g he t).1
      have h1:=congrArg Subtype.val (u.property.1.coset g he t).2
      exact ⟨Subtype.ext h0,Subtype.ext h1⟩
    funext s t
    rw [delta_apply]
    apply sub_eq_zero.mpr
    apply Subtype.ext
    rw [AddSubgroup.coe_add,micro_apply,wave_eq s ht
      (fun i j hj=>(v t).property.2 i j (Or.inr hj))]
    change (u.val s).val+wave _ _ 0 n s (u.val t).val=(u.val (s*t)).val
    rw [first_eqn u,AddSubgroup.coe_add,micro_apply]
  inj' := fun _ _ e=>Subtype.ext (funext fun s=>Subtype.ext
    (congrArg (fun x:First R (micro m D ξ ζ (by omega:1+(7+1)≤h))=>(x.val s).val) e))

include hI hF in
theorem promote (ht:7≤n) (hg:n+1+7≤l) (hd:Drops m D (project ζ) I F l)
    (hh:1+(n+1+7+1)≤h) (ha:Admits R (micro m D ξ ζ hh))
    (he:Euler R (micro m D ξ ζ (by omega:1+(n+1)≤h)))
    (c:Second R (micro m D ξ ζ (by omega:1+(n+1)≤h))) :
    Trivial R (micro m D ξ ζ hh) (box (inclusion (by omega)) c.val) := by
  refine (beam_short (n:=n) (l:=7) hh).transfer ha he
    (drop_map hI hF (by omega) hd _ (by omega) ht) ?_ c
  intro y
  funext s
  apply Subtype.ext
  funext i j
  exact first_short hI hF (by omega) hd hh hg y s i (n+1+j) (by omega)

end ReciprocalSums.DescentCohomology.Repair
end
