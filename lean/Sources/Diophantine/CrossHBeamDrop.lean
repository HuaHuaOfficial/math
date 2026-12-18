import DotsCrossHBeam

/-! CP1528–1543. The genuine eight-step drop gives *zero* obstruction
transfer from every residual window of width ≥8 into the next window.
Only the scalar relative Euler bound, not a bound on the lifted curves,
is retained. -/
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
    DotsCT.Block.Trivial R (micro m D ξ ζ hh) (box (inclusion (by omega)) c.val) := by
  refine (beam_short (n:=n) (l:=7) hh).transfer ha he
    (drop_map hI hF (by omega) hd _ (by omega) ht) ?_ c
  intro y
  funext s
  apply Subtype.ext
  funext i j
  exact first_short hI hF (by omega) hd hh hg y s i (n+1+j) (by omega)

#print axioms DotsLift.CrossPrime.Triad.Repair.as_rows
#print axioms DotsLift.CrossPrime.Triad.Repair.first_short
#print axioms DotsLift.CrossPrime.Triad.Repair.drop_map
#print axioms DotsLift.CrossPrime.Triad.Repair.promote
end DotsLift.CrossPrime.Triad.Repair
end
