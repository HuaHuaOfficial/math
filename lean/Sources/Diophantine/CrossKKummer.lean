import DotsCrossKLocal

/-! The connecting homomorphism of the given equation.
It is defined on the actual group of rational points. Its kernel is 2 E(ℚ)
and its image in Sel is exactly the kernel of the map to Sha[2]. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk WeierstrassCurve
open AstraSelmer (Ω Γ ι emb_zero)
open scoped Classical

variable {α β : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

theorem base_add (P R : Points α β) : base (P+R) = base P+base R :=
  onPoints_add _ _ _ _

theorem base_injective : Function.Injective (base (α:=α) (β:=β)) := by
  intro P R e
  cases P <;> cases R
  · rfl
  · cases e
  · cases e
  · simp only [base,onPoints_some,Affine.Point.some.injEq] at e
    rw [Affine.Point.some.injEq]
    exact ⟨(ι ℚ).injective e.1,(ι ℚ).injective e.2⟩

theorem boundary_iff (Q : Geom α β) :
    boundary (stable α β) Q=0 ↔ ∃ P : Points α β, base P=Q := by
  rw [←act_fixed Q]
  exact ⟨fun h σ => sub_eq_zero.mp (congrFun (congrArg Subtype.val h) σ),
    fun h => Subtype.ext (funext fun σ => sub_eq_zero.mpr (h σ))⟩

include ha hb hab in
theorem same_boundary (Q R : Geom α β) (he : Q+Q=R+R) :
    boundary (stable α β) Q = boundary (stable α β) R := by
  rw [←sub_eq_zero,←map_sub,boundary_iff,←act_fixed]
  exact geom_fixed_of_two ha hb hab _ (by rw [sub_add_sub_comm,he,sub_self])

def liftPoint (P : Points α β) : Geom α β :=
  Classical.choose (halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) (base P))

theorem liftPoint_double (P : Points α β) :
    liftPoint ha hb hab P + liftPoint ha hb hab P = base P :=
  Classical.choose_spec (halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) (base P))

def connecting : Points α β →+ torsionZ (tri α β) 2 where
  toFun P := ⟨boundary (stable α β) (liftPoint ha hb hab P),by
    change (2:ℕ) • boundary (stable α β) (liftPoint ha hb hab P)=0
    rw [two_smul,←map_add,liftPoint_double,boundary_iff]
    exact ⟨P,rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change boundary (stable α β) (liftPoint ha hb hab 0)=0
    exact (same_boundary ha hb hab (liftPoint ha hb hab 0) 0 (by rw [liftPoint_double,zero_add]; rfl)).trans (map_zero _)
  map_add' P Q := by
    apply Subtype.ext
    change boundary (stable α β) (liftPoint ha hb hab (P+Q)) =
      boundary (stable α β) (liftPoint ha hb hab P)+boundary (stable α β) (liftPoint ha hb hab Q)
    rw [←map_add]
    apply same_boundary ha hb hab
    rw [liftPoint_double,add_add_add_comm (liftPoint ha hb hab P) (liftPoint ha hb hab Q),
      liftPoint_double,liftPoint_double,base_add]

theorem connecting_val (P : Points α β) : (connecting ha hb hab P).val =
    boundary (stable α β) (liftPoint ha hb hab P) := rfl

theorem connecting_exact (P : Points α β) :
    connecting ha hb hab P=0 ↔ ∃ Q : Points α β, Q+Q=P := by
  constructor
  · intro h
    have hz : boundary (stable α β) (liftPoint ha hb hab P) = 0 :=
      congrArg Subtype.val h
    obtain ⟨Q,hQ⟩ := (boundary_iff _).mp hz
    refine ⟨Q,base_injective ?_⟩
    rw [base_add,hQ,liftPoint_double]
  rintro ⟨Q,rfl⟩
  apply Subtype.ext
  rw [connecting_val,same_boundary ha hb hab (liftPoint ha hb hab (Q+Q)) (base Q) (by rw [liftPoint_double,base_add])]
  exact (boundary_iff (base Q)).mpr ⟨Q,rfl⟩

theorem collected (P : Points α β) :
    forgetP (tri α β) 2 (torsionClass (tri α β) 2 (connecting ha hb hab P))=0 :=
  cl_boundary (h:=stable α β) (liftPoint ha hb hab P)

def kummer : Points α β →+ Sel α β where
  toFun P := ⟨torsionClass (tri α β) 2 (connecting ha hb hab P),by
    change forgetP (tri α β) 2 (torsionClass (tri α β) 2 (connecting ha hb hab P)) ∈ sha (tri α β)
    rw [collected]
    exact AddSubgroup.zero_mem _⟩
  map_zero' := Subtype.ext ((torsionClass (tri α β) 2).comp (connecting ha hb hab)).map_zero
  map_add' P Q := Subtype.ext (((torsionClass (tri α β) 2).comp (connecting ha hb hab)).map_add P Q)

theorem kummer_val (P : Points α β) : (kummer ha hb hab P).val=
    torsionClass (tri α β) 2 (connecting ha hb hab P) := rfl

theorem kummer_kernel : (kummer ha hb hab).ker=(nsmulAddMonoidHom 2 : Points α β →+ Points α β).range := by
  ext P
  change kummer ha hb hab P=0 ↔ ∃ Q : Points α β, (2:ℕ) • Q = P
  simp only [two_smul,←connecting_exact ha hb hab]
  constructor
  · intro h
    have he : torsionClass (tri α β) 2 (connecting ha hb hab P)=0 := congrArg Subtype.val h
    exact class_injective ha hb hab (he.trans (map_zero _).symm)
  intro h
  apply Subtype.ext
  change torsionClass (tri α β) 2 (connecting ha hb hab P)=0
  rw [h,map_zero]

theorem kummer_image : (kummer ha hb hab).range=(defect α β).ker := by
  ext s
  constructor
  · rintro ⟨P,rfl⟩
    change defect α β (kummer ha hb hab P)=0
    exact Subtype.ext (collected ha hb hab P)
  intro hs
  obtain ⟨z,hz⟩ := class_surjective (tri α β) 2 s.val
  have hcl : cl (stable α β) z.val=0 := by
    change forgetP (tri α β) 2 (torsionClass (tri α β) 2 z) = 0
    rw [hz]
    exact congrArg Subtype.val (show defect α β s=0 from hs)
  obtain ⟨Q,hQ⟩ := (cl_zero_iff _).mp hcl
  have hbQ : boundary (stable α β) Q=z.val := Subtype.ext (funext hQ)
  have htwo : (2:ℕ) • z.val=0 := z.property
  rw [two_smul] at htwo
  have hQ' : boundary (stable α β) (Q+Q)=0 := by rw [map_add,hbQ,htwo]
  obtain ⟨P,hP⟩ := (boundary_iff _).mp hQ'
  have hP' : connecting ha hb hab P=z := by
    apply Subtype.ext
    rw [connecting_val,←hbQ]
    exact same_boundary ha hb hab _ _ ((liftPoint_double ha hb hab P).trans hP)
  refine ⟨P,Subtype.ext ?_⟩
  rw [kummer_val,hP',hz]

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.connecting_exact
#print axioms DotsLift.CrossPrime.Triad.kummer_kernel
#print axioms DotsLift.CrossPrime.Triad.kummer_image
