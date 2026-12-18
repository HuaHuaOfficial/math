import DotsPrimarySystem

/-! CP110. The ordinary system and its actual Sel∞. This identifies the
primary quotient with the pre-existing SelInf, including every local kernel. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ}

def ordinary (m : ℚ) : System where
  A := Geom m
  ρ := actHom m
  one := act_one
  mul := act_mul
  stable := act_stabilizer
  B v := Geom (placeMap v m)
  ρv _ := actHom _
  onev _ := act_one
  mulv _ := act_mul
  r v := mapGeom (placeMap v) m
  equiv v := mapGeom_act (placeMap v)

theorem ordinary_split (x : ZOne m) :
    (ordinary m).locallySplit x.val ↔ cl m x ∈ Sha m := by
  rw [all_places]
  simp_rw [resH_cl,cl_zero_iff]
  rfl

def originalCycles (m : ℚ) : (ordinary m).cycles →+ primaryZ m where
  toFun f := ⟨⟨f.val, f.property.1, f.property.2.1⟩,by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
    exact mem_primaryComponent.mpr ⟨n,Subtype.ext hn⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def ordinaryClass (m : ℚ) : (ordinary m).cycles →+ SelInf m :=
  ((primaryClass m).comp (originalCycles m)).codRestrict _ (by
    intro f
    change forgetPrimary m (primaryClass m (originalCycles m f)) ∈ Sha m
    rw [forget_class,←ordinary_split]
    exact f.property.2.2.2)

theorem ordinaryClass_zero (f : (ordinary m).cycles) :
    ordinaryClass m f = 0 ↔ (ordinary m).cls f = 0 := by
  rw [Subtype.ext_iff]
  change primaryClass m (originalCycles m f) = 0 ↔ _
  rw [primaryClass_zero,System.cls_zero]
  constructor
  · rintro ⟨P,hp,h⟩
    exact ⟨P,hp,congrArg Subtype.val h⟩
  rintro ⟨P,hp,h⟩
  exact ⟨P,hp,Subtype.ext h⟩

theorem ordinaryClass_surj (m : ℚ) : Function.Surjective (ordinaryClass m) := by
  intro x
  obtain ⟨z,hz⟩ := primaryClass_surjective x.val
  have hv : cl m z.val ∈ Sha m := by
    rw [←forget_class,hz]
    exact x.property
  have hp : z.val.val ∈ primaryComponent (Γ ℚ → Geom m) 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp z.property
    exact mem_primaryComponent.mpr ⟨n,congrArg Subtype.val hn⟩
  exact ⟨⟨z.val.val,z.val.property.1,z.val.property.2,hp,(ordinary_split z.val).mpr hv⟩,
    Subtype.ext hz⟩

def toOriginal (m : ℚ) : (ordinary m).Sel →+ SelInf m :=
  QuotientAddGroup.lift _ (ordinaryClass m) (by
    intro f h
    exact (ordinaryClass_zero f).mpr ((QuotientAddGroup.eq_zero_iff f).mpr h))

theorem toOriginal_cls (f : (ordinary m).cycles) :
    toOriginal m ((ordinary m).cls f) = ordinaryClass m f := rfl

def ordinaryIso (m : ℚ) : (ordinary m).Sel ≃+ SelInf m :=
  AddEquiv.ofBijective (toOriginal m) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨f,rfl⟩ := (ordinary m).cls_surj x
      exact (ordinaryClass_zero f).mp
    intro x
    obtain ⟨f,hf⟩ := ordinaryClass_surj m x
    exact ⟨(ordinary m).cls f,hf⟩)

end DotsCurve.Center
#print axioms DotsCurve.Center.ordinary_split
#print axioms DotsCurve.Center.ordinaryClass_zero
#print axioms DotsCurve.Center.ordinaryClass_surj
#print axioms DotsCurve.Center.ordinaryIso
