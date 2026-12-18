import AstraJPower
import DotsPrimarySystem

/-! CP136. Use the peer J equation, the peer localization maps, and
the peer infinite Selmer quotient, without changing the sign of D. -/
noncomputable section
namespace DotsCurve.Center
open AddCommGroup
open scoped Classical
variable {m D : ℚ}

def nonsplit (m D : ℚ) : System where
  A := AstraJ.Geom m D
  ρ := AstraJ.actHom m D
  one := AstraJ.act_one
  mul := AstraJ.act_mul
  stable := AstraJ.act_stabilizer
  B v := AstraJ.Geom (placeMap v m) (placeMap v D)
  ρv _ := AstraJ.actHom _ _
  onev _ := AstraJ.act_one
  mulv _ := AstraJ.act_mul
  r v := AstraJ.mapGeom (placeMap v) m D
  equiv v := AstraJ.mapGeom_act (placeMap v)

theorem nonsplit_places (x : AstraJ.HOne m D) :
    x ∈ AstraJ.Sha m D ↔ ∀ v : Site, AstraJ.resH (placeMap v) m D x = 0 :=
  all_sites_iff (fun F _ _ => AstraJ.resH (Rat.castHom F) m D x=0)

theorem nonsplit_local (x : AstraJ.ZOne m D) :
    (nonsplit m D).locallySplit x.val ↔ AstraJ.cl m D x ∈ AstraJ.Sha m D := by
  rw [nonsplit_places]
  simp_rw [AstraJ.resH_cl,AstraJ.cl_zero_iff]
  rfl

def nonsplitCycles (m D : ℚ) : (nonsplit m D).cycles →+ AstraJ.primaryZ m D where
  toFun f := ⟨⟨f.val,f.property.1,f.property.2.1⟩,by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
    exact mem_primaryComponent.mpr ⟨n,Subtype.ext hn⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def nonsplitClass (m D : ℚ) : (nonsplit m D).cycles →+ AstraJ.SelInf m D :=
  ((AstraJ.primaryClass m D).comp (nonsplitCycles m D)).codRestrict _ (by
    intro f
    change AstraJ.forgetPrimary m D (AstraJ.primaryClass m D (nonsplitCycles m D f)) ∈
      AstraJ.Sha m D
    rw [AstraJ.forget_class,←nonsplit_local]
    exact f.property.2.2.2)

theorem nonsplitClass_zero (f : (nonsplit m D).cycles) :
    nonsplitClass m D f = 0 ↔ (nonsplit m D).cls f = 0 := by
  rw [Subtype.ext_iff]
  change AstraJ.primaryClass m D (nonsplitCycles m D f) = 0 ↔ _
  rw [AstraJ.primaryClass_zero,System.cls_zero]
  constructor
  · rintro ⟨P,hp,h⟩
    exact ⟨P,hp,congrArg Subtype.val h⟩
  rintro ⟨P,hp,h⟩
  exact ⟨P,hp,Subtype.ext h⟩

theorem nonsplitClass_surj (m D : ℚ) : Function.Surjective (nonsplitClass m D) := by
  intro x
  obtain ⟨z,hz⟩ := AstraJ.primaryClass_surjective x.val
  have hv : AstraJ.cl m D z.val ∈ AstraJ.Sha m D := by
    rw [←AstraJ.forget_class,hz]
    exact x.property
  have hp : z.val.val ∈ primaryComponent (AstraSelmer.Γ ℚ → AstraJ.Geom m D) 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp z.property
    exact mem_primaryComponent.mpr ⟨n,congrArg Subtype.val hn⟩
  exact ⟨⟨z.val.val,z.val.property.1,z.val.property.2,hp,(nonsplit_local z.val).mpr hv⟩,
    Subtype.ext hz⟩

def toNonsplit (m D : ℚ) : (nonsplit m D).Sel →+ AstraJ.SelInf m D :=
  QuotientAddGroup.lift _ (nonsplitClass m D) (by
    intro f h
    exact (nonsplitClass_zero f).mpr ((QuotientAddGroup.eq_zero_iff f).mpr h))

def nonsplitIso (m D : ℚ) : (nonsplit m D).Sel ≃+ AstraJ.SelInf m D :=
  AddEquiv.ofBijective (toNonsplit m D) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨f,rfl⟩ := (nonsplit m D).cls_surj x
      exact (nonsplitClass_zero f).mp
    intro x
    obtain ⟨f,hf⟩ := nonsplitClass_surj m D x
    exact ⟨(nonsplit m D).cls f,hf⟩)

end DotsCurve.Center
#print axioms DotsCurve.Center.nonsplit_local
#print axioms DotsCurve.Center.nonsplitIso
