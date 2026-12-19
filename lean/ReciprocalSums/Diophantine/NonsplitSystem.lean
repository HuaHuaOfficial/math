import ReciprocalSums.SelmerCompanions.JPower
import ReciprocalSums.Diophantine.PrimarySystem

/-! Use the peer J equation, the peer localization maps, and
the peer infinite Selmer quotient, without changing the sign of D. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open AddCommGroup
open scoped Classical
variable {m D : ℚ}

def nonsplit (m D : ℚ) : System where
  A := ReciprocalSums.SelmerCompanions.Geom m D
  ρ := ReciprocalSums.SelmerCompanions.actHom m D
  one := ReciprocalSums.SelmerCompanions.act_one
  mul := ReciprocalSums.SelmerCompanions.act_mul
  stable := ReciprocalSums.SelmerCompanions.act_stabilizer
  B v := ReciprocalSums.SelmerCompanions.Geom (placeMap v m) (placeMap v D)
  ρv _ := ReciprocalSums.SelmerCompanions.actHom _ _
  onev _ := ReciprocalSums.SelmerCompanions.act_one
  mulv _ := ReciprocalSums.SelmerCompanions.act_mul
  r v := ReciprocalSums.SelmerCompanions.mapGeom (placeMap v) m D
  equiv v := ReciprocalSums.SelmerCompanions.mapGeom_act (placeMap v)

theorem nonsplit_places (x : ReciprocalSums.SelmerCompanions.HOne m D) :
    x ∈ ReciprocalSums.SelmerCompanions.Sha m D ↔ ∀ v : Site, ReciprocalSums.SelmerCompanions.resH (placeMap v) m D x = 0 :=
  all_sites_iff (fun F _ _ => ReciprocalSums.SelmerCompanions.resH (Rat.castHom F) m D x=0)

theorem nonsplit_local (x : ReciprocalSums.SelmerCompanions.ZOne m D) :
    (nonsplit m D).locallySplit x.val ↔ ReciprocalSums.SelmerCompanions.cl m D x ∈ ReciprocalSums.SelmerCompanions.Sha m D := by
  rw [nonsplit_places]
  simp_rw [ReciprocalSums.SelmerCompanions.resH_cl,ReciprocalSums.SelmerCompanions.cl_zero_iff]
  rfl

def nonsplitCycles (m D : ℚ) : (nonsplit m D).cycles →+ ReciprocalSums.SelmerCompanions.primaryZ m D where
  toFun f := ⟨⟨f.val,f.property.1,f.property.2.1⟩,by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
    exact mem_primaryComponent.mpr ⟨n,Subtype.ext hn⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def nonsplitClass (m D : ℚ) : (nonsplit m D).cycles →+ ReciprocalSums.SelmerCompanions.SelInf m D :=
  ((ReciprocalSums.SelmerCompanions.primaryClass m D).comp (nonsplitCycles m D)).codRestrict _ (by
    intro f
    change ReciprocalSums.SelmerCompanions.forgetPrimary m D (ReciprocalSums.SelmerCompanions.primaryClass m D (nonsplitCycles m D f)) ∈
      ReciprocalSums.SelmerCompanions.Sha m D
    rw [ReciprocalSums.SelmerCompanions.forget_class,←nonsplit_local]
    exact f.property.2.2.2)

theorem nonsplitClass_zero (f : (nonsplit m D).cycles) :
    nonsplitClass m D f = 0 ↔ (nonsplit m D).cls f = 0 := by
  rw [Subtype.ext_iff]
  change ReciprocalSums.SelmerCompanions.primaryClass m D (nonsplitCycles m D f) = 0 ↔ _
  rw [ReciprocalSums.SelmerCompanions.primaryClass_zero,System.cls_zero]
  constructor
  · rintro ⟨P,hp,h⟩
    exact ⟨P,hp,congrArg Subtype.val h⟩
  rintro ⟨P,hp,h⟩
  exact ⟨P,hp,Subtype.ext h⟩

theorem nonsplitClass_surj (m D : ℚ) : Function.Surjective (nonsplitClass m D) := by
  intro x
  obtain ⟨z,hz⟩ := ReciprocalSums.SelmerCompanions.primaryClass_surjective x.val
  have hv : ReciprocalSums.SelmerCompanions.cl m D z.val ∈ ReciprocalSums.SelmerCompanions.Sha m D := by
    rw [←ReciprocalSums.SelmerCompanions.forget_class,hz]
    exact x.property
  have hp : z.val.val ∈ primaryComponent (ReciprocalSums.Selmer.Γ ℚ → ReciprocalSums.SelmerCompanions.Geom m D) 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp z.property
    exact mem_primaryComponent.mpr ⟨n,congrArg Subtype.val hn⟩
  exact ⟨⟨z.val.val,z.val.property.1,z.val.property.2,hp,(nonsplit_local z.val).mpr hv⟩,
    Subtype.ext hz⟩

def toNonsplit (m D : ℚ) : (nonsplit m D).Sel →+ ReciprocalSums.SelmerCompanions.SelInf m D :=
  QuotientAddGroup.lift _ (nonsplitClass m D) (by
    intro f h
    exact (nonsplitClass_zero f).mpr ((QuotientAddGroup.eq_zero_iff f).mpr h))

def nonsplitIso (m D : ℚ) : (nonsplit m D).Sel ≃+ ReciprocalSums.SelmerCompanions.SelInf m D :=
  AddEquiv.ofBijective (toNonsplit m D) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨f,rfl⟩ := (nonsplit m D).cls_surj x
      exact (nonsplitClass_zero f).mp
    intro x
    obtain ⟨f,hf⟩ := nonsplitClass_surj m D x
    exact ⟨(nonsplit m D).cls f,hf⟩)

end ReciprocalSums.EllipticCurves.Center
