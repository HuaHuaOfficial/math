import DotsStageKummer

/-! The genuine short exact sequence for Selmer groups at finite powers.
These are the input rows in the direct-limit diagram. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ} {n : ℕ}

def stageToSha (m : ℚ) (n : ℕ) : SelStage m n →+ layer (Sha m) n :=
  ((ShaPrimary m).subtype.comp ((toShaPrimary m).comp (atSelmer m n))).codRestrict _ (by
    intro x
    change (2:ℕ)^n • (toShaPrimary m (atSelmer m n x)).val=0
    have hx : (2:ℕ)^n • x.val=0 := by
      obtain ⟨f,hf⟩ := finiteClass_surjective x.val
      have hz : (2:ℕ)^n • f=0 := Subtype.ext f.property
      rw [←hf,←map_nsmul,hz,map_zero]
    exact congrArg Subtype.val (show (2:ℕ)^n • toShaPrimary m (atSelmer m n x)=0 by
      rw [←map_nsmul,←map_nsmul,show (2:ℕ)^n • x=0 from Subtype.ext hx,map_zero,map_zero]))

theorem stageToSha_val (x : SelStage m n) :
    (stageToSha m n x).val.val=forgetPrimary m (atSelmer m n x).val := rfl

theorem stageToSha_zero (x : SelStage m n) :
    stageToSha m n x=0 ↔ forgetPrimary m (atSelmer m n x).val=0 := by
  rw [Subtype.ext_iff,Subtype.ext_iff]
  rfl

theorem stageToSha_lift (hm : m≠0) (hl : m≠1) :
    Function.Surjective (stageToSha m n) := by
  intro x
  have hx : (2:ℕ)^n • x.val.val=0 :=
    congrArg Subtype.val (show (2:ℕ)^n • x.val=0 from x.property)
  obtain ⟨f,hf⟩ := cl_surjective x.val.val
  have hz : cl m ((2:ℕ)^n • f)=0 := by rw [map_nsmul,hf,hx]
  obtain ⟨P,hP⟩ := (cl_zero_iff _).mp hz
  have he : boundary m P=(2:ℕ)^n • f := Subtype.ext (funext hP)
  obtain ⟨R,hR⟩ := geometric_div hm hl n P
  let z : finiteZ m n := ⟨f-boundary m R,by
    change (2:ℕ)^n • (f-boundary m R)=0
    rw [smul_sub,←map_nsmul,hR,he,sub_self]⟩
  have ee : cl m (f-boundary m R)=x.val.val := by rw [map_sub,cl_boundary,sub_zero,hf]
  have hs : finiteClass m n z ∈ finiteSelmer m n := by
    change cl m (f-boundary m R)∈Sha m
    rw [ee]
    exact x.val.property
  exact ⟨⟨_,hs⟩,Subtype.ext (Subtype.ext ee)⟩

abbrev MWlevel (m : ℚ) (n : ℕ) :=
  Points m ⧸ (nsmulAddMonoidHom (2^n) : Points m →+ Points m).range

variable (hm : m≠0) (hl : m≠1)
def stageFromMW (n : ℕ) : MWlevel m n →+ SelStage m n :=
  QuotientAddGroup.lift _ (stageKummer hm hl n)
    (by
      rintro P ⟨Q,hQ⟩
      exact (stageKummer_zero hm hl n P).mpr ⟨Q,hQ⟩)

theorem stageFromMW_mk (n : ℕ) (P : Points m) :
    stageFromMW hm hl n (QuotientAddGroup.mk P)=stageKummer hm hl n P := rfl

theorem stageFromMW_inj : Function.Injective (stageFromMW hm hl n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro P h
  exact (QuotientAddGroup.eq_zero_iff P).mpr ((stageKummer_zero hm hl n P).mp h)

theorem stage_exact (n : ℕ) :
    Function.Injective (stageFromMW hm hl n) ∧
    Function.Exact (stageFromMW hm hl n) (stageToSha m n) ∧
    Function.Surjective (stageToSha m n) := by
  refine ⟨stageFromMW_inj hm hl,?_,stageToSha_lift hm hl⟩
  intro x
  rw [stageToSha_zero,stageGraph_image]
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨QuotientAddGroup.mk P,(stageKummer_graph hm hl n P).unique hP⟩
  rintro ⟨u,rfl⟩
  refine QuotientAddGroup.induction_on u ?_
  intro P
  exact ⟨P,stageKummer_graph hm hl n P⟩

end DotsCurve
#print axioms DotsCurve.stageToSha_lift
#print axioms DotsCurve.stageFromMW_inj
#print axioms DotsCurve.stage_exact
