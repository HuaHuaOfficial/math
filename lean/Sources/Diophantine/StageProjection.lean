import DotsStageControl
import DotsStageExact

/-! Transitions in the opposite direction are induced by multiplication
on geometric coefficients, not by choosing a splitting or by assuming
lifting of a particular class. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ} {n k : ℕ}

def lowerZ (m : ℚ) (n k : ℕ) : finiteZ m (n+k) →+ finiteZ m n :=
  ((nsmulAddMonoidHom (2^k) : ZOne m →+ ZOne m).comp
    (finiteZ m (n+k)).subtype).codRestrict _ (by
      intro x
      change (2:ℕ)^n • ((2:ℕ)^k • x.val)=0
      rw [←mul_smul,←pow_add]
      exact x.property)

def lowerH (m : ℚ) (n k : ℕ) : finiteH m (n+k) →+ finiteH m n :=
  QuotientAddGroup.lift _ ((finiteClass m n).comp (lowerZ m n k)) (by
    intro f hf
    obtain ⟨P,hP,he⟩ := (finiteClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    refine (finiteClass_zero _).mpr ⟨(2:ℕ)^k • P,by rw [←mul_smul,←pow_add,hP],?_⟩
    rw [map_nsmul,he]
    rfl)

theorem lowerH_primary (x : finiteH m (n+k)) :
    intoPrimary m n (lowerH m n k x)=(2:ℕ)^k • intoPrimary m (n+k) x := by
  obtain ⟨f,rfl⟩ := finiteClass_surjective x
  change primaryClass m (finiteEmbed m n (lowerZ m n k f))=
    (2:ℕ)^k • primaryClass m (finiteEmbed m (n+k) f)
  rw [←map_nsmul]
  rfl

def lowerSel (m : ℚ) (n k : ℕ) : SelStage m (n+k) →+ SelStage m n :=
  ((lowerH m n k).comp (finiteSelmer m (n+k)).subtype).codRestrict _ (by
    intro x
    change forgetPrimary m (intoPrimary m n (lowerH m n k x.val)) ∈ Sha m
    rw [lowerH_primary,map_nsmul]
    exact (Sha m).nsmul_mem x.property _)

theorem lowerSel_primary (x : SelStage m (n+k)) :
    atSelmer m n (lowerSel m n k x)=(2:ℕ)^k • atSelmer m (n+k) x :=
  Subtype.ext (lowerH_primary x.val)

theorem lowerSel_sha (x : SelStage m (n+k)) :
    (stageToSha m n (lowerSel m n k x)).val=(2:ℕ)^k • (stageToSha m (n+k) x).val := by
  apply Subtype.ext
  change (stageToSha m n (lowerSel m n k x)).val.val=
    (2:ℕ)^k • (stageToSha m (n+k) x).val.val
  rw [stageToSha_val,stageToSha_val,lowerSel_primary]
  exact map_nsmul (forgetPrimary m) _ _

theorem StageGraph.lower {P : Points m} {x : SelStage m (n+k)}
    (h : StageGraph (n+k) P x) : StageGraph n P (lowerSel m n k x) := by
  obtain ⟨R,f,hR,hf,he⟩ := h
  refine ⟨(2:ℕ)^k • R,lowerZ m n k f,by rw [←mul_smul,←pow_add,hR],?_,?_⟩
  · change (2:ℕ)^k • f.val=_
    rw [hf,map_nsmul]
  exact congrArg (lowerH m n k) he

variable (hm : m≠0) (hl : m≠1)

theorem lowerSel_kummer (n k : ℕ) (P : Points m) :
    lowerSel m n k (stageKummer hm hl (n+k) P)=stageKummer hm hl n P :=
  (stageKummer_graph hm hl (n+k) P).lower.unique (stageKummer_graph hm hl n P)

include hm hl

theorem lowerSel_lift (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (k : ℕ) (x : SelStage m n) :
    x ∈ (lowerSel m n k).range ↔ ∃ y, (2:ℕ)^k • y=atSelmer m n x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(lowerSel_primary z).symm⟩
  rintro ⟨y,hy⟩
  have hz : (2:ℕ)^(n+k) • y=0 := by
    rw [pow_add,mul_smul,hy]
    exact (atSelmer_image hm hl _).mp ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := (atSelmer_image hm hl y).mpr hz
  have hh : atSelmer m n (x-lowerSel m n k z)=0 := by
    rw [map_sub,lowerSel_primary,hy,sub_self]
  obtain ⟨P,hP⟩ := (stage_kernel hm hl hms hls _ hh).1
  refine ⟨stageKummer hm hl (n+k) P.val+z,?_⟩
  rw [map_add,lowerSel_kummer]
  exact eq_sub_iff_add_eq.mp hP

theorem lowerSel_lift_sha (k : ℕ) (x : SelStage m n) :
    x ∈ (lowerSel m n k).range ↔ ∃ y : Sha m, (2:ℕ)^k • y=(stageToSha m n x).val := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(lowerSel_sha z).symm⟩
  rintro ⟨y,hy⟩
  have hz : (2:ℕ)^(n+k) • y=0 := by
    rw [pow_add,mul_smul,hy]
    exact (stageToSha m n x).property
  obtain ⟨z,hz'⟩ := stageToSha_lift hm hl (⟨y,hz⟩ : layer (Sha m) (n+k))
  have hh : stageToSha m n (x-lowerSel m n k z)=0 := by
    rw [map_sub,sub_eq_zero]
    apply Subtype.ext
    rw [lowerSel_sha,hz']
    exact hy.symm
  obtain ⟨u,hu⟩ := ((stage_exact hm hl n).2.1 _).mp hh
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective
    (nsmulAddMonoidHom (2^n) : Points m →+ Points m).range u
  refine ⟨stageKummer hm hl (n+k) P+z,?_⟩
  rw [map_add,lowerSel_kummer]
  exact eq_sub_iff_add_eq.mp hu

end DotsCurve
#print axioms DotsCurve.lowerSel_primary
#print axioms DotsCurve.lowerSel_sha
#print axioms DotsCurve.lowerSel_kummer
#print axioms DotsCurve.lowerSel_lift
#print axioms DotsCurve.lowerSel_lift_sha
