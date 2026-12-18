import DotsSelmerStage

/-! Kummer maps at each power. Distinguish the finite-level quotient
by E[2^n]-boundaries from the quotient by all primary boundaries. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {m : ℚ} {n : ℕ} {P Q : Points m} {x y : SelStage m n}

def StageGraph (n : ℕ) (P : Points m) (x : SelStage m n) : Prop :=
  ∃ (R : Geom m) (f : finiteZ m n), (2:ℕ)^n • R=extendPoint m P ∧
    f.val=boundary m R ∧ finiteClass m n f=x.val

theorem StageGraph.sub (h : StageGraph n P x) (g : StageGraph n Q y) :
    StageGraph n (P-Q) (x-y) := by
  obtain ⟨R,f,hR,hf,he⟩ := h
  obtain ⟨T,z,hT,hz,hh⟩ := g
  refine ⟨R-T,f-z,by rw [smul_sub,hR,hT,map_sub],?_,?_⟩
  · change f.val-z.val=_
    rw [hf,hz,map_sub]
  rw [map_sub,he,hh]
  rfl

theorem StageGraph.zero_iff (h : StageGraph n P x) :
    x=0 ↔ ∃ Q : Points m, (2:ℕ)^n • Q=P := by
  obtain ⟨R,f,hR,hf,he⟩ := h
  rw [Subtype.ext_iff,←he]
  change finiteClass m n f=0 ↔ _
  rw [finiteClass_zero]
  constructor
  · rintro ⟨T,hT,ht⟩
    obtain ⟨Q,hQ⟩ := rational_of_boundary (R:=R-T) (by rw [map_sub,ht,hf,sub_self])
    refine ⟨Q,extendPoint_inj ?_⟩
    rw [map_nsmul,hQ,smul_sub,hR,hT,sub_zero]
  rintro ⟨Q,rfl⟩
  exact ⟨R-extendPoint m Q,by rw [smul_sub,hR,map_nsmul,sub_self],
    by rw [map_sub,boundary_base,sub_zero,hf]⟩

theorem StageGraph.unique (h : StageGraph n P x) (g : StageGraph n P y) : x=y :=
  sub_eq_zero.mp ((h.sub g).zero_iff.mpr ⟨0,by rw [smul_zero,sub_self]⟩)

theorem StageGraph.primary (h : StageGraph n P x) :
    LevelGraph n P (atSelmer m n x).val := by
  obtain ⟨R,f,hR,hf,he⟩ := h
  exact ⟨R,finiteEmbed m n f,hR,hf,congrArg (intoPrimary m n) he⟩

theorem stageGraph_exists (hm : m≠0) (hl : m≠1) (n : ℕ) (P : Points m) :
    ∃ x, StageGraph n P x := by
  obtain ⟨R,hR⟩ := geometric_div hm hl n (extendPoint m P)
  let f : finiteZ m n := ⟨boundary m R,by
    change (2:ℕ)^n • boundary m R=0
    rw [←map_nsmul,hR,boundary_base]⟩
  have hf : finiteClass m n f ∈ finiteSelmer m n := by
    change cl m (boundary m R)∈Sha m
    rw [cl_boundary];exact (Sha m).zero_mem
  exact ⟨⟨_,hf⟩,R,f,hR,rfl,rfl⟩

theorem stageGraph_image (x : SelStage m n) :
    forgetPrimary m (atSelmer m n x).val=0 ↔ ∃ P, StageGraph n P x := by
  constructor
  · obtain ⟨f,hf⟩ := finiteClass_surjective x.val
    change forgetPrimary m (intoPrimary m n x.val)=0 → _
    rw [←hf]
    intro he
    obtain ⟨R,hR⟩ := (cl_zero_iff f.val).mp he
    have eq : f.val=boundary m R := Subtype.ext (funext fun σ => (hR σ).symm)
    have hh : (2:ℕ)^n • f.val=0 := f.property
    rw [eq,←map_nsmul] at hh
    obtain ⟨P,hP⟩ := rational_of_boundary hh
    exact ⟨P,R,f,hP.symm,eq,hf⟩
  exact fun ⟨_,h⟩ => h.primary.forget

variable (hm : m≠0) (hl : m≠1)

def stageKummer (n : ℕ) : Points m →+ SelStage m n :=
  let g := fun P => (stageGraph_exists hm hl n P).choose
  let hg : ∀ P, StageGraph n P (g P) := fun P => (stageGraph_exists hm hl n P).choose_spec
  { toFun := g
    map_zero' := (hg 0).zero_iff.mpr ⟨0,smul_zero _⟩
    map_add' := fun P Q => sub_eq_iff_eq_add.mp
      (((hg (P+Q)).sub (hg Q)).unique (by rw [add_sub_cancel_right];exact hg P)) }

theorem stageKummer_graph (n : ℕ) (P : Points m) :
    StageGraph n P (stageKummer hm hl n P) := (stageGraph_exists hm hl n P).choose_spec

theorem stageKummer_zero (n : ℕ) (P : Points m) :
    stageKummer hm hl n P=0 ↔ ∃ Q : Points m, (2:ℕ)^n • Q=P :=
  (stageKummer_graph hm hl n P).zero_iff

theorem stageKummer_tensor [AddGroup.FG (Points m)] (n : ℕ) (P : Points m) :
    atSelmer m n (stageKummer hm hl n P)=inSelmer hm hl (fraction n P) :=
  Subtype.ext (tensorKummer_at_fraction hm hl (stageKummer_graph hm hl n P).primary).symm

end DotsCurve
#print axioms DotsCurve.stageGraph_image
#print axioms DotsCurve.stageKummer_zero
#print axioms DotsCurve.stageKummer_tensor
