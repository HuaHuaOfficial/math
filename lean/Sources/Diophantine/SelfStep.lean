import DotsPatchCorrection

/-! One self-test, no hypothesized perfect pairing on Sha. Translating
a lift by a genuine global Kummer cocycle does not change its global
H¹(E) class, hence preserves the very same collection of local errors. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Module
open scoped Classical
variable {m : ℚ} {K : ℕ} {ε : ℚ} {n : ℕ}

theorem translate_raw (hm : m≠0) (hl : m≠1) {x : SelStage m n}
    {g : finiteZ m (n+1)} (hg : RawLift x g) (P : Points m) :
    ∃ u : finiteZ m (n+1), RawLift (x+stageKummer hm hl n P) u ∧ cl m u.val=cl m g.val := by
  obtain ⟨R,f,_,hf,he⟩ := stageKummer_graph hm hl (n+1) P
  refine ⟨g+f,?_,?_⟩
  · have hh : finiteClass m n (lowerZ m n 1 f)=(stageKummer hm hl n P).val :=
      (congrArg (lowerH m n 1) he).trans (congrArg Subtype.val (lowerSel_kummer hm hl n 1 P))
    unfold RawLift at *
    rw [map_add,map_add,hg,hh]
    rfl
  change cl m (g.val+f.val)=_
  rw [map_add,hf,cl_boundary,add_zero]

abbrev PatchDual (S : Finset Site) :=
  PatchSpace S ≃ₗ[ZMod 2] Dual (ZMod 2) (PatchSpace S)

/-- One arithmetic reciprocity condition on an actual higher Kummer
prelift. This definition does not include any successful global
correction or selected rational point. -/
def SelfTest (hm : m≠0) (hl : m≠1) {S : Finset Site} (e : PatchDual S) : Prop :=
  ∀ i : ℕ, ∀ x : SelStage m (1+i), ∀ g : finiteZ m (1+i+1), RawLift x g →
    Supported S g.val → ∀ d, PatchData hm hl S g.val d →
      e d (traceOn hm hl S (lowerSel m 1 i x))=0

theorem patch_one_step (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    {x : SelStage m (1+n)} (hx : atSelmer m 1 (lowerSel m 1 n x)≠0)
    {g : finiteZ m (1+n+1)} (hg : RawLift x g) (S : Finset Site) (hs : Supported S g.val)
    (e : PatchDual S) (ha : Coisotropic e (globalSpace hm hl S))
    (hb : Coisotropic e (localSpace hm hl S)) (ht : SelfTest hm hl e) :
    x∈(lowerSel m (1+n) 1).range := by
  obtain ⟨d,hd⟩ := local_error_exists hm hl hg S
  refine correct_raw hm hl hg S hs hd ?_
  apply stage_affine_patch e _ _ ha hb s hm hl (traceOn hm hl S)
    (trace_range hm hl S) _ hx d
  intro T
  obtain ⟨u,hu,he⟩ := translate_raw hm hl hg T.val
  have hs' : Supported S u.val := by unfold Supported;rw [he];exact hs
  have hd' : PatchData hm hl S u.val d := by unfold PatchData;rw [he];exact hd
  have hh := ht n _ u hu hs' d hd'
  rw [map_add,lowerSel_kummer] at hh
  exact hh

theorem corank_from_patches (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    (raw : ∀ i : ℕ, ∀ x : SelStage m (1+i),
      atSelmer m 1 (lowerSel m 1 i x)≠0 → ∃ g : finiteZ m (1+i+1), RawLift x g)
    (data : ∀ i : ℕ, ∀ g : finiteZ m (1+i+1),
      ∃ S : Finset Site, Supported S g.val ∧ ∃ e : PatchDual S,
        Coisotropic e (globalSpace hm hl S) ∧ Coisotropic e (localSpace hm hl S) ∧
        SelfTest hm hl e) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 := by
  obtain ⟨x,hx⟩ := stage_nonbranch s
  apply same_class_induction s x hx
  intro i z hz
  have h : atSelmer m 1 (lowerSel m 1 i z)≠0 := by rwa [hz]
  obtain ⟨g,hg⟩ := raw i z h
  obtain ⟨S,hs,e,ha,hb,ht⟩ := data i g
  exact patch_one_step s hm hl h hg S hs e ha hb ht

end DotsCurve
#print axioms DotsCurve.translate_raw
#print axioms DotsCurve.patch_one_step
#print axioms DotsCurve.corank_from_patches
