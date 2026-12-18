import DotsStageKummer
import DotsSelmerLimit

/-! Exact transition kernels and cardinalities at every positive
power, without a Cassels–Tate or finiteness assumption. -/
noncomputable section
namespace DotsCurve
open AddCommGroup AstraSelmer
open scoped Classical
variable {m : ℚ} {n i : ℕ}
variable (hm : m≠0) (hl : m≠1) (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))

def stageBranch (n : ℕ) : (byTwo (Points m)).ker →+ SelStage m n :=
  (stageKummer hm hl n).comp (byTwo (Points m)).ker.subtype

include hms hls in
theorem stageBranch_inj (i : ℕ) :
    Function.Injective (stageBranch hm hl (i+1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨Q,hQ⟩ := (stageKummer_zero hm hl (i+1) x.val).mp hx
  refine Subtype.ext (not_half_torsion hm hl hms hls x.val x.property ?_)
  rw [pow_succ',mul_smul] at hQ
  exact ⟨(2:ℕ)^i • Q,hQ⟩

include hms hls in
theorem stage_kernel (x : SelStage m n) (hx : atSelmer m n x=0) :
    x ∈ (stageBranch hm hl n).range ∧ raiseSelmer m n (n+1) (Nat.le_succ n) x=0 := by
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  have hz : intoPrimary m n x.val=(0:primaryH m) := congrArg Subtype.val hx
  rw [←hf] at hz
  obtain ⟨R,hR,he⟩ := (primaryClass_zero (finiteEmbed m n f)).mp hz
  have hf' : boundary m R=f.val := he
  have hred : boundary m ((2:ℕ)^n • R)=0 := by rw [map_nsmul,hf'];exact f.property
  obtain ⟨P,hP⟩ := rational_of_boundary hred
  obtain ⟨k,hk⟩ := mem_primaryComponent.mp hR
  have h2 : (2:ℕ) • P=0 := by
    apply (primary_torsion hm hl hms hls P).mp
    refine ⟨k,extendPoint_inj ?_⟩
    rw [map_nsmul,hP,←mul_smul,mul_comm,mul_smul,hk,smul_zero,map_zero]
  refine ⟨⟨⟨P,h2⟩,(stageKummer_graph hm hl n P).unique ⟨R,f,hP.symm,hf'.symm,hf⟩⟩,
    Subtype.ext ?_⟩
  change raiseH m n (n+1) _ x.val=0
  rw [←hf]
  apply (finiteClass_zero (finiteRaise (Nat.le_succ n) f)).mpr
  exact ⟨R,by rw [pow_succ',mul_smul,←hP,←map_nsmul,h2,map_zero],hf'⟩

theorem stageBranch_zero (x : (byTwo (Points m)).ker) :
    atSelmer m n (stageBranch hm hl n x)=0 := by
  obtain ⟨R,f,hR,hf,he⟩ := (stageKummer_graph hm hl n x.val).primary
  have h : (2:ℕ)^(n+1) • R=0 := by
    rw [pow_succ',mul_smul,hR,←map_nsmul,show (2:ℕ) • x.val=0 from x.property,map_zero]
  apply Subtype.ext
  exact he.symm.trans ((primaryClass_zero f).mpr ⟨R,mem_primaryComponent.mpr ⟨_,h⟩,hf.symm⟩)

include hms hls in
theorem stage_control (i : ℕ) :
    (atSelmer m (i+1)).ker=(stageBranch hm hl (i+1)).range ∧
    (atSelmer m (i+1)).ker=(positiveStep m i (i+1) (Nat.le_succ i)).ker ∧
    (atSelmer m (i+1)).range=layer (SelInf m) (i+1) := by
  refine ⟨?_,?_,AddSubgroup.ext (fun x => atSelmer_image hm hl x)⟩
  · apply le_antisymm (fun x hx => (stage_kernel hm hl hms hls x hx).1)
    rintro _ ⟨x,rfl⟩
    exact stageBranch_zero hm hl x
  apply le_antisymm (fun x hx => (stage_kernel hm hl hms hls x hx).2)
  intro x hx
  have hx' : positiveStep m i (i+1) (Nat.le_succ i) x=0 := hx
  exact (atSelmer_compatible (Nat.succ_le_succ (Nat.le_succ i)) x).symm.trans
    ((congrArg (atSelmer m (i+2)) hx').trans (map_zero _))

theorem sample_stage_count {K : ℕ} {ε : ℚ} (s : Sample K ε m) (i : ℕ) :
    Finite (positiveStage m i) ∧
    Nat.card (positiveStage m i)=4*Nat.card (layer (SelInf m) (i+1)) ∧
    Nat.card (positiveStage m i)≤4*2^(i+1) := by
  obtain ⟨hp,hq,-,ha,hb,-⟩ := s.gates
  obtain ⟨hk,-,hr⟩ := stage_control hp.ne' hq.ne ha hb i
  obtain ⟨hf,hb'⟩ := (sample_power_control s).2.1 (i+1)
  have ht : Nat.card (stageBranch hp.ne' hq.ne (i+1)).range=Nat.card (byTwo (Points m)).ker :=
    Nat.card_range_of_injective (stageBranch_inj hp.ne' hq.ne ha hb i)
  let _ : Nonempty (layer (SelInf m) (i+1)) := ⟨0⟩
  have he : Nat.card (positiveStage m i)=4*Nat.card (layer (SelInf m) (i+1)) := by
    change Nat.card (SelStage m (i+1))=_
    rw [←(atSelmer m (i+1)).ker.index_mul_card,AddSubgroup.index_ker,hk,hr,ht,
      kernel_card hp.ne' hq.ne,mul_comm]
  exact ⟨Nat.finite_of_card_ne_zero (he.trans_ne
    (mul_ne_zero (by decide) Nat.card_pos.ne')),he,he.le.trans (Nat.mul_le_mul_left _ hb')⟩

end DotsCurve
#print axioms DotsCurve.stageBranch_inj
#print axioms DotsCurve.stage_kernel
#print axioms DotsCurve.stage_control
#print axioms DotsCurve.sample_stage_count
