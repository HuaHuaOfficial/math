import DotsFlagDescent

/-! Only the two scalar components of the actual Bockstein, and
only the intermediate fields determined by the representative f,
occur in this reduction.  This does not assert that the relative
cup-product Hasse tests themselves have been proved. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {m ε : ℚ} {K n : ℕ} (hm : m≠0) (hl : m≠1)

def firstSign : GeomTwo m →+ Scalar :=
  (AddMonoidHom.fst Scalar Scalar).comp (signs hm hl).toAddMonoidHom

def secondSign : GeomTwo m →+ Scalar :=
  (AddMonoidHom.snd Scalar Scalar).comp (signs hm hl).toAddMonoidHom

def FlagTests (f : ZOne m) (n : ℕ) : Prop :=
  InFlag hm hl f (firstSign hm hl) n ∧ InFlag hm hl f (secondSign hm hl) n

theorem flag_bockstein (f : ZOne m) (hx : cl m f∈Sha m)
    (hf : (2:ℕ)^n • f=0) (ht : FlagTests hm hl f n) :
    CentralSplit (bockstein2 hm hl f) := by
  obtain ⟨b,hb,e⟩ := climb_top hm hl f _ hx hf ht.1
  obtain ⟨u,hu,g⟩ := climb_top hm hl f _ hx hf ht.2
  let A := signs hm hl
  refine ⟨fun σ => A.symm (b σ,u σ),?_,?_⟩
  · intro σ
    filter_upwards [hb σ,hu σ] with τ hτ hτ'
    rw [hτ,hτ']
  intro σ τ
  apply A.injective
  rw [map_sub,map_add,A.apply_symm_apply,A.apply_symm_apply,A.apply_symm_apply]
  exact Prod.ext (e σ τ) (g σ τ)

theorem raw_of_flag (x : SelStage m n) (f : finiteZ m n) (hf : finiteClass m n f=x.val)
    (ht : FlagTests hm hl f.val n) : ∃ g : finiteZ m (n+1), RawLift x g := by
  have hx : finiteClass m n f∈finiteSelmer m n := hf.symm ▸ x.property
  have hc := flag_bockstein hm hl f.val hx f.property ht
  obtain ⟨g,hg⟩ := obstruction_preimage hm hl f.val hc
  have h0 : (2:ℕ)^(n+1) • g=0 := by
    rw [pow_succ,mul_smul,hg]
    exact f.property
  let t : finiteZ m (n+1) := ⟨g,h0⟩
  have he : lowerZ m n 1 t=f := by
    apply Subtype.ext
    change (2:ℕ)^1 • g=f.val
    rw [pow_one,hg]
  exact ⟨t,(congrArg (finiteClass m n) he).trans hf⟩

/-- A single representative suffices in each tested nonbranch fibre. -/
def ActualFlags : Prop :=
  ∀ i : ℕ, ∀ x : SelStage m (1+i), atSelmer m 1 (lowerSel m 1 i x)≠0 →
    ∃ f : finiteZ m (1+i), finiteClass m (1+i) f=x.val ∧ FlagTests hm hl f.val (1+i)

theorem corank_by_flags (s : Sample K ε m) (h : ActualFlags hm hl)
    (hp : LocalPatching hm hl) : Module.finrank ℤ_[2] (Characters (SelInf m))=1 := by
  apply corank_from_patches s hm hl _ hp
  intro i x hx
  obtain ⟨f,hf,ht⟩ := h i x hx
  exact raw_of_flag hm hl x f hf ht

end DotsCurve.Tower
#print axioms DotsCurve.Tower.flag_bockstein
#print axioms DotsCurve.Tower.raw_of_flag
#print axioms DotsCurve.Tower.corank_by_flags
