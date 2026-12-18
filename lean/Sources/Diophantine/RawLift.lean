import DotsBocksteinPlaces

/-! The same actual local class lifts as a global continuous cocycle
assuming only the scalar H² local-global principle. The remaining
Selmer condition still requires patching on a finite set of places. -/
noncomputable section
namespace DotsCurve
open AstraSelmer
open scoped Classical
variable {m ε : ℚ} {K n : ℕ} (hm : m≠0) (hl : m≠1)

include hm hl in
theorem prelift_of_h2 (h : H2Test (ZMod 2)) (x : SelStage m n) :
    ∃ g : finiteZ m (n+1), RawLift x g := by
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  have hx : finiteClass m n f∈finiteSelmer m n := hf.symm ▸ x.property
  have hz : cl m f.val∈Sha m := hx
  have hc := h2_geom_two hm hl h _ (obstruction_central hm hl f.val)
    (fun v => obstruction_local hm hl f.val v ((all_places _).mp hz v))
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

def LocalPatching (hm : m≠0) (hl : m≠1) : Prop :=
  ∀ i : ℕ, ∀ g : finiteZ m (1+i+1),
    ∃ S : Finset Site, Supported S g.val ∧ ∃ e : PatchDual S,
      Coisotropic e (globalSpace hm hl S) ∧ Coisotropic e (localSpace hm hl S) ∧
      SelfTest hm hl e

theorem rank_one_of_h2_patching (s : Sample K ε m) (h : H2Test (ZMod 2))
    (hp : LocalPatching hm hl) : Module.finrank ℤ_[2] (Characters (SelInf m))=1 :=
  corank_from_patches s hm hl (fun _ x _ => prelift_of_h2 hm hl h x) hp

end DotsCurve
#print axioms DotsCurve.prelift_of_h2
#print axioms DotsCurve.rank_one_of_h2_patching
