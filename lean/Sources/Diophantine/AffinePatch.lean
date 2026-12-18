import DotsOneStep

/-! Linear algebra of one-step testing. Pairing data from arithmetic
are kept explicit. Only self-tests on one branch translate are used.
No nondegeneracy of a Cassels–Tate pairing is assumed here. -/
noncomputable section
namespace DotsCurve
open Module AstraSelmer
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable (e : V ≃ₗ[ZMod 2] Dual (ZMod 2) V) (A B : Submodule (ZMod 2) V)

/-- Containment of the annihilator is enough; equality is not needed. -/
def Coisotropic : Prop := ∀ d : V, (∀ x ∈ A, e d x=0) → d ∈ A

theorem coisotropic_of_half [FiniteDimensional (ZMod 2) V]
    (hi : ∀ d ∈ A, ∀ x ∈ A, e d x=0)
    (hd : finrank (ZMod 2) V ≤ 2*finrank (ZMod 2) A) : Coisotropic e A := by
  have ha : A.map e.toLinearMap ≤ A.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (hi x hx)
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have hh' := e.finrank_map_eq A
  have he : A.map e.toLinearMap = A.dualAnnihilator :=
    Submodule.eq_of_le_of_finrank_eq ha
      (le_antisymm (Submodule.finrank_mono ha) (by omega))
  intro x hx
  have hx' : e x∈A.map e.toLinearMap := by
    rw [he]
    exact (Submodule.mem_dualAnnihilator _).mpr hx
  obtain ⟨y,hy,h⟩ := hx'
  exact (show y=x from e.injective h) ▸ hy

theorem patch_of_orthogonal (ha : Coisotropic e A) (hb : Coisotropic e B)
    (d : V) (hd : ∀ x ∈ A ⊓ B, e d x=0) : d ∈ A ⊔ B := by
  have h : e d ∈ (A ⊓ B).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr hd
  rw [Subspace.dualAnnihilator_inf_eq,Submodule.mem_sup] at h
  obtain ⟨f,hf,g,hg,he⟩ := h
  obtain ⟨u,rfl⟩ := e.surjective f
  obtain ⟨v,rfl⟩ := e.surjective g
  exact Submodule.mem_sup.mpr ⟨u,ha u ((Submodule.mem_dualAnnihilator _).mp hf),
    v,hb v ((Submodule.mem_dualAnnihilator _).mp hg),e.injective ((map_add e u v).trans he)⟩

variable {m : ℚ} {K : ℕ} {ε : ℚ}

theorem stage_affine_patch (ha : Coisotropic e A) (hb : Coisotropic e B)
    (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    (ρ : SelStage m 1 →+ V) (hρ : ∀ v ∈ A ⊓ B, ∃ z, ρ z=v)
    (x : SelStage m 1) (hx : atSelmer m 1 x≠0) (d : V)
    (hself : ∀ T, e d (ρ (x+stageBranch hm hl 1 T))=0) : d ∈ A ⊔ B := by
  apply patch_of_orthogonal e A B ha hb d
  intro v hv
  obtain ⟨z,rfl⟩ := hρ v hv
  exact stage_affine_test s hm hl x hx ((e d).toAddMonoidHom.comp ρ) hself z

end DotsCurve
#print axioms DotsCurve.coisotropic_of_half
#print axioms DotsCurve.patch_of_orthogonal
#print axioms DotsCurve.stage_affine_patch
