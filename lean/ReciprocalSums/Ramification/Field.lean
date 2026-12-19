import ReciprocalSums.Frobenius.FrobOver

/-! A finite abelian quotient of the absolute Galois group as a
    finite Galois field, with identical kernel. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
open ReciprocalSums.Frobenius IntermediateField NumberField Filter
open scoped Classical Topology
variable {B : Type*} [CommGroup B] [Finite B] (φ : GI →* B)

theorem field_realization (hφ : ∀ᶠ σ : GI in 𝓝 1, φ σ=1) :
    ∃ (L : IntermediateField ℚ AA) (_ : FiniteDimensional ℚ L) (_ : Normal ℚ L),
      (AlgEquiv.restrictNormalHom L).ker=φ.ker := by
  have ho : IsOpen (φ.ker : Set GI) :=
    φ.ker.isOpen_of_mem_nhds hφ
  let L := fixedField φ.ker
  have hL : L.fixingSubgroup=φ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨φ.ker,φ.ker.isClosed_of_isOpen ho⟩
  have hfin : FiniteDimensional ℚ L := by
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_eq_fixingSubgroup_index AA,hL,Subgroup.index_ker]
    exact Nat.card_pos
  have hN : Normal ℚ L := by
    dsimp only [L]
    infer_instance
  exact ⟨L,hfin,hN,L.restrictNormalHom_ker.trans hL⟩

omit [Finite B] in
theorem same_image {G : Type*} [Group G] {π : GI →* G} (he : π.ker=φ.ker)
    {σ τ : GI} : π σ=π τ ↔ φ σ=φ τ := by
  rw [←inv_mul_eq_one,←map_inv,←map_mul,←MonoidHom.mem_ker,he,
    MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

end ReciprocalSums.TameRamification
