import DotsIntegralCenter

/-! A nonzero special class and characteristic-zero nontorsion.
Special comparison can take place in any additive target G with an
injective central map. No injectivity of the Kummer map is needed. -/
noncomputable section
namespace DotsCurve.Center
open Matrix Module IsLocalRing
variable {R I : Type*} [CommRing R] [IsLocalRing R] [Fintype I] [DecidableEq I]
  {A : Matrix I I R} {u ℓ z : I → R} {c : R}

def specialClass (hz : A *ᵥ z = 0) : (fiber A (residue R)).ker := by
  refine ⟨(residue R) ∘ z, ?_⟩
  rw [LinearMap.mem_ker, fiber, Matrix.toLin'_apply]
  ext i
  rw [← RingHom.map_mulVec, hz]
  exact map_zero _

theorem specialization [IsDomain R]
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det) :
    specialClass hz ≠ 0 ∧ finrank (ResidueField R) (fiber A (residue R)).ker = 1 := by
  have hn : specialClass hz ≠ 0 := fun he =>
    nonzero_center hs ha hz hne hc (congrArg Subtype.val he)
  refine ⟨hn, ?_⟩
  have hpos : finrank (ResidueField R) (fiber A (residue R)).ker ≠ 0 := by
    intro he
    have hh := (Submodule.finrank_eq_zero.mp he)
    exact hn (Subtype.ext (show (specialClass hz).val ∈ (⊥ :
      Submodule (ResidueField R) (I → ResidueField R)) from hh ▸ (specialClass hz).property))
  omega

theorem non_torsion {M G : Type*} [AddCommGroup M] [AddCommGroup G] [IsAddTorsionFree G]
    (P : M) (κ : M →+ G) (h : κ P ≠ 0) : ¬IsOfFinAddOrder P := by
  intro ht
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (κ.isOfFinAddOrder ht)
  exact h ((nsmul_eq_zero_iff.mp he).resolve_right hn.ne')

theorem trace_non_torsion [IsDomain R]
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det)
    {M G : Type*} [AddCommGroup M] [AddCommGroup G] [IsAddTorsionFree G]
    (P : M) (κ : M →+ G) (j : (fiber A (residue R)).ker →+ G)
    (hj : Function.Injective j) (hp : j (specialClass hz) = κ P) :
    ¬IsOfFinAddOrder P := by
  apply non_torsion P κ
  intro he
  exact (specialization hs ha hz hne hc).1 (hj (hp.trans (he.trans (map_zero j).symm)))

end DotsCurve.Center
#print axioms DotsCurve.Center.specialization
#print axioms DotsCurve.Center.trace_non_torsion
