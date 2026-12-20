import ReciprocalSums.RayClassGroups.Align
import ReciprocalSums.RayClassGroups.Series
import ReciprocalSums.Arithmetic.FieldBound

/-!
# A finite field of definition of the actual anticyclotomic action

We take the fixed field of the very character just constructed.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols Ideal PowerSeries
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI} {s : K.fixingSubgroup}
    {χ : K.fixingSubgroup →* Digit n} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}

theorem Signed.field (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ Module.finrank K L=2^n ∧ UnramifiedTame f L ∧
      ∀ τ : Γ L, series (χ.comp ρ) (resGal (algebraMap K L) τ)=1 := by
  obtain ⟨L,hL,hle,hf⟩ := character_field ho hχ.1
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K L AA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K L := relative_galois hle hf
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  refine ⟨L,inferInstance,hL,inferInstance,inferInstance,finite_degree hf hχ.2.1,?_,?_⟩
  · intro v hv hv'
    refine unramified_off (π:=(r:𝓞 K)) ?_ ?_
    · intro g hg hoff
      apply (hf ⟨g,hg⟩).mp
      rw [map_natCast] at hoff
      exact hχ.2.2.1 ⟨g,hg⟩ hoff
    exact only_places h.odd h.principal h.norm v hv hv'
  exact fun τ => series_one (he.factor (L:=L) (χ:=χ) (fun g => (hf g).mpr) τ)

end ReciprocalSums.RayClassGroups
