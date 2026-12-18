import Mathlib

/-! The fixed field of one automorphism and its integral elements. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField

variable {K : Type*} [Field K] [NumberField K]

def sigmaInt (σ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K :=
  (RingOfIntegers.mapAlgEquiv σ).toRingEquiv

@[simp] theorem coe_sigmaInt (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    (sigmaInt σ x : K) = σ (x:K) := rfl

def fixed (σ : K ≃ₐ[ℚ] K) : IntermediateField ℚ K where
  carrier := {x | σ x = x}
  add_mem' := by
    intro x y hx hy
    exact (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := by
    intro x y hx hy
    exact (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' := by
    intro x hx
    exact (map_inv₀ σ x).trans (congrArg Inv.inv hx)
  algebraMap_mem' := fun r ↦ σ.commutes r
  zero_mem' := map_zero σ
  one_mem' := map_one σ

theorem fixed_int (σ : K ≃ₐ[ℚ] K) (x : 𝓞 (fixed σ)) :
    sigmaInt σ (algebraMap (𝓞 (fixed σ)) (𝓞 K) x) =
      algebraMap (𝓞 (fixed σ)) (𝓞 K) x := by
  apply RingOfIntegers.ext
  exact (x.val : fixed σ).property

theorem descend_int (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) (hx : sigmaInt σ x = x) :
    ∃ y : 𝓞 (fixed σ), algebraMap (𝓞 (fixed σ)) (𝓞 K) y = x := by
  let y : fixed σ := ⟨x.val, congrArg (fun z : 𝓞 K ↦ z.val) hx⟩
  let f := (fixed σ).val.restrictScalars ℤ
  have hy : IsIntegral ℤ y := by
    apply (isIntegral_algHom_iff f f.injective).mp
    exact x.property
  exact ⟨⟨y,hy⟩, RingOfIntegers.ext rfl⟩

theorem int_square (σ : K ≃ₐ[ℚ] K) (hs : σ^2 = 1) (x : 𝓞 K) :
    sigmaInt σ (sigmaInt σ x) = x := by
  apply RingOfIntegers.ext
  rw [coe_sigmaInt,coe_sigmaInt,← AlgEquiv.mul_apply,← sq,hs]
  rfl

theorem exists_moved (σ : K ≃ₐ[ℚ] K) (hne : σ ≠ 1) :
    ∃ x : 𝓞 K, sigmaInt σ x ≠ x := by
  by_contra! h
  apply hne
  have he : σ.toRingEquiv.toRingHom = RingHom.id K := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    exact fun x ↦ congrArg (fun y : 𝓞 K ↦ y.val) (h x)
  ext x
  exact DFunLike.congr_fun he x

end G5.AstraFrob
#print axioms G5.AstraFrob.descend_int
#print axioms G5.AstraFrob.exists_moved

