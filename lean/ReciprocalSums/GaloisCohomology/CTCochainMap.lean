import ReciprocalSums.GaloisCohomology.CTLiterature
import ReciprocalSums.Arithmetic.StageCount

/-!
# Coordinatewise comparison with the verified split Galois action
-/
noncomputable section
namespace G5.CTSk
open ReciprocalSums.EllipticCurves
open ReciprocalSums.Selmer (Γ Ω ι Geom)
open scoped Classical
variable {k : Type} [Field k] (m : k) (h : Stable (E (ι k m)))

theorem legendre_act (σ : Γ k) (Q : Geom m) :
    act h σ Q = ReciprocalSums.Selmer.act m σ Q := by
  cases Q <;> rfl

theorem legendre_cocycles : continuousZ h = ReciprocalSums.Selmer.continuousZ m := by
  ext f
  change ((∀ σ τ : Γ k, f (σ*τ) = act h σ (f τ) + f σ) ∧ _) ↔
    ((∀ σ τ : Γ k, f (σ*τ) = ReciprocalSums.Selmer.act m σ (f τ) + f σ) ∧ _)
  simp only [legendre_act]

def zEquiv : ZOne h ≃+ ReciprocalSums.Selmer.ZOne m where
  toFun z := ⟨z.val, (legendre_cocycles m h) ▸ z.property⟩
  invFun z := ⟨z.val, (legendre_cocycles m h).symm ▸ z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem zEquiv_boundary (Q : Geom m) :
    zEquiv m h (boundary h Q) = ReciprocalSums.Selmer.boundary m Q := by
  apply Subtype.ext
  funext σ
  exact congrArg (fun R : Geom m => R - Q) (legendre_act m h σ Q)

def classMap : HOne h →+ ReciprocalSums.Selmer.HOne m :=
  QuotientAddGroup.map _ _ (zEquiv m h).toAddMonoidHom (by
    rintro z ⟨Q,rfl⟩
    exact ⟨Q,(zEquiv_boundary m h Q).symm⟩)

theorem classMap_mk (z : ZOne h) :
    classMap m h (cl h z) = ReciprocalSums.Selmer.cl m (zEquiv m h z) := rfl

theorem classMap_bijective : Function.Bijective (classMap m h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := cl_surjective x
    rw [classMap_mk,ReciprocalSums.Selmer.cl_zero_iff] at hx
    obtain ⟨Q,hQ⟩ := hx
    exact (cl_zero_iff z).mpr ⟨Q,fun σ => by rw [legendre_act];exact hQ σ⟩
  intro y
  obtain ⟨z,rfl⟩ := ReciprocalSums.Selmer.cl_surjective y
  obtain ⟨x,rfl⟩ := (zEquiv m h).surjective z
  exact ⟨cl h x,rfl⟩

def classEquiv : HOne h ≃+ ReciprocalSums.Selmer.HOne m :=
  AddEquiv.ofBijective (classMap m h) (classMap_bijective m h)

end G5.CTSk
