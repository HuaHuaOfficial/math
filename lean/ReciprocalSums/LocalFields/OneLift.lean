import ReciprocalSums.LocalFields.OneDetector
import ReciprocalSums.LocalFields.OneInvariantBit
import ReciprocalSums.LocalFields.OneLinear

/-! A nonzero anti-invariant dyadic character either has a unit
coordinate or produces a cyclic quartic lift of the sign of i. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

theorem second_even (a : Digit 2) :
    lower 1 a.toAdd=0 ↔ a^2=1 := by
  revert a
  decide

theorem bit_inv (b : Bit) : b⁻¹=b := by
  revert b
  decide

namespace OneSide
variable {d : ℕ} {δ ω : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω) {φ : base δ →* Dyadic}

theorem low_or_lift (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Reversed φ) (hφ : φ A.g=1) :
    low.comp φ=1 ∨
    ∀ x : base δ, lower 1 (shave 2 (φ x)).toAdd=0 ↔ x.val • A.i=A.i := by
  have ht : Continuous (low.comp φ) := (shave_cont 1).comp hc.1
  have ho (x : base δ) (hx : x.val ∈ OddInertia (base δ)) : (low.comp φ) x=1 := by
    rw [MonoidHom.comp_apply,hc.2.1 x hx,map_one]
  have ha (u : GI) (hu : u∉base δ) (x y : base δ) (e : y.val=u*x.val*u⁻¹) :
      (low.comp φ) y=(low.comp φ) x := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hc.2.2 u hu x y e,map_inv,bit_inv]
  rcases A.trivial_or_gaussian hd hr ht ho ha (by rw [MonoidHom.comp_apply,hφ,map_one])
    with h|h
  · exact Or.inl h
  right
  intro x
  rw [second_even,shave_square]
  exact h x

theorem direction (hr : δ^2= -(d:ZI)) : Reversed A.character := by
  refine ⟨A.continuous_character,A.odd_unramified,?_⟩
  intro u hu x y he
  rw [show y=adj _ u x from Subtype.ext he,A.inversion hr u hu]

end OneSide
end ReciprocalSums.OnePlace
