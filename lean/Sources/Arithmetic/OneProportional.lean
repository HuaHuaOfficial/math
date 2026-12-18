import AstraOneLift

/-! Normalized anti-invariant dyadic characters. Any failure of
proportionality gives a concrete cyclic quartic lift. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

def GaussianLift (δ i : ZI) : Prop :=
  ∃ f : base δ →* Digit 2, Continuous f ∧
    ∀ x : base δ, lower 1 (f x).toAdd=0 ↔ x.val • i=i

namespace OneSide
variable {d : ℕ} {δ ω : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω) {φ : base δ →* Dyadic}

theorem kernel_or_lift (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Reversed φ) (he : φ A.g=1) :
    φ=1 ∨ GaussianLift δ A.i := by
  by_cases h : GaussianLift δ A.i
  · exact Or.inr h
  left
  apply Reversed.zero_of_halves A.g _ hc he
  intro ψ hψ hs
  apply (A.low_or_lift hd hr hψ hs).resolve_right
  intro hf
  exact h ⟨(shave 2).comp ψ,(shave_cont 2).comp hψ.1,hf⟩

theorem factor_or_lift (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Reversed φ) :
    (∃ a : ℤ_[2], φ=(scale a).comp A.character) ∨ GaussianLift δ A.i := by
  obtain ⟨u,hu⟩ := A.unit_of_flip hr A.g A.gz
  let a : ℤ_[2] := (φ A.g).toAdd * (u⁻¹:ℤ_[2]ˣ).val
  have he : φ A.g=(scale a) (A.character A.g) := by
    apply Multiplicative.toAdd.injective
    change _=a*(A.character A.g).toAdd
    dsimp only [a]
    rw [←hu,mul_assoc,Units.inv_mul,mul_one]
  have hh := A.kernel_or_lift hd hr (hc.quot ((A.direction hr).scaled a))
    (by rw [MonoidHom.div_apply,MonoidHom.comp_apply,he,div_self'])
  exact hh.imp_left (fun h => ⟨a,div_eq_one.mp h⟩)

theorem unit_or_lift (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Reversed φ) (hs : Function.Surjective φ) :
    (∃ u : ℤ_[2]ˣ, φ=(scale u.val).comp A.character) ∨ GaussianLift δ A.i := by
  rcases A.factor_or_lift hd hr hc with ⟨a,ha⟩|h
  · left
    obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
    rw [ha,MonoidHom.comp_apply] at hx
    have he : a*(A.character x).toAdd=1 := congrArg Multiplicative.toAdd hx
    exact ⟨⟨a,(A.character x).toAdd,he,(mul_comm _ _).trans he⟩,ha⟩
  exact Or.inr h

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.kernel_or_lift
#print axioms G5.AstraOnePlace.OneSide.unit_or_lift

