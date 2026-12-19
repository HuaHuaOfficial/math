import ReciprocalSums.SimultaneousPrimes.CrossFaces
import ReciprocalSums.SimultaneousPrimes.CrossOrbit

/-! Remove the parity bits by genuine torsion columns, not independently
chosen square classes. The division keeps the exact rational quotients. -/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 390000

namespace SplitChart
variable {k : Type*} [Field k] {α β x y : k}

theorem inverse (h : SplitChart α β x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    SplitChart α β x⁻¹ y⁻¹ := by
  have hi := h.scale (inv_ne_zero (pow_ne_zero 2 hx)) (inv_ne_zero (pow_ne_zero 2 hy))
    (IsSquare.sq x).inv (IsSquare.sq y).inv
  rwa [show x*(x^2)⁻¹ = x⁻¹ by field_simp,show y*(y^2)⁻¹ = y⁻¹ by field_simp] at hi

end SplitChart

namespace EveryChart
variable {α β x y X Y : ℚ}

theorem inverse (h : EveryChart α β x y) : EveryChart α β x⁻¹ y⁻¹ := by
  refine ⟨inv_ne_zero h.nx,inv_ne_zero h.ny,?_,?_⟩
  · rw [Rat.cast_inv,Rat.cast_inv]
    exact h.real.inverse (by exact_mod_cast h.nx) (by exact_mod_cast h.ny)
  · intro j hj
    rw [Rat.cast_inv,Rat.cast_inv]
    exact (h.finite j).inverse (by exact_mod_cast h.nx) (by exact_mod_cast h.ny)

theorem quotient (h : EveryChart α β x y) (h' : EveryChart α β X Y)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) : EveryChart α β (x/X) (y/Y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul h'.inverse ha hb hab

theorem torsionZero (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    EveryChart α β (α*β) (-α) := by
  refine ⟨mul_ne_zero ha hb,neg_ne_zero.mpr ha,?_,?_⟩
  · rw [Rat.cast_mul,Rat.cast_neg]
    exact SplitChart.at_zero (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hab)
  · intro j hj
    rw [Rat.cast_mul,Rat.cast_neg]
    exact SplitChart.at_zero (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hab)

end EveryChart

namespace RawTorsion
variable {α β x y : ℚ} {ℓ : ℕ} [Fact ℓ.Prime]

theorem valid (h : RawTorsion α β x y) (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    EveryChart α β x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact EveryChart.unit α β
  · exact EveryChart.torsionA ha hb hab
  · exact EveryChart.torsionB ha hb hab
  · exact EveryChart.torsionZero ha hb hab

theorem subtract (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h₁ : padicValRat ℓ α = 1) (h₂ : padicValRat ℓ β = 1)
    (h₃ : padicValRat ℓ (α-β) = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ X Y : ℚ, RawTorsion α β X Y ∧
      Even (padicValRat ℓ (x/X)) ∧ Even (padicValRat ℓ (y/Y)) := by
  have h0 := sub_ne_zero.mpr hab
  by_cases ex : Even (padicValRat ℓ x)
  · by_cases ey : Even (padicValRat ℓ y)
    · exact ⟨1,1,Or.inl ⟨rfl,rfl⟩,by rwa [div_one],by rwa [div_one]⟩
    refine ⟨α*β,-α,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),?_⟩
    rw [padicValRat.div hx (mul_ne_zero ha hb),padicValRat.div hy (neg_ne_zero.mpr ha),
      padicValRat.mul ha hb,padicValRat.neg,h₁,h₂]
    simp only [Int.even_iff] at ex ey ⊢
    omega
  by_cases ey : Even (padicValRat ℓ y)
  · refine ⟨α,α*(α-β),Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
    rw [padicValRat.div hx ha,padicValRat.div hy (mul_ne_zero ha h0),
      padicValRat.mul ha h0,h₁,h₃]
    simp only [Int.even_iff] at ex ey ⊢
    omega
  refine ⟨β,-(α-β),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),?_⟩
  rw [padicValRat.div hx hb,padicValRat.div hy (neg_ne_zero.mpr h0),
    padicValRat.neg,h₂,h₃]
  simp only [Int.even_iff] at ex ey ⊢
  omega

end RawTorsion
end ReciprocalSums.CrossPrime
