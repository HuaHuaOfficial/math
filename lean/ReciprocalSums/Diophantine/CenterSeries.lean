import ReciprocalSums.Diophantine.HorizontalUnit
import ReciprocalSums.Diophantine.RestrictedReceiver

/-! Center specialization from two independent identities:
the finite-condition regulator square and the strict determinant are
compared to *different* series. No prior generator or analytic unit
ratio is used. The CM and strict comparisons themselves are not proved. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open IsLocalRing PowerSeries

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {L B : Sheet O} {R : Type*} [CommRing R]

theorem two_series (h₂ : (2:O) ∈ maximalIdeal O)
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HighTests L B) (hc : EdgeComparison L B)
    (σ : PowerSeries O →+* R) (hσ : Function.Injective σ)
    {d x α β : R} (ha : IsUnit α) (hb : IsUnit β)
    (hd : σ (constantCoeff L) = α*d) (hx : σ (constantCoeff B) = β*x^2) :
    d ≠ 0 ∧ ∃ η : R, IsUnit η ∧ x^2 = η*d := by
  obtain ⟨q,hq,hq'⟩ := integral_unit h₂ hL hB hc
  constructor
  · intro h
    apply hL
    rw [h,mul_zero] at hd
    rw [hσ (hd.trans (map_zero _).symm),map_zero]
  let f := σ (constantCoeff q)
  have hf : IsUnit f := (hq.map constantCoeff).map σ
  have he : β*x^2 = α*d*f := by rw [←hx,hq',map_mul,map_mul,hd]
  obtain ⟨u,hu⟩ := hb
  refine ⟨↑u⁻¹ * α * f,(u⁻¹.isUnit.mul ha).mul hf,?_⟩
  rw [←hu] at he
  calc
    _ = (↑u⁻¹:R) * (u*x^2) := by rw [←mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [he]; ring

end ReciprocalSums.EllipticCurves.Horizontal

namespace ReciprocalSums.EllipticCurves.Center
open Horizontal IsLocalRing Matrix Module PowerSeries ReciprocalSums.Selmer
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {L B : Sheet O} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}
    {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

theorem Diagram.from_series (hτ : χ τ ≠ 1)
    (h₂ : (2:O) ∈ maximalIdeal O)
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HighTests L B) (hc : EdgeComparison L B)
    (σ : PowerSeries O →+* R) (hσ : Function.Injective σ)
    {α β : R} (ha : IsUnit α) (hb : IsUnit β)
    (hd : σ (constantCoeff L) = α*(strict A u ℓ c).det)
    (hx : σ (constantCoeff B) = β*(ℓ ⬝ᵥ z)^2)
    (had : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) ((ordinary m).HSel χ))
    (hj : Function.Injective j)
    (P : overQuadratic m χ) (g : Tate ((ordinary m).HSel χ))
    (hg : (ordinary m).HKummer χ P.val g)
    (b : ResidueField R)
    (he : j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)) :
    Diagram m χ := by
  obtain ⟨hn,hu⟩ := two_series h₂ hL hB hc σ hσ ha hb hd hx
  exact Diagram.from_subgroup hτ had hz hn hu j hj P g hg b he

end ReciprocalSums.EllipticCurves.Center
