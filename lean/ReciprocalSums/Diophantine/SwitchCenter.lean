import ReciprocalSums.Diophantine.HeightCenter
import ReciprocalSums.Diophantine.SquareSystems

/-! End-to-end center input from local square-switch systems.
The actual production of these systems and the measure comparison
are not established by a formal determinant manipulation. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open Horizontal IsLocalRing Matrix Module PowerSeries ReciprocalSums.Selmer
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {L : Sheet ℤ_[2]} {B : Sheet O} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}
    {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

theorem Diagram.from_squares (hτ : χ τ ≠ 1)
    (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (hB : SquareSystems h₂ ι L B) (hc : CharacterEdges h₂ (scalarSeries ι L) B)
    (σ : PowerSeries O →+* R) (hσ : Function.Injective σ)
    {α β : R} (ha : IsUnit α) (hb : IsUnit β)
    (hd : σ (constantCoeff (scalarSeries ι L)) = α*(strict A u ℓ c).det)
    (hx : σ (constantCoeff B) = β*(ℓ ⬝ᵥ z)^2)
    (had : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) ((ordinary m).HSel χ))
    (hj : Function.Injective j)
    (P : overQuadratic m χ) (g : Tate ((ordinary m).HSel χ))
    (hg : (ordinary m).HKummer χ P.val g)
    (b : ResidueField R)
    (he : j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)) :
    Diagram m χ :=
  Diagram.from_d2 hτ h₂ ι hL (d2_of_systems h₂ ι hL hB) hc
    σ hσ ha hb hd hx had hz j hj P g hg b he

end ReciprocalSums.EllipticCurves.Center
