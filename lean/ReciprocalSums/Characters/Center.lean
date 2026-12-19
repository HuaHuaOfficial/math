import ReciprocalSums.Characters.Unit
import ReciprocalSums.Characters.Identity
import ReciprocalSums.Diophantine.CenterSeries

/-! The horizontal conditions feed the actual quadratic
center, using only cofinal-specialization identities on the edge. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O]

def CharacterEdges (h₂ : (2:O) ∈ maximalIdeal O) (L B : Sheet O) : Prop :=
  ∃ (d a b v w : PowerSeries O) (α β : PowerSeries (ResidueField O))
    (ρ : ℤ_[2] →+* ResidueField O) (S : Finset ℕ) (z : ℕ → ℤ_[2]),
    d ≠ 0 ∧ IsUnit v ∧ IsUnit w ∧ SameCharacters h₂ (edge L) (d*v*a) ∧ SameCharacters h₂ (edge B) (d*w*b) ∧
    IsUnit α ∧ IsUnit β ∧ (∀ q ∈ S, Odd q) ∧ (∀ q ∈ S, z q ≠ 0) ∧
    PowerSeries.map (residue O) a = α * arithmetic ρ S z ∧
    PowerSeries.map (residue O) b = β * measures ρ S z

theorem CharacterEdges.integral {h₂ : (2:O) ∈ maximalIdeal O} {L B : Sheet O}
    (h : CharacterEdges h₂ L B) : ResidualEdges L B := by
  obtain ⟨d,a,b,v,w,α,β,ρ,S,z,hd,hv,hw,hL,hB,ha,hb,hq,hz,hA,hM⟩ := h
  exact ⟨d,a,b,v,w,α,β,ρ,S,z,hd,hv,hw,same_of_characters h₂ hL,
    same_of_characters h₂ hB,ha,hb,hq,hz,hA,hM⟩

end ReciprocalSums.EllipticCurves.Horizontal

namespace ReciprocalSums.EllipticCurves.Center
open Horizontal IsLocalRing Matrix Module PowerSeries ReciprocalSums.Selmer
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {L B : Sheet O} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}
    {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

theorem Diagram.from_characters (hτ : χ τ ≠ 1)
    (h₂ : (2:O) ∈ maximalIdeal O)
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HorizontalDivisibility h₂ L B) (hc : CharacterEdges h₂ L B)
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
    Diagram m χ :=
  Diagram.from_series hτ h₂ hL (high_of_characters h₂ hB) (hc.integral.compare h₂)
    σ hσ ha hb hd hx had hz j hj P g hg b he

end ReciprocalSums.EllipticCurves.Center
