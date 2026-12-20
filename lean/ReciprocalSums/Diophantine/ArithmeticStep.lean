import ReciprocalSums.Diophantine.ActualSetting
import ReciprocalSums.HigherOrderEstimates.Specialization

/-! Supply the entire representation side of a square switch
for one actual arithmetic height. The data still required from ring
class, global cohomology and geometric switch comparisons are visible
in the type. In particular the height-one rank test is not assumed. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open Evaluation Horizontal Switch Center ReciprocalSums.Selmer ReciprocalSums.TateModule IsLocalRing
open scoped Classical

variable {m : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {I J B R : Type*} [Fintype J] [DecidableEq J]
    [CommMonoid B] [TopologicalSpace B] [T1Space B]
    [CommRing R] [IsLocalRing R] {n : ℕ}

def representation (u : Ultrafilter I) (π : ArithmeticFiber n →+* ResidueField R)
    (U : Axes (Geom m)) (θ : cutGroup χ →* B) (φ : (I → B) →* ResidueField R) :=
  twist (weight θ φ) (coeffTo π) (limit u (overCut U χ))

theorem Base.step (d : Base m U χ τ)
    (u : Ultrafilter I) (π : ArithmeticFiber n →+* ResidueField R)
    {θ : cutGroup χ →* B} (φ : (I → B) →* ResidueField R)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    {z y : (I → cutGroup χ) → V (ResidueField R)}
    (hz : Cross (representation u π U θ φ) z) (hy : Cross (representation u π U θ φ) y)
    (hi : Independent (representation u π U θ φ) z y)
    {s : Set (Datum J R)} {a : Datum J R}
    (he : ∀ x ∈ joint I (overCut U χ) θ, probe (flip I (reflect χ τ)) z x ≠ 0 →
      Available s a (probe (flip I (reflect χ τ)) z x) (probe (flip I (reflect χ τ)) y x)) :
    Datum.Step s a := by
  let _ := charzero_fiber π
  obtain ⟨x,hx⟩ := hζ
  exact (d.setting u (coeffTo π) φ hc ha ⟨x,by rw [hx];exact zeta_high π hr⟩).step hz hy hi he

end ReciprocalSums.EllipticCurves.TateImage
