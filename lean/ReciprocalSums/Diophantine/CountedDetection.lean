import ReciprocalSums.Diophantine.Counted

/-! Counted arithmetic Frobenius and rank-two detection at
the same place sequence, with an arbitrary avoidance bound. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.TateModule ReciprocalSums.Shear Evaluation Filter Horizontal
open scoped Classical Topology
variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}

open IsLocalRing
variable {I B R : Type*} [CommMonoid B] [TopologicalSpace B] [T1Space B]
    [CommRing R] [IsLocalRing R] {n : ℕ}

theorem RealBase.counted_detection (d : RealBase m U χ τ)
    {K : ℕ} {ε : ℚ} (s : Sample K ε m) (hp : 0<p)
    (hχ : Cuts (-(p:ℚ)) χ) (u : Ultrafilter I)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField R)
    {θ : cutGroup χ →* B} (φ : (I → B) →* ResidueField R)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    {z y : (I → cutGroup χ) → V (ResidueField R)}
    (hz : Cross (representation u π U θ φ) z) (hy : Cross (representation u π U θ φ) y)
    (hi : Independent (representation u π U θ φ) z y)
    (fz : MatrixLimit u (coeffTo π) z) (fy : MatrixLimit u (coeffTo π) y) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Counted U χ τ p (ν i+1) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i+1):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      wedge (z (atSquare χ γ)) (y (atSquare χ γ)) ≠ 0 := by
  choose B hB using fun i => d.real.count_bound s (ν i) (b i)
  have hs : Tendsto (fun i => ν i+1) (u:Filter I) atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (ν i)) hν
  obtain ⟨q,γ,he,hf,hw⟩ := d.detect_at_prime hp hχ u hs B π φ hc ha hr hζ hz hy hi fz fy
  exact ⟨q,γ,fun i => hB i (he i),hf,hw⟩

end ReciprocalSums.EllipticCurves.TateImage
