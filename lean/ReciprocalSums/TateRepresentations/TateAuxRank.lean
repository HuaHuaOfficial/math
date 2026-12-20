import ReciprocalSums.Diophantine.EvaluationLimit
import ReciprocalSums.TateRepresentations.TateAuxiliary

/-! Two independent crossed classes that come from genuine
limiting cochain matrices are detected at one sequence of fresh
inert rational primes, with arbitrary cofinal precision. Exact
Chebotarev is not needed: odd powers act by a common nonzero scalar. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.TateModule Evaluation Filter
open scoped Classical Topology
variable {I B k : Type*} [CommMonoid B] [Field k]
    {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {θ : cutGroup χ →* B} {p : ℕ} {n : I → ℕ} {u : Ultrafilter I}
    {z y : (I → cutGroup χ) → V k} {ι : ℤ_[2] →+* k}

theorem strong_power {x : I → cutGroup χ} (h : x ∈ strong I U θ cyclo) (r : I → ℕ) :
    powers x r ∈ strong I U θ cyclo := by
  apply strong_iff.mpr
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := strong_iff.mp h i
  simp only [powers,map_pow,Subgroup.coe_pow,h₁,h₂,h₃,one_pow,and_self]

def atSquare (χ : Quad ℚ) (g : I → Γ ℚ) : I → cutGroup χ := fun i => squareAt χ (g i)

theorem aux_rank (d : RealBase m U χ τ) (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ)
    (hn : Tendsto n (u:Filter I) atTop) (L : I → ℕ)
    {ρ : (I → cutGroup χ) →* M k}
    (S : Setting ρ (strong I U θ cyclo) (flip I (reflect χ τ)))
    (hz : Cross ρ z) (hy : Cross ρ y) (hi : Independent ρ z y)
    (fz : MatrixLimit u ι z) (fy : MatrixLimit u ι y) :
    ∃ (ℓ : I → ℕ) (g : I → Γ ℚ), (∀ i, Auxiliary U χ τ p (n i) (L i) (ℓ i) (g i)) ∧
      wedge (z (atSquare χ g)) (y (atSquare χ g)) ≠ 0 := by
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  obtain ⟨η,hη,hw⟩ := S.rank hz hy hi
  let x := flip I (reflect χ τ) η * η
  have hx : x ∈ strong I U θ cyclo :=
    (strong I U θ cyclo).mul_mem (S.stable η hη) hη
  have hk (r : I → ℕ) : ρ (powers x r)=1 := S.kernel _ (strong_power hx r)
  obtain ⟨Qz,hQz,ez⟩ := fz.modulus hn
  obtain ⟨Qy,hQy,ey⟩ := fy.modulus hn
  choose ℓ g j haux htest using fun i =>
    d.auxiliary hp hχ (strong_iff.mp hη i).1 (strong_iff.mp hη i).2.2
      (n i) (L i) ((hQz i).and (hQy i))
  let r := fun i => 2*j i+1
  have hu : ι (oddUnit u j) ≠ 0 := ((odd_unit u j).map ι).ne_zero
  have hz' := ez (powers x r) (atSquare χ g) (fun i => (htest i).1)
  have hy' := ey (powers x r) (atSquare χ g) (fun i => (htest i).2)
  refine ⟨ℓ,g,haux,?_⟩
  rw [hz',hy',fz.odd_eval hz hk j,fy.odd_eval hy hk j]
  have he : ∀ (a : k) (v w : V k), wedge (a • v) (a • w) = a^2 * wedge v w := by
    intro a v w
    simp only [wedge,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hu) hw

end ReciprocalSums.EllipticCurves.TateImage
