import ReciprocalSums.ModularForms.CrossHColony

/-! The two paid orientations produce a single shared height-one witness. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.CrossPrime.Triad.Stage ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.CrossPrime.Triad.Relative (Leaf)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups (height)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology PowerSeries.WithPiTopology
open Module IsLocalRing
variable {K:IntermediateField ℚ AA} {r n d e:ℕ} {α β:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}


theorem fresh_paid_supply {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hq:Tendsto (fun i=>cutSize (q i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K α β (q i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size α β S ρ θ (q i) (φ i) F=(2^cutSize (q i))^(d*(cutSize (q i)+1)))
    (hl:Tendsto B V (𝓝 L)) (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    {W E₁ E₂ X Y:ArithmeticFiber n}
    (ha:Associated W (X*Y)) (hw:W≠0) (he:E₁*E₂≠0)
    {π:ArithmeticFiber n} (hp:Prime π) (hd:(Ideal.span {π}).height=1)
    (hx:multiplicity π W + multiplicity π (E₁*E₂) < multiplicity π (sampleAt h₂ n L.det)) :
    BoundedOverflow d α β S ρ θ q φ F V n (E₁*X) (E₂*Y) := by
  obtain ⟨h₀,hₙ,_⟩:=fiber_arithmetic two_adic_irreducible n
  have hh : Associated (W*(E₁*E₂)) ((E₁*X)*(E₂*Y)) := by
    rw [mul_comm W, mul_mul_mul_comm E₁ X E₂ Y]
    exact Associated.mul_left _ ha
  have hn := mul_ne_zero hw he
  have hxy := hh.ne_zero_iff.mp hn
  obtain ⟨hy,hz⟩:=mul_ne_zero_iff.mp hxy
  rw [←multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hn),
      multiplicity_eq_of_associated_right hh,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hxy)] at hx
  refine ⟨hy,hz,π,hp,hd,exists_lens hp,fun Q=>?_⟩
  have hbound:Q.test.natDegree*multiplicity π (sampleAt h₂ n L.det)≤d:=by
    have hf:=fixed_limit hl (hb.mono fun _ hi=>ReciprocalSums.CrossPrime.Triad.Watch.at_linear hi.1)
    obtain ⟨j,hj⟩:=(Q.stages hp (axle L)).exists
    rw [←hf] at hj
    obtain ⟨hdom,hloc,_⟩:=value_ring two_adic_irreducible n
    apply hj.trans
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi,Fintype.card_fin]
  have ht:=(Nat.mul_le_mul_left Q.test.natDegree hx).trans hbound
  refine ⟨Q.pos,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ht,
    (Nat.le_mul_of_pos_left _ Q.pos).trans ht,ht,?_⟩
  filter_upwards [plentiful Q hp hq hb hl] with j hj
  intro e
  exact (hj e).mono fun i hi=>hi.less (Nat.mul_le_mul_left _ hx)

end ReciprocalSums.CrossPrime.Triad.Radial

end
