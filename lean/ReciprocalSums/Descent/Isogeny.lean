import ReciprocalSums.Descent.Center
import ReciprocalSums.Arithmetic.IsoKummer

/-! Composition with the actual dual two-isogeny and the strict centre
diagram. No arithmetic comparison of a centre with a point is postulated. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer AddCommGroup Module Matrix IsLocalRing ReciprocalSums.IsogenyArithmetic
open scoped Classical ReciprocalSums.EllipticCurves.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}
  {F : Type*} [Field F] [Algebra ℤ_[2] F] [CharZero F] [Module.Flat ℤ_[2] F]

def fromJ (hm : m ≠ 0) (hl : m ≠ 1) (hσ : χ σ ≠ 1) :
    RationalTate F (jPair m χ).Sel ≃ₗ[F] Line F m χ :=
  (paired_equiv hm hl χ F).trans ((ordinary m).shapiroRational χ F hσ)

omit [Module.Flat ℤ_[2] F] in
theorem fromJ_nonzero (hm : m ≠ 0) (hl : m ≠ 1) (hσ : χ σ ≠ 1)
    {x : RationalTate F (jPair m χ).Sel} (hx : x ≠ 0) : fromJ hm hl hσ x ≠ 0 :=
  fun he => hx ((fromJ hm hl hσ).injective (he.trans (map_zero _).symm))

/-- This is the exact remaining test on a specialised J class. It measures
only its obstruction, not the existence of a point for all centre classes. -/
theorem fromJ_criterion (s : Sample K ε m) (hm : m ≠ 0) (hl : m ≠ 1) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {x : RationalTate F (jPair m χ).Sel} (hx : x ≠ 0) :
    obstruction hσ (fromJ hm hl hσ x) = 0 ↔ Test m χ :=
  obstruction_iff s hσ ht (fromJ_nonzero hm hl hσ hx)

variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
  [CharZero (ResidueField R)] [FaithfulSMul ℤ_[2] (ResidueField R)]
  {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}

theorem strict_receiver (s : Sample K ε m) (hm : m ≠ 0) (hl : m ≠ 1)
    (hσ : χ σ ≠ 1) (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) (jPair m χ).Sel)
    (hj : Function.Injective j) :
    obstruction hσ (fromJ hm hl hσ (j (specialClass hz))) = 0 ↔ Diagram m χ := by
  let t := (fromJ (F:=ResidueField R) hm hl hσ).toLinearMap.comp j
  have hi : Function.Injective t := (fromJ hm hl hσ).injective.comp hj
  obtain ⟨hf,hr⟩ := line_bound (ResidueField R) s hσ ht
  have hdim := (LinearMap.finrank_le_finrank_of_injective hi).trans hr
  have hx : t (specialClass hz) ≠ 0 := fun he =>
    (specialization hdim ha hz hne hc).1 (hi (he.trans (map_zero _).symm))
  change obstruction hσ (t (specialClass hz)) = 0 ↔ _
  rw [obstruction_iff s hσ ht hx]
  constructor
  · intro H
    obtain ⟨T,g,b,_,hg,_,he⟩ := H.align s hσ ht hx
    let P : overQuadratic m χ := ⟨base m T,fun τ _ => act_base τ T⟩
    exact Diagram.from_subgroup hσ ha hz hne hc t hi P g hg b he
  exact fun d => (test_iff_rank s hσ ht).mpr (d.ranks s ht).1

end ReciprocalSums.EllipticCurves.Center.Receiver
