import ReciprocalSums.Analysis.Nilmanifolds.B2Descent
import ReciprocalSums.Analysis.Recurrence.Joined
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence VectorPolynomial
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem dil_scalar (T : Test D) (a : ℕ) :
    dil T a = T.scalarAffinePullback (a:ℚ) (fun _ => 0) := by
  unfold dil Niltest.affinePullback Niltest.scalarAffinePullback
  have h : integerAffinePolynomial (fun _ _ : Unit => (a:ℤ)) (fun _ => 0) =
      scalarAffinePolynomial (a:ℚ) (fun _ => 0) := by
    funext i
    cases i
    simp [integerAffinePolynomial, scalarAffinePolynomial]
  simp only [h]

def base (T : Test D) (idx : Unit →₀ ℕ) :=
  coefficients (VectorPolynomial.translate (fun _ : Unit => (0:ℚ)) T.orbit.log) idx

theorem dil_coeff (T : Test D) (a : ℕ) (idx : Unit →₀ ℕ) :
    coefficients (dil T a).orbit.log idx =
    (a:ℝ) ^ Finsupp.weight (fun _ => 1) idx • base T idx := by
  rw [dil_scalar,Niltest.scalarAffinePullback_log, coefficients_weightedDilation]
  unfold base
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  push_cast
  rfl

abbrev pairF (D : RationalFilteredNilmanifold L s d) :=
  NilpotentLieFiltration.pi (fun _ : Fin 2 => D.filtration)

def pairLog (T : Test D) (a b : ℕ) :=
  (NilpotentLieFiltration.piRealOrbit (fun _ : Fin 2 => D.filtration)
     (fun i => (pairTest T a b i).orbit)).log

def side (T : Test D) (idx : Unit →₀ ℕ) (i : Fin 2) :=
  realProductSingle (L := fun _ : Fin 2 => L) i (base T idx)

theorem pair_coeff (T : Test D) (a b : ℕ) (idx : Unit →₀ ℕ) :
    coefficients (pairLog T a b) idx =
    (a:ℝ) ^ Finsupp.weight (fun _ => 1) idx • side T idx 0 +
    (b:ℝ) ^ Finsupp.weight (fun _ => 1) idx • side T idx 1 := by
  simp only [pairLog, NilpotentLieFiltration.piRealOrbit,
    NilpotentLieFiltration.polynomialOrbitOfLog_log, map_add, Finsupp.add_apply,
    coefficients_map, Fin.sum_univ_two, pairTest, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, LinearMap.restrictScalars_apply]
  change realProductSingle (L := fun _ : Fin 2 => L) 0
      (coefficients (dil T a).orbit.log idx) +
    realProductSingle (L := fun _ : Fin 2 => L) 1
      (coefficients (dil T b).orbit.log idx) = _
  rw [dil_coeff,dil_coeff,map_smul,map_smul]
  rfl

variable {ι : Type} [Fintype ι] (T : Test D)
    (c : Basis ι ℚ (Fin 2 → L)) (w : ι → ℕ)
    (hf : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)

def pairX (ab : ℕ × ℕ) : Sym (pairF D) :=
  ⟨(pairF D).realSymbolOfPolynomial c w hf (fun _ => 1) (pairLog T ab.1 ab.2)⟩

def amplitude (idx : Unit →₀ ℕ) (i : Fin 2) : ℝ :=
  realifyFunctional ψ (((pairF D).gradedPieceProjection c w hf
    (Finsupp.weight (fun _ => 1) idx)).baseChange ℝ (side T idx i))

theorem hdil (idx : Unit →₀ ℕ) (z : ℕ × ℕ) :
    realifyFunctional ψ (coefficients (poly (pairF D) c w hf (pairX T c w hf z)) idx) =
      amplitude T c w hf ψ idx 0 * (z.1:ℝ)^Finsupp.weight (fun _ => 1) idx +
      amplitude T c w hf ψ idx 1 * (z.2:ℝ)^Finsupp.weight (fun _ => 1) idx + 0 := by
  unfold poly pairX
  change realifyFunctional ψ (coefficients ((pairF D).realGradedSymbolPolynomial c w hf
    (fun _ => 1) ((pairF D).realSymbolOfPolynomial c w hf (fun _ => 1)
      (pairLog T z.1 z.2))) idx) = _
  rw [(pairF D).realGradedSymbolPolynomial_coefficient_of_polynomial,
    pair_coeff,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  simp only [smul_eq_mul, amplitude]
  ring

open ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes
def atGrade (k : ℕ) : Unit →₀ ℕ := Finsupp.single () k

def budget (m n : ℕ) (B Q : ℝ) := (m:ℝ) * n * Real.exp B * Q

theorem pair_relation
    (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
    {k : ℕ} (hh : Horizontal ((pairF D).associatedGradedBasis c w hf) w W k ψ)
    (hs : 1 ≤ s) {Q : ℝ}
    (hψ : ∀ i, ∃ z : ℤ, ψ ((pairF D).associatedGradedBasis c w hf i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q)
    {j m : ℕ} {B : ℝ} {S : Pairs}
    (hx : ∀ z ∈ S, (pairF D).SymbolFactorizationIn c w hf (fun _ : Unit => (2:ℝ)^j)
      (pairX T c w hf z) B m W) :
    Relation S k (m * amplitude T c w hf ψ (atGrade k) 0)
      (m * amplitude T c w hf ψ (atGrade k) 1) 0
      (budget m (Fintype.card ι) B Q / (2:ℝ)^(j*k)) := by
  have h := ReciprocalSums.ReturnTimes.scalar_relation (pairF D) c w hf W ψ hh hs hψ (pairX T c w hf)
    (fun _ => by positivity : ∀ _ : Unit, 0 < (2:ℝ)^j) S (atGrade k) hx
    (amplitude T c w hf ψ (atGrade k) 0) (amplitude T c w hf ψ (atGrade k) 1) 0
    (fun z _ => by simpa [atGrade, Finsupp.weight_single] using hdil T c w hf ψ (atGrade k) z)
  rw [mul_zero] at h
  convert h using 1
  simp [budget, atGrade, monomialScale,Finsupp.prod_single_index,pow_mul]
  <;> ring

end ReciprocalSums.Analysis.VerticalCharacters
