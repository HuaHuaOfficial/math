import ReciprocalSums.Analysis.Factorization.Peel
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration Module Finset VectorPolynomial ReciprocalSums.JointRecurrence
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem grade_eq (x : Sym F) (k : ℕ) :
    coefficients (poly F c w hf x) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) =
    basisGradeProjection ((F.associatedGradedBasis c w hf).baseChange ℝ) w k x.coord := by
  apply ((F.associatedGradedBasis c w hf).baseChange ℝ).repr.injective
  ext i
  rw [basisGradeProjection_repr]
  unfold poly
  by_cases hi : w i = k
  · rw [ite_eq_left hi, ReciprocalSums.Analysis.Nilmanifolds.associatedGradedBasis_baseChange_repr F c w hf x.coord i]
    subst k
    exact F.realGradedSymbolPolynomial_coordinate c w hf (fun _ => 1) x.coord
      ⟨(unitMonomial (w i),i), weight_unitMonomial (w i)⟩
  · rw [ite_eq_right hi]
    exact F.realGradedSymbolPolynomial_coordinate_of_ne c w hf _ _ _ _ (by
      simpa [ReciprocalSums.Analysis.VerticalCharacters.atGrade,Finsupp.weight_single] using Ne.symm hi)

def Good (k : ℕ) (x : Sym F) :=
  Low ((F.associatedGradedBasis c w hf).baseChange ℝ) w (realificationLieSubalgebra W) k x.coord

theorem middle {P : Sym F} (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra c w hf (fun _ : Unit => 1) W)) (k : ℕ) :
    Good F c w hf W k P := by
  intro i _
  rw [←grade_eq F c w hf P i]
  exact (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients c w hf _ W _).mp hP _

theorem good_mul {k : ℕ} {x y : Sym F} (hx : Good F c w hf W k x)
    (hy : Good F c w hf W k y) : Good F c w hf W k (x*y) := by
  let K := lower ((F.associatedGradedBasis c w hf).baseChange ℝ) w
    (realificationLieSubalgebra W) k (F.adaptedBasis_weight_pos c w hf)
    (F.realAssociatedGradedBasis_homogeneous_brackets c w hf)
  exact lieBCH_mem K s (show x.coord ∈ K from hx) (show y.coord ∈ K from hy)

theorem mul_mod {k : ℕ} (hs : 1 ≤ s) {x y : Sym F}
    (hx : Good F c w hf W k x) (hy : Good F c w hf W k y) :
    coefficients (poly F c w hf (x*y)) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) -
      coefficients (poly F c w hf x) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) -
      coefficients (poly F c w hf y) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) ∈ realificationLieSubalgebra W := by
  rw [grade_eq, grade_eq, grade_eq, ←map_sub, ←map_sub]
  exact bch_mod _ _ _ _ (F.adaptedBasis_weight_pos c w hf)
    (F.realAssociatedGradedBasis_homogeneous_brackets c w hf) hs hx hy

variable (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)

theorem factor {k : ℕ} (hχ : ∀ x ∈ W, ψ x = 0) (hs : 1 ≤ s) (E P R : Sym F)
    (he : Good F c w hf W k E) (hr : Good F c w hf W k R)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra c w hf (fun _ : Unit => 1) W)) :
    realifyFunctional ψ (coefficients (poly F c w hf (E*P*R)) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)) =
      realifyFunctional ψ (coefficients (poly F c w hf E) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)) +
      realifyFunctional ψ (coefficients (poly F c w hf R) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)) := by
  have hk : W.toSubmodule ≤ LinearMap.ker ψ := fun z hz => hχ z hz
  have kill : ∀ z ∈ realificationLieSubalgebra W, realifyFunctional ψ z = 0 :=
    fun z hz => (mem_realified_frequency_kernel_iff _ _).mp (Submodule.baseChange_mono ℝ hk hz)
  have hp := middle F c w hf W hP k
  have a := kill _ (mul_mod F c w hf W hs he hp)
  have b := kill _ (mul_mod F c w hf W hs (good_mul F c w hf W he hp) hr)
  have d := kill _ ((F.mem_real_symbolPointwiseSubalgebra_iff_coefficients c w hf _ W _).mp hP (ReciprocalSums.Analysis.VerticalCharacters.atGrade k))
  simp only [map_sub] at a b
  unfold poly
  unfold poly at a b
  linarith only [a,b,d]

theorem pieces {Q : ℝ}
    (hψ : ∀ i, ∃ z : ℤ, ψ (F.associatedGradedBasis c w hf i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q)
    {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ}
    (E R : Sym F)
    (hE : F.SymbolSlowBound c w hf (fun _ => 1) T (Real.exp B) E)
    (hR : F.SymbolRationalGrid c w hf (fun _ => 1) m R) (α : Unit →₀ ℕ) :
    (∃ a : ℤ, (m:ℝ)*realifyFunctional ψ (coefficients (poly F c w hf R) α) = a) ∧
    |(m:ℝ)*realifyFunctional ψ (coefficients (poly F c w hf E) α)| ≤
         m * ((Fintype.card ι:ℝ) * (Real.exp B / monomialScale T α * Q)) := by
  classical
  let b := F.associatedGradedBasis c w hf
  let x := coefficients (poly F c w hf E) α
  let y := coefficients (poly F c w hf R) α
  choose z hz hb using hψ
  obtain ⟨v,hv⟩ := F.realGradedSymbolPolynomial_rational_coefficients c w hf _ m R hR
  have hgrid (i : ι) : (v (α,i):ℝ) = (m:ℝ)*((b.baseChange ℝ).repr y i) := congrFun hv (α,i)
  have hrat : (m:ℝ) * realifyFunctional ψ y = ((∑ i, v (α,i) * z i : ℤ) : ℝ) := by
    rw [coordinates b ψ z hz,Finset.mul_sum,Int.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul,hgrid,mul_assoc]
  refine ⟨⟨_,hrat⟩,?_⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [coordinates b ψ z hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, Real.exp B / monomialScale T α * Q := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have he := F.realGradedSymbolPolynomial_slow_coefficients c w hf _ T hT
        (Real.exp_pos B).le E hE α i
      have hi : |(z i:ℝ)| ≤ Q := by simpa using hb i
      exact mul_le_mul he hi (abs_nonneg _) ((abs_nonneg _).trans he)
    _ = _ := by simp

/-- Any integral row killing W works. No global vanishing on brackets. -/
theorem near_row {k : ℕ} (hχ : ∀ x ∈ W, ψ x = 0) (hs : 1 ≤ s) {Q : ℝ}
    (hψ : ∀ i, ∃ z : ℤ, ψ (F.associatedGradedBasis c w hf i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q)
    {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ}
    (E P R : Sym F) (he : Good F c w hf W k E) (hr : Good F c w hf W k R)
    (hE : F.SymbolSlowBound c w hf (fun _ => 1) T (Real.exp B) E)
    (hR : F.SymbolRationalGrid c w hf (fun _ => 1) m R)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra c w hf (fun _ : Unit => 1) W)) :
    ∃ a : ℤ, |(m:ℝ)*realifyFunctional ψ
       (coefficients (poly F c w hf (E*P*R)) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)) - a| ≤
         m * ((Fintype.card ι:ℝ) * (Real.exp B / monomialScale T (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) * Q)) := by
  obtain ⟨⟨z,hz⟩,ha⟩ := pieces F c w hf ψ hψ hT E R hE hR (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)
  refine ⟨z,?_⟩
  rw [factor F c w hf W ψ hχ hs E P R he hr hP,mul_add,hz,add_sub_cancel_right]
  exact ha

end ReciprocalSums.Analysis.Factorization
