import ReciprocalSums.HigherOrderEstimates.Height
import ReciprocalSums.HigherOrderEstimates.Split

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800

section Step

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

def Pure (k : ℕ) (X : Sym F) : Prop :=
  ∀ i, w i ≠ k → ((F.associatedGradedBasis b w hf).baseChange ℝ).repr X.coord i = 0

theorem inv_good (W : LieSubalgebra ℚ F.AssociatedGraded) {k : ℕ} {X : Sym F}
    (hX : Pure F b w hf k X) : ReciprocalSums.Analysis.Factorization.Good F b w hf W k X⁻¹ := by
  intro j hj
  let B := (F.associatedGradedBasis b w hf).baseChange ℝ
  have hz : basisGradeProjection B w j X.coord = 0 := by
    apply B.repr.injective
    ext i
    rw [basisGradeProjection_repr,map_zero,Finsupp.zero_apply]
    split_ifs with h
    · exact hX i (by omega)
    · rfl
  change basisGradeProjection B w j (-X.coord) ∈ realificationLieSubalgebra W
  rw [map_neg,hz,neg_zero]
  exact (realificationLieSubalgebra W).zero_mem

theorem slow_of_coords {A M : ℝ} (E : Sym F)
    (h : ∀ i, |((F.associatedGradedBasis b w hf).baseChange ℝ).repr E.coord i| ≤ M/A^(w i)) :
    F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => A) M E := by
  rintro ⟨⟨α,i⟩,hi⟩
  change Finsupp.weight (fun _ => 1) α = w i at hi
  have he : α = unitMonomial (w i) := by rw [←hi, unitMonomial_weight]
  subst α
  have h1 := h i
  rw [ReciprocalSums.Analysis.Nilmanifolds.associatedGradedBasis_baseChange_repr F b w hf E.coord i] at h1
  have hs : monomialScale (fun _ : Unit => A) (unitMonomial (w i)) = A^(w i) := by
    simp [monomialScale,unitMonomial,Finsupp.prod_single_index]
  dsimp only
  rw [hs]
  exact h1

theorem grid_of_coords {m : ℕ} (R : Sym F)
    (h : ((F.associatedGradedBasis b w hf).baseChange ℝ).equivFun R.coord ∈
      realDenominatorGrid m) :
    F.SymbolRationalGrid b w hf (fun _ => 1) m R := by
  obtain ⟨z,hz⟩ := h
  refine ⟨fun u => z u.val.2, ?_⟩
  funext u
  rcases u with ⟨⟨α,i⟩,hi⟩
  change Finsupp.weight (fun _ => 1) α = w i at hi
  have he : α = unitMonomial (w i) := by rw [←hi, unitMonomial_weight]
  subst α
  have hi' := congrFun hz i
  change (z i:ℝ) = (m:ℝ) * ((F.associatedGradedBasis b w hf).baseChange ℝ).repr R.coord i at hi'
  rw [ReciprocalSums.Analysis.Nilmanifolds.associatedGradedBasis_baseChange_repr F b w hf R.coord i] at hi'
  exact hi'

/-- With the lower layers already in the target Lie subalgebra, BCH brackets
at grade k are harmless modulo it. Neither P nor the row matrix is assumed
to be full rank. -/
theorem corrected_good (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hs : 1 ≤ s) {k : ℕ} (X E R : Sym F)
    (hx : ReciprocalSums.Analysis.Factorization.Good F b w hf W k X) (he : Pure F b w hf k E) (hr : Pure F b w hf k R)
    (h : basisGradeProjection ((F.associatedGradedBasis b w hf).baseChange ℝ) w k
      (X.coord - E.coord - R.coord) ∈ realificationLieSubalgebra W) :
    ReciprocalSums.Analysis.Factorization.Good F b w hf W (k+1) (E⁻¹*X*R⁻¹) := by
  have hE := inv_good F b w hf W he
  have hR := inv_good F b w hf W hr
  have hEX := ReciprocalSums.Analysis.Factorization.good_mul F b w hf W hE hx
  apply ReciprocalSums.Analysis.Factorization.good_next F b w hf W _ (ReciprocalSums.Analysis.Factorization.good_mul F b w hf W hEX hR)
  have h1 := ReciprocalSums.Analysis.Factorization.mul_mod F b w hf W hs hE hx
  have h2 := ReciprocalSums.Analysis.Factorization.mul_mod F b w hf W hs hEX hR
  rw [ReciprocalSums.Analysis.Factorization.grade_eq,ReciprocalSums.Analysis.Factorization.grade_eq,ReciprocalSums.Analysis.Factorization.grade_eq] at h1 h2
  rw [ReciprocalSums.Analysis.Factorization.grade_eq]
  have hea : (E⁻¹).coord = -E.coord := rfl
  have hra : (R⁻¹).coord = -R.coord := rfl
  rw [hea,map_neg] at h1
  rw [hra,map_neg] at h2
  rw [map_sub,map_sub] at h
  have hz := (realificationLieSubalgebra W).add_mem
    ((realificationLieSubalgebra W).add_mem h1 h2) h
  convert hz using 1
  abel

end Step

def price (B : ℝ) (n d r l : ℕ) : ℝ :=
  max (sliceCost B n) (max ((r*2+d:ℕ):ℝ) (Real.log l))

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

theorem first_good {k : ℕ} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    (h : ∀ j, ν j < k → (pairF D).associatedGradedBasis c ν hc j ∈ W)
    (X : Sym D.filtration) : ReciprocalSums.Analysis.Factorization.Good D.filtration D.basis w hf (pull D W) k X := by
  refine ReciprocalSums.Analysis.Factorization.initial D.filtration D.basis w hf (pull D W) ?_ X
  intro i hi
  let a := D.filtration.associatedGradedBasis D.basis w hf
  let b := (pairF D).associatedGradedBasis c ν hc
  have haxis (t : Fin 2) : axis D t (a i) ∈ W := by
    rw [←b.sum_repr (axis D t (a i))]
    apply W.toSubmodule.sum_mem
    intro j _
    by_cases e : w i = ν j
    · exact W.toSubmodule.smul_mem _ (h j (e ▸ hi))
    · have hz : b.repr (axis D t (a i)) j = 0 := by
        unfold a b axis
        rw [D.filtration.associatedGradedMap_basis_repr (pairF D) D.basis w hf c ν hc,
          ite_eq_right e]
      rw [hz,zero_smul]
      exact W.zero_mem
  exact ⟨haxis 0,haxis 1⟩

/-- One whole grade of the original symbol can now be repaired using all
synchronized axes, with no extra invertibility or generic position input. -/
theorem repair {k l r : ℕ} {B M H : ℝ}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hH : 0 < H) (hl : 0 < l) (hM : 0 ≤ M)
    (hb : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (hrows : ReciprocalSums.Analysis.Factorization.Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height B (Fintype.card ι)))
    (X : Sym D.filtration)
    (hX : ReciprocalSums.Analysis.Factorization.Good D.filtration D.basis w hf (pull D W) k X)
    (hclose : ∀ a : Fin r × Fin 2, ∃ z : ℤ, |(l:ℝ)*
      realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ a.1) k a.2)
        (coefficients (poly D.filtration D.basis w hf X) (atGrade k)) - z| ≤ M/H^k) :
    let p := price B (Fintype.card ι) d r l
    ∃ (m : ℕ) (E R : Sym D.filtration),
      0 < m ∧ (m:ℝ) ≤ Real.exp ((p+2)^36) ∧ l ∣ m ∧
      Pure D.filtration D.basis w hf k E ∧ Pure D.filtration D.basis w hf k R ∧
      D.filtration.SymbolSlowBound D.basis w hf (fun _ => 1) (fun _ => H)
        (Real.exp ((p+2)^18) * (M/l)) E ∧
      D.filtration.SymbolRationalGrid D.basis w hf (fun _ => 1) m R ∧
      ReciprocalSums.Analysis.Factorization.Good D.filtration D.basis w hf (pull D W) (k+1) (E⁻¹*X*R⁻¹) := by
  intro p
  let a := D.filtration.associatedGradedBasis D.basis w hf
  let f := fun i : Fin r × Fin 2 => ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ i.1) k i.2
  have hslice : sliceCost B (Fintype.card ι) ≤ p := le_max_left _ _
  have hdim : ((r*2+d:ℕ):ℝ) ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hlog : Real.log l ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  have hin : (Fintype.card (Fin r × Fin 2):ℝ) ≤ p := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hdim
  have hout : (Fintype.card (Fin d):ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hdim
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hdim
  have hlp : (l:ℝ) ≤ Real.exp p := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < l)).mp hlog
  have hblock : ∀ i j, w j ≠ k → f i (a j) = 0 := by
    intro i j hj
    unfold f a ReciprocalSums.FactorizationKernel.slice
    rw [Basis.constr_basis,ite_eq_right hj]
  obtain ⟨m,e,r',hm,hmp,hlm,hsupp,he,hr,hzero⟩ :=
    whole_vectors a w k f hblock hp hin hout
      (fun i j => (slices_height w hf c ν hc hb hrows k i j).trans hslice)
      hl hlp hM hH (coefficients (poly D.filtration D.basis w hf X) (atGrade k)) hclose
  let E : Sym D.filtration := ⟨e⟩
  let R : Sym D.filtration := ⟨r'⟩
  have pureE : Pure D.filtration D.basis w hf k E := fun i hi => (hsupp i hi).1
  have pureR : Pure D.filtration D.basis w hf k R := fun i hi => (hsupp i hi).2
  refine ⟨m,E,R,hm,hmp,hlm,pureE,pureR,
    slow_of_coords D.filtration D.basis w hf E he,
    grid_of_coords D.filtration D.basis w hf R hr,
    corrected_good D.filtration D.basis w hf (pull D W) hs X E R hX pureE pureR ?_⟩
  have hw := (pull_rows w hf c ν hc hrows k _).mpr hzero
  rw [ReciprocalSums.Analysis.Factorization.grade_eq,map_sub,map_sub,ReciprocalSums.Analysis.Factorization.proj_id] at hw
  rw [map_sub,map_sub]
  exact hw

end ReciprocalSums.Diophantine.High
