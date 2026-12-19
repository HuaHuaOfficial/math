import ReciprocalSums.HigherOrderEstimates.Height

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800


/-- The full two-axis preimage is the kernel of a rational matrix with
2r rows. Build a bounded family of d generators directly from a projection;
its cost does not depend on rank or on a non-vanishing minor supplied by
the caller. -/
theorem bounded_subspace {α β V : Type*} [Fintype α] [Fintype β]
    [AddCommGroup V] [Module ℚ V] (a : Basis β ℚ V) (W : Submodule ℚ V)
    (f : α → V →ₗ[ℚ] ℚ) (hker : ∀ x, x ∈ W ↔ ∀ i, f i x = 0)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card α:ℝ) ≤ p)
    (he : ∀ i j, rationalLogHeight (f i (a j)) ≤ p) :
    ∃ u : β → V, Submodule.span ℚ (Set.range u) = W ∧
      ∀ i j, rationalLogHeight (a.repr (u i) j) ≤ (p+2)^7 := by
  let A : Matrix α β ℚ := Matrix.of fun i j => f i (a j)
  let J := a.equivFun
  have ha (x : V) (i : α) : A.mulVecLin (J x) i = f i x := by
    change (∑ j, f i (a j) * a.repr x j) = f i x
    conv_rhs => rw [←a.sum_repr x,map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
  let H := ⌊Real.exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp hp)
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    obtain ⟨hx,hy⟩ := (rationalLogHeight_le_iff _ _).mp (he i j)
    exact ⟨Nat.le_floor hx,Nat.le_floor hy⟩
  obtain ⟨r,hr,P,hP,hPH⟩ := exists_bounded_kernel_projection A hH hA
  refine ⟨J.symm.toLinearMap ∘ P.col,?_,?_⟩
  · rw [Set.range_comp,← Submodule.map_span,← Matrix.range_mulVecLin,hP]
    ext x
    rw [hker, Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      change f i (J.symm y) = 0
      rw [← ha, J.apply_symm_apply, LinearMap.mem_ker.mp hy]
      rfl
    · intro hx
      refine ⟨J x,LinearMap.mem_ker.mpr ?_,J.symm_apply_apply x⟩
      funext i
      exact (ha x i).trans (hx i)
  · intro i j
    change rationalLogHeight (J (J.symm (P.col i)) j) ≤ _
    rw [J.apply_symm_apply]
    exact rationalLogHeight_le_of_height (hPH j i)
      (rationalKernelHeight_le_budget r H hp ((Nat.cast_le.mpr hr).trans hd)
        (Nat.floor_le (Real.exp_pos _).le))

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


def spanCost (B : ℝ) (n r : ℕ) := (max (sliceCost B n) ((r*2:ℕ):ℝ) + 2)^7

theorem pull_span {B : ℝ}
    (he : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    {r : ℕ} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ}
    (hrows : ReciprocalSums.Analysis.Factorization.Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height B (Fintype.card ι))) :
    ∃ u : Fin d → D.filtration.AssociatedGraded,
      Submodule.span ℚ (Set.range u) = (pull D W).toSubmodule ∧
      ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hf).repr
        (u i) j) ≤ spanCost B (Fintype.card ι) r := by
  let a := D.filtration.associatedGradedBasis D.basis w hf
  let f := fun i : Fin r × Fin 2 => (χ i.1).comp (axis D i.2).toLinearMap
  have hker (x) : x ∈ (pull D W).toSubmodule ↔ ∀ i, f i x = 0 := by
    constructor
    · intro h
      rintro ⟨i,t⟩
      fin_cases t
      · exact (hrows.2.2.1 _).mp h.1 i
      · exact (hrows.2.2.1 _).mp h.2 i
    · intro h
      exact ⟨(hrows.2.2.1 _).mpr fun i => h (i,0),(hrows.2.2.1 _).mpr fun i => h (i,1)⟩
  apply bounded_subspace a _ f hker (p := max (sliceCost B (Fintype.card ι)) ((r*2:ℕ):ℝ))
    ((Nat.cast_nonneg (r*2)).trans (le_max_right _ _))
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_max_right _ _
  · intro i j
    have hh := slices_height w hf c ν hc he hrows (w j) i j
    rw [slice_eq,LinearMap.comp_apply,proj_basis,if_pos rfl] at hh
    exact hh.trans (le_max_left _ _)

end ReciprocalSums.Diophantine.High
