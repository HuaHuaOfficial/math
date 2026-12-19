import ReciprocalSums.Analysis.Factorization.Family
import ReciprocalSums.Analysis.Factorization.Common
import ReciprocalSums.Analysis.Factorization.Lock
import ReciprocalSums.Analysis.Factorization.Slice
import ReciprocalSums.Analysis.Factorization.Apply
import ReciprocalSums.Analysis.Factorization.Vacuous
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5400

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem gradeII_common (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})) (η : L →ₗ[ℚ] ℚ) {p B : ℝ} {H : ℕ}
    (hg : GradeII T η p H B) :
    let n := finrank ℚ (Fin 2 → L)
    ∃ (j k m : ℕ) (S : Pairs) (c : Basis (Fin n) ℚ (Fin 2 → L)) (w : Fin n → ℕ)
      (hf : ∀ i, (pairF D).layer i = Submodule.span ℚ (c '' {a | i ≤ w a}))
      (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
      (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
      (r : ℕ) (χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      H.sqrt.sqrt + 1 < 2^(j+1) ∧ H.sqrt.sqrt < H/2^j ∧
      (∀ x y, rationalLogHeight ((productFinBasis (fun _ : Fin 2 => D)).repr (c x) y) ≤ B) ∧
      Horizontal ((pairF D).associatedGradedBasis c w hf) w W k ψ ∧
      BasisGradedSubmodule ((pairF D).associatedGradedBasis c w hf) w W.toSubmodule ∧
      (∃ u : Fin n → (pairF D).AssociatedGraded, Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
        ∀ i l, rationalLogHeight (((pairF D).associatedGradedBasis c w hf).repr (u i) l) ≤ B) ∧
      (∀ x ∈ W, basisGradeProjection ((pairF D).associatedGradedBasis c w hf) w s x = x →
        (pairF D).gradedFrequency c w hf (piFrequency (L := fun _ : Fin 2 => L) ![η,-η]) x = 0) ∧
      Rows ((pairF D).associatedGradedBasis c w hf) W.toSubmodule χ (height B n) ∧
      (∀ z ∈ S, (pairF D).SymbolFactorizationIn c w hf (fun _ : Unit => (2:ℝ)^j)
        (pairX T c w hf z) B m W) ∧
      ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ) ∧
      let X := budget m n B (height B n)
      let Q := rate k ⌈Real.exp B⌉₊
      let α := fun i => m * amplitude T c w hf (χ i) (atGrade k) 0
      let β := fun i => m * amplitude T c w hf (χ i) (atGrade k) 1
      (∃ (i : Fin r) (t : Fin 2) (l : Fin d), ω l = k ∧
        ReciprocalSums.FactorizationKernel.slice ω hω c w hf (χ i) k t (D.filtration.associatedGradedBasis D.basis ω hω l) ≠ 0) ∧
      (∀ i, Relation S k (α i) (β i) 0 (X/(2:ℝ)^(j*k))) ∧
      (Q ≤ H/2^j → (Q:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1 →
        ∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
          ∀ i, ∀ v ∈ ({α i, β i} : Finset ℝ), ∃ a : ℤ,
            |(q:ℝ)*v-a| ≤ (Q:ℝ)^(r*2+1)*(2^k*X)/(H:ℝ)^k) := by
  intro n
  obtain ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,hu,htop,hrows,hfac,hd,hr⟩ :=
    gradeII_rows T η hg
  refine ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,hu,htop,hrows,hfac,hd,?_⟩
  intro X Q α β
  refine ⟨?_,fun i => (hr i).1,?_⟩
  · obtain ⟨l,hl,hψ⟩ := hh.1
    have hex : ∃ i, χ i ((pairF D).associatedGradedBasis c w hf l) ≠ 0 := by
      by_contra! h
      exact hψ (hh.2.2.2.1 _ ((hrows.2.2.1 _).mpr h))
    obtain ⟨i,hi⟩ := hex
    exact ⟨i, ReciprocalSums.FactorizationKernel.nondegenerate ω hω c w hf (χ i) k ⟨l,hl,hi⟩⟩
  · intro h1 h2
    exact common_pair (by unfold X budget height; positivity) α β
      (fun i => (hr i).2 h1 h2)

end ReciprocalSums.Analysis.Factorization
