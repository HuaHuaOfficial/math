import ReciprocalSums.Analysis.VerticalCharacters.Bridge
open Finset Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace ReciprocalSums.FactorizationKernel
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
  (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ) (k : ℕ)

def slice (t : Fin 2) : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ :=
  (D.filtration.associatedGradedBasis D.basis w hf).constr ℚ fun i =>
    if w i = k then ψ ((pairF D).gradedPieceProjection c ν hc k (Pi.single t (D.basis i))) else 0

include hf in
theorem nondegenerate
    (hne : ∃ r, ν r = k ∧ ψ ((pairF D).associatedGradedBasis c ν hc r) ≠ 0) :
    ∃ (t : Fin 2) (i : Fin d), w i = k ∧
      slice w hf c ν hc ψ k t (D.filtration.associatedGradedBasis D.basis w hf i) ≠ 0 := by
  obtain ⟨r,hr,hne⟩ := hne
  have hcr : c r ∈ (pairF D).layer k := by
    rw [hc k]
    exact Submodule.subset_span ⟨r,hr.ge,rfl⟩
  let f := ψ.comp ((pairF D).gradedPieceProjection c ν hc k)
  have hval : f (c r) ≠ 0 := by
    have h1 := (pairF D).gradedPieceProjection_eq_pieceMap c ν hc k ⟨c r,hcr⟩
    change (pairF D).gradedPieceProjection c ν hc k (c r) = _ at h1
    rw [LinearMap.comp_apply,h1,(pairF D).associatedGradedPieceMap_basis c ν hc k r hr.ge hr.symm]
    exact hne
  by_contra! hall
  apply hval
  have hexp : c r = ∑ t : Fin 2, Pi.single t (c r t) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum]
  apply sum_eq_zero
  intro t _
  let g := f.comp (LinearMap.single ℚ (fun _ : Fin 2 => L) t)
  have hzero : D.filtration.layer k ≤ LinearMap.ker g := by
    rw [hf k]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change k ≤ w i at hi
    change f (Pi.single t (D.basis i)) = 0
    rcases hi.eq_or_lt with h|h
    · have h0 := hall t i h.symm
      unfold slice at h0
      rw [Basis.constr_basis,ite_eq_left h.symm] at h0
      exact h0
    · have hh : Pi.single t (D.basis i) ∈ (pairF D).layer (k+1) := by
        apply (mem_pi_layer (fun _ : Fin 2 => D.filtration) _ _).mpr
        intro u
        by_cases hu : u = t
        · subst u
          rw [Pi.single_eq_same, hf]
          exact Submodule.subset_span ⟨i,h,rfl⟩
        · rw [Pi.single_eq_of_ne hu]
          exact Submodule.zero_mem _
      have h1 := (pairF D).gradedPieceProjection_eq_pieceMap c ν hc k
        ⟨Pi.single t (D.basis i), (pairF D).antitone (Nat.le_succ k) hh⟩
      rw [((pairF D).associatedGradedPieceMap_eq_zero_iff _ _).mpr hh] at h1
      exact (congrArg ψ h1).trans (map_zero ψ)
  exact hzero ((mem_pi_layer (fun _ : Fin 2 => D.filtration) _ _).mp hcr t)
end ReciprocalSums.FactorizationKernel
