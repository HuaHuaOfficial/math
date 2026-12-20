import ReciprocalSums.Analysis.Factorization.Joined
import ReciprocalSums.Analysis.Factorization.Room
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset Filter
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5400

theorem typeI (R A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ), ∀ B : ℝ, s ≤ R → B ≤ envelope R A C H →
    (d:ℝ) ≤ envelope R A C H → GradeI T ω hω η H B →
    ∃ i k m : ℕ, 1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      i ≤ Nat.log 2 H.sqrt ∧
      let X := budget m d B (height B d)
      let Q := rate k ⌈2*Real.exp B⌉₊
      ReciprocalSums.FactorizationKernel.HasKernelFactorization ω hω T H (((Q^k:ℕ):ℝ)*X) (Q^k*m*⌈height B d⌉₊) := by
  filter_upwards [eventual_room R A C] with H h
  intro L _ _ s d _ _ _ _ D T ω hω η B hs hB hd hg
  obtain ⟨i,k,m,hk,hks,hm,hm',hi,hf⟩ :=
    ReciprocalSums.FactorizationKernel.gradeI_kernel T ω hω η (by have := h.1; omega) hg
  exact ⟨i,k,m,hk,hks,hm,hm',hi,hf ((h.2 k hk (hks.trans hs) B d m _ hB hd hm' le_rfl).1 i hi)⟩

theorem typeII (R A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ), ∀ p B : ℝ, s ≤ R → B ≤ envelope R A C H →
    (finrank ℚ (Fin 2 → L):ℝ) ≤ envelope R A C H → GradeII T η p H B →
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
      (∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
          ∀ i, ∀ v ∈ ({α i, β i} : Finset ℝ), ∃ a : ℤ,
            |(q:ℝ)*v-a| ≤ (Q:ℝ)^(r*2+1)*(2^k*X)/(H:ℝ)^k) := by
  filter_upwards [eventual_room R A C] with H h
  intro L _ _ s d _ _ _ _ D T ω hω η p B hs hB hn' hg n
  obtain ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,hu,htop,hrows,hfac,hd,hr⟩ :=
    gradeII_common T ω hω η hg
  have hD : ⌈Real.exp B⌉₊ ≤ ⌈2*Real.exp B⌉₊ := Nat.ceil_mono (by linarith [Real.exp_pos B])
  obtain ⟨hl,ht⟩ := (h.2 k hk (hks.trans hs) B n m _ hB hn' hm' hD).2 j hj hn
  exact ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,hk,hks,hm,hm',hj,hn,he,hh,hgW,hu,htop,hrows,hfac,hd,
    hr.1,hr.2.1,hr.2.2 hl ht⟩

end ReciprocalSums.Analysis.Factorization
