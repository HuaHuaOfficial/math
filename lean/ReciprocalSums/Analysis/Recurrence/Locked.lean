import ReciprocalSums.Analysis.Factorization.Geometry
import ReciprocalSums.Analysis.Recurrence.Integral
open ReciprocalSums.SynchronizedFactors
open ReciprocalSums.Analysis.CorrelationEstimates
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-! ### Synchronized dense Type-I and Type-II factorization predicates -/

section SyncDefs
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {k d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L k d}

/- Adapted directly from the synchronized factorization and fixed-basis transfer lemmas.
The new character is attached to the same W and the same synchronized data. -/
def GradeI (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (H : ℕ) (B : ℝ) : Prop :=
  ∃ (i : ℕ) (S : Finset ℕ) (m : ℕ)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (u : Fin d → D.filtration.AssociatedGraded),
    i ≤ Nat.log 2 H.sqrt ∧
    S ⊆ Ioc 0 H.sqrt ∧
    (∀ a ∈ S, 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)) ∧
    (2 ^ i : ℝ) * Real.exp (-B) ≤ (S.card : ℝ) ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp B ∧
    Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hf) ω W.toSubmodule ∧
    (∀ x y, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hf).repr (u x) y) ≤ B) ∧
    (∀ x ∈ W, basisGradeProjection (D.filtration.associatedGradedBasis D.basis ω hf) ω k x = x →
      D.filtration.gradedFrequency D.basis ω hf η x = 0) ∧
    Character (D.filtration.associatedGradedBasis D.basis ω hf) ω W k (max B (Fintype.card (Fin d) : ℝ)) ∧
    ∀ a ∈ S, D.filtration.SymbolFactorizationIn D.basis ω hf
      (fun _ : Unit => (H : ℝ) / (2 ^ (i + 1) : ℝ)) ((dil T a).symbol D.basis ω hf) B m W

def GradeII (T : Test D) (η : L →ₗ[ℚ] ℚ) (p : ℝ) (H : ℕ) (B : ℝ) : Prop :=
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  let V := H.sqrt.sqrt
  ∃ (j : ℕ) (S : Finset (ℕ × ℕ))
    (c : Basis (Fin (finrank ℚ (Fin 2 → L))) ℚ (Fin 2 → L))
    (ν : Fin (finrank ℚ (Fin 2 → L)) → ℕ)
    (hC : ∀ l, (pi ds).filtration.layer l = Submodule.span ℚ (c '' {i | l ≤ ν i}))
    (m : ℕ)
    (W : LieSubalgebra ℚ (pi ds).filtration.AssociatedGraded)
    (u : Fin (finrank ℚ (Fin 2 → L)) → (pi ds).filtration.AssociatedGraded),
    j ≤ Nat.log 2 H ∧
    V + 1 < 2 ^ (j + 1) ∧
    V < H / 2 ^ j ∧
    (∀ ab ∈ S, ab.1 ∈ Ioc V (H / 2 ^ j) ∧ ab.2 ∈ Ioc V (H / 2 ^ j) ∧ ab.1 ≠ ab.2) ∧
    ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-B) ≤ (S.card : ℝ) ∧
    (∀ x y, rationalLogHeight ((pi ds).basis.repr (c x) y) ≤ B) ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp B ∧
    Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
    BasisGradedSubmodule ((pi ds).filtration.associatedGradedBasis c ν hC) ν W.toSubmodule ∧
    (∀ x y, rationalLogHeight (((pi ds).filtration.associatedGradedBasis c ν hC).repr (u x) y) ≤ B) ∧
    (∀ x ∈ W, basisGradeProjection ((pi ds).filtration.associatedGradedBasis c ν hC) ν k x = x →
      (pi ds).filtration.gradedFrequency c ν hC (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) x = 0) ∧
    Character ((pi ds).filtration.associatedGradedBasis c ν hC) ν W k
      (max B (Fintype.card (Fin (finrank ℚ (Fin 2 → L))) : ℝ)) ∧
    ∀ ab ∈ S, ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
      (∀ x, U.eval x = ∏ t, (pairTest T ab.1 ab.2 t).eval x) ∧
      U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
        (fun i => (pairTest T ab.1 ab.2 i).orbit) ∧
      Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
      (pi ds).filtration.SymbolFactorizationIn c ν hC
        (fun _ : Unit => (2 ^ j : ℝ)) (U.symbol c ν hC) B m W


theorem from_I (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) {H : ℕ} {B : ℝ} (hn : ∃ x ∈ D.filtration.layer k, η x ≠ 0)
    (h : SyncTypeI T ω hf η H B) : GradeI T ω hf η H B := by
  obtain ⟨i,S,m,W,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h
  exact ⟨i,S,m,W,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,
    character D.filtration D.basis ω hf W u h₇ h₈ h₉ η hn h₁₀,h₁₁⟩

theorem from_II (T : Test D) (η : L →ₗ[ℚ] ℚ) {p : ℝ} {H : ℕ} {B : ℝ}
    (hn : ∃ x ∈ D.filtration.layer k, η x ≠ 0)
    (h : LockedTypeII T η p H B) : GradeII T η p H B := by
  let ds := fun _ : Fin 2 => D
  obtain ⟨j,S,c,ν,hC,m,W,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := h
  refine ⟨j,S,c,ν,hC,m,W,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,?_,h₁₃⟩
  apply character (pi ds).filtration c ν hC W u h₉ h₁₀ h₁₁
    (piFrequency (L:=fun _ : Fin 2 => L) ![η,-η]) _ h₁₂
  obtain ⟨x,hx,hη⟩ := hn
  refine ⟨![x,0],?_,?_⟩
  · apply (NilpotentLieFiltration.mem_pi_layer (fun i => (ds i).filtration) k _).mpr
    intro i
    fin_cases i
    · exact hx
    · exact Submodule.zero_mem _
  · simpa [piFrequency_apply,Fin.sum_univ_two] using hη
end SyncDefs

def GradeRemaining : Prop :=
  let C := fun r => exponent r (reducedVertical r)
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (k : ℕ) (hk2 : 2 ≤ k), k ≤ r →
      ∀ (g : ZMod (6 * H + 1) → ℂ)
        (M : NativeCyclicModel k (6 * H + 1) (loss r A (C r) H) g)
        (ω : Fin M.dim → ℕ)
        (hf : ∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i}))
        (η : M.L →ₗ[ℚ] ℚ),
        (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ loss r A (C r) H) →
        Vert M.test η →
        (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup k →
          z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
        (∃ x ∈ M.model.filtration.layer k, η x ≠ 0) →
        Oscillates H (loss r A (C r) H) g →
        (let B := (loss r A (C r) H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2
         GradeI M.test ω hf η H B ∨ GradeII M.test η (2 * loss r A (C r) H + 2) H B) →
        ‖pair H (against g)‖ < cost r A (C r) H / 2


theorem locked (h : GradeRemaining) : ReciprocalSums.SynchronizedFactors.LockedRemaining := by
  intro r hr A
  filter_upwards [h r hr A] with H hh
  intro k hk hkr g M ω hf η hη hv hint hne ho he
  apply hh k hk hkr g M ω hf η hη hv hint hne ho
  rcases he with hI | hII
  · exact Or.inl (from_I M.test ω hf η hne hI)
  · exact Or.inr (from_II M.test η hne hII)

theorem full (geo : ReciprocalSums.Analysis.Nilmanifolds.Gap) (h : GradeRemaining) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.SynchronizedFactors.full_locked geo (locked h)
end ReciprocalSums.JointRecurrence
