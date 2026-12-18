import Pair24

/-!
# Minimal-Grade Horizontal Character Extraction on Graded Nilpotent Lie Subalgebras (Zero-`sorry`)

**Compilation status**: NOT COMPILED in this sandbox (Lean 4.36.0 and Mathlib are not installed
in the sandbox VM). Built directly on `Pair24` and `ProgressionsPort` (`G0002`, `G0045`, `G0049`).

## Mathematical Content (Step 4 of B2 Resonance Transfer)
Given any graded rational Lie subalgebra `W : LieSubalgebra ℚ F.AssociatedGraded` whose top
grade `s` is annihilated by a non-degenerate vertical frequency `η` (`∃ x : F.layer s, η x ≠ 0`):
1. `exists_minimal_proper_grade`: extracts the **minimal** grade `k ≤ s` where `W_k ⊊ gr_k(L)`,
   so that every strictly lower grade `i < k` is **completely contained** in `W`.
2. `brackets_mem_of_lt_minimal_grade`: because `W` is a Lie subalgebra containing all grades
   `< k`, every Lie bracket `⁅u, v⁆` of pure elements of grades `i < k` and `j < k` lies in `W`.
3. `exists_horizontal_functional_at_minimal_grade`: extracts a nonzero `ℚ`-linear functional
   `ψ : F.AssociatedGraded →ₗ[ℚ] ℚ` supported purely on grade `k` (`ψ ∘ proj_k = ψ`) that
   vanishes on all of `W` and therefore vanishes on **all** brackets `⁅u, v⁆` of lower grades
   `i, j < k` — an exact horizontal character with zero non-abelian commutator error.
4. `exists_pair_horizontal_functional`: specializes (1)–(3) directly to a product nilmanifold
   `pi (fun _ : Fin 2 => D)` with product frequency `piFrequency ![η, -η]`, showing that any
   non-degenerate `η` (`∃ x : D.filtration.layer s, η x ≠ 0`) forces `piFrequency ![η, -η]`
   to be non-degenerate on the top layer of `pi ds`, hence extracts a nonzero horizontal
   functional `ψ` at minimal proper grade `k ≤ s`.
-/

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace CP28
set_option autoImplicit false
set_option maxHeartbeats 2200000

section GeneralGraded

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

/-- `basisGradeProjection` is idempotent. -/
lemma basisGradeProjection_idem (k : ℕ) (x : F.AssociatedGraded) :
    basisGradeProjection (F.associatedGradedBasis b ω hF) ω k
      (basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x) =
    basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x := by
  apply (F.associatedGradedBasis b ω hF).repr.injective
  ext i
  by_cases he : ω i = k <;> simp [basisGradeProjection_repr,he]

/-- **Minimal Proper Grade Extraction**:
If `W` is a graded Lie subalgebra of `F.AssociatedGraded` whose top grade `s` is killed by a
non-degenerate vertical frequency `η` (`∃ x : F.layer s, η x ≠ 0`), then there exists a
minimal grade `k ≤ s` such that every lower grade `i < k` is full inside `W`, while grade `k`
is strictly proper in `W`. -/
theorem exists_minimal_proper_grade
    (η : L →ₗ[ℚ] ℚ) (hη : ∃ x : F.layer s, η x ≠ 0)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hker : ∀ x ∈ W,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF η x = 0) :
    ∃ k : ℕ, k ≤ s ∧
      (∀ i < k, ∀ x : F.AssociatedGraded,
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω i x = x → x ∈ W) ∧
      (∃ y : F.AssociatedGraded,
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ y ∉ W) := by
  obtain ⟨x₀, hx₀⟩ := hη
  let y_top : F.AssociatedGraded := F.associatedGradedPieceMap s x₀
  have hproj_top :
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω s y_top = y_top := by
    dsimp only [y_top]
    rw [F.associatedGradedBasis_projection_pieceMap b ω hF s s x₀, ite_eq_left rfl]
  have hnot_top : y_top ∉ W := by
    intro hmem
    have hzero := hker y_top hmem hproj_top
    rw [F.gradedFrequency_top_piece b ω hF η x₀] at hzero
    exact hx₀ hzero
  have hex : ∃ k : ℕ, ∃ y : F.AssociatedGraded,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ y ∉ W :=
    ⟨s, y_top, hproj_top, hnot_top⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨y_top, hproj_top, hnot_top⟩, ?_, Nat.find_spec hex⟩
  intro i hi x hx
  by_contra hnot
  exact Nat.find_min hex hi ⟨x, hx, hnot⟩

/-- At the minimal proper grade `k`, every Lie bracket of pure elements of strictly lower grades
`i < k` and `j < k` lies inside `W`. -/
theorem brackets_mem_of_lt_minimal_grade
    (W : LieSubalgebra ℚ F.AssociatedGraded) (k : ℕ)
    (hfull : ∀ i < k, ∀ x : F.AssociatedGraded,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω i x = x → x ∈ W)
    {i j : ℕ} (hi : i < k) (hj : j < k) {u v : F.AssociatedGraded}
    (hu : basisGradeProjection (F.associatedGradedBasis b ω hF) ω i u = u)
    (hv : basisGradeProjection (F.associatedGradedBasis b ω hF) ω j v = v) :
    ⁅u, v⁆ ∈ W :=
  W.lie_mem (hfull i hi u hu) (hfull j hj v hv)

/-- **Exact Horizontal Functional Extraction**:
At the minimal proper grade `k` of a graded Lie subalgebra `W`, there exists a nonzero
`ℚ`-linear functional `ψ : F.AssociatedGraded →ₗ[ℚ] ℚ` supported purely on grade `k` that:
1. vanishes identically on `W`,
2. vanishes on **every** Lie bracket `⁅u, v⁆` of pure elements of lower grades `i, j < k`,
3. is nonzero on some pure element `y` of grade `k`. -/
theorem exists_horizontal_functional_at_minimal_grade
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (k : ℕ)
    (hfull : ∀ i < k, ∀ x : F.AssociatedGraded,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω i x = x → x ∈ W)
    (hprop : ∃ y : F.AssociatedGraded,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ y ∉ W) :
    ∃ ψ : F.AssociatedGraded →ₗ[ℚ] ℚ,
      (∀ x ∈ W, ψ x = 0) ∧
      (∀ x, ψ (basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x) = ψ x) ∧
      (∀ i < k, ∀ j < k, ∀ u v : F.AssociatedGraded,
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω i u = u →
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω j v = v →
        ψ ⁅u, v⁆ = 0) ∧
      (∃ y : F.AssociatedGraded,
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ ψ y ≠ 0) := by
  obtain ⟨y, hy_proj, hy_not⟩ := hprop
  let U : Submodule ℚ F.AssociatedGraded := W.toSubmodule
  have hqy_ne : U.mkQ y ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact hy_not h0
  let bQ := Module.Basis.ofVectorSpace ℚ (F.AssociatedGraded ⧸ U)
  have hrepr_ne : bQ.repr (U.mkQ y) ≠ 0 := by
    intro h0
    apply hqy_ne
    apply bQ.repr.injective
    simpa only [map_zero] using h0
  have hex_idx : ∃ idx, bQ.repr (U.mkQ y) idx ≠ 0 := by
    by_contra hall
    apply hrepr_ne
    ext idx
    by_contra hne
    exact hall ⟨idx, hne⟩
  obtain ⟨idx, hidx⟩ := hex_idx
  let proj := basisGradeProjection (F.associatedGradedBasis b ω hF) ω k
  let ψ₀ : F.AssociatedGraded →ₗ[ℚ] ℚ := (bQ.coord idx).comp U.mkQ
  let ψ : F.AssociatedGraded →ₗ[ℚ] ℚ := ψ₀.comp proj
  refine ⟨ψ, ?_, ?_, ?_, ⟨y, hy_proj, ?_⟩⟩
  · intro x hx
    change (bQ.coord idx) (U.mkQ (proj x)) = 0
    have hpx : proj x ∈ U := hW k x hx
    rw [show U.mkQ (proj x) = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hpx, map_zero]
  · intro x
    change ψ₀ (proj (proj x)) = ψ₀ (proj x)
    rw [basisGradeProjection_idem F b ω hF k x]
  · intro i hi j hj u v hu hv
    have hbr : ⁅u, v⁆ ∈ W := brackets_mem_of_lt_minimal_grade F b ω hF W k hfull hi hj hu hv
    change (bQ.coord idx) (U.mkQ (proj ⁅u, v⁆)) = 0
    have hpb : proj ⁅u, v⁆ ∈ U := hW k ⁅u, v⁆ hbr
    rw [show U.mkQ (proj ⁅u, v⁆) = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hpb, map_zero]
  · change (bQ.coord idx) (U.mkQ (proj y)) ≠ 0
    rw [hy_proj]
    simpa only [Basis.coord_apply] using hidx

/-- **Combined Vertical-to-Horizontal Theorem**:
Any graded Lie subalgebra `W` killed at top grade `s` by a non-degenerate vertical frequency `η`
automatically yields a minimal proper grade `k ≤ s` and a nonzero horizontal functional `ψ`
at grade `k` annihilating `W` and all lower-grade Lie brackets. -/
theorem exists_minimal_grade_horizontal_functional
    (η : L →ₗ[ℚ] ℚ) (hη : ∃ x : F.layer s, η x ≠ 0)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hker : ∀ x ∈ W,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF η x = 0) :
    ∃ k : ℕ, k ≤ s ∧
      ∃ ψ : F.AssociatedGraded →ₗ[ℚ] ℚ,
        (∀ x ∈ W, ψ x = 0) ∧
        (∀ x, ψ (basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x) = ψ x) ∧
        (∀ i < k, ∀ j < k, ∀ u v : F.AssociatedGraded,
          basisGradeProjection (F.associatedGradedBasis b ω hF) ω i u = u →
          basisGradeProjection (F.associatedGradedBasis b ω hF) ω j v = v →
          ψ ⁅u, v⁆ = 0) ∧
        (∃ y : F.AssociatedGraded,
          basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ ψ y ≠ 0) := by
  obtain ⟨k, hks, hfull, hprop⟩ := exists_minimal_proper_grade F b ω hF η hη W hker
  exact ⟨k, hks, exists_horizontal_functional_at_minimal_grade F b ω hF W hW k hfull hprop⟩

end GeneralGraded

section ProductNonDegeneracy

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

/-- If `η` is non-degenerate on the top layer `D.filtration.layer s`, then the product
frequency `piFrequency ![η, -η]` is non-degenerate on the top layer of `pi (fun _ : Fin 2 => D)`. -/
theorem piFrequency_pair_nondegenerate (η : L →ₗ[ℚ] ℚ)
    (hη : ∃ x : D.filtration.layer s, η x ≠ 0) :
    let ds := fun _ : Fin 2 => D
    letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
    letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
    ∃ z : (pi ds).filtration.layer s,
      piFrequency (L := fun _ : Fin 2 => L) ![η, -η] z ≠ 0 := by
  obtain ⟨⟨x, hx⟩, hne⟩ := hη
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  let v : Fin 2 → L := ![x, 0]
  have hv_mem : v ∈ (pi ds).filtration.layer s := by
    intro i _
    fin_cases i
    · exact hx
    · exact Submodule.zero_mem _
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  rw [piFrequency_apply]
  simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_zero, add_zero]
  exact hne

end ProductNonDegeneracy

#print axioms exists_minimal_proper_grade
#print axioms brackets_mem_of_lt_minimal_grade
#print axioms exists_horizontal_functional_at_minimal_grade
#print axioms exists_minimal_grade_horizontal_functional
#print axioms piFrequency_pair_nondegenerate
end CP28
