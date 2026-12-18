import Link29
import Locked29
import Distance29
import Patch29
import Subtract29
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CP29Return
set_option autoImplicit false
set_option maxHeartbeats 1700000

open OAI.Erdos3 Module CP29Locked VectorPolynomial CP29Strict
open scoped TensorProduct
theorem scalar_relation {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    {k : ℕ} (hh : Horizontal (F.associatedGradedBasis c w hF) w W k ψ)
    (hs : 1 ≤ s) {Q : ℝ}
    (hψ : ∀ i, ∃ z : ℤ, ψ (F.associatedGradedBasis c w hF i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q)
    (X : ℕ × ℕ → Sym F) {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ}
    
    (S : Pairs) (idx : Unit →₀ ℕ)
    (hx : ∀ z ∈ S, F.SymbolFactorizationIn c w hF T (X z) B m W)
    (α β γ : ℝ)
    (hdil : ∀ z ∈ S, realifyFunctional ψ (coefficients (poly F c w hF (X z)) idx) =
      α*(z.1:ℝ)^k + β*(z.2:ℝ)^k + γ) :
    Relation S k ((m:ℝ)*α) ((m:ℝ)*β) ((m:ℝ)*γ)
      (m * ((Fintype.card ι:ℝ) * (Real.exp B / monomialScale T idx * Q))) := by
  intro z hz
  obtain ⟨a,ha⟩ := CP29Locked.near F c w hF W ψ hh hs hψ hT (hx z hz) idx
  rw [hdil z hz] at ha
  exact ⟨a,by convert ha using 2 <;> ring⟩

theorem full (geo : Gap29.PatchGap) (h : CP29Strict.SparseInput ∨ CP29Locked.GradeRemaining) :
    DotsExact.Full := by
  apply Gap29.full_patch geo
  rcases h with h|h
  · exact CP28.high_strict (CP29Strict.to_strict h)
  · exact CP28Sync.high_locked (CP29Locked.locked h)

theorem full_prefix (geo : Gap29.PatchGap) (h : CP29Strict.PrefixInput) : DotsExact.Full :=
  full geo (Or.inl (CP29Strict.sparse_of_prefix_input h))

#print axioms scalar_relation
#print axioms full
#check full
#print axioms full_prefix
end CP29Return
