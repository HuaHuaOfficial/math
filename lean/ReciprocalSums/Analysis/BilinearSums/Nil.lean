import ReciprocalSums.Analysis.BilinearSums.Orbit
open Finset Filter ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer OAI.Erdos3
open scoped Classical TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The unresolved analytic statement on the ordinary integer interval.
The loss and the threshold are those of the previously fixed exponent. -/
def OnOrbit (r A C H : ℕ) : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (d : ℕ)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L r d) (T : D.Niltest (fun _ : Unit => 1)),
    T.normBound ≤ 1 → T.ComplexityLE (loss r A C H) →
    (letI := D.metricSpace
     Separated H (loss r A C H) (orbitPoint T)) →
    ‖pair H (fun n => star (T.eval (fun _ => (n:ℤ))))‖ < cost r A C H / 2

def NilInput (B : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop, OnOrbit r A (B r) H

theorem on_orbit {r A C H : ℕ} {g : ZMod (6*H+1) → ℂ} (h : OnOrbit r A C H)
    (ho : Oscillates H (loss r A C H) g)
    {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L r d} (T : D.Niltest (fun _ : Unit => 1))
    (hn : T.normBound ≤ 1) (hc : T.ComplexityLE (loss r A C H))
    (he : ∀ m, g m = T.evalCyclic (6*H+1) (fun _ => m)) :
    ‖pair H (against g)‖ < cost r A C H / 2 := by
  have hh := h L d D T hn hc (orbit_separated ho T hn hc he)
  have eq : pair H (against g) = pair H (fun n => star (T.eval (fun _ => (n:ℤ)))) := by
    apply sum_congr rfl
    intro n hn'
    rw [against,he,T.evalCyclic_natCast _ (fun _ => n) (fun _ => by have := (mem_Ioc.mp hn').2;omega)]
  rwa [eq]
end ReciprocalSums.Analysis.BilinearSums
