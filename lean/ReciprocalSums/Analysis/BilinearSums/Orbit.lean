import ReciprocalSums.Analysis.BilinearSums.Oscillation
import Conjectures.Erdos.ProgressionsPort.G0038

open Finset Filter ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer OAI.Erdos3
open scoped Classical TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A purely metric restriction, independent of the observable and the prime weight. -/
def Separated {X : Type*} [MetricSpace X] (H : ℕ) (L : ℝ) (x : ℕ → X) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.sqrt (R H) → ∀ y : ZMod q → X,
    (H:ℝ) * Real.exp (-(2*L)) < ∑ n ∈ Ioc 0 H, dist (x n) (y n)

theorem separated {X : Type*} [MetricSpace X] {H : ℕ} {L : ℝ}
    {g : ZMod (6*H+1) → ℂ} (ho : Oscillates H L g) (x : ℕ → X) (f : X → ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) {K : ℝ≥0} (hk : (K:ℝ) ≤ Real.exp L)
    (hl : LipschitzWith K f) (he : ∀ n ∈ Ioc 0 H, g n = f (x n)) : Separated H L x := by
  intro q hq hr y
  have h := no_single ho hq hr (fun a => star (f (y a))) (fun a => by simpa using hf (y a))
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos L).le
  calc
    Real.exp L * ((H:ℝ) * Real.exp (-(2*L))) = (H:ℝ) * Real.exp (-L) := by
      rw [mul_left_comm,←Real.exp_add,show L + -(2*L) = -L by ring]
    _ < _ := h
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro n hn
      rw [against,he n hn,←star_sub,norm_star,←dist_eq_norm]
      exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def orbitPoint (T : D.Niltest (fun _ : Unit => 1)) (n : ℕ) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
    (fun _ => (n:ℤ)) T.orbit)

theorem orbit_separated {H : ℕ} {t : ℝ} {g : ZMod (6*H+1) → ℂ}
    (ho : Oscillates H t g) (T : D.Niltest (fun _ : Unit => 1))
    (hn : T.normBound ≤ 1) (hc : T.ComplexityLE t)
    (he : ∀ m, g m = T.evalCyclic (6*H+1) (fun _ => m)) :
    let := D.metricSpace
    Separated H t (orbitPoint T) := by
  let := D.metricSpace
  refine separated ho (orbitPoint T) T.observable (fun z => (T.norm_le z).trans ?_)
    (K:=T.lipBound) ?_ T.lipschitz ?_
  · exact_mod_cast hn
  · have h := RationalFilteredNilmanifold.Niltest.observable_budget hc
    linarith [T.normBound.coe_nonneg]
  · intro n h
    rw [he,T.evalCyclic_natCast _ (fun _ => n) (fun _ => by have := (mem_Ioc.mp h).2; omega)]
    rfl

end ReciprocalSums.Analysis.BilinearSums
