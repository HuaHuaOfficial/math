import ReciprocalSums.ModularForms.CrossHUndo
import ReciprocalSums.ModularForms.CrossHBridge

/-! Lift a genuine three-root primitive from the fully deleted integral
germ back to the recorded primitive on its original level. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open UpperHalfPlane ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector PeriodPair
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom (AdditiveLaw AlgebraicX)
open ReciprocalSums.Modularity.Auxiliary

variable {α β:ℚ} (D:ComplexFrame α β) {N T:ℕ}

theorem undo_full (hT:0<T) (hNT:N∣T) (hs:Series.Supports (E α β) N)
    (ho:Series.OddSource (E α β) N) (hv:IntegralSeries (D.V T))
    (hg:∀ p:ℕ, ∀ [Fact p.Prime], p∣T → ¬p∣N →
      |Series.pointTrace (E α β) p| + 1 < (p:ℤ)) :
    ∃ M c : ℕ, 0<M ∧ 0<c ∧ law M D.L.lattice.toAddSubgroup
      (fun z => (c:ℂ)*(((amp α β T:ℂ)/D.r)*
        Series.stream (E α β) N (Series.recorded (E α β)) z)) := by
  refine Series.undo_support (G:=D.L.lattice.toAddSubgroup) (t:=(amp α β T:ℂ)/D.r)
    hT hNT hs ho hg ?_
  intro M hM hf h
  obtain ⟨c,hc,hc'⟩ := (D.actual_algebraicity hT hv hM hf h).integral
    (h.scaled ((amp α β T:ℂ)/D.r))
  exact ⟨M,c,hM,hc,hc'⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
