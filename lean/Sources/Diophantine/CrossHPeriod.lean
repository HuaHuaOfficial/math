import DotsCrossHReturn
import DotsCrossKIntegral
import DotsCrossPSharp

/-! No geometric period datum beyond the actual chosen ComplexFrame is an
input. In particular the period group is not replaced by a rationally
related lattice on another equation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DotsLift.CrossPrime.Triad.ComplexFrame
open UpperHalfPlane DotsMod.Projector PeriodPair

variable {α β:ℚ} (D:ComplexFrame α β) {N:ℕ}

theorem undo (ha:α≠0) (hb:β≠0) (hab:α≠β) (hN:0<N)
    (hs:Series.Supports (E α β) N) (ho:Series.OddSource (E α β) N) :
    ∃ M c : ℕ, 0<M ∧ 0<c ∧ law M D.L.lattice.toAddSubgroup
      (fun z => (c:ℂ)*(((amp α β (N * Series.cover α β):ℂ)/D.r)*
        Series.stream (E α β) N (Series.recorded (E α β)) z)) := by
  have hT := mul_pos hN (Series.cover_pos ha hb hab)
  refine D.undo_full hT (dvd_mul_right _ _) hs ho
    (D.V_integral ha hb hab hT (dvd_mul_left _ _)) ?_
  intro p hp _ hn
  have ho' : p ≠ 2 := fun e => hn (e.symm ▸ hs.1)
  exact Series.trace_strict ha hb hab ho' (mt (hs.2 p ho').mp hn)

theorem actual_period (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:Series.OddSource (E α β) (Series.level α β)) :
    ∃ M c : ℕ, 0<M ∧ 0<c ∧ law M D.L.lattice.toAddSubgroup
      (fun z => (c:ℂ)*(((amp α β (Series.level α β * Series.cover α β):ℂ)/D.r)*
        Series.stream (E α β) (Series.level α β) (Series.recorded (E α β)) z)) :=
  D.undo ha hb hab (lt_trans zero_lt_one (Series.level_gt α β))
    (Series.supports ha hb hab) ho

end DotsLift.CrossPrime.Triad.ComplexFrame
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.undo
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.actual_period
