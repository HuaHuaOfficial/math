import ReciprocalSums.ModularForms.CrossHLevel
import ReciprocalSums.ModularForms.CrossHPeriod

/-! A genuine period law at some level with exactly the required support.
The coefficient at every odd bad prime is retained, not replaced by zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open UpperHalfPlane ReciprocalSums.ModularForms.Projector PeriodPair

variable {α β:ℚ} (D:ComplexFrame α β)

theorem narrow (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:Series.OddSource (E α β) (Series.level α β)) :
    ∃ (d:ℕ) (δ:ℚ), 1<d ∧ Series.Supports (E α β) d ∧ δ≠0 ∧
      law d D.L.lattice.toAddSubgroup
        (fun z => ((δ:ℂ)/D.r)*Series.stream (E α β) d (Series.recorded (E α β)) z) := by
  let n := Series.level α β
  let b := Series.recorded (E α β)
  let T := n * Series.cover α β
  have h₁ : 1<n := Series.level_gt α β
  have hn : 0<n := lt_trans zero_lt_one h₁
  have hs : Series.Supports (E α β) n := Series.supports ha hb hab
  have hT : 0<T := mul_pos hn (Series.cover_pos ha hb hab)
  obtain ⟨M,c,hM,hc,hL⟩ := D.actual_period ha hb hab ho
  let δ : ℚ := (c:ℚ)*amp α β T
  have hδ : δ≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (amp_ne α β hT)
  have he : Series.home_line (E α β) n b ((δ:ℂ)/D.r) =
      fun z => (c:ℂ)*(((amp α β T:ℂ)/D.r)*Series.stream (E α β) n b z) := by
    funext z
    simp only [Series.home_line,Series.stream,δ,Rat.cast_mul,Rat.cast_natCast]
    ring
  have h : law M D.L.lattice.toAddSubgroup (Series.home_line (E α β) n b ((δ:ℂ)/D.r)) := by
    rw [he]
    exact hL
  obtain ⟨d,hnd,hd,hS,h'⟩ := Series.remove_good hM hn hs.1 (Series.allow_recorded _ n) h
  refine ⟨d,δ,lt_of_lt_of_le h₁ (Nat.le_of_dvd hd hnd),Series.same_support hS hs,hδ,?_⟩
  have hf : Series.stream (E α β) d (Series.recorded (E α β)) =
      Series.stream (E α β) n (Series.recorded (E α β)) := by
    funext z
    unfold Series.stream Series.eichler
    rw [Series.same_series hS]
  rw [hf]
  exact h'

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
