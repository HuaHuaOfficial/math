import DotsExactWindow
import DotsExactReal

/-! One common lattice point. An arbitrary real-valued error allowance
can be subtracted from the original (unmodified) weight. This theorem
does not assert that a useful error estimate has been proved. -/
set_option autoImplicit false
noncomputable section
namespace DotsExact
open DotsCurve DotsCurve.Center G5.AstraCount

namespace Window
variable {N : ℕ} (w : Window N) (H : ℝ) (P : ℚ → Prop)

def Hit : Prop :=
  ∃ z ∈ w.support H, 0 < w.weight z ∧ P (w.mu z)

def Reserved : Prop :=
  ∃ E : ℕ × ℕ → ℝ, (∀ z ∈ w.support H, 0 ≤ E z) ∧
    (∀ z ∈ w.support H, w.weight z > E z → P (w.mu z)) ∧
    (∑ z ∈ w.support H, E z) < w.total H

/-- Exact strict surplus; same point in the two inputs. -/
theorem hit_iff : w.Hit H P ↔ w.Reserved H P := by
  constructor
  · rintro ⟨z,hz,hp,hP⟩
    let E : ℕ × ℕ → ℝ := fun y => if y = z then 0 else w.weight y
    have hn : ∀ y, 0 ≤ w.weight y := fun y => wt_nonneg _ _ _ _ y
    have hl : ∀ y, E y ≤ w.weight y := by
      intro y
      unfold E
      split <;> first | exact le_rfl | exact hn _
    refine ⟨E,?_,?_,?_⟩
    · intro y _
      unfold E
      split <;> first | exact le_rfl | exact hn _
    · intro y _ hy
      have he : y=z := by
        by_contra h
        simp [E,h] at hy
      exact he.symm ▸ hP
    · change (∑ z ∈ w.support H, E z) < ∑ z ∈ w.support H, w.weight z
      exact Finset.sum_lt_sum (fun y _ => hl y) ⟨z,hz,by rw [show E z = 0 by simp [E]]; exact hp⟩
  · rintro ⟨E,hE,hP,he⟩
    have hpos : 0 < ∑ z ∈ w.support H, (w.weight z-E z) := by
      rw [Finset.sum_sub_distrib]
      exact sub_pos.mpr he
    obtain ⟨z,hz,hz'⟩ := G5.RootSieveAssembly.exists_positive_term _ _ hpos
    exact ⟨z,hz,lt_of_le_of_lt (hE z hz) (sub_pos.mp hz'),hP z hz (sub_pos.mp hz')⟩

theorem resolved (hh : 0 < H) (h : w.Hit H P) :
    ∃ m : ℚ, Sample (K₀ N) (ε₀ N) m ∧ P m := by
  obtain ⟨z,hz,hp,hP⟩ := h
  exact ⟨_,w.sample_at hh z hz hp,hP⟩

theorem hit_of_total (hh : 0 < H) (h : 0 < w.total H)
    (ha : ∀ m, Sample (K₀ N) (ε₀ N) m → P m) : w.Hit H P := by
  obtain ⟨z,hz,hp⟩ := G5.RootSieveAssembly.exists_positive_term (w.support H) w.weight h
  exact ⟨z,hz,hp,ha _ (w.sample_at hh z hz hp)⟩

end Window

def Joint (P : ℚ → Prop) : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N), ∃ H : ℝ, 0 < H ∧ (chosen N hN).Hit H P

def Surplus (P : ℚ → Prop) : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N), ∃ H : ℝ, 0 < H ∧ (chosen N hN).Reserved H P

theorem surplus_iff (P : ℚ → Prop) : Surplus P ↔ Joint P := by
  simp only [Surplus,Joint,Window.hit_iff]

theorem same_point {P : ℚ → Prop} (hj : Joint P) : WithSample P := by
  intro N hN
  obtain ⟨H,hh,h⟩ := hj N hN
  exact (chosen N hN).resolved H P hh h

theorem joint_of_mass {P : ℚ → Prop} (hp : OneMass)
    (ha : ∀ (N : ℕ) (m : ℚ), 3 ≤ N → Sample (K₀ N) (ε₀ N) m → P m) :
    Joint P := by
  intro N hN
  obtain ⟨H,hh,h⟩ := hp N hN
  exact ⟨H,hh,(chosen N hN).hit_of_total H P hh h (fun m => ha N m hN)⟩

theorem full_of_joint (h : Joint RankHere) : Full :=
  full_of_rank (same_point h)

theorem full_of_surplus (h : Surplus RankHere) : Full :=
  full_of_joint ((surplus_iff _).mp h)

theorem full_of_real_surplus (h : Surplus RealChosen) : Full :=
  full_of_chosen (same_point ((surplus_iff _).mp h))

theorem full_of_local (hp : OneMass) (hc : LocalCenter) : Full :=
  full_of_trace (use_companion (one_selection_of_mass hp) hc)

theorem full_of_mass_rank (hp : OneMass) (hc : SampleRank) : Full :=
  full_of_joint (joint_of_mass hp (fun _ m _ => hc _ _ m))

end DotsExact

#print DotsExact.Joint
#print DotsExact.Window.Hit
#print DotsExact.Window.Reserved
#print axioms DotsExact.Window.hit_iff
#print axioms DotsExact.same_point
#print axioms DotsExact.full_of_joint
#print axioms DotsExact.full_of_surplus
#print axioms DotsExact.full_of_real_surplus
#print axioms DotsExact.full_of_local
#print axioms DotsExact.full_of_mass_rank
