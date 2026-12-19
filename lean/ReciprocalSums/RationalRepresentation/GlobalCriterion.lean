import ReciprocalSums.RationalRepresentation.ExactRange
import ReciprocalSums.RationalRepresentation.Strict
import ReciprocalSums.SimultaneousPrimes.CrossPacket

/-! Universal conclusions from the restricted family only. The local obstruction enters here as an explicit hypothesis. -/
noncomputable section
namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.CrossX ReciprocalSums.CrossKai ReciprocalSums.CrossPrime.Triad
open Set Topology
set_option autoImplicit false

theorem strict_universal (hc : StiffRule) : Target ∧ MeanTarget ∧ ExactRanges := by
  have hs := anchor_fine narrow_six hc
  exact ⟨of_anchor hs, mean_of_anchor hs, ranges_of_anchor hs⟩

theorem strict_from_obstruction
    (close : ∀ {α β : ℚ} (M : Packet α β), ¬ M.jammed) :
    Target ∧ MeanTarget ∧ ExactRanges :=
  strict_universal (tiny_gate.mpr close)

theorem exact_stiff (hc : StiffRule)
    {n : ℕ} (hn : 5 ≤ n) {R : ℚ} (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧ (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, x j) ∧
      (∑ i, (x i:ℚ) / (∑ j ∈ Finset.univ.erase i, (x j:ℚ))) = R ∧
      natLift x ∈ realLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S := by
  obtain ⟨x,⟨hx,hi,hp,hd,he⟩,hm,hu',hs⟩ :=
    in_window (anchor_fine narrow_six hc) hn hr ht hu S
  refine ⟨x,hx,hi,hp,?_,?_,hm,hu',hs⟩
  · rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    exact hd
  · rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    exact he

theorem exact_ratio_stiff (hc : StiffRule)
    {n : ℕ} (hn : 5 ≤ n) {R : ℚ} (hr : 1 < R)
    {t : Fin n → ℝ} (ht : t ∈ meanLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧
      ((∑ i, (x i:ℚ)) / (n:ℚ)) / ((n:ℚ) / (∑ i, (x i:ℚ)⁻¹)) = R ∧
      natLift x ∈ meanLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S :=
  mean_window (anchor_fine narrow_six hc) hn hr ht hu S

end ReciprocalSums.RationalRepresentation
