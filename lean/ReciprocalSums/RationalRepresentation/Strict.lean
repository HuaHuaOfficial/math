import ReciprocalSums.RationalRepresentation.Dense
import ReciprocalSums.SimultaneousPrimes.CrossChosenAnchor

namespace ReciprocalSums.RationalRepresentation
open Set Topology
noncomputable section
set_option autoImplicit false

theorem density_of_chart (hc : CrossX.ChartRule) : Target :=
  of_anchor (CrossX.anchor_six hc)

theorem density_of_ct (ct : G5.CTSk.Corollary13ii) : Target :=
  of_anchor (CrossX.anchor_ct ct)

theorem exact_density (ct : G5.CTSk.Corollary13ii)
    {n : ℕ} (hn : 5 ≤ n) {R : ℚ} (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧ (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, x j) ∧
      (∑ i, (x i:ℚ) / (∑ j ∈ Finset.univ.erase i, (x j:ℚ))) = R ∧
      natLift x ∈ realLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S := by
  obtain ⟨x,⟨hx,hi,hp,hd,he⟩,hm,hu',hs⟩ := in_window (CrossX.anchor_ct ct) hn hr ht hu S
  refine ⟨x,hx,hi,hp,?_,?_,hm,hu',hs⟩
  · rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    exact hd
  · rw [Subsingleton.elim (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    exact he

end
end ReciprocalSums.RationalRepresentation
