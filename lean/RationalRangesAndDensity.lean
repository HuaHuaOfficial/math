import DotsCloudGlobal
import DotsCrossKFinishGate

/-! The strict ranges and both density assertions. No hypothesis about
elliptic curves, prime distribution or the local-global principle is
part of these statements. The dyadic restriction is used only to choose
the internal family of charts. -/
noncomputable section
set_option autoImplicit false

namespace DotsLift.CrossPrime.Triad

theorem Packet.true_chart {α β : ℚ} (M : Packet α β) :
    SplitChart α β M.slot₁ M.slot₂ := by
  classical
  by_contra h
  exact unjam M h

#print axioms DotsLift.CrossPrime.Triad.Packet.true_chart
end DotsLift.CrossPrime.Triad

namespace DotsLift.Cloud
open DotsLift.CrossPrime.Triad
open Set Topology

theorem full_extension : Target ∧ MeanTarget ∧ ExactRanges :=
  strict_universal stiff_achieved

theorem exact_dense
    {n : ℕ} (hn : 5 ≤ n) {R : ℚ} (hr : (n:ℚ)/((n:ℚ)-1) < R)
    {t : Fin n → ℝ} (ht : t ∈ realLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧ (∀ i, 0 < ∑ j ∈ @Finset.erase (Fin n) (instDecidableEqFin n) Finset.univ i, x j) ∧
      (∑ i, (x i:ℚ) / (∑ j ∈ @Finset.erase (Fin n) (instDecidableEqFin n) Finset.univ i, (x j:ℚ))) = R ∧
      natLift x ∈ realLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S := by
  obtain ⟨x,hx,hi,hp,hd,he,hm,hu',hs⟩ := exact_stiff stiff_achieved hn hr ht hu S
  refine ⟨x,hx,hi,hp,?_,?_,hm,hu',hs⟩
  · rw [Subsingleton.elim (instDecidableEqFin n) (Classical.decEq (Fin n))]
    exact hd
  · rw [Subsingleton.elim (instDecidableEqFin n) (Classical.decEq (Fin n))]
    exact he

theorem exact_mean_dense
    {n : ℕ} (hn : 5 ≤ n) {R : ℚ} (hr : 1 < R)
    {t : Fin n → ℝ} (ht : t ∈ meanLevel n R)
    {s : Set (Fin n → ℝ)} (hu : s ∈ 𝓝 t) (S : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧
      Finset.univ.gcd x = 1 ∧
      ((∑ i, (x i:ℚ)) / (n:ℚ)) / ((n:ℚ) / (∑ i, (x i:ℚ)⁻¹)) = R ∧
      natLift x ∈ meanLevel n R ∧ natLift x ∈ s ∧ natLift x ∉ S :=
  exact_ratio_stiff stiff_achieved hn hr ht hu S

#print axioms DotsLift.Cloud.full_extension
#print axioms DotsLift.Cloud.exact_dense
#print axioms DotsLift.Cloud.exact_mean_dense
end DotsLift.Cloud
end
