import ReciprocalSums.Analysis.Recurrence.Dense
open ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.StrictRecurrence
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff


def Layer (H j : ℕ) (δ : ℝ) (B : Pairs) : Prop :=
  cut H < 2^(j+1) ∧ cut H < H/2^j ∧
  B ⊆ window H j ×ˢ window H j ∧
  δ/2*((H:ℝ)/2^j)^2 < (B.card:ℝ) ∧
  Many H j δ B ∧ Many H j δ (swapped B) ∧
  (∀ (ρ : ℝ), 0 < ρ → ∀ F ⊆ B, ρ * B.card ≤ (F.card:ℝ) →
    Many H j (ρ*δ) F ∧ Many H j (ρ*δ) (swapped F))

variable {r H : ℕ} (A : ℕ) (hr : Need r)
  {g : ZMod (6*H+1) → ℂ} (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
  (η : M.L →ₗ[ℚ] ℚ)

def densePairs (j : ℕ) :=
  trim H j (density (loss r A (power r) H) H) (exceptions (H:=H) A hr M η j)

def Obstruction : Prop :=
  ∃ j ∈ range (Nat.log 2 H+1),
    Layer H j (density (loss r A (power r) H) H) (densePairs (H:=H) A hr M η j)

theorem strict_overflow (hh : 1 ≤ H) (hl : 2 ≤ Real.log H)
    (h : cost r A (power r) H / 16 < strictSum (H:=H) A hr M η) :
    Obstruction (H:=H) A hr M η := by
  let L := loss r A (power r) H
  let δ := density L H
  let E := exceptions (H:=H) A hr M η
  have hx : 0 < Real.log H := by linarith
  have hd : 0 < δ := by unfold δ density; positivity
  have he (j : ℕ) : E j ⊆ window H j ×ˢ window H j :=
    fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have ht : ∃ j ∈ range (Nat.log 2 H + 1),
      δ/2*((H:ℝ)/2^j)^2 < ((trim H j δ (E j)).card:ℝ) := by
    by_contra! hn
    apply (not_le_of_gt h)
    apply strict_of_aggregate A hr M η hh hl
    apply by_shell hh hl
    intro j hj
    exact trimmed_le _ _ _ (he j) hd.le (hn j hj)
  obtain ⟨j,hj,hb⟩ := ht
  let B := trim H j δ (E j)
  have hs : B ⊆ window H j ×ˢ window H j := (filter_subset _ _).trans (he j)
  have hrw := many_both hd hs hb
  have hpos : 0 < (B.card:ℝ) := lt_of_le_of_lt (by positivity) hb
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have hz1 := (mem_Ioc.mp (mem_product.mp (hs hz)).1)
  have hlen : 0 < len H (cut H) j z.1 z.2 :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2.2
  have hactive : cut H < 2^(j+1) := by unfold len ReciprocalSums.Analysis.ShortIntervals.left at hlen; omega
  refine ⟨j,hj,hactive,hz1.1.trans_le hz1.2,hs,hb,hrw.1,hrw.2,?_⟩
  intro ρ hρ F hf hm
  exact retain hd hρ hs hb hf hm

theorem densePair_data {j : ℕ} {z : ℕ × ℕ} (hz : z ∈ densePairs (H:=H) A hr M η j) :
    let p := testScale r A H
    let C := strictExp r A hr
    let n := len H (cut H) j z.1 z.2
    z.1 ≠ z.2 ∧ Nat.ceil (Real.sqrt (R H)) < n ∧
      (2:ℝ)^j * Real.exp (-p) < (n:ℝ) ∧
      density (loss r A (power r) H) H / 2 * (2:ℝ)^j < (n:ℝ) ∧
      StrictPairFactors M.test η z.1 z.2 n p ((p+C)^C) := by
  obtain ⟨he,hwide⟩ := mem_filter.mp hz
  obtain ⟨hs,hp,hf⟩ := mem_filter.mp he
  have hh := (mem_filter.mp hs).2
  exact ⟨hh.1,hh.2,hp,hwide,hf⟩

end ReciprocalSums.StrictRecurrence
