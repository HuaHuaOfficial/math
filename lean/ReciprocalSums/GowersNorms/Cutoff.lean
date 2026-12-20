import ReciprocalSums.GowersNorms.Low
import ReciprocalSums.GowersNorms.Signed
import ReciprocalSums.PrimeEstimates.PrimeCramerSignedActual

/-! The signed finite-interval estimate. The only premises concern the
scales and the prime set itself. -/
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.CramerCutoff
open scoped Classical
noncomputable section
namespace ReciprocalSums.CramerModel

variable {r Q H w : ℕ} {P : Finset ℕ}

def finiteCost (r H Q T m w : ℕ) :=
  (2:ℝ)^T * (((valid r H).card:ℝ) * envelope T *
      (Real.exp (4*(T:ℝ)^2/(w:ℝ))-1) + jointCost r H Q T m)

theorem signed_interval (V : Finset (Vertex r)) (hV : V.Nonempty)
    (m : ℕ) (hQ : 0 < Q) (hw : 2*V.card ≤ w)
    (hp : ∀ p ∈ P, p.Prime) (hP : ∀ p ∈ P, p ≤ Q) (hH : (r+2)*Q^(2*m+1) ≤ H) :
    |∑ x ∈ valid r H, ∏ v ∈ V,
      (cramer P (eval v x)-cramer (small P w) (eval v x))| ≤
      finiteCost r H Q V.card m w := by
  have hT := card_pos.mpr hV
  have hhi : ∀ p ∈ large P w, w < p ∧ p ≤ w+Q := by
    intro p h
    exact ⟨lt_of_not_ge (mem_filter.mp h).2,
      (hP p (mem_filter.mp h).1).trans (Nat.le_add_left _ _)⟩
  let c := ((valid r H).card:ℝ) * ∏ p ∈ small P w, cubeFactor V p
  have hc : |c| ≤ ((valid r H).card:ℝ) * envelope V.card := by
    unfold c
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (product_bound (fun _ => V) hT
      (fun p h => hp p (mem_filter.mp h).1) (fun p h => hP p (mem_filter.mp h).1)
      (fun _ _ => le_rfl)) (Nat.cast_nonneg _)
  have hM (S : Finset (Vertex r)) (_h : S ∈ V.powerset) :
      |joint H P (selected V S w) - c * ∏ p ∈ large P w, cubeFactor (V \ S) p| ≤
      jointCost r H Q V.card m := by
    have hS : ∀ p ∈ P, (selected V S w p).card ≤ V.card := by
      intro p _
      unfold selected
      split
      · exact le_rfl
      · exact card_le_card sdiff_subset
    have he := joint_uniform _ m hQ hp hP hS hH
    rw [partition_prod P w V S (fun p A => cubeFactor A p),← mul_assoc] at he
    exact he
  rw [signed_identity]
  refine (signed_actual_cutoff V hV (fun S => joint H P (selected V S w))
    (fun S _ => V \ S) (large P w) (by omega) hw hhi
    (fun _ _ _ _ => card_le_card sdiff_subset) c _ hM).trans ?_
  have hu : 0 ≤ Real.exp (4*(V.card:ℝ)^2/(w:ℝ))-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  unfold finiteCost
  gcongr

end ReciprocalSums.CramerModel
