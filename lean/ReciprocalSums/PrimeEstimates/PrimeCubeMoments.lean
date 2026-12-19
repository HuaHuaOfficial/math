import ReciprocalSums.PrimeEstimates.PrimeCubeDensity

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.CubeDensity

variable {V X : Type*} [Fintype X]
def unionCount (s : Finset V) (E : V→X→Prop) : ℕ :=
  (univ.filter (fun x => ∃ i ∈ s, E i x)).card

def totalHits (s : Finset V) (E : V→X→Prop) : ℕ :=
  ∑ i∈s, (univ.filter (E i)).card

def totalPairs [DecidableEq V] (s : Finset V) (E : V→X→Prop) : ℕ :=
  ∑ ij∈s.offDiag, (univ.filter (fun x => E ij.1 x ∧ E ij.2 x)).card

theorem first_two_moments [DecidableEq V] (s : Finset V) (E : V→X→Prop) :
    unionCount s E ≤ totalHits s E ∧
    totalHits s E ≤ unionCount s E + totalPairs s E := by
  classical
  let D := fun x : X => s.filter (fun i => E i x)
  have h₁ : totalHits s E = ∑ x, (D x).card := by
    unfold totalHits
    simp only [Finset.card_filter,D]
    rw [sum_comm]
  have h₂ : totalPairs s E = ∑ x, (D x).offDiag.card := by
    unfold totalPairs
    simp only [Finset.card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [←Finset.card_filter]
    congr 1
    ext ij
    simp only [mem_filter,mem_offDiag,D]
    tauto
  have h₃ : unionCount s E = ∑ x, if (D x).Nonempty then 1 else 0 := by
    unfold unionCount
    rw [Finset.card_filter]
    apply sum_congr rfl
    intro x _
    simp [D,Finset.Nonempty]
  rw [h₁,h₂,h₃,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro x _
    by_cases h : (D x).Nonempty
    · have hp := Finset.card_pos.mpr h
      have hi : (if (D x).Nonempty then 1 else 0) = 1 := by simp [h]
      rw [hi]
      omega
    · simp [h]
  · apply sum_le_sum
    intro x _
    by_cases h : (D x).Nonempty
    · have hi : (if (D x).Nonempty then 1 else 0) = 1 := by simp [h]
      rw [hi,offDiag_card,←Nat.mul_sub_one]
      have hn := Finset.card_pos.mpr h
      by_cases h1 : (D x).card = 1
      · simp [h1]
      · have hn1 : 1 ≤ (D x).card-1 := by omega
        have hm := Nat.mul_le_mul_left (D x).card hn1
        omega
    · have hzero : (D x).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      simp [h,hzero]

end ReciprocalSums.Diophantine.CubeDensity
