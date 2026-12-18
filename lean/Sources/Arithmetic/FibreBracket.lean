import Mathlib

/-! Conversion of a common interval for every fibre cardinality into an
error bound for an arbitrary event in the target. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraCramer
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

def cell (Ω : Finset α) (f : α → ι) (i : ι) := Ω.filter (fun x => f x = i)

theorem mass_total (Ω : Finset α) (f : α → ι) :
    ∑ i, ((cell Ω f i).card:ℝ) = (Ω.card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,cell] using
    sum_fiberwise_of_maps_to (fun x (_ : x ∈ Ω) => mem_univ (f x)) (fun _ => (1:ℝ))

theorem mass_event (Ω : Finset α) (f : α → ι) (P : ι → Prop) (Q : α → Prop)
    (hQ : ∀ x, Q x ↔ P (f x)) :
    (∑ x ∈ Ω, if Q x then (1:ℝ) else 0) =
      ∑ i, if P i then ((cell Ω f i).card:ℝ) else 0 := by
  rw [← sum_fiberwise_of_maps_to (fun x (_ : x ∈ Ω) => mem_univ (f x))
    (fun x => if Q x then (1:ℝ) else 0)]
  refine sum_congr rfl ?_
  intro i _
  calc
    _ = ∑ _x ∈ cell Ω f i, if P i then (1:ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro x hx
      rw [hQ x,(mem_filter.mp hx).2]
    _ = _ := by simp

theorem uniform_error [Nonempty ι] (Ω : Finset α) (f : α → ι)
    (P : ι → Prop) (Q : α → Prop) (hQ : ∀ x, Q x ↔ P (f x)) {L E : ℕ}
    (h : ∀ i, L ≤ (cell Ω f i).card ∧ (cell Ω f i).card ≤ L+E) :
    |(∑ x ∈ Ω, if Q x then (1:ℝ) else 0) -
      (Ω.card:ℝ) * ((Nat.card (Subtype P):ℝ) / Fintype.card ι)| ≤
        (Fintype.card ι:ℝ)*E := by
  let A := (Ω.card:ℝ)/(Fintype.card ι:ℝ)
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 (i) : (L:ℝ) ≤ (cell Ω f i).card := by exact_mod_cast (h i).1
  have h2 (i) : ((cell Ω f i).card:ℝ) ≤ L+(E:ℝ) := by exact_mod_cast (h i).2
  have hL : (L:ℝ) ≤ A := by
    apply (le_div_iff₀ hp).mpr
    have hh := sum_le_sum (s := univ) (fun i _ => h1 i)
    rw [mass_total,sum_const,card_univ,nsmul_eq_mul,mul_comm] at hh
    exact hh
  have hU : A ≤ (L:ℝ)+E := by
    apply (div_le_iff₀ hp).mpr
    have hh := sum_le_sum (s := univ) (fun i _ => h2 i)
    rw [mass_total,sum_const,card_univ,nsmul_eq_mul,mul_comm] at hh
    exact hh
  have he : (Ω.card:ℝ) * ((Nat.card (Subtype P):ℝ) / Fintype.card ι) =
      ∑ i, if P i then A else 0 := by
    have hh : Nat.card (Subtype P) = (univ.filter P).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.subtype_card _ (fun _ => by simp)
    rw [← sum_filter,sum_const,nsmul_eq_mul,hh]
    unfold A
    ring
  rw [mass_event Ω f P Q hQ,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (show ∑ _i : ι, (E:ℝ) ≤ Fintype.card ι * (E:ℝ) by simp)
  refine sum_le_sum ?_
  intro i _
  by_cases hi : P i
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact abs_le.mpr ⟨by linarith [h1 i],by linarith [h2 i]⟩
  · simp [hi]

end AstraCramer
#check AstraCramer.uniform_error
#print axioms AstraCramer.mass_event
#print axioms AstraCramer.uniform_error
