import RootAggregateError
import RootSiftedMass

/-! Exact identification of block moments with the events for their prime subsets. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootSubsetMoment
open G5.RootDisjointBlocks G5.RootSieveDivisors G5.RootBlockPolynomial
open G5.RootMomentTransfer G5.RootSubsetExpansion

variable {J α : Type*} [Fintype J] [DecidableEq J]
variable (B : J → Finset ℕ)

def selected (q : ∀ j, Finset (B j)) : Finset ℕ := assembled (parts B q)

def subsetMoment (Ω : Finset α) (w : α → ℝ) (P : ℕ → α → Prop) (T : Finset ℕ) : ℝ :=
  ∑ a ∈ Ω.filter (fun a ↦ ∀ p ∈ T, P p a), w a

def sifted (Ω : Finset α) (w : α → ℝ) (P : ℕ → α → Prop) (S : Finset ℕ) : ℝ :=
  ∑ a ∈ Ω.filter (fun a ↦ ∀ p ∈ S, ¬P p a), w a

theorem selected_subset (S : Finset ℕ) (hB : ∀ j, B j ⊆ S)
    (q : ∀ j, Finset (B j)) : selected B q ⊆ S := by
  intro p hp
  obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
  exact hB j (parts_subset B q j hpj)

theorem selected_all_iff (P : ℕ → Prop) (q : ∀ j, Finset (B j)) :
    (∀ p ∈ selected B q, P p) ↔ ∀ j, ∀ i ∈ q j, P i.val := by
  constructor
  · intro h j i hi
    exact h i.val (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_image_of_mem Subtype.val hi⟩)
  · intro h p hp
    obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hpj
    exact h j i hi

theorem intersection_eq (P : ℕ → Prop) (q : ∀ j, Finset (B j)) :
    intersection (fun j (p : B j) ↦ P p.val) q =
      if (∀ p ∈ selected B q, P p) then 1 else 0 := by
  by_cases h : ∀ p ∈ selected B q, P p
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j _
    exact ite_eq_left ((selected_all_iff B P q).mp h j)
  · rw [ite_eq_right h]
    have hn : ¬∀ j, ∀ i ∈ q j, P i.val := fun hh ↦ h ((selected_all_iff B P q).mpr hh)
    push Not at hn
    obtain ⟨j,i,hi,hpi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right (fun hh ↦ hpi (hh i hi))

theorem moment_eq (Ω : Finset α) (w : α → ℝ) (P : ℕ → α → Prop)
    (q : ∀ j, Finset (B j)) :
    moment Ω w (fun j (p : B j) ↦ P p.val) q = subsetMoment Ω w P (selected B q) := by
  unfold moment subsetMoment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [intersection_eq B (fun p ↦ P p a) q]
  split_ifs <;> simp

theorem model_eq (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (g : ℕ → ℝ) (q : ∀ j, Finset (B j)) :
    modelMoment (fun j (p : B j) ↦ g p.val) q = ∏ p ∈ selected B q, g p := by
  unfold modelMoment selected assembled
  rw [Finset.prod_biUnion (fun i _ j _ hij ↦
    (hB i j hij).mono (parts_subset B q i) (parts_subset B q j))]
  apply Finset.prod_congr rfl
  intro j _
  exact (Finset.prod_image (fun a _ b _ hab ↦ Subtype.ext hab)).symm

theorem all_blocks_iff (S : Finset ℕ) (hB : assembled B = S) (P : ℕ → Prop) :
    (∀ j (p : B j), P p.val) ↔ ∀ p ∈ S, P p := by
  constructor
  · intro h p hp
    rw [← hB] at hp
    obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
    exact h j ⟨p,hpj⟩
  · intro h j p
    apply h p.val
    rw [← hB]
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,p.property⟩

theorem avoidance_eq (S : Finset ℕ) (hB : assembled B = S)
    (Ω : Finset α) (w : α → ℝ) (P : ℕ → α → Prop) :
    avoidanceMass Ω w (fun j (p : B j) ↦ P p.val) = sifted Ω w P S := by
  rw [G5.RootSiftedMass.avoidanceMass_eq_filtered]
  unfold sifted
  congr 1
  apply Finset.filter_congr
  intro a _
  exact all_blocks_iff B S hB (fun p ↦ ¬P p a)

end G5.RootSubsetMoment

#print axioms G5.RootSubsetMoment.moment_eq
#print axioms G5.RootSubsetMoment.model_eq
#print axioms G5.RootSubsetMoment.avoidance_eq
