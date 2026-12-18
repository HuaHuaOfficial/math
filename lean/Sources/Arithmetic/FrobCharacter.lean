import Mathlib

/-! Separation of finite sums of multiplicative characters in residue
    characteristic larger than the number of summands. -/
noncomputable section
namespace G5.AstraFrob
open Finset
open scoped Classical
variable {A k : Type*} [MulOneClass A] [Field k]

private theorem collect_chars {n : ℕ} (f : ℕ → A →* k) (t : Finset (A →* k))
    (ht : ∀ i ∈ range n, f i ∈ t) :
    ∑ χ ∈ t, (((range n).filter (fun i ↦ f i = χ)).card : k) • (χ : A → k) =
      ∑ i ∈ range n, (f i : A → k) := by
  rw [← Finset.sum_fiberwise_of_maps_to ht (fun i ↦ (f i : A → k))]
  refine sum_congr rfl ?_
  intro χ _
  rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
  exact sum_congr rfl fun i hi ↦ (congrArg (fun ψ : A →* k ↦ (ψ : A → k))
    (Finset.mem_filter.mp hi).2).symm

theorem common_character {p n : ℕ} [CharP k p] (hn : 0 < n) (hp : n < p)
    (f g : ℕ → A →* k)
    (he : ∀ x, ∑ i ∈ range n, f i x = ∑ i ∈ range n, g i x) :
    ∃ i < n, f 0 = g i := by
  let t := (range n).image f ∪ (range n).image g
  have hf : ∀ i ∈ range n, f i ∈ t :=
    fun i hi ↦ mem_union_left _ (mem_image_of_mem f hi)
  have hg : ∀ i ∈ range n, g i ∈ t :=
    fun i hi ↦ mem_union_right _ (mem_image_of_mem g hi)
  let count := fun (u : ℕ → A →* k) (χ : A →* k) ↦
    ((range n).filter (fun i ↦ u i = χ)).card
  let c := fun χ ↦ (count f χ:k) - (count g χ:k)
  have hzero : ∑ χ ∈ t, c χ • (χ : A → k) = 0 := by
    unfold c count
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib,collect_chars f t hf,collect_chars g t hg,sub_eq_zero]
    ext x
    rw [Finset.sum_apply,Finset.sum_apply]
    exact he x
  have hx := (linearIndependent_iff'.mp (linearIndependent_monoidHom A k))
    t c hzero (f 0) (hf 0 (mem_range.mpr hn))
  have hpos : 0 < count f (f 0) := card_pos.mpr
    ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,rfl⟩⟩
  have hlt : count f (f 0) < p :=
    lt_of_le_of_lt ((card_filter_le _ _).trans (card_range n).le) hp
  by_contra! h
  have hnone : count g (f 0) = 0 := by
    unfold count
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact h i (mem_range.mp h1) h2.symm
  unfold c at hx
  rw [hnone,Nat.cast_zero,sub_zero,CharP.cast_eq_zero_iff k p] at hx
  exact not_le_of_gt hlt (Nat.le_of_dvd hpos hx)

end G5.AstraFrob
#print axioms G5.AstraFrob.common_character

