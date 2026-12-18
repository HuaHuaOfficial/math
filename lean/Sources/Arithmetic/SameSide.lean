import AstraIdealFibre
import AstraDetFibre

/-! Same-variable determinant distribution from quadratic norms. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean
open AstraBuchstab.Fibre

variable {ι K : Type*} [Field K] [NumberField K]

theorem norm_fibre_inj (hK : Module.finrank ℚ K = 2)
    (U : Finset ι) (m : ι → Ideal (𝓞 K)) (hi : Set.InjOn m ↑U)
    (D : ι → ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hm : ∀ i ∈ U, c * Ideal.absNorm (m i) = d * D i)
    {r : ℕ} (hr : 0 < r) :
    ((U.filter fun i => D i = r).card : ℝ) ≤ tau d * tau r := by
  let S := U.filter fun i => D i = r
  change (S.card:ℝ) ≤ _
  by_cases h : S.Nonempty
  · obtain ⟨j,hj⟩ := h
    let n := Ideal.absNorm (m j)
    have hs (i) (hi' : i ∈ S) : c * Ideal.absNorm (m i) = d*r := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hi'
      rw [hm _ h1,h2]
    have hdv : n ∣ d*r := ⟨c,by rw [← hs j hj,mul_comm]⟩
    have hn : n ≠ 0 := fun he => by
      have hh : c * n = d*r := hs j hj
      rw [he,mul_zero] at hh
      exact (Nat.mul_pos hd hr).ne hh
    have hS : S.image m ⊆ (U.image m).filter (fun x => Ideal.absNorm x = n) := by
      intro x hx
      obtain ⟨i,h1,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem m (mem_filter.mp h1).1,
        Nat.eq_of_mul_eq_mul_left hc ((hs i h1).trans (hs j hj).symm)⟩
    have hin : Set.InjOn m ↑S := hi.mono (show (↑S : Set ι) ⊆ ↑U from
      fun _ i => (mem_filter.mp i).1)
    rw [← card_image_of_injOn hin]
    refine le_trans ?_ ((tau_dvd hdv (Nat.mul_pos hd hr).ne').trans (tau_mul d r))
    unfold tau
    exact Nat.cast_le.mpr ((card_le_card hS).trans (quadratic_norm_fibre hK _ hn))
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact mul_nonneg (tau_nonneg _) (tau_nonneg _)

theorem same_side_card (hK : Module.finrank ℚ K = 2)
    (U : Finset ι) (m : ι → Ideal (𝓞 K)) (hi : Set.InjOn m ↑U)
    (a b : ι → ℤ × ℤ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hm : ∀ i ∈ U, c * Ideal.absNorm (m i) = d * (det (a i) (b i)).natAbs)
    (T : Finset (ι × ι)) (ht : T ⊆ U ×ˢ U) {r : ℕ} (hr : 0 < r) :
    ((T.filter fun z => (det (a z.1) (b z.1)).natAbs = r).card : ℝ) ≤
      (U.card:ℝ) * (tau d * tau r) := by
  let D i := (det (a i) (b i)).natAbs
  have hs : (T.filter fun z => D z.1 = r) ⊆ (U.filter fun i => D i = r) ×ˢ U := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp (ht hz)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1,he⟩,h2⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fibre_inj hK U m hi D hc hd hm hr) (by positivity)

end AstraMean
#check AstraMean.norm_fibre_inj
#check AstraMean.same_side_card
#print axioms AstraMean.norm_fibre_inj
#print axioms AstraMean.same_side_card
