import AstraCompanion

/-! Selecting a largest block from the fixed finite complement partition. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open AstraBuchstab

theorem select_block {I D : Type*} (U : Finset I) (T : Finset D) (ht : T.Nonempty)
    (f : I → D) (hf : ∀ i ∈ U, f i ∈ T) (W : I → ℂ) :
    ∃ d ∈ T, ‖∑ i ∈ U, W i‖ ≤ (T.card:ℝ) *
      ‖∑ i ∈ U.filter (fun i => f i = d), W i‖ := by
  let F (d : D) := ∑ i ∈ U.filter (fun i => f i = d), W i
  obtain ⟨d,hd,hm⟩ := exists_max_image T (fun d => ‖F d‖) ht
  refine ⟨d,hd,?_⟩
  have h : ∑ d ∈ T, F d = ∑ i ∈ U, W i := sum_fiberwise_of_maps_to hf W
  rw [← h]
  exact (norm_sum_le T F).trans ((sum_le_sum hm).trans (by simp [F]))

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R]

def parts (e : ZBasis R) := box R (normConstant e)

omit [Infinite R] [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem parts_nonempty (e : ZBasis R) : (parts e).Nonempty := by
  have h := basisBound_pos e
  refine ⟨1,mem_box.mpr ⟨one_ne_zero,?_⟩⟩
  rw [map_one]
  exact Nat.mul_pos (by decide) (pow_pos h _)

theorem parts_select (e : ZBasis R) (U : Finset (Ideal R)) (hu : ∀ a ∈ U, a ≠ 0)
    (W : Ideal R → ℂ) {Q : ℝ} (hq : 0 < Q) :
    ∃ d ∈ parts e,
      ‖∑ a ∈ U, W a‖ / ((parts e).card * Q) ≤
        ‖∑ a ∈ U.filter (fun a => companion e a = d), W a‖ / Q := by
  obtain ⟨d,hd,h⟩ := select_block U _ (parts_nonempty e) (companion e)
    (fun a ha => companion_mem e (hu a ha)) W
  refine ⟨d,hd,?_⟩
  have h0 : 0 < ((parts e).card:ℝ) := by exact_mod_cast card_pos.mpr (parts_nonempty e)
  exact (div_le_div_of_nonneg_right h (mul_nonneg h0.le hq.le)).trans_eq
    (mul_div_mul_left _ _ h0.ne')

end AstraMean.Lattice
#check AstraMean.Lattice.parts_select
#print axioms AstraMean.Lattice.select_block
#print axioms AstraMean.Lattice.parts_select
