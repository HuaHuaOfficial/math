import AstraLatticeBox
import AstraSieve

/-! Dyadic shell decomposition with explicit binary-length cost. -/
open Finset AstraBuchstab
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

def shellScale (i : ℕ) := 2^(i/2)

theorem shellScale_bounds {n : ℕ} (hn : 0 < n) :
    shellScale n.log2 ^ 2 ≤ n ∧ n ≤ (2*shellScale n.log2)^2 := by
  have hl : 2^n.log2 ≤ n := le_of_not_gt (fun h =>
    (Nat.lt_irrefl n.log2) ((Nat.log2_lt (by omega)).mpr h))
  have hr : n < 2^(n.log2+1) := Nat.lt_log2_self
  unfold shellScale
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hl,
    hr.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def label (a : Ideal R) := (Ideal.absNorm a).log2

theorem label_mem {M : ℕ} {a : Ideal R} (ha : a ∈ box R M) :
    label a ∈ range (M.log2+1) := by
  obtain ⟨ha0,hM⟩ := mem_box.mp ha
  exact mem_range.mpr ((Nat.log2_lt (by have := norm_pos ha0; omega)).mpr
    (hM.trans_lt Nat.lt_log2_self))

theorem shell_of_label {i : ℕ} {a : Ideal R} (ha : a ≠ 0) (hi : label a = i) :
    Shell (shellScale i) a := by
  subst i
  obtain ⟨lo,hi⟩ := shellScale_bounds (norm_pos ha)
  exact ⟨by unfold shellScale; positivity,lo,hi⟩

theorem norm_sum_shells {M Z : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (U : Finset (Ideal R)) (hU : U ⊆ box R M)
    (hl : ∀ a ∈ U, (2*Z)^2 ≤ Ideal.absNorm a) (F : Ideal R → ℂ)
    (h : ∀ j : ℕ, Z ≤ j → j^2 ≤ M → ∀ V ⊆ U, (∀ a ∈ V, Shell j a) →
      ‖∑ a ∈ V, F a‖ ≤ C) :
    ‖∑ a ∈ U, F a‖ ≤ ((M.log2:ℝ)+1)*C := by
  have hmap : ∀ a ∈ U, label a ∈ range (M.log2+1) :=
    fun _ ha => label_mem (hU ha)
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (norm_sum_le _ _).trans ?_
  have he : ∑ _i ∈ range (M.log2+1), C = ((M.log2:ℝ)+1)*C := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [← he]
  refine sum_le_sum ?_
  intro i _
  let V := U.filter (fun a => label a = i)
  have hs : V ⊆ U := filter_subset _ _
  have hv : ∀ a ∈ V, Shell (shellScale i) a :=
    fun _ ha => shell_of_label (mem_box.mp (hU (hs ha))).1 (mem_filter.mp ha).2
  by_cases hne : V.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hh := hv a ha
    have h1 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ((hl a (hs ha)).trans hh.hi)
    exact h _ (by omega : Z ≤ shellScale i)
      (hh.lo.trans (mem_box.mp (hU (hs ha))).2) V hs hv
  · change ‖∑ a ∈ V, F a‖ ≤ C
    rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero]
    exact hC

end AstraMean.Lattice
#check AstraMean.Lattice.norm_sum_shells
#print axioms AstraMean.Lattice.shellScale_bounds
#print axioms AstraMean.Lattice.norm_sum_shells
