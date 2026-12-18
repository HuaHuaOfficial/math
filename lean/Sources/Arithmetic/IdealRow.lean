import AstraTarget

/-! An ideal norm cutoff that contains the support removes the truncation
from both Type I and Type II. The Type I row then counts one copy of each
actual element in the product ideal. -/
open Finset AstraBuchstab
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    {S : Finset R} {F : R → ℂ} {B : ℕ} {c : Ideal R}

def Cutoff (S : Finset R) (F : R → ℂ) (c : Ideal R) (B : ℕ) : Prop :=
  c ≠ 0 ∧ ∀ x ∈ S, F x ≠ 0 → x ≠ 0 ∧ Ideal.absNorm (gen x) ≤ Ideal.absNorm c * B

theorem Cutoff.mem (h : Cutoff S F c B) {x : R} (hx : x ∈ S) (hf : F x ≠ 0)
    {n : Ideal R} (hn : gen x = c*n) : n ∈ box R B := by
  obtain ⟨hx0,hr⟩ := h.2 x hx hf
  rw [hn,map_mul] at hr
  exact mem_box.mpr ⟨fun he => gen_ne hx0 (by rw [hn,he,mul_zero]),
    Nat.le_of_mul_le_mul_left hr (norm_pos h.1)⟩

theorem Cutoff.kernel_eq (h : Cutoff S F c B) (a b : Ideal R) :
    kernel B (targetWeight S F c) a b = targetWeight S F c (a*b) := by
  unfold kernel
  split
  · rfl
  · rename_i ho
    symm
    apply sum_eq_zero
    intro x hx
    by_contra hf
    exact ho (h.mem (mem_filter.mp hx).1 hf (mem_filter.mp hx).2)

theorem Cutoff.row (h : Cutoff S F c B) {a : Ideal R} (ha : a ≠ 0) :
    rowTotal B (targetWeight S F c) a = ∑ x ∈ S, if x ∈ c*a then F x else 0 := by
  unfold rowTotal
  simp only [h.kernel_eq,targetWeight,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  have hd : x ∈ c*a ↔ c*a ∣ gen x :=
    (Ideal.span_singleton_le_iff_mem _).symm.trans Ideal.dvd_iff_le.symm
  by_cases hf : F x = 0
  · simp [hf]
  by_cases hxa : x ∈ c*a
  · obtain ⟨b,hb⟩ := hd.mp hxa
    rw [mul_assoc] at hb
    have hmem := mem_box_of_dvd (h.mem hx hf hb) (dvd_mul_left b a)
    rw [ite_eq_left hxa,sum_eq_single_of_mem b hmem,ite_eq_left hb]
    intro u _ hu
    exact ite_eq_right (fun he => hu (mul_left_cancel₀ ha (mul_left_cancel₀ h.1 (he.symm.trans hb))))
  · rw [ite_eq_right hxa]
    apply sum_eq_zero
    intro b _
    exact ite_eq_right (fun he => hxa (hd.mpr ⟨b,by rw [mul_assoc]; exact he⟩))

end AstraMean.Lattice
#check AstraMean.Lattice.Cutoff.kernel_eq
#check AstraMean.Lattice.Cutoff.row
#print axioms AstraMean.Lattice.Cutoff.mem
#print axioms AstraMean.Lattice.Cutoff.kernel_eq
#print axioms AstraMean.Lattice.Cutoff.row
