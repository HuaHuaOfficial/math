import AstraIdealRow
import AstraTypeI

/-! Membership in an ideal is a periodic mask on both coordinates.
The period is the absolute norm, with no principality assumption. -/
open Finset AstraBuchstab
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e : ZBasis R)

theorem residue_mem {a : Ideal R} {u v : Plane}
    (h : residue (Ideal.absNorm a) u = residue (Ideal.absNorm a) v)
    (hu : elem e u ∈ a) : elem e v ∈ a := by
  obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u.1 v.1 _).mp (congrArg Prod.fst h)
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u.2 v.2 _).mp (congrArg Prod.snd h)
  have he : elem e v - elem e u = (Ideal.absNorm a:R) * elem e (i,j) := by
    apply coord_injective e
    rw [coord_sub,coord_nat,coord_elem,coord_elem,coord_elem]
    ext
    · exact hi
    · exact hj
  have hs : elem e v - elem e u ∈ a := by
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem a)
  simpa only [sub_add_cancel] using a.add_mem hs hu

def idealMask (a : Ideal R) (v : ZMod (Ideal.absNorm a) × ZMod (Ideal.absNorm a)) : ℂ :=
  if ∃ u : Plane, residue (Ideal.absNorm a) u = v ∧ elem e u ∈ a then 1 else 0

theorem idealMask_bound (a : Ideal R) : OneBound (idealMask e a) := by
  intro v
  unfold idealMask
  split <;> simp

theorem idealMask_spec (a : Ideal R) (v : Plane) :
    idealMask e a (residue (Ideal.absNorm a) v) = if elem e v ∈ a then 1 else 0 := by
  unfold idealMask
  have he : (∃ u : Plane, residue (Ideal.absNorm a) u = residue (Ideal.absNorm a) v ∧
      elem e u ∈ a) ↔ elem e v ∈ a :=
    ⟨fun ⟨_,h,hu⟩ => residue_mem e h hu, fun hv => ⟨v,rfl,hv⟩⟩
  rw [he]

variable [Ring.HasFiniteQuotients R]

theorem Cutoff.square_row {S : Finset R} {F : R → ℂ} {c a : Ideal R} {B X : ℕ}
    (h : Cutoff S F c B) (ha : a ≠ 0) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (hs : ∀ x, F x ≠ 0 → x ∈ S) :
    rowTotal B (targetWeight S F c) a = ∑ v ∈ square (-(X:ℤ)) (2*X+1),
      idealMask e (c*a) (residue (Ideal.absNorm (c*a)) v) * F (elem e v) := by
  rw [h.row ha]
  have hsub : S.image (coord e) ⊆ square (-(X:ℤ)) (2*X+1) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact height_square (hS x hx)
  rw [← sum_subset hsub (by
    intro v _ hv
    have hz : F (elem e v) = 0 := by
      by_contra hn
      exact hv (mem_image.mpr ⟨elem e v,hs _ hn,coord_elem e v⟩)
    exact mul_eq_zero_of_right _ hz)]
  rw [sum_image (coord_injective e).injOn]
  apply sum_congr rfl
  intro x _
  rw [idealMask_spec,elem_coord]
  split <;> simp

end AstraMean.Lattice
#check AstraMean.Lattice.Cutoff.square_row
#print axioms AstraMean.Lattice.residue_mem
#print axioms AstraMean.Lattice.idealMask_spec
#print axioms AstraMean.Lattice.Cutoff.square_row
