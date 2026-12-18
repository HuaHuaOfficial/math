import AstraCompanion

/-! A full integer box for the second variable, uniform on each dyadic
norm range of the first ideal. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open AstraBuchstab
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

structure Shell (j : ℕ) (a : Ideal R) : Prop where
  pos : 0 < j
  lo : j^2 ≤ Ideal.absNorm a
  hi : Ideal.absNorm a ≤ (2*j)^2

variable {j : ℕ} {a : Ideal R}

theorem Shell.ne (h : Shell j a) : a ≠ 0 := by
  intro he
  have h0 := (pow_pos h.pos 2).trans_le h.lo
  rw [he,map_zero] at h0
  omega

variable [Infinite R] [Ring.HasFiniteQuotients R] (e : ZBasis R)

theorem Shell.upper (h : Shell j a) : height (coord e (little e a)) ≤ 2*j := by
  have hs := (little_spec e a h.ne).2.2
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_sqrt'.mp hs).trans h.hi)

def widthConstant := 4 * basisBound e * normConstant e
def boxWidth (j X : ℕ) := widthConstant e * X / j
def vBox (j X : ℕ) := square (-(boxWidth e j X:ℤ)) (2*boxWidth e j X+1)

variable [Module.Finite ℤ R] [Module.Free ℤ R]

theorem Shell.lower (h : Shell j a) :
    j^2 ≤ (Algebra.norm ℤ (little e a)).natAbs :=
  h.lo.trans (little_lower e h.ne)

theorem Shell.vheight (h : Shell j a) {X : ℕ} {x v : R}
    (hx : height (coord e x) ≤ X)
    (he : (Ideal.absNorm (companion e a):R)*x = little e a*v) :
    height (coord e v) ≤ boxWidth e j X := by
  have hv := (Nat.mul_le_mul_right (height (coord e v)) (h.lower e)).trans
    (inverse_mul_bound e _ v)
  rw [← he,coord_nat,smul_height,Int.natAbs_natCast] at hv
  have hd := (mem_box.mp (companion_mem e h.ne)).2
  have hw := hv.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (h.upper e))) (Nat.mul_le_mul hd hx))
  apply (Nat.le_div_iff_mul_le h.pos).mpr
  apply Nat.le_of_mul_le_mul_left _ h.pos
  calc
    _ = j^2 * height (coord e v) := by ring
    _ ≤ _ := hw.trans_eq (by unfold widthConstant; ring)

theorem Shell.vbox (h : Shell j a) {X : ℕ} {x v : R}
    (hx : height (coord e x) ≤ X)
    (he : (Ideal.absNorm (companion e a):R)*x = little e a*v) :
    coord e v ∈ vBox e j X := height_square (h.vheight e hx he)

end AstraMean.Lattice
#check AstraMean.Lattice.Shell.vbox
#print AstraMean.Lattice.widthConstant
#print AstraMean.Lattice.boxWidth
#print axioms AstraMean.Lattice.Shell.vheight
#print axioms AstraMean.Lattice.Shell.vbox
