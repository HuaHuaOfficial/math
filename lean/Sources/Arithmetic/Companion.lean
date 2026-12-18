import AstraBasisHeight
import AstraShortElement
import AstraWeight

/-! A finite complementary ideal replaces narrow classes and unit choices
in the product reparametrization. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open AstraBuchstab
variable {R : Type*} [CommRing R]

def gen (x : R) := Ideal.span ({x}:Set R)

theorem gen_ne {x : R} (hx : x ≠ 0) : gen x ≠ 0 := by
  intro h
  exact hx (Ideal.span_singleton_eq_bot.mp h)

theorem gen_mul (x y : R) : gen (x*y) = gen x * gen y :=
  (Ideal.span_singleton_mul_span_singleton _ _).symm

variable [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]

omit [Infinite R] in
theorem norm_pos {a : Ideal R} (ha : a ≠ 0) : 0 < Ideal.absNorm a :=
  Nat.pos_of_ne_zero fun h => ha (Ideal.absNorm_eq_zero_iff.mp h)

def companion (e : ZBasis R) (a : Ideal R) := rest a (gen (little e a))

theorem companion_eq (e : ZBasis R) {a : Ideal R} (ha : a ≠ 0) :
    gen (little e a) = a * companion e a := by
  have hd : a ∣ gen (little e a) := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr (little_spec e a ha).2.1)
  exact rest_spec hd

theorem companion_ne (e : ZBasis R) {a : Ideal R} (ha : a ≠ 0) :
    companion e a ≠ 0 := by
  intro he
  exact gen_ne (little_spec e a ha).1 (by rw [companion_eq e ha,he,mul_zero])

theorem little_inj (e : ZBasis R) {a b : Ideal R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : companion e a = companion e b) (he : little e a = little e b) : a = b := by
  have h : a * companion e a = b * companion e b := by
    rw [← companion_eq e ha,← companion_eq e hb,he]
  rw [← hd] at h
  exact mul_right_cancel₀ (companion_ne e ha) h

variable [Module.Free ℤ R] [Module.Finite ℤ R]

theorem little_norm (e : ZBasis R) {a : Ideal R} (ha : a ≠ 0) :
    (Algebra.norm ℤ (little e a)).natAbs =
      Ideal.absNorm a * Ideal.absNorm (companion e a) := by
  rw [← Ideal.absNorm_span_singleton,← map_mul,← companion_eq e ha]
  rfl

theorem little_lower (e : ZBasis R) {a : Ideal R} (ha : a ≠ 0) :
    Ideal.absNorm a ≤ (Algebra.norm ℤ (little e a)).natAbs := by
  rw [little_norm e ha]
  exact Nat.le_mul_of_pos_right _ (norm_pos (companion_ne e ha))

theorem companion_mem (e : ZBasis R) {a : Ideal R} (ha : a ≠ 0) :
    companion e a ∈ box R (normConstant e) := by
  refine mem_box.mpr ⟨companion_ne e ha,?_⟩
  have hs := Nat.le_sqrt'.mp (little_spec e a ha).2.2
  apply Nat.le_of_mul_le_mul_left _ (norm_pos ha)
  rw [← little_norm e ha,mul_comm (Ideal.absNorm a)]
  exact (norm_size e _).trans (Nat.mul_le_mul_left _ hs)

end AstraMean.Lattice
#check Ideal.absNorm_span_singleton
#check AstraMean.Lattice.companion_mem
#print axioms AstraMean.Lattice.little_inj
#print axioms AstraMean.Lattice.little_lower
#print axioms AstraMean.Lattice.companion_mem
