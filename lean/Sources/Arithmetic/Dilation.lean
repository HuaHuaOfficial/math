import AstraGapTypeII
import AstraLatticeGeometry

/-! Integer dilations and the no-wrap bound on the complete v box.
No primality of the cyclic modulus is required. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open GP

def dilate (t : ℕ) (F : ℤ → ℂ) (y : ℤ) :=
  if (t:ℤ) ∣ y then F (y/(t:ℤ)) else 0

def onCycle (P : ℕ) (F : ℤ → ℂ) (z : ZMod P) := F z.valMinAbs

theorem dilate_mul {t : ℕ} (ht : 0 < t) (F : ℤ → ℂ) (x : ℤ) :
    dilate t F ((t:ℤ)*x) = F x := by
  rw [dilate,ite_eq_left (dvd_mul_right _ _),
    Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr ht.ne')]

theorem dilate_bound (t : ℕ) {F : ℤ → ℂ} (h : OneBound F) :
    OneBound (dilate t F) := by
  intro y
  unfold dilate
  split
  · exact h _
  · simp

theorem onCycle_bound (P : ℕ) {F : ℤ → ℂ} (h : OneBound F) :
    OneBound (onCycle P F) := fun _ => h _

theorem onCycle_cast {P : ℕ} [NeZero P] (F : ℤ → ℂ) {y : ℤ} (hy : 2*y.natAbs < P) :
    onCycle P F (y:ZMod P) = F y := by
  have he : (y:ZMod P).valMinAbs = y :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,⟨by omega,by omega⟩⟩
  rw [onCycle,he]

theorem centered_height {W : ℕ} {p : Plane} (hp : p ∈ square (-(W:ℤ)) (2*W+1)) :
    height p ≤ W := by
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  obtain ⟨h3,h4⟩ := mem_Ico.mp h1
  obtain ⟨h5,h6⟩ := mem_Ico.mp h2
  exact max_le (by omega) (by omega)

theorem onCycle_proj {W J : ℕ} [NeZero (modulus J (2*W+1))]
    (F : ℤ → ℂ) {p x : Plane} (hp : height p ≤ J)
    (hx : x ∈ square (-(W:ℤ)) (2*W+1)) :
    onCycle (modulus J (2*W+1)) F (proj (modulus J (2*W+1)) p x) = F (dot p x) := by
  have hp0 : 0 < modulus J (2*W+1) := NeZero.pos _
  have hj : 0 < J := Nat.pos_of_ne_zero fun he => by
    simp [modulus,he] at hp0
  apply onCycle_cast
  have hs := (dot_size p x).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) (centered_height hx))
  exact (Nat.mul_le_mul_left 2 hs).trans_lt (by unfold modulus; nlinarith)

end AstraMean.Lattice
#check AstraMean.Lattice.onCycle_proj
#print axioms AstraMean.Lattice.dilate_mul
#print axioms AstraMean.Lattice.onCycle_cast
#print axioms AstraMean.Lattice.onCycle_proj
