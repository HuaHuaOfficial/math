import AstraIdealTypeII
import AstraIntegerMoment
import AstraCycleSize

/-! Transfer to ordinary integer Gowers moments and the physical scale. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP

def clip (Y : ℕ) (f : ℤ → ℂ) (z : ℤ) := if z.natAbs ≤ Y then f z else 0

theorem clip_confined (Y : ℕ) (f : ℤ → ℂ) : confined Y (clip Y f) := by
  intro z hz
  by_contra h
  exact hz (by simp [clip,h])

theorem clip_bound (Y : ℕ) {f : ℤ → ℂ} (hf : OneBound f) : OneBound (clip Y f) := by
  intro z
  unfold clip
  split
  · exact hf _
  · simp

variable {R : Type} [CommRing R] (e : ZBasis R) {D X j : ℕ}

theorem form_clip {p : Plane} (hp : height p ≤ D) (B : List Plane) (w : Plane → ℤ → ℂ)
    (f : ℤ → ℂ) {S : Finset R} (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S) :
    formWeight e p B w (clip (2*D*X) f) = formWeight e p B w f := by
  funext x
  by_cases h : (dot p (coord e x)).natAbs ≤ 2*D*X
  · simp [formWeight,clip,h]
  have hz : formWeight e p B w f x = 0 := by
    by_contra he
    exact h ((dot_size _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) (hS x (hs x he))))
  rw [hz]
  simp [formWeight,clip,h]

def profileMoment (D X r : ℕ) (f : ℤ → ℂ) :=
  integerMoment (2*D*X) r (clip (2*D*X) f) / (X:ℝ)^(r+2)

theorem cycle_le_integer [NeZero (cycleSize e D j X)]
    (hj : 0 < j) (hX : j ≤ X) {t : ℕ} (ht : 0 < t) (hn : t ≤ normConstant e)
    (f : ℤ → ℂ) (r : ℕ) :
    gowers r (onCycle (cycleSize e D j X) (dilate t (clip (2*D*X) f))) ≤
      profileMoment D X r f := by
  rw [(clip_confined _ f).cycle_moment ht (cycle_margin e hj hn D X),profileMoment]
  have hx : 0 < (X:ℝ) := by exact_mod_cast hj.trans_le hX
  have he : X ≤ cycleSize e D j X := by
    unfold cycleSize modulus
    rw [mul_assoc]
    exact (box_scale_lower e hj D X).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact div_le_div_of_nonneg_left (integerMoment_nonneg _ _ _) (by positivity)
    (pow_le_pow_left₀ hx.le (by exact_mod_cast he) _)

theorem volume_le (hj : 0 < j) (hX : j ≤ X) (D : ℕ) :
    ambient (directionRange e D j) * (boxLength e j X:ℝ)^2 ≤
      9*(comparison e D:ℝ)^2 * (X:ℝ)^2 := by
  have h1 : 0 < directionRange e D j := Nat.mul_pos (directionBound_pos e D) hj
  have h2 : (2*directionRange e D j+1)*boxLength e j X ≤ 3*(comparison e D * X) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (box_scale_upper e D hX))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : ((2*directionRange e D j+1:ℕ):ℝ)*boxLength e j X ≤
      3*((comparison e D:ℝ)*X) := by exact_mod_cast h2
  unfold ambient
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by ring)

variable [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def volumeConstant (D : ℕ) := ((parts e).card:ℝ) * (9*(comparison e D:ℝ)^2)

theorem physical_div (hj : 0 < j) (hX : j ≤ X) (D : ℕ) (u : ℂ) :
    ‖u‖ / (volumeConstant e D * (X:ℝ)^2) ≤
      ‖u‖ / (((parts e).card:ℝ) * (ambient (directionRange e D j) * (boxLength e j X:ℝ)^2)) := by
  have h1 : 0 < ((parts e).card:ℝ) := by exact_mod_cast card_pos.mpr (parts_nonempty e)
  have h2 := ambient_pos (directionRange e D j)
  have h3 : 0 < boxLength e j X := Nat.succ_pos _
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  rw [volumeConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (volume_le e hj hX D) h1.le

end AstraMean.Lattice
#check AstraMean.Lattice.cycle_le_integer
#check AstraMean.Lattice.physical_div
#print axioms AstraMean.Lattice.form_clip
#print axioms AstraMean.Lattice.cycle_le_integer
#print axioms AstraMean.Lattice.physical_div
