import AstraIdealMask
import AstraPhysical

/-! Exact Type I row expression with a single periodic coordinate mask,
and reduction of its cyclic Gowers moment to an ordinary integer one. -/
open Finset AstraBuchstab
open scoped Classical BigOperators
noncomputable section
namespace AstraMean.Lattice
open GP

def rowLines (B : List Plane) (w : Plane → ℤ → ℂ) : List (Line ℤ) :=
  B.map (fun r => (r,w r))

theorem rowLines_eval (B : List Plane) (w : Plane → ℤ → ℂ) (x : Plane) :
    lineProd (rowLines B w) x = evalWeights B w x := by
  simp [lineProd,rowLines,evalWeights,Function.comp_def]

variable {X D Z : ℕ}

theorem mask_moment [NeZero (modulus Z (2*X+1))] (hX : 0 < X) (hz : 0 < Z) (hD : D ≤ Z)
    (f : ℤ → ℂ) (r : ℕ) :
    gowers r (onCycle (modulus Z (2*X+1)) (clip (2*D*X) f)) ≤ profileMoment D X r f := by
  have hm : 6*1*(2*D*X) < modulus Z (2*X+1) := by
    unfold modulus
    nlinarith [Nat.mul_le_mul_right X hD]
  have ht : dilate 1 (clip (2*D*X) f) = clip (2*D*X) f := by
    funext y
    simp [dilate]
  have h := (clip_confined (2*D*X) f).cycle_moment (by decide : 0 < 1) hm r
  rw [ht] at h
  rw [h,profileMoment]
  have hle : X ≤ modulus Z (2*X+1) :=
    (show X ≤ 2*X+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact div_le_div_of_nonneg_left (integerMoment_nonneg ..) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) _)

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (e : ZBasis R) {S : Finset R} {c a : Ideal R} {N : ℕ}

theorem Cutoff.mask_row [NeZero (modulus Z (2*X+1))] (p : Plane) (B : List Plane)
    (w : Plane → ℤ → ℂ) (f : ℤ → ℂ) (hp : height p ≤ D) (hD : D ≤ Z)
    (h : Cutoff S (formWeight e p B w f) c N) (ha : a ≠ 0)
    (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S) :
    ‖rowTotal N (targetWeight S (formWeight e p B w f) c) a‖ / (2*(X:ℝ)+1)^2 =
    ‖𝔼 x ∈ square (-(X:ℤ)) (2*X+1),
      (idealMask e (c*a) (residue (Ideal.absNorm (c*a)) x) * lineProd (rowLines B w) x) *
      onCycle (modulus Z (2*X+1)) (clip (2*D*X) f) (proj (modulus Z (2*X+1)) p x)‖ := by
  rw [h.square_row e ha hS hs,expect_eq_sum_div_card,norm_div,Complex.norm_natCast,square_card]
  have he (x : Plane) (hx : x ∈ square (-(X:ℤ)) (2*X+1)) :
      (dot p x).natAbs ≤ 2*D*X :=
    (dot_size _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) (centered_height hx))
  push_cast
  rw [sq]
  congr 2
  apply sum_congr rfl
  intro x hx
  rw [onCycle_proj _ (hp.trans hD) hx,clip,ite_eq_left (he x hx),rowLines_eval,
    formWeight,coord_elem,mul_assoc]

end AstraMean.Lattice
#check AstraMean.Lattice.Cutoff.mask_row
#print axioms AstraMean.Lattice.mask_moment
#print axioms AstraMean.Lattice.Cutoff.mask_row
