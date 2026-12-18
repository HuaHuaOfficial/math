import AstraLineTransport

/-! Transport one block of a weighted ideal sum to the integer-box
bilinear expression. All point weights are ordinary integer functions. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open GP
variable {R : Type} [CommRing R] (e : ZBasis R)

def boxLength (j X : ℕ) := 2*boxWidth e j X+1
def cycleSize (D j X : ℕ) := modulus (directionRange e D j) (boxLength e j X)

theorem cycleSize_pos (D X : ℕ) {j : ℕ} (hj : 0 < j) : 0 < cycleSize e D j X := by
  have hd := directionBound_pos e D
  unfold cycleSize modulus directionRange boxLength
  positivity

omit [CommRing R] in
theorem supported_eq {S : Finset R} {F : R → ℂ} (hF : ∀ x, F x ≠ 0 → x ∈ S)
    (x : R) : supported S F x = F x := by
  unfold supported
  split
  · rfl
  next h => exact (not_ne_iff.mp (mt (hF x) h)).symm

variable [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
  [Module.Finite ℤ R] [Module.Free ℤ R]
  {j X D : ℕ} [NeZero (cycleSize e D j X)] {d : Ideal R}

theorem form_transport (U V : Finset (Ideal R)) (hu : ∀ a ∈ U, Shell j a)
    (hd : ∀ a ∈ U, companion e a = d) (hd0 : d ≠ 0)
    (α β : Ideal R → ℂ) (S : Finset R) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (p : Plane) (hp : height p ≤ D) (B : List Plane) (w : Plane → ℤ → ℂ)
    (f : ℤ → ℂ) (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    (c : Ideal R) :
    (∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)) =
      ∑ v ∈ vBox e j X, packed e V β c d v * ∑ a ∈ U, α a *
        oneSide (direction e p) (B.map (direction e)) (assignment e (Ideal.absNorm d) w)
          (onCycle (cycleSize e D j X) (dilate (Ideal.absNorm d) f)) v a := by
  rw [pack_bilinear e U V hu hd α β S hS]
  refine sum_congr rfl fun v hv => ?_
  by_cases h : packed e V β c d v = 0
  · simp [h]
  apply congrArg (packed e V β c d v * ·)
  refine sum_congr rfl fun a ha => ?_
  have he := packed_decode e (hu a ha).ne (hd a ha) h
  have h1 : v ∈ square (-(boxWidth e j X:ℤ)) (2*boxWidth e j X+1) := hv
  let _ : NeZero (modulus (directionRange e D j) (2*boxWidth e j X+1)) :=
    (inferInstance : NeZero (cycleSize e D j X))
  have hh := oneSide_weight e p B w f (norm_pos hd0) he
    ((hu a ha).direction_upper e hp) h1
  rw [supported_eq hs]
  exact congrArg (α a * ·) hh.symm

end AstraMean.Lattice
#check AstraMean.Lattice.form_transport
#print AstraMean.Lattice.cycleSize
#print axioms AstraMean.Lattice.form_transport
