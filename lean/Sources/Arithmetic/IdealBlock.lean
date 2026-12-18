import AstraFormTransport

/-! Quadratic ideal Type II estimate, one complementary ideal at a time.
All scalar, determinant and admissibility bounds are internal to the proof. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP
variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))
    {j X D k Z : ℕ} [NeZero (cycleSize e D j X)]

theorem ideal_block (hK : Module.finrank ℚ K = 2)
    (U V : Finset (Ideal (𝓞 K))) (hu : ∀ a ∈ U, Shell j a)
    {d : Ideal (𝓞 K)} (hd : ∀ a ∈ U, companion e a = d) (hd0 : d ≠ 0)
    (α β : Ideal (𝓞 K) → ℂ) (hα : ∀ a ∈ U, ‖α a‖ ≤ 1) (hβ : ∀ b ∈ V, ‖β b‖ ≤ 1)
    (S : Finset (𝓞 K)) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (p : Plane) (B : List Plane) (hp : p ≠ 0)
    (hb : ∀ r ∈ B, det p r ≠ 0) (hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (hf : OneBound f) (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    {c : Ideal (𝓞 K)} (hc : c ≠ 0)
    (r : Gap (directionRange e D j) (boxLength e j X) Z k) :
    (‖∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)‖ /
      (ambient (directionRange e D j) * (boxLength e j X:ℝ)^2)) ^
      (2^typeIIdepth B.length k) ≤
      savingConstant B.length k (directionSlack e D) * (Z:ℝ)^savingPower B.length k *
        gowers (1+finalSize k (2*B.length+1))
          (onCycle (cycleSize e D j X) (dilate (Ideal.absNorm d) f)) +
      lossConstant B.length k (directionSlack e D) 1 / Z := by
  let _ : NeZero (modulus (directionRange e D j) (boxLength e j X)) :=
    (inferInstance : NeZero (cycleSize e D j X))
  have g := integral_geometry hK e U hu hd hd0 p B hp hb hD
  have h := g.fixed_gap r (-(boxWidth e j X:ℤ)) α (packed e V β c d) hα
    (fun v _ => packed_bound e V β hβ hc hd0 v)
    (assignment e (Ideal.absNorm d) w)
    (assignment_bound e _ B w hw)
    (onCycle (cycleSize e D j X) (dilate (Ideal.absNorm d) f))
    (onCycle_bound _ (dilate_bound _ hf))
  simp only [List.length_map] at h
  rw [form_transport e U V hu hd hd0 α β S hS p (hD p (List.mem_cons_self ..)) B w f hs]
  exact h

end AstraMean.Lattice
#check AstraMean.Lattice.ideal_block
#print AstraMean.Lattice.formWeight
#print AstraMean.Lattice.targetWeight
#print AstraMean.Lattice.dilate
#print axioms AstraMean.Lattice.ideal_block
