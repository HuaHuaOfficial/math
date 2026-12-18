import AstraIdealBlock
import AstraParts

/-! Quadratic ideal Type II estimate, on an arbitrary first-ideal shell, with
all generators in the fixed target set summed. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP
variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))
    {j X D k Z : ℕ} [NeZero (cycleSize e D j X)]

theorem ideal_typeII (hK : Module.finrank ℚ K = 2)
    (U V : Finset (Ideal (𝓞 K))) (hu : ∀ a ∈ U, Shell j a)
    (α β : Ideal (𝓞 K) → ℂ) (hα : ∀ a ∈ U, ‖α a‖ ≤ 1) (hβ : ∀ b ∈ V, ‖β b‖ ≤ 1)
    (S : Finset (𝓞 K)) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (p : Plane) (B : List Plane) (hp : p ≠ 0)
    (hb : ∀ r ∈ B, det p r ≠ 0) (hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (hf : OneBound f) (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    {c : Ideal (𝓞 K)} (hc : c ≠ 0)
    (r : Gap (directionRange e D j) (boxLength e j X) Z k) :
    ∃ t : ℕ, 0 < t ∧ t ≤ normConstant e ∧
      (‖∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)‖ /
        ((parts e).card * (ambient (directionRange e D j) * (boxLength e j X:ℝ)^2))) ^
        (2^typeIIdepth B.length k) ≤
        savingConstant B.length k (directionSlack e D) * (Z:ℝ)^savingPower B.length k *
          gowers (1+finalSize k (2*B.length+1)) (onCycle (cycleSize e D j X) (dilate t f)) +
        lossConstant B.length k (directionSlack e D) 1 / Z := by
  have hq : 0 < ambient (directionRange e D j) * (boxLength e j X:ℝ)^2 := by
    have h := ambient_pos (directionRange e D j)
    unfold boxLength
    positivity
  obtain ⟨d,hd,h⟩ := parts_select e U (fun a ha => (hu a ha).ne)
    (fun a => α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)) hq
  obtain ⟨hd0,hd1⟩ := AstraBuchstab.mem_box.mp hd
  refine ⟨Ideal.absNorm d,norm_pos hd0,hd1,?_⟩
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  exact ideal_block e hK (U.filter (fun a => companion e a = d)) V
    (fun a ha => hu a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2) hd0
    α β (fun a ha => hα a (mem_filter.mp ha).1) hβ S hS p B hp hb hD w hw f hf hs hc r

end AstraMean.Lattice
#check AstraMean.Lattice.ideal_typeII
#print AstraMean.Lattice.Shell
#print AstraMean.Lattice.parts
#print AstraMean.Lattice.formWeight
#print AstraMean.Lattice.dilate
#print AstraMean.Lattice.onCycle
#print axioms AstraMean.Lattice.ideal_typeII
