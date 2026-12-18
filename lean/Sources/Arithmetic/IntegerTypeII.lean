import AstraPhysical

/-! The physical-scale quadratic ideal Type II estimate.
Only the ordinary integer Gowers moment remains. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP
variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))
    {j X D k Z : ℕ}

theorem integer_typeII (hK : Module.finrank ℚ K = 2)
    (U V : Finset (Ideal (𝓞 K))) (hu : ∀ a ∈ U, Shell j a)
    (α β : Ideal (𝓞 K) → ℂ) (hα : ∀ a ∈ U, ‖α a‖ ≤ 1) (hβ : ∀ b ∈ V, ‖β b‖ ≤ 1)
    (S : Finset (𝓞 K)) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (p : Plane) (B : List Plane) (hp : p ≠ 0)
    (hb : ∀ r ∈ B, det p r ≠ 0) (hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (hf : OneBound f) (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    {c : Ideal (𝓞 K)} (hc : c ≠ 0)
    (hj : 0 < j) (hX : j ≤ X) (r : Gap (directionRange e D j) (boxLength e j X) Z k) :
    (‖∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)‖ /
      (volumeConstant e D * (X:ℝ)^2)) ^ (2^typeIIdepth B.length k) ≤
      savingConstant B.length k (directionSlack e D) * (Z:ℝ)^savingPower B.length k *
        profileMoment D X (1+finalSize k (2*B.length+1)) f +
      lossConstant B.length k (directionSlack e D) 1 / Z := by
  let _ : NeZero (cycleSize e D j X) := ⟨(cycleSize_pos e D X hj).ne'⟩
  have hclip := form_clip e (hD p (List.mem_cons_self ..)) B w f hS hs
  obtain ⟨t,ht,ht',h⟩ := ideal_typeII e hK U V hu α β hα hβ S hS p B hp hb hD w hw
    (clip (2*D*X) f) (clip_bound _ hf) (by rw [hclip]; exact hs) hc r
  rw [hclip] at h
  have hv : 0 ≤ volumeConstant e D := by unfold volumeConstant; positivity
  refine ((pow_le_pow_left₀ (by positivity) (physical_div e hj hX D _) _).trans h).trans ?_
  have hc' : 0 ≤ savingConstant B.length k (directionSlack e D) := by
    unfold savingConstant projectionConstant
    positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left (cycle_le_integer e hj hX ht ht' f _)
    (mul_nonneg hc' (by positivity))) _

end AstraMean.Lattice
#check AstraMean.Lattice.integer_typeII
#print AstraMean.Lattice.volumeConstant
#print AstraMean.Lattice.profileMoment
#print axioms AstraMean.Lattice.integer_typeII
