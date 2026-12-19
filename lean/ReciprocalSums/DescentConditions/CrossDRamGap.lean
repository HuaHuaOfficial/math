import ReciprocalSums.DescentConditions.CrossDLevels
import ReciprocalSums.LocalRamification.RamGap

/-! The signed anti-invariant point cannot lie anywhere on the closed
node annulus. The two outer gaps are measured in units of the corresponding
end, not at the same scale. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
variable {j n:ℕ}

private theorem y_bound {x y m:C₂} (P:(E m).Nonsingular x y)
    (hu:‖U m‖≤‖X x‖) (hx:‖X x‖≤1) : ‖Y x y‖≤‖X x‖ := by
  by_contra! h
  have hh : ‖Y x y‖^2 ≤ ‖X x‖^2 := by
    rw [sq (‖Y x y‖)]
    conv_lhs => rhs; rw [←norm_dominates h]
    rw [←norm_mul,show Y x y * (Y x y + X x) =
        (X x)^3+4*U m*(X x)^2+U m*X x by linear_combination scale P]
    apply add_norm_le
    · apply add_norm_le
      · rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hx (by decide)
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        ((Tube.mul_unit nfour.le (hu.trans hx)).trans (by norm_num))
    rw [norm_mul,sq]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  exact (pow_lt_pow_left₀ h (norm_nonneg _) (by decide: (2:ℕ)≠0)).not_ge hh

variable {ζ x y:A₂}
theorem node_ram_gap (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) {d:ℚ}
    (s:Depth (d:C₂) j) (P:(E (d:C₂)).Nonsingular (evaluate2 x) (evaluate2 y))
    (hf:∀g∈inertia,g ζ=ζ → g x=x ∧ g y=y)
    (ha:∀g∈inertia,g ζ= -ζ → g x=x ∧ g y= -y) :
    (‖X (evaluate2 x)‖/‖U (d:C₂)‖)^(2^n:ℕ) ≤ 1/2 ∨
      2 ≤ ‖X (evaluate2 x)‖^(2^n:ℕ) := by
  have hx:held (ζ^2) ((x-1)/4) := by
    intro g hg hz
    rw [map_pow] at hz
    have ex:g x=x:=(sq_eq_sq_iff_eq_or_eq_neg.mp hz).elim
      (fun h=>(hf g hg h).1) (fun h=>(ha g hg h).1)
    rw [map_div₀,map_sub,map_one,map_ofNat,ex]
  have he:evaluate2 ((x-1)/4)=X (evaluate2 x):=by rw [map_div₀,map_sub,map_one,map_ofNat,X]
  by_cases hlo:‖X (evaluate2 x)‖<‖U (d:C₂)‖
  · let r:A₂:=(1-(d:A₂))/16
    have hr:evaluate2 r=U (d:C₂) := by simp only [r,Unram.U,map_div₀,map_sub,map_one,map_ofNat,map_ratCast]
    have hu:held (ζ^2) (((x-1)/4)/r) := by
      intro g hg hz
      rw [map_div₀,hx g hg hz]
      simp only [r,map_div₀,map_sub,map_one,map_ofNat,map_ratCast]
    left
    rw [←he,←hr,←norm_div,←map_div₀]
    exact gap_down (prior hζ) hu (by
      rw [map_div₀,norm_div,he,hr,div_lt_one s.pos]; exact hlo)
  have hux:=le_of_not_gt hlo
  have hs:1<‖X (evaluate2 x)‖:=by
    by_contra! hxm
    have hp:=s.pos.trans_le hux
    have hx0:evaluate2 x-1≠0 := by
      intro h
      simp [X,h] at hp
    have hs:held (ζ^2) (y/(x-1)/ζ-1) := by
      intro g hg hz
      rw [map_pow] at hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with e|e
      · simp [e,(hf g hg e).1,(hf g hg e).2]
      · simp [e,(ha g hg e).1,(ha g hg e).2]
        rw [neg_div,neg_div_neg_eq]
    apply (signed_gap hζ hs).not_ge
    have id:(evaluate2 (y/(x-1))-1)*X (evaluate2 x)=
        2*Y (evaluate2 x) (evaluate2 y) := by
      rw [map_div₀,map_sub,map_one,X,Y]
      field_simp
      <;> ring
    have hid:=congrArg norm id
    rw [norm_mul,norm_mul,two_norm] at hid
    apply le_of_mul_le_mul_right _ hp
    rw [hid]
    exact mul_le_mul_of_nonneg_left (y_bound P hux hxm) (by norm_num)
  have hi:held (ζ^2) (((x-1)/4)⁻¹) :=
    fun g hg h=>by rw [map_inv₀,hx g hg h]
  have hi':‖evaluate2 (((x-1)/4)⁻¹)‖<1 := by rw [map_inv₀,he,norm_inv];exact inv_lt_one_of_one_lt₀ hs
  have h:=gap_down (prior hζ) hi hi'
  rw [map_inv₀,he,norm_inv,inv_pow,one_div] at h
  exact Or.inr ((inv_le_inv₀ (by positivity) (by norm_num)).mp h)

end ReciprocalSums.CrossDyad.Node
