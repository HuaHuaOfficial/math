import ReceiverTate
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Purely algebraic certificate for the horizontal cycle. If x_i are
successive two-neighbor ratios, each is integral over ℚ[x₀].
The *actual* CM product along a class-group turn is nonzero algebraic.
Consequently x₀⁻¹ is integral over ℚ[x₀], impossible for a transcendental
x₀ by evaluating its polynomial ring at zero. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open Algebra Polynomial
open scoped Classical

def Hop (x y : ℂ) : Prop := y^2=x*((x+48)*y+4096)

theorem Hop.integral {x y : ℂ} (h : Hop x y)
    (R : Type) [CommRing R] [Algebra R ℂ] [Algebra ℚ R] [IsScalarTower ℚ R ℂ]
    (hx : IsIntegral R x) : IsIntegral R y := by
  have h₂ : IsIntegral ℚ ((2:ℂ)⁻¹) := (show IsIntegral ℚ (2:ℂ) from isIntegral_natCast 2).inv
  have hc : IsIntegral R (x*(x+48)*2⁻¹) :=
    (hx.mul (hx.add (isIntegral_natCast 48))).mul h₂.tower_top
  have hp : IsIntegral R ((y-x*(x+48)*2⁻¹)^2) := by
    rw [show (y-x*(x+48)*2⁻¹)^2=(x*(x+48)*2⁻¹)^2+x*4096 by
      unfold Hop at h;linear_combination h]
    exact (hc.pow 2).add (hx.mul (isIntegral_natCast 4096))
  simpa only [sub_add_cancel] using (IsIntegral.of_pow (by decide : 0<2) hp).add hc

theorem integral_of_inverse {x : ℂ} (hn : x ≠ 0) (hi : IsIntegral ℚ[x] x⁻¹) :
    IsIntegral ℚ x := by
  by_contra h
  have ht : Transcendental ℚ x := fun ha => h ha.isIntegral
  let R := ℚ[x]
  let b : R := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hup : IsUnit (algebraMap R (integralClosure R ℂ) b) := by
    exact IsUnit.of_mul_eq_one (⟨x⁻¹,hi⟩ : integralClosure R ℂ)
      (Subtype.ext (mul_inv_cancel₀ hn))
  have hf : Function.Injective (algebraMap R (integralClosure R ℂ)) := fun _ _ he =>
    Subtype.ext (congrArg (fun z : integralClosure R ℂ => z.val) he)
  letI : IsLocalHom (algebraMap R (integralClosure R ℂ)) :=
    RingHom.IsIntegral.isLocalHom (algebraMap_isIntegral_iff.mpr
      (inferInstance : Algebra.IsIntegral R (integralClosure R ℂ))) hf
  have hu := isUnit_of_map_unit (algebraMap R (integralClosure R ℂ)) b hup
  let ρ := Algebra.adjoin.evalOfTranscendental x ht (0:ℚ)
  have hb : ρ b = 0 :=
    (Algebra.adjoin.evalOfTranscendental_eq_zero_iff x ht b (0:ℚ)).mpr
      (by rw [map_zero,sub_zero])
  exact (hu.map ρ).ne_zero hb

theorem cycle_integral (x : ℕ→ℂ) (h : ∀ i, Hop (x i) (x (i+1)))
    (hn : ∀ i, x i ≠ 0) {d : ℕ} (hd : 0<d)
    (hp : IsIntegral ℚ (∏ i ∈ Finset.range d, x i)) :
    IsIntegral ℚ (x 0) := by
  let R := ℚ[x 0]
  have hall (n : ℕ) : IsIntegral R (x n) := by
    induction n with
    | zero =>
      exact isIntegral_algebraMap (x := (⟨x 0,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : R))
    | succ n ih => exact (h n).integral R ih
  apply integral_of_inverse (hn 0)
  have hw : IsIntegral R (∏ i ∈ (Finset.range d).erase 0, x i) :=
    IsIntegral.prod x (fun i _ => hall i)
  have tv : IsIntegral R (∏ i ∈ Finset.range d, x i)⁻¹ := hp.inv.tower_top
  have hy : (∏ i ∈ (Finset.range d).erase 0,x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hyx := hw.mul tv
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hd),mul_inv,mul_left_comm,
    mul_inv_cancel₀ hy,mul_one] at hyx
  exact hyx

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.cycle_integral