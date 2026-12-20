import ReciprocalSums.Descent.FreyCurves.Model
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The quadratic comparison scalar is the product of the two Fourier
Gauss sums, with the same sign as the 2-good integral model. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity WeierstrassCurve ZMod
open scoped Classical

variable {K d X Y T U V p:ℕ} {ε m:ℚ}
section
open MulChar AddChar
variable [Fact p.Prime]

def quad (p:ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

def tau (p:ℕ) [Fact p.Prime] := gaussSum (quad p) stdAddChar

theorem quad_ne (h:p≠2) : quad p ≠ 1 :=
  (ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one ((ringChar_zmod_n p).substr h))

theorem quad_q (p:ℕ) [Fact p.Prime] : (quad p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem tau_sq (h:p≠2) : tau p ^ 2 = (χ₄ p:ℂ)*p := by
  refine (gaussSum_sq (χ:=quad p) (quad_ne h) (quad_q p) (isPrimitive_stdAddChar p)).trans ?_
  change ((quadraticChar (ZMod p) (-1):ℂ) * (Fintype.card (ZMod p):ℂ)) = _
  rw [quadraticChar_neg_one ((ringChar_zmod_n p).substr h),ZMod.card]

theorem weight (h:p≠2) (n:ℕ) :
    ∑ j:ZMod p, (quadraticChar (ZMod p) j:ℂ) * stdAddChar ((n:ZMod p)*j) =
      (quadraticChar (ZMod p) n:ℂ) * tau p := by
  by_cases hz : (n:ZMod p)=0
  · simp only [hz,zero_mul,map_zero_eq_one,mul_one,MulChar.map_zero,Int.cast_zero]
    rw [←Int.cast_sum,quadraticChar_sum_zero ((ringChar_zmod_n p).substr h),Int.cast_zero]
  let u := Units.mk0 (n:ZMod p) hz
  have h₀ := gaussSum_mulShift_eq (quad p) stdAddChar u
  rw [(quad_q p).inv] at h₀
  simpa only [gaussSum,mulShift_apply,quad,ringHomComp_apply,Int.coe_castRingHom,
      tau,u,Units.val_mk0,mul_comm] using h₀
end

section
variable [Fact U.Prime] [Fact V.Prime]

theorem joint (hU:U≠2) (hV:V≠2) : (tau U*tau V)^2=(B U V:ℂ) := by
  rw [mul_pow,tau_sq hU,tau_sq hV,B,Nat.cast_mul,map_mul]
  push_cast
  ring

end

def plane (b h:ℤ) (x y:ℂ) : ℂ :=
  y^2+x*y - (x^3 + ((model b h).a₂:ℂ)*x^2 + ((model b h).a₄:ℂ)*x)

-- On affine coordinates of the fixed Legendre model: x_f=(B x-A)/4,
-- 2 y_f+x_f=B sqrt(B) y/4.
def fx (a b:ℤ) (x:ℂ) : ℂ := (b*x-a)/4
def fy (a b:ℤ) (g x y:ℂ) : ℂ := (b*g*y-4*fx a b x)/8

theorem exact_plane (s:Frame d X Y T U V m) {g:ℂ} (hg:g^2=(B U V:ℂ))
    (x y:ℂ) :
    plane (B U V) (H d X Y U V) (fx (A T U V) (B U V) x)
      (fy (A T U V) (B U V) g x y) =
      (B U V:ℂ)^3/64*(y^2-x*(x-1)*(x-(m:ℂ))) := by
  have hb : B U V%4=1 := (sign s.zodd).2
  have ha : (A T U V:ℂ)=(B U V:ℂ)+16*(H d X Y U V:ℂ) := by
    rw [(difference s).1]
    push_cast; rfl
  have hm : (A T U V:ℂ)=(B U V:ℂ)*(m:ℂ) := by
    simpa only [Rat.cast_intCast,Rat.cast_mul] using congrArg (Rat.cast:ℚ→ℂ) (difference s).2
  have he : 4*(((B U V-1)/4:ℤ):ℂ)=(B U V:ℂ)-1 := by
    have h : 4*((B U V-1)/4)=B U V-1 := by omega
    exact_mod_cast h
  unfold plane fy fx
  simp only [model,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [show (H d X Y U V:ℂ)=((A T U V:ℂ)-(B U V:ℂ))/16 by linear_combination -ha/16]
  linear_combination
    (B U V:ℂ)^2*y^2/64*hg -
    ((B U V:ℂ)*x-(A T U V:ℂ))^2/64*he +
    (B U V:ℂ)^2*x*(x-1)/64*hm

theorem fx_back (a b:ℤ) (hb:(b:ℂ)≠0) (x:ℂ) :
    (4*fx a b x+a)/b=x := by
  unfold fx
  field_simp
  ring

theorem fy_back (a b:ℤ) (hb:(b:ℂ)≠0) {g:ℂ} (hg:g≠0) (x y:ℂ) :
    (8*fy a b g x y+4*fx a b x)/(b*g)=y := by
  unfold fy
  field_simp
  ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

/-! The comparison is an admissible Weierstrass variable change over
the genuine splitting field. The conjugate change sends (x,y) to
(x,−y) on the very same Legendre equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity WeierstrassCurve
variable {d X Y T U V:ℕ} {m:ℚ}

variable {k : Type*} [Field k] [CharZero k]

def affine (a:k) {g:k} (hg:g≠0) : VariableChange k :=
  ⟨Units.mk0 (g/2) (div_ne_zero hg (by norm_num)),-a/4,-1/2,a/8⟩

theorem exact_change (s:Frame d X Y T U V m)
    {g:k} (h:g^2=(B U V:k)) (hg:g≠0) :
    affine (A T U V:k) hg • ((curve d X Y U V).map (Int.castRingHom k)) =
      ReciprocalSums.EllipticCurves.E (m:k) := by
  have hh : (A T U V:k)=(B U V:k)+16*(H d X Y U V:k) := by
    rw [(difference s).1]
    push_cast
    <;> rfl
  have hm : (A T U V:k)=(B U V:k)*(m:k) := by
    simpa only [Rat.cast_intCast,Rat.cast_mul] using congrArg (Rat.cast:ℚ→k) (difference s).2
  have he : (4:k)*(((B U V-1)/4:ℤ):k)=(B U V:k)-1 := by
    have hb := (sign s.zodd).2
    have h' : 4*((B U V-1)/4)=B U V-1 := by omega
    exact_mod_cast h'
  have hh' : (H d X Y U V:k) = ((A T U V:k)-(B U V:k))/16 := by
    linear_combination -hh/16
  have he' : (((B U V-1)/4:ℤ):k) = ((B U V:k)-1)/4 := by linear_combination he/4
  apply WeierstrassCurve.ext <;>
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,ReciprocalSums.EllipticCurves.E,curve,affine,
      WeierstrassCurve.map,model,Int.coe_castRingHom,Int.cast_one,Int.cast_zero,
      Int.cast_mul,Int.cast_add,Int.cast_ofNat,Units.val_inv_eq_inv_val,Units.val_mk0,
      hh',he',hm,←h] <;> field_simp <;> ring

theorem conjugate {x y g:k} (a b:k) :
    (b*(-g)*y-4*((b*x-a)/4))/8=(b*g*(-y)-4*((b*x-a)/4))/8 := by ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
