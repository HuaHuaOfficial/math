import ReciprocalSums.DescentCohomology.CTFourLog
import ReciprocalSums.Descent.Norms.Pass

/-!
# An explicit integral Frobenius polynomial at two: the chord calculation

Work over the actual (possibly nonreduced) quotient O_C₂/(2); equality
there is a half-unit estimate, not just equality in the residue field.
In the minimal coordinates X=(x-1)/4 and Y=(y-x+1)/8 the Legendre
sample has reduction Y²+XY=X³+X.  At an invertible X the tangent and
the next chord are both defined even in this quotient.  Their last
intersection has X-coordinate X⁴ and is the negative of Frob².
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]

theorem two : (2:B)=0 := by
  rw [←map_ofNat red 2,red_zero,map_ofNat,two_norm] <;> norm_num

section Calculus
variable {x y v l p q j:B}

theorem short (he:y^2+x*y=x^3+x) (hv:x*v=1)
    (hl:l*x=3*x^2+1-y) (hp:p=l^2+l-x-x) :
    ∃a:B, y=a*x ∧ a^2+a=x+v ∧ l=a^2 ∧ p=x^2+v^2 ∧
      p=(a^2+a)^2 ∧ (p-x^2)*x^2=1 := by
  let a := y*v
  have hy : y=a*x := by unfold a;rw [mul_right_comm,mul_assoc,hv,mul_one]
  have hi : x^2*v^2=1 := by rw [←mul_pow,hv,one_pow]
  have ha : a^2+a=x+v := by
    rw [hy] at he
    calc
      _ = (a^2+a)*x^2*v^2 := by rw [mul_assoc,hi,mul_one]
      _ = (x^3+x)*v^2 := by linear_combination v^2*he
      _ = _ := by linear_combination x*hi+v*hv
  have hl' : l=a^2 := by
    calc
      l = l*x*v := by rw [mul_assoc,hv,mul_one]
      _ = a^2*x*v := by
        rw [hy] at hl
        linear_combination v*hl-v*x*ha-v*hv+v*x^2*two
      _ = _ := by rw [mul_assoc,hv,mul_one]
  have hp' : p=(a^2+a)^2 := by
    rw [hp,hl']
    linear_combination -(a^3+x)*two
  have hp'' : p=x^2+v^2 := by
    rw [hp',ha]
    linear_combination x*v*two
  exact ⟨a,hy,ha,hl',hp'',hp',by rw [hp'',add_sub_cancel_left,mul_comm,hi]⟩

theorem chord (he:y^2+x*y=x^3+x) (hv:x*v=1)
    (hl:l*x=3*x^2+1-y) (hp:p=l^2+l-x-x)
    (hq:q=-(l+1)*p+l*x-y)
    (hj:j*(p-x^2)=q-y^2) :
    j^2+j-p-x^2=x^4 ∧
      (-(j+1)*x^4+j*x^2-y^2)-y^4= -x^4 := by
  obtain ⟨a,hy,ha,hl',hp',hs,hh⟩:=short he hv hl hp
  have hi : x^2*v^2=1 := by rw [←mul_pow,hv,one_pow]
  have haux : (a^2+a)*x=x^2+1 := by rw [ha];linear_combination hv
  have haux' : x^2*p=x^4+1 := by rw [hp'];linear_combination hi
  have hj' : j=a^2+1+x^2 := by
    have h' : j*(p-x^2)=(a^2+1+x^2)*(p-x^2) := by
      rw [hj,hq,hl',hy]
      linear_combination haux-haux' + (x^2-(a^2+1)*p-a*x)*two
    calc
      j = j*(p-x^2)*x^2 := by rw [mul_assoc,hh,mul_one]
      _ = (a^2+1+x^2)*(p-x^2)*x^2 := by rw [h']
      _ = _ := by rw [mul_assoc,hh,mul_one]
  rw [hj',hy]
  constructor
  · rw [hs]
    linear_combination (a^2*(1+x^2)+1+x^2-a^3)*two
  have hsq : (a^2+a)^2*x^4=x^6+x^2 := by
    rw [←hs]
    linear_combination x^2*haux'
  linear_combination hsq + (x^2-(a^4+a^3+a^2)*x^4)*two

end Calculus

/-- Concrete reduction into the half-unit quotient. -/
def Sat (x:C) (a:B) : Prop := ∃ z:integers,integers.subtype z=x ∧ red z=a

namespace Sat
variable {x y:C} {a b:B}

theorem exists_of (hx:‖x‖≤1) : ∃ a, Sat x a := ⟨_,⟨x,hx⟩,rfl,rfl⟩

theorem bound (hx:Sat x a) : ‖x‖≤1 := by
  obtain ⟨u,rfl,-⟩:=hx
  exact u.property

theorem unique (hx:Sat x a) (hy:Sat x b) : a=b := by
  obtain ⟨u,rfl,rfl⟩:=hx
  obtain ⟨v,hv,rfl⟩:=hy
  exact congrArg red (Subtype.ext hv.symm)

theorem move (hx:Sat x a) (hy:‖y-x‖≤1/2) : Sat y a := by
  obtain ⟨b,hb⟩:=exists_of (x:=y) (by
    have h:=add_norm_le (hy.trans (by norm_num : (1:ℝ)/2≤1)) hx.bound
    rwa [sub_add_cancel] at h)
  obtain ⟨u,rfl,rfl⟩:=hx
  obtain ⟨v,rfl,rfl⟩:=hb
  exact ⟨v,rfl,sub_eq_zero.mp (by rw [←map_sub,red_zero,map_sub];exact hy)⟩

theorem zero_iff (hx:Sat x a) : a=0 ↔ ‖x‖≤1/2 := by
  obtain ⟨u,rfl,rfl⟩:=hx
  exact red_zero u

theorem add (hx:Sat x a) (hy:Sat y b) : Sat (x+y) (a+b) := by
  obtain ⟨u,rfl,rfl⟩:=hx
  obtain ⟨v,rfl,rfl⟩:=hy
  exact ⟨u+v,map_add ..,map_add ..⟩

theorem sub (hx:Sat x a) (hy:Sat y b) : Sat (x-y) (a-b) := by
  obtain ⟨u,rfl,rfl⟩:=hx
  obtain ⟨v,rfl,rfl⟩:=hy
  exact ⟨u-v,map_sub ..,map_sub ..⟩

theorem neg (hx:Sat x a) : Sat (-x) (-a) := by
  obtain ⟨u,rfl,rfl⟩:=hx
  exact ⟨-u,map_neg ..,map_neg ..⟩

theorem mul (hx:Sat x a) (hy:Sat y b) : Sat (x*y) (a*b) := by
  obtain ⟨u,rfl,rfl⟩:=hx
  obtain ⟨v,rfl,rfl⟩:=hy
  exact ⟨u*v,map_mul ..,map_mul ..⟩

theorem pow (hx:Sat x a) (n:ℕ) : Sat (x^n) (a^n) := by
  obtain ⟨u,rfl,rfl⟩:=hx
  exact ⟨u^n,map_pow ..,map_pow ..⟩

theorem one : Sat 1 1 := ⟨1,map_one _,map_one _⟩
theorem zero : Sat 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem nat (n:ℕ) : Sat n n := ⟨n,map_natCast ..,map_natCast ..⟩

theorem related (hx:Sat x a) (hy:Sat y b) (h:x=y) : a=b := hx.unique (h.symm ▸ hy)

theorem close (hx:Sat x a) (hy:Sat y b) (h:a=b) : ‖x-y‖≤1/2 :=
  (hx.sub hy).zero_iff.mp (sub_eq_zero.mpr h)

theorem unit (hx:Sat x a) (hy:Sat y b) (h:a*b=1) : ‖x‖=1 := by
  have hxy := Tube.unit_half ((hx.mul hy).close one h)
  rw [norm_mul] at hxy
  exact hx.bound.antisymm (hxy.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) hy.bound))

theorem inverse (hx:Sat x a) (hu:‖x‖=1) : ∃v:B, a*v=1 := by
  obtain ⟨b,hb⟩:=exists_of (x:=x⁻¹) (by rw [norm_inv,hu,inv_one] <;> norm_num)
  exact ⟨b,(hx.mul hb).related one (mul_inv_cancel₀ (Tube.unit_nonzero hu))⟩

end Sat
end ReciprocalSums.DescentCohomology.LocalTwo.Unram
end
