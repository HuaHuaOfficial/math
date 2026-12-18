import DotsGoodAtlas

/-! Red92a. Rational translation at the actual residue of the map. For
a two-torsion center the ordinary slope is 0/0 at the center. Use the
cubic's other expression for this slope; its numerator is nonzero there
by smoothness, with no auxiliary rational point. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open scoped Classical

def phi (a b x y : ℂ) := y^2+x*y-x^3-a*x^2-b*x

lemma affine (a b x y : ℂ) : Cubic a b ![x,y,1] ↔ phi a b x y=0 := by
  change y^2*1+x*y*1=x^3+a*x^2*1+b*x*1^2 ↔ _
  unfold phi
  constructor <;> intro h <;> linear_combination h

lemma scaled (a b : ℂ) (P : T) (h : Cubic a b P) (hz : P 2≠0) :
    phi a b (P 0/P 2) (P 1/P 2)=0 := by
  apply (affine ..).mp
  refine carried ?_ h
  refine ⟨(P 2)⁻¹,inv_ne_zero hz,fun i => ?_⟩
  fin_cases i <;> simp [hz,div_eq_mul_inv,mul_comm]

/-- The line of slope s meets the cubic in two distinct finite points;
the third point reflected in y ↦ −x−y is again on the cubic. -/
lemma third (a b x y u v s : ℂ)
    (hf : phi a b x y=0) (hg : phi a b u v=0)
    (hn : x≠u) (hs : s*(x-u)=y+u+v) :
    let t := s^2+s-a-x-u
    phi a b t (x*s-y-(s+1)*t)=0 := by
  intro t
  let k := fun w => phi a b w (y+s*(w-x))
  have h₁ : k x=0 := by simpa only [k,sub_self,mul_zero,add_zero] using hf
  have h₂ : k u=0 := by
    unfold k
    rw [show y+s*(u-x)= -u-v from by linear_combination -hs]
    unfold phi at hg ⊢
    linear_combination hg
  have he : (x-u)*k t=(t-u)*k x-(t-x)*k u := by unfold k phi t; ring
  rw [h₁,h₂,mul_zero,mul_zero,sub_zero] at he
  have h₃ := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  unfold k phi at h₃
  unfold phi
  linear_combination h₃

structure Shift where
  a : ℚ
  b : ℚ
  u : ℚ
  v : ℚ
  point : phi a b u v=0
  good : (b:ℂ)≠0
  smooth : (4*(a:ℂ)+1)^2≠64*b

namespace Shift
variable (D : Shift) {P Q : T}

def two : Prop := 2*(D.v:ℂ)+D.u=0

def den (P : T) := if D.two then (P 1-D.v*P 2)*P 2 else P 0-D.u*P 2

def num (P : T) := if D.two then
  P 0^2+D.u*P 0*P 2+(D.u:ℂ)^2*P 2^2+D.a*(P 0+D.u*P 2)*P 2+D.b*P 2^2-P 1*P 2
  else P 1+((D.u:ℂ)+D.v)*P 2

lemma line (h : Cubic D.a D.b P) :
    D.num P*(P 0-D.u*P 2)=D.den P*(P 1+((D.u:ℂ)+D.v)*P 2) := by
  unfold num den
  split
  · have e := D.point
    unfold phi at e
    unfold Cubic at h
    linear_combination -h + (P 2)^3*e
  · ring

lemma bend (ht : D.two) : 3*(D.u:ℂ)^2+2*D.a*D.u+D.b-D.v≠0 := by
  intro he
  have hp := D.point
  unfold phi at hp
  unfold two at ht
  have hm : (D.u:ℂ)^2+((D.a:ℂ)+1/4)*(D.u:ℂ)+D.b = (0:ℂ) := by
    have hu : (D.u:ℂ)≠0 := by
      intro h0
      apply D.good
      rw [h0] at he ht
      linear_combination he+ht/2
    apply (mul_eq_zero.mp (show (D.u:ℂ)*((D.u:ℂ)^2+((D.a:ℂ)+1/4)*D.u+D.b)=0 from
      by linear_combination -hp + (2*(D.v:ℂ)+D.u)*ht/4)).resolve_left hu
  have hi : 8*(D.u:ℂ)+4*D.a+1=0 := by
    apply (mul_eq_zero.mp (show (D.u:ℂ)*(8*D.u+4*D.a+1)=0 from
      by linear_combination 4*he+2*ht-4*hm)).resolve_left (by
        intro hu
        apply D.good
        rw [hu] at hm
        simpa using hm)
  apply D.smooth
  linear_combination (8*(D.u:ℂ)+4*D.a+1)*hi - 64*hm

lemma nonzero (hx : P 0=D.u*P 2) (hy : P 1=D.v*P 2) (hz : P 2≠0) : D.num P≠0 := by
  rw [num,hx,hy]
  split
  · rename_i ht
    convert mul_ne_zero (D.bend ht) (pow_ne_zero 2 hz) using 1
    ring
  · rename_i ht
    change 2*(D.v:ℂ)+D.u≠0 at ht
    convert mul_ne_zero ht hz using 1
    ring

lemma den_zero (hx : P 0=D.u*P 2) (hy : P 1=D.v*P 2) : D.den P=0 := by
  unfold den
  simp [hx,hy]

lemma force (h : Cubic D.a D.b P) (ha : D.den P≠0) :
    P 2≠0 ∧ P 0≠D.u*P 2 := by
  constructor
  · intro hz
    unfold Cubic at h
    have hx : P 0=0 := eq_zero_of_pow_eq_zero (by simpa [hz] using h.symm : P 0^3=0)
    exact ha (by simp [den,hz,hx])
  · intro hx
    have hn := D.line h
    rw [hx,sub_self,mul_zero] at hn
    have he := (mul_eq_zero.mp hn.symm).resolve_left ha
    apply ha
    unfold den
    split
    · rename_i ht
      unfold two at ht
      rw [show P 1-(D.v:ℂ)*P 2=0 by linear_combination he-P 2*ht,zero_mul]
    · exact sub_eq_zero.mpr hx

end Shift
end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.third
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.line
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.bend
end

/-! Red92b. The translated triple is homogeneous in the original
triple, with a single common scalar; raw common zeros are allowed.
Its value at the actual normalized cusp is [0:1:0]. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open scoped Classical

namespace Shift

variable (D : Shift) {P Q : T}

def mid (P : T) : ℂ :=
  ((D.num P)^2+D.num P*D.den P-((D.a:ℂ)+D.u)*(D.den P)^2)*P 2-(D.den P)^2*P 0

def turn (P : T) : T :=
  ![D.den P*D.mid P,(D.num P*P 0-D.den P*P 1)*(D.den P)^2-(D.den P+D.num P)*D.mid P,
    (D.den P)^3*P 2]

theorem cubic (h : Cubic D.a D.b P) : Cubic D.a D.b (D.turn P) := by
  by_cases ha : D.den P=0
  · simp [Cubic,turn,ha]
  obtain ⟨hz,hx⟩ := D.force h ha
  let s := D.num P/D.den P
  let w := s^2+s-D.a-P 0/P 2-D.u
  let U : T := ![w,P 0/P 2*s-P 1/P 2-(s+1)*w,1]
  have he : s*(P 0/P 2-D.u) = P 1/P 2 + D.u + D.v := by
    unfold s
    field_simp
    linear_combination D.line h
  have hn : P 0/P 2 ≠ D.u := mt (div_eq_iff hz).mp hx
  have hg : Cubic D.a D.b U := (affine ..).mpr
    (third _ _ _ _ _ _ s (scaled _ _ _ h hz) D.point hn he)
  refine carried ?_ hg
  refine ⟨(D.den P)^3*P 2,mul_ne_zero (pow_ne_zero _ ha) hz,fun i => ?_⟩
  fin_cases i <;> simp [turn,U,w,s,mid] <;> field_simp <;> ring

theorem congr (h : Same P Q) : Same (D.turn P) (D.turn Q) := by
  obtain ⟨c,hc,h⟩ := h
  let r := if D.two then c^2 else c
  have hr : r≠0 := by
    unfold r
    split
    · exact pow_ne_zero 2 hc
    · exact hc
  have hd : D.den P=r*D.den Q := by
    unfold den r;rw [h,h,h];split <;> ring
  have hn : D.num P=r*D.num Q := by
    unfold num r;rw [h,h,h];split <;> ring
  have hm : D.mid P=r^2*c*D.mid Q := by
    unfold mid;rw [hd,hn,h,h];ring
  refine ⟨r^3*c,mul_ne_zero (pow_ne_zero 3 hr) hc,?_⟩
  intro i
  fin_cases i <;> simp only [turn,hd,hn,hm,h] <;> simp <;> ring

lemma at_point (hx : P 0=D.u*P 2) (hy : P 1=D.v*P 2) (hz : P 2≠0) :
    D.turn P 2=0 ∧ D.turn P ≠ 0 := by
  have h := D.den_zero hx hy
  have hb := D.nonzero hx hy hz
  have hm : D.mid P≠0 := by simpa [mid,h] using mul_ne_zero (pow_ne_zero 2 hb) hz
  refine ⟨by simp [turn,h],?_⟩
  intro he
  have hn := congrFun he 1
  simpa [turn,h,hb,hm] using hn

end Shift
end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.cubic
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.at_point
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.congr
end
