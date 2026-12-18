import AstraOrderCoordinates

/-!
# Evaluation at a chosen integral root

All elements of the order are uniquely a+bω. This constructs homomorphisms
into arbitrary commutative rings, including the 2-adic integers, by specifying
the image of ω and checking its monic equation.
-/
noncomputable section
namespace AstraQuadraticOrder
open Algebra
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A] {p : ℕ} {r ω : A}

theorem omega_coords (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) (x : A) :
    ∃ a b : ℤ, x=(a:A)+(b:A)*ω := by
  obtain ⟨b,_,hc,_⟩ := coordinates hp hr x
  have hh : 2*(x-(b:A)*ω)=(((trace ℤ A x)-b:ℤ):A) := by
    push_cast
    linear_combination hc - (b:A)*hw
  exact ⟨_,b,(sub_eq_iff_eq_add.mp (recover_scalar hp hr hw hh))⟩

theorem omega_unique (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {a b c d : ℤ} (he : (a:A)+(b:A)*ω=(c:A)+(d:A)*ω) : a=c ∧ b=d := by
  have h := congrArg (trace ℤ A) he
  rw [map_add,map_add,trace_int,trace_int,trace_mul_int,trace_mul_int,trace_one hp hr hw] at h
  have hh : 2*(a:A)+(b:A)=2*(c:A)+(d:A) := by
    have hx : 2*a+b=2*c+d := by omega
    exact_mod_cast hx
  have hd : (b:A)*r=(d:A)*r := by
    linear_combination 2*he - hh + ((d:A)-(b:A))*hw
  have hr0 : r≠0 := by
    intro hz
    have h0 : (p:A)≠0 := by exact_mod_cast hp.ne_zero
    rw [hz,zero_pow (by decide : 2≠0)] at hr
    exact (neg_ne_zero.mpr h0) hr.symm
  have hb : b=d := Int.cast_injective (mul_right_cancel₀ hr0 hd)
  exact ⟨by omega,hb⟩

omit [IsQuadraticExtension ℤ A] in
theorem omega_eq (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {c : ℤ} (hc : (p:ℤ)+1=4*c) : ω^2=ω-(c:A) := by
  have hi : (p:A)+1=4*(c:A) := by exact_mod_cast hc
  apply mul_left_cancel₀ (by norm_num : (4:A)≠0)
  linear_combination (2*ω+r-1)*hw + hr - hi

theorem evaluation {B : Type*} [CommRing B] {z : B}
    (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {c : ℤ} (hc : (p:ℤ)+1=4*c) (hz : z^2=z-(c:B)) :
    ∃ f : A →+* B, f ω=z := by
  choose a b hab using omega_coords hp hr hw
  let f : A → B := fun x => (a x:B)+(b x:B)*z
  have hf (x : A) (u v : ℤ) (h : x=(u:A)+(v:A)*ω) : f x=(u:B)+(v:B)*z := by
    obtain ⟨hu,hv⟩ := omega_unique hp hr hw ((hab x).symm.trans h)
    simp only [f,hu,hv]
  have h0 : f 0=0 := by simpa using hf 0 0 0 (by simp)
  have h1 : f 1=1 := by simpa using hf 1 1 0 (by simp)
  have hω : f ω=z := by simpa using hf ω 0 1 (by simp)
  have hadd (x y : A) : f (x+y)=f x+f y := by
    rw [hf (x+y) (a x+a y) (b x+b y) (by push_cast;linear_combination hab x + hab y)]
    dsimp [f]
    push_cast
    ring
  have hmul (x y : A) : f (x*y)=f x*f y := by
    let u := a x*a y-c*b x*b y
    let v := a x*b y+b x*a y+b x*b y
    have he : x*y=(u:A)+(v:A)*ω := by
      dsimp [u,v]
      push_cast
      linear_combination y*(hab x) + ((a x:A)+(b x:A)*ω)*(hab y) +
        (b x:A)*(b y:A)*(omega_eq hr hw hc)
    rw [hf (x*y) u v he]
    dsimp [f,u,v]
    push_cast
    linear_combination -(b x:B)*(b y:B)*hz
  exact ⟨{toFun:=f, map_one':=h1, map_mul':=hmul, map_zero':=h0, map_add':=hadd},hω⟩

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.omega_unique
#print axioms AstraQuadraticOrder.evaluation
