import DotsLoomHonda

/-!
# Formal uniqueness of the regularized Legendre x coordinate

A single squared equation suffices, since its linearized obstruction
in degree n is -4 (n+1). No division is performed on the integral model.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Loom.Jacobi.Lens
open PowerSeries DotsCurve.Loom.Jacobi.Germ
open scoped Classical
variable {R:Type} [CommRing R]

def tail (f:R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun i=>coeff (i+1) f

lemma tail_X {f:R⟦X⟧} (h:constantCoeff f=0) : tail f*X=f :=by
  have e:=eq_shift_mul_X_add_const f
  rw [h,map_zero,add_zero] at e
  exact e.symm

lemma tail_const (f:R⟦X⟧) : constantCoeff (tail f)=coeff 1 f := by
  rw [←coeff_zero_eq_constantCoeff_apply,tail,coeff_mk]

def Cone (A B H x:R⟦X⟧) : Prop :=
  (D x-2*x)^2=4*H^2*x*(x-A*X^2)*(x-B*X^2)

lemma D_X : D (X:R⟦X⟧)=X:=by rw [D,derivative_X,mul_one]
lemma D_const (x:R⟦X⟧) : constantCoeff (D x)=0:=by simp [D]

theorem image {a b:ℤ} (g:Lens a b) (h1:coeff 1 g.u=1) :
    ∃x:ℤ⟦X⟧,constantCoeff x=1 ∧ Cone (4*C a) (4*C b) (tail (ghost g)) x :=by
  let U:=tail g.u
  let x:=(invOfUnit U 1)^2
  let H:=tail (ghost g)
  have uc:constantCoeff U=1:=(tail_const _).trans h1
  have hu:U*X=g.u:=tail_X g.base
  have hU:U≠0:=by intro h;rw [h,map_zero] at uc;exact zero_ne_one uc
  have hx:x*U^2=1:=by
    unfold x
    rw [mul_comm,←mul_pow,mul_invOfUnit _ _ uc,one_pow]
  have hc:constantCoeff x=1:=by
    simpa only [map_mul,map_one,map_pow,uc,one_pow,mul_one] using
      congrArg constantCoeff hx
  refine ⟨x,hc,?_⟩
  have hg:D U+U=g.v*H:=by
    apply mul_right_cancel₀ (X_ne_zero : (X:ℤ⟦X⟧)≠0)
    rw [mul_assoc g.v,show H*X=ghost g from tail_X g.ghost_base,g.ghost_eq,←hu,D_mul,D_X,add_mul]
  have he:U*(D x-2*x)= -2*x*g.v*H:=by
    have hd:=congrArg D hx
    rw [D_mul,D_sq U,D_one] at hd
    apply mul_left_cancel₀ hU
    linear_combination hd - 2*x*U*hg
  have hq (r:ℤ⟦X⟧):x-r*X^2=x*(1-r*g.u^2):=by
    rw [←hu]
    linear_combination r*X^2*hx
  unfold Cone
  change (D x-2*x)^2=4*H^2*x*(x-4*C a*X^2)*(x-4*C b*X^2)
  rw [hq,hq]
  calc
    _=x*(U*(D x-2*x))^2:=by rw [mul_pow,←mul_assoc,hx,one_mul]
    _=4*H^2*x^3*g.v^2:=by rw [he];ring
    _=_:=by rw [g.good];ring

lemma top_coeff {n:ℕ} {v:R⟦X⟧} (a:R⟦X⟧) (h:X^n∣v) :
    coeff n (a*v)=constantCoeff a*coeff n v:=by
  have ht:X∣a-C (constantCoeff a):=X_dvd_iff.mpr (by simp)
  have hk:X^(n+1)∣(a-C (constantCoeff a))*v:=by rw [pow_succ'];exact mul_dvd_mul ht h
  have he:=X_pow_dvd_iff.mp hk n (by omega)
  rw [sub_mul,map_sub,coeff_C_mul,sub_eq_zero] at he
  exact he

theorem Cone.unique [IsDomain R] [CharZero R] {A B H x y:R⟦X⟧}
    (hx:Cone A B H x) (hy:Cone A B H y)
    (h0:constantCoeff H=1) (hx0:constantCoeff x=1) (hy0:constantCoeff y=1) : x=y :=by
  let P:=D x-2*x+(D y-2*y)
  let Q:=4*H^2*(x^2+x*y+y^2-(A+B)*X^2*(x+y)+A*B*X^4)
  have hp:constantCoeff P= -4:=by
    simp only [P,map_add,map_sub,map_mul,D_const,map_ofNat,hx0,hy0]
    ring
  have hq:constantCoeff Q=12:=by
    simp only [Q,map_mul,map_add,map_sub,map_pow,map_ofNat,h0,hx0,hy0,constantCoeff_X]
    ring
  have he:P*(D (x-y)-2*(x-y))=Q*(x-y):=by
    unfold Cone at hx hy
    unfold P Q
    rw [D_sub]
    linear_combination hx-hy
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht:X^n∣x-y:=X_pow_dvd_iff.mpr (fun i hi=>by rw [map_sub,ih i hi,sub_self])
    have hd:X^n∣D (x-y):=X_pow_dvd_iff.mpr (fun i hi=>by
      rw [D_coeff,X_pow_dvd_iff.mp ht i hi,mul_zero])
    have hf:=congrArg (coeff n) he
    have hh:X^n∣D (x-y)-2*(x-y):=dvd_sub hd (dvd_mul_of_dvd_right ht _)
    rw [top_coeff _ hh,top_coeff _ ht,hp,hq,map_sub,D_coeff,two_mul,map_add,map_sub] at hf
    have hne:(4:R)*((n:R)+1)≠0:=mul_ne_zero (by norm_num)
      (by rw [←Nat.cast_succ];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    apply mul_left_cancel₀ hne
    linear_combination -hf

def embed (R:Type) [CommRing R] := PowerSeries.map (Int.castRingHom R)

lemma embed_D (f:ℤ⟦X⟧) : embed R (D f)=D (embed R f):=by
  ext n
  rw [D_coeff]
  unfold embed
  rw [coeff_map,D_coeff,map_mul,map_natCast,coeff_map]

lemma embed_zero (f:ℤ⟦X⟧) : constantCoeff (embed R f)=((constantCoeff f:ℤ):R) := by
  rw [←coeff_zero_eq_constantCoeff_apply,embed,coeff_map,coeff_zero_eq_constantCoeff_apply]
  rfl

theorem Cone.embed_int {A B H x:ℤ⟦X⟧} (h:Cone A B H x) :
    Cone (embed R A) (embed R B) (embed R H) (embed R x):=by
  have hx:embed R X=X:=PowerSeries.map_X _
  unfold Cone at h ⊢
  simpa only [map_mul,map_pow,map_sub,map_ofNat,hx,embed_D] using congrArg (embed R) h

open DotsCurve.Center.Receiver.CM
theorem integer_cone {A:ℚ} {N:ℕ} (hN:QSeries.supports A N) :
    ∃x:ℤ⟦X⟧,constantCoeff x=1 ∧
      Cone (4*C (leftScale A N)) (4*C (rightScale A N)) (tail (stream A N)) x :=by
  obtain ⟨g,hg,h1⟩:=integer_stream hN
  simpa only [hg] using image g h1

theorem integral_of_cone [IsDomain R] [CharZero R] {A:ℚ} {N:ℕ}
    (hN:QSeries.supports A N) {x:R⟦X⟧}
    (hx0:constantCoeff x=1)
    (hx:Cone (embed R (4*C (leftScale A N))) (embed R (4*C (rightScale A N)))
      (embed R (tail (stream A N))) x) :
    ∃X:ℤ⟦X⟧,x=embed R X:=by
  obtain ⟨u,hu,he⟩:=integer_cone hN
  have hh:constantCoeff (embed R (tail (stream A N)))=1:=by
    rw [embed_zero,tail_const,stream_one,Int.cast_one]
  exact ⟨u,hx.unique he.embed_int hh hx0 (by rw [embed_zero,hu,Int.cast_one])⟩

#print axioms image
#print axioms Cone.unique
#print axioms integer_cone
#print axioms integral_of_cone
end DotsCurve.Loom.Jacobi.Lens
end
