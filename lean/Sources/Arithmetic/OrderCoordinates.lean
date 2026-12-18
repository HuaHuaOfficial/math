import AstraQuadraticTrace

/-!
# Integral coordinates and reduction away from the discriminant

For q ≠ p, any element whose square vanishes modulo q vanishes there.
Taking traces after multiplying by both √−p and (1+√−p)/2 treats q=2
without cancelling 2 in a residue field.
-/
noncomputable section
namespace AstraQuadraticOrder
open Algebra
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A]
    {p q : ℕ} {r ω : A}

theorem coordinates (hp : p.Prime) (hr : r^2=-(p:A)) (x : A) :
    ∃ b : ℤ, trace ℤ A (r*x)= -(p:ℤ)*b ∧
      2*x=((trace ℤ A x : ℤ):A)+(b:A)*r ∧
      (trace ℤ A x)^2+(p:ℤ)*b^2=4*Algebra.norm ℤ x := by
  have ht := trace_norm hp.pos hr x
  have hd : (p:ℤ) ∣ -(trace ℤ A (r*x)) := by
    apply dvd_neg.mpr
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=2)
    refine ⟨4*Algebra.norm ℤ x-(trace ℤ A x)^2,?_⟩
    linear_combination ht
  obtain ⟨b,hb⟩ := hd
  have hu : trace ℤ A (r*x)= -(p:ℤ)*b := by linear_combination -hb
  refine ⟨b,hu,?_,?_⟩
  · have hx := coordinate_trace hp.pos hr x
    rw [hu] at hx
    push_cast at hx
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:A)≠0)
    linear_combination hx
  · rw [hu] at ht
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)
    linear_combination ht

theorem norm_nonneg (hp : p.Prime) (hr : r^2=-(p:A)) (x : A) :
    0≤Algebra.norm ℤ x := by
  obtain ⟨b,_,_,hh⟩ := coordinates hp hr x
  nlinarith [sq_nonneg (trace ℤ A x),mul_nonneg (Int.natCast_nonneg p) (sq_nonneg b)]

omit [IsDomain A] [CharZero A] [IsQuadraticExtension ℤ A] in
theorem trace_mul_int (a : ℤ) (x : A) :
    trace ℤ A ((a:A)*x)=a*trace ℤ A x := by
  simpa [zsmul_eq_mul] using (trace ℤ A).map_smul a x

omit [IsDomain A] in
theorem trace_one (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    trace ℤ A ω=1 := by
  have h := congrArg (trace ℤ A) hw
  rw [map_add,(root_invariants hp.pos hr).2] at h
  have h1 := trace_int (A:=A) 1
  have h2 := trace_mul_int (A:=A) 2 ω
  norm_num at h1 h2
  omega

theorem recover_scalar (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {x : A} {a : ℤ} (h : 2*x=(a:A)) :
    x=((trace ℤ A (ω*x):ℤ):A) := by
  have hz : (2:ℤ)*trace ℤ A (ω*x)=a := by
    rw [←trace_mul_int,Int.cast_ofNat,show 2*(ω*x)=(a:A)*ω by rw [←h];ring,
      trace_mul_int,trace_one hp hr hw,mul_one]
  apply mul_left_cancel₀ (by norm_num : (2:A)≠0)
  rw [h,←hz]
  push_cast
  rfl

omit [IsDomain A] [CharZero A] in
theorem trace_dvd (hq : q.Prime) {x : A} (h : (q:A)∣x^2) :
    (q:ℤ) ∣ trace ℤ A x := by
  have hn : (q:ℤ) ∣ Algebra.norm ℤ x := by
    apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n:=2)
    have hh := map_dvd (Algebra.norm ℤ) h
    rw [map_pow,show Algebra.norm ℤ (q:A)=(q:ℤ)^2 by simpa using norm_int (A:=A) (q:ℤ)] at hh
    exact dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hh
  have ht : (q:ℤ) ∣ trace ℤ A (x^2) := by
    obtain ⟨y,hy⟩ := h
    rw [hy]
    exact ⟨trace ℤ A y, by simpa using trace_mul_int (q:ℤ) y⟩
  rw [char_eq,map_sub,trace_mul_int,trace_int,←sq] at ht
  exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    ((dvd_sub_left (dvd_mul_of_dvd_right hn 2)).mp ht)

omit [IsDomain A] [CharZero A] in
theorem trace_mul_dvd (hq : q.Prime) {x : A} (h : (q:A)∣x^2) (z : A) :
    (q:ℤ) ∣ trace ℤ A (z*x) :=
  trace_dvd hq (by rw [mul_pow]; exact dvd_mul_of_dvd_right h _)

theorem unramified (hp : p.Prime) (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    (hq : q.Prime) (hne : q≠p) {x : A} (h : (q:A)∣x^2) : (q:A)∣x := by
  obtain ⟨b,hb,hc,_⟩ := coordinates hp hr x
  have ht := trace_mul_dvd hq h r
  rw [hb,neg_mul,dvd_neg] at ht
  have hbp : (q:ℤ)∣b := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd ht).resolve_left
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hd)))
  have hh : 2*(x-(b:A)*ω)=(((trace ℤ A x)-b:ℤ):A) := by
    push_cast
    linear_combination hc - (b:A)*hw
  have hd : (q:ℤ)∣trace ℤ A (ω*(x-(b:A)*ω)) := by
    rw [mul_sub,show ω*((b:A)*ω)=(b:A)*ω^2 by ring,map_sub,trace_mul_int]
    exact dvd_sub (trace_mul_dvd hq h ω) (dvd_mul_of_dvd_left hbp _)
  have hy : (q:A)∣x-(b:A)*ω := by
    rw [recover_scalar hp hr hw hh]
    simpa using (map_dvd (Int.castRingHom A) hd)
  exact (dvd_sub_left (dvd_mul_of_dvd_left (by
     simpa using (map_dvd (Int.castRingHom A) hbp) : (q:A)∣(b:A)) ω)).mp hy

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.coordinates
#print axioms AstraQuadraticOrder.unramified
