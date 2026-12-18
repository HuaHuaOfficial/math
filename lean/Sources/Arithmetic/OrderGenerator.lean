import AstraOrderClass
import AstraOrderSplit

/-!
# An odd-power generator with primitive coordinates
-/
noncomputable section
namespace AstraQuadraticOrder
open Algebra Ideal
open scoped nonZeroDivisors
variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A}

theorem power_generator [Fintype (ClassGroup A)] (hi : I≠0) :
    ∃ x : A, I ^ Fintype.card (ClassGroup A)=span {x} := by
  let h := mem_nonZeroDivisors_of_ne_zero hi
  let n := Fintype.card (ClassGroup A)
  have hp : (I^n).IsPrincipal := by
    rw [←ClassGroup.mk0_eq_one_iff (pow_mem h n),←SubmonoidClass.mk_pow,map_pow]
    · exact pow_card_eq_one
    exact h
  exact (Submodule.isPrincipal_iff _).mp hp

variable [CharZero A] [IsQuadraticExtension ℤ A] {p : ℕ} {r ω : A}

theorem primitive_trace (hp : p.Prime) (hm : p%8=7) (hr : r^2=-(p:A))
    (hw : 2*ω=1+r) {x : A} {n : ℕ} (hI : dyadic ω^n=span {x})
    (hn : (2:ℤ)∣Algebra.norm ℤ x) : ¬(2:ℤ)∣trace ℤ A x := by
  intro ht
  have hq : (2:A)∣x^2 := by
    rw [char_eq]
    apply dvd_sub
    · apply dvd_mul_of_dvd_left
      simpa using map_dvd (Int.castRingHom A) ht
    simpa using map_dvd (Int.castRingHom A) hn
  have hq' : (2:A)∣x :=
    unramified hp hr hw Nat.prime_two (by omega) (by simpa using hq)
  apply dyadic_primitive (omega_even hm hr hw) (odd_trace (trace_one hp hr hw)) n
  rw [hI,span_singleton_le_span_singleton]
  exact hq'

variable [Module.Finite ℤ A] [Fintype (ClassGroup A)]

theorem generator (hp : p.Prime) (hm : p%8=7) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    let h := Fintype.card (ClassGroup A)
    ∃ (x : A) (b : ℤ), dyadic ω^h=span {x} ∧ Algebra.norm ℤ x=2^h ∧
      2*x=((trace ℤ A x:ℤ):A)+(b:A)*r ∧
      (trace ℤ A x)^2+(p:ℤ)*b^2=2^(h+2) ∧
      (¬(2:ℤ)∣trace ℤ A x) ∧ ¬(2:ℤ)∣b := by
  let h := Fintype.card (ClassGroup A)
  have hI : dyadic ω≠0 := by
    intro hz
    have he := dyadic_two ω
    rw [hz] at he
    exact (by norm_num : (2:A)≠0) he
  obtain ⟨x,hx⟩ := power_generator hI
  have hn : Algebra.norm ℤ x=2^h := by
    have he := congrArg absNorm hx
    rw [map_pow,(dyadic_norm hp hm hr hw).1,absNorm_span_singleton] at he
    rw [←Int.natAbs_of_nonneg (norm_nonneg hp hr x),←he,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨b,_,hc,he⟩ := coordinates hp hr x
  have hd : (2:ℤ)∣Algebra.norm ℤ x := by
    rw [hn]
    exact dvd_pow_self _ Fintype.card_ne_zero
  have ha := primitive_trace hp hm hr hw hx hd
  refine ⟨x,b,hx,hn,hc,?_,ha,?_⟩
  · rw [he,hn,pow_add]
    ring
  intro hb
  apply ha
  apply (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow (n:=2)
  apply (dvd_add_left (dvd_mul_of_dvd_right
    (dvd_trans hb (dvd_pow_self _ (by decide : (2:ℕ)≠0))) (p:ℤ))).mp
  rw [he]
  exact dvd_mul_of_dvd_right hd _

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.power_generator
#print axioms AstraQuadraticOrder.primitive_trace
#print axioms AstraQuadraticOrder.generator
