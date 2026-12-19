import ReciprocalSums.Descent.TateModules.TateTransport
import ReciprocalSums.Descent.TateModules.TateCycle

/-! Ratio propagation both at the marked unramified prime and at
every further conductor rise. Hop is in the inverse direction:
x is the value at the parent divided by the value at the child. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.QuadraticOrders Ideal

theorem triangle {a b c d : ℂ} (hb : b≠0) (hd : d≠0)
    (ht : 2^12*a+2^12*b+2^12*c= -48*d) (hp : 2^24*a*b*c= -(d^3)) :
    Hop (2^12*a/d) (d/b) := by
  unfold Hop
  field_simp
  linear_combination hp - (2:ℂ)^12*a*b*ht

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)

def jump (o : Oriented A f) (P I : Ideal A) := Delta (lattice o I)/Delta (lattice o (I*P))

theorem jump_class (P : Ideal A) {I J : (Ideal A)⁰}
    (h : ClassGroup.mk0 I=ClassGroup.mk0 J) :
    jump o P I.val = jump o P J.val := by
  obtain ⟨x,y,hx,hy,hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hn (x : A) (hx : x ≠ 0) : o.i x ≠ 0 := fun ht => hx (o.inj (ht.trans (map_zero _).symm))
  rw [jump,jump,← scale_D o x hx I.val,← scale_D o y hy J.val,
    ← scale_D o x hx (I.val*P),← scale_D o y hy (J.val*P),← mul_assoc (span {x}),← mul_assoc (span {y}),hxy,
    mul_div_mul_right _ _ (pow_ne_zero 12 (hn x hx)),mul_div_mul_right _ _ (pow_ne_zero 12 (hn y hy))]

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

def back (I : Ideal A) := (2:ℂ)^12 * Delta (lattice o (I*dyadic S.ω)) / Delta (lattice o I)

theorem back_jump (hm : p%8=7) (I : (Ideal A)⁰) :
    back S o (I*Dyadic.prime (1-S.ω)).val = jump o (dyadic (1-S.ω)) I.val := by
  change (2:ℂ)^12*Delta (lattice o (I.val*dyadic (1-S.ω)*dyadic S.ω)) /
    Delta (lattice o (I.val*dyadic (1-S.ω))) = _
  rw [jump,mul_assoc I.val,mul_comm (dyadic (1-S.ω)),dyadic_mul (omega_even hm S.root S.half),
    mul_comm I.val (span {(2:A)}),mul_comm ((2:ℂ)^12)]
  simpa only [map_ofNat] using congrArg
    (fun z => z/Delta (lattice o (I.val*dyadic (1-S.ω)))) (scale_D o 2 (by norm_num) I.val)

theorem back_class {I J : (Ideal A)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    back S o I.val = back S o J.val := by
  have ht := congrArg (fun z : ℂ => 2^12*z⁻¹) (jump_class o (dyadic S.ω) h)
  simpa only [jump,inv_div,← mul_div_assoc,back] using ht

theorem hop_at_center (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰)
    (hi : Clean I.val 2) : Hop (back S o I.val) (jump o (dyadic (1-S.ω)) I.val) := by
  obtain ⟨c,Y,h⟩ := normalize o S.e hd I hi
  exact triangle (Delta_ne o (I*Dyadic.prime (1-S.ω))) (Delta_ne o I)
    (center_trace o S hd hm hi h) (neighbors o S hd hm hi h)

theorem vertical_start (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰)
    (hi : Clean I.val 2) : Hop (back S o I.val) (Delta (lattice o I.val)/D o S.e I.val 1 1) := by
  obtain ⟨c,Y,h⟩ := normalize o S.e hd I hi
  apply triangle (c:=Delta (lattice o (I.val*dyadic (1-S.ω))))
    (ne o S.e hd I hi isUnit_one 1) (Delta_ne o I)
  · linear_combination center_trace o S hd hm hi h
  linear_combination neighbors o S hd hm hi h

theorem vertical_step (e : A →+* ℤ_[2]) (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    Hop (D o e I.val n u / D o e I.val (n+1) u)
      (D o e I.val (n+1) u/D o e I.val (n+2) u) := by
  rw [← mul_div_cancel₀ (D o e I.val n u) (by norm_num : (2:ℂ)^12 ≠ 0)]
  apply triangle (c:=D o e I.val (n+2) (u+2^(n+1)))
    (ne o e hd I hi hu (n+2)) (ne o e hd I hi hu (n+1))
  · linear_combination deep_trace o e hd I hi hu n
  linear_combination prod o e hd I hi hu n

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
