import ReceiverFirstNeighbors

/-! At conductor two, V² is horizontal after its first (vertical)
step. Multiplicative support is at *units*, including the missing pair
consisting of the disk center and the order-two lift. The correct
disk center is represented by Iw, not I. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)

theorem scale_D (x : A) (hx : x ≠ 0) (I : Ideal A) :
    Delta (lattice o (span {x}*I)) * (o.i x)^12 = Delta (lattice o I) := by
  have hn : o.i x≠0 := fun h => hx (o.inj (h.trans (map_zero _).symm))
  have h := Delta_homogeneous (o.i x) hn (lattice o I)
  unfold lattice at *
  rw [scale_image,scale_ideal] at h
  exact h

theorem old (hm : p%8=7) (I : Ideal A) :
    S.eis o (I*dyadic S.ω) =
    (2:ℂ)^24 * Delta (lattice o (I*dyadic S.ω))^2 *
      Delta (lattice o (I*dyadic (1-S.ω))) / Delta (lattice o I)^3 := by
  have h (J : Ideal A) :
      Delta (lattice o (span {(2:A)}*J)) = Delta (lattice o J)/(2:ℂ)^12 := by
    apply (eq_div_iff (by norm_num : (2:ℂ)^12 ≠ 0)).mpr
    simpa only [map_ofNat] using scale_D o 2 (by norm_num) J
  have hp : I*dyadic S.ω*dyadic (1-S.ω) = span {(2:A)}*I := by
    rw [mul_assoc,dyadic_mul (omega_even hm S.root S.half),mul_comm]
  rw [DyadicAt.eis,S.v_original,S.v_normal,S.v_normal,
    DyadicAt.quotientIdeal,DyadicAt.quotientIdeal,pow_two (dyadic (1-S.ω)),pow_one,
    ← mul_assoc (I*dyadic S.ω) (dyadic (1-S.ω)),hp,
    mul_assoc (span {(2:A)}) I (dyadic (1-S.ω)),h,h]
  ring

def first (I : Ideal A) : ℂ :=
  D o S.e I 1 1 ^2 * (Delta (lattice o (I*dyadic (1-S.ω))) * (2:ℂ)⁻¹^12) /
    (Delta (lattice o I) * (2:ℂ)⁻¹^12)^3

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem first_norm (hd : 2∣N) (hm : p%8=7)
    (J : (Ideal A)⁰) (hi : Clean J.val 2) :
    first S o J.val * S.eis o (J.val*dyadic S.ω) = 1 := by
  obtain ⟨c,Y,h⟩ := normalize o S.e hd J hi
  have hv := neighbors o S hd hm hi h
  have h₀ := Delta_ne o J
  rw [first,old S o hm]
  calc
    _ = ((2:ℂ)^24 * Delta (lattice o (J.val*dyadic S.ω)) *
      Delta (lattice o (J.val*dyadic (1-S.ω))) * D o S.e J.val 1 1)^2 /
      (Delta (lattice o J.val)^3)^2 := by ring
    _ = _ := by rw [hv,neg_sq,div_self];exact pow_ne_zero _ (pow_ne_zero _ h₀)

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.old
#print axioms DotsCurve.Center.Receiver.CM.Tate.first_norm