import ReceiverTateHop

/-! A closed class-group turn for the horizontal 2-isogeny. The
proof uses the actual principal generator and no class-field theorem. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem next_step (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    Hop (jump o (dyadic (1-S.ω)) I.val)
      (jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω))) := by
  let J := I*Dyadic.prime (1-S.ω)
  obtain ⟨B,hB,h,_⟩ := clean_class (N:=2) (q:=2) (ClassGroup.mk0 J) (by decide) (by decide)
  rw [← back_jump S o hm I]
  change Hop (back S o J.val) (jump o _ J.val)
  rw [← back_class S o hB,← jump_class o _ hB]
  exact hop_at_center S o hd hm B h

theorem telescope (I : (Ideal A)⁰) (d : ℕ) :
    (∏ i ∈ Finset.range d, jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i)) =
    Delta (lattice o I.val)/Delta (lattice o (I.val*dyadic (1-S.ω)^d)) := by
  induction d with
  | zero => rw [Finset.range_zero,Finset.prod_empty,pow_zero,mul_one,div_self (Delta_ne o I)]
  | succ d ih =>
    rw [Finset.prod_range_succ,ih,jump,pow_succ,← mul_assoc I.val]
    exact div_mul_div_cancel₀ (Delta_ne o (I*(Dyadic.prime (1-S.ω))^d))

theorem turn (I : (Ideal A)⁰) :
    (∏ i ∈ Finset.range (Fintype.card (ClassGroup A)),
      jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i)) = (o.i S.y)^12 := by
  have ny : S.y ≠ 0 :=
    right_ne_zero_of_mul (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have hv : Delta (lattice o (I.val*dyadic (1-S.ω)^Fintype.card (ClassGroup A))) ≠ 0 :=
    Delta_ne o (I*(Dyadic.prime (1-S.ω))^Fintype.card (ClassGroup A))
  rw [telescope,div_eq_iff hv,S.dual,mul_comm I.val (span {S.y}),mul_comm ((o.i S.y)^12)]
  exact (scale_D o S.y ny I.val).symm

variable [Module.Finite ℤ A]

theorem horizontal (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    IsIntegral ℚ (jump o (dyadic (1-S.ω)) I.val) := by
  let P := Dyadic.prime (1-S.ω)
  let x := fun i : ℕ => jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i)
  have hh (i : ℕ) : Hop (x i) (x (i+1)) := by
    unfold x
    rw [pow_succ,← mul_assoc]
    exact next_step S o hd hm (I*P^i)
  have hz (i : ℕ) : x i ≠ 0 :=
    div_ne_zero (Delta_ne o (I*P^i)) (Delta_ne o (I*P^i*P))
  have ha : IsIntegral ℚ (o.i S.y) := IsIntegral.map_of_comp_eq (algebraMap ℤ ℚ)
    o.i (by ext;simp) (Algebra.IsIntegral.isIntegral S.y)
  have hp : IsIntegral ℚ (∏ i ∈ Finset.range (Fintype.card (ClassGroup A)), x i) := by
    unfold x
    rw [turn]
    exact ha.pow 12
  simpa only [x,pow_zero,mul_one] using cycle_integral x hh hz Fintype.card_pos hp

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.turn
#print axioms DotsCurve.Center.Receiver.CM.Tate.horizontal