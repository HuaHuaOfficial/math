import ReceiverTateHorizontalUnits

/-! Simultaneous arithmetic on the whole 2-power tree.
The norm of each vertical branch is fixed by the second horizontal
branch at the first step and the monic quadratic at later steps. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
local notation "K₂" => ℂ_[2]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem cross_product (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) :
    jump o (dyadic (1-S.ω)) I.val * seq S o I.val u 0 = -4096 * back S o I.val := by
  obtain ⟨c,Y,h⟩ := normalize o S.e hd I hi
  have hz : red 1 u = red 1 1 := (red_one hu).trans (map_one _).symm
  have hk : D o S.e I.val 1 u = D o S.e I.val 1 1 := by
    unfold D;rw [H_eq o S.e I.val hz le_rfl]
  rw [seq,zero_D,hk,back,jump]
  have h₀ := Delta_ne o I
  have h₁ : Delta (lattice o (I.val*dyadic (1-S.ω)))≠0 := Delta_ne o (I*Dyadic.prime (1-S.ω))
  have h₂ := ne o S.e hd I hi isUnit_one 1
  field_simp
  linear_combination neighbors o S hd hm hi h

theorem normalized_step (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    (σ (seq S o I.val u (n+1))/4096)^2 = σ (seq S o I.val u n)/4096 *
      ((48+4096*(σ (seq S o I.val u n)/4096))*(σ (seq S o I.val u (n+1))/4096)+1) := by
  have h : σ (seq S o I.val u (n+1))^2 =
      σ (seq S o I.val u n)*((σ (seq S o I.val u n)+48)*σ (seq S o I.val u (n+1))+4096) :=
    (vertical_step o S.e hd I hi hu n).map σ
  linear_combination (1/16777216:K₂)*h

include hσ

theorem vertical_unit (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) : ‖σ (seq S o I.val u n)/4096‖ = 1 := by
  induction n with
  | zero =>
    have ht := congrArg (fun z => ‖σ z‖) (cross_product S o hd hm I hi hu)
    change ‖σ (_ * _)‖ = ‖σ (_ * _)‖ at ht
    rw [map_mul,map_mul,norm_mul,norm_mul,map_neg,map_ofNat,norm_neg,
      h_unit S o hσ hd hm I,back_as_next S o hm,h_unit S o hσ hd hm,one_mul,mul_one] at ht
    rw [norm_div,ht,dyadic_norm];norm_num
  | succ n ih => exact (branch (normalized_step S o hd I hi hu n) ih).1

theorem deep_close (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    ‖σ (E o S.e I.val n u) - 1‖ ≤ 1/16 := by
  have hu' := vertical_unit S o hσ hd hm I hi hu n
  have ht := (branch (normalized_step S o hd I hi hu n) hu').2
  rw [E_as_ratio S o hd I hi hu,map_div₀,map_mul,map_pow,map_ofNat]
  rw [div_pow,div_div_eq_mul_div] at ht
  rw [show 4096*σ (seq S o I.val u n) =
    (σ (seq S o I.val u n)/4096)*4096^2 by ring]
  exact ht

theorem table_close (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    (m : ℕ) (x : ℤ_[2]) : ‖σ (table S o I.val m x) - 1‖ ≤ 1/16 := by
  induction m generalizing x with
  | zero => exact old_close S o hσ hd hm (I*Dyadic.prime S.ω)
  | succ m ih =>
    rcases even_or_unit x with he|hu
    · obtain ⟨y,rfl⟩ := he;rw [twice];exact ih y
    rw [oddValue_at S o _ hu]
    cases m with
    | zero =>
      change ‖σ (first S o I.val) - 1‖ ≤ 1/16
      rw [eq_inv_of_mul_eq_one_left (first_norm S o hd hm I hi),map_inv₀]
      exact near_inv (old_close S o hσ hd hm (I*Dyadic.prime S.ω))
    | succ n => exact deep_close S o hσ hd hm I hi hu n

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.vertical_unit
#print axioms DotsCurve.Center.Receiver.CM.Tate.table_close