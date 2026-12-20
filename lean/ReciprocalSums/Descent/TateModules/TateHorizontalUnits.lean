import ReciprocalSums.Descent.TateModules.TateValuation
import ReciprocalSums.Descent.TateModules.TateValues

/-! A principal turn forces *every* individual horizontal jump
to be a 2-adic unit. No assumption about Frobenius is used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.QuadraticOrders Ideal
open IsUltrametricDist
local notation "K₂" => ℂ_[2]

theorem near_inv {z : K₂} (h : ‖z-1‖ ≤ 1/16) : ‖z⁻¹-1‖ ≤ 1/16 := by
  have hz : ‖z‖=1 := by simpa using one_plus (x:=z-1) (by linarith)
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  rw [← one_div,div_sub_one hn,norm_div,hz,div_one,norm_sub_rev]
  exact h

theorem h_local {x y : K₂} (hx : ‖x‖=1) (hy : ‖y‖=1) (h : y^2=x*((x+48)*y+4096)) :
    ‖x^2/y-1‖ ≤ 1/16 := by
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy];norm_num)
  change ‖x^2/y-1‖≤1/16
  rw [show x^2/y-1= -(x*(48*y+4096))/y^2 by field_simp;linear_combination -h,
    norm_div,norm_neg,norm_mul,hx,norm_pow,hy]
  norm_num
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul,hy,mul_one];exact forty_norm
  rw [dyadic_norm];norm_num

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

include hσ

theorem horizontal_turn (I : (Ideal A)⁰) :
    (∏ i ∈ Finset.range (Fintype.card (ClassGroup A)),
      ‖σ (jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i))‖) = 1 := by
  rw [← norm_prod,← map_prod,turn,map_pow,hσ,← map_pow]
  obtain ⟨z,hz⟩ := S.log 0
  simp only [pow_zero,pow_one,mul_one,one_mul] at hz
  rw [hz,map_add,map_one,map_mul,map_ofNat]
  apply one_plus
  rw [norm_mul,incl_norm]
  exact ((mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
    forty_norm).trans_lt (by norm_num)

theorem h_lower (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    1 ≤ ‖σ (jump o (dyadic (1-S.ω)) I.val)‖ := by
  let P := Dyadic.prime (1-S.ω)
  let x := fun i : ℕ => ‖σ (jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i))‖
  by_contra! hx
  have hr (n : ℕ) : x n < 1 := by
    induction n with
    | zero => simpa only [x,pow_zero,mul_one] using hx
    | succ n ih =>
      unfold x
      rw [pow_succ,← mul_assoc]
      exact below ((next_step S o hd hm (I*P^n)).map σ) ih
  have hc : (∏ i ∈ Finset.range (Fintype.card (ClassGroup A)),x i) = 1 :=
    horizontal_turn S o hσ I
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr Fintype.card_pos)] at hc
  have hle := Finset.prod_le_one₀ (s:=(Finset.range (Fintype.card (ClassGroup A))).erase 0)
    (f:=x) (fun i _ => norm_nonneg _) (fun i _ => (hr i).le)
  exact (hr 0).not_ge (hc ▸ (mul_le_of_le_one_right (show 0 ≤ x 0 from norm_nonneg _) hle))

theorem h_unit (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    ‖σ (jump o (dyadic (1-S.ω)) I.val)‖ = 1 := by
  let P := Dyadic.prime (1-S.ω)
  have hc := horizontal_turn S o hσ I
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr Fintype.card_pos),pow_zero,mul_one] at hc
  refine le_antisymm ?_ (h_lower S o hσ hd hm I)
  conv_rhs => rw [← hc]
  exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀
    (fun i _ => h_lower S o hσ hd hm (I*P^i)))

theorem old_close (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    ‖σ (S.eis o I.val)-1‖ ≤ 1/16 := by
  rw [eis_as_ratio,map_div₀,map_pow]
  let x := σ (jump o (dyadic (1-S.ω)) I.val)
  let y := σ (jump o (dyadic (1-S.ω)) (I.val * dyadic (1-S.ω)))
  have hx : ‖x‖=1 := h_unit S o hσ hd hm I
  have hy : ‖y‖=1 := h_unit S o hσ hd hm (I*Dyadic.prime (1-S.ω))
  have h : y^2=x*((x+48)*y+4096) := (next_step S o hd hm I).map σ
  exact h_local hx hy h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
