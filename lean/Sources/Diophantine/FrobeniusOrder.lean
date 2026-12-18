import DotsPowerTransverse

/-! CP154. The Frobenius exponent is an actual 2-adic integer, not a
chosen natural lift. Reduction of the binomial series gives exactly
the order 2^v₂(b) for every b ≠ 0 in every residue extension. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries
variable {k : Type*} [Field k] (ρ : ℤ_[2] →+* k)

def gammaSeries (b : ℤ_[2]) : PowerSeries k :=
  PowerSeries.map ρ (binomialSeries ℤ_[2] b)

theorem gamma_add (b c : ℤ_[2]) :
    gammaSeries ρ (b+c) = gammaSeries ρ b * gammaSeries ρ c := by
  rw [gammaSeries,binomialSeries_add,map_mul]
  rfl

theorem gamma_scale (b : ℤ_[2]) (n : ℕ) :
    gammaSeries ρ (b * n) = gammaSeries ρ b ^ n := by
  induction n with
  | zero => simp [gammaSeries]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,gamma_add,ih,pow_succ]

theorem gamma_unit_order {u : ℤ_[2]} (hu : IsUnit u) :
    order (gammaSeries ρ u - 1) = 1 := by
  rw [←Nat.cast_one (R:=ENat),order_eq_nat]
  constructor
  · rw [map_sub,gammaSeries,coeff_map,binomialSeries_coeff,Ring.choose_one_right,
      smul_eq_mul,mul_one,coeff_one]
    simpa using (hu.map ρ).ne_zero
  intro i hi
  have hi0 : i=0 := by omega
  rw [hi0,coeff_zero_eq_constantCoeff_apply,map_sub,gammaSeries,constant_map,
    binomialSeries_constantCoeff,map_one,constantCoeff_one,sub_self]

variable [CharP k 2]
theorem gamma_order {b : ℤ_[2]} (hb : b ≠ 0) :
    order (gammaSeries ρ b - 1) = ↑(2^b.valuation : ℕ) := by
  let _ : CharP (PowerSeries k) 2 := charP_of_injective_ringHom C_injective 2
  let u := PadicInt.unitCoeff hb
  have he : b = (u:ℤ_[2]) * ↑(2^b.valuation : ℕ) := by
    rw [Nat.cast_pow]
    exact PadicInt.unitCoeff_spec hb
  have he' : gammaSeries ρ b - 1 =
      (gammaSeries ρ (u:ℤ_[2]) - 1)^(2^b.valuation) := by
    conv_lhs => rw [he,gamma_scale]
    rw [sub_pow_char_pow _ _ _ (p:=2),one_pow]
  rw [he',order_pow,gamma_unit_order ρ u.isUnit,nsmul_eq_mul,mul_one]

theorem gamma_nonzero {b : ℤ_[2]} (hb : b ≠ 0) :
    gammaSeries ρ b - 1 ≠ 0 := by
  apply order_eq_top.not.mp
  rw [gamma_order ρ hb]
  exact ENat.natCast_ne_top _

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.gamma_order
#print axioms DotsCurve.Horizontal.gamma_nonzero
