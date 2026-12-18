import ReceiverPeriods
import ReceiverQuotient

/-! Weight-zero Eisenstein ratio on the genuine CM class cycle.
Both the analytic value and the precise integral log at its dyadic
place enter the conclusion. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraQuadraticOrder
open scoped Classical nonZeroDivisors

namespace DyadicAt
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) (R : Reps A N q)

/-- Apply the quotient by the selected subgroup with the source
periods held fixed. The differential is normalized by 2^n. -/
def VDelta (I : Ideal A) (n : ℕ) : ℂ :=
  Delta (scale (((2:ℂ)^n)⁻¹) (lattice o (S.quotientIdeal I n))) *
    (((2:ℂ)^n)⁻¹)^12

theorem v_normal (I : Ideal A) (n : ℕ) :
    S.VDelta o I n = Delta (lattice o (S.quotientIdeal I n)) :=
  Delta_homogeneous (((2:ℂ)^n)⁻¹) (inv_ne_zero (pow_ne_zero _ (by norm_num))) _

theorem v_original (I : Ideal A) : S.VDelta o I 0 = Delta (lattice o I) := by
  rw [S.v_normal,quotientIdeal,pow_zero,mul_one]

/-- Precisely Δ² V₂²Δ / (V₂Δ)³; no logarithm of a period chosen in ℂ. -/
def eis (I : Ideal A) : ℂ :=
  (S.VDelta o I 0)^2 * S.VDelta o I 2 / (S.VDelta o I 1)^3

def ratio (I : Ideal A) (n : ℕ) := S.VDelta o I n / S.VDelta o I 0

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem v_ne (I : (Ideal A)⁰) (n : ℕ) : S.VDelta o I.val n ≠ 0 := by
  rw [S.v_normal]
  exact Delta_ne o (I * (Dyadic.prime (1-S.ω))^n)

theorem eis_ratio (I : (Ideal A)⁰) :
    S.eis o I.val = S.ratio o I.val 2 / (S.ratio o I.val 1)^3 := by
  have h₀ := S.v_ne o I 0
  have h₁ := S.v_ne o I 1
  unfold eis ratio
  field_simp

theorem all_products (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1) (n : ℕ) :
    (∏ c, S.ratio o (R.rep c).val n) = (((o.i S.y)^12)⁻¹)^n := by
  let P := Dyadic.prime (1-S.ω)
  have hn : (P^n).val ^ Fintype.card (ClassGroup A) = Ideal.span {S.y^n} := by
    change (dyadic (1-S.ω)^n)^_ = _
    rw [← pow_mul,mul_comm,pow_mul,S.dual,Ideal.span_singleton_pow]
  have h := weight_product o hu R (P^n) (S.y^n) hn Delta Delta_homogeneous
    (fun c => Delta_ne o (R.rep c))
  simp only [ratio,S.v_original,S.v_normal,quotientIdeal]
  rw [map_pow,← pow_mul,mul_comm n,pow_mul,← inv_pow] at h
  exact h

theorem eis_product (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1) :
    (∏ c, S.eis o (R.rep c).val) = o.i (S.y^12) := by
  have ny : S.y ≠ 0 :=
    right_ne_zero_of_mul (S.norm.symm ▸ pow_ne_zero _ (by norm_num : (2:A) ≠ 0))
  have hy : o.i S.y ≠ 0 := fun e => ny (o.inj (e.trans (map_zero _).symm))
  simp_rw [S.eis_ratio o]
  rw [Finset.prod_div_distrib,Finset.prod_pow,S.all_products o R hu,
    S.all_products o R hu,pow_one,map_pow]
  field_simp

/-- A center evaluated by first taking the analytic product over the
old CM classes, then descending this ONE value to the integral order
and computing minus its logarithm divided by 48 at the same place.
This does not assume integrality of any individual CM value. -/
def EisCenter (L : ℤ_[2]) : Prop :=
  ∃ u : A, (∏ c, S.eis o (R.rep c).val) = o.i u ∧ Dyadic.Log48 (S.e u) (-L)

theorem unit_center (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1) :
    ∃! L, S.EisCenter o R L ∧ IsUnit L := by
  refine ⟨-S.L,⟨⟨S.y^12,S.eis_product o R hu,?_⟩,S.unit.neg⟩,?_⟩
  · rw [map_pow,neg_neg];exact S.log
  rintro L ⟨⟨u,hv,hL⟩,_⟩
  have he := o.inj (hv.symm.trans (S.eis_product o R hu))
  rw [he,map_pow] at hL
  exact neg_injective (by rw [neg_neg];exact hL.unique S.log)

end DyadicAt
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.DyadicAt.all_products
#print axioms DotsCurve.Center.Receiver.CM.DyadicAt.eis_product
#print axioms DotsCurve.Center.Receiver.CM.DyadicAt.unit_center