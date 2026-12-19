import ReciprocalSums.SimultaneousPrimes.CrossReserve
import ReciprocalSums.SimultaneousPrimes.CrossRays
import ReciprocalSums.SimultaneousPrimes.CrossLower

/-! Local density for the six-line event.  We inject the primitive
quadratic pairs into actual units of the maximal order, retaining its
exact Euler denominator rather than assuming the order is maximal. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.PrimesInNumberFields
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {k : ℕ} {F : Forms k}
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}

open ReciprocalSums.CrossSieve ReciprocalSums.Moments ReciprocalSums.Density ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice
namespace NormPlane

variable {p : ℕ}

def unitImage (N : NormPlane F e) (p : ℕ) (z : ZMod p × ZMod p) : Fibre E p :=
  Ideal.Quotient.mk _ (N.point (z.1.val:ℤ) (z.2.val:ℤ))

theorem unitImage_inj [Fact p.Prime] (N : NormPlane F e) (hi : p.Coprime N.index) :
    Function.Injective (N.unitImage p) := by
  intro a b he
  rw [unitImage,unitImage,Ideal.Quotient.eq] at he
  obtain ⟨hx,hy⟩ := N.congr_of_point he hi
  rw [← zmod_iff] at hx hy
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at hx hy
  exact Prod.ext hx hy

theorem unitImage_unit [Fact p.Prime] (N : NormPlane F e) (hi : p.Coprime N.charge)
    (z : ZMod p × ZMod p) (hz : V F z.1 z.2 none ≠ 0) : IsUnit (N.unitImage p z) := by
  have hp : p.Prime := Fact.out
  let α := N.point z.1.val z.2.val
  let n := Ideal.absNorm (gen α)
  have hn : ¬p∣n := by
    rw [show n = N.charge * (V F (z.1.val:ℤ) (z.2.val:ℤ) none).natAbs from N.ideal_norm _ _]
    intro h
    have hd := (hp.dvd_mul.mp h).resolve_left (hp.coprime_iff_not_dvd.mp hi)
    have hh := (value_iff F none (z.1.val:ℤ) (z.2.val:ℤ) p).mpr (Int.natCast_dvd.mpr hd)
    exact hz (by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hh)
  have hi' := (isUnit_iff_ne_zero.mpr
    (show (n:ZMod p) ≠ 0 from (ZMod.natCast_eq_zero_iff n p).not.mpr hn)).map (castFibre E p)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp
    (show (n:𝓞 E) ∈ Ideal.span {α} from Ideal.absNorm_mem (gen α))
  rw [map_natCast,← map_natCast (Ideal.Quotient.mk (gen (p:𝓞 E))),ha,map_mul] at hi'
  exact (IsUnit.mul_iff.mp hi').1

variable {D : Frame 6} {N : NormPlane D.forms e}
theorem Fixed.outside (h : Fixed D N) (hp : p.Prime) (hu : p ∉ D.S) :
    p.Coprime D.modulus := hp.coprime_iff_not_dvd.mpr fun hq =>
  hu ((h.good.support p).mpr ⟨hp,hq⟩)

theorem Fixed.charge_dvd (h : Fixed D N) : N.charge ∣ D.modulus :=
  (show N.charge ∣ N.bill D from dvd_mul_right _ _).trans h.nbr

theorem Fixed.phi_bound (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    [Fact p.Prime] (hu : p ∉ D.S) (hc : ReciprocalSums.CrossPeak.cut D.forms < p) :
    (p-1)^2 ≤ phiE E p := by
  let _ : Finite (Fibre E p) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Fibre E p) by rw [fibre_card hE]; exact pow_pos (NeZero.pos p) _)).2
  let _ := Fintype.ofFinite ((Fibre E p)ˣ)
  have hp := h.outside Fact.out hu
  let A := {z : ZMod p × ZMod p // V D.forms z.1 z.2 none ≠ 0}
  let f (z : A) : (Fibre E p)ˣ :=
    (N.unitImage_unit (Nat.Coprime.of_dvd_right h.charge_dvd hp) z.val z.property).unit
  have hi : Function.Injective f := by
    intro x y hx
    apply Subtype.ext
    apply N.unitImage_inj (Nat.Coprime.of_dvd_right h.idx hp)
    exact congrArg Units.val hx
  have hc' := Fintype.card_le_of_injective f hi
  unfold A at hc'
  rw [Fintype.card_subtype] at hc'
  rw [phiE,Nat.card_eq_fintype_card]
  exact (ReciprocalSums.CrossPeak.unit_card D.forms h.good.regular hc).trans hc'

def fraction (E : Type) [Field E] [NumberField E] (p : ℕ) : ℝ :=
  ((6 * (p-1):ℕ):ℝ)/(phiE E p:ℝ)

theorem Fixed.ordinary (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    (hp : p.Prime) (hu : p ∉ D.S) (hc : ReciprocalSums.CrossPeak.cut D.forms < p)
    (hb : 64 ≤ p) : Regular (fraction E) p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr : ((p:ℝ)-1)^2 ≤ (phiE E p:ℝ) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.one_lt.le,← Nat.cast_pow]
    exact_mod_cast h.phi_bound hE hu hc
  have ht : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  refine ⟨hp,hb,by unfold fraction; positivity,?_⟩
  unfold fraction
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  exact (div_le_div_iff₀ (lt_of_lt_of_le (pow_pos ht _) hr) ht).mpr
    (by nlinarith only [hr])

theorem Fixed.phi_factor (h : Fixed D N) (T : Finset ℕ) (hp : ∀ p∈T, p.Prime)
    (hu : ∀ p∈T, p ∉ D.S) :
    phiE E (N.stepSize D * (∏ p∈T,p)) = phiE E (N.stepSize D) * ∏ p∈T,phiE E p := by
  have hi : (N.stepSize D).Coprime (∏ p∈T,p) := by
    have ho : D.modulus.Coprime (∏ p∈T,p) := Nat.coprime_prod_right_iff.mpr
      (fun p hq => (h.outside (hp p hq) (hu p hq)).symm)
    exact Nat.Coprime.of_dvd_left (dvd_mul_right _ _) (h.coprime ho)
  have hm : modulus (ReciprocalSums.PrimesInNumberFields.index T hp) = ∏ p∈T,p :=
    Finset.prod_coe_sort T id
  rw [phi_mul E hi,← hm,phi_prod E (ReciprocalSums.PrimesInNumberFields.index_inj T hp)]
  exact congrArg (fun z => phiE E (N.stepSize D)*z) (Finset.prod_coe_sort T (phiE E))

end NormPlane

end ReciprocalSums.CrossKai
