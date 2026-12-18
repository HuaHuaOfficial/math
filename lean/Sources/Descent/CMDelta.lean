import ReceiverCMCanonical
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic.FinCases

/-! RR16a. Two-isogeny quotient of the genuine analytic discriminant
using the old model's labelled kernel abscissa, not a new Legendre chart.
The scaling comparison is made BEFORE passing to any quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.WD
open PeriodPair EisensteinSeries
open scoped Classical

variable {L M : PeriodPair} {a b v : ℂ}

/-- Algebraic discriminant with differential dz on the original lattice. -/
def disc (L : PeriodPair) := L.g₂^3 - 27 * L.g₃^2

def idx (C : Chart L.lattice.toAddSubgroup) (u : Fin 2 → ℤ) : L.lattice :=
  ⟨C.w * (u 0 * (C.z:ℂ) + u 1), (C.mem _).mpr ⟨_,_,rfl⟩⟩

theorem idx_bij (C : Chart L.lattice.toAddSubgroup) : Function.Bijective (idx C) := by
  constructor
  · intro u v h
    have he : (u 0:ℂ) * C.z + u 1 = v 0 * (C.z:ℂ) + v 1 :=
      mul_left_cancel₀ C.nw (Subtype.ext_iff.mp h)
    have hi : (u 0:ℝ) * C.z.im = v 0 * C.z.im := by
      simpa using congrArg Complex.im he
    have hu : u 0 = v 0 := by exact_mod_cast mul_right_cancel₀ C.z.im_pos.ne' hi
    rw [hu] at he
    have hv : u 1 = v 1 := by exact_mod_cast add_left_cancel he
    funext i; fin_cases i
    · exact hu
    · exact hv
  · intro t
    obtain ⟨r,s,h⟩ := (C.mem t.val).mp t.property
    exact ⟨![r,s],Subtype.ext h.symm⟩

theorem scale_G (C : Chart L.lattice.toAddSubgroup) (k : ℕ) (hk : 3 ≤ k) :
    L.G k * C.w^k = 2 * riemannZeta k * ModularForm.E hk C.z := by
  let e := Equiv.ofBijective (idx C) (idx_bij C)
  have h : L.G k * C.w^k = ∑' u : Fin 2 → ℤ, eisSummand k u C.z := by
    rw [PeriodPair.G,← e.tsum_eq,← tsum_mul_right]
    apply tsum_congr
    intro u
    change ((C.w * (u 0 * (C.z:ℂ) + u 1))^k)⁻¹ * C.w^k = _
    rw [eisSummand,zpow_neg,zpow_natCast,mul_pow,mul_inv,mul_comm,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ C.nw),one_mul]
  rw [h,tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk C.z,
    show ModularForm.E hk C.z = (1/2:ℂ) • eisensteinSeriesSIF (N:=1) 0 k C.z from rfl,
    eisensteinSeriesSIF_apply 0 k C.z,smul_eq_mul]
  ring

theorem zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (show (3:ℕ)≠0 by decide)
  norm_num [Nat.factorial, show bernoulli 6 = 1 / 42 by decide +kernel] at h
  rw [h]
  ring

theorem analytic (C : Chart L.lattice.toAddSubgroup) :
    disc L = (2*(Real.pi:ℂ))^12 * Delta L.lattice.toAddSubgroup := by
  have hg2 : L.g₂*C.w^4 = 4/3 * (Real.pi:ℂ)^4 * ModularForm.E₄ C.z := by
    rw [PeriodPair.g₂,mul_assoc,scale_G C 4 (by decide),Nat.cast_ofNat,riemannZeta_four]
    unfold ModularForm.E₄
    ring
  have hg3 : L.g₃*C.w^6 = 8/27 * (Real.pi:ℂ)^6 * ModularForm.E₆ C.z := by
    rw [PeriodPair.g₃,mul_assoc,scale_G C 6 (by decide),Nat.cast_ofNat,zeta_six]
    unfold ModularForm.E₆
    ring
  apply mul_right_cancel₀ (pow_ne_zero 12 C.nw)
  rw [show disc L * C.w^12=(L.g₂*C.w^4)^3-27*(L.g₃*C.w^6)^2 by unfold disc;ring,
    hg2,hg3,Delta_chart C,Chart.value, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,
    mul_assoc ((2*(Real.pi:ℂ))^12),div_mul_cancel₀ _ (pow_ne_zero _ C.nw)]
  ring

theorem of_ne (h : Delta L.lattice.toAddSubgroup ≠ 0) :
    disc L = (2*(Real.pi:ℂ))^12 * Delta L.lattice.toAddSubgroup := by
  unfold Delta at h
  split at h
  · rename_i hc;exact analytic hc.some
  · exact (h rfl).elim

def lin (L : PeriodPair) (v : ℂ) := 3 * ℘[L] v
def res (L : PeriodPair) (v : ℂ) := 3 * (℘[L] v)^2 - L.g₂/4

theorem factor (hv : v∉L.lattice) (ht : v+v∈L.lattice) :
    disc L = 16 * (res L v)^2 * ((lin L v)^2 - 4 * res L v) := by
  have h0 := L.derivWeierstrassP_sq v hv
  rw [WP.zero_two L ht, zero_pow (by decide : 2≠0)] at h0
  have h3 : L.g₃ = 4*(℘[L] v)^3-L.g₂*℘[L] v := by linear_combination h0
  unfold disc lin res
  rw [h3]
  ring

/-- After quotient by the specified 2-point, with the differential unchanged. -/
theorem doubling (c : WP.Cover L M 1 v) :
    disc M * res L v = 16 * ((lin L v)^2 - 4 * res L v) * disc L := by
  obtain ⟨w,mw⟩ := WP.extend c.na c.ta
  have hw : w ∉ M.lattice := by
    rw [←one_mul w, c.pre]
    exact fun h => h.elim mw.nb mw.sep
  have ht : w+w ∈ M.lattice := by
    rw [←one_mul (w+w), c.pre]
    exact .inl mw.tb
  obtain ⟨d,md⟩ := WP.extend hw ht
  have hwb : ℘[M] w = -2*℘[L] v := by simpa only [one_pow,one_mul] using c.dualP mw
  obtain ⟨hd,hu⟩ := c.liftP (z:=d) mw (by simpa only [one_mul] using md.nb)
    (by simpa only [one_mul] using md.tb) (by simpa only [one_mul] using md.ba.symm)
  simp only [one_pow,one_mul] at hd
  have hb : res M w = lin L v ^ 2 - 4 * res L v := by
    have hx := md.quad
    rw [hd,hwb] at hx
    unfold lin res
    rw [hwb]
    linear_combination hx - 4 * hu
  have ha : lin M w = -2 * lin L v := by unfold lin;rw [hwb];ring
  rw [factor c.na c.ta, factor hw ht, hb, ha]
  ring

section Algebra
variable {F : Type*} [Field F]
def A (x y : F) := 3*x - 1 - y
def B (x y : F) := 3*x^2 - 2*(1+y)*x + y
def kappa (x y : F) := 16 * ((A x y)^2 - 4*B x y) / B x y
end Algebra

theorem old_coordinates (m : WP.Mark L a b) (v : ℂ) :
    let w := ℘[L] b-℘[L] a
    let X := WP.x L a b v
    let Y := WP.lam L a b
    w * A X Y = lin L v ∧ w^2 * B X Y = res L v := by
  intro w X Y
  have nw : w≠0 := sub_ne_zero.mpr m.ba
  have hx : w*X = ℘[L] v - ℘[L] a := mul_div_cancel₀ _ nw
  have hy : w^2*Y = res L a := mul_div_cancel₀ _ (pow_ne_zero 2 nw)
  have hl : w*(1+Y) = -lin L a := by
    apply mul_left_cancel₀ nw
    have hq : w^2 + lin L a * w + res L a = 0 := m.quad
    linear_combination hq + hy
  constructor
  · unfold A
    unfold lin at hl ⊢
    linear_combination 3*hx - hl
  · unfold B
    rw [show w^2*(3*X^2-2*(1+Y)*X+Y) =
       3*(w*X)^2-2*(w*(1+Y))*(w*X)+w^2*Y by ring,hx,hl,hy]
    unfold lin res
    ring

theorem transfer (c : WP.Cover L M 1 v) (m : WP.Mark L a b)
    (hL : Delta L.lattice.toAddSubgroup≠0) (hM : Delta M.lattice.toAddSubgroup≠0) :
    B (WP.x L a b v) (WP.lam L a b) ≠ 0 ∧
    Delta M.lattice.toAddSubgroup / Delta L.lattice.toAddSubgroup =
      kappa (WP.x L a b v) (WP.lam L a b) := by
  let w := ℘[L] b-℘[L] a
  have nw : w≠0 := sub_ne_zero.mpr m.ba
  obtain ⟨ha,hb⟩ := old_coordinates m v
  have hp : (2*(Real.pi:ℂ))^12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  have hs : res L v ≠ 0 := by
    intro hf
    have hg := of_ne hL
    rw [factor c.na c.ta,hf] at hg
    exact (mul_ne_zero hp hL) (by rw [←hg];ring)
  have hm : B (WP.x L a b v) (WP.lam L a b) ≠ 0 := by
    intro he
    exact hs (by rw [←hb,he,mul_zero])
  refine ⟨hm,?_⟩
  rw [kappa,div_eq_div_iff hL hm]
  apply mul_left_cancel₀ (mul_ne_zero hp (pow_ne_zero 2 nw))
  have hd := doubling c
  rw [of_ne hL, of_ne hM, ←ha, ←hb] at hd
  dsimp [w]
  linear_combination hd

#print axioms analytic
#print axioms doubling
#print axioms old_coordinates
#print axioms transfer
end DotsCurve.Center.Receiver.CM.WD
