import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact genus-one quotient on the x-coordinate, before specialization.
Choose representatives of a finite quotient of period lattices.  A finite
product is periodic on the enlarged lattice. The analytic numerator away
from the origin is even. Its double divided difference removes the common
double pole, without assuming an isogeny formula or a modular polynomial.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCM.Norm
open Filter PeriodPair Finset
open scoped Classical Topology

structure Cover (L M : PeriodPair) (J : Type*) [AddCommGroup J] where
  rep : J → ℂ
  zero : rep 0 = 0
  le : L.lattice ≤ M.lattice
  mem : ∀ j, rep j ∈ M.lattice
  add : ∀ j r, rep j + rep r - rep (j+r) ∈ L.lattice
  sep : ∀ j, rep j ∈ L.lattice → j=0
  all : ∀ t ∈ M.lattice, ∃ j, t-rep j ∈ L.lattice

def marked (L : PeriodPair) (a b z : ℂ) : ℂ :=
  (℘[L] z-℘[L] a)/(℘[L] b-℘[L] a)

private theorem periodic_sub {L : PeriodPair} {z w : ℂ} (h : z-w∈L.lattice) :
    ℘[L] z=℘[L] w := by
  have hx := L.weierstrassP_add_coe w ⟨z-w,h⟩
  change ℘[L] (w+(z-w))=℘[L] w at hx
  rw [show w+(z-w)=z by abel] at hx
  exact hx

private theorem analytic_prod {J : Type*} (s : Finset J) (f : J → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact analyticAt_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem pole (L : PeriodPair) (z : ℂ) :
    L.weierstrassPExcept 0 z=℘[L] z-1/z^2 := by
  simpa [sub_eq_add_neg] using L.weierstrassPExcept_def 0 z

namespace Cover
variable {L M : PeriodPair} {J : Type*} [AddCommGroup J] [Fintype J]
variable (C : Cover L M J) (a : ℂ)

def numerator (z : ℂ) := ∏ j : J, (℘[L] (z+C.rep j)-℘[L] a)

def rest (z : ℂ) := ∏ j ∈ univ.erase (0:J), (℘[L] (z+C.rep j)-℘[L] a)

theorem split (z : ℂ) :
    C.numerator a z=(℘[L] z-℘[L] a)*C.rest a z := by
  unfold numerator rest
  rw [← Finset.mul_prod_erase univ (fun j => ℘[L] (z+C.rep j)-℘[L] a) (mem_univ 0),
    C.zero,add_zero]

theorem periodic (z t : ℂ) (ht : t∈M.lattice) :
    C.numerator a (z+t)=C.numerator a z := by
  obtain ⟨k,hk⟩ := C.all t ht
  refine Finset.prod_bij (fun i _ => k+i) (fun i _ => mem_univ _)
    (fun _ _ _ _ h => add_left_cancel h) (fun i _ => ⟨i-k,mem_univ _,by abel⟩) ?_
  intro i _
  apply congrArg (· - ℘[L] a)
  apply periodic_sub
  convert L.lattice.add_mem hk (C.add k i) using 1
  abel

theorem even (z : ℂ) : C.rest a (-z)=C.rest a z := by
  unfold rest
  refine Finset.prod_bij (fun i _ => -i) (fun i hi => by simpa using hi)
    (fun _ _ _ _ h => neg_injective h) (fun i hi => ⟨-i,by simpa using hi,neg_neg i⟩) ?_
  intro i _
  apply congrArg (· - ℘[L] a)
  rw [← L.weierstrassP_neg (z+C.rep (-i))]
  apply periodic_sub
  have hh := C.add i (-i)
  rw [add_neg_cancel,C.zero,sub_zero] at hh
  convert hh using 1
  abel

theorem zero_derivative : deriv (C.rest a) 0=0 := by
  have he := deriv_comp_neg (C.rest a) 0
  rw [show (fun z => C.rest a (-z)) = C.rest a from funext (C.even a),neg_zero] at he
  exact CharZero.eq_neg_self_iff.mp he

theorem analytic_rest : AnalyticAt ℂ (C.rest a) 0 := by
  refine analytic_prod _ (fun i z => ℘[L] (z+C.rep i)-℘[L] a) ?_
  intro i hi
  have hh : 0+C.rep i ∉ L.lattice := by
    rw [zero_add]
    exact fun he => (mem_erase.mp hi).1 (C.sep i he)
  exact ((L.analyticOnNhd_weierstrassP _ hh).comp (f:=(· + C.rep i))
    (by fun_prop)).sub analyticAt_const

theorem analytic_numerator {z : ℂ} (hz : z∉M.lattice) :
    AnalyticAt ℂ (C.numerator a) z := by
  refine analytic_prod _ (fun i w => ℘[L] (w+C.rep i)-℘[L] a) ?_
  intro i _
  have hh : z+C.rep i ∉ L.lattice := fun he => hz (by
    simpa only [add_sub_cancel_right] using M.lattice.sub_mem (C.le he) (C.mem i))
  exact ((L.analyticOnNhd_weierstrassP _ hh).comp (f:=(· + C.rep i))
    (by fun_prop)).sub analyticAt_const

private def regular (z : ℂ) : ℂ :=
  (L.weierstrassPExcept 0 z-℘[L] a)*C.rest a z -
    C.rest a 0*(M.weierstrassPExcept 0 z-℘[M] a) + dslope (dslope (C.rest a) 0) 0 z

private theorem regular_at : AnalyticAt ℂ (C.regular a) 0 :=
  ((((L.analyticAt_weierstrassPExcept 0).sub analyticAt_const).mul (C.analytic_rest a)).sub
    (analyticAt_const.mul ((M.analyticAt_weierstrassPExcept 0).sub analyticAt_const))).add
    (((C.analytic_rest a).dslope 0).dslope 0)

private theorem regular_off {z : ℂ} (hz : z≠0) :
    C.regular a z=C.numerator a z-C.rest a 0*(℘[M] z-℘[M] a) := by
  have h₁ := sub_smul_dslope (C.rest a) 0 z
  have h₂ := sub_smul_dslope (dslope (C.rest a) 0) 0 z
  rw [sub_zero,smul_eq_mul] at h₁
  rw [sub_zero,smul_eq_mul,dslope_same,C.zero_derivative,sub_zero] at h₂
  have h₃ : dslope (dslope (C.rest a) 0) 0 z = (C.rest a z-C.rest a 0)/z^2 := by
    rw [eq_div_iff (pow_ne_zero 2 hz),←h₁,←h₂]
    ring
  rw [regular,pole,pole,h₃,C.split]
  ring

private def whole (z : ℂ) : ℂ :=
  if z ∈ M.lattice then C.regular a 0 else
    C.numerator a z-C.rest a 0*(℘[M] z-℘[M] a)

private theorem whole_translate (z t : ℂ) (ht : t∈M.lattice) :
    C.whole a (z+t)=C.whole a z := by
  have hh : z+t∈M.lattice ↔ z∈M.lattice := by
    simpa using M.lattice.toAddSubgroup.add_mem_cancel_right (y:=z) ht
  have hh' : ℘[M] (z+t)=℘[M] z := M.weierstrassP_add_coe z ⟨t,ht⟩
  simp only [whole,hh,hh',C.periodic a z t ht]

private theorem whole_zero : AnalyticAt ℂ (C.whole a) 0 := by
  apply (C.regular_at a).congr
  filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  by_cases h : z=0
  · simp [whole,h]
  have hn : z∉M.lattice := by simpa [h] using hz
  simp only [whole,ite_eq_right hn,C.regular_off a h]

private theorem whole_all (z : ℂ) : AnalyticAt ℂ (C.whole a) z := by
  by_cases hz : z∈M.lattice
  · have hh := C.whole_zero a
    rw [←sub_self z] at hh
    have ht : (fun w => C.whole a (w-z)) = C.whole a := by
      funext w
      simpa only [sub_add_cancel] using (C.whole_translate a (w-z) z hz).symm
    rw [←ht]
    exact hh.comp (f:=(· - z)) (by fun_prop)
  · have hh : AnalyticAt ℂ (fun w => C.numerator a w-C.rest a 0*(℘[M] w-℘[M] a)) z :=
      (C.analytic_numerator a hz).sub (analyticAt_const.mul
        ((M.analyticOnNhd_weierstrassP _ hz).sub analyticAt_const))
    apply hh.congr
    filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact (ite_eq_right (show w∉M.lattice from hw)).symm

theorem product (ha : a∉M.lattice) {z : ℂ} (hz : z∉M.lattice) :
    C.numerator a z=C.rest a 0*(℘[M] z-℘[M] a) := by
  have h : Differentiable ℂ (C.whole a) := fun w => (C.whole_all a w).differentiableAt
  have hi := h.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic
    M.lattice _ h.continuous (C.whole_translate a)).isBounded z a
  rw [whole,whole,ite_eq_right hz,ite_eq_right ha,C.split a a,sub_self,zero_mul,sub_self,mul_zero,
    sub_zero] at hi
  exact sub_eq_zero.mp hi

theorem marked_product {b z : ℂ} (ha : a∉M.lattice) (hb : b∉M.lattice)
    (hz : z∉M.lattice) (hL : ℘[L] b≠℘[L] a) (hM : ℘[M] b≠℘[M] a) :
    (∏ i : J, marked L a b (z+C.rep i)) =
      (∏ i : J, marked L a b (b+C.rep i))*marked M a b z := by
  simp only [marked,prod_div_distrib,prod_const,card_univ]
  rw [←numerator,←numerator,C.product a ha hz,C.product a ha hb]
  have hn := sub_ne_zero.mpr hL
  have hm := sub_ne_zero.mpr hM
  field_simp

end Cover
end DotsCM.Norm
#print axioms DotsCM.Norm.Cover.product
#print axioms DotsCM.Norm.Cover.marked_product
