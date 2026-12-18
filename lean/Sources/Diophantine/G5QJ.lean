import DotsG5GermB
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import DotsModelLevel
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic

section Piece0
/- Unscaled integral expansion at the cusp; the actual compressed denominator has no
   zeros on the full open disc. -/
open Finset Filter Metric ModularForm UpperHalfPlane
open scoped Topology BigOperators Real MatrixGroups
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false
set_option maxHeartbeats 800000

def ep (z : ℂ) : ℂ := ∏' n : ℕ, (1 - z^(n+1))
def partialEuler (N : ℕ) (z : ℂ) : ℂ := ∏ n ∈ range N, (1 - z^(n+1))

theorem partial_integral (N : ℕ) : IntegralSeries (partialEuler N) := by
  have h1 : IntegralSeries (fun _ => (1:ℂ)) := by simpa using integral_const 1
  induction N with
  | zero =>
    rw [show partialEuler 0 = (fun _ => (1:ℂ)) by funext z; simp [partialEuler]]
    exact h1
  | succ k ih =>
    have hs : partialEuler (k+1) = fun z => partialEuler k z * (1-z^(k+1)) := by
      funext z
      exact Finset.prod_range_succ (fun n => 1-z^(n+1)) k
    rw [hs]
    exact ih.mul (h1.sub (integral_zpow _))

theorem ep_tendsto (n : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv n (partialEuler N))
      (iteratedDeriv n ep) atTop (ball (0:ℂ) 1) ∧
    ∀ N, DifferentiableOn ℂ (iteratedDeriv n (partialEuler N)) (ball (0:ℂ) 1) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    refine ⟨multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange,?_⟩
    intro N
    unfold partialEuler
    exact DifferentiableOn.fun_finsetProd (u := range N)
      (f := fun i z => 1 - z^(i+1)) (fun _ _ => by fun_prop)
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.deriv (Eventually.of_forall ih.2) isOpen_ball,
      fun N => (ih.2 N).deriv isOpen_ball⟩

theorem ep_holo {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ ep z :=
  differentiableOn_tprod_one_sub_pow.analyticAt (isOpen_ball.mem_nhds (by simpa using hz))

theorem ep_ne {z : ℂ} (hz : ‖z‖ < 1) : ep z ≠ 0 := by
  unfold ep
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -z^(n+1)) ?_ ?_
  · intro n
    rw [← sub_eq_add_neg,sub_ne_zero]
    intro h
    have hb : ‖z^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
    simp only [← h,norm_one,lt_self_iff_false] at hb
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hz)

theorem ep_integral : IntegralSeries ep := by
  apply of_deriv (ep_holo (by simp))
  intro n
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hlim := (ep_tendsto n).1.tendsto_at (show (0:ℂ) ∈ ball (0:ℂ) 1 from mem_ball_self one_pos)
  have h : iteratedDeriv n ep 0 / (n.factorial:ℂ) ∈ Set.range ((↑) : ℤ → ℂ) := by
    apply Complex.isClosed_range_intCast.mem_of_tendsto (hlim.div_const (n.factorial:ℂ))
    filter_upwards with N
    obtain ⟨a,ha⟩ := (partial_integral N).at_order n
    exact ⟨a, (div_eq_iff hn).mpr ha |>.symm⟩
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(div_eq_iff hn).mp ha.symm⟩

#print axioms ep_integral
#print axioms ep_ne
end DotsG5Auxiliary
end
end Piece0

section Piece1
open Filter Metric ModularForm UpperHalfPlane ArithmeticFunction EisensteinSeries
open scoped Topology BigOperators Real MatrixGroups ArithmeticFunction.sigma
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false
set_option maxHeartbeats 700000

def e4fun (z : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 E₄ z

theorem e4_holo {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ e4fun z := by
  have hd : DifferentiableOn ℂ e4fun (ball (0:ℂ) 1) := by
    intro x hx
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (show ‖x‖ < 1 by simpa using hx)).differentiableWithinAt
  exact hd.analyticAt (isOpen_ball.mem_nhds (by simpa using hz))

theorem e4_integral : IntegralSeries e4fun := by
  apply of_deriv (e4_holo (by simp))
  intro n
  have he : (↑n.factorial:ℂ)⁻¹ * iteratedDeriv n e4fun 0 =
      if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
    unfold e4fun
    rw [← UpperHalfPlane.qExpansion_coeff]
    change (UpperHalfPlane.qExpansion 1 E₄).coeff n = _
    rw [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide : Even 4) n,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ (1:ℕ)),bernoulli'_four]
    norm_num
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  refine ⟨if n = 0 then 1 else 240 * (↑(σ 3 n):ℤ),?_⟩
  calc
    _ = (n.factorial:ℂ) * ((n.factorial:ℂ)⁻¹ * iteratedDeriv n e4fun 0) :=
      (mul_inv_cancel_left₀ hn _).symm
    _ = _ := by
      rw [he,mul_comm (n.factorial:ℂ)]
      split <;> norm_num

def qJ (q : ℂ) : ℂ := e4fun q ^ 3 * (ep q ^ 24)⁻¹

theorem qJ_integral : IntegralSeries qJ :=
  (e4_integral.pow 3).mul ((ep_integral.pow 24).inverse (by simp [ep]))

theorem qJ_holo {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ qJ q :=
  ((e4_holo hq).pow 3).mul (((ep_holo hq).pow 24).inv (pow_ne_zero _ (ep_ne hq)))

theorem qJ_actual (z : ℍ) :
    qJ (Complex.exp (2 * π * Complex.I * (z:ℂ))) /
      Complex.exp (2 * π * Complex.I * (z:ℂ)) = DotsMod.jv z := by
  let q := Function.Periodic.qParam 1 (z:ℂ)
  have hq : q = Complex.exp (2 * π * Complex.I * (z:ℂ)) := by
    simp [q,Function.Periodic.qParam]
  have hu : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have he : e4fun q = E₄ z :=
    SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  have hd : ModularForm.discriminant z = q * ep q ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod]
    exact congrArg (fun x : ℂ => q * x) ((ModularForm.multipliable_one_sub_pow hu).tprod_pow 24)
  rw [← hq,qJ,he,DotsMod.jv,hd]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem qj_exists :
    ∃ U : ℂ → ℂ, IntegralSeries U ∧ (∀ q, ‖q‖ < 1 → AnalyticAt ℂ U q) ∧
      ∀ z : ℍ, U (Complex.exp (2 * π * Complex.I * (z:ℂ))) /
        Complex.exp (2 * π * Complex.I * (z:ℂ)) = DotsMod.jv z :=
  ⟨qJ, qJ_integral, fun _ => qJ_holo, qJ_actual⟩

#print axioms e4_integral
#print axioms qJ_integral
#print axioms qJ_actual
#print axioms qj_exists
end DotsG5Auxiliary
end
end Piece1

section Piece2
/- Same integer coefficient array, with outer variable y. -/
open Polynomial Finset
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false

theorem digit {d : ℕ} {R : Type*} [CommSemiring R] (v : Fin d → R) (i : Fin d) :
    (∑ j, Polynomial.monomial j.val (v j)).coeff i.val = v i := by
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hji
    exact coeff_monomial_of_ne _ (fun h => hji (Fin.ext h.symm))
  · simp

theorem polynomial_witness (d : ℕ) (c : Fin d → Fin d → ℤ) (hc : c ≠ 0) :
    ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧ ∀ x y : ℂ,
      (Q.map (Polynomial.evalRingHom x)).eval y =
      ∑ i, ∑ j, (c i j : ℂ) * x^i.val * y^j.val := by
  let p : Fin d → Polynomial ℂ := fun j => ∑ i, Polynomial.monomial i.val (c i j:ℂ)
  let Q := ∑ j, Polynomial.monomial j.val (p j)
  refine ⟨Q,?_,?_⟩
  · intro hzero
    apply hc
    funext i j
    have hq : (Q.coeff j.val).coeff i.val = (c i j:ℂ) := by
      rw [show Q.coeff j.val = p j from digit p j]
      exact digit (fun i => (c i j:ℂ)) i
    rw [hzero,coeff_zero,coeff_zero] at hq
    show c i j = 0
    exact_mod_cast hq.symm
  · intro x y
    simp only [Q,p,eval_map,eval₂_finsetSum,eval₂_monomial,coe_evalRingHom,eval_finsetSum,
      eval_monomial,Finset.sum_mul]
    exact Finset.sum_comm

#print axioms digit
#print axioms polynomial_witness
#check polynomial_witness
end DotsG5Auxiliary
end
end Piece2
