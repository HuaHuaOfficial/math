import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Elementary integral Taylor germs.  Multiplication uses the actual Leibniz convolution. -/
open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false
set_option maxHeartbeats 500000

def IntegralSeries (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∃ u : PowerSeries ℤ, ∀ n : ℕ,
    iteratedDeriv n f 0 = (↑(PowerSeries.coeff n u : ℤ) : ℂ) * n.factorial

variable {f g : ℂ → ℂ}

theorem of_deriv (h : AnalyticAt ℂ f 0)
    (hu : ∀ n : ℕ, ∃ z : ℤ, iteratedDeriv n f 0 = (z:ℂ) * n.factorial) :
    IntegralSeries f := by
  choose u he using hu
  refine ⟨h, PowerSeries.mk u, fun n => ?_⟩
  rw [PowerSeries.coeff_mk, he]

theorem IntegralSeries.at_order (hf : IntegralSeries f) (n : ℕ) :
    ∃ z : ℤ, iteratedDeriv n f 0 = (z:ℂ) * n.factorial := by
  obtain ⟨u,hu⟩ := hf.2
  exact ⟨_,hu n⟩

theorem integral_const (a : ℤ) : IntegralSeries (fun _ => (a:ℂ)) := by
  apply of_deriv analyticAt_const
  intro n
  by_cases hn : n = 0
  · exact ⟨a,by simp [hn]⟩
  exact ⟨0,by simp [iteratedDeriv_const,hn]⟩

theorem integral_zpow (m : ℕ) : IntegralSeries (fun z => z^m) := by
  apply of_deriv (analyticAt_id.pow m)
  intro n
  change ∃ z : ℤ, iteratedDeriv n (fun x : ℂ => x^m) 0 = (z:ℂ)*n.factorial
  rw [iteratedDeriv_fun_pow_zero]
  by_cases hn : n = m
  · exact ⟨1,by simp [hn]⟩
  exact ⟨0,by simp [hn]⟩

theorem factorial_product {i n : ℕ} (hi : i ≤ n) (a b : ℤ) :
    (n.choose i:ℂ) * ((a:ℂ)*i.factorial) * ((b:ℂ)*(n-i).factorial) =
       ((↑(a*b:ℤ):ℂ)*n.factorial) := by
  have he : (n.choose i:ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [← he,Int.cast_mul]
  ring

theorem IntegralSeries.mul (hf : IntegralSeries f) (hg : IntegralSeries g) :
    IntegralSeries (fun z => f z * g z) := by
  apply of_deriv (hf.1.mul hg.1)
  obtain ⟨u,hu⟩ := hf.2
  obtain ⟨v,hv⟩ := hg.2
  intro n
  refine ⟨∑ i ∈ range (n+1), PowerSeries.coeff i u * PowerSeries.coeff (n-i) v,?_⟩
  rw [iteratedDeriv_mul hf.1.contDiffAt hg.1.contDiffAt,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hu,hv]
  exact factorial_product (Nat.le_of_lt_succ (mem_range.mp hi)) _ _

theorem IntegralSeries.pow (hf : IntegralSeries f) (m : ℕ) :
    IntegralSeries (fun z => f z ^ m) := by
  induction m with
  | zero => simpa using integral_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem IntegralSeries.sub (hf : IntegralSeries f) (hg : IntegralSeries g) :
    IntegralSeries (fun z => f z - g z) := by
  apply of_deriv (hf.1.sub hg.1)
  intro n
  obtain ⟨a,ha⟩ := hf.at_order n
  obtain ⟨b,hb⟩ := hg.at_order n
  refine ⟨a-b, ?_⟩
  change iteratedDeriv n (f - g) 0 = _
  rw [iteratedDeriv_sub hf.1.contDiffAt hg.1.contDiffAt,ha,hb,Int.cast_sub,sub_mul]

theorem IntegralSeries.large (hf : IntegralSeries f) (n : ℕ)
    (h : iteratedDeriv n f 0 ≠ 0) :
    (n.factorial:ℝ) ≤ ‖iteratedDeriv n f 0‖ := by
  obtain ⟨z,hz⟩ := hf.at_order n
  have hn : z ≠ 0 := by
    intro he
    apply h
    simp [hz,he]
  have ha : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hn; omega
  have hb : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast ha
  rw [hz,norm_mul,Complex.norm_intCast,Complex.norm_natCast]
  exact le_mul_of_one_le_left (by positivity) hb

theorem IntegralSeries.inverse (hf : IntegralSeries f) (h₀ : f 0 = 1) :
    IntegralSeries (fun z => (f z)⁻¹) := by
  let g := fun z => (f z)⁻¹
  have hn : f 0 ≠ 0 := by simp [h₀]
  have hg : AnalyticAt ℂ g 0 := hf.1.inv hn
  have he : (fun z => g z * f z) =ᶠ[𝓝 0] (fun _ => (1:ℂ)) := by
    filter_upwards [hf.1.continuousAt.eventually_ne hn] with z hz
    exact inv_mul_cancel₀ hz
  change IntegralSeries g
  apply of_deriv hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n = 0
    · exact ⟨1,by simp [hn',g,h₀]⟩
    have hsplit := he.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul hg.contDiffAt hf.1.contDiffAt, Finset.sum_range_succ,
        Nat.sub_self, iteratedDeriv_zero, h₀, Nat.choose_self, Nat.cast_one,
        one_mul, mul_one, iteratedDeriv_const, if_neg hn'] at hsplit
    have hc : ∀ i : ℕ, ∃ a : ℤ, i < n → iteratedDeriv i g 0 = (a:ℂ) * i.factorial := by
      intro i
      by_cases h : i < n
      · obtain ⟨a, ha⟩ := ih i h
        exact ⟨a,fun _ => ha⟩
      exact ⟨0,fun hh => (h hh).elim⟩
    choose c hci using hc
    choose b hb using hf.at_order
    let Z := ∑ i ∈ range n, c i * b (n-i)
    have hz : (∑ i ∈ range n, (n.choose i:ℂ) * iteratedDeriv i g 0 *
        iteratedDeriv (n-i) f 0) = (Z:ℂ)*n.factorial := by
      dsimp only [Z]
      rw [Int.cast_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hci i (mem_range.mp hi),hb]
      exact factorial_product (mem_range.mp hi).le _ _
    rw [hz] at hsplit
    refine ⟨-Z,?_⟩
    rw [Int.cast_neg,neg_mul]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

#print axioms integral_zpow
#print axioms IntegralSeries.mul
#print axioms IntegralSeries.pow
#print axioms IntegralSeries.sub
#print axioms IntegralSeries.large
#print axioms IntegralSeries.inverse
end DotsG5Auxiliary
end
