import Frequency

noncomputable section
open Finset Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Classical
namespace CP19

theorem phaseStep (n : ℕ) (β : ℝ) :
    ‖Ex (((n+1:ℕ):ℝ) * β) - Ex (n * β)‖ ≤ 2 * Real.pi * |β| := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Ex_add, ← mul_sub_one, norm_mul, norm_Ex, one_mul]
  unfold Ex
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem prefixParts (H : ℕ) (f g : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 H, f n * g n) =
      (∑ n ∈ Ioc 0 H, f n) * g (H+1) -
        ∑ n ∈ Ioc 0 H, (∑ i ∈ Ioc 0 n, f i) * (g (n+1) - g n) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le H), ih, sum_Ioc_succ_top (Nat.zero_le H),
      sum_Ioc_succ_top (Nat.zero_le H), sum_Ioc_succ_top (Nat.zero_le H)]
    ring

theorem phaseBound {H : ℕ} {E : ℝ} (f : ℕ → ℂ) (β : ℝ)
    (hf : ∀ M : ℕ, M ≤ H → ‖∑ n ∈ Ioc 0 M, f n‖ ≤ E) :
    ‖∑ n ∈ Ioc 0 H, f n * Ex (n * β)‖ ≤ E * (1 + 2 * Real.pi * H * |β|) := by
  rw [prefixParts H f (fun n => Ex (n * β))]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_Ex, mul_one]
  calc
    _ ≤ E + ∑ _n ∈ Ioc 0 H, E * (2 * Real.pi * |β|) := by
      refine add_le_add (hf H le_rfl) ((norm_sum_le _ _).trans ?_)
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      exact mul_le_mul (hf n (mem_Ioc.mp hn).2) (phaseStep n β) (norm_nonneg _)
        ((norm_nonneg _).trans (hf H le_rfl))
    _ = _ := by simp; ring

def ratPhase (q a : ℕ) (x : ZMod q) : ℂ := Ex (x.val * ((a:ℝ)/q))

theorem ratPhase_norm (q a : ℕ) (x : ZMod q) : ‖ratPhase q a x‖ ≤ 1 :=
  (norm_Ex _).le

theorem ratPhase_nat {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    ratPhase q a n = Ex (n * ((a:ℝ)/q)) := by
  unfold ratPhase
  rw [ZMod.val_natCast]
  have hh : (n:ℝ) = (↑(n%q):ℝ) + (q:ℝ) * ↑(n/q) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have h : (n:ℝ) * ((a:ℝ)/q) =
      (↑(n%q):ℝ) * ((a:ℝ)/q) + ((n/q:ℕ):ℝ) * (a:ℝ) := by

    rw [hh]
    field_simp
  have he : Ex (((n/q:ℕ):ℝ) * (a:ℝ)) = 1 := by
    simpa only [Int.cast_mul, Int.cast_natCast] using Ex_int (((n/q:ℕ):ℤ) * (a:ℤ))
  rw [h, Ex_add, he, mul_one]

theorem majorPhase {H q : ℕ} {E : ℝ} (hq : 0 < q) (a : ℕ) (f : ℕ → ℂ) (β : ℝ)
    (hf : ∀ M : ℕ, M ≤ H → ‖∑ n ∈ Ioc 0 M, f n * ratPhase q a n‖ ≤ E) :
    ‖∑ n ∈ Ioc 0 H, f n * Ex (n * ((a:ℝ)/q + β))‖ ≤ E * (1 + 2 * Real.pi * H * |β|) := by
  simpa only [mul_add, Ex_add, ratPhase_nat hq, mul_assoc] using
    phaseBound (fun n => f n * ratPhase q a n) β hf

#print axioms phaseStep
#print axioms prefixParts
#print axioms phaseBound
#print axioms ratPhase_norm
#print axioms ratPhase_nat
#print axioms majorPhase
end CP19





-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
