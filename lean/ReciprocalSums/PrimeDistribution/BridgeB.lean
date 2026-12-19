import ReciprocalSums.PrimeDistribution.RealC
import ReciprocalSums.PrimeDistribution.BernC

/-! A full-H descent statement. Every phase and every residue is charged to
the actual lower-step realization, at the same H and for the same weight.
The step-one base is unconditional. No high-step correlation estimate is
assumed outside the explicitly stated inductive input. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.PrimeDistribution.FixedCoefficients ReciprocalSums.PrimeDistribution.RealWeights ReciprocalSums.PrimeDistribution.Bernoulli
open scoped Classical BigOperators unitInterval
noncomputable section
namespace ReciprocalSums.PrimeDistribution.Approximation
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800

theorem budget_index (C d : ℕ) :
    ∃ b : ℕ, ∀ x : ℝ, 0 ≤ x →
      (x+d)^d + (4*((x+d)^d + (x+C)^C) + 4) ≤ (x+b)^b := by
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C d)^d
  let Z := (X + Polynomial.C C)^C
  obtain ⟨b,_,hb⟩ := exists_natPolynomial_eval_budget (Y + (4*(Y+Z)+4))
  refine ⟨b,fun x hx => ?_⟩
  simpa [X,Y,Z,Polynomial.eval₂_pow] using hb x hx

theorem test_dominates (r A H : ℕ) (hl : 2 ≤ Real.log H) :
    budgetP r A H ≤ testScale r A H := by
  have he : 2 ≤ ReciprocalSums.Analysis.ShortIntervals.power r := by
    unfold ReciprocalSums.Analysis.ShortIntervals.power ReciprocalSums.Analysis.BilinearSums.exponent
    split
    · rename_i h
      exact (Nat.find_spec h).1
    · exact le_rfl
  have hb : 2 ≤ budgetP r A H := (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have ht : budgetP r A H ≤ loss r A (ReciprocalSums.Analysis.ShortIntervals.power r) H := by
    refine le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (ReciprocalSums.Analysis.ShortIntervals.power r))) ?_
    exact le_self_pow₀ (by linarith only [hb,Nat.cast_nonneg (α:=ℝ) (ReciprocalSums.Analysis.ShortIntervals.power r)])
      (show ReciprocalSums.Analysis.ShortIntervals.power r ≠ 0 by omega)
  unfold testScale
  linarith only [hb,ht]

theorem loss_le_envelope (r A d H : ℕ) (hl : 2 ≤ Real.log H) :
    loss r A d H ≤ ReciprocalSums.Analysis.Factorization.envelope r A d H := by
  have h : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  exact pow_le_pow_left₀ (add_nonneg h (Nat.cast_nonneg d))
    (add_le_add (test_dominates r A H hl) le_rfl) d

theorem variation_budget (r A C d : ℕ) :
    ∃ b : ℕ, ∀ᶠ H : ℕ in atTop,
      let L := loss r A C H
      let B := loss r A d H
      B + (4*(B+L)+4) ≤ ReciprocalSums.Analysis.Factorization.envelope r A b H := by
  obtain ⟨b,h⟩ := budget_index C d
  refine ⟨b,?_⟩
  filter_upwards [log_eventually 2] with H hl
  have hx : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  exact (h _ hx).trans (loss_le_envelope r A b H hl)

theorem choose_degree {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L) :
    ∃ (K : ℕ) (e : ℝ), K ≠ 0 ∧ 0 < e ∧ 1 ≤ e^2 * (K:ℝ) ∧
      Real.exp B * e = Real.exp (-L) ∧
      Real.exp B * ((K:ℝ) + 1)^2 ≤ Real.exp (B + (4*(B+L)+4)) := by
  let T := 2 * (B+L)
  let K := ⌈Real.exp T⌉₊
  have hk : Real.exp T ≤ (K:ℝ) := Nat.le_ceil _
  have hk0 : K ≠ 0 := by
    have hh : 0 < (K:ℝ) := (Real.exp_pos _).trans_le hk
    exact Nat.ne_of_gt (by exact_mod_cast hh : 0 < K)
  refine ⟨K, Real.exp (-(B+L)), hk0, Real.exp_pos _, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
    rw [sq,← Real.exp_add,← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by unfold T; linarith)
  · rw [← Real.exp_add]
    congr 1
    ring
  · have h1 : 1 ≤ Real.exp T := Real.one_le_exp_iff.mpr (by unfold T; positivity)
    have hK : (K:ℝ) + 1 ≤ Real.exp (T+2) := by
      rw [Real.exp_add]
      have hceil : (K:ℝ) < Real.exp T + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
      have he : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
      linarith only [hceil,h1,mul_le_mul_of_nonneg_left he (Real.exp_nonneg T)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK 2)
      (Real.exp_nonneg B)).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    unfold T
    ring

/-- Pointwise slack is charged directly at the original (log H)^10 scale. -/
theorem perturb {r A C H : ℕ} {f v : ℕ → ℂ}
    (hl : 2 ≤ Real.log H)
    (hb : ∀ n ∈ Ioc 0 H, ‖signal (upper H) n‖ ≤ (Real.log H)^10)
    (he : ∀ n ∈ Ioc 0 H, ‖f n - v n‖ ≤ Real.exp (-loss r A C H))
    (hv : ‖pair H v‖ ≤ cost r A C H / 4) : ‖pair H f‖ < cost r A C H / 2 := by
  have hnorm := norm_le_norm_sub_add (pair H f) (pair H v)
  let X := Real.exp (-loss r A C H)
  let W := (Real.log H)^10
  have hw : 0 < W := by
    have hh : 0 < Real.log H := by linarith only [hl]
    exact pow_pos hh 10
  have hx : 0 < X := Real.exp_pos _
  have hd : ‖pair H f - pair H v‖ ≤ (H:ℝ) * (X*W) := by
    unfold pair
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc 0 H, X*W := by
        refine sum_le_sum fun n hn => ?_
        rw [← sub_mul,norm_mul]
        exact mul_le_mul (he n hn) (hb n hn) (norm_nonneg _) hx.le
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have hcoef : 4*(H:ℝ) < ((6*H+1:ℕ):ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have hdiff : (H:ℝ) * (X*W) < cost r A C H / 4 := by
    change _ < ((6*H+1:ℕ):ℝ) * W * X / 4
    linarith only [mul_lt_mul_of_pos_right hcoef (mul_pos hx hw)]
  exact hnorm.trans_lt ((add_lt_add_of_lt_of_le (hd.trans_lt hdiff) hv).trans_eq (by ring))

/-- The integer-line reduction exposed to the angular factorization pass.
    s is the step AFTER the descent. -/
def Frozen (s H : ℕ) (B : ℝ) (f : (Unit → ℤ) → ℂ) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (u : ZMod q → I → (Unit → ℤ) → ℂ),
    (q:ℝ) ≤ Real.exp B ∧ (∀ a x, ReciprocalSums.Analysis.VerticalCharacters.Realized s B (u a x)) ∧
    ∀ n ∈ Ioc 0 H, ∀ x : I, ‖f (fun _ => (n:ℤ)) - u (n:ZMod q) x (fun _ => (n:ℤ))‖ ≤
      Real.exp B * |(n:ℝ)/H - (x:ℝ)|

def CompleteStep (r A C d s H : ℕ) : Prop :=
  ∀ u, ReciprocalSums.Analysis.VerticalCharacters.Realized s (loss r A d H) u →
    Complete H (fun n => sampled u n * signal (upper H) n) (cost r A C H / 2)

theorem complete_one (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, CompleteStep r A C d 1 H := by
  filter_upwards [realized_one r A C d, log_eventually 2] with H h hl
  exact fun u hu => h u _ (loss_le_envelope r A d H hl) hu

theorem assemble {H q K : ℕ} [NeZero q] {B e L : ℝ}
    (hk : K ≠ 0) (he : 0 < e) (hs : 1 ≤ e^2 * (K:ℝ))
    (herr : Real.exp B * e = Real.exp (-L))
    (f : (Unit → ℤ) → ℂ) (u : ZMod q → I → (Unit → ℤ) → ℂ)
    (hu : ∀ n ∈ Ioc 0 H, ∀ x : I, ‖f (fun _ => (n:ℤ)) - u (n:ZMod q) x (fun _ => (n:ℤ))‖ ≤
      Real.exp B * |(n:ℝ)/H - (x:ℝ)|) :
    ∀ n ∈ Ioc 0 H, ‖sampled f n - series (nodes H K)
      (fun i : ZMod q × Fin (K+1) => sampled (u i.1 (bernstein.z i.2))) n‖ ≤ Real.exp (-L) := by
  have h (n : ℕ) (hn : n ∈ Ioc 0 H) (z : I) :
      ‖sampled f n - sampled (u (n:ZMod q) z) n‖ ≤ Real.exp B * |(n:ℝ)/H - (z:ℝ)| := by
    unfold sampled
    rw [← star_sub,norm_star]
    exact hu n hn z
  intro n hn
  exact (ReciprocalSums.PrimeDistribution.Bernoulli.approx hk he hs (Real.exp_nonneg B) (sampled f)
    (fun a x => sampled (u a x)) h n hn).trans_eq herr

theorem descent (r A C d : ℕ) :
    ∃ D : ℕ, ∀ᶠ H : ℕ in atTop, ∀ s : ℕ, CompleteStep r A D d s H →
      ∀ f, Frozen s H (loss r A d H) f →
        ‖pair H (sampled f)‖ < cost r A C H / 2 := by
  obtain ⟨b,hb⟩ := variation_budget r A C d
  obtain ⟨D,hd⟩ := mixed r A C b
  refine ⟨D,?_⟩
  filter_upwards [hb,hd,raw_bounded,log_eventually 2,eventually_ge_atTop 1] with H hV hmix hraw hl hh
  intro s hstep f hf
  obtain ⟨q,hq,u,hprice,hreal,hu⟩ := hf
  let B := loss r A d H
  let L := loss r A C H
  have h0 : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have h1 : 0 ≤ L := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg C)) C
  have h2 : 0 ≤ B := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg d)) d
  obtain ⟨K,e,hk,he,hs,herr,hcost⟩ := choose_degree h2 h1
  let a : ZMod q × Fin (K+1) → Atom := nodes H K
  let w : ZMod q × Fin (K+1) → (Unit → ℤ) → ℂ :=
    fun i => u i.1 (bernstein.z i.2)
  have ha : affordable r A b H a := by
    refine (ReciprocalSums.PrimeDistribution.Bernoulli.total hh K q).trans ?_
    refine (mul_le_mul_of_nonneg_right hprice (sq_nonneg _)).trans (hcost.trans ?_)
    exact Real.exp_le_exp.mpr hV
  have hw (i : ZMod q × Fin (K+1)) : ReciprocalSums.Analysis.VerticalCharacters.Realized s B (w i) :=
    hreal _ _
  have hcorr := hmix a (fun i => sampled (w i)) ha (fun i => sampled_bounded (hw i))
    (fun i => hstep _ (hw i))
  exact perturb hl hraw (assemble hk he hs herr f u hu) hcorr

/-- In particular an original step-two native test cannot have large
    correlation and allow a paid ordered freezing simultaneously. -/
theorem drop_two (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ f, Frozen 1 H (loss r A d H) f →
        ‖pair H (sampled f)‖ < cost r A C H / 2 := by
  obtain ⟨D,hd⟩ := descent r A C d
  filter_upwards [hd,complete_one r A D d] with H h hbase
  exact h 1 hbase

end ReciprocalSums.PrimeDistribution.Approximation
end
