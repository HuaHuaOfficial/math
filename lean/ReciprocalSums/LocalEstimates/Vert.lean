import ReciprocalSums.Analysis.VerticalCharacters.Frozen
import ReciprocalSums.Analysis.BilinearSums.Oscillation

/-! Pointwise vertical extraction, with the unmodified ReciprocalSums.Analysis.BilinearSums weight.
The output step, exponent and height are uniform in the input model;
we never impose a cyclicity condition on a frozen middle test. -/

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.VerticalCharacters Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.LocalEstimates.VMode
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4400

theorem pick (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (J : ℕ) (p t : ℝ) (I : Type) [Fintype I]
      (f : ℕ → ℂ) (g : I → ℕ → ℂ),
      loss r A C H + 1 ≤ p → loss r A C H + t + 1 ≤ loss r A J H →
      (Fintype.card I : ℝ) ≤ Real.exp t →
      (∀ n ∈ Ioc 0 H, ‖(∑ i, g i n) - f n‖ ≤ Real.exp (-p)) →
      cost r A C H / 2 ≤ ‖pair H f‖ →
      ∃ i, 0 < cost r A J H / 2 ∧ cost r A J H / 2 ≤ ‖pair H (g i)‖ := by
  filter_upwards [ReciprocalSums.Analysis.BilinearSums.cheap r A C,log_eventually 2] with H small hlog
  intro J p t I _ f g hp hb hc herr hlarge
  have hlog0 : 0 < Real.log H := by linarith
  have hcost : 0 < cost r A J H / 2 := by unfold cost; positivity
  have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have herr1 : 2 * Real.exp (-p) ≤ Real.exp (-loss r A C H) := by
    apply (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let w := fun n => (2:ℂ) * ((∑ i, g i n) - f n)
  have hw : (∑ n ∈ Ioc 0 H, ‖w n‖) ≤ (H:ℝ) * Real.exp (-loss r A C H) := by
    calc
      _ ≤ ∑ _n ∈ Ioc 0 H, Real.exp (-loss r A C H) := by
        apply sum_le_sum
        intro n hn
        unfold w
        rw [norm_mul,Complex.norm_ofNat]
        exact (mul_le_mul_of_nonneg_left (herr n hn) (by norm_num : (0:ℝ) ≤ 2)).trans herr1
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have he : pair H w = 2 * ((∑ i, pair H (g i)) - pair H f) := by
    simp only [w,pair,mul_assoc,sub_mul,sum_mul,←mul_sum,sum_sub_distrib]
    rw [sum_comm]
  have hdelta := small w hw
  rw [he,norm_mul,Complex.norm_ofNat] at hdelta
  have hpay : 2 * (Fintype.card I:ℝ) * cost r A J H ≤ cost r A C H := by
    have he' : 2 * (Fintype.card I:ℝ) * Real.exp (-loss r A J H) ≤
        Real.exp (-loss r A C H) := by
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul htwo hc (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
      rw [←Real.exp_add,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    unfold cost
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he' (by positivity)
  by_contra! bad
  have hs : ‖∑ i, pair H (g i)‖ ≤ (Fintype.card I:ℝ) * (cost r A J H / 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, cost r A J H / 2 := sum_le_sum fun i _ => (bad i hcost).le
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]
  have htri := norm_le_norm_sub_add (pair H f) (∑ i, pair H (g i))
  rw [norm_sub_rev] at htri
  linarith only [htri,hdelta,hlarge,hs,hpay]


/-- The exact data required for the original interval estimate. -/
def High (r A C k H : ℕ) : Prop :=
  ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
    (_ : TopologicalSpace (ℝ ⊗[ℚ] L)) (_ : IsTopologicalAddGroup (ℝ ⊗[ℚ] L))
    (_ : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)) (_ : T2Space (ℝ ⊗[ℚ] L))
    (d : ℕ) (D : RationalFilteredNilmanifold L k d)
    (T : Test D) (ω : Fin d → ℕ) (η : L →ₗ[ℚ] ℚ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})) ∧
    T.ComplexityLE (loss r A C H) ∧ T.normBound = 1 ∧
    (∀ i, rationalLogHeight (η (D.basis i)) ≤ loss r A C H) ∧ Vert T η ∧
    (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup k →
      z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) ∧
    (∃ x ∈ D.filtration.layer k, η x ≠ 0) ∧ cost r A C H / 2 ≤ ‖pair H (seq T)‖

/-- A large correlation on the full integer-line realization either pays for
a lower step (vanishing top frequency) or yields the precise high data.
No change of signal, cut-off, length or normalization. -/
theorem extract (r A C s : ℕ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ᶠ H : ℕ in atTop, ∀ f, Realized (s+1) (loss r A C H) f →
      cost r A C H / 2 ≤ ‖pair H (fun n => f (fun _ => n))‖ →
      (∃ g, Realized s (loss r A J H) g ∧ cost r A J H / 2 ≤ ‖pair H (fun n => g (fun _ => n))‖) ∨
      High r A J (s+1) H := by
  obtain ⟨b,_,rebase⟩ := exists_controlled_adapted_rebase.{0}
  obtain ⟨a,_,vlim⟩ := exists_verticalDecompositionBudget_bound
  let z := Classical.choose (exists_topInvariant_niltest_budget.{0,0} s)
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C C)^C
  let P : Polynomial ℕ := (Y + Polynomial.C b)^b + 1
  let V := (P + Polynomial.C a)^a
  let Q := ((P + 3)^11 + Polynomial.C z)^z
  obtain ⟨J,hJ,cap⟩ := exists_natPolynomial_eval_budget (P + V + Q + 1)
  refine ⟨J,hJ,?_⟩
  filter_upwards [pick r A C,log_eventually 2] with H choose_mode hl
  intro f hf hlarge
  obtain ⟨L,lie,alg,top,add,smul,t2,d,D,T,hn,hc,he⟩ := hf
  let q := loss r A C H
  have hbase : 0 ≤ budgetP r A H := le_trans (by norm_num) (price_bound r _ H hl).1
  have hq : 0 ≤ q := by unfold q ReciprocalSums.Analysis.InverseTheorem.loss; positivity
  obtain ⟨F,M,hM,hq',_,ht,_⟩ := rebase D hq hc.1
  let U := F.rebaseNiltest M hM T
  let p := (q+b)^b + 1
  have hp : q+1 ≤ p := by unfold p; linarith
  have hp0 : 0 ≤ p := by linarith
  have hu : U.ComplexityLE p := (ht T hc).mono (le_add_of_nonneg_right zero_le_one)
  have hcard0 : 0 ≤ (p+a)^a := by positivity
  have hdrop : 0 ≤ quotientCost s p := by unfold quotientCost; dsimp only; positivity
  have hcap : p + (p+a)^a + quotientCost s p + 1 ≤ loss r A J H := by
    simpa [Y,P,V,Q,p,q,z,quotientCost,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using cap (budgetP r A H) hbase
  have hfreq := vlim p hp0
  have hV : verticalDecompositionBudget p ≤ loss r A J H := hfreq.trans (by linarith)
  have hsum : loss r A C H + verticalDecompositionBudget p + 1 ≤ loss r A J H := by
    change q + _ + 1 ≤ _
    linarith
  obtain ⟨I,hI,hdec⟩ := U.exists_vertical_decomposition_preserving_bounds_and_characters
    hp0 hu (Real.exp_pos (-p)) (by rw [Real.exp_neg,inv_inv])
  let := hI
  obtain ⟨η,S,hcount,hheight,hS,hvert,hint,_,_,herr⟩ := hdec
  have hb : cost r A C H / 2 ≤ ‖pair H (seq U)‖ := by
    have eq : seq U = fun n : ℕ => f (fun _ => (n : ℤ)) := funext fun n => he (fun _ => (n : ℤ))
    rwa [eq]
  obtain ⟨i,hi,hbig⟩ := choose_mode J p (verticalDecompositionBudget p) I
    (seq U) (fun i => seq (S i)) hp hsum hcount (fun n _ => herr (fun _ => n)) hb
  have hn' : (S i).normBound = 1 := (hS i).2.2.1.trans hn
  by_cases ht0 : ∃ x ∈ F.model.filtration.layer (s+1), η i x ≠ 0
  · have hnonzero : ∃ x, (S i).observable x ≠ 0 := by
      by_contra! hall
      have hs0 : ∀ n, seq (S i) n = 0 := fun n => hall _
      simp only [pair,hs0,zero_mul,sum_const_zero,norm_zero] at hbig
      exact (not_le_of_gt hi) hbig
    exact Or.inr ⟨L,lie,alg,top,add,smul,t2,_,F.model,S i,F.weight,η i,F.model_layers,
      (hS i).1.mono (by linarith),hn',fun j => (hheight i j).trans hV,hvert i,
      hint i hnonzero,ht0,hbig⟩
  · push Not at ht0
    have hinv : ∀ z ∈ F.model.filtration.realification.subgroup (s+1), ∀ x,
        (S i).observable (z • x) = (S i).observable x := by
      intro z hz x
      have hm : z.coord ∈ (F.model.filtration.layer (s+1)).baseChange ℝ := hz
      have heq : realifyFunctional (η i) z.coord = 0 := by
        rw [realifyFunctional_eq_on_submodule (F.model.filtration.layer (s+1)) (η i) 0 ht0
          z.coord hm,realifyFunctional_zero]
      rw [hvert i z hz x,heq,AddCircle.coe_zero,CircleFourier.character_zero,one_mul]
    have hdown := ReciprocalSums.Analysis.VerticalCharacters.drop_top (S i) hp0 (hS i).1 hn' hinv
    refine Or.inl ⟨(S i).eval,?_,hbig⟩
    obtain ⟨K,u,v,a,b,c,d,n,D',T',h1,hcomp,hev⟩ := hdown
    exact ⟨K,u,v,a,b,c,d,n,D',T',h1,hcomp.mono (by linarith),hev⟩

end ReciprocalSums.LocalEstimates.VMode
end
