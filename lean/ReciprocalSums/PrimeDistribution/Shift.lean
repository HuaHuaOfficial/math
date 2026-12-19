import ReciprocalSums.PrimeDistribution.RealC
import Conjectures.Erdos.ProgressionsPort.G0057

/-! The real-frequency multiplier is absorbed into a genuine integer-line
niltest without changing the step or introducing a period. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open OAI.Erdos3.NilpotentLieBCHGroup
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.PrimeDistribution.FixedCoefficients ReciprocalSums.PrimeDistribution.RealWeights
open scoped Classical BigOperators TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.PrimeDistribution.Shifts
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600

def phase (t : ℝ) (x : Unit → ℤ) : ℂ :=
  CircleFourier.character (((x () : ℝ) * (-t) : ℝ) : CircleFourier.Circle)

theorem phase_sampled (t : ℝ) (n : ℕ) :
    sampled (phase t) n = wave t n := by
  rw [sampled,phase,Int.cast_natCast,mul_neg,AddCircle.coe_neg,
    CircleFourier.character_neg,star_star,ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex]
  rfl

open CircleFourier in
theorem phase_real {s : ℕ} (hs : 1 ≤ s) (t : ℝ) :
    ReciprocalSums.Analysis.VerticalCharacters.Realized s 211 (phase t) := by
  let Ψ : (Fin 1 → CircleFourier.Circle) → ℂ := fun v => character (v 0)
  have hΨ (v) : ‖Ψ v‖ ≤ (1 : ℝ≥0) := le_of_eq (norm_character (v 0))
  have hLip : LipschitzWith characterLipConstant Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (character_lipschitz.dist_le_mul (x 0) (y 0)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) characterLipConstant.coe_nonneg)
  let T := RationalTorus.affineNiltest 1 0 (fun _ : Unit => fun _ => -t)
    Ψ 1 characterLipConstant hΨ hLip
  have hT : T.ComplexityLE 12 := by
    apply RationalTorus.affineNiltest_complexity 1 0 (fun _ : Unit => fun _ => -t)
      Ψ 1 characterLipConstant hΨ hLip (by norm_num) (by norm_num)
    change Real.log (2 + 1 + 2 * Real.pi) ≤ 12
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 1 + 2 * Real.pi)
    linarith [Real.pi_lt_four]
  have ht : (T.raiseStep hs).ComplexityLE 211 := by
    refine (T.raiseStep_complexity hs (by norm_num : (0:ℝ) ≤ 12) hT).mono ?_
    norm_num [raisedNiltestBudget]
  refine ⟨_,_,_,_,_,_,_,1,(RationalTorus.nilmanifold 1).raiseStep hs,
    T.raiseStep hs,rfl,ht,?_⟩
  intro x
  rw [Niltest.raiseStep_eval]
  simp [T,Ψ,phase,RationalTorus.affineNiltest_eval]

theorem mono {s : ℕ} {u : (Unit → ℤ) → ℂ} {p b : ℝ}
    (hu : ReciprocalSums.Analysis.VerticalCharacters.Realized s p u) (hp : p ≤ b) : ReciprocalSums.Analysis.VerticalCharacters.Realized s b u := by
  obtain ⟨L,l,a,t,g,c,h,m,D,T,ht,hc,he⟩ := hu
  exact ⟨L,l,a,t,g,c,h,m,D,T,ht,hc.mono hp,he⟩

/-- Product in one step via the unit-norm product construction, not the
    looser generic product whose raw norm cap would be exponential. -/
theorem product {s : ℕ} {p : ℝ} {ι : Type} [Fintype ι] (hp : 0 ≤ p)
    (hi : (Fintype.card ι:ℝ) ≤ p) (u : ι → (Unit → ℤ) → ℂ)
    (hu : ∀ i, ReciprocalSums.Analysis.VerticalCharacters.Realized s p (u i)) :
    ReciprocalSums.Analysis.VerticalCharacters.Realized s (productNiltestBudget p) (fun x => ∏ i, u i x) := by
  unfold ReciprocalSums.Analysis.VerticalCharacters.Realized at hu
  choose L l a t g c h d D T hw using hu
  letI : ∀ i, LieRing (L i) := l
  letI : ∀ i, LieAlgebra ℚ (L i) := a
  letI : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i) := t
  letI : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i) := g
  letI : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i) := c
  letI : ∀ i, T2Space (ℝ ⊗[ℚ] L i) := h
  letI : FiniteDimensional ℚ (∀ i, L i) := (productFinBasis D).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) := realification_moduleTopology_t2 (productFinBasis D)
  have hc : ∀ i, (T i).ComplexityLE p := fun i => (hw i).2.1
  have hn : ∀ i, (T i).normBound ≤ 1 := fun i => (hw i).1.le
  refine ⟨(∀ i, L i),_,_,_,_,_,_,_,RationalFilteredNilmanifold.pi D,
    unitBoundedPiNiltest D T hp hi hc hn, rfl,
    unitBoundedPiNiltest_complexity D T hp hi hc hn,?_⟩
  intro x
  rw [unitBoundedPiNiltest_eval]
  exact prod_congr rfl (fun i _ => (hw i).2.2 x)

def modulated (t : ℝ) (u : (Unit → ℤ) → ℂ) : (Unit → ℤ) → ℂ :=
  fun x => u x * phase t x

theorem modulated_eval (t : ℝ) (u : (Unit → ℤ) → ℂ) (n : ℕ) :
    sampled (modulated t u) n = wave t n * sampled u n := by
  rw [← phase_sampled]
  simp only [sampled,modulated,star_mul]

theorem modulated_pair (H : ℕ) (t : ℝ) (u : (Unit → ℤ) → ℂ) :
    pair H (sampled (modulated t u)) =
      ∑ n ∈ Ioc 0 H, wave t n * (sampled u n * signal (upper H) n) := by
  simp only [pair,modulated_eval,mul_assoc]

theorem modulated_realized {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : 0 ≤ p)
    (t : ℝ) (u : (Unit → ℤ) → ℂ) (hu : ReciprocalSums.Analysis.VerticalCharacters.Realized s p u) :
    ReciprocalSums.Analysis.VerticalCharacters.Realized s (productNiltestBudget (p + 211)) (modulated t u) := by
  let v : Bool → (Unit → ℤ) → ℂ := fun b => if b then u else phase t
  have hv : ∀ b, ReciprocalSums.Analysis.VerticalCharacters.Realized s (p+211) (v b) := by
    intro b
    cases b
    · exact mono (phase_real hs t) (le_add_of_nonneg_left hp)
    · exact mono hu (by linarith)
  have hi : (Fintype.card Bool:ℝ) ≤ p+211 := by
    rw [Fintype.card_bool]
    push_cast
    linarith
  have h := product (show 0 ≤ p + 211 by positivity) hi v hv
  have he : (fun x => ∏ b, v b x) = modulated t u := by
    funext x
    simp [Fintype.prod_bool,v,modulated,mul_comm]
  exact he ▸ h

/-- The discrepancy is real-valued, so the conjugated carrier used in
Fourier extraction and the straight ReciprocalSums.Analysis.ShortIntervals.seq reading agree in norm. -/
def plain (u : (Unit → ℤ) → ℂ) (n : ℕ) := u (fun _ => (n:ℤ))

theorem paired_norm (H : ℕ) (u : (Unit → ℤ) → ℂ) :
    ‖pair H (sampled u)‖ = ‖pair H (plain u)‖ := by
  have h : pair H (sampled u) = star (pair H (plain u)) := by
    unfold pair
    rw [star_sum]
    refine sum_congr rfl fun n _ => ?_
    have hr : star (signal (upper H) n) = signal (upper H) n := by
      change star ((ReciprocalSums.Analysis.InverseTheorem.F H n:ℝ):ℂ) = ((ReciprocalSums.Analysis.InverseTheorem.F H n:ℝ):ℂ)
      exact Complex.conj_ofReal _
    rw [star_mul,hr,mul_comm (signal (upper H) n)]
    rfl
  rw [h,norm_star]

theorem loss_mono {r A H C J : ℕ} (hl : 2 ≤ Real.log H) (hc : C ≤ J) :
    loss r A C H ≤ loss r A J H := by
  have hb : 2 ≤ budgetP r A H := (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have hj : 1 ≤ budgetP r A H + (J:ℝ) := by linarith only [hb,Nat.cast_nonneg (α:=ℝ) J]
  have hx : 0 ≤ budgetP r A H + (C:ℝ) := by linarith only [hb,Nat.cast_nonneg (α:=ℝ) C]
  exact (pow_le_pow_left₀ hx (add_le_add le_rfl (Nat.cast_le.mpr hc)) C).trans
    (pow_le_pow_right₀ hj hc)

theorem cost_anti {r A H C J : ℕ} (hl : 2 ≤ Real.log H) (hc : C ≤ J) :
    cost r A J H ≤ cost r A C H := by
  unfold cost
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (loss_mono hl hc))) (by positivity)

theorem cap (r A C d : ℕ) :
    ∃ J : ℕ, 2 ≤ J ∧ C ≤ J ∧ d ≤ J ∧ ∀ᶠ H : ℕ in atTop,
      productNiltestBudget (loss r A d H + 211) ≤ loss r A J H := by
  obtain ⟨k,_,hk⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C d)^d + 211
  obtain ⟨b,hb,hp⟩ := exists_natPolynomial_eval_budget ((Y + Polynomial.C k)^k)
  let J := b + C + d
  refine ⟨J,by omega,by omega,by omega,?_⟩
  filter_upwards [log_eventually 2] with H hl
  have h0 : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have h1 : 0 ≤ loss r A d H := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg d)) d
  have h : (loss r A d H + 211 + (k:ℝ))^k ≤ loss r A b H := by
    simpa [ReciprocalSums.Analysis.InverseTheorem.loss,X,Y,Polynomial.eval₂_pow] using hp (budgetP r A H) h0
  exact (hk _ (by positivity)).trans (h.trans (loss_mono hl (by omega)))

end ReciprocalSums.PrimeDistribution.Shifts
end
