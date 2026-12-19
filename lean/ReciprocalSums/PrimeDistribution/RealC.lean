import ReciprocalSums.PrimeDistribution.FreezeB
import ReciprocalSums.Analysis.VerticalCharacters.Frozen
import ReciprocalSums.Analysis.Factorization.Room

/-!
The actual ReciprocalSums.Analysis.VerticalCharacters.Realized 1 integer-line orbit can be multiplied by any
real additive phase before pairing with the original prime discrepancy.
Its observable need not be vertical and need not factor through ZMod.
No high-step cancellation assumption is made here.
-/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.PrimeDistribution.FixedCoefficients
open scoped Classical BigOperators TensorProduct
noncomputable section
namespace ReciprocalSums.PrimeDistribution.RealWeights
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2500

def size (H : ℕ) : ℝ := ((6*H+1:ℕ):ℝ) * (Real.log H)^10

/-- This is the very same group and normalization that pay for a raw
    inverse witness. Only the signal is zero-extended; no periodicity is
    imposed on the orbit or on an externally chosen frequency. -/
def embed (H : ℕ) (t : ℝ) (x : ZMod (6*H+1)) : ℂ :=
  if x.val ∈ Ioc 0 H then
    wave t x.val * signal (upper H) x.val / (((Real.log H)^10:ℝ):ℂ)
  else 0

theorem embed_small {H : ℕ} (hl : 2 ≤ Real.log H)
    (hb : ∀ n ∈ Ioc 0 H, ‖signal (upper H) n‖ ≤ (Real.log H)^10)
    (t : ℝ) (x : ZMod (6*H+1)) : ‖embed H t x‖ ≤ 1 := by
  have hp : 0 < Real.log H := by linarith
  unfold embed
  split
  · rename_i hx
    rw [norm_div,norm_mul,ReciprocalSums.PrimeDistribution.FixedCoefficients.wave,ReciprocalSums.Analysis.CorrelationEstimates.norm_Ex,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact hb x.val hx
  · simp

theorem embed_eval (H : ℕ) (t : ℝ) (w : ℕ → ℂ) :
    ‖𝔼 x : ZMod (6*H+1), embed H t x * star (w x.val)‖ =
      ‖∑ n ∈ Ioc 0 H, wave t n * (star (w n) * signal (upper H) n)‖ / size H := by
  have he : (∑ x : ZMod (6*H+1), embed H t x * star (w x.val)) =
      (∑ n ∈ Ioc 0 H, wave t n * (star (w n) * signal (upper H) n)) /
        (((Real.log H)^10:ℝ):ℂ) := by
    simp only [embed,ite_mul,zero_mul,← sum_filter,Finset.sum_div]
    symm
    refine sum_bij (fun n _ => (n : ZMod (6*H+1))) ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := (mem_Ioc.mp hn).2
      exact mem_filter.mpr ⟨mem_univ _,by rwa [ZMod.val_natCast_of_lt (show n<6*H+1 by omega)]⟩
    · intro n hn m hm h
      have hn' := (mem_Ioc.mp hn).2
      have hm' := (mem_Ioc.mp hm).2
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (show n < 6*H+1 by omega),
        ZMod.val_natCast_of_lt (show m < 6*H+1 by omega)] using hv
    · intro x hx
      exact ⟨x.val,(mem_filter.mp hx).2,ZMod.natCast_zmod_val x⟩
    · intro n hn
      have hn' := (mem_Ioc.mp hn).2
      rw [ZMod.val_natCast_of_lt (show n < 6*H+1 by omega)]
      ring
  rw [Fintype.expect_eq_sum_div_card,he,ZMod.card,norm_div,norm_div,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_div]
  unfold size
  rw [mul_comm ((Real.log H)^10)]

def sampled (u : (Unit → ℤ) → ℂ) (n : ℕ) : ℂ := star (u (fun _ => (n:ℤ)))

theorem sampled_bounded {u : (Unit → ℤ) → ℂ} {p : ℝ} {s : ℕ}
    (hu : ReciprocalSums.Analysis.VerticalCharacters.Realized s p u) (n : ℕ) : ‖sampled u n‖ ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,T,h1,_,he⟩ := hu
  rw [sampled,norm_star,← he]
  exact (T.norm_le _).trans (by rw [h1]; norm_num)

theorem size_pos {H : ℕ} (hl : 2 ≤ Real.log H) : 0 < size H := by
  have hh : 0 < Real.log H := by linarith
  unfold size
  positivity

theorem shift_sum (H : ℕ) (t u : ℝ) :
    (∑ n ∈ Ioc 0 H, wave t n * (star (wave u n) * signal (upper H) n)) =
      ∑ n ∈ Ioc 0 H, wave (t-u) n * signal (upper H) n := by
  refine sum_congr rfl fun n _ => ?_
  have h : star (wave u n) = wave (-u) n := by
    rw [ReciprocalSums.PrimeDistribution.FixedCoefficients.wave, ReciprocalSums.PrimeDistribution.FixedCoefficients.wave, ← ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex, ← CircleFourier.character_neg,
      ← AddCircle.coe_neg,ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex,mul_neg]
  rw [h,← mul_assoc,ReciprocalSums.PrimeDistribution.FixedCoefficients.wave,ReciprocalSums.PrimeDistribution.FixedCoefficients.wave,ReciprocalSums.PrimeDistribution.FixedCoefficients.wave,← ReciprocalSums.Analysis.CorrelationEstimates.Ex_add,← mul_add,sub_eq_add_neg]

private theorem transfer_budget (a d C K : ℕ) :
    ∃ D : ℕ, ∀ x : ℝ, 0 ≤ x →
      ((x+C)^C + (2*(x+a)^a+2+d)^d + 2 + (K:ℝ))^K ≤ (x+D)^D := by
  let X : Polynomial ℕ := Polynomial.X
  let Y : Polynomial ℕ := 2 * (X + Polynomial.C a)^a + 2
  let Z : Polynomial ℕ := (X + Polynomial.C C)^C + (Y + Polynomial.C d)^d + 2
  obtain ⟨D,_,hpoly⟩ := exists_natPolynomial_eval_budget ((Z + Polynomial.C K)^K)
  refine ⟨D,fun x hx => ?_⟩
  simpa [X,Y,Z,Polynomial.eval₂_pow] using hpoly x hx

private theorem toll_budget (a d C : ℕ) :
    ∃ D : ℕ, ∀ x : ℝ, 0 ≤ x →
      2*((x+C)^C + (2*(x+a)^a+2+d)^d + 12) ≤ (x+D)^D := by
  let X : Polynomial ℕ := Polynomial.X
  let Y : Polynomial ℕ := 2 * (X + Polynomial.C a)^a + 2
  let Z : Polynomial ℕ := (X + Polynomial.C C)^C + (Y + Polynomial.C d)^d + 12
  obtain ⟨D,_,hpoly⟩ := exists_natPolynomial_eval_budget (2*Z)
  refine ⟨D,fun x hx => ?_⟩
  simpa [X,Y,Z,Polynomial.eval₂_pow] using hpoly x hx

theorem envelope_nonneg {r A H : ℕ} (d : ℕ) (h : 0 ≤ budgetP r A H) :
    0 ≤ ReciprocalSums.Analysis.Factorization.envelope r A d H :=
  pow_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (pow_nonneg (add_nonneg h (Nat.cast_nonneg (ReciprocalSums.Analysis.ShortIntervals.power r))) (ReciprocalSums.Analysis.ShortIntervals.power r)))
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg d)) d

private theorem lower_eval {L V z : ℝ} (hv : 0 ≤ V) (hz : 0 < z) :
    Real.exp (-(L + V + 2)) * z ≤ z * Real.exp (-L) / 2 := by
  have hhalf : Real.exp (-(L + V + 2)) * 2 ≤ Real.exp (-L) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (2:ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2:ℝ)]) (Real.exp_nonneg _)) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hhalf hz.le]

/-- The proof uses a single polynomial in budgetP, with C (the requested
    saving) and ReciprocalSums.Analysis.ShortIntervals.power r (the ReciprocalSums.Analysis.Factorization envelope) kept independent. -/
theorem realized_one (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (u : (Unit → ℤ) → ℂ) (p : ℝ),
      p ≤ ReciprocalSums.Analysis.Factorization.envelope r A d H → ReciprocalSums.Analysis.VerticalCharacters.Realized 1 p u →
      Complete H (fun n => sampled u n * signal (upper H) n) (cost r A C H / 2) := by
  obtain ⟨K,_,hphase⟩ := exists_stepOne_scalar_phase_budget
  obtain ⟨D,hpoly⟩ := transfer_budget (ReciprocalSums.Analysis.ShortIntervals.power r) d C K
  filter_upwards [raw_complete r A D,raw_bounded,log_eventually 2] with H hraw hb hl
  intro u p hp hu t
  obtain ⟨L,_,_,_,_,_,_,m,M,T,_,hc,heval⟩ := hu
  let P := loss r A C H + ReciprocalSums.Analysis.Factorization.envelope r A d H + 2
  have h0 : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have h1 : 0 ≤ loss r A C H := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg C)) C
  have h2 : 0 ≤ ReciprocalSums.Analysis.Factorization.envelope r A d H := envelope_nonneg d h0
  have hP : 0 ≤ P := add_nonneg (add_nonneg h1 h2) (by norm_num : (0:ℝ) ≤ 2)
  have hm : p ≤ P := hp.trans ((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)))
  have hprice : (P + (K:ℝ))^K ≤ loss r A D H :=
    hpoly (budgetP r A H) h0
  have hsz := size_pos hl
  by_contra! hlarge
  have hin :
      Real.exp (-P) ≤ ‖𝔼 x : ZMod (6*H+1), embed H t x *
        star (T.evalCyclic (6*H+1) (fun _ => x))‖ := by
    change Real.exp (-P) ≤ ‖𝔼 x : ZMod (6*H+1), embed H t x *
      star (T.eval (fun _ => (x.val:ℤ)))‖
    rw [embed_eval H t (fun n => T.eval (fun _ => (n:ℤ)))]
    simp only [heval]
    rw [le_div_iff₀ hsz]
    refine le_trans ?_ hlarge.le
    exact lower_eval (L:=loss r A C H) h2 hsz
  obtain ⟨β,hβ⟩ := hphase M hP T (hc.mono hm) (embed H t) (embed_small hl hb t) hin
  simp only [ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex] at hβ
  change Real.exp (-((P+(K:ℝ))^K)) ≤ ‖𝔼 x : ZMod (6*H+1), embed H t x *
    star (wave β x.val)‖ at hβ
  rw [embed_eval H t (ReciprocalSums.PrimeDistribution.FixedCoefficients.wave β),shift_sum,le_div_iff₀ hsz] at hβ
  have hlo : Real.exp (-loss r A D H) * size H ≤
      Real.exp (-((P+(K:ℝ))^K)) * size H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hprice)) hsz.le
  have hup := hraw (t-β)
  change _ ≤ (size H * Real.exp (-loss r A D H)) / 2 at hup
  have hz : 0 < size H * Real.exp (-loss r A D H) := mul_pos hsz (Real.exp_pos _)
  rw [mul_comm (Real.exp (-loss r A D H))] at hlo
  exact (not_le_of_gt (half_lt_self hz)) ((hlo.trans hβ).trans hup)


private theorem fee (H : ℕ) {L V R : ℝ}
    (h1 : 0 ≤ L) (h2 : 0 ≤ V) (hz : 0 < size H) (hpr : 2*(L+V+12) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      toll H (size H * Real.exp (-R) / 2) ((Real.log H)^10) δ *
        Real.exp V ≤ size H * Real.exp (-L) / 4 := by
  let δ := Real.exp (-(L+V+12))
  have hδ : 0 < δ := Real.exp_pos _
  have hsq : Real.exp (-R) ≤ δ * δ := by
    unfold δ
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmain : 2/δ * ((size H * Real.exp (-R)) / 2) ≤ δ * size H := by
    calc
      _ ≤ 2/δ * (size H * (δ*δ) / 2) := by gcongr
      _ = _ := by field_simp
  have herr : 2*δ*((H:ℝ)+1)*(Real.log H)^10 ≤ 2*δ*size H := by
    unfold size
    rw [← mul_assoc (2*δ)]
    have hn : (H:ℝ)+1 ≤ ((6*H+1:ℕ):ℝ) := by push_cast; linarith
    gcongr
  have ht : toll H ((size H * Real.exp (-R)) / 2) ((Real.log H)^10) δ ≤ 3*δ*size H := by
    unfold toll
    linarith only [hmain,herr]
  refine ⟨δ,hδ,Real.exp_le_one_iff.mpr (by linarith),?_⟩
  have hp : 12 * δ * Real.exp V ≤ Real.exp (-L) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ Real.exp 12 by
        linarith [Real.add_one_le_exp (12:ℝ)]) hδ.le) (Real.exp_nonneg _)) ?_
    unfold δ
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right ht (Real.exp_nonneg _)).trans (by
    linarith only [mul_le_mul_of_nonneg_left hp hz.le])
/-- Same envelope for variation and for the true lower-step realization.
    It is harmless to select a common upper exponent before H is chosen. -/
theorem paid_toll (r A C d : ℕ) :
    ∃ D : ℕ, ∀ᶠ H : ℕ in atTop,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        toll H (cost r A D H / 2) ((Real.log H)^10) δ *
          Real.exp (ReciprocalSums.Analysis.Factorization.envelope r A d H) ≤ cost r A C H / 4 := by
  obtain ⟨D,hpoly⟩ := toll_budget (ReciprocalSums.Analysis.ShortIntervals.power r) d C
  refine ⟨D,?_⟩
  filter_upwards [log_eventually 2] with H hl
  let L := loss r A C H
  let V := ReciprocalSums.Analysis.Factorization.envelope r A d H
  have h0 : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have h1 : 0 ≤ L := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg C)) C
  have h2 : 0 ≤ V := envelope_nonneg d h0
  have hz := size_pos hl
  have hpr : 2*(L+V+12) ≤ loss r A D H :=
    hpoly (budgetP r A H) h0
  exact fee H h1 h2 hz hpr

def series {J : Type} [Fintype J] (a : J → Atom) (u : J → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j, (a j).eval n * u j n

def affordable {J : Type} [Fintype J] (r A d H : ℕ) (a : J → Atom) : Prop :=
  (∑ j, variation H (a j).amp) ≤ Real.exp (ReciprocalSums.Analysis.Factorization.envelope r A d H)

theorem mixed (r A C d : ℕ) :
    ∃ D : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {J : Type} [Fintype J]
      (a : J → Atom) (u : J → ℕ → ℂ), affordable r A d H a →
      (∀ j n, ‖u j n‖ ≤ 1) →
      (∀ j, Complete H (fun n => u j n * signal (upper H) n) (cost r A D H / 2)) →
      ‖pair H (series a u)‖ ≤ cost r A C H / 4 := by
  obtain ⟨D,hd⟩ := paid_toll r A C d
  refine ⟨D,?_⟩
  filter_upwards [hd,raw_bounded,log_eventually 2] with H h hf hl
  obtain ⟨δ,hδ,hδ1,ht⟩ := h
  intro J _ a u ha hu hc
  have hB : 0 ≤ cost r A D H / 2 := by
    change 0 ≤ size H * Real.exp (-loss r A D H) / 2
    have := size_pos hl
    positivity
  have hU : 0 ≤ (Real.log H)^10 := by positivity
  have hF (j : J) (n : ℕ) (hn : n ∈ Ioc 0 H) :
      ‖u j n * signal (upper H) n‖ ≤ (Real.log H)^10 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu j n)).trans (hf n hn)
  have hfr := frozen_bound a (fun j n => u j n * signal (upper H) n) hc hB hU hF hδ hδ1
  unfold pair series
  simp only [Finset.sum_mul,mul_assoc]
  refine hfr.trans (le_trans ?_ ht)
  exact mul_le_mul_of_nonneg_left ha (by unfold toll; positivity)

def actual {J : Type} (r A d H : ℕ) (u : J → (Unit → ℤ) → ℂ) : Prop :=
  ∀ j, ∃ p : ℝ, p ≤ ReciprocalSums.Analysis.Factorization.envelope r A d H ∧ ReciprocalSums.Analysis.VerticalCharacters.Realized 1 p (u j)

theorem drop_realized (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {J : Type} [Fintype J] (a : J → Atom)
      (u : J → (Unit → ℤ) → ℂ), affordable r A d H a → actual r A d H u →
      ‖pair H (series a (fun j => sampled (u j)))‖ ≤ cost r A C H / 4 := by
  obtain ⟨D,hd⟩ := mixed r A C d
  filter_upwards [hd,realized_one r A D d] with H hm h
  intro J _ a u ha hu
  refine hm a _ ha ?_ ?_
  · intro j
    obtain ⟨p,_,hs⟩ := hu j
    exact sampled_bounded hs
  · intro j
    obtain ⟨p,hp,hs⟩ := hu j
    exact h (u j) p hp hs

/-- Any large original inverse test is quantitatively separated from
    every such genuinely realized family. No choice of phases, moduli,
    coefficients, or orbit on a subsequent H can alter this inequality. -/
theorem paid_separation (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (g : ZMod (6*H+1) → ℂ), cost r A C H ≤ ‖pair H (against g)‖ →
      ∀ {J : Type} [Fintype J] (a : J → Atom) (u : J → (Unit → ℤ) → ℂ),
      affordable r A d H a → actual r A d H u →
      let v := series a (fun j => sampled (u j))
      3*cost r A C H/4 ≤ ‖pair H (against g - v)‖ ∧
      (H:ℝ) * Real.exp (-loss r A C H) < ∑ n ∈ Ioc 0 H, ‖against g n - v n‖ := by
  filter_upwards [drop_realized r A C d,cheap r A C,log_eventually 2] with H h hc hl
  intro g hg J _ a u ha hu v
  have hv : ‖pair H v‖ ≤ cost r A C H / 4 := h a u ha hu
  have hsub : pair H (against g - v) = pair H (against g) - pair H v := by
    simp only [pair,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have hr : 3*cost r A C H/4 ≤ ‖pair H (against g - v)‖ := by
    rw [hsub]
    linarith only [hg,hv,norm_le_norm_sub_add (pair H (against g)) (pair H v)]
  refine ⟨hr,?_⟩
  by_contra! hbad
  have hpos : 0 < cost r A C H := mul_pos (size_pos hl) (Real.exp_pos _)
  have hsmall := hc (against g - v) (by simpa only [Pi.sub_apply] using hbad)
  linarith only [hpos,hr,hsmall]

end ReciprocalSums.PrimeDistribution.RealWeights
end
