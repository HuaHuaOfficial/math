import ReciprocalSums.Analysis.CorrelationEstimates.StepOne
import ReciprocalSums.AnalyticNumberTheory.Major

/-!
Same-H completion for frozen coefficients. This file is independent of the
GSI02 contraposition: no unproved high-step bound is used. The only analytic
weight in the unconditional specialization is ReciprocalSums.FourierEstimates.signal (upper H).
-/
open OAI.Erdos3
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open scoped Classical BigOperators
noncomputable section
namespace ReciprocalSums.PrimeDistribution.FixedCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4000

def wave (t : ℝ) (n : ℕ) : ℂ := Ex ((n:ℝ) * t)

def Complete (H : ℕ) (f : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ t : ℝ, ‖∑ n ∈ Ioc 0 H, wave t n * f n‖ ≤ B

/-- Major arcs are paid directly by a single global Abel identity and
    periodic prefix control, without replacing the orbit by local constants. -/
theorem major_direct (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ t ∈ plainArcs ⌊Real.exp (width H / 6)⌋₊ H,
    ‖pair H (wave t)‖ ≤ cost r A C H / 2 := by
  filter_upwards [ReciprocalSums.Analysis.BilinearSums.prefixes,ReciprocalSums.Analysis.CorrelationEstimates.exp_width_div_dominates 6 0 (by decide)
    (1+2*Real.pi) (by positivity), ReciprocalSums.Analysis.BilinearSums.room r A C, eventually_ge_atTop 1]
    with H hp he hr hh
  simp only [pow_zero,mul_one] at he
  intro t ht
  let P := ⌊Real.exp (width H / 6)⌋₊
  have hP : (P:ℝ) ≤ Real.exp (width H / 6) := Nat.floor_le (Real.exp_nonneg _)
  obtain ⟨q,a,hq,hqp,_,_,hβ⟩ := ht
  have hqP : (q:ℝ) ≤ Real.exp (width H / 6) := (Nat.cast_le.mpr hqp).trans hP
  have hwidth : 0 ≤ width H := by unfold width; positivity
  have hqR : (q:ℝ) ≤ R H := hqP.trans (Real.exp_le_exp.mpr (by linarith))
  let β := t - (a:ℝ)/q
  have hf (M : ℕ) (hm : M ≤ H) :
      ‖∑ n ∈ Ioc 0 M, signal (upper H) n * ratPhase q a n‖ ≤ 7*q*((H:ℝ)/R H) := by
    simpa only [mul_comm (signal (upper H) _)] using
      hp M hm q hq hqR (ratPhase q a) (ratPhase_norm q a)
  have hs := majorPhase hq a (signal (upper H)) β hf
  rw [show (a:ℝ)/q + β = t by unfold β; ring] at hs
  have hprice : (q:ℝ) * (1 + 2 * Real.pi * H * |β|) ≤ Real.sqrt (R H) := by
    have hc : 1 + 2 * Real.pi * H * |β| ≤ (1 + 2 * Real.pi) * P :=
      major_loss hh hq hβ (hq.trans hqp)
    refine (mul_le_mul hqP (hc.trans (mul_le_mul he hP (by positivity) (by positivity)))
      (by positivity) (by positivity)).trans_eq ?_
    unfold R
    rw [← Real.exp_half, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hR := Rpos H
  have hs' : ‖pair H (wave t)‖ ≤ 7*q*((H:ℝ)/R H) * (1 + 2*Real.pi*H*|β|) := by
    simpa only [wave,pair,mul_comm (signal (upper H) _)] using hs
  refine hs'.trans ?_
  calc
    _ = ((q:ℝ) * (1 + 2 * Real.pi * H * |β|)) * (7 * ((H:ℝ)/R H)) := by ring
    _ ≤ Real.sqrt (R H) * (7*((H:ℝ)/R H)) :=
      mul_le_mul_of_nonneg_right hprice (by positivity)
    _ = 7*((H:ℝ)/Real.sqrt (R H)) := by
      have h0 := Real.sqrt_pos.mpr hR
      field_simp
      exact Real.sq_sqrt hR.le
    _ ≤ cost r A C H / 2 := by
      linarith only [hr,show 0 ≤ (H:ℝ)/Real.sqrt (R H) by positivity]

/-- No periodicity of t is assumed. The cyclic wrapper only reads n=1,...,H. -/
theorem raw_complete (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, Complete H (signal (upper H)) (cost r A C H / 2) := by
  filter_upwards [major_direct r A C, ReciprocalSums.Analysis.CorrelationEstimates.minor_linear_bound r A C] with H hm hn
  intro t
  let s := Int.fract t
  have heq : wave t = wave s := by
    funext n
    have h : (n:ℝ) * t = (n:ℝ) * s + (((n:ℤ) * ⌊t⌋:ℤ) : ℝ) := by
      unfold s
      rw [Int.fract, Int.cast_mul, Int.cast_natCast]
      ring
    unfold wave
    rw [h, ReciprocalSums.Analysis.CorrelationEstimates.Ex_int_add]
  change ‖pair H (wave t)‖ ≤ _
  rw [heq]
  by_contra! hlarge
  have hsmall : s ∉ plainArcs ⌊Real.exp (width H / 6)⌋₊ H :=
    fun h => (not_lt_of_ge (hm s h)) hlarge
  let g : ZMod (6*H+1) → ℂ := fun x => star (wave s x.val)
  have hg (n : ℕ) (hn' : n ∈ Ioc 0 H) : against g n = wave s n := by
    have hle := (mem_Ioc.mp hn').2
    simp only [against,g,ZMod.val_natCast_of_lt (show n < 6*H+1 by omega),star_star]
  have he : pair H (against g) = pair H (wave s) := by
    exact sum_congr rfl (fun n h => congrArg (fun a : ℂ => a * signal (upper H) n) (hg n h))
  have hp := hn g 1 s (by simp) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    (fun n h => by rw [hg n h,one_mul]; rfl) hsmall
  rw [he] at hp
  exact (not_lt_of_ge hp.le) hlarge

theorem raw_bounded :
    ∀ᶠ H : ℕ in atTop, ∀ n ∈ Ioc 0 H, ‖signal (upper H) n‖ ≤ (Real.log H)^10 := by
  filter_upwards [ReciprocalSums.Analysis.InverseTheorem.F_bound,log_eventually 1] with H h hl
  intro n hn
  change ‖(ReciprocalSums.Analysis.InverseTheorem.F H n : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (h n hn).trans (pow_le_pow_right₀ hl (by decide))

/-- A character on any cyclic modulus is an ordinary wave on the integers.
    No smallness and, in particular, no n<q is needed. -/
theorem char_wave {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) :
    ∃ u : ℝ, ∀ n : ℕ, χ (n:ZMod q) = wave u n := by
  obtain ⟨u,hu⟩ := CircleFourier.exists_real_character_phase (AddChar.norm_apply χ 1)
  refine ⟨u, fun n => ?_⟩
  have hn : (((n:ℝ)*u : ℝ) : CircleFourier.Circle) = n • (u : CircleFourier.Circle) := by
    simpa only [nsmul_eq_mul] using
      (AddCircle.coe_nsmul (p := (1:ℝ)) (n := n) (x := u))
  rw [wave, ← ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex,hn,CircleFourier.character_nsmul,hu,
    ← AddChar.map_nsmul_eq_pow]
  simp

theorem twist {q H : ℕ} [NeZero q] {f : ℕ → ℂ} {B : ℝ}
    (hb : Complete H f B) (v : ZMod q → ℂ) (c : AddChar (ZMod q) ℂ → ℂ)
    (hv : ∀ x, v x = ∑ χ, c χ * χ x) (t : ℝ) :
    ‖∑ n ∈ Ioc 0 H, v n * wave t n * f n‖ ≤ (∑ χ, ‖c χ‖) * B := by
  have he :
      (∑ n ∈ Ioc 0 H, v n * wave t n * f n) =
        ∑ χ, c χ * ∑ n ∈ Ioc 0 H, χ (n:ZMod q) * wave t n * f n := by
    simp only [hv,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨u,hu⟩ := char_wave χ
  simp only [hu,wave,← ReciprocalSums.Analysis.CorrelationEstimates.Ex_add,← mul_add]
  exact hb (u+t)

/-- A single congruence class has Fourier mass *one*, even for arbitrarily
    large q. No factor q and no common modulus are charged. -/
theorem residue {q H : ℕ} [NeZero q] {f : ℕ → ℂ} {B : ℝ}
    (hb : Complete H f B) (a : ZMod q) :
    Complete H (fun n => finiteIndicator {a} (n:ZMod q) * f n) B := by
  intro t
  have h := twist hb (finiteIndicator {a}) (finiteFourierCoeff (finiteIndicator {a}))
    (fun x => (finiteFourier_inversion _ x).symm) t
  rw [finiteFourierCoeff_singleton_mass,one_mul] at h
  simpa only [← mul_assoc, mul_comm (wave t _) (finiteIndicator {a} _)] using h

/-- Cost of exact, unsplit prefix completion. The smoothing parameter is
    free; the uniform error is paid once using the original H-bound. -/
def toll (H : ℕ) (B U δ : ℝ) := 2/δ * B + 2*δ*((H:ℝ)+1)*U

theorem prefix_bound {H M : ℕ} {f : ℕ → ℂ} {B U δ : ℝ}
    (hb : Complete H f B) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hf : ∀ n ∈ Ioc 0 H, ‖f n‖ ≤ U)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : M ≤ H) (t : ℝ) :
    ‖∑ n ∈ Ioc 0 M, wave t n * f n‖ ≤ toll H B U δ := by
  letI : DecidableEq (ZMod (H+1)) := ZMod.decidableEq (H+1)
  let I := cyclicInterval (1 : ZMod (H+1)) M
  obtain ⟨v,c,_,herr,hc,hv⟩ :=
    exists_cyclic_interval_fourier_smoothing (1 : ZMod (H+1)) M hδ hδ1
  have htw := twist hb v c hv t
  let d : ZMod (H+1) → ℝ := fun x => ‖finiteIndicator I x - v x‖
  have htot : ∑ x, d x ≤ 2*δ*((H:ℝ)+1) := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,Nat.cast_add,Nat.cast_one,
        div_le_iff₀ (by positivity)] at herr
    simpa only [d, I] using herr
  have hvsum : ∑ n ∈ Ioc 0 H, d (n:ZMod (H+1)) ≤ 2*δ*((H:ℝ)+1) := by
    have hi : Set.InjOn (fun n : ℕ => (n:ZMod (H+1))) (Ioc 0 H : Finset ℕ) := by
      intro x hx y hy hxy
      have hx' := (mem_Ioc.mp hx).2
      have hy' := (mem_Ioc.mp hy).2
      have he := congrArg ZMod.val hxy
      simpa only [ZMod.val_natCast_of_lt (show x < H+1 by omega),
        ZMod.val_natCast_of_lt (show y < H+1 by omega)] using he
    rw [← sum_image hi]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => show 0 ≤ d x from
      norm_nonneg _)).trans htot
  have heq :
      (∑ n ∈ Ioc 0 M, wave t n * f n) =
        ∑ n ∈ Ioc 0 H, finiteIndicator I (n:ZMod (H+1)) * wave t n * f n := by
    have hset : (Ioc 0 H).filter (fun n : ℕ => (n:ZMod (H+1)) ∈ I) = Ioc 0 M := by
      ext n
      simp only [mem_filter,mem_Ioc]
      have he (hn : n ≤ H) : (n:ZMod (H+1)) ∈ I ↔ 1 ≤ n ∧ n < M+1 := by
        simpa only [Nat.cast_one,Nat.add_sub_cancel,ZMod.val_natCast_of_lt
          (show n < H+1 by omega)] using
          (mem_cyclicInterval_representatives 1 (M+1) (by omega)
            (show M+1 ≤ H+1 by omega) (n:ZMod (H+1)))
      constructor
      · rintro ⟨⟨hu,hl⟩,hmem⟩
        have h := (he hl).mp hmem
        omega
      · intro h
        exact ⟨by omega, (he (by omega)).mpr (by omega)⟩
    rw [← hset,sum_filter]
    simp only [finiteIndicator,ite_mul,zero_mul,one_mul]
  have hdiff :
      ‖(∑ n ∈ Ioc 0 H, finiteIndicator I (n:ZMod (H+1)) * wave t n * f n) -
        (∑ n ∈ Ioc 0 H, v n * wave t n * f n)‖ ≤ 2*δ*((H:ℝ)+1)*U := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hvsum hU)
    rw [Finset.sum_mul]
    refine sum_le_sum fun n hn => ?_
    rw [← sub_mul,← sub_mul,norm_mul,norm_mul,wave,ReciprocalSums.Analysis.CorrelationEstimates.norm_Ex,mul_one]
    exact mul_le_mul_of_nonneg_left (hf n hn) (norm_nonneg _)
  rw [heq]
  unfold toll
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hdiff
    (htw.trans (mul_le_mul_of_nonneg_right hc hB))).trans_eq (add_comm _ _))

def variation (H : ℕ) (b : ℕ → ℂ) : ℝ :=
  ‖b (H+1)‖ + ∑ n ∈ Ioc 0 H, ‖b (n+1) - b n‖

theorem variation_nonneg (H : ℕ) (b : ℕ → ℂ) : 0 ≤ variation H b := by
  unfold variation
  positivity

theorem abel {H : ℕ} (f b : ℕ → ℂ) {E : ℝ} (_hE : 0 ≤ E)
    (hf : ∀ M : ℕ, M ≤ H → ‖∑ n ∈ Ioc 0 M, f n‖ ≤ E) :
    ‖∑ n ∈ Ioc 0 H, f n * b n‖ ≤ E * variation H b := by
  rw [ReciprocalSums.FourierEstimates.prefixParts,variation,mul_add,Finset.mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf H le_rfl) (norm_nonneg _)
  · refine sum_le_sum fun n hn => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf n (mem_Ioc.mp hn).2) (norm_nonneg _)

/-- One frozen multiplier: single residue class, unrestricted real
    frequency, complex amplitude. q=1 specializes to the unmasked case. -/
structure Atom where
  q : ℕ
  qpos : 0 < q
  a : ZMod q
  freq : ℝ
  amp : ℕ → ℂ

def Atom.eval (p : Atom) (n : ℕ) : ℂ :=
  finiteIndicator {p.a} (n:ZMod p.q) * wave p.freq n * p.amp n

theorem atom_bound {H : ℕ} {f : ℕ → ℂ} {B U δ : ℝ} (p : Atom)
    (hb : Complete H f B) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hf : ∀ n ∈ Ioc 0 H, ‖f n‖ ≤ U)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖∑ n ∈ Ioc 0 H, p.eval n * f n‖ ≤ toll H B U δ * variation H p.amp := by
  let : NeZero p.q := ⟨p.qpos.ne'⟩
  let F : ℕ → ℂ := fun n => finiteIndicator {p.a} (n:ZMod p.q) * f n
  have hF : ∀ n ∈ Ioc 0 H, ‖F n‖ ≤ U := by
    intro n hn
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (finiteIndicator_norm_le_one _ _)).trans
      (hf n hn)
  have hpre (M : ℕ) (hm : M ≤ H) :
      ‖∑ n ∈ Ioc 0 M, wave p.freq n * F n‖ ≤ toll H B U δ :=
    prefix_bound (residue hb p.a) hB hU hF hδ hδ1 hm p.freq
  have hs := abel (fun n => wave p.freq n * F n) p.amp
    (show 0 ≤ toll H B U δ by unfold toll; positivity) hpre
  have he : (∑ n ∈ Ioc 0 H, p.eval n * f n) =
      ∑ n ∈ Ioc 0 H, (wave p.freq n * F n) * p.amp n := by
    refine sum_congr rfl fun n _ => ?_
    unfold F Atom.eval
    ring
  rw [he]
  exact hs

theorem frozen_bound {H : ℕ} {B U δ : ℝ} {J : Type} [Fintype J]
    (p : J → Atom) (f : J → ℕ → ℂ)
    (hb : ∀ j, Complete H (f j) B) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hf : ∀ j, ∀ n ∈ Ioc 0 H, ‖f j n‖ ≤ U)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖∑ n ∈ Ioc 0 H, ∑ j, (p j).eval n * f j n‖ ≤
      toll H B U δ * ∑ j, variation H (p j).amp := by
  rw [sum_comm,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    atom_bound (p j) (hb j) hB hU (hf j) hδ hδ1)

end ReciprocalSums.PrimeDistribution.FixedCoefficients
end
