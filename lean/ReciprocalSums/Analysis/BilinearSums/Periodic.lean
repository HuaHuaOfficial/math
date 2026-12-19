import ReciprocalSums.AnalyticNumberTheory.ApplyInverse
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Diophantine.Literature
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums

/-- Uniformity in the prefix is essential for allowing different local periods.
Adapted from ReciprocalSums.Analysis.InverseTheorem.class_sum. -/
theorem prefixes :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ q : ℕ, 0<q → (q:ℝ) ≤ R H →
    ∀ g : ZMod q → ℂ, (∀ a, ‖g a‖ ≤ 1) →
    ‖∑ n ∈ Ioc 0 N, g (n:ZMod q) * signal (upper H) n‖ ≤ 7*q*((H:ℝ)/R H) := by
  filter_upwards [max_exp, big_u,level_le_H,R_eight,dominates 0 1] with H hp hu hle he hR
  intro N hn q hq hqr g hg
  simp only [pow_zero,mul_one] at hR
  have h0 := Rpos H
  have hQ : q ≤ upper H := Nat.le_floor hqr
  have hz : upper H ≤ z H := upper_mono hu.1 (by omega)
  have hlev := hQ.trans (level_room (hq.trans_le hQ) hz)
  have hχ (χ : DirichletCharacter ℂ q) :
      ‖corr N (upper H) χ‖ ≤ 6*((H:ℝ)/R H) := by
    have h1 := model_wide hu.1 hu.2 (show N ≤ 2*H by omega) (hq.trans_le hQ)
      hz hq hlev χ (fun _ => hQ)
    have hb : allowance H ≤ 4*((H:ℝ)/R H) := by
      unfold allowance
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) h0
        (Real.exp_le_exp.mpr (width_mono hu.1 (show H ≤ 2*H by omega)))
    rw [corr_eq]
    exact (norm_sub_le _ _).trans ((add_le_add (hp N hn q hq (hlev.trans hle) χ)
      (h1.trans hb)).trans_eq (by ring))
  have hs := periodic_reduce hq hQ hχ g hg
  have hh : Real.log q ≤ (q:ℝ)*((H:ℝ)/R H) := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
    exact (one_le_div h0).mpr ((le_self_pow₀ hR (by decide : (8:ℕ)≠0)).trans he)
  linarith only [hs,hh]

structure Piece (H : ℕ) where
  a : ℕ
  b : ℕ
  ab : a ≤ b
  hi : b ≤ H
  q : ℕ
  pos : 0 < q
  tag : ZMod q → ℂ
  bound : ∀ x, ‖tag x‖ ≤ 1

def pair (H : ℕ) (w : ℕ → ℂ) := ∑ n ∈ Ioc 0 H, w n * signal (upper H) n
def Piece.eval {H : ℕ} (p : Piece H) (n : ℕ) : ℂ :=
  if n ∈ Ioc p.a p.b then p.tag n else 0
theorem piece_sum {H : ℕ} (p : Piece H) :
    pair H p.eval = ∑ n ∈ Ioc p.a p.b, p.tag n * signal (upper H) n := by
  unfold pair Piece.eval
  simp only [ite_mul,zero_mul,← sum_filter]
  have e : (Ioc 0 H).filter (fun n => n ∈ Ioc p.a p.b) = Ioc p.a p.b := by
    ext n
    simp only [mem_filter,mem_Ioc]
    have := p.hi
    omega
  rw [e]

theorem pieces :
    ∀ᶠ H : ℕ in atTop, ∀ p : Piece H, (p.q:ℝ) ≤ R H →
      ‖pair H p.eval‖ ≤ 14*p.q*((H:ℝ)/R H) := by
  filter_upwards [prefixes] with H hh
  intro p hq
  rw [piece_sum,interval_sub p.ab]
  refine (norm_sub_le _ _).trans ((add_le_add
    (hh p.b p.hi p.q p.pos hq p.tag p.bound)
    (hh p.a (p.ab.trans p.hi) p.q p.pos hq p.tag p.bound)).trans_eq ?_)
  ring

/-- No disjointness or common modulus is required. -/
def approxSum {H J : ℕ} (p : Fin J → Piece H) (n : ℕ) := ∑ j, (p j).eval n

theorem local_bound :
    ∀ᶠ H : ℕ in atTop, ∀ J : ℕ, ∀ p : Fin J → Piece H,
    (∑ j, ((p j).q:ℝ)) ≤ Real.sqrt (R H) →
    ‖pair H (approxSum p)‖ ≤ 14*((H:ℝ)/Real.sqrt (R H)) := by
  filter_upwards [pieces,dominates 0 1] with H hp hR
  simp only [pow_zero,mul_one] at hR
  intro J p hs
  have eq : pair H (approxSum p) = ∑ j, pair H (p j).eval := by
    simp only [pair, approxSum, Finset.sum_mul]
    rw [sum_comm]
  rw [eq]
  have hr := Rpos H
  calc
    _ ≤ ∑ j, ‖pair H (p j).eval‖ := norm_sum_le _ _
    _ ≤ ∑ j, 14 * ((p j).q:ℝ) * ((H:ℝ)/R H) := by
      refine sum_le_sum fun j _ => hp (p j) ?_
      have h := single_le_sum (f:=fun i => ((p i).q:ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ j)
      exact (h.trans hs).trans (Real.sqrt_le_iff.mpr ⟨hr.le,by nlinarith⟩)
    _ = 14 * (∑ j, ((p j).q:ℝ)) * ((H:ℝ)/R H) := by rw [←Finset.sum_mul,←Finset.mul_sum]
    _ ≤ 14 * Real.sqrt (R H) * ((H:ℝ)/R H) := by gcongr
    _ = _ := by
      have h0 := Real.sqrt_pos.mpr hr
      field_simp
      nlinarith [congrArg (fun x : ℝ => x * (H:ℝ)) (Real.sq_sqrt hr.le)]
end ReciprocalSums.Analysis.BilinearSums
