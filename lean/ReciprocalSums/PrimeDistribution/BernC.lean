import ReciprocalSums.PrimeDistribution.FreezeB
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
A single Bernstein polynomial is used on the entire closed unit interval.
The nodes are evaluation parameters of the family, never a mesh on which
an assertion is tested. The error inequality holds pointwise, from the
probability and exact variance identities. The same modulus, same integer
and same ordered orbit are preserved by the synthesis.
-/
open OAI.Erdos3 Finset ReciprocalSums.PrimeDistribution.FixedCoefficients ReciprocalSums.CramerModel
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Classical BigOperators unitInterval
noncomputable section
namespace ReciprocalSums.PrimeDistribution.Bernoulli
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400

theorem b_le (K j : ℕ) (x : I) : bernstein K j x ≤ 1 := by
  by_cases hj : j ≤ K
  · let k : Fin (K+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    exact (Finset.single_le_sum (f:=fun i : Fin (K+1) => bernstein K i x)
      (fun i _ => bernstein_nonneg) (mem_univ k)).trans_eq (bernstein.probability K x)
  · simp [bernstein_apply,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

theorem deriv_le (K j : ℕ) (t : ℝ) (ht : t ∈ I) :
    ‖(bernsteinPolynomial ℝ K j).derivative.eval t‖ ≤ (K:ℝ) := by
  let x : I := ⟨t,ht⟩
  cases j with
  | zero =>
    rw [bernsteinPolynomial.derivative_zero,Polynomial.eval_mul,Polynomial.eval_neg,
      Polynomial.eval_natCast,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    change (K:ℝ) * ‖bernstein (K-1) 0 x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg bernstein_nonneg]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (b_le _ _ _)
  | succ j =>
    rw [bernsteinPolynomial.derivative_succ,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_natCast,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_of_le_one_right (Nat.cast_nonneg K)
    change ‖bernstein (K-1) j x - bernstein (K-1) (j+1) x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    have h0 : 0 ≤ bernstein (K-1) j x := bernstein_nonneg
    have h1 : 0 ≤ bernstein (K-1) (j+1) x := bernstein_nonneg
    constructor
    · linarith only [h0,b_le (K-1) (j+1) x]
    · linarith only [h1,b_le (K-1) j x]

theorem lip (K j : ℕ) (x y : I) :
    ‖bernstein K j y - bernstein K j x‖ ≤ (K:ℝ) * ‖(y:ℝ) - (x:ℝ)‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => (bernsteinPolynomial ℝ K j).eval t)
    (f':=fun t => (bernsteinPolynomial ℝ K j).derivative.eval t)
    (fun t _ => ((bernsteinPolynomial ℝ K j).hasDerivAt t).hasDerivWithinAt)
    (deriv_le K j) (convex_Icc _ _) x.property y.property

def point (H n : ℕ) : I :=
  ⟨((min n H:ℕ):ℝ)/H,div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_right n H)) (Nat.cast_nonneg _)⟩

theorem step (H n : ℕ) :
    ‖(point H (n+1):ℝ) - (point H n:ℝ)‖ ≤ 1/(H:ℝ) := by
  have hlo : ((min n H :ℕ):ℝ) ≤ (min (n+1) H : ℕ) := by exact_mod_cast (show min n H ≤ min (n+1) H by omega)
  have hhi : ((min (n+1) H : ℕ):ℝ) ≤ (min n H : ℕ) + (1:ℝ) := by
    exact_mod_cast (show min (n+1) H ≤ min n H + 1 by omega)
  change ‖((min (n+1) H:ℕ):ℝ)/H - ((min n H:ℕ):ℝ)/H‖ ≤ _
  rw [Real.norm_eq_abs,← sub_div,abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr hlo) (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right (by linarith only [hhi]) (Nat.cast_nonneg _)

def coef (H K j n : ℕ) : ℂ := (bernstein K j (point H n) : ℂ)

theorem coef_variation {H : ℕ} (hh : 0 < H) (K j : ℕ) :
    variation H (coef H K j) ≤ 1 + (K:ℝ) := by
  unfold variation coef
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bernstein_nonneg]
    exact b_le _ _ _
  · calc
      _ ≤ ∑ _n ∈ Ioc 0 H, (K:ℝ) * (1/H) := by
        refine sum_le_sum fun n _ => ?_
        rw [← Complex.ofReal_sub,Complex.norm_real]
        exact (lip K j _ _).trans (mul_le_mul_of_nonneg_left (step H n) (Nat.cast_nonneg K))
      _ = (K:ℝ) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
        have hh' : 0 < (H:ℝ) := by exact_mod_cast hh
        field_simp

/-- The error scale e is free. This form avoids any appeal to a
    reconstruction theorem and is convenient for exponential budgets. -/
theorem mean_deviation {K : ℕ} (hk : K ≠ 0) {e : ℝ} (he : 0 < e)
    (hs : 1 ≤ e^2 * (K:ℝ)) (x : I) :
    (∑ j : Fin (K+1), |(x:ℝ) - (bernstein.z j:ℝ)| * bernstein K j x) ≤ e := by
  have hK : 0 < (K:ℝ) := by positivity
  have hv : (x:ℝ)*(1-(x:ℝ))/(K:ℝ) ≤ e^2 := by
    apply (div_le_iff₀ hK).mpr
    exact le_trans (by nlinarith only [sq_nonneg ((x:ℝ)-1/2)]) hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*e by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin (K+1), (((x:ℝ) - (bernstein.z j:ℝ))^2 * bernstein K j x
        + e^2 * bernstein K j x) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ bernstein_nonneg
      let d := (x:ℝ) - (bernstein.z j:ℝ)
      have h := sq_nonneg (|d| - e)
      nlinarith only [h,sq_abs d]
    _ ≤ 2 * e * e := by
      rw [sum_add_distrib,← Finset.mul_sum,bernstein.probability,bernstein.variance hk]
      linarith only [hv]

theorem interpolate {K : ℕ} (hk : K ≠ 0) {e L : ℝ} (he : 0 < e)
    (hs : 1 ≤ e^2 * (K:ℝ)) (hl : 0 ≤ L) (x : I) (v : ℂ) (u : I → ℂ)
    (hu : ∀ z : I, ‖v - u z‖ ≤ L * |(x:ℝ) - (z:ℝ)|) :
    ‖v - ∑ j : Fin (K+1), (bernstein K j x : ℂ) * u (bernstein.z j)‖ ≤ L*e := by
  have hw : (∑ j : Fin (K+1), (bernstein K j x : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,bernstein.probability,Complex.ofReal_one]
  have hv : v - (∑ j : Fin (K+1), (bernstein K j x : ℂ) * u (bernstein.z j)) =
      ∑ j : Fin (K+1), (bernstein K j x : ℂ) * (v - u (bernstein.z j)) := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hw,one_mul]
  rw [hv]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mean_deviation hk he hs x) hl))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bernstein_nonneg,
    mul_comm (bernstein K j x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu _) bernstein_nonneg

def nodes (H K : ℕ) {q : ℕ} [NeZero q] (i : ZMod q × Fin (K+1)) : Atom :=
  ⟨q,NeZero.pos q,i.1,0,coef H K i.2⟩

theorem total {H : ℕ} (hh : 0 < H) (K q : ℕ) [NeZero q] :
    (∑ i : ZMod q × Fin (K+1), variation H (nodes H K i).amp) ≤ (q:ℝ) * (K+1:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : ZMod q × Fin (K+1), (1+(K:ℝ)) :=
      sum_le_sum fun i _ => coef_variation hh K i.2
    _ = (q:ℝ) * (K+1:ℝ)^2 := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,ZMod.card,Fintype.card_fin]
      push_cast
      ring

theorem wave_zero (n : ℕ) : wave 0 n = 1 := by
  rw [ReciprocalSums.PrimeDistribution.FixedCoefficients.wave,mul_zero,← ReciprocalSums.Analysis.CorrelationEstimates.character_eq_Ex]
  simp [CircleFourier.character_zero]

theorem active (p : Atom) (n : ℕ) (h : (n:ZMod p.q) = p.a) :
    p.eval n = wave p.freq n * p.amp n := by
  unfold Atom.eval finiteIndicator
  split
  · rw [one_mul]
  · rename_i h'
    exact (h' (Finset.mem_singleton.mpr h)).elim

theorem inactive (p : Atom) (n : ℕ) (h : (n:ZMod p.q) ≠ p.a) : p.eval n = 0 := by
  unfold Atom.eval finiteIndicator
  split
  · rename_i h'
    exact (h (Finset.mem_singleton.mp h')).elim
  · rw [zero_mul,zero_mul]

theorem combine (H K : ℕ) {q : ℕ} [NeZero q] (u : ZMod q → I → ℕ → ℂ) (n : ℕ) :
    (∑ i : ZMod q × Fin (K+1), (nodes H K i).eval n * u i.1 (bernstein.z i.2) n) =
      ∑ j : Fin (K+1), (bernstein K j (point H n) : ℂ) * u (n:ZMod q) (bernstein.z j) n := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (n:ZMod q)]
  · refine sum_congr rfl fun j _ => ?_
    rw [active (nodes H K ((n:ZMod q),j)) n rfl]
    simp only [nodes,wave_zero,coef,one_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inactive (nodes H K (a,j)) n (Ne.symm ha),zero_mul]
  · simp

theorem approx {H K q : ℕ} [NeZero q] (hk : K ≠ 0) {e L : ℝ} (he : 0 < e)
    (hs : 1 ≤ e^2 * (K:ℝ)) (hl : 0 ≤ L) (f : ℕ → ℂ) (u : ZMod q → I → ℕ → ℂ)
    (hu : ∀ n ∈ Ioc 0 H, ∀ z : I, ‖f n - u (n:ZMod q) z n‖ ≤ L * |(n:ℝ)/H - (z:ℝ)|) :
    ∀ n ∈ Ioc 0 H, ‖f n - ∑ i : ZMod q × Fin (K+1),
      (nodes H K i).eval n * u i.1 (bernstein.z i.2) n‖ ≤ L * e := by
  intro n hn
  rw [combine H K u n]
  refine interpolate hk he hs hl (point H n) (f n) (fun z => u (n:ZMod q) z n) ?_
  intro z
  simpa only [point,min_eq_left (mem_Ioc.mp hn).2] using hu n hn z

end ReciprocalSums.PrimeDistribution.Bernoulli
end
