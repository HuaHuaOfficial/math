import ReciprocalSums.AnalyticNumberTheory.Bounds
import ReciprocalSums.AnalyticNumberTheory.Mean
import ReciprocalSums.AnalyticNumberTheory.Gap
import ReciprocalSums.AnalyticNumberTheory.Periodic

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature G5.RootBonferroni
open scoped Classical
noncomputable section
namespace ReciprocalSums.FourierEstimates

theorem raw_at (Q n : ℕ) :
    rawCramer Q n = ReciprocalSums.MeanEstimates.weight Q * avoidance (hitCount Q.primesLE (fun p => p ∣ n)) := by
  rw [raw_eq, avoidance]
  unfold model cramer ReciprocalSums.MeanEstimates.weight
  split_ifs with h
  · rw [hitCount_eq_zero_iff] at h
    rw [mul_one]
    apply prod_congr rfl
    intro p hp
    exact ite_eq_right fun hd => h p hp (by exact_mod_cast hd)
  · rw [mul_zero]
    rw [hitCount_eq_zero_iff] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    exact prod_eq_zero hp (ite_eq_left (by exact_mod_cast hd))

theorem raw_nonunit {q Q n : ℕ} (hq : 0 < q) (h : q ≤ Q)
    (hn : ¬ IsUnit (n : ZMod q)) : rawCramer Q n = 0 := by
  by_contra hne
  apply hn
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  exact hne (prod_eq_zero (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq hpq).trans h,hp⟩)
    (ite_eq_left (by exact_mod_cast hpn)))

def modelError (N Q : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ Ioc 0 N, χ (n : ZMod q) * (rawCramer Q n : ℂ)) -
    if χ = 1 then (N : ℂ) else 0

theorem nonprincipal (N Q m : ℕ) {q : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖modelError N Q χ‖ ≤ truncPrice N Q q m := by
  let : NeZero q := ⟨hq.ne'⟩
  let a (n : ℕ) := avoidance (hitCount Q.primesLE (fun p => p ∣ n))
  let b (n : ℕ) := subsetTruncation Q.primesLE (fun p => p ∣ n) (2*m)
  let L (v : ℕ → ℝ) := ∑ n ∈ Ioc 0 N, χ (n : ZMod q) * (v n : ℂ)
  have he : modelError N Q χ = (ReciprocalSums.MeanEstimates.weight Q : ℂ) * L a := by
    rw [modelError, ite_eq_right hχ, sub_zero]
    unfold L
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [raw_at, Complex.ofReal_mul]
    unfold a
    ring
  have hgap : ‖L a - L b‖ ≤ (N:ℝ)*((Q:ℝ)^2/(2:ℝ)^(2*m+1)) := by
    unfold L
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (ReciprocalSums.ZeroFreeGap.gap N Q m hQ))
    intro n _
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)
  rw [he,norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
  apply mul_le_mul (ReciprocalSums.MeanEstimates.weight_bounds hQ).2 _ (norm_nonneg _) (Nat.cast_nonneg Q)
  refine (norm_le_norm_sub_add (L a) (L b)).trans ?_
  rw [add_comm]
  exact add_le_add (ReciprocalSums.PeriodicEstimates.trunc_bound hχ N Q m) hgap

theorem principal (N Q m : ℕ) {q : ℕ} (hq : 0 < q) (h : q ≤ Q) :
    ‖modelError N Q (1 : DirichletCharacter ℂ q)‖ ≤ truncPrice N Q q m := by
  have he : modelError N Q (1 : DirichletCharacter ℂ q) =
      ((∑ n ∈ Ioc 0 N, rawCramer Q n) - (N:ℝ) : ℝ) := by
    rw [modelError, ite_eq_left rfl, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast]
    congr 1
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu,one_mul]
    · rw [raw_nonunit hq h hu,Complex.ofReal_zero,mul_zero]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  apply (ReciprocalSums.MeanEstimates.main N Q m (hq.trans_le h)).trans
  unfold truncPrice
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
  exact add_le_add_left (le_mul_of_one_le_right (by unfold truncCost; positivity)
    (by exact_mod_cast hq : (1:ℝ) ≤ q)) _

theorem model_wide {H N Q q : ℕ}
    (hH : 1 ≤ H) (hu : budget 0 1 ≤ u H) (hN : N ≤ 2*H)
    (hQ : 0 < Q) (hz : Q ≤ z H) (hq : 0 < q) (hl : q ≤ maxLevel H)
    (χ : DirichletCharacter ℂ q) (h : χ = 1 → q ≤ Q) :
    ‖modelError N Q χ‖ ≤ allowance H := by
  apply le_trans _ (price_bound hH hu hN hz hl)
  by_cases hχ : χ = 1
  · rw [hχ]
    exact principal _ _ _ hq (h hχ)
  · exact nonprincipal _ _ _ hq hQ hχ

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
