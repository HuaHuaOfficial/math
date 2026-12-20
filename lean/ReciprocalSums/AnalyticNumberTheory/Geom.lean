import ReciprocalSums.AnalyticNumberTheory.Frequency
import ReciprocalSums.AnalyticNumberTheory.Minor
import ReciprocalSums.AnalyticNumberTheory.Arcs

set_option autoImplicit false
noncomputable section
open Finset Conjectures.Goldbach.AnalyticLargeSieve_aux OAI.Problem337.RealPhase
namespace ReciprocalSums.FourierEstimates

/-- Dirichlet approximation including 0 and 1, with reduced nonnegative numerator.
The conversion from ℚ follows the private minor_approximant in Minor.lean. -/
theorem approx {D : ℕ} (hD : 0 < D) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ 2*D ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D)) := by
  let B := 2*D
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  refine ⟨s.den, s.num.natAbs, s.pos, hd, hle, s.reduced, hs.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hdpos.le
  simp [B]

theorem multiples {H d : ℕ} (hd : 0 < d) (t : ℝ) :
    ‖∑ n ∈ Ioc 0 H, if d ∣ n then Ex ((n:ℝ)*t) else 0‖ ≤ envelope (H / d) (t*d) := by
  apply le_trans _ (norm_sum_shift_phase_le_envelope (t*d) 0 1 (H / d))
  apply le_of_eq
  congr 1
  rw [← sum_filter]
  symm
  apply sum_bij (fun n _ => d * (n + 1))
  · intro n hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (mem_range.mp hn)
  · intro a _ b _ h
    exact Nat.succ.inj (mul_left_cancel₀ hd.ne' h)
  · intro n hn
    obtain ⟨hi,m,rfl⟩ := mem_filter.mp hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hi
    cases m with
    | zero => simp at hp
    | succ k =>
      refine ⟨k, mem_range.mpr ?_, rfl⟩
      exact (Nat.le_div_iff_mul_le hd).mpr ((mul_comm _ _).le.trans hu)
  · intro n _
    unfold phase Ex
    congr 1
    push_cast
    ring

section
variable {H D q a d : ℕ} {t : ℝ}

theorem delta_le (hd : 0 < d) (hdD : d ≤ D) (hq : 0 < q)
    (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D))) :
    (q:ℝ) * |t - (a:ℝ)/q| * d ≤ 1/2 := by
  have hD : 0 < D := hd.trans_le hdD
  have hh := (le_div_iff₀ (by positivity)).mp ha
  have hi := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdD : (d:ℝ) ≤ D)
    (show 0 ≤ (q:ℝ)*|t - (a:ℝ)/q| by positivity)
  linarith only [hh,hi]

theorem separate (hd : 0 < d) (hdD : d ≤ D) (hq : 0 < q)
    (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D))) (k : ℤ)
    (hk : (a:ℤ) * d - k * q ≠ 0) :
    1/2 ≤ (q:ℝ) * |t*d - k| := by
  have hqR : (0:ℝ) < q := by positivity
  have hid : (a:ℝ)*d - (k:ℝ)*q = (q:ℝ)*(t*d-k) - (q:ℝ)*(t-(a:ℝ)/q)*d := by
    field_simp
    ring
  have hi : (1:ℝ) ≤ |(a:ℝ)*d - (k:ℝ)*q| := by exact_mod_cast Int.one_le_abs hk
  rw [hid] at hi
  have hle := hi.trans (abs_sub _ _)
  simp only [abs_mul, abs_of_pos hqR, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at hle
  linarith only [hle, delta_le hd hdD hq ha]

theorem geom_dvd (hd : 0 < d) (hdD : d ≤ D) (hq : 0 < q) (hc : Nat.Coprime a q)
    (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D))) :
    ‖∑ n ∈ Ioc 0 H, if d ∣ n then Ex ((n:ℝ)*t) else 0‖ ≤
      if q ∣ d then (H:ℝ)/d else (q:ℝ) := by
  apply (multiples hd t).trans
  split_ifs with h
  · have hh : ((H / d : ℕ):ℝ) ≤ (H:ℝ)/d := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self H d
    unfold envelope
    split_ifs
    · exact hh
    · exact (min_le_left _ _).trans hh
  · let k := round (t*d)
    have hk : (a:ℤ)*d - k*q ≠ 0 := by
      intro e
      have hn : ¬ (q:ℤ) ∣ d := by exact_mod_cast h
      apply hn
      apply hc.isCoprime.symm.dvd_of_dvd_mul_left
      refine ⟨k,?_⟩
      linear_combination e
    have hδ : 1/2 ≤ (q:ℝ)*integerDistance (t*d) := separate hd hdD hq ha k hk
    have hp : 0 < integerDistance (t*d) := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) q) hn]
    rw [envelope, ite_eq_right hp.ne']
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [hδ]

/-- The same inequality also holds when q does not divide d. -/
theorem geom_delta (hd : 0 < d) (hdD : d ≤ D) (hq : 0 < q)
    (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D))) (hne : t ≠ (a:ℝ)/q) :
    ‖∑ n ∈ Ioc 0 H, if d ∣ n then Ex ((n:ℝ)*t) else 0‖ ≤
      1/((d:ℝ)*|t - (a:ℝ)/q|) := by
  let k := round (t*d)
  have hδ : (d:ℝ)*|t - (a:ℝ)/q| ≤ integerDistance (t*d) := by
    by_cases hk : (a:ℤ)*d - k*q = 0
    · have he : (a:ℝ)*d - (k:ℝ)*q = 0 := by exact_mod_cast hk
      have hr : (d:ℝ)*(t-(a:ℝ)/q) = t*d-k := by
        field_simp
        linear_combination -he
      apply le_of_eq
      calc
        _ = |(d:ℝ)*(t-(a:ℝ)/q)| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
        _ = integerDistance (t*d) := by rw [hr]; rfl
    · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : 0 < (q:ℝ))
      apply le_trans _ (separate hd hdD hq ha k hk)
      rw [mul_comm (d:ℝ), ← mul_assoc]
      exact delta_le hd hdD hq ha
  have hpos := mul_pos (Nat.cast_pos.mpr hd) (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hp := hpos.trans_le hδ
  refine (multiples hd t).trans ?_
  rw [envelope,ite_eq_right hp.ne']
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le hpos (by linarith))

theorem geom_beta (hd : 0 < d) (hdD : d ≤ D) (hq : 0 < q) (_hc : Nat.Coprime a q)
    (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D))) (_hqt : q ∣ d) (hne : t ≠ (a:ℝ)/q) :
    ‖∑ n ∈ Ioc 0 H, if d ∣ n then Ex ((n:ℝ)*t) else 0‖ ≤
      1/((d:ℝ)*|t - (a:ℝ)/q|) :=
  geom_delta hd hdD hq ha hne

end

theorem geo_minor {H D q a P k : ℕ} {t : ℝ}
    (hH : 0 < H) (hP : 0 < P) (hk : 0 < k) (hkD : q*k ≤ D) (hq : 0 < q)
    (hc : Nat.Coprime a q) (ha : |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*(2*D)))
    (haq : a ≤ q) (hm : t ∉ plainArcs P H) :
    ‖∑ n ∈ Ioc 0 H, if q*k ∣ n then Ex ((n:ℝ)*t) else 0‖ ≤ ((H:ℝ)/P) * (1/(k:ℝ)) := by
  by_cases h : q ≤ P
  · have hb : (P:ℝ)/((q:ℝ)*H) < |t - (a:ℝ)/q| :=
      lt_of_not_ge (fun hbad => hm ⟨q,a,hq,h,haq,hc,hbad⟩)
    have hpos : 0 < |t - (a:ℝ)/q| := lt_trans (by positivity) hb
    refine (geom_delta (Nat.mul_pos hq hk) hkD hq ha (sub_ne_zero.mp (abs_pos.mp hpos))).trans ?_
    rw [Nat.cast_mul]
    apply le_trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hb.le (by positivity)))
    apply le_of_eq
    field_simp
  · have hs := geom_dvd (H:=H) (Nat.mul_pos hq hk) hkD hq hc ha
    rw [ite_eq_left (dvd_mul_right q k),Nat.cast_mul] at hs
    refine hs.trans ?_
    calc
      _ ≤ (H:ℝ)/((P:ℝ)*k) := by
        have hl : (P:ℝ) ≤ q := Nat.cast_le.mpr (le_of_not_ge h)
        gcongr
      _ = _ := by field_simp

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
