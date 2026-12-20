import ReciprocalSums.Quantitative.PrimitivePairs
import ReciprocalSums.Quantitative.ScaleInterpolation

open ReciprocalSums.CrossPrime Filter
namespace ReciprocalSums.Quantitative
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k : ℕ}

private lemma squeeze {u v x : ℚ} {B : ℕ} {H R : ℝ} {z : ℤ}
    (hu : 0 < u) (hx : 0 < x) (hr : R ≤ (v:ℝ) / u)
    (hb : (0:ℝ) < B) (hb' : (B:ℝ) ≤ H) (hH : H ≤ R * B)
    (hz : v * B < (z:ℚ)) (hz' : (z:ℚ) < x * B) :
    u * H < (z:ℝ) ∧ (z:ℝ) < x * H := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hl : (v:ℝ) * B < (z:ℝ) := by exact_mod_cast hz
  have hh : (z:ℝ) < (x:ℝ) * B := by exact_mod_cast hz'
  constructor
  · refine lt_of_le_of_lt ?_ hl
    calc (u:ℝ) * H
      _ ≤ u * (R * B) := mul_le_mul_of_nonneg_left hH hu'.le
      _ = R * u * B := by ring
      _ ≤ v * (B:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hu').mp hr) hb.le
  · exact hh.trans_le (mul_le_mul_of_nonneg_left hb' (by exact_mod_cast hx.le))

/-- Counts on a single polynomial sequence of integral scales imply the
full real-scale theorem. No loss of a logarithm or exceptional scales. -/
theorem lower_of_mass (mass : ∀ F : Frame k, Coordinates F.forms → Admissible F → Mass F)
    {D : Frame k} (hc : Coordinates D.forms) (h : Admissible D) : Lower D := by
  obtain ⟨F,he,hF,hu,hv,hu',hv',back⟩ := inner h hc
  obtain ⟨m,t,δ,hm,ht,hd,hs⟩ := mass F (by rw [he]; exact hc) hF
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs (hurdle D))
  let R := min ((F.u₀:ℝ) / D.u₀) ((F.v₀:ℝ) / D.v₀)
  have hR : 1 < R := by
    exact lt_min ((one_lt_div (by exact_mod_cast h.area.1 : (0:ℝ) < D.u₀)).mpr
      (by exact_mod_cast hu)) ((one_lt_div (by exact_mod_cast h.area.2.2.1 : (0:ℝ) < D.v₀)).mpr
      (by exact_mod_cast hv))
  have hr : 0 < R := zero_lt_one.trans hR
  obtain ⟨H₀,hH₀⟩ := fit hm ht hR N
  refine ⟨δ / R^2, by positivity, H₀, ?_⟩
  intro H hH
  obtain ⟨n,hn,hb,hb',hh⟩ := hH₀ H hH
  let B := (m*n)^t / m
  have hb₀ : (0:ℝ) < B := zero_lt_one.trans hb
  have hh₀ : 1 < H := hb.trans_le hb'
  obtain ⟨s,hraw,hcount⟩ := hN n hn
  refine ⟨s,?_,?_⟩
  · intro z hz
    apply back B (by exact_mod_cast hb₀) z (hraw z hz)
    obtain ⟨_,⟨lx,rx⟩,⟨ly,ry⟩,_⟩ := hraw z hz
    have upper {a b : ℚ} (hab : a < b)
        {z : ℤ} (hz : (z:ℚ) < a * B) : (z:ℚ) < b * B :=
      hz.trans (mul_lt_mul_of_pos_right hab (by exact_mod_cast hb₀))
    have hxs := squeeze h.area.1 (h.area.1.trans h.area.2.1)
      (min_le_left _ _) hb₀ hb' hh lx (upper hu' rx)
    exact ⟨hxs.1,hxs.2,
      squeeze h.area.2.2.1 (h.area.2.2.1.trans h.area.2.2.2)
      (min_le_right _ _) hb₀ hb' hh ly (upper hv' ry)⟩
  · apply (div_le_iff₀ (pow_pos (Real.log_pos hh₀) (k+1))).mpr
    calc
      _ ≤ δ / R^2 * (R * (B:ℝ))^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_lt_one.trans hh₀).le hh 2)
          (by positivity)
      _ = δ * (B:ℝ)^2 := by field_simp
      _ ≤ _ := hcount.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_pos hb).le (Real.log_le_log hb₀ hb') _) (Nat.cast_nonneg _))

end ReciprocalSums.Quantitative
