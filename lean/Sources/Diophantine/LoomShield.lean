import Mathlib

/-! A single holomorphic barrier on the entire closed disk.  The reciprocal
    of B is used so that the radius limit at 1 is nonsingular. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace DotsShield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def cayley (ζ z : ℂ) : ℂ := (ζ + z) / (ζ - z)
def skew (r : ℝ) : ℝ := (1-r^2)/(2*(1+r^2))
def shield (ζ : ℂ) (a b r : ℝ) (z : ℂ) : ℂ :=
  (↑(a/2) : ℂ) * cayley ζ z +
    ↑(skew r) * ((↑(a/2) : ℂ)*(cayley ζ z*cayley ζ z-1) - ↑b*cayley ζ z)

theorem shell {ζ z : ℂ} {r : ℝ} (hu : ‖ζ‖ = 1) (hr : r < 1) (hz : ‖z‖ = r) :
    skew r * (1 + (cayley ζ z).re ^ 2 + (cayley ζ z).im ^ 2) = (cayley ζ z).re := by
  have hn : ζ - z ≠ 0 := sub_ne_zero.mpr (fun e => hr.ne (hz.symm.trans ((congrArg norm e).symm.trans hu)))
  let w := cayley ζ z
  have hw : (w - 1)*ζ = (w + 1)*z := by
    dsimp only [w,cayley]
    field_simp
    <;> ring
  have he := congrArg norm hw
  rw [norm_mul, norm_mul, hu, hz, mul_one] at he
  have hs := congrArg (fun x : ℝ => x ^ 2) he
  simp only [mul_pow,Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at hs
  change skew r * (1 + w.re^2 + w.im^2) = w.re
  unfold skew
  have ht : 0 < 2 * (1 + r^2) := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff ht.ne']
  linarith only [hs]

theorem boundary {ζ z : ℂ} {a b r : ℝ} (hu : ‖ζ‖ = 1) (hr : r < 1) (hz : ‖z‖ = r) :
    (shield ζ a b r z).re ≤ max 0 (a*(cayley ζ z).re - b) := by
  have h := shell hu hr hz
  let w := cayley ζ z
  have h0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hx : 0 < skew r := div_pos (by nlinarith) (by positivity)
  have hp : 0 < w.re := by
    rw [show w.re = _ from h.symm]
    exact mul_pos hx (by positivity)
  have hq : skew r * w.re ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have hh : skew r * (1+w.re^2+w.im^2) = w.re := h
    nlinarith only [hh, hx, mul_nonneg hx.le (sq_nonneg w.im)]
  have eq : (shield ζ a b r z).re = (skew r * w.re) * (a*w.re-b) := by
    unfold shield
    simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.one_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change a/2 * w.re + skew r * (a/2 * (w.re*w.re-w.im*w.im-1)-b*w.re) = _
    have hh : skew r * (1+w.re^2+w.im^2) = w.re := h
    linarith only [congrArg (fun y : ℝ => a*y) hh]
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (mul_pos hx hp).le).trans
    (mul_le_of_le_one_left (le_max_left 0 _) hq)

theorem disk {ζ : ℂ} {a b r : ℝ} (hu : ‖ζ‖ = 1) (hr : r < 1) :
    AnalyticOnNhd ℂ (shield ζ a b r) (closedBall 0 r) := by
  intro z hz
  have hne : ζ - z ≠ 0 := sub_ne_zero.mpr fun h =>
    (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hr).ne ((congrArg norm h).symm.trans hu)
  unfold shield cayley
  fun_prop (disch := exact hne)

theorem center {ζ : ℂ} (a b r : ℝ) (hu : ‖ζ‖ = 1) :
    (shield ζ a b r 0).re = a / 2 - skew r * b := by
  have hne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  simp [shield,cayley,hne,Complex.mul_re]
  <;> ring

theorem radius {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a/4 < a/2 - skew r * b + Real.log r := by
  have hc : ContinuousAt (fun r : ℝ => a/2 - skew r * b + Real.log r) 1 := by
    unfold skew
    fun_prop (disch := norm_num)
  have h : ∀ᶠ r : ℝ in 𝓝[<] 1, a/4 < a/2 - skew r * b + Real.log r := by
    exact (hc.continuousWithinAt (s := Set.Iio (1:ℝ))).eventually
      (lt_mem_nhds (show a/4 < a/2 - skew 1 * b + Real.log 1 by
        norm_num [skew]; linarith))
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, ⟨hr,hr'⟩,hgap⟩ := (hpos.and h).exists
  exact ⟨r, hr, hr', hgap⟩

#print axioms boundary
#print axioms disk
#print axioms radius
end DotsShield
end