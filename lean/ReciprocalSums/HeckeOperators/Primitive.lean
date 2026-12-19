import ReciprocalSums.HeckeOperators.Cusp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! A direct uniform derivative bound on an open half-plane gives the
normalised primitive of any periodic cusp expansion. Compare the classical
Eichler construction in OpenAI/math, MixedTate/Modular/Integral.lean; no OAI
object or modularity theorem is imported. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp
open UpperHalfPlane Filter Function.Periodic
open scoped Classical Topology Manifold Real MatrixGroups ModularForm
set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "τ" => (2 * (Real.pi:ℂ) * Complex.I)

structure Chart (w : ℝ) (f : ℍ → ℂ) : Prop where
  pos : 0 < w
  holo : MDiff f
  per : Function.Periodic (f ∘ ofComplex) (w:ℂ)
  vanish : IsZeroAtImInfty f

def b (w : ℝ) (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  w * ((qExpansion w f).coeff n / n)

def primitive (w : ℝ) (f : ℍ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, b w f n * qParam w z ^ n

variable {w : ℝ} {f : ℍ → ℂ}

theorem Chart.zero (h : Chart w f) : (qExpansion w f).coeff 0 = 0 := by
  simp [qExpansion_coeff,h.vanish.cuspFunction_apply_zero h.pos]

theorem Chart.sum (h : Chart w f) (z : ℍ) :
    HasSum (fun n => (qExpansion w f).coeff n * qParam w z ^ n) (f z) :=
  hasSum_qExpansion h.pos h.per h.holo h.vanish.isBoundedAtImInfty z

theorem Chart.primitive_sum (h : Chart w f) (z : ℍ) :
    HasSum (fun n => b w f n * qParam w z ^ n) (primitive w f z) := by
  have hs := ((h.sum z).summable.mul_left (w:ℂ)).norm
  refine (hs.of_norm_bounded (fun n => ?_)).hasSum
  rw [b,mul_assoc,div_mul_eq_mul_div,←mul_div_assoc,norm_div,Complex.norm_natCast]
  cases n with
  | zero => simp; positivity
  | succ n => exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)

theorem Chart.tendsto (h : Chart w f) :
    Tendsto (fun z : ℍ => primitive w f z) atImInfty (𝓝 0) := by
  have hz : b w f 0 = 0 := by simp [b]
  rw [←hz]
  apply tendsto_atImInfty_of_hasSum_qExpansion (c:=b w f) h.pos
  intro z
  exact h.primitive_sum z

theorem Chart.one_term (h : Chart w f) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun x : ℂ => b w f n * qParam w x ^ n)
      (τ * ((qExpansion w f).coeff n * qParam w z ^ n)) z := by
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, h.zero, mul_zero, mul_one]
    exact hasDerivAt_const _ _
  have hne : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [qParam, ← Complex.exp_nat_mul]
  have he := (((((hasDerivAt_id' z).const_mul τ).div_const (w:ℂ)).const_mul (n:ℂ)).cexp).const_mul (b w f n)
  convert he using 1
  unfold b
  field_simp

theorem Chart.derivative (h : Chart w f) (z : ℍ) :
    HasDerivAt (primitive w f) (τ * f z) z := by
  let z₀ : ℍ := ⟨(z:ℂ)/2,by simpa using half_pos z.im_pos⟩
  let U : Set ℂ := {v | (z₀:ℂ).im < v.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.imCLM.isLinear (z₀:ℂ).im).isPreconnected
  have hz : (z:ℂ) ∈ U := by
    change (((z:ℂ)/2).im) < (z:ℂ).im
    simpa using half_lt_self z.im_pos
  let g := fun (n : ℕ) (x : ℂ) => b w f n * qParam w x ^ n
  let d := fun (n : ℕ) (x : ℂ) => τ * ((qExpansion w f).coeff n * qParam w x ^ n)
  have hn (n : ℕ) (v : ℂ) (hv : v ∈ U) : ‖d n v‖ ≤ ‖d n z₀‖ := by
    dsimp only [d]
    simp only [norm_mul,norm_pow,norm_qParam]
    have hv' : (z₀:ℂ).im < v.im := hv
    have hw : 0 < w := h.pos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hv'.le
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) Real.pi_pos.le)) hw.le)) n)
      (norm_nonneg _)) (by positivity)
  have hu : Summable (fun n => ‖d n z₀‖) := ((h.sum z₀).mul_left τ).summable.norm
  have hd : HasDerivAt (primitive w f) (∑' n, d n z) z :=
    hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=d) hu ho hc
      (fun n v _ => h.one_term n v) hn hz (h.primitive_sum z).summable hz
  rwa [show (∑' n, d n z) = τ * f z from ((h.sum z).mul_left τ).tsum_eq] at hd


end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp
end
