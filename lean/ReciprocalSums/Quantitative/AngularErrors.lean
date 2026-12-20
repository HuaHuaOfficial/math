import ReciprocalSums.SimultaneousPrimes.CrossAngular
import ReciprocalSums.Quantitative.PrimeMainTerm
import ReciprocalSums.NumberFields.Gate

/-! Arbitrary arity error ledger.  The available Euler-product modulus
has degree (sieveExponent κ), with its own cost in the angular estimate. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.Quantitative.Sieve ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.PrimesInNumberFields (RP phiE primitive GenPair scale budget smallCut)
open ReciprocalSums.CrossSector
open G5.RootSubsetMoment ReciprocalSums.Transference ReciprocalSums.Count
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}
variable {X B H Z P A q : ℕ} {W : ℝ}
variable {σ τ : E →+* ℂ} {T : Set RP}

variable (κ : ℕ)
theorem angular_cost_bound {x y L V : ℝ} (j : ℕ) (hV : 0 < V) (_hx : 0 ≤ x)
    (hy : 0 ≤ y) (hL : 0 < L) (ha : y ≤ L ^ j) (hb : 18/V ≤ L) :
    y^3 * (x^2 / L^(j*3+(2*κ+1))) * (L^2)^κ ≤ V*x^2/18 := by
  have hh : 18 ≤ L*V := (div_le_iff₀ hV).mp hb
  calc
    _ ≤ (L^j)^3 * (x^2 / L^(j*3+(2*κ+1))) * (L^2)^κ := by gcongr
    _ = x^2/L := by rw [pow_add,pow_mul,pow_succ L (2*κ), pow_mul L 2 κ]; field_simp
    _ ≤ V*x^2/18 := by
      rw [div_le_div_iff₀ hL (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]

def angularLogWidth (P : ℕ) := (budget P+2)*(sieveExponent κ)

theorem angular_error_scale {V : ℝ} (P : ℕ) (hV : 0 < V) : ∀ᶠ X : ℕ in atTop,
    let w := (smallCut P X:ℝ)
    2 ≤ w ∧ w^2 < X ∧ 0 < scale X ∧
    normalizer (smallCut P X).primesLE ≤ scale X ∧
    (⌊w^(sieveExponent κ)⌋₊:ℝ) ≤ (Real.log X)^(angularLogWidth κ P) ∧
    (⌊w^(sieveExponent κ)⌋₊:ℝ)^3 * ((X:ℝ)^2 / Real.log X ^ (angularLogWidth κ P*3+(2*κ+1))) *
      scale X ^ κ ≤ V*(X:ℝ)^2/18 := by
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2,
    ReciprocalSums.MeanValues.Lattice.log_eventually (18/V),ReciprocalSums.Diophantine.PrimeProfile.small_normalizer (budget P+2),
    ReciprocalSums.MeanValues.Lattice.log_power_small 2 ((budget P+2)*2)] with X h2 hv hn hpow
  have hL : 0 < Real.log X := by linarith
  let U := budget P+2
  have hL' : 2 ≤ (Real.log X)^U := h2.trans (le_self_pow₀ (by linarith : 1 ≤ Real.log X)
      (show U ≠ 0 by unfold U; omega))
  have hu : (smallCut P X:ℝ) ≤ (Real.log X)^U := Nat.floor_le (show 0 ≤ (Real.log X)^U by linarith)
  have hw : (⌊(smallCut P X:ℝ)^(sieveExponent κ)⌋₊:ℝ) ≤ (Real.log X)^(angularLogWidth κ P) := by
    rw [angularLogWidth,pow_mul]
    exact (Nat.floor_le (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) hu _)
  refine ⟨?_,?_,show 0<(Real.log X)^2 by positivity,?_,hw,
    angular_cost_bound κ _ hV (by positivity) (by positivity) hL hw hv⟩
  · exact_mod_cast (show 2 ≤ smallCut P X from Nat.le_floor (by simpa using hL'))
  · rw [pow_mul] at hpow
    exact (pow_le_pow_left₀ (by positivity) hu 2).trans_lt
      ((show ((Real.log X)^U)^2 < 2*((Real.log X)^U)^2 by
        have : 0 < ((Real.log X)^U)^2 := by positivity
        linarith).trans_le hpow)
  · exact hn.trans (by unfold scale; nlinarith)

def angularLoss (P X : ℕ) : ℝ := (X:ℝ)^2 / Real.log X ^ (angularLogWidth κ P*3+(2*κ+1))

def AngularBudget (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) (T : Set RP)
    (m : ℕ) (W : ℝ) : Prop :=
  ∀ P : ℕ, ∀ᶠ X : ℕ in atTop,
    ∃ U : Finset (GenPair E), (∀ z, z∈U ↔ z ∈ whole σ τ c T X) ∧
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Real.log X ^ (angularLogWidth κ P) →
        ∀ ζ : 𝓞 E, primitive c (m*d) ζ →
          |(∑ z ∈ U with z.2 - ζ ∈ gen (↑(m*d):𝓞 E)*c, logNorm z) -
            W*(X:ℝ)^2/(phiE E (m*d):ℝ)| ≤ angularLoss κ P X

theorem angular_budget {c : Ideal (𝓞 E)} (hE : Module.finrank ℚ E = 2)
    (h : Estimate σ τ c T) (m : ℕ) (hm : 0 < m) :
    ∃ W : ℝ, 0 < W ∧ AngularBudget κ σ τ c T m W := by
  obtain ⟨W,hW,h⟩ := h
  refine ⟨W,hW,?_⟩
  intro P
  let j := angularLogWidth κ P
  let n := j*3+(2*κ+1)
  obtain ⟨C₁,_,hc⟩ := h ((j+1)*2) (n+1)
  filter_upwards [hc,ReciprocalSums.MeanValues.Lattice.log_eventually C₁,
    ReciprocalSums.MeanValues.Lattice.log_eventually m,ReciprocalSums.MeanValues.Lattice.log_eventually 1] with X hv hC hM hL
  obtain ⟨U,hU,he⟩ := hv
  refine ⟨U,hU,?_⟩
  intro d hd hs ζ hζ
  have hb := he (m*d) (Nat.mul_pos hm hd)
    (ReciprocalSums.PrimesInNumberFields.norm_mod_bound hE hL hM hs) ζ hζ
  refine hb.trans ?_
  have hl' : 0 < Real.log X := by linarith
  change C₁*(X:ℝ)^2 / Real.log X^(n+1) ≤ (X:ℝ)^2 / Real.log X^n
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (X:ℝ)) (pow_nonneg hl'.le n)) using 1 <;> ring

end ReciprocalSums.CrossKai
