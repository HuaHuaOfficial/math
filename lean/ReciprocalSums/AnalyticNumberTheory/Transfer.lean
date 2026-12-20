import ReciprocalSums.AnalyticNumberTheory.InputReady
import ReciprocalSums.AnalyticNumberTheory.Targets
noncomputable section
open Finset Filter ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Literature ReciprocalSums.FourierEstimates
open ReciprocalSums.PrimeSums.Analytic (scale)
open ReciprocalSums.MeanValues.Lattice OAI.Erdos3
open scoped Classical BigOperators
namespace ReciprocalSums.CyclicTransfer
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem pull (H P : ℕ) [NeZero P] (hP : 6*H < P) (f : ℤ → ℝ) (g : ZMod P → ℂ) :
    (𝔼 x, liftSignal P H f x * star (g x)) =
      (∑ n ∈ Icc 1 (H:ℤ), (f n : ℂ) * star (g n)) / (P:ℂ) := by
  let F := realWeight (ReciprocalSums.MeanValues.Cube.restrict H f)
  let S := fun n : ℤ => F n * star (g n)
  have hF : confined H F := restrict_confined (le_refl H) f
  have hS : confined H S := by
    intro n hn
    exact hF n (fun h => hn (by simp [S, h]))
  have he : (fun x => liftSignal P H f x * star (g x)) = onCycle P (dilate 1 S) := by
    funext x
    simp only [liftSignal,onCycle,dilate,Int.natCast_one,one_dvd,ite_true,Int.ediv_one,
      S,F,ZMod.coe_valMinAbs]
  rw [he,Fintype.expect_eq_sum_div_card,ZMod.card,hS.cycle_sum (by decide : 0 < 1)
    (by simpa only [Nat.mul_one] using hP)]
  have sub : Icc (1:ℤ) (H:ℤ) ⊆ ReciprocalSums.MeanValues.short H := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,h2⟩
  congr 1
  calc
    _ = ∑ n ∈ Icc (1:ℤ) (H:ℤ), S n := by
      symm
      refine sum_subset sub (fun n _ hn => ?_)
      simp [S,F,realWeight,ReciprocalSums.MeanValues.Cube.restrict,mt mem_Icc.mpr hn]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [S,F,realWeight,ReciprocalSums.MeanValues.Cube.restrict,mem_Icc.mp hn]

abbrev Family := (N : ℕ) → [NeZero N] → ℝ → Set (ZMod N → ℂ)

/-- The exact shape of G0106:93, specialized later to one degree. -/
def Inverse (s C : ℕ) (tests : Family) : Prop :=
  ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → ∀ f : ZMod N → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 1) f →
    ∃ g ∈ tests N ((p + C) ^ C),
      Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x, f x * star (g x)‖

def bill (r A C Y : ℕ) := (price r A (scale Y) + (C:ℝ)) ^ C

/-- This is the remaining estimate for the original prime difference. -/
def Cancellation (r C : ℕ) (tests : Family) : Prop :=
  ∀ A : ℕ, ∀ᶠ Y : ℕ in atTop, ∀ g ∈ tests (6*scale Y+1) (bill r A C Y),
    ‖(∑ n ∈ Icc 1 (scale Y:ℤ), ((symmetricPrime - rawCramer (cutoff Y)) n : ℂ) *
      star (g n))‖ < (((6*scale Y+1:ℕ):ℝ) * (Real.log (scale Y))^9) *
        Real.exp (-bill r A C Y)

theorem savings {r C : ℕ} {tests : Family} (hi : Inverse r C tests)
    (ho : Cancellation r C tests) (A : ℕ) :
    ∀ᶠ Y : ℕ in atTop, intervalU r (scale Y) (symmetricPrime - rawCramer (cutoff Y))
      ^ (2^(r+1):ℕ) ≤ 1 / (Real.log (scale Y))^A := by
  filter_upwards [input_ready r A, ho A, scale_top.eventually (log_eventually 2),
    scale_top.eventually (eventually_ge_atTop 2)] with Y hn hcan hl hH
  by_contra! h
  obtain ⟨hp,hf,hg⟩ := hn h.le
  obtain ⟨g,hmem,hlow⟩ := hi hp _ hf hg
  have hu := hcan g hmem
  apply (not_lt_of_ge hlow)
  unfold F
  rw [pull _ _ (by omega)]
  simp only [scaled,Complex.ofReal_div,div_mul_eq_mul_div,←sum_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  have hl0 : 0 < Real.log (scale Y) := by linarith
  rw [abs_of_pos (pow_pos hl0 _), div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact hu.trans_eq (by unfold bill;ring)

theorem at_order {r C : ℕ} {tests : Family} (hi : Inverse r C tests)
    (ho : Cancellation r C tests) : ReciprocalSums.FourierEstimates.AtOrder (r+1) := by
  intro A hA
  refine ⟨1,one_pos,?_⟩
  filter_upwards [savings hi ho (2*⌈A⌉₊), scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (log_eventually 4), eventually_ge_atTop 1,log_eventually 1]
    with Y hf hp hl hy hly
  have h0 : 0 < Real.log Y := by linarith
  rw [Nat.add_sub_cancel, Real.rpow_neg h0.le, ←div_eq_mul_inv]
  refine hf.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  calc
    (Real.log Y)^A ≤ (Real.log Y)^(⌈A⌉₊:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hly (Nat.le_ceil A)
    _ = (Real.log Y)^⌈A⌉₊ := Real.rpow_natCast _ _
    _ ≤ ((Real.log (scale Y))^2)^⌈A⌉₊ :=
      pow_le_pow_left₀ h0.le (scale_log hp hl hy) _
    _ = _ := (pow_mul _ _ _).symm

end ReciprocalSums.CyclicTransfer
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
