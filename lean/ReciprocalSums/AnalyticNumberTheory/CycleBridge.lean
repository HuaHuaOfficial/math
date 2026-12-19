import Conjectures.Erdos.ProgressionsPort.G0000
import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation

/-! Exact comparison of G5's real interval norm with the cyclic norm in
ProgressionsPort. No assumption on the size of f or the inverse theorem. -/
noncomputable section
open Finset ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Cube ReciprocalSums.MeanValues.Lattice ReciprocalSums.Diophantine.PrimeProfile
open OAI.Erdos3
open scoped Classical BigOperators
namespace ReciprocalSums.CyclicTransfer
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem cyclic_moment {G : Type*} [AddCommGroup G] [Fintype G]
    (r : ℕ) (f : G → ℂ) :
    (gowersMoment (r+1) f).re = ReciprocalSums.MeanValues.gowers r f := by
  induction r generalizing f with
  | zero =>
    rw [gowersMoment_one, gowers]
    change ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  | succ r ih =>
    rw [gowersMoment, OAI.Erdos3.expect_re, ReciprocalSums.MeanValues.gowers_succ]
    exact expect_congr rfl (fun h _ => ih (multiplicativeDerivative f h))

def liftSignal (P H : ℕ) (f : ℤ → ℝ) : ZMod P → ℂ :=
  onCycle P (dilate 1 (realWeight (ReciprocalSums.MeanValues.Cube.restrict H f)))

theorem power_transfer (r H P : ℕ) [NeZero P] (hH : 1 ≤ H) (hP : 6*H < P)
    (f : ℤ → ℝ) :
    gowersNorm (r+1) (liftSignal P H f) ^ (2^(r+1):ℕ) =
    ((valid (r+1) H).card : ℝ) / (P:ℝ)^(r+2) *
      intervalU r H f ^ (2^(r+1):ℕ) := by
  have hc : 0 < ((valid (r+1) H).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (valid_nonempty _ hH))
  rw [gowersNorm_pow, cyclic_moment, liftSignal,
      (restrict_confined (le_refl H) f).cycle_moment (by decide : 0 < 1)
        (by simpa only [Nat.mul_one] using hP),
      moment_valid (le_refl H) r f, intervalU_pow, ReciprocalSums.Diophantine.PrimeProfile.cubeAverage]
  field_simp

theorem unit_lift (H P : ℕ) (f : ℤ → ℝ)
    (hf : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |f x| ≤ 1) :
    ∀ x, ‖liftSignal P H f x‖ ≤ 1 := by
  intro x
  simp only [liftSignal,onCycle,dilate,Int.natCast_one,one_dvd,ite_true,Int.ediv_one,
    realWeight,Complex.norm_real,Real.norm_eq_abs,ReciprocalSums.MeanValues.Cube.restrict]
  split
  · exact hf _ (by tauto) (by tauto)
  · norm_num

end ReciprocalSums.CyclicTransfer
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
