import ReciprocalSums.NumberFields.Inputs
import ReciprocalSums.PrimeValues.PrimeUniform

/-!
Green–Sawhney, arXiv:2410.04189v3, Proposition 4.4, using (1.6), (1.7)
and (4.10)–(4.12).  GS44 is an EXPLICIT THEOREM PARAMETER, not an axiom.
All cutoffs, restrictions and normalizations below use the literal integer scale.
-/
noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.CubeDensity
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.Literature

def symmetricPrime (n : ℤ) : ℝ :=
  if n.natAbs.Prime then Real.log (n.natAbs:ℝ) else 0

def rawCramer (Q : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ Q.primesLE, if (p:ℤ) ∣ n then 0 else (1 - 1/(p:ℝ))⁻¹

def cutoff (Y : ℕ) :=
  ⌊Real.exp ((Real.log (Real.sqrt (Y:ℝ)))^(1/10:ℝ))⌋₊

/-- intervalU r H is U^(r+1)[H], including truncation to [1,H] and division
by the norm of its indicator. On real data conjugation is trivial. -/
def GS44 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    intervalU (k-1) ⌊Real.sqrt (Y:ℝ)⌋₊
      (symmetricPrime - rawCramer (cutoff Y)) ^ (2^k:ℕ) ≤ C * (Real.log Y)^(-A)

theorem raw_eq (Q : ℕ) : rawCramer Q = ReciprocalSums.CramerModel.model Q := by
  funext n
  unfold rawCramer ReciprocalSums.CramerModel.model ReciprocalSums.CramerModel.cramer
  refine prod_congr rfl fun p hp => ?_
  rw [ReciprocalSums.CramerModel.oneFactor,ReciprocalSums.CramerModel.normalizer_eq (Nat.mem_primesLE.mp hp).2.pos]

theorem at_square (H : ℕ) :
    ⌊Real.sqrt ((H^2:ℕ):ℝ)⌋₊ = H ∧ cutoff (H^2) = ReciprocalSums.CramerModel.upper H := by
  unfold cutoff
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg H),Nat.floor_natCast]
  exact ⟨rfl,rfl⟩

theorem same (k H Q : ℕ) :
    cubeAverage k H (symmetricPrime - ReciprocalSums.CramerModel.model Q) =
    cubeAverage k H (theta - ReciprocalSums.CramerModel.model Q) := by
  unfold cubeAverage
  congr 1
  refine sum_congr rfl fun z hz => ?_
  unfold cubeProd
  refine prod_congr rfl fun v _ => ?_
  have hx := ((between_iff z).mp (mem_valid.mp hz) v).1
  have hab : ∀ x : ℤ, 1 ≤ x → x.natAbs = x.toNat := by
    intro x hx'
    cases x with
    | ofNat n => rfl
    | negSucc n => omega
  have he := hab _ hx
  simp only [Pi.sub_apply,symmetricPrime,he,theta]

theorem rapid44 (h : GS44) {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) :
    RapidPaper r (spanN D) (fun X => theta - fullModel D X) := by
  intro A
  obtain ⟨C,hC,hg⟩ := h ((A+1:ℕ):ℝ) (by exact_mod_cast Nat.succ_pos A)
    (r+1) (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    log_eventually C,log_eventually 1] with X hn hx hc hl
  have hy : X ≤ (spanN D X)^2 := (span_le hD X).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have ht := hN _ (hn.trans hy)
  rw [Nat.add_sub_cancel,(at_square _).1,(at_square _).2,intervalU_pow,raw_eq,same,
    Real.rpow_neg (Real.log_natCast_nonneg _),Real.rpow_natCast,←div_eq_mul_inv] at ht
  have hm := Real.log_le_log (show (0:ℝ)<X by positivity) (Nat.cast_le.mpr hy)
  have hL : 0 < Real.log X := by linarith
  refine ht.trans ?_
  rw [div_le_div_iff₀ (pow_pos (hL.trans_le hm) _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hL.le A)).trans
    ((pow_succ' _ A).symm.le.trans (pow_le_pow_left₀ hL.le hm _))

/-- The original, unscaled integer moments, for each fixed order r+1 ≥ 2. -/
theorem original (h : GS44) {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (ReciprocalSums.CramerModel.positive (theta - fullModel D X)) ≤ 1/(Real.log X)^A :=
  (rapid_iff_interval D r hD _).mpr (rapid44 h hD hr) A

/-- No assumptions about profiles, the five forms, or Descent. -/
theorem high (h : GS44) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  intro D hD q _ P
  exact (original h hD (r:=6) (by decide) (ReciprocalSums.PrimesInNumberFields.budget P+1)).and
    (original h hD (r:=responseIndex 3 q + 1) (Nat.succ_pos _) (ReciprocalSums.PrimesInNumberFields.budget P+1))

end ReciprocalSums.Diophantine.Literature
