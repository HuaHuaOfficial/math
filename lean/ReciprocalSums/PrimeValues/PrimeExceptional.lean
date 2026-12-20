import ReciprocalSums.PrimeValues.PrimeOriginal
import ReciprocalSums.PrimeModels.Scale
import Mathlib.NumberTheory.LSeries.DirichletContinuation

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

/-- Genuine real primitive Dirichlet character and a real zero of its L-function.
No assertion that an exceptional character exists is made by introducing this type. -/
structure RealZero where
  q : ℕ
  hq : NeZero q
  chi : DirichletCharacter ℂ q
  nontrivial : chi ≠ 1
  primitive : chi.IsPrimitive
  real : ∀ n, (chi n).im = 0
  beta : ℝ
  left : 0 < beta
  right : beta < 1
  zero : @DirichletCharacter.LFunction q hq chi (beta:ℂ) = 0

def exceptional (c : ℝ) (H : ℕ) (z : RealZero) : Prop :=
  (z.q:ℝ) ≤ level H ∧ 1-z.beta ≤ c / width H

/-- The usual ineffective lower bound, separated from the analytic estimate. -/
def SiegelLower : Prop := ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ z : RealZero,
  b * (z.q:ℝ)^(-ε) ≤ 1-z.beta

def sModel (D X : ℕ) (E : Option RealZero) : ℤ → ℝ :=
  match E with
  | none => openModel D X
  | some z => fun n => openModel D X n *
      (1-(n.toNat:ℝ)^(z.beta-1) * (z.chi (n : ZMod z.q)).re)

theorem cutoff_true (H : ℕ) : closed H = upper H := rfl

/-- Recover the traditional arbitrary-logarithm conductor saving from the zero gap.
All constants stay uniform in the character and the length at the fixed order. -/
theorem exceptional_saving (hs : SiegelLower) {c a C : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hC : 0 < C) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → ∀ z, exceptional c H z →
      C * (z.q:ℝ)^(-a) ≤ 1 / (Real.log X)^A := by
  let m := 10*(A+1)
  have hm : 0 < m := by unfold m; positivity
  let ε := a/(m:ℝ)
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨b,hb,hsb⟩ := hs ε hε
  filter_upwards [eventually_ge_atTop 1,log_eventually 1,
    log_eventually (C*(c/b)^m)] with X hx hl hbnd
  intro H hH z hz
  have hL := Real.log_le_log (show (0:ℝ)<X by positivity) (Nat.cast_le.mpr hH)
  have hw : 0 < width H := Real.rpow_pos_of_pos (by linarith) _
  have h0 : (z.q:ℝ)^(-ε) * width H ≤ c/b := by
    rw [le_div_iff₀ hb,mul_comm _ b,←mul_assoc]
    exact (le_div_iff₀ hw).mp ((hsb z).trans hz.2)
  have h1 := pow_le_pow_left₀ (by positivity) h0 m
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ z.q),
      show -ε*(m:ℝ) = -a by unfold ε;field_simp,
      show (width H)^m = (Real.log H)^(A+1) by
        unfold m;rw [pow_mul, width_pow (hx.trans hH)]] at h1
  have h2 : (z.q:ℝ)^(-a)*(Real.log X)^(A+1) ≤ (c/b)^m := by
    refine le_trans ?_ h1
    gcongr
  have h3 := (mul_le_mul_of_nonneg_left h2 hC.le).trans hbnd
  have hX : 0 < Real.log X := by linarith
  rw [pow_succ,←mul_assoc,←mul_assoc] at h3
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h3) hX

end ReciprocalSums.Diophantine.PrimeProfile
