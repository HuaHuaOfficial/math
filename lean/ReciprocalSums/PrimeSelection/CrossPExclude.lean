import ReciprocalSums.PrimeSelection.CrossPSafe
import ReciprocalSums.PrimeSelection.CrossPObstruct
import ReciprocalSums.PrimeSelection.CrossPOrient

/-! The two ways in which a new four-lift can arise are both excluded
at one prescribed prime. No companion Selmer dimension or Mordell-Weil
rank is assumed here. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

variable {T ℓ:ℕ} [Fact ℓ.Prime] {a c:Mark} {h:Γ ℚ→Scalar} {χ:Quad ℚ}

theorem exclude_four (H:Prize a c h T ℓ) (hχ:Cuts (-(ℓ:ℚ)) χ)
    (ht:2≤T) (hu:twistCutoff α β≤T)
    (L:(diagram α β).cycles) (hl₄:∀g,(2:ℕ)^2 • L.val g=0)
    (hl:∀g,(2:ℕ) • L.val g=digit ha hb hab a g) :
    ¬ TwistedLift ha hb hab χ c.1 c.2 := by
  rintro ⟨F,hf₄,hf⟩
  have h₄ : ∀g,(2:ℕ)^2 • F.val g=0 := hf₄
  have sf:=safe_twisted ha hb hab hχ F h₄
  have sl:=safe_regular ha hb hab (ℓ:=ℓ) L hl₄
  exact H.obstruct hχ ht (row_four ha hb hab H.law F L h₄ hl₄ hf hl)
    (split_mixed ha hb hab (by decide : (2:ℕ)^2∣4) h₄ hl₄ sf sl)
    (quiet_mixed ha hb hab hχ hu h₄ hl₄ sf sl)

theorem exclude_two (H:Prize a c h T ℓ) (hχ:Cuts (-(ℓ:ℚ)) χ)
    (ht:2≤T) (hu:twistCutoff α β≤T)
    (L R:(diagram α β).cycles) (hl₄:∀g,(2:ℕ)^2 • L.val g=0)
    (hl:∀g,(2:ℕ) • L.val g=digit ha hb hab a g)
    (hr:∀g,R.val g=digit ha hb hab c g) :
    ¬ TwistedLift ha hb hab χ a.1 a.2 := by
  rintro ⟨F,hf₄,hf⟩
  have h₄ : ∀g,(2:ℕ)^2 • F.val g=0 := hf₄
  have h₂ := diff_order ha hb hab (F:=F.val) hf hl
  have e (g:Γ ℚ) : (2:ℕ)^1 • R.val g=0 := by rw [pow_one,hr,digit_two]
  have sf:=(safe_twisted ha hb hab hχ F h₄).sub (safe_regular ha hb hab L hl₄)
  have sr:=safe_regular ha hb hab (ℓ:=ℓ) R e
  exact H.swap_rows.obstruct hχ ht (row_two ha hb hab (c:=a) (a:=c) F L R hf hl hr)
    (split_mixed ha hb hab (by decide : (2:ℕ)^1∣4) h₂ e sf sr)
    (quiet_mixed ha hb hab hχ hu h₂ e sf sr)

end ReciprocalSums.CrossPrime.Triad
