import ReciprocalSums.SimultaneousPrimes.CrossRDigits
import ReciprocalSums.SimultaneousPrimes.CrossRCompanion
import ReciprocalSums.PrimeSelection.CrossPStrongAt
import ReciprocalSums.PrimeSelection.CrossPFinal

/-! Same-prime selection on the actual, unscaled rational curve. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.MovingData
open ReciprocalSums.CrossX
open ReciprocalSums.Selmer (Quad Cuts)
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem companion_selected (hns : NonSplitB a b r s) (T : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j.Prime ∧ ¬ j∣2) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (χ:Quad ℚ), CleanTwist T ℓ ∧ Cuts (-(ℓ:ℚ)) χ ∧
      ReciprocalSums.CMCharacters.Selected ℓ S ∧ ∀ z : ((Triad.diagram (alpha ((A:ℚ)/D) a b r s)
        (beta ((A:ℚ)/D) a b r s)).twist χ).Sel, (2:ℕ) • z=0 := by
  obtain ⟨hb,hba,_⟩ := d.real_order hp
  have ha := (hb.trans hba).ne'
  obtain ⟨u₀,v₀,z⟩ := d.paired_live hp hns
  have hw : Govern.StrongCross u₀ v₀ :=
    d.strong_cross hp (δ:=v₀.2) z.first z.second z.third
  obtain ⟨f,hf⟩ := z.cycle ha hb.ne' hba.ne'
  let B := twistCutoff (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
  obtain ⟨ℓ,hℓ,χ,hc,hχ,hsel,hA,hC,hAC⟩ :=
    Triad.exclude_all ha hb.ne' hba.ne' (a:=u₀) (c:=v₀) z.first z.second f hf
      z.posA z.posC hw (max T B) S hS
  have ht := d.twist_rows hp hns (hc.mono (le_max_right T B))
  exact ⟨ℓ,hℓ,χ,hc.mono (le_max_left T B),hχ,hsel,
    z.reduce ha hb.ne' hba.ne' hχ ht hA hC hAC⟩

theorem selected_cut (hns : NonSplitB a b r s)
    (hx : ¬ SplitChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s))
    (T : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j.Prime ∧ ¬ j∣2) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (χ:Quad ℚ),
      Triad.CutData (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) T ℓ χ ∧
      7<ℓ ∧ ReciprocalSums.CMCharacters.Selected ℓ S := by
  obtain ⟨ℓ,hℓ,χ,hc,hχ,hsel,ht⟩ := d.companion_selected hp hns (max T 7) S hS
  exact ⟨ℓ,hℓ,χ,d.real_cut hp hns hx (hc.mono (le_max_left T 7)) hχ ht,
    lt_of_le_of_lt (le_max_right T 7) hc.large,hsel⟩

end ReciprocalSums.CrossPrime.MovingData
