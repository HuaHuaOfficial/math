import ReciprocalSums.PrimeSelection.CrossPFront
import ReciprocalSums.SimultaneousPrimes.CrossRSelected

/-! The same companion prime realizes all four conditions:
the selected Pell signs, the order-two bound, the true four-image
and the entire dyadic principal subgroup over the cut. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Packet
open G5.CTSk ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer (Γ Quad Cuts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {α β:ℚ} (M:Packet α β)
include M

theorem cut (h:M.jammed) (T:ℕ) (S:Finset ℕ)
    (hS:∀ q∈S, q.Prime ∧ ¬ q∣2) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (χ:Quad ℚ),
      CutData α β T ℓ χ ∧ 7<ℓ ∧ ReciprocalSums.CMCharacters.Selected ℓ S := by
  have hh : ¬SplitChart (ReciprocalSums.CrossX.alpha ((M.A:ℚ)/M.D) M.a M.b M.r M.s)
      (ReciprocalSums.CrossX.beta ((M.A:ℚ)/M.D) M.a M.b M.r M.s) M.slot₁ M.slot₂ := by
    rw [←M.first,←M.second]
    exact h
  have h₀ := M.data.selected_cut M.plan M.ns hh T S hS
  rw [←M.first,←M.second] at h₀
  exact h₀

theorem cut_tower (h:M.jammed) {δ:Γ ℚ} (ht:RealConj δ) :
    ∃ (V:Axes (Geom α β)) (B:ℕ),
      Four V δ ∧ (action V δ).trace=0 ∧
      ∀ (T:ℕ) (S:Finset ℕ), (∀q∈S,q.Prime ∧ ¬q∣2) →
        ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (χ:Quad ℚ),
          CutData α β (max B T) ℓ χ ∧ 7<ℓ ∧ ReciprocalSums.CMCharacters.Selected ℓ S ∧
          ModFour (overCut V χ) ∧ Full (overCut V χ) := by
  obtain ⟨V,B,hV,htr,hc⟩ := M.radical.tower ht
  refine ⟨V,B,hV,htr,?_⟩
  intro T S hS
  obtain ⟨ℓ,hℓ,χ,hd,h7,hs⟩ := M.cut h (max B T) S hS
  exact ⟨ℓ,hℓ,χ,hd,h7,hs,hc ℓ ((le_max_left _ _).trans_lt hd.clean.large) hℓ.out χ hd.cuts⟩

end ReciprocalSums.CrossPrime.Triad.Packet
