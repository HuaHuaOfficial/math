import ReciprocalSums.PrimeSelection.CrossPExclude
import ReciprocalSums.PrimeSelection.CrossPComplete

/-! For every finite auxiliary set one prime meets all its Pell tests,
keeps the whole old arithmetic at once, and has no nontrivial
four-cocycle in any of the three residual directions. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

theorem exclude_all {a c:Mark}
    (h₁:Cuts α a.1) (h₂:Cuts (α*(α-β)) a.2)
    (f:(diagram α β).cycles) (hf:∀σ,f.val σ=geomTor ha hb hab (c.1 σ) (c.2 σ))
    (hpa:Positive a) (hpc:Positive c) (hp:StrongCross a c)
    (T:ℕ) (S:Finset ℕ) (hS:∀q∈S,q.Prime ∧ ¬q∣2) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (χ:Quad ℚ), CleanTwist T ℓ ∧ Cuts (-(ℓ:ℚ)) χ ∧
      ReciprocalSums.CMCharacters.Selected ℓ S ∧ ¬TwistedLift ha hb hab χ a.1 a.2 ∧
      ¬TwistedLift ha hb hab χ c.1 c.2 ∧ ¬TwistedLift ha hb hab χ (a.1*c.1) (a.2*c.2) := by
  obtain ⟨L,hl₄,hl⟩ := first_four ha hb hab h₁ h₂
  have hz := row_local ha hb hab (a:=a) (c:=c) L f hl hf
  let M := T+2+twistCutoff α β
  have ht:2≤M := by unfold M;omega
  have hu:twistCutoff α β≤M := by unfold M;omega
  obtain ⟨ℓ,hℓ,h,H,hsel⟩ := select_complete hpa hpc hp hz M S hS
  have hn : -(ℓ:ℚ)≠0 := neg_ne_zero.mpr (by exact_mod_cast hℓ.out.ne_zero)
  obtain ⟨χ,hχ⟩ := ReciprocalSums.Selmer.cuts_exists hn
  exact ⟨ℓ,hℓ,χ,H.active.mono (by unfold M;omega),hχ,hsel,
    exclude_two ha hb hab H hχ ht hu L f hl₄ hl hf,
    exclude_four ha hb hab H hχ ht hu L hl₄ hl,
    exclude_four ha hb hab H.sum_rows hχ ht hu L hl₄ hl⟩

end ReciprocalSums.CrossPrime.Triad
