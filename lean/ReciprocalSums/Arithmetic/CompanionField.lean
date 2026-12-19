import ReciprocalSums.Arithmetic.CycloField
import ReciprocalSums.Frobenius.FrobLocal
import ReciprocalSums.Frobenius.FrobOld

/-!
# A finite field test for the companion twist

For each Legendre sample this constructs the testing number field, the
order-two automorphism, and a bound. Every larger prime realizing that
automorphism by a residue map satisfies all local conditions. A separate
prime-existence argument is needed to produce such a map.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Selmer NumberField

theorem sample_test_field {m ε : ℚ} {L : ℕ} (smp : ReciprocalSums.EllipticCurves.Sample L ε m) (T : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (δ : K ≃ₐ[ℚ] K) (U : ℕ),
      δ^2=1 ∧ δ≠1 ∧ T≤U ∧
      ∀ (p : ℕ) [Fact p.Prime], U<p →
      ∀ (k : Type) [Field k] [CharP k p] (ρ : 𝓞 K →+* k),
        (∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) →
        p%16=7 ∧ Companion (1-m) m p ∧
        ∀ q : ℕ, ∀ [Fact q.Prime], q≤T → IsSquare (-(p:ℚ_[q])) := by
  let B := T + bound m + 2
  let M := oddModulus B
  have hM : Odd M := odd_modulus B
  have hM' : 0<M := by have := Nat.odd_iff.mp hM;omega
  obtain ⟨K,F,N,δ,r,s,w,ζ,hδ,hn,hr,hs,hw,hζ,h₁,h₂,h₃,h₄⟩ :=
    sample_involution smp hM'
  refine ⟨K,F,N,δ,16*M+B,hδ,hn,by unfold B;omega,?_⟩
  intro p hp hL k Fk hC ρ hf
  obtain ⟨hm,hl,-⟩ := smp.gates
  have hp' : bound m < p := by unfold B at hL;omega
  have ho : 2 < p := by unfold B at hL;omega
  have hd : m.den < p := by unfold bound at hp';omega
  obtain ⟨hc,hM₀⟩ := integral_cyclo_congruence hM (by omega : 16*M<p) hζ h₄ hf
  obtain ⟨hu,hv⟩ := units_above hm hl hp'
  obtain ⟨ha,hb,ht⟩ := frobenius_local ho hu hv hd hr hs hw h₁ h₂ h₃ hf
  refine ⟨hc,⟨ho.ne',hu,hv,ha,hb,ht,?_⟩,fun q _ hq =>
    old_splitting hc hM₀ (show q≤B by unfold B;omega)⟩
  intro q hq _
  by_cases he : q≤B
  · exact Or.inl (old_splitting hc hM₀ he)
  exact Or.inr ⟨by unfold B at he;omega,units_above hm hl (by unfold B at he;omega)⟩

end ReciprocalSums.Arithmetic.Twisted
