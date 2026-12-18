import DotsSingleCup

/-! Only the cup products supplied by a splitting one layer up are
needed.  Even the quantifier over the second character is eliminable.
This is a reduction, not an invocation of the quadratic Hasse norm
theorem. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {H : Subgroup G} {q : G → Scalar} {c d : Function2}

theorem SplitOn.replace
    (h : ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=d σ τ) (hs : SplitOn H c) : SplitOn H d := by
  obtain ⟨b,hb,e⟩ := hs
  exact ⟨b,hb,fun σ hσ τ hτ => (h σ hσ τ hτ).symm.trans (e σ hσ τ hτ)⟩

theorem AllLocal.replace
    (h : ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=d σ τ) (hs : AllLocal H c) : AllLocal H d := by
  intro v a
  obtain ⟨b,hb,e⟩ := hs v a
  exact ⟨b,hb,fun σ hσ τ hτ => (h _ hσ _ hτ).symm.trans (e σ hσ τ hτ)⟩

/-- The relative cup-product Hasse principle for the actual second
character constructed from the given section. Here all local tests
are over the preimages of H under every conjugate of every selected
decomposition map. -/
def StepGate (hq : IsBit H q) (c : Function2) : Prop :=
  ∀ s ∈ H, q s=1 → ∀ b : G → Scalar, Loc b →
    (∀ σ ∈ cut hq, ∀ τ ∈ cut hq, c σ τ=b σ+b τ-b (σ*τ)) →
    let ψ := adjust c (extendSection q s c b) s
    IsBit H ψ → AllLocal H (Cup q ψ) → SplitOn H (Cup q ψ)

theorem split_step (hq : IsBit H q) (hc : CentralTwo c) (hv : AllLocal H c)
    (h : StepGate hq c) (h0 : SplitOn (cut hq) c) : SplitOn H c := by
  by_cases hn : ∃ s ∈ H, q s=1
  · obtain ⟨s,hs,hq1⟩ := hn
    obtain ⟨b,hb,e⟩ := h0
    have hu := extend_lc hq s hc hb
    have hd := adjust_central hc hu
    obtain ⟨hψ,heq⟩ := single_symbol hq hs hq1 hd
      (fun _ hσ _ hτ => adjust_zero hq hs hq1 hc e hσ hτ)
    have hw := AllLocal.replace heq (adjust_local hv hu)
    have hr := h s hs hq1 b hb e hψ hw
    exact restore_split hu (SplitOn.replace (fun σ hσ τ hτ => (heq σ hσ τ hτ).symm) hr)
  have he : cut hq=H := by
    ext σ
    exact ⟨fun hσ => hσ.1,fun hσ => ⟨hσ,(bit_dichotomy _).resolve_right
      (fun he => hn ⟨σ,hσ,he⟩)⟩⟩
  rwa [he] at h0

end DotsCurve.Tower
#print axioms DotsCurve.Tower.AllLocal.replace
#print axioms DotsCurve.Tower.split_step
