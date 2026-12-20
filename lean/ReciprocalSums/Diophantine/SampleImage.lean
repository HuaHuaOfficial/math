import ReciprocalSums.Diophantine.LegendreImage
import ReciprocalSums.Diophantine.FiniteEscape

/-! The closure of the commutator image over the *same*
chosen imaginary quadratic field contains the full determinant-one
level-four subgroup. This is an assertion about actual geometric
torsion in the selected sample, not a big-image hypothesis. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.TateModule ReciprocalSums.Selmer Center
open scoped Classical
variable {K : ℕ} {ε m : ℚ}

def overCut (U : Axes (Geom m)) (χ : Quad ℚ) : cutGroup χ →* T :=
  (action U).comp (cutGroup χ).subtype

def Full {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* T) : Prop := ∀ A : T, Near 2 A → A.det=1 →
      ∃ g ∈ (commutator G).topologicalClosure, ρ g=A

theorem overCut_pure (s : Sample K ε m) {U : Axes (Geom m)} (ht : Three U) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ∀ χ : Quad ℚ, Cuts (-(p:ℚ)) χ →
      ModFour (overCut U χ) ∧ Full (overCut U χ) := by
  let f := (digitMat 2).toMonoidHom.comp (action U)
  obtain ⟨B,hB⟩ := escape f
  refine ⟨B,?_⟩
  intro p hp hpr χ hχ
  have hl (x : F) (hx : ∃ g, Layer 1 (action U g) x) : ∃ g, Layer 1 (overCut U χ g) x := by
    obtain ⟨g,hg⟩ := hx
    obtain ⟨t,he⟩ := covered (f:=f) (hB p hp hpr χ hχ) g
    exact ⟨t,hg.digits he⟩
  have h := action_mod_four U s ht
  have hf : ModFour (overCut U χ) := ⟨fun g => h.trivial g.val,hl _ h.d,hl _ h.u,hl _ h.l⟩
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  exact ⟨hf,hf.pure ((action_continuous U).comp continuous_subtype_val)⟩

theorem choose_full (s : Sample K ε m) (B : ℕ) :
    ∃ (U : Axes (Geom m)) (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ),
      CompanionData B m p χ ∧ Three U ∧ ModFour (overCut U χ) ∧ Full (overCut U χ) := by
  obtain ⟨U,hu⟩ := choose_axes s
  obtain ⟨T,hT⟩ := overCut_pure s hu
  obtain ⟨p,hp,χ,hχ⟩ := actual_quadratic_data s (max B T)
  have hb := lt_of_le_of_lt (le_max_left B T) hχ.1
  have ht := lt_of_le_of_lt (le_max_right B T) hχ.1
  refine ⟨U,p,hp,χ,?_,hu,hT p ht hp.out χ hχ.2.2.2.2.1⟩
  exact ⟨hb,hχ.2.1,hχ.2.2.1,fun q _ hq => hχ.2.2.2.1 q (le_trans hq (le_max_left B T)),
    hχ.2.2.2.2⟩

end ReciprocalSums.EllipticCurves.TateImage
