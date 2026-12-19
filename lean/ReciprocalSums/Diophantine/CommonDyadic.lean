import ReciprocalSums.Diophantine.Periods
import ReciprocalSums.LocalFields.OneMatrix

/-! Reuse ReciprocalSums.OnePlace's genuine dyadic character. Put the
full dyadic axis and the full integral Tate-image test at the same
companion prime, preserving the simultaneous primary matrix data. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.QuadraticOrders
open ReciprocalSums.Selmer Center NumberField
open scoped Classical Topology

def AntiAxis (H : Subgroup GI) [H.Normal] : Prop :=
  ∃ θ : H →* ReciprocalSums.OnePlace.Dyadic, Continuous θ ∧ Function.Surjective θ ∧
    (∀ t : GI, t ∉ H → ∀ x : H, θ (ReciprocalSums.RayClassGroups.adj H t x)=(θ x)⁻¹) ∧
    ∀ x : H, x.val ∈ OddInertia H → θ x=1

variable {χ : Quad ℚ} {p K : ℕ} {ε m : ℚ} {S : Finset ℕ}

theorem to_axis (s : Sample K ε m) {hχ : Cuts (-(p:ℚ)) χ} (h : DyadicMatrix s hχ S) :
    AntiAxis (cutGroup χ) := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨δ,ω,hδ,_,hb,_,hn,⟨A⟩⟩ := h
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f δ)^2= -(p:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have ha : AntiAxis (base (f δ)) :=
    ⟨A.character,A.continuous_character,A.surjective_character,A.inversion he,
      A.odd_unramified⟩
  exact (show ∀ L H : Subgroup GI, ∀ [a : L.Normal] [b : H.Normal],
    L=H → AntiAxis L → AntiAxis H from by
      intro L H a b eq
      subst H
      exact id) _ _ hb ha

theorem common_dyadic (s : Sample K ε m) (B : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q∣2) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ)
      (hχ : Cuts (-(p:ℚ)) χ),
      CompanionData B m p χ ∧ RealBase m U χ τ ∧ DyadicMatrix s hχ S ∧
      AntiAxis (cutGroup χ) := by
  obtain ⟨τ,hτ⟩ := real_exists
  obtain ⟨U,hu,tr⟩ := hτ.axes s
  obtain ⟨T,hT⟩ := overCut_pure s hu
  obtain ⟨p,hp,χ,hc,hχ,_,h⟩ := sample_dyadic s (max B T) hS
  have hb := lt_of_le_of_lt (le_max_left B T) hc.1
  have ht := lt_of_le_of_lt (le_max_right B T) hc.1
  obtain ⟨hl,hf⟩ := hT p ht hp.out χ hχ
  refine ⟨p,hp,χ,U,τ,hχ,?_,⟨⟨hτ.order,hτ.outside hp.out.pos hχ,hl,hf⟩,hτ,tr⟩,h,to_axis s h⟩
  exact ⟨hb,hc.2.1,hc.2.2.1,fun q _ hq => hc.2.2.2.1 q (le_trans hq (le_max_left B T)),
    hc.2.2.2.2⟩

end ReciprocalSums.EllipticCurves.TateImage
