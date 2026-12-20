import ReciprocalSums.LocalFields.OneVisible
import ReciprocalSums.Arithmetic.JointAll

/-! Simultaneous selection of the actual companion, the auxiliary
matrix family and the visible anticyclotomic quotient. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData companion_character
  degree_two companion_tate companion_corank)
open scoped Classical Topology

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem sample_visible (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ ∃ θ : cutGroup χ →* Dyadic, Visible (cutGroup χ) S θ := by
  have ho (q : ℕ) (hq : q∈S) : Odd q := by
    obtain ⟨hp,he⟩ := hS q hq
    apply hp.odd_of_ne_two
    intro h
    exact he (h ▸ dvd_refl _)
  obtain ⟨d,hd,hT,hm,hc,hl,h7,hp,a,b,ha,hb,ha4,hb4,hq⟩ :=
    ReciprocalSums.Joint.sample_all s T S (fun q h => (hS q h).1) ho
  obtain ⟨χ,hχ,σ,hσ⟩ := companion_character d
  have hc' : CompanionData T m d χ :=
    ⟨hT,hm,hc,hl,hχ,⟨σ,hσ⟩,degree_two χ hσ,companion_tate s hc hχ,
      companion_corank ℚ_[2] s hc hχ hσ⟩
  refine ⟨d,hd,χ,hc',hχ,h7,hp,visible_cut s hχ hd.out hm h7 ha hb ha4 hb4 ?_⟩
  intro q h
  exact ⟨(hS q h).1,(hS q h).2,(hp q h).1,(hp q h).2,hq q h⟩

end ReciprocalSums.OnePlace
