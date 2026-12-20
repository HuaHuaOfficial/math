import ReciprocalSums.PrimeSelection.CrossPCutView
import ReciprocalSums.GaloisActions.CrossGBase
import ReciprocalSums.GaloisActions.CrossGVisible

/-! The involution and its axes are fixed before the level tests.
The same prime, not a second specialization, supplies visibility,
the Pell signs and the vanishing of the companion Tate module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.OnePlace (Visible Reversed UniversalDirection)
open ReciprocalSums.EllipticCurves.TateImage (RealConj)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T : ℕ} {S : Finset ℕ}

theorem CutData.mono (c : CutData α β T p χ) {t : ℕ} (h : t ≤ T) :
    CutData α β t p χ :=
  ⟨c.clean.mono h,c.cuts,c.outside,c.degree,c.exponent,c.empty,c.low,c.frame,
    c.ordinary,c.card,c.failure,c.binary⟩

structure JointBase (V : Axes (Geom α β)) (τ : Γ ℚ) (T p : ℕ)
    [Fact p.Prime] (χ : Quad ℚ) (S : Finset ℕ) : Prop where
  cut : CutData α β T p χ
  above : 7 < p
  real : RealBase α β V χ τ
  selected : ReciprocalSums.CMCharacters.Selected p S
  matrix : CutMatrix V cut.cuts S
  direction : UniversalDirection (cutGroup χ)
  sees : ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ

theorem JointBase.marked [Fact p.Prime] (h : JointBase V τ T p χ S) :
    ∀ q∈S, q<p ∧ q∣p+1 := by
  obtain ⟨a,b,_,_,_,_,hs⟩ := h.selected
  exact fun q hq => ⟨(hs q hq).2.2.1,(hs q hq).2.2.2.1⟩

theorem JointBase.visible [Fact p.Prime] (h : JointBase V τ T p χ S)
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} (hc : Reversed ψ) (hs : Function.Surjective ψ) :
    Visible (cutGroup χ) S ψ := by
  obtain ⟨θ,hθ⟩ := h.sees
  exact h.direction.visible hθ hc hs

theorem JointBase.mono [Fact p.Prime] (c : JointBase V τ T p χ S)
    {t : ℕ} (h : t≤T) : JointBase V τ t p χ S :=
  ⟨c.cut.mono h,c.above,c.real,c.selected,c.matrix,c.direction,c.sees⟩

theorem Packet.joint_base (M : Packet α β) (h : M.jammed) (ht : RealConj τ) :
    ∃ V : Axes (Geom α β), Four V τ ∧
    ∀ (T : ℕ) (S : Finset ℕ), (∀q∈S,q.Prime ∧ ¬q∣2) →
    ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ), JointBase V τ T p χ S := by
  obtain ⟨V,B,hV,tr,hc⟩ := M.cut_tower h ht
  refine ⟨V,hV,?_⟩
  intro T S hS
  obtain ⟨p,hp,χ,hw,h7,hsel,hL,hF⟩ := hc T S hS
  have c := hw.mono (le_max_right B T)
  have hr : RealBase α β V χ τ :=
    ⟨⟨ht.order,ht.outside hp.out.pos c.cuts,hL,hF⟩,ht,tr⟩
  obtain ⟨hm,hd,hv⟩ := visible_cut V c.frame hF c.cuts hp.out c.clean.residue h7 hsel
  exact ⟨p,hp,χ,c,h7,hr,hsel,hm,hd,hv⟩

end ReciprocalSums.CrossPrime.Triad
