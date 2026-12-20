import ReciprocalSums.PrimeSelection.SimultaneousChoice
import ReciprocalSums.ModularForms.CrossHOrbit
import ReciprocalSums.ModularForms.CrossHRealized
import ReciprocalSums.LevelStructures.CrossKBalance
import ReciprocalSums.DescentConditions.CrossDNorm
import ReciprocalSums.Descent.Norms.Gate

/-! Keep the measured orbit, the detected tensor and the visible
primitive direction on the very same arithmetic cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.OnePlace (Visible)
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair.Ray (Law)
open CM.AxisPair.Hinge (OpenAt)
open CM.AxisPair.Hilbert (ClearAt)
open CM.QSeries (effective effective_ne)
open CM.QSeries.Quay (wide)
open scoped Classical ComplexConjugate

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T N q : ℕ} {M : Model} {S : Finset ℕ}

theorem ComplexFrame.Frames.realize [hp:Fact p.Prime] [Fact q.Prime]
    {D : ComplexFrame α β} {d : ℕ} {hd : 1<d} {hN : 1<d^2}
    {M' J : Model} {b : ℕ→ℤ} {δ : ℚ}
    (F : D.Frames hd hN b M M' J δ) (P : Packet α β)
    (hs : Series.Supports (E α β) d) (c : JointBase V τ T p χ S)
    (ιc : AA→+*ℂ) (hc : ∀ x:AA,ιc (τ x)=conj (ιc x)) :
    letI := cut_number_field c.cut.cuts
    ∀ X : WithEis (cutField χ) p (d^2) q, Ray.Realized χ α β J X ιc := by
  letI := cut_number_field c.cut.cuts
  letI := quadratic_order (cut_degree c.cut.cuts)
  letI : NeZero (d^2) := ⟨by omega⟩
  intro X
  obtain ⟨hb,hba⟩ := P.positive
  obtain ⟨hδ,hsmall,hJ,-⟩ := F
  have ho : p%8=7 := by have := c.cut.clean.residue; omega
  have hu := (cut_arithmetic hp.out ho c.cut.cuts).2
  have ht := D.true_orbit X ho hu hN (hb.trans hba).ne' hb.ne' hba.ne'
    (hs.raise_level (by decide : (2:ℕ)≠0)) P.balanced (effective_ne d hδ)
    hsmall hJ P.norm_m (wide d)
  exact Ray.realized X ho c.cut.cuts hu ht ιc hc c.real.real

theorem Ray.Realized.shared [Fact p.Prime] [Fact q.Prime] {ιc:AA→+*ℂ}
    {W:Type} [Field W] [NumberField W] {X:WithEis W p N q}
    (hr:Ray.Realized χ α β M X ιc) (c:JointBase V τ T p χ S) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ k:ℕ, ∃ θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic,
      Visible (cutGroup χ) S θ ∧
      let b := fun g => (2:ℤ_[2])^k * (θ g).toAdd
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧ Ray.Detected α β M X ιc a b := by
  obtain ⟨a,ha,k,t,hr',hs,h⟩ := hr
  exact ⟨a,ha,k,t,c.visible hr' hs,h⟩

theorem ComplexFrame.Frames.one_ray
    {D : ComplexFrame α β} {d : ℕ} {hd : 1<d} {hN : 1<d^2}
    {M' J : Model} {b : ℕ→ℤ} {δ : ℚ}
    (F : D.Frames hd hN b M M' J δ) (P : Packet α β) (h : P.jammed)
    (hs : Series.Supports (E α β) d) :
    ∃ (τ:Γ ℚ) (ιc:AA→ₐ[ℚ]ℂ) (V:Axes (Geom α β)),
      (∀z:AA,ιc (τ z)=conj (ιc z)) ∧ Four V τ ∧
      ∀ (T q:ℕ) [Fact q.Prime], q≠2 → q.Coprime d →
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ)
        (c:JointBase V τ (T+q+4*d^2) p χ (tame d)),
        letI := cut_number_field c.cut.cuts
        OpenAt M d p ∧ ClearAt M' (d^2) p ∧ ClearAt J (d^2) p ∧
          ∃ X : WithEis (cutField χ) p (d^2) q, Ray.Realized χ α β J X ιc.toRingHom := by
  obtain ⟨τ,ιc,V,hi,hv,H⟩ := F.choose P h hs
  refine ⟨τ,ιc,V,hi,hv,?_⟩
  intro T q hq ho hn
  obtain ⟨p,hp,χ,c,hm,hm',hj,hX⟩ := H T q ho hn
  letI := cut_number_field c.cut.cuts
  obtain ⟨X⟩ := hX
  exact ⟨p,hp,χ,c,hm,hm',hj,X,F.realize P hs c ιc.toRingHom hi X⟩

end ReciprocalSums.CrossPrime.Triad
