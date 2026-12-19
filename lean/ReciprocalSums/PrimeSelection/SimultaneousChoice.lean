import ReciprocalSums.PrimeSelection.ComplexMultiplication
import ReciprocalSums.PrimeSelection.LocalConditions
import ReciprocalSums.PrimeSelection.LevelFrames

/-! One choice at the squared level of the original, inflated and depleted
charts, with no new Euler or discriminant primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (WithEis tame)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert (ClearAt clean_at_all)
open ReciprocalSums.EllipticCurves.TateImage (RealConj real_exists)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge (OpenAt)
open Filter UpperHalfPlane
open scoped Classical ComplexConjugate

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T N q : ℕ} {M : Model}

theorem Series.Supports.raise_level {W:WeierstrassCurve ℚ} {n:ℕ}
    (hs : Series.Supports W N) (hn : n≠0) :
    Series.Supports W (N^n) := by
  refine ⟨dvd_pow hs.1 hn,?_⟩
  intro p hp ho
  exact (hs.2 p ho).trans ⟨fun he => dvd_pow he hn,hp.out.dvd_of_dvd_pow⟩

theorem ComplexFrame.Frames.choose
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
          Nonempty (WithEis (cutField χ) p (d^2) q) := by
  obtain ⟨_,_,hj,_,_,_,B,hB⟩ := F
  obtain ⟨τ,ιc,V,hι,hV,hw⟩ :=
    P.cm_base h hN (hs.raise_level (by decide : (2:ℕ) ≠ 0)).1
      (show ∀ᶠ z:ℍ in atImInfty, chart J (d^2) z 2≠0 from hj.mono fun _ e => e.1)
  refine ⟨τ,ιc,V,hι,hV,?_⟩
  intro T q hq ho hn
  obtain ⟨p,hp,χ,c,_,X⟩ := hw (T+B) q ho (hn.pow_right 2)
  have hlt := c.cut.clean.large
  obtain ⟨hx,hy,hz⟩ := hB p (by omega) hp.out
  have c' : JointBase V τ (T+q+4*d^2) p χ (tame d) := by
    rw [←tame_raise d (by decide : (2:ℕ)≠0)]
    exact c.mono (by omega)
  exact ⟨p,hp,χ,c',hx,hy,hz,X⟩

end ReciprocalSums.CrossPrime.Triad
