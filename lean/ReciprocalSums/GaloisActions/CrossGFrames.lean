import ReciprocalSums.GaloisActions.CrossGLand
import ReciprocalSums.PrimeSelection.CrossPRay
import ReciprocalSums.PrimeSelection.LocalConditions
import ReciprocalSums.PrimeSelection.CrossPTame
import ReciprocalSums.PrimeSelection.CrossPFront
import ReciprocalSums.Arithmetic.DyadicObstruction

/-! Synchronize the balanced sheet and every local port before
taking an ultrafilter, with exactly the tame places of the level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open CM.AxisPair.Hilbert (ClearAt)
open CM.QSeries (effective effective_ne)
open CM.QSeries.Quay (wide)
open scoped Classical ComplexConjugate

variable {α β : ℚ} {τ : Γ ℚ} {χ : Quad ℚ} {V : Axes (Geom α β)}
    {p T N q : ℕ} {M : Model} {S : Finset ℕ}
theorem ComplexFrame.Frames.port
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
        letI := quadratic_order (cut_degree c.cut.cuts)
        letI : NeZero (d^2) := ⟨by omega⟩
        OpenAt M d p ∧ ClearAt M' (d^2) p ∧ ClearAt J (d^2) p ∧
          ∃ X : WithEis (cutField χ) p (d^2) q,
            Stage.Balanced P.radical V c.cut.cuts (tame d)
              (fun ψ l v j =>
                Ray.Metered χ α β (effective d δ) ψ l v j X J ιc.toRingHom D
                  (scaledOdd d ((δ:ℂ)/D.r)) ∧
                Pulse.Port P.radical V (effective d δ) ψ l v j X J ιc.toRingHom) := by
  obtain ⟨τ,ιc,V,hι,hV,H⟩ := F.one_ray P h hs
  obtain ⟨hv,hbnd,hJ,_,_,hpar,_⟩ := F
  letI : NeZero (d^2) := ⟨by omega⟩
  have h4 : 4 ∣ d^2 := pow_dvd_pow_of_dvd hs.1 2
  have support := hs.raise_level (by decide : (2:ℕ)≠0)
  have hdv := effective_ne d hv
  obtain ⟨B,hB⟩ := Stage.land P.radical P hN h4 support D hdv hbnd hJ
  refine ⟨τ,ιc,V,hι,hV,?_⟩
  intro T q hq ho' hn
  obtain ⟨p,hp,χ,c,hM,hM',hJ',X,hRay⟩ := H (T+B) q ho' hn
  letI := cut_number_field c.cut.cuts
  letI := quadratic_order (cut_degree c.cut.cuts)
  have hlarge : B<p := by have := c.cut.clean.large; omega
  refine ⟨p,hp,χ,c.mono (by omega),hM,hM',hJ',X,?_⟩
  have htame := tame_raise d (by decide : (2:ℕ)≠0)
  have hmod := c.cut.clean.residue
  have ho : p%8=7 := by omega
  have hu := (cut_arithmetic hp.out ho c.cut.cuts).2
  have hsq : IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) := by
    obtain ⟨w,hw⟩ := ReciprocalSums.LocalTwo.minus_square ho
    exact ⟨w,by rw [map_neg,map_natCast,← hw,pow_two]⟩
  have hS : ∀ q∈tame d,q.Prime ∧ ¬q∣2 :=
    fun q hq => ⟨(c.tested q hq).1,(c.tested q hq).2.1⟩
  have hBad : ReciprocalSums.ResidualRepresentations.divisors (Geometry.bad α β) ⊆ tame d := by
    change tame (Series.level α β) ⊆ tame d
    exact (P.tame_eq (by omega) hs).le
  have hcoupled := Stage.couple P.radical V hp.out hmod c.above c.cut.cuts hS hBad
    (fun q hq=>(c.marked q hq).1) c.matrix c.real.full c.sees (Residual.strict_family P.radical c.saturated)
  have hsignal := Stage.signal P.radical V hp.out hmod c.cut.cuts hS hcoupled
  have hprism := Stage.lens P.radical V (P.norm_first.trans_le (by norm_num)) P.norm_m
    ho c.cut.cuts hsignal
  have hsel := c.selected
  rw [← htame] at hsel
  have hprism' := Eq.mp (congrArg (fun S => Stage.Prism P.radical V c.cut.cuts S) htame.symm) hprism
  have hb := hB V ιc.toRingHom (scaledOdd d ((δ:ℂ)/D.r)) c.cut hlarge hsq X
    (hprism'.balanced hmod hsel hu hsq fun ψ l v hg =>
      Ray.moored D (P.radical.pos.trans P.radical.lt).ne' P.radical.pos.ne'
        P.radical.lt.ne' ho c.cut.cuts hsq hu hN support P.balanced
        hdv hbnd hJ (wide d) hpar hRay hg)
  simpa only [htame] using hb

end ReciprocalSums.CrossPrime.Triad
