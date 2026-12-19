import ReciprocalSums.PrimeSelection.CrossPCovary
import ReciprocalSums.Cohomology.CrossMTable
import ReciprocalSums.PrimeSelection.CrossPShift
import ReciprocalSums.DescentConditions.CrossDBare

/-! The head and every shell of one signed table account for integral
paired products. No lifting of an individual frequency is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic CM.Return.Landing
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical nonZeroDivisors
namespace Pulse
local notation "K₂" => ℂ_[2]
open CM.AxisPair.Pulse (Test Joint centralProduct mixedProduct Harmonic FiniteSheet
  test₁ test₂ duplex duplex_inv harmonic_sheet)

section
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {α β:ℚ}

variable {r h:ℕ} [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
    {ψ:cutGroup χ→*Multiplicative (ZMod (2^h))} {π₀:A→+*ZMod N}
    {R':Reps A N r} {hα:α≠0} {hβ:β≠0} {hab:α≠β} {J:Model} {l:ℤ}


theorem slide_high (T:Angle.Table o π π₀ ιc e R' P hα hβ hab J l z b L a ψ)
    (D:Fibre e o n) (g:cutGroup χ) (l':ℤ) :
    Slide (CM.AxisPair.Angle.coord₂ L a z) (Angle.raised ιc J α β l' o π R' P D) g
      (red n (b g).toAdd,(ψ g).toAdd):=by
  obtain ⟨τ,hτ⟩:=T.coord n D g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change move α β g (l' • Triad.read ιc J α β (point π o (CM.AxisPair.Angle.deep D R' P i))) =
    l' • Triad.read ιc J α β (point π o (CM.AxisPair.Angle.deep D R' P (τ i)))
  rw [map_zsmul]
  exact congrArg (l' • ·) (move_value J α β (g:=g.val)
    (P:=point π o (CM.AxisPair.Angle.deep D R' P i)) (Q:=point π o (CM.AxisPair.Angle.deep D R' P (τ i))) (hτ i).2)

theorem slide_center (T:Angle.Table o π π₀ ιc e R' P hα hβ hab J l z b L a ψ)
    (g:cutGroup χ) (l':ℤ) :
    Slide (CM.AxisPair.Angle.address L a) (Angle.pay ιc J α β l' o π₀ R' P) g (ψ g).toAdd:=by
  obtain ⟨τ,hτ⟩:=T.centerMark g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change move α β g (l' • Triad.read ιc J α β (point π₀ o (CM.AxisPair.Angle.layer R' P i))) =
    l' • Triad.read ιc J α β (point π₀ o (CM.AxisPair.Angle.layer R' P (τ i)))
  rw [map_zsmul]
  exact congrArg (l' • ·) (move_value J α β (g:=g.val)
    (P:=point π₀ o (CM.AxisPair.Angle.layer R' P i)) (Q:=point π₀ o (CM.AxisPair.Angle.layer R' P (τ i))) (hτ i).2)
end

section
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {α β δ:ℚ} {hα:α≠0} {hβ:β≠0} {hab:α≠β} {G:Geom α β→+K₂} {l:ℤ}

variable {ι:AA→+*K₂}

theorem bare0_rational (T:Angle.Table o π π' ιc e R P hα hβ hab J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Triad.tag ι (δ:K₂) (Angle.pay ιc J α β 1 o π' R P j)‖≤1) :
    ∃v:M h→ℤ_[2],∀η,centralProduct (bare0 o π' ιc J R P L a G) η=test₁ η (incl ∘ v):=by
  exact transform_pair hc (fun g=>⟨_,slide_center T g 1⟩) hχ hs hb

theorem bare_rational (T:Angle.Table o π π' ιc e R P hα hβ hab J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) (D:Fibre e o n)
    (hb:∀j, ‖Triad.tag ι (δ:K₂) (Angle.raised ιc J α β 1 o π R P D j)‖≤1) :
    ∃v:Joint n h→ℤ_[2],∀θ η,
      bare o π ιc J R P L a z G D θ η * bare o π ιc J R P L a z G D θ⁻¹ η⁻¹ =
        test₂ θ η (incl ∘ v):=by
  obtain ⟨v,hv⟩:=transform_pair hc (fun g=>⟨_,slide_high T D g 1⟩) hχ hs hb
  refine ⟨v,fun θ η=>?_⟩
  have e':=hv (duplex θ η)
  rw [duplex_inv] at e'
  exact e'

theorem bare_sheet {k q:ℕ} {c:ℤ_[2]ˣ} {φ:∀n,AddChar (Tate.R n) K₂}
    (T:Angle.Table o π π' ιc e R P hα hβ hab J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) (D:∀n,Fibre e o n)
    (hb:∀j, ‖Triad.tag ι (δ:K₂) (Angle.pay ιc J α β 1 o π' R P j)‖≤1)
    (hu:∀n,k≤n→n≤q→∀j, ‖Triad.tag ι (δ:K₂) (Angle.raised ιc J α β 1 o π R P (D n) j)‖≤1)
    (hk:0<k) (hφ:∀n,(φ n).IsPrimitive)
    (hw:Harmonic k q h c φ (bare0 o π' ιc J R P L a G)
      (fun n=>bare o π ιc J R P L a z G (D n))) :
    FiniteSheet k q h (centralProduct (bare0 o π' ιc J R P L a G))
      (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))) :=
  harmonic_sheet hk hφ (bare0_rational T hc hχ hs hb)
    (fun n hn hn'=>bare_rational T hc hχ hs (D n) (hu n hn hn')) hw


end
end Pulse
end ReciprocalSums.CrossPrime.Triad
end
