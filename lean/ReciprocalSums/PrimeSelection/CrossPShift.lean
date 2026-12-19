import ReciprocalSums.PrimeSelection.CrossPLanding
import ReciprocalSums.CMForms.CMSquare

/-! Galois transport and conjugate squares for the dual j-pair.
The singular branch is kept explicitly, as it maps to infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA)
open G5.CTSk (act)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray (square_pair)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model coords coords_map)
open WeierstrassCurve
open scoped Classical
variable {ιc:AA→+*ℂ} {g:GI} {P:PairClass}

theorem move_value (M:Model) (α β:ℚ) {P Q:PairClass}
    (hg:g.toRingHom ∘ liftJ ιc P=liftJ ιc Q) :
    act (stable α β) g (read ιc M α β P)=read ιc M α β Q := by
  by_cases hv : (leg (ι ℚ α) (ι ℚ β)).Nonsingular (coords M (liftJ ιc P))
  · have he := (project_map g.toRingHom (g.commutes α) (g.commutes β) hv).2
    rw [coords_map,hg] at he
    exact he.symm
  have hu : ¬(leg (ι ℚ α) (ι ℚ β)).Nonsingular (coords M (liftJ ιc Q)) := by
    intro hs
    have he := (project_map g.symm.toRingHom (g.symm.commutes α) (g.symm.commutes β) hs).1
    have hr : g.symm.toRingHom ∘ liftJ ιc Q=liftJ ιc P := by
      rw [←hg];funext i;exact g.symm_apply_apply _
    rw [coords_map,hr] at he
    exact hv he
  rw [read,read,toPoint,toPoint,Projective.Point.toAffine_of_singular hv,
    Projective.Point.toAffine_of_singular hu]
  rfl

theorem fixed_value (M:Model) (α β:ℚ)
    (hg:g.toRingHom ∘ liftJ ιc P=liftJ ιc P) :
    act (stable α β) g (read ιc M α β P)=read ιc M α β P :=
  move_value M α β hg

variable {A:Type} [CommRing A] {p N k:ℕ} {f:Form p N}
    {π:A→+*ZMod N} {H:AddSubgroup A} {χ:Quad ℚ} {γ:Γ ℚ}
variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [NeZero N]

theorem square_read (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (M:Model) (α β:ℚ)
    (hk:0<k) (hH:∀x:A,(k:A)*x∈H) (hγ:χ γ= -1) :
    act (stable α β) (γ^2) (read ιc M α β (point π o H))=read ιc M α β (point π o H) :=
  fixed_value M α β (square_pair o S ho hχ ιc hk hH hγ)

end ReciprocalSums.CrossPrime.Triad
