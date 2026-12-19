import ReciprocalSums.Arithmetic.IsoDual
import ReciprocalSums.SelmerCompanions.JGeom
import ReciprocalSums.Arithmetic.Geometric

/-! Compatibility with every field embedding, for use at all sites. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] [CharZero k] [CharZero L]
  [IsAlgClosed k] [IsAlgClosed L] [DecidableEq k] [DecidableEq L]
  {m D : k} {n U : L} (hm : m≠0) (hl : m≠1) (hd : D= -1)
  (hn : n≠0) (ho : n≠1) (hu : U= -1)
  (f : k →+* L) (h : f m=n) (g : f D=U)

theorem forward_map (P : Points m) :
    ReciprocalSums.SelmerCompanions.onPoints f h g (forward hm hl hd P) =
      forward hn ho hu (ReciprocalSums.Selmer.onPoints f h P) := by
  change ReciprocalSums.SelmerCompanions.onPoints f h g (phi hm hl hd P) =
    phi hn ho hu (ReciprocalSums.Selmer.onPoints f h P)
  cases P with
  | zero => rfl
  | some x y j =>
    by_cases hx : x=0
    · subst x
      rw [at_root,ReciprocalSums.Selmer.onPoints_some,ReciprocalSums.SelmerCompanions.onPoints_zero]
      simp [phi]
    have hx' : f x≠0 := fun e => hx (f.injective (e.trans (map_zero f).symm))
    rw [at_some hm hl hd j hx,ReciprocalSums.Selmer.onPoints_some,ReciprocalSums.SelmerCompanions.onPoints_some,
      at_some hn ho hu _ hx',Affine.Point.some.injEq]
    simp [X,Y,h]

theorem reverse_map (P : ReciprocalSums.SelmerCompanions.Points m D) :
    ReciprocalSums.Selmer.onPoints f h (reverse hm hl hd P) =
      reverse hn ho hu (ReciprocalSums.SelmerCompanions.onPoints f h g P) :=
  reverse_compatible hm hl hd hn ho hu (ReciprocalSums.Selmer.pointHom f h) (ReciprocalSums.SelmerCompanions.pointHom f h g)
    (forward_map hm hl hd hn ho hu f h g) P

end ReciprocalSums.IsogenyArithmetic
