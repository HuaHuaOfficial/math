import AstraIsoDual
import AstraJGeom
import AstraGeometric

/-! Compatibility with every field embedding, for use at all sites. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraIso
open DotsCurve WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] [CharZero k] [CharZero L]
  [IsAlgClosed k] [IsAlgClosed L] [DecidableEq k] [DecidableEq L]
  {m D : k} {n U : L} (hm : m≠0) (hl : m≠1) (hd : D= -1)
  (hn : n≠0) (ho : n≠1) (hu : U= -1)
  (f : k →+* L) (h : f m=n) (g : f D=U)

theorem forward_map (P : Points m) :
    AstraJ.onPoints f h g (forward hm hl hd P) =
      forward hn ho hu (AstraSelmer.onPoints f h P) := by
  change AstraJ.onPoints f h g (phi hm hl hd P) =
    phi hn ho hu (AstraSelmer.onPoints f h P)
  cases P with
  | zero => rfl
  | some x y j =>
    by_cases hx : x=0
    · subst x
      rw [at_root,AstraSelmer.onPoints_some,AstraJ.onPoints_zero]
      simp [phi]
    have hx' : f x≠0 := fun e => hx (f.injective (e.trans (map_zero f).symm))
    rw [at_some hm hl hd j hx,AstraSelmer.onPoints_some,AstraJ.onPoints_some,
      at_some hn ho hu _ hx',Affine.Point.some.injEq]
    simp [X,Y,h]

theorem reverse_map (P : AstraJ.Points m D) :
    AstraSelmer.onPoints f h (reverse hm hl hd P) =
      reverse hn ho hu (AstraJ.onPoints f h g P) :=
  reverse_compatible hm hl hd hn ho hu (AstraSelmer.pointHom f h) (AstraJ.pointHom f h g)
    (forward_map hm hl hd hn ho hu f h g) P

end G5.AstraIso
#print axioms G5.AstraIso.forward_map
#print axioms G5.AstraIso.reverse_map

