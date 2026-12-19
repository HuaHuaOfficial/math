import ReciprocalSums.SelmerCompanions.JHOne
import ReciprocalSums.Arithmetic.Restriction

/-!
# Continuous H¹ restriction, including the map on the coefficient module

Both maps are induced by the same embedding of algebraic closures as
Mathlib's restriction map of absolute Galois groups.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer WeierstrassCurve Filter
open scoped Classical Topology
variable {k L : Type} [Field k] [Field L] (f : k →+* L) {m D : k}

def closureMap : Ω k →+* Ω L := Classical.choose (compatible f)
theorem over_base (m : k) : closureMap f (ι k m) = ι L (f m) :=
  (Classical.choose_spec (compatible f)).1 m
theorem over_act (σ : Γ L) (x : Ω k) : closureMap f ((resGal f σ) x) = σ (closureMap f x) :=
  (Classical.choose_spec (compatible f)).2 σ x

def mapGeom (m D : k) : Geom m D →+ Geom (f m) (f D) := pointHom (closureMap f) (over_base f m) (over_base f D)

theorem mapGeom_some {x y : Ω k} (h : (J (ι k m) (ι k D)).Nonsingular x y) :
    mapGeom f m D (.some x y h) =
      .some (closureMap f x) (closureMap f y) ((nonsingular_map (closureMap f) (over_base f m) (over_base f D) x y).mpr h) := rfl

theorem mapGeom_act (σ : Γ L) (P : Geom m D) :
    mapGeom f m D (act m D (resGal f σ) P) = act (f m) (f D) σ (mapGeom f m D P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [act_some,mapGeom_some,mapGeom_some,act_some,Affine.Point.some.injEq]
    exact ⟨over_act f σ x,over_act f σ y⟩

def resZ (m D : k) : ZOne m D →+ ZOne (f m) (f D) where
  toFun z := ⟨fun σ => mapGeom f m D (z.val (resGal f σ)),by
    constructor
    · intro σ τ
      dsimp only
      rw [map_mul,cocycle,map_add,mapGeom_act]
    have ht : Tendsto (resGal f) (𝓝 1) (𝓝 1) := by
      have hcont : Continuous (resGal f) := (resGal f).continuous
      simpa only [ContinuousAt,map_one] using hcont.continuousAt (x:=1)
    filter_upwards [ht.eventually (continuous_near_one z)] with σ hz
    exact (congrArg (mapGeom f m D) hz).trans (map_zero _)
    ⟩
  map_zero' := Subtype.ext (funext fun σ => map_zero _)
  map_add' z w := Subtype.ext (funext fun σ => map_add (mapGeom f m D) _ _)

theorem resZ_apply (z : ZOne m D) (σ : Γ L) :
    (resZ f m D z).val σ = mapGeom f m D (z.val (resGal f σ)) := rfl

theorem resZ_boundary (P : Geom m D) :
    resZ f m D (boundary m D P) = boundary (f m) (f D) (mapGeom f m D P) := by
  apply Subtype.ext
  funext σ
  rw [resZ_apply,boundary_apply,boundary_apply,map_sub,mapGeom_act]

def resH (m D : k) : HOne m D →+ HOne (f m) (f D) :=
  QuotientAddGroup.map _ _ (resZ f m D) (by
    rintro z ⟨P,rfl⟩
    exact ⟨mapGeom f m D P,(resZ_boundary f P).symm⟩)

theorem resH_cl (z : ZOne m D) : resH f m D (cl m D z) = cl (f m) (f D) (resZ f m D z) := rfl

end ReciprocalSums.SelmerCompanions
