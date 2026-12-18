import AstraHOne
import AstraRestriction

/-!
# Continuous H¹ restriction, including the map on the coefficient module

Both maps are induced by the same embedding of algebraic closures as
Mathlib's restriction map of absolute Galois groups.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve WeierstrassCurve Filter
open scoped Classical Topology
variable {k L : Type} [Field k] [Field L] (f : k →+* L) {m : k}

def closureMap : Ω k →+* Ω L := Classical.choose (compatible f)
theorem over_base (m : k) : closureMap f (ι k m) = ι L (f m) :=
  (Classical.choose_spec (compatible f)).1 m
theorem over_act (σ : Γ L) (x : Ω k) : closureMap f ((resGal f σ) x) = σ (closureMap f x) :=
  (Classical.choose_spec (compatible f)).2 σ x

def mapGeom (m : k) : Geom m →+ Geom (f m) := pointHom (closureMap f) (over_base f m)

theorem mapGeom_some {x y : Ω k} (h : (E (ι k m)).Nonsingular x y) :
    mapGeom f m (.some x y h) =
      .some (closureMap f x) (closureMap f y) ((nonsingular_map (closureMap f) (over_base f m) x y).mpr h) := rfl

theorem mapGeom_act (σ : Γ L) (P : Geom m) :
    mapGeom f m (act m (resGal f σ) P) = act (f m) σ (mapGeom f m P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [act_some,mapGeom_some,mapGeom_some,act_some,Affine.Point.some.injEq]
    exact ⟨over_act f σ x,over_act f σ y⟩

def resZ (m : k) : ZOne m →+ ZOne (f m) where
  toFun z := ⟨fun σ => mapGeom f m (z.val (resGal f σ)),by
    constructor
    · intro σ τ
      dsimp only
      rw [map_mul,cocycle,map_add,mapGeom_act]
    have ht : Tendsto (resGal f) (𝓝 1) (𝓝 1) := by
      have hcont : Continuous (resGal f) := (resGal f).continuous
      simpa only [ContinuousAt,map_one] using hcont.continuousAt (x:=1)
    filter_upwards [ht.eventually (continuous_near_one z)] with σ hz
    exact (congrArg (mapGeom f m) hz).trans (map_zero _)
    ⟩
  map_zero' := Subtype.ext (funext fun σ => map_zero _)
  map_add' z w := Subtype.ext (funext fun σ => map_add (mapGeom f m) _ _)

theorem resZ_apply (z : ZOne m) (σ : Γ L) :
    (resZ f m z).val σ = mapGeom f m (z.val (resGal f σ)) := rfl

theorem resZ_boundary (P : Geom m) :
    resZ f m (boundary m P) = boundary (f m) (mapGeom f m P) := by
  apply Subtype.ext
  funext σ
  rw [resZ_apply,boundary_apply,boundary_apply,map_sub,mapGeom_act]

def resH (m : k) : HOne m →+ HOne (f m) :=
  QuotientAddGroup.map _ _ (resZ f m) (by
    rintro z ⟨P,rfl⟩
    exact ⟨mapGeom f m P,(resZ_boundary f P).symm⟩)

theorem resH_cl (z : ZOne m) : resH f m (cl m z) = cl (f m) (resZ f m z) := rfl

end AstraSelmer
#print axioms AstraSelmer.mapGeom_act
#print axioms AstraSelmer.resZ_boundary
#print axioms AstraSelmer.resH
