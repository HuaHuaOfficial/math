import AstraCTCohomology

/-! Restriction to completions and the Tate–Shafarevich group over ℚ. -/
noncomputable section
namespace G5.CTSk
open WeierstrassCurve AstraSelmer Filter
open scoped Classical Topology
variable {W : Affine ℚ} (P : Presentation W)
variable (k : Type) [Field k] [CharZero k]

abbrev Geometric (P : Presentation W) := P.globalCurve.Point
abbrev LocalPoints (P : Presentation W) (k : Type) [Field k] [CharZero k] := (P.localCurve k).Point

def specialize : Geometric P →+ LocalPoints P k :=
  pointHom (closureMap (Rat.castHom k)) (over_local P k)

theorem specialize_some {x y : Ω ℚ} (hx : P.globalCurve.Nonsingular x y) :
    specialize P k (.some x y hx) = .some (closureMap (Rat.castHom k) x)
      (closureMap (Rat.castHom k) y)
      ((nonsingular (closureMap (Rat.castHom k)) x y (over_local P k)).mpr hx) := rfl

theorem specialize_act (σ : Γ k) (Q : Geometric P) :
    specialize P k (act (global_stable P) (resGal (Rat.castHom k) σ) Q) =
    act (local_stable P k) σ (specialize P k Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    erw [act_some,specialize_some,specialize_some,act_some,Affine.Point.some.injEq]
    exact ⟨over_act (Rat.castHom k) σ x,over_act (Rat.castHom k) σ y⟩

def restrictZ : ZOne (global_stable P) →+ ZOne (local_stable P k) where
  toFun z := ⟨fun σ => specialize P k (z.val (resGal (Rat.castHom k) σ)),by
    constructor
    · intro σ τ
      dsimp only
      rw [map_mul,cocycle,map_add,specialize_act]
    have ht : Tendsto (resGal (Rat.castHom k)) (𝓝 1) (𝓝 1) := by
      have hcont : Continuous (resGal (Rat.castHom k)) := (resGal _).continuous
      simpa only [ContinuousAt,map_one] using hcont.continuousAt (x:=1)
    filter_upwards [ht.eventually (continuous_near_one z)] with σ hz
    exact (congrArg (specialize P k) hz).trans (map_zero _)⟩
  map_zero' := Subtype.ext (funext fun σ => map_zero _)
  map_add' z w := Subtype.ext (funext fun σ => map_add (specialize P k) _ _)

theorem restrictZ_apply (z : ZOne (global_stable P)) (σ : Γ k) :
    (restrictZ P k z).val σ = specialize P k (z.val (resGal (Rat.castHom k) σ)) := rfl

theorem restrictZ_boundary (Q : Geometric P) :
    restrictZ P k (boundary (global_stable P) Q) =
    boundary (local_stable P k) (specialize P k Q) := by
  apply Subtype.ext
  funext σ
  rw [restrictZ_apply,boundary_apply,boundary_apply,map_sub,specialize_act]

def restrictH : HOne (global_stable P) →+ HOne (local_stable P k) :=
  QuotientAddGroup.map _ _ (restrictZ P k) (by
    rintro z ⟨Q,rfl⟩
    exact ⟨specialize P k Q,(restrictZ_boundary P k Q).symm⟩)

def sha : AddSubgroup (HOne (global_stable P)) where
  carrier := {x | restrictH P ℝ x = 0 ∧
    ∀ (q : ℕ) [Fact q.Prime], restrictH P ℚ_[q] x = 0}
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨(restrictH P ℝ).ker.add_mem hx hy,fun q _ =>
      (restrictH P ℚ_[q]).ker.add_mem (fx q) (fy q)⟩
  neg_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨by rw [map_neg,hx,neg_zero],fun q _ => by rw [map_neg,fx q,neg_zero]⟩

abbrev killed (G : Type) [AddCommGroup G] (p : ℕ) :=
  (nsmulAddMonoidHom p : G →+ G).ker

def shaP (p : ℕ) : AddSubgroup (HOne (global_stable P)) :=
  sha P ⊓ killed (HOne (global_stable P)) p

end G5.CTSk
#print axioms G5.CTSk.restrictZ_boundary
#print axioms G5.CTSk.restrictH
#print axioms G5.CTSk.shaP
