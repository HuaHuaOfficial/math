import AstraHRes

/-!
# Base change and Galois action for arbitrary rational Weierstrass models

The affine point type includes the point at infinity.  This module works for
any coefficient tuple.  Ellipticity is imposed explicitly at the literature
statement.  A presentation below merely chooses notation for the coefficients
after base change.  It is inhabited and subsingleton for every model.
-/
noncomputable section
namespace G5.CTSk
open WeierstrassCurve AstraSelmer
open scoped Classical

section Points
variable {k L : Type} [Field k] [Field L] {A : Affine k} {B : Affine L}
    (f : k →+* L)

theorem nonsingular (x y : k) (h : A.map f = B) :
    B.Nonsingular (f x) (f y) ↔ A.Nonsingular x y := by
  rw [← h,Affine.map_nonsingular _ f.injective]

def onPoints (f : k →+* L) (h : A.map f = B) : A.Point → B.Point
  | .zero => .zero
  | .some _ _ hx => .some _ _ ((nonsingular f _ _ h).mpr hx)

@[simp] theorem onPoints_zero (h : A.map f = B) :
    onPoints f h 0 = 0 := rfl

@[simp] theorem onPoints_some (h : A.map f = B)
    {x y : k} (hx : A.Nonsingular x y) :
    onPoints f h (.some x y hx) = .some (f x) (f y) ((nonsingular f _ _ h).mpr hx) := rfl

theorem onPoints_add [DecidableEq k] [DecidableEq L] (h : A.map f = B) (P Q : A.Point) :
    onPoints f h (P+Q) = onPoints f h P + onPoints f h Q := by
  subst B
  cases P with
  | zero => rfl
  | some x y hx =>
    cases Q with
    | zero => rfl
    | some u v hu =>
      by_cases hz : x=u ∧ y=A.negY u v
      · rw [Affine.Point.add_of_Y_eq hz.1 hz.2,onPoints_zero,onPoints_some,onPoints_some]
        exact (Affine.Point.add_of_Y_eq (congrArg f hz.1)
          (by rw [hz.2,Affine.map_negY])).symm
      have hn : ¬(f x=f u ∧ f y=(A.map f).negY (f u) (f v)) := by
        rintro ⟨he,he'⟩
        rw [Affine.map_negY] at he'
        exact hz ⟨f.injective he,f.injective he'⟩
      rw [Affine.Point.add_some hz,onPoints_some,onPoints_some,onPoints_some,
        Affine.Point.add_some hn,Affine.Point.some.injEq]
      rw [Affine.map_slope,Affine.map_addX,Affine.map_addY]
      exact ⟨rfl,rfl⟩

def pointHom [DecidableEq k] [DecidableEq L] (h : A.map f = B) : A.Point →+ B.Point where
  toFun := onPoints f h
  map_zero' := rfl
  map_add' := onPoints_add f h

end Points

/-- A choice of notation for the same equation over the global and
local algebraic closures. There are no hypotheses on rational points. -/
structure Presentation (W : Affine ℚ) where
  globalCurve : Affine (Ω ℚ)
  global_eq : W.map (ι ℚ) = globalCurve
  localCurve : ∀ (k : Type) [Field k] [CharZero k], Affine (Ω k)
  local_eq : ∀ (k : Type) [Field k] [CharZero k],
    W.map ((ι k).comp (Rat.castHom k)) = localCurve k

variable {W : Affine ℚ}
def canonical (W : Affine ℚ) : Presentation W where
  globalCurve := W.map (ι ℚ)
  global_eq := rfl
  localCurve k _ _ := W.map ((ι k).comp (Rat.castHom k))
  local_eq _ _ _ := rfl

theorem canonical_eq (P : Presentation W) : canonical W = P := by
  rcases P with ⟨V,h,U,g⟩
  subst V
  have eq : (fun (k : Type) [Field k] [CharZero k] =>
      W.map ((ι k).comp (Rat.castHom k))) = U := by
    funext k _ _
    exact g k
  subst U
  rfl

instance : Unique (Presentation W) where
  default := canonical W
  uniq P := (canonical_eq P).symm

variable (P : Presentation W)
abbrev Stable {k : Type} [Field k] (V : Affine (Ω k)) : Prop :=
  ∀ σ : Γ k, V.map σ.toRingHom = V

theorem global_stable : Stable P.globalCurve := by
  intro σ
  rw [← P.global_eq]
  ext <;> exact σ.commutes _

theorem local_stable (k : Type) [Field k] [CharZero k] :
    Stable (k:=k) (P.localCurve k) := by
  intro σ
  rw [← P.local_eq k]
  ext <;> exact σ.commutes _

theorem over_local (k : Type) [Field k] [CharZero k] :
    P.globalCurve.map (closureMap (Rat.castHom k)) = P.localCurve k := by
  rw [← P.global_eq, ← P.local_eq k]
  ext <;> exact over_base (Rat.castHom k) _

def legendre (m : ℚ) : Presentation (DotsCurve.E m) where
  globalCurve := DotsCurve.E (ι ℚ m)
  global_eq := AstraSelmer.model_map (ι ℚ) rfl
  localCurve k _ _ := DotsCurve.E (ι k ((Rat.castHom k) m))
  local_eq k _ _ := AstraSelmer.model_map ((ι k).comp (Rat.castHom k)) rfl

end G5.CTSk
#print axioms G5.CTSk.onPoints_add
#print axioms G5.CTSk.canonical_eq
#print axioms G5.CTSk.over_local
#print axioms G5.CTSk.legendre
