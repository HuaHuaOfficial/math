import DotsCurve
import AstraQuadratic

/-!
# Absolute Galois action on the specified Legendre model
-/
noncomputable section
namespace AstraSelmer
open DotsCurve WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] {m : k} {n : L}

theorem model_map (f : k →+* L) (h : f m = n) : (E m).map f = E n := by
  ext <;> simp [E,h]

theorem nonsingular_map (f : k →+* L) (h : f m = n) (x y : k) :
    (E n).Nonsingular (f x) (f y) ↔ (E m).Nonsingular x y := by
  rw [←model_map f h,Affine.map_nonsingular _ f.injective]

def onPoints (f : k →+* L) (h : f m = n) : Points m → Points n
  | .zero => .zero
  | .some _ _ hx => .some _ _ ((nonsingular_map f h _ _).mpr hx)

@[simp] theorem onPoints_zero (f : k →+* L) (h : f m = n) :
    onPoints f h 0 = 0 := rfl
@[simp] theorem onPoints_some (f : k →+* L) (h : f m = n)
    {x y : k} (hx : (E m).Nonsingular x y) :
    onPoints f h (.some x y hx) = .some (f x) (f y) ((nonsingular_map f h _ _).mpr hx) := rfl

theorem onPoints_injective (f : k →+* L) (h : f m = n) :
    Function.Injective (onPoints f h) := by
  rintro (_ | ⟨x,y,hx⟩) (_ | ⟨u,v,hu⟩) he
  · rfl
  · cases he
  · cases he
  simp only [onPoints_some,Affine.Point.some.injEq] at he ⊢
  exact ⟨f.injective he.1,f.injective he.2⟩

section Group
variable [DecidableEq k] [DecidableEq L]
theorem onPoints_add (f : k →+* L) (h : f m = n) (P Q : Points m) :
    onPoints f h (P+Q) = onPoints f h P + onPoints f h Q := by
  cases P with
  | zero => rfl
  | some x y hx =>
    cases Q with
    | zero => rfl
    | some u v hu =>
      by_cases hz : x=u ∧ y=(E m).negY u v
      · rw [Affine.Point.add_of_Y_eq hz.1 hz.2,onPoints_zero,onPoints_some,onPoints_some]
        exact (Affine.Point.add_of_Y_eq (congrArg f hz.1)
          (by rw [hz.2,neg_y,neg_y,map_neg])).symm
      have hn : ¬(f x=f u ∧ f y=(E n).negY (f u) (f v)) := by
        rintro ⟨he,he'⟩
        rw [neg_y,←map_neg] at he'
        exact hz ⟨f.injective he,by rw [neg_y]; exact f.injective he'⟩
      rw [Affine.Point.add_some hz,onPoints_some,onPoints_some,onPoints_some,
        Affine.Point.add_some hn,Affine.Point.some.injEq]
      rw [←model_map f h,Affine.map_slope,Affine.map_addX,Affine.map_addY]
      exact ⟨rfl,rfl⟩

def pointHom (f : k →+* L) (h : f m = n) : Points m →+ Points n where
  toFun := onPoints f h
  map_zero' := rfl
  map_add' := onPoints_add f h
end Group

abbrev Geom (m : k) := Points (ι k m)
def base (m : k) : Points m → Geom m := onPoints (ι k) rfl
def act (m : k) (σ : Γ k) : Geom m → Geom m :=
  onPoints σ.toRingHom (σ.commutes m)

theorem act_ns (σ : Γ k) {x y : Ω k} (hx : (E (ι k m)).Nonsingular x y) :
    (E (ι k m)).Nonsingular (σ x) (σ y) :=
  (nonsingular_map σ.toRingHom (m:=ι k m) (n:=ι k m) (σ.commutes m) x y).mpr hx

@[simp] theorem act_some (σ : Γ k) {x y : Ω k} (hx : (E (ι k m)).Nonsingular x y) :
    act m σ (.some x y hx) = .some (σ x) (σ y) (act_ns σ hx) := rfl

@[simp] theorem act_zero (σ : Γ k) : act m σ 0 = 0 := rfl

theorem act_base (σ : Γ k) (P : Points m) : act m σ (base m P) = base m P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [base,onPoints_some,act_some,Affine.Point.some.injEq]
    exact ⟨σ.commutes x,σ.commutes y⟩

theorem act_one (P : Geom m) : act m 1 P = P := by cases P <;> rfl
theorem act_mul (σ τ : Γ k) (P : Geom m) : act m (σ*τ) P = act m σ (act m τ P) := by
  cases P <;> rfl

theorem act_add [DecidableEq (Ω k)] (σ : Γ k) (P Q : Geom m) :
    act m σ (P+Q) = act m σ P + act m σ Q :=
  onPoints_add _ _ P Q

theorem act_fixed [CharZero k] (P : Geom m) :
    (∀ σ : Γ k, act m σ P = P) ↔ ∃ Q : Points m, base m Q = P := by
  refine ⟨?_,by rintro ⟨Q,rfl⟩; exact fun σ => act_base σ Q⟩
  intro h
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    have hp (σ : Γ k) : σ x = x ∧ σ y = y := by
      have he := h σ
      rw [act_some,Affine.Point.some.injEq] at he
      exact he
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr
      (fun σ => (hp σ).1)
    obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) y).mpr
      (fun σ => (hp σ).2)
    subst x
    subst y
    exact ⟨.some u v ((nonsingular_map (ι k) (m:=m) rfl u v).mp hx),rfl⟩

theorem base_pair [DecidableEq k] [DecidableEq (Ω k)] (P : Points m) :
    pair (base m P) = (ι k (pair P).1,ι k (pair P).2) := by
  cases P with
  | zero =>
    change ((1:Ω k),1)=(ι k 1,ι k 1)
    rw [map_one]
  | some x y h =>
    simp only [base,onPoints_some,pair_some,adjusted]
    rw [←map_one (ι k),←map_sub,←map_sub]
    simp only [map_eq_zero_iff _ (ι k).injective,apply_ite (ι k)]

end AstraSelmer
#print axioms AstraSelmer.onPoints_add
#print axioms AstraSelmer.act_fixed
#print axioms AstraSelmer.base_pair
