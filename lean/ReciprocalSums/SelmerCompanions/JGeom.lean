import ReciprocalSums.SelmerCompanions.JModel
import ReciprocalSums.Arithmetic.Quadratic

/-!
# Absolute Galois action on the nonsplit cubic and all its twists
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] {m D : k} {n U : L}

theorem model_map (f : k →+* L) (h : f m = n) (g : f D = U) : (J m D).map f = J n U := by
  ext <;> simp [J,h,g,map_ofNat]

theorem nonsingular_map (f : k →+* L) (h : f m = n) (g : f D = U) (x y : k) :
    (J n U).Nonsingular (f x) (f y) ↔ (J m D).Nonsingular x y := by
  rw [←model_map f h g,Affine.map_nonsingular _ f.injective]

def onPoints (f : k →+* L) (h : f m = n) (g : f D = U) : Points m D → Points n U
  | .zero => .zero
  | .some _ _ hx => .some _ _ ((nonsingular_map f h g _ _).mpr hx)

@[simp] theorem onPoints_zero (f : k →+* L) (h : f m = n) (g : f D = U) :
    onPoints f h g 0 = 0 := rfl
@[simp] theorem onPoints_some (f : k →+* L) (h : f m = n) (g : f D = U)
    {x y : k} (hx : (J m D).Nonsingular x y) :
    onPoints f h g (.some x y hx) = .some (f x) (f y) ((nonsingular_map f h g _ _).mpr hx) := rfl

theorem onPoints_injective (f : k →+* L) (h : f m = n) (g : f D = U) :
    Function.Injective (onPoints f h g) := by
  rintro (_ | ⟨x,y,hx⟩) (_ | ⟨u,v,hu⟩) he
  · rfl
  · cases he
  · cases he
  simp only [onPoints_some,Affine.Point.some.injEq] at he ⊢
  exact ⟨f.injective he.1,f.injective he.2⟩

section Group
variable [DecidableEq k] [DecidableEq L]
theorem onPoints_add (f : k →+* L) (h : f m = n) (g : f D = U) (P Q : Points m D) :
    onPoints f h g (P+Q) = onPoints f h g P + onPoints f h g Q := by
  cases P with
  | zero => rfl
  | some x y hx =>
    cases Q with
    | zero => rfl
    | some u v hu =>
      by_cases hz : x=u ∧ y=(J m D).negY u v
      · rw [Affine.Point.add_of_Y_eq hz.1 hz.2,onPoints_zero,onPoints_some,onPoints_some]
        exact (Affine.Point.add_of_Y_eq (congrArg f hz.1)
          (by rw [hz.2,neg_y,neg_y,map_neg])).symm
      have hn : ¬(f x=f u ∧ f y=(J n U).negY (f u) (f v)) := by
        rintro ⟨he,he'⟩
        rw [neg_y,←map_neg] at he'
        exact hz ⟨f.injective he,by rw [neg_y]; exact f.injective he'⟩
      rw [Affine.Point.add_some hz,onPoints_some,onPoints_some,onPoints_some,
        Affine.Point.add_some hn,Affine.Point.some.injEq]
      rw [←model_map f h g,Affine.map_slope,Affine.map_addX,Affine.map_addY]
      exact ⟨rfl,rfl⟩

def pointHom (f : k →+* L) (h : f m = n) (g : f D = U) : Points m D →+ Points n U where
  toFun := onPoints f h g
  map_zero' := rfl
  map_add' := onPoints_add f h g
end Group

abbrev Geom (m D : k) := Points (ι k m) (ι k D)
def base (m D : k) : Points m D → Geom m D := onPoints (ι k) rfl rfl
def act (m D : k) (σ : Γ k) : Geom m D → Geom m D :=
  onPoints σ.toRingHom (σ.commutes m) (σ.commutes D)

theorem act_ns (σ : Γ k) {x y : Ω k} (hx : (J (ι k m) (ι k D)).Nonsingular x y) :
    (J (ι k m) (ι k D)).Nonsingular (σ x) (σ y) :=
  (nonsingular_map σ.toRingHom (m:=ι k m) (n:=ι k m) (σ.commutes m) (σ.commutes D) x y).mpr hx

@[simp] theorem act_some (σ : Γ k) {x y : Ω k} (hx : (J (ι k m) (ι k D)).Nonsingular x y) :
    act m D σ (.some x y hx) = .some (σ x) (σ y) (act_ns σ hx) := rfl

@[simp] theorem act_zero (σ : Γ k) : act m D σ 0 = 0 := rfl

theorem act_base (σ : Γ k) (P : Points m D) : act m D σ (base m D P) = base m D P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [base,onPoints_some,act_some,Affine.Point.some.injEq]
    exact ⟨σ.commutes x,σ.commutes y⟩

theorem act_one (P : Geom m D) : act m D 1 P = P := by cases P <;> rfl
theorem act_mul (σ τ : Γ k) (P : Geom m D) : act m D (σ*τ) P = act m D σ (act m D τ P) := by
  cases P <;> rfl

theorem act_add [DecidableEq (Ω k)] (σ : Γ k) (P Q : Geom m D) :
    act m D σ (P+Q) = act m D σ P + act m D σ Q :=
  onPoints_add _ _ _ P Q

theorem act_fixed [CharZero k] (P : Geom m D) :
    (∀ σ : Γ k, act m D σ P = P) ↔ ∃ Q : Points m D, base m D Q = P := by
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
    exact ⟨.some u v ((nonsingular_map (ι k) (m:=m) (D:=D) rfl rfl u v).mp hx),rfl⟩

end ReciprocalSums.SelmerCompanions
