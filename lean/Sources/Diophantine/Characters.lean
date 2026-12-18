import DotsCircleRoots

/-! Genuine Mathlib Pontryagin dual: continuous circle-valued characters.
The ℤ₂ action is by precomposition on S, not by an arbitrary choice
of generators of the character group. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {S : Type} [AddCommGroup S] [TopologicalSpace S] [DiscreteTopology S]

abbrev Characters (S : Type) [AddCommGroup S] [TopologicalSpace S] :=
  Additive (PontryaginDual (Multiplicative S))

def evaluateChar (χ : Characters S) : S →+ Additive Circle where
  toFun x := Additive.ofMul (χ.toMul (Multiplicative.ofAdd x))
  map_zero' := map_one χ.toMul
  map_add' x y := map_mul χ.toMul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

def mkChar (f : S →+ Additive Circle) : Characters S :=
  Additive.ofMul (show PontryaginDual (Multiplicative S) from
    (⟨AddMonoidHom.toMultiplicative f,continuous_of_discreteTopology⟩ :
      Multiplicative S →ₜ* Circle))

omit [DiscreteTopology S] in
theorem char_ext {χ ψ : Characters S} (h : ∀ x, evaluateChar χ x=evaluateChar ψ x) :
    χ=ψ :=
  Additive.toMul.injective (PontryaginDual.ext fun x => h x.toAdd)

def rootValued (hp : TwoPrimary S) (χ : Characters S) : S →+ TwoRoots :=
  (evaluateChar χ).codRestrict TwoRoots (by
    intro x
    obtain ⟨n,hn⟩ := hp x
    exact mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hn,map_zero]⟩)

def charactersEquiv (hp : TwoPrimary S) : Characters S ≃+ DualTwo S where
  toFun χ := dyadicRoots.symm.toAddMonoidHom.comp (rootValued hp χ)
  invFun f := mkChar (TwoRoots.subtype.comp (dyadicRoots.toAddMonoidHom.comp f))
  left_inv χ := by
    apply char_ext
    intro x
    exact congrArg Subtype.val (dyadicRoots.apply_symm_apply (rootValued hp χ x))
  right_inv f := AddMonoidHom.ext (fun x => dyadicRoots.symm_apply_apply (f x))
  map_add' χ ψ := AddMonoidHom.ext (fun x =>
    map_add dyadicRoots.symm (rootValued hp χ x) (rootValued hp ψ x))

variable [Module ℤ_[2] S]

scoped instance charModule : Module ℤ_[2] (Characters S) where
  smul a χ := mkChar ((evaluateChar χ).comp (a • AddMonoidHom.id S))
  one_smul χ := char_ext fun x => congrArg (evaluateChar χ) (one_smul ℤ_[2] x)
  mul_smul a b χ := char_ext fun x => congrArg (evaluateChar χ)
    ((mul_smul a b x).trans (smul_comm a b x))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b χ := char_ext fun x =>
    (congrArg (evaluateChar χ) (add_smul a b x)).trans (map_add _ _ _)
  zero_smul χ := char_ext fun x =>
    (congrArg (evaluateChar χ) (zero_smul ℤ_[2] x)).trans (map_zero _)

theorem char_smul (a : ℤ_[2]) (χ : Characters S) (x : S) :
    (a • χ).toMul (Multiplicative.ofAdd x)=χ.toMul (Multiplicative.ofAdd (a • x)) := rfl

def charactersLinear (hp : TwoPrimary S) : Characters S ≃ₗ[ℤ_[2]] DualTwo S :=
  (charactersEquiv hp).toLinearEquiv (fun a χ => AddMonoidHom.ext fun x =>
    linear_on_primary hp (charactersEquiv hp χ) a x)

def charactersToContinuous (hp : TwoPrimary S) :
    Characters S ≃ₗ[ℤ_[2]] (S →L[ℤ_[2]] DyadicModule) :=
  (charactersLinear hp).trans (continuousDualEquiv hp).symm

theorem character_formula (hp : TwoPrimary S) (χ : Characters S) (x : S) :
    (dyadicRoots (charactersToContinuous hp χ x)).val.toMul=
      χ.toMul (Multiplicative.ofAdd x) :=
  congrArg Subtype.val (dyadicRoots.apply_symm_apply (rootValued hp χ x))

end DotsCurve
#print axioms DotsCurve.charactersEquiv
#print axioms DotsCurve.char_smul
#print axioms DotsCurve.charactersToContinuous
#print axioms DotsCurve.character_formula
