import DotsCovariant

/-! CP106. Functoriality when the source group of Selmer classes changes.
A uniformly bounded kernel is enough; the comparison need not be an
integral isomorphism. Base change uses flatness, not an implicit exactness. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Module
open scoped TensorProduct Classical
variable {S T : Type} [AddCommGroup S] [AddCommGroup T] [Module ℤ_[2] S] [Module ℤ_[2] T]

def tateMap (f : S →+ T) : Tate S →ₗ[ℤ_[2]] Tate T where
  toFun a := f.comp a
  map_add' a b := AddMonoidHom.ext fun x => map_add f _ _
  map_smul' c a := by
    apply AddMonoidHom.ext
    intro x
    change f (c • a x)=c • f (a x)
    rw [←linear_on_primary module_primary a c x]
    exact linear_on_primary module_primary (f.comp a) c x

theorem tateMap_injective (f : S →+ T) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, f x = 0 → n • x = 0) :
    Function.Injective (tateMap f) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  ext x
  obtain ⟨y,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr hn) x
  rw [Nat.cast_smul_eq_nsmul,map_nsmul]
  exact h _ (congrArg (fun a : Tate T => a y) hg)

variable (F : Type*) [Field F] [Algebra ℤ_[2] F]

def rationalMap (f : S →+ T) : RationalTate F S →ₗ[F] RationalTate F T :=
  (tateMap f).baseChange F

theorem rationalMap_tmul (f : S →+ T) (a : F) (g : Tate S) :
    rationalMap F f (a ⊗ₜ[ℤ_[2]] g) = a ⊗ₜ[ℤ_[2]] (f.comp g) :=
  LinearMap.baseChange_tmul (tateMap f) a g

theorem rationalMap_injective [Module.Flat ℤ_[2] F] (f : S →+ T) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, f x = 0 → n • x = 0) :
    Function.Injective (rationalMap F f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M:=F) (tateMap f)
    (tateMap_injective f hn h)

theorem rationalMap_bound [Module.Flat ℤ_[2] F] {m : ℚ} {K : ℕ} {ε : ℚ}
    (s : Sample K ε m) (f : S →+ SelInf m) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, f x = 0 → n • x = 0) :
    FiniteDimensional F (RationalTate F S) ∧ finrank F (RationalTate F S) ≤ 1 := by
  obtain ⟨hf,-,hr⟩ := sample_rational_tate F s
  have hi := rationalMap_injective F f hn h
  exact ⟨Module.Finite.of_injective (rationalMap F f) hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hr⟩

end DotsCurve.Center
#print axioms DotsCurve.Center.tateMap_injective
#print axioms DotsCurve.Center.rationalMap_injective
#print axioms DotsCurve.Center.rationalMap_bound
