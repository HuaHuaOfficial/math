import ReciprocalSums.Diophantine.SubfieldKummer
import ReciprocalSums.Diophantine.CenterReceiver

/-! The center comparison can be supplied directly over ker χ.
Scalar extension does not sacrifice either the Kummer point or the
trace. No Shapiro identification is left as a premise of the receiver. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.Selmer Matrix Module IsLocalRing
open scoped Classical ReciprocalSums.EllipticCurves.Center.System TensorProduct

namespace System
variable (D : System) (χ : Quad ℚ) {s : Γ ℚ}

def shapiroTate (hs : χ s ≠ 1) :
    Tate (D.paired χ).Sel ≃ₗ[ℤ_[2]] Tate (D.HSel χ) where
  toLinearMap := tateMap (D.shapiro χ)
  invFun g := (D.shapiroIso χ hs).symm.toAddMonoidHom.comp g
  left_inv f := AddMonoidHom.ext fun x => (D.shapiroIso χ hs).symm_apply_apply (f x)
  right_inv f := AddMonoidHom.ext fun x => (D.shapiroIso χ hs).apply_symm_apply (f x)

variable (F : Type*) [Field F] [Algebra ℤ_[2] F]

def shapiroRational (hs : χ s ≠ 1) :
    RationalTate F (D.paired χ).Sel ≃ₗ[F] RationalTate F (D.HSel χ) :=
  (D.shapiroTate χ hs).baseChange ℤ_[2] F _ _

theorem shapiro_tmul (hs : χ s ≠ 1) (a : F) (g : Tate (D.paired χ).Sel) :
    D.shapiroRational χ F hs (a ⊗ₜ[ℤ_[2]] g) = a ⊗ₜ[ℤ_[2]] ((D.shapiro χ).comp g) := rfl

end System

variable {m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}
  {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
  {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}

theorem Diagram.from_subgroup (hσ : χ σ ≠ 1)
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) ((ordinary m).HSel χ))
    (hj : Function.Injective j)
    (P : overQuadratic m χ) (g : Tate ((ordinary m).HSel χ))
    (hg : (ordinary m).HKummer χ P.val g)
    (b : ResidueField R)
    (he : j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)) :
    Diagram m χ := by
  let e := (ordinary m).shapiroRational χ (ResidueField R) hσ
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,n,A,u,ℓ,z,c,ha,hz,hne,hc,e.symm.toLinearMap.comp j,
    e.symm.injective.comp hj,σ,P,hσ,fun g' hg' => ⟨b,?_⟩⟩
  have eq : g = ((ordinary m).shapiro χ).comp g' := hg.unique (System.Kummer.restrict hg')
  apply e.injective
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,he,eq,map_smul]
  rfl

end ReciprocalSums.EllipticCurves.Center
