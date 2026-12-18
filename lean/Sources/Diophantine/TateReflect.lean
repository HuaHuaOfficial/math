import DotsSampleImage

/-! CP192. Complex conjugation over the actual imaginary quadratic
field. Its determinant comparison holds on the full Tate tower by
conjugation, without invoking a cyclotomic determinant formula. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraTate
open scoped Classical ComplexConjugate
variable {χ : Quad ℚ} {p : ℕ} {m : ℚ}

theorem reflect_exists (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ) :
    ∃ τ : Γ ℚ, τ^2=1 ∧ χ τ = -1 := by
  let e : Ω ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra (Ω ℚ) ℂ := e.toAlgebra
  let τ := (Complex.conjAe.restrictScalars ℚ).restrictNormal (Ω ℚ)
  have he (z : Ω ℚ) : e (τ z)=conj (e z) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) (Ω ℚ) z
  refine ⟨τ,?_,?_⟩
  · apply AlgEquiv.ext
    intro z
    apply e.injective
    change e ((τ^2) z) = e ((1 : Γ ℚ) z)
    rw [pow_two,AlgEquiv.mul_apply,he,he]
    simp
  · apply (Int.units_eq_one_or (χ τ)).resolve_left
    intro h
    obtain ⟨r,_,hr,hr'⟩ := hχ
    have ht : conj (e r) = e r := by rw [←he,hr',h,AstraSelmer.sign_one,one_mul]
    have hs : ((Complex.normSq (e r) : ℝ):ℂ) = ((-(p:ℝ)):ℂ) := by
      rw [←Complex.mul_conj,ht,←pow_two,←map_pow,hr,e.commutes]
      simp
    have hf := Complex.normSq_nonneg (e r)
    rw [Complex.ofReal_inj.mp hs] at hf
    exact (not_le_of_gt (neg_neg_of_pos (by exact_mod_cast hp : (0:ℝ)<p))) hf

def reflect (χ : Quad ℚ) (τ : Γ ℚ) : cutGroup χ ≃* cutGroup χ :=
  MulAut.conjNormal τ

theorem reflect_val (τ : Γ ℚ) (g : cutGroup χ) :
    (reflect χ τ g).val = τ*g.val*τ⁻¹ := MulAut.conjNormal_apply _ _

theorem reflect_twice {τ : Γ ℚ} (hτ : τ^2=1) (χ : Quad ℚ) :
    Function.Involutive (reflect χ τ) := by
  intro g
  apply Subtype.ext
  rw [reflect_val,reflect_val]
  calc
    _ = τ^2 * g.val * (τ^2)⁻¹ := by rw [pow_two,mul_inv_rev];simp only [mul_assoc]
    _ = g.val := by rw [hτ,one_mul,inv_one,mul_one]

theorem reflect_det (U : Axes (Geom m)) (τ : Γ ℚ) (g : cutGroup χ) :
    (overCut U χ g).det=(overCut U χ (reflect χ τ g)).det := by
  let f := Matrix.detMonoidHom.comp (action U)
  change f g.val = f (reflect χ τ g).val
  rw [reflect_val,map_mul,map_mul,mul_comm (f τ),mul_assoc,←map_mul,
    mul_inv_cancel,map_one,mul_one]

theorem reflect_one (U : Axes (Geom m)) (τ : Γ ℚ) (g : cutGroup χ)
    (he : overCut U χ g=1) : overCut U χ (reflect χ τ g)=1 := by
  change action U g.val=1 at he
  change action U (reflect χ τ g).val=1
  rw [reflect_val,map_mul,map_mul,he,mul_one,←map_mul,mul_inv_cancel,map_one]

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.reflect_exists
#print axioms DotsCurve.TateImage.reflect_det