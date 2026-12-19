import ReciprocalSums.Analysis.Recurrence.Integral
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1800000

open VectorPolynomial
variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)

abbrev Sym := F.RealPolynomialSymbolGroup (fun _ : Unit => 1)

def poly (x : Sym F) := F.realGradedSymbolPolynomial c w hF (fun _ : Unit => 1) x.coord

theorem mul_eval (t : Unit → ℝ) (x y : Sym F) :
    eval₂ t (poly F c w hF (x*y)) = lieBCH s (eval₂ t (poly F c w hF x))
      (eval₂ t (poly F c w hF y)) := by
  let f := F.realGradedSymbolPolynomial c w hF (fun _ : Unit => 1)
  change (eval₂Lie t) (f (lieBCH s x.coord y.coord)) = _
  rw [map_lieBCH,map_lieBCH]
  rfl

theorem factor_coeff {k : ℕ} (hh : Horizontal (F.associatedGradedBasis c w hF) w W k ψ)
    (hs : 1 ≤ s) (E P R : Sym F)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra c w hF (fun _ : Unit => 1) W)) (α : Unit →₀ ℕ) :
    realifyFunctional ψ (coefficients (poly F c w hF (E*P*R)) α) =
      realifyFunctional ψ (coefficients (poly F c w hF E) α) +
      realifyFunctional ψ (coefficients (poly F c w hF R) α) := by
  have hk : W.toSubmodule ≤ LinearMap.ker ψ := fun x hx => hh.2.2.2.1 x hx
  have h : ∀ t : Unit → ℝ, eval₂ t
      (poly F c w hF (E*P*R) - (poly F c w hF E + poly F c w hF R))
      ∈ LinearMap.ker (realifyFunctional ψ) := by
    intro t
    have hz := (F.mem_real_symbolPointwiseSubalgebra_iff_values c w hF _ W _).mp hP t
    have hzero : realifyFunctional ψ (eval₂ t (poly F c w hF P)) = 0 :=
      (mem_realified_frequency_kernel_iff _ _).mp (Submodule.baseChange_mono ℝ hk hz)
    rw [LinearMap.mem_ker,map_sub,map_add,mul_eval,mul_eval,map_sub,map_add,
      realifyFunctional_lieBCH ψ hh.2.2.2.2 hs,realifyFunctional_lieBCH ψ hh.2.2.2.2 hs,hzero]
    abel
  have ha := (eval₂_mem_iff_coefficients (LinearMap.ker (realifyFunctional ψ)) _).mp h α
  rw [LinearMap.mem_ker,map_sub,map_add,Finsupp.sub_apply,Finsupp.add_apply,map_sub,map_add,
    sub_eq_zero] at ha
  exact ha

end ReciprocalSums.JointRecurrence
