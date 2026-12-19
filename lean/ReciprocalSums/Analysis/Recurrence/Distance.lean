import ReciprocalSums.Analysis.Recurrence.Symbol
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1800000

open VectorPolynomial

theorem coordinates {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (ψ : V →ₗ[ℚ] ℚ) (z : ι → ℤ) (hz : ∀ i, ψ (b i) = z i)
    (x : ℝ ⊗[ℚ] V) :
    realifyFunctional ψ x = ∑ i, ((b.baseChange ℝ).repr x i)*(z i:ℝ) := by
  conv_lhs => rw [←(b.baseChange ℝ).sum_repr x]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Basis.baseChange_apply,realifyFunctional_tmul,hz]
  simp

theorem near {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    {k : ℕ} (hh : Horizontal (F.associatedGradedBasis c w hF) w W k ψ)
    (hs : 1 ≤ s) {Q : ℝ}
    (hψ : ∀ i, ∃ z : ℤ, ψ (F.associatedGradedBasis c w hF i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Q)
    {X : Sym F} {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ}
    (hx : F.SymbolFactorizationIn c w hF T X B m W) (α : Unit →₀ ℕ) :
    ∃ a : ℤ,
      |(m:ℝ) * realifyFunctional ψ (coefficients (poly F c w hF X) α) - a| ≤
        m * ((Fintype.card ι:ℝ) * (Real.exp B / monomialScale T α * Q)) := by
  classical
  obtain ⟨E,P,R,rfl,hE,hR,hP⟩ := hx
  let b := F.associatedGradedBasis c w hF
  let x := coefficients (poly F c w hF E) α
  let y := coefficients (poly F c w hF R) α
  choose z hz hb using hψ
  obtain ⟨v,hv⟩ := F.realGradedSymbolPolynomial_rational_coefficients c w hF _ m R hR
  have hgrid (i : ι) : (v (α,i):ℝ) = (m:ℝ)*((b.baseChange ℝ).repr y i) := congrFun hv (α,i)
  have hrat : (m:ℝ) * realifyFunctional ψ y = ((∑ i, v (α,i) * z i : ℤ) : ℝ) := by
    rw [coordinates b ψ z hz,Finset.mul_sum,Int.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul,hgrid,mul_assoc]
  refine ⟨∑ i, v (α,i) * z i,?_⟩
  rw [factor_coeff F c w hF W ψ hh hs E P R hP α,mul_add,hrat,add_sub_cancel_right,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg m)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [coordinates b ψ z hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, Real.exp B / monomialScale T α * Q := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have he := F.realGradedSymbolPolynomial_slow_coefficients c w hF _ T hT
        (Real.exp_pos B).le E hE α i
      have hi : |(z i:ℝ)| ≤ Q := by simpa using hb i
      exact mul_le_mul he hi (abs_nonneg _) ((abs_nonneg _).trans he)
    _ = _ := by simp
end ReciprocalSums.JointRecurrence
