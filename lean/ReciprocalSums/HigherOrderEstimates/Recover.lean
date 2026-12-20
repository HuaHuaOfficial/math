import ReciprocalSums.HigherOrderEstimates.Pair
import ReciprocalSums.HigherOrderEstimates.Fix

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.ReturnTimes ReciprocalSums.StrictRecurrence ReciprocalSums.Analysis.Factorization
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800


section Recover

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem scale_eq (j k : ℕ) :
    monomialScale (fun _ : Unit => (2:ℝ)^j) (atGrade k) = (2:ℝ)^(j*k) := by
  simp [monomialScale,atGrade,Finsupp.prod_single_index,pow_mul]

theorem shell_identity (m n j k : ℕ) (B Q : ℝ) :
    (m:ℝ) * ((n:ℝ) * (Real.exp B / monomialScale (fun _ : Unit => (2:ℝ)^j) (atGrade k) * Q)) =
      budget m n B Q / (2:ℝ)^(j*k) := by
  rw [scale_eq]
  unfold budget
  ring

/-- Reconstruct the lower-grade lock of both outer factors from that of
their product. One shell inequality, measured at grade one, works for all
positive lower grades. No choice or refinement of the point set occurs. -/
theorem recover {m j k r : ℕ} {Q B : ℝ} {χ : Fin r → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 0 < m) (hQ : 0 ≤ Q)
    (hrows : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ Q)
    (hsmall : budget m (Fintype.card ι) B Q / (2:ℝ)^j < 1)
    (E P R : Sym F)
    (hE : F.SymbolSlowBound b w hf (fun _ => 1) (fun _ => (2:ℝ)^j) (Real.exp B) E)
    (hR : F.SymbolRationalGrid b w hf (fun _ => 1) m R)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b w hf (fun _ : Unit => 1) W))
    (hX : Good F b w hf W k (E*P*R)) :
    Good F b w hf W k E ∧ Good F b w hf W k R := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 1 ≤ k
    · obtain ⟨he,hr⟩ := ih hk' (fun i hi => hX i (by omega))
      apply advance F b w hf W hs hrows (fun _ => by positivity : ∀ _ : Unit, 0 < (2:ℝ)^j)
        hm E P R he hr hE hR hP
      · rw [ReciprocalSums.Analysis.Factorization.grade_eq]
        exact hX k (by omega)
      · rw [shell_identity]
        refine lt_of_le_of_lt ?_ hsmall
        exact div_le_div_of_nonneg_left (by unfold budget; positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right j hk'))
    · have ha : ∀ i, w i < k+1 → F.associatedGradedBasis b w hf i ∈ W := by
        intro i hi
        have hw := F.adaptedBasis_weight_pos b w hf i
        omega
      exact ⟨initial F b w hf W ha E, initial F b w hf W ha R⟩

theorem near_good {m j k r : ℕ} {Q B : ℝ} {χ : Fin r → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 0 < m) (hQ : 0 ≤ Q)
    (hrows : Rows (F.associatedGradedBasis b w hf) W.toSubmodule χ Q)
    (hsmall : budget m (Fintype.card ι) B Q / (2:ℝ)^j < 1)
    {X : Sym F} (hX : Good F b w hf W k X)
    (hfac : F.SymbolFactorizationIn b w hf (fun _ : Unit => (2:ℝ)^j) X B m W)
    (i : Fin r) :
    ∃ a : ℤ, |(m:ℝ)*realifyFunctional (χ i) (coefficients (poly F b w hf X) (atGrade k)) - a| ≤
      budget m (Fintype.card ι) B Q / (2:ℝ)^(j*k) := by
  obtain ⟨E,P,R,rfl,hE,hR,hP⟩ := hfac
  obtain ⟨he,hr⟩ := recover F b w hf W hs hk hm hQ hrows hsmall E P R hE hR hP hX
  rw [← shell_identity]
  exact near_row F b w hf W (χ i) (fun x hx => (hrows.2.2.1 x).mp hx i)
    hs (hrows.2.1 i) (fun _ => by positivity : ∀ _ : Unit, 0 < (2:ℝ)^j)
    E P R he hr hE hR hP

end Recover
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


/-- For an arbitrary corrected one-factor symbol, reuse the original S and
density. The density parameter B does not have to grow when the outer
factor budget B' grows. -/
theorem corrected_common {H j k r m : ℕ} {B B' Qrow : ℝ} {S : Pairs}
    {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {X : Sym D.filtration}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 0 < m) (hr : 0 ≤ Qrow)
    (hrows : Rows ((pairF D).associatedGradedBasis c ν hc) W.toSubmodule χ Qrow)
    (hsmall : budget m (Fintype.card ι) B' Qrow / (2:ℝ)^j < 1)
    (hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j))
    (hd : ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ))
    (hX : Good D.filtration D.basis w hf (pull D W) k X)
    (hfac : ∀ z ∈ S, (pairF D).SymbolFactorizationIn c ν hc (fun _ : Unit => (2:ℝ)^j)
      (paired w hf z X) B' m W) :
    let U := budget m (Fintype.card ι) B' Qrow
    let Q := rate k ⌈Real.exp B⌉₊
    Q ≤ H/2^j → (Q:ℝ)*(U/(2:ℝ)^(j*k)) ≤ 1 →
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
      ∀ a : Fin r × Fin 2, ∃ z : ℤ,
        |((q*m:ℕ):ℝ) * realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ a.1) k a.2)
          (coefficients (poly D.filtration D.basis w hf X) (atGrade k)) - z| ≤
          (Q:ℝ)^(r*2+1)*(2^k*U)/(H:ℝ)^k := by
  intro U Q hN ht
  let v := fun i t => (m:ℝ) * realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ i) k t)
    (coefficients (poly D.filtration D.basis w hf X) (atGrade k))
  have hU : 0 ≤ U := by unfold U budget; positivity
  have hrel (i : Fin r) : Relation S k (v i 0) (v i 1) 0 (U/(2:ℝ)^(j*k)) := by
    intro z hz
    obtain ⟨a,ha⟩ := near_good (pairF D) c ν hc W hs hk hm hr hrows hsmall
      (paired_good w hf c ν hc z hX) (hfac z hz) i
    rw [paired_row w hf] at ha
    refine ⟨a,?_⟩
    unfold v
    simp only [add_zero,mul_add,←mul_assoc] at ha ⊢
    exact ha
  have hN' : 0 < H/2^j := (rate_pos _ _).trans_le hN
  have hclose : ∀ a : Fin r × Fin 2, Close H k Q (v a.1 a.2) (2^k*U) := by
    rintro ⟨i,t⟩
    obtain ⟨h1,h2⟩ := square_return hk (Nat.ceil_pos.mpr (by positivity)) hN hS
      (square_size hd) (by positivity) ht (hrel i)
    fin_cases t
    · exact original_scale hN' hU h1
    · exact original_scale hN' hU h2
  obtain ⟨q,hq,hq',h⟩ := ReciprocalSums.Analysis.Factorization.common (by positivity : 0 ≤ (2:ℝ)^k*U) (fun a : Fin r × Fin 2 => v a.1 a.2) hclose
  simp only [Fintype.card_prod,Fintype.card_fin] at hq' h
  refine ⟨q,hq,hq',?_⟩
  intro a
  rw [Nat.cast_mul,mul_assoc]
  exact h a

end ReciprocalSums.Diophantine.High
