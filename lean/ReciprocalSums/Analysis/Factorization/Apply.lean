import ReciprocalSums.Analysis.Factorization.Reduce
open Finset Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace ReciprocalSums.FactorizationKernel
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}
  (T : Test D) (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))

theorem from_close {k H m Q : ℕ} {X Y : ℝ}
    (hH : 0 < H) (hm : 0 < m) (hX : 0 ≤ X)
    (φ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hhor : Horizontal (D.filtration.associatedGradedBasis D.basis w hf) w W k φ)
    (hs : 1 ≤ s)
    (hφ : ∀ i, ∃ z : ℤ, φ (D.filtration.associatedGradedBasis D.basis w hf i) =
      (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Y)
    (hc : Close H k Q (m*singleAmp T w hf φ k) X) :
    HasKernelFactorization w hf T H (Q*X) (Q*m*⌈Y⌉₊) := by
  obtain ⟨q,hq,hqQ,p,hp⟩ := hc
  obtain ⟨i,hi,hn⟩ := hhor.1
  obtain ⟨z,hz,hzle⟩ := hφ i
  have hzn : z ≠ 0 := by intro he; apply hn; rw [hz,he,Int.cast_zero]
  have hC : 0 ≤ (Q:ℝ)*X := by positivity
  have h := codim1_horizontal_reduction hs w hf T (p:=p) hH (Nat.mul_pos hq hm) hC
    φ hhor.2.2.1 hhor.2.2.2.2 i hi hn (by rw [Nat.cast_mul,mul_assoc]; exact hp)
  dsimp only at h
  rw [hz,Rat.inv_intCast_den,ite_eq_right hzn] at h
  obtain ⟨U,t,E,P,R,hU,hker,hg,ht,hb,heq,he,hr,hw⟩ := h
  have hzle' : z.natAbs ≤ ⌈Y⌉₊ := by exact_mod_cast hzle.trans (Nat.le_ceil Y)
  refine ⟨U,t,E,P,R,hU,hker,hg,ht,hb.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hqQ) hzle'),heq,?_,hr,hw⟩
  have hinv : |((((z:ℚ)⁻¹ : ℚ)):ℝ)| ≤ 1 := by
    rw [Rat.cast_inv, Rat.cast_intCast, abs_inv]
    have hz1 : 1 ≤ |(z:ℝ)| := by exact_mod_cast (show 1 ≤ |z| by rw [le_abs]; omega)
    exact inv_le_one_of_one_le₀ hz1
  intro i
  exact (he i).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hC hinv)
    (monomialScale_pos (fun _ : Unit => (H:ℝ)) (fun _ => by positivity) _).le)

/-- The only remaining inequality is restricted to the actual shell extracted by GradeI. -/
theorem gradeI_kernel (η : L →ₗ[ℚ] ℚ) {H : ℕ} {B : ℝ} (hH : 0 < H)
    (hg : GradeI T w hf η H B) :
    ∃ i k m : ℕ, 1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      i ≤ Nat.log 2 H.sqrt ∧
      let X := budget m d B (height B d)
      let Q := rate k ⌈2*Real.exp B⌉₊
      (Q:ℝ)*(X / ((H:ℝ)/2^(i+1))^k) ≤ 1 →
      HasKernelFactorization w hf T H (((Q^k:ℕ):ℝ)*X) (Q^k*m*⌈height B d⌉₊) := by
  obtain ⟨i,k,m,S,W,ψ,hk,hks,hm,hm',hi,hh,hψ,_,_,h⟩ := gradeI T w hf η hH hg
  refine ⟨i,k,m,hk,hks,hm,hm',hi,?_⟩
  intro X Q hsc
  exact from_close T w hf hH hm (by unfold X budget height; positivity)
    ψ W hh (hk.trans hks) hψ (h hsc)
end ReciprocalSums.FactorizationKernel
