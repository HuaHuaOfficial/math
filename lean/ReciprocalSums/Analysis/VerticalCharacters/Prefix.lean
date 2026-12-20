import ReciprocalSums.Analysis.VerticalCharacters.Single
import ReciprocalSums.Analysis.VerticalCharacters.Grade
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes VectorPolynomial
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}
    (T : Test D) (w : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))

def singleAmp (ψ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ) (k : ℕ) :=
  realifyFunctional ψ (coefficients (poly D.filtration D.basis w hf
    (T.symbol D.basis w hf)) (atGrade k))

theorem hdilI (ψ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ) (a k : ℕ) :
    realifyFunctional ψ (coefficients (poly D.filtration D.basis w hf
      ((dil T a).symbol D.basis w hf)) (atGrade k)) = singleAmp T w hf ψ k * (a:ℝ)^k := by
  rw [dil_scalar, Niltest.scalarAffinePullback_symbol]
  unfold poly
  rw [D.filtration.realPolynomialSymbolDilationHom_coord,
    D.filtration.realGradedSymbolPolynomial_dilation_coefficient, map_smul]
  simp [smul_eq_mul,singleAmp,poly,atGrade,Finsupp.weight_single,mul_comm]

theorem gradeI (η : L →ₗ[ℚ] ℚ) {H : ℕ} {B : ℝ} (hH : 0 < H)
    (hg : GradeI T w hf η H B) :
    ∃ (i k m : ℕ) (S : Finset ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (ψ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧ i ≤ Nat.log 2 H.sqrt ∧
      Horizontal (D.filtration.associatedGradedBasis D.basis w hf) w W k ψ ∧
      (∀ l, ∃ z : ℤ, ψ (D.filtration.associatedGradedBasis D.basis w hf l) = (z:ℚ) ∧
        (z.natAbs:ℝ) ≤ height B d) ∧
      (2^i:ℝ)*Real.exp (-B) ≤ (S.card:ℝ) ∧
      let X := budget m d B (height B d)
      let Q := rate k ⌈2*Real.exp B⌉₊
      let α := (m:ℝ)*singleAmp T w hf ψ k
      let ε := X / ((H:ℝ)/2^(i+1))^k
      (∀ a ∈ S, ∃ z : ℤ, |α*(a:ℝ)^k-z| ≤ ε) ∧
      ((Q:ℝ)*ε ≤ 1 → Close H k (Q^k) α X) := by
  obtain ⟨i,S,m,W,u,hi,hs,hS,hc,hm,hm',_,_,_,_,hch,hx⟩ := hg
  obtain ⟨k,ψ,hk,hks,hh,hψ,_⟩ := hch
  simp only [Fintype.card_fin] at hψ
  refine ⟨i,k,m,S,W,ψ,hk,hks,hm,hm',hi,hh,hψ,hc,?_⟩
  intro X Q α ε
  have hr : ∀ a ∈ S, ∃ z : ℤ, |α*(a:ℝ)^k-z| ≤ ε := by
    intro a ha
    obtain ⟨z,hz⟩ := ReciprocalSums.JointRecurrence.near D.filtration D.basis w hf W ψ hh (hk.trans hks) hψ
      (fun _ => by positivity) (hx a ha) (atGrade k)
    rw [hdilI, ← mul_assoc, Fintype.card_fin] at hz
    refine ⟨z,hz.trans_eq ?_⟩
    simp [ε,X,budget,height,monomialScale,atGrade,Finsupp.prod_single_index]
    ring
  refine ⟨hr,?_⟩
  intro ht
  have hd : 2^(i+1) ≤ ⌈2*Real.exp B⌉₊*S.card := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hc
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    exact le_trans (b:=(2*Real.exp B)*(S.card:ℝ)) (by rw [pow_succ]; linarith)
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  apply recoverI hk (Nat.ceil_pos.mpr (by positivity)) (by positivity) hH _ hd
    (by unfold X budget height; positivity)
  · simpa [ε,Q] using ht
  · simpa [ε] using hr
  · intro a ha
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hs ha)).1,(hS a ha).2.le⟩

/-- Integer locking for a family of rational tests after the k-th update. -/
theorem grid_lock {E R : ℝ} {m : ℕ} (hm : 0 < m) (h : E + R = 0)
    (hr : ∃ z : ℤ, m * R = (z:ℝ)) (he : |(m:ℝ)*E| < 1) : E = 0 ∧ R = 0 := by
  obtain ⟨z,hz⟩ := hr
  have hz0 : |(z:ℝ)| < 1 := by rw [← hz, show R = -E by linarith,mul_neg,abs_neg]; exact he
  have hz1 : |z| < 1 := by exact_mod_cast hz0
  rw [abs_lt] at hz1
  have hz2 : z = 0 := by omega
  rw [hz2, Int.cast_zero] at hz
  have hr0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
  exact ⟨by linarith,hr0⟩

/-- The conclusion holds for the entire subspace if the tested family
separates its quotient. No claim here about constructing bounded rows. -/
theorem lock_family {V ι : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (χ : ι → V →ₗ[ℝ] ℝ) (hsep : ∀ x, x ∈ W ↔ ∀ i, χ i x = 0)
    {e r : V} (hs : e + r ∈ W) {m : ℕ} (hm : 0 < m)
    (hr : ∀ i, ∃ z : ℤ, m * χ i r = (z:ℝ)) (he : ∀ i, |(m:ℝ)*χ i e| < 1) :
    e ∈ W ∧ r ∈ W := by
  have h : ∀ i, χ i e = 0 ∧ χ i r = 0 := fun i =>
    grid_lock hm (by rw [←map_add]; exact (hsep _).mp hs i) (hr i) (he i)
  exact ⟨(hsep _).mpr fun i => (h i).1, (hsep _).mpr fun i => (h i).2⟩

end ReciprocalSums.Analysis.VerticalCharacters
