import ReciprocalSums.Frobenius.FrobSequence
import ReciprocalSums.TateModule.TateOrbit

/-! The Tate matrices at true arithmetic Frobenius elements converge
    to a determinant-one limit with trace separated from two. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)

theorem trace_stable (k : ℕ) (σ : GI) :
    ∀ᶠ τ : GI in 𝓝 σ, digits k (J_matrix h τ).trace=digits k (J_matrix h σ).trace := by
  filter_upwards [J_finite_open h k σ] with τ he
  have h₀ : digits k (J_matrix h τ 0 0)=digits k (J_matrix h σ 0 0) :=
    congrArg (fun A => A 0 0) he
  have h₁ : digits k (J_matrix h τ 1 1)=digits k (J_matrix h σ 1 1) :=
    congrArg (fun A => A 1 1) he
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,map_add,h₀,h₁]

theorem frob_sequence (σ : GI) (hd : (J_matrix h σ).det=1)
    (ht : (J_matrix h σ).trace≠2) :
    ∃ (p : ℕ → ℕ) (g : ℕ → GI) (j : ℕ → ℕ) (τ : GI),
      (∀ i, (p i).Prime ∧ i < p i ∧ AbsoluteFrob (p i) (g i)) ∧
      Tendsto p atTop atTop ∧ Tendsto (fun i => σ^(2*j i+1)) atTop (𝓝 τ) ∧
      Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => J_matrix h (g i)) atTop (𝓝 (J_matrix h τ)) ∧
      (J_matrix h τ).det=1 ∧ (J_matrix h τ).trace≠2 := by
  obtain ⟨p,g,j,τ,hp,hl,ho,hg⟩ := tendsto_frob σ
  obtain ⟨k,hk⟩ := trace_separated h σ hd ht
  refine ⟨p,g,j,τ,hp,hl,ho,hg,((J_continuous h).tendsto τ).comp hg,?_,?_⟩
  · have hc := (((J_continuous h).matrix_det).tendsto τ).comp ho
    exact isClosed_singleton.mem_of_tendsto hc (Eventually.of_forall (fun i => (hk (j i)).1))
  intro h₂
  obtain ⟨i,hi⟩ := (ho.eventually (trace_stable h k τ)).exists
  apply (hk (j i)).2
  rw [hi,h₂,map_ofNat]

theorem frob_under_subgroup (H : Subgroup GI) [H.FiniteIndex] (hH : IsClosed (H : Set GI)) :
    ∃ (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI), τ ∈ H ∧
      (∀ i, (p i).Prime ∧ i < p i ∧ AbsoluteFrob (p i) (g i)) ∧
      Tendsto p atTop atTop ∧ Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => J_matrix h (g i)) atTop (𝓝 (J_matrix h τ)) ∧
      (J_matrix h τ).det=1 ∧ (J_matrix h τ).trace≠2 := by
  obtain ⟨δ,_,hd,ht⟩ := vary_at h H 1 0
  rw [one_mul,map_one,Matrix.det_one] at hd
  rw [one_mul] at ht
  obtain ⟨p,g,j,τ,hp,hl,ho,hg,hm,hδ,ht⟩ := frob_sequence h δ.val hd ht
  refine ⟨p,g,τ,?_,hp,hl,hg,hm,hδ,ht⟩
  exact hH.mem_of_tendsto ho (Eventually.of_forall (fun i => H.pow_mem δ.property _))

end ReciprocalSums.TateModule
