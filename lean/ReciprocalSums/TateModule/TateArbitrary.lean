import ReciprocalSums.TateModule.TateMove
import ReciprocalSums.TateModule.TateOddDet

/-! Determinant-free version. A fixed solvable constraint on a finite-index
    subgroup and arbitrary starting Galois data are allowed. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)

theorem nonfixed_limit (σ : GI) (hd : (J_matrix h σ-1).det≠0)
    {j : ℕ → ℕ} {τ : GI}
    (ho : Tendsto (fun i => σ^(2*j i+1)) atTop (𝓝 τ)) :
    (J_matrix h τ-1).det≠0 := by
  obtain ⟨k,hk⟩ := odd_separation _ (J_mod_two h σ) hd
  obtain ⟨i,hi⟩ := (ho.eventually (J_finite_open h k τ)).exists
  rw [map_pow] at hi
  intro he
  apply hk (j i)
  rw [digit_det,map_sub,hi,← map_sub,← digit_det,he,map_zero]

theorem nonfixed_frob (H : Subgroup GI) [H.FiniteIndex] {B : Type*} [Group B]
    (π : H →* B) (hb : Group.IsSolvable π.range) (σ : GI) :
    ∃ (δ : H) (p : ℕ → ℕ) (g : ℕ → GI) (j : ℕ → ℕ) (τ : GI), π δ=1 ∧
      (∀ i, (p i).Prime ∧ i < p i ∧ AbsoluteFrob (p i) (g i)) ∧
      Tendsto p atTop atTop ∧ Tendsto (fun i => (σ*δ.val)^(2*j i+1)) atTop (𝓝 τ) ∧
      Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => J_matrix h (g i)) atTop (𝓝 (J_matrix h τ)) ∧
      (J_matrix h τ-1).det≠0 := by
  obtain ⟨δ,hδ,_,hd⟩ := nonfixed_action h H π hb σ
  obtain ⟨p,g,j,τ,hp,hl,ho,hg⟩ := tendsto_frob (σ*δ.val)
  exact ⟨δ,p,g,j,τ,hδ,hp,hl,ho,hg,((J_continuous h).tendsto τ).comp hg,
    nonfixed_limit h _ hd ho⟩

end ReciprocalSums.TateModule
