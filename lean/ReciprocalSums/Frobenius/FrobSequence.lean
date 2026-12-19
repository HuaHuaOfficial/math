import ReciprocalSums.Frobenius.FrobCountable
import ReciprocalSums.Frobenius.FrobLift

/-! Escape to infinity through primes for which actual absolute
    Frobenius elements converge in the Krull topology. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Filter Topology
open scoped Classical Topology

theorem tendsto_frob (σ : GI) :
    ∃ (p : ℕ → ℕ) (g : ℕ → GI) (j : ℕ → ℕ) (τ : GI),
      (∀ i, (p i).Prime ∧ i < p i ∧ AbsoluteFrob (p i) (g i)) ∧
      Tendsto p atTop atTop ∧ Tendsto (fun i => σ^(2*j i+1)) atTop (𝓝 τ) ∧
      Tendsto g atTop (𝓝 τ) := by
  let : FirstCountableTopology GI := krull_countable
  obtain ⟨U,hU,_⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one (G:=GI)
  have hex (n : ℕ) := absolute_frob σ n (hU.mem n)
  choose p hp hT hrest using hex
  choose g j hg hj using hrest
  let y (n : ℕ) := σ^(2*j n+1)
  have hz : Tendsto (fun i => (y i)⁻¹ * g i) atTop (𝓝 1) := hU.tendsto hj
  obtain ⟨τ,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq y
  have hlim : Tendsto (g ∘ φ) atTop (𝓝 τ) := by
    have h := ht.mul (hz.comp hφ.tendsto_atTop)
    simpa only [Function.comp_def,mul_one,mul_inv_cancel_left] using h
  refine ⟨p ∘ φ,g ∘ φ,j ∘ φ,τ,fun i =>
    ⟨hp _,(hφ.id_le i).trans_lt (hT _),hg _⟩,?_,ht,hlim⟩
  exact tendsto_atTop_mono (fun i => le_of_lt (hT (φ i))) hφ.tendsto_atTop

end ReciprocalSums.Frobenius
