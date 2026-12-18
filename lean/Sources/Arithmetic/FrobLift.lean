import AstraFrobOver
import AstraFrobSeparate
import AstraOddPowerFrob

/-! Every odd-power orbit of an element of the absolute Galois group
    is met, to arbitrary finite precision, by genuine Frobenius lifts. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Filter
open scoped Classical Topology

theorem absolute_frob_restrict (K : IntermediateField ℚ AA)
    [FiniteDimensional ℚ K] [Normal ℚ K] (σ : GI) (T : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ T<p ∧ ∃ (g : GI) (j : ℕ), AbsoluteFrob p g ∧
      AlgEquiv.restrictNormalHom K g = AlgEquiv.restrictNormalHom K (σ^(2*j+1)) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨B,hB⟩ := separation_bound K
  obtain ⟨p,hp,hT,k,hk,hc,f,j,_,hf⟩ :=
    odd_power_frob (AlgEquiv.restrictNormalHom K σ) (max T B)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,he⟩ := lift_frob K (p:=p) f
  refine ⟨p,hp,(le_max_left T B).trans_lt hT,g,j,hg,?_⟩
  rw [map_pow]
  apply hB p ((le_max_right T B).trans_lt hT) k f
  intro x
  exact (he x).trans (hf x).symm

theorem absolute_frob (σ : GI) (T : ℕ) {S : Set GI} (hS : S ∈ 𝓝 (1:GI)) :
    ∃ (p : ℕ), p.Prime ∧ T<p ∧ ∃ (g : GI) (j : ℕ), AbsoluteFrob p g ∧
      (σ^(2*j+1))⁻¹ * g ∈ S := by
  obtain ⟨K,hK,hN,hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA S).mp hS
  obtain ⟨p,hp,hT,g,j,hg,he⟩ := absolute_frob_restrict K σ T
  refine ⟨p,hp,hT,g,j,hg,hsub ?_⟩
  change _ ∈ K.fixingSubgroup
  rw [← K.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]

theorem absolute_frob_test {B : Type*} [Monoid B] (π : GI →* B)
    (hπ : ∀ᶠ g : GI in 𝓝 1, π g=1) (σ : GI) (T : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ T<p ∧ ∃ (g : GI) (j : ℕ), AbsoluteFrob p g ∧
      π g=(π σ)^(2*j+1) := by
  obtain ⟨p,hp,hT,g,j,hg,he⟩ :=
    absolute_frob σ T (S:={τ : GI | π τ=1}) hπ
  refine ⟨p,hp,hT,g,j,hg,?_⟩
  change π ((σ^(2*j+1))⁻¹ * g) = 1 at he
  have hh := congrArg (fun x => π (σ^(2*j+1)) * x) he
  change π _ * π _=π _ * 1 at hh
  rwa [← map_mul,mul_inv_cancel_left,mul_one,map_pow] at hh

end G5.AstraFrob
#print axioms G5.AstraFrob.absolute_frob
#print axioms G5.AstraFrob.absolute_frob_test

