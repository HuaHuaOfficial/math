import ReciprocalSums.Frobenius.InertiaMany

/-! Finite stabilizers and projected commutators inside the
    absolute Galois group. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement Topology
variable {L H : Subgroup GI} {x : ZI} {σ : GI}

theorem finite_open {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) :
    U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient

theorem finite_base (v : ZI) : (base v).FiniteIndex := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  let U : OpenSubgroup GI := ⟨base v,stabilizer_isOpen GI v⟩
  exact finite_open U

theorem project_comm (h : H ≤ L) {g : H} (hg : g ∈ Subgroup.derivedSeries H 1) :
    g.val ∈ ⁅L,L⁆ := by
  have hh : Subgroup.map H.subtype ⊤ ≤ L := by
    rintro _ ⟨a,_,rfl⟩
    exact h a.property
  have e := Subgroup.mem_map_of_mem H.subtype hg
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_zero,Subgroup.map_commutator] at e
  exact Subgroup.commutator_mono hh hh e

theorem odd_flip (h : σ • x= -x) (j : ℕ) : σ^(2*j+1) • x= -x := by
  have e : σ^2 • x=x := by rw [sq,mul_smul,h,smul_neg,h,neg_neg]
  have hh : σ^2 ∈ stabilizer GI x := e
  rw [pow_succ',pow_mul,mul_smul,show (σ^2)^j • x=x from (stabilizer GI x).pow_mem hh j,h]

end ReciprocalSums.Frobenius
