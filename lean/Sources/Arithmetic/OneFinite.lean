import AstraOneQuadratic

/-! A chosen element generates every finite two-group quotient when
quadratic characters are determined by their value on that element. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Subgroup Filter
open scoped Classical Topology
variable {G : Type*} [Group G] {s : G}

theorem finite_generator [Finite G] (hp : IsPGroup 2 G)
    (hs : ∀ ψ : G →* Bit, ψ s=1 → ψ=1) : ∀ x : G, x ∈ zpowers s := by
  have : Group.IsNilpotent G := hp.isNilpotent
  suffices ht : zpowers s = ⊤ by simp [ht]
  by_contra hne
  obtain ⟨M,hM,hm⟩ := (eq_top_or_exists_le_coatom (zpowers s)).resolve_left hne
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hc : Nat.card (G ⧸ M) = 2 := hp.isCoatom_iff_index_eq_prime.mp hM
  obtain ⟨g,hg⟩ := (isCyclic_of_prime_card hc).exists_generator
  let e := (zmodMulEquivOfGenerator hg hc).symm
  let ψ : G →* Bit := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hψ : ψ s=1 := by
    change e (s : G ⧸ M)=1
    rw [(QuotientGroup.eq_one_iff _).mpr (hm (mem_zpowers s)),map_one]
  apply hM.1
  apply top_unique
  intro x _
  suffices h : (x : G ⧸ M)=1 from (QuotientGroup.eq_one_iff _).mp h
  apply e.injective
  rw [map_one]
  exact DFunLike.congr_fun (hs ψ hψ) x

variable [TopologicalSpace G] [IsTopologicalGroup G] {I : Set G}

def TestAt (I : Set G) (s : G) : Prop :=
  ∀ ψ : G →* Bit, Continuous ψ → (∀ i ∈ I, ψ i=1) → ψ s=1 → ψ=1

theorem continuous_of_open_subgroup {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H)
    {V : Subgroup G} (ho : IsOpen (V : Set G)) (hv : V ≤ f.ker) :
    Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt,map_one]
  apply tendsto_const_nhds.congr'
  filter_upwards [ho.mem_nhds V.one_mem] with g hg
  exact (show f g=1 from hv hg).symm

theorem TestAt.generator (hs : TestAt I s) {N : Subgroup G} [N.Normal]
    (ho : IsOpen (N : Set G)) (hi : I ⊆ N) [Finite (G ⧸ N)]
    (hp : IsPGroup 2 (G ⧸ N)) :
    ∀ x : G ⧸ N, x ∈ zpowers (s : G ⧸ N) := by
  apply finite_generator hp
  intro ψ hψ
  let q := QuotientGroup.mk' N
  have he (g : G) (hg : g ∈ N) : ψ (q g)=1 := by
    change ψ (g : G ⧸ N)=1
    rw [(QuotientGroup.eq_one_iff _).mpr hg,map_one]
  have h : ψ.comp q=1 := hs (ψ.comp q)
    (continuous_of_open_subgroup _ ho (fun {g} hg => he g hg))
    (fun g hg => he g (hi hg)) hψ
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
  exact DFunLike.congr_fun h g

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.finite_generator
#print axioms G5.AstraOnePlace.TestAt.generator

