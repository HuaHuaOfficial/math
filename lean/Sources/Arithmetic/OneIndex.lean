import AstraOneCore

/-! Iterating the single-place quadratic construction and passing
to the normal core produces all cyclic levels. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Subgroup
open scoped Classical Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : G} {I : Set G}

def HasLayers (I : Set G) : Prop :=
  ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ φ : N →* Bit,
    Continuous φ ∧ φ≠1 ∧ ∀ g : N, g.val ∈ I → φ g=1

omit [IsTopologicalGroup G] in
theorem HasLayers.index (h : HasLayers I) (n : ℕ) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ I ⊆ V ∧ V.index=2^n ∧
      ∀ g : G, g^(2^n:ℕ) ∈ V := by
  induction n with
  | zero => exact ⟨⊤,isOpen_univ,Set.subset_univ _,by simp,fun _ => mem_top _⟩
  | succ n ih =>
    obtain ⟨N,ho,hi,hn,hp⟩ := ih
    obtain ⟨φ,hφ,he,hk⟩ := h N ho
    refine ⟨φ.ker.map N.subtype,?_,?_,?_,?_⟩
    · have ht : IsOpen (φ.ker : Set N) :=
        (isOpen_discrete ({1} : Set Bit)).preimage hφ
      exact ho.isOpenMap_subtype_val _ ht
    · intro g hg
      exact ⟨⟨g,hi hg⟩,hk _ hg,rfl⟩
    · rw [index_map_subtype,bit_index he,hn,pow_succ']
    intro g
    rw [pow_succ,pow_mul]
    refine ⟨(⟨_,hp g⟩ : N)^2,?_,rfl⟩
    change φ ((⟨_,hp g⟩ : N)^2)=1
    rw [map_pow,bit_sq]

abbrev Digit (n : ℕ) := Multiplicative (ZMod (2^n))

theorem HasLayers.digit (h : HasLayers I) (hi : Stable I) (hs : TestAt I s) (n : ℕ) :
    ∃ φ : G →* Digit n, Continuous φ ∧ (∀ i ∈ I, φ i=1) ∧
      φ s=Multiplicative.ofAdd 1 := by
  obtain ⟨V,ho,hv,hc,hp⟩ := h.index n
  have hI : I ⊆ V.normalCore := fun x hx g => hv (hi g x hx)
  have hn := hs.core_index hI ho hc hp
  have : V.FiniteIndex := ⟨hc.trans_ne (by positivity)⟩
  have hg := hs.generator (core_open ho hc) hI (power_group (core_powers hp))
  let e := (zmodMulEquivOfGenerator hg hn).symm
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' V.normalCore)
  have hk : V.normalCore ≤ φ.ker := by
    intro y hy
    change e (y : G ⧸ V.normalCore)=1
    rw [(QuotientGroup.eq_one_iff _).mpr hy,map_one]
  exact ⟨φ,continuous_of_open_subgroup _ (core_open ho hc) hk,
    fun _ hx => hk (hI hx),zmodMulEquivOfGenerator_symm_apply_generator hg hn⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.HasLayers.index
#print axioms G5.AstraOnePlace.HasLayers.digit

