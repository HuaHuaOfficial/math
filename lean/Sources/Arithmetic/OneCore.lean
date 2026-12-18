import AstraOneFinite

/-! The normal core of a new quadratic kernel still has exactly the
desired index.  Containment of powers controls the exponent, and
generation by a single element then controls the full order. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Subgroup
open scoped Classical Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : G} {I : Set G} {V : Subgroup G} {n : ℕ}

def Stable (I : Set G) : Prop := ∀ g x : G, x ∈ I → g*x*g⁻¹ ∈ I

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem core_powers (hp : ∀ g : G, g^(2^n:ℕ) ∈ V) :
    ∀ x : G ⧸ V.normalCore, x^(2^n:ℕ) = 1 := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [←map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  intro y
  have h := hp (MulAut.conj y g)
  rwa [←map_pow,MulAut.conj_apply] at h

theorem power_group {H : Type*} [Group H]
    (hp : ∀ g : H, g^(2^n:ℕ)=1) : IsPGroup 2 H :=
  fun g => ⟨n,hp g⟩

theorem core_open (ho : IsOpen (V : Set G)) (hv : V.index=2^n) :
    IsOpen (V.normalCore : Set G) := by
  have : V.FiniteIndex := ⟨hv.trans_ne (by positivity)⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (V.normalCore_isClosed (V.isClosed_of_isOpen ho))

theorem TestAt.core_index (hs : TestAt I s) (hi : I ⊆ V.normalCore)
    (ho : IsOpen (V : Set G)) (hv : V.index=2^n)
    (hp : ∀ g : G, g^(2^n:ℕ) ∈ V) :
    V.normalCore.index=2^n := by
  have : V.FiniteIndex := ⟨hv.trans_ne (by positivity)⟩
  have h := hs.generator (core_open ho hv) hi (power_group (core_powers hp))
  apply Nat.dvd_antisymm
  · rw [Subgroup.index_eq_card,←orderOf_eq_card_of_forall_mem_zpowers h]
    exact orderOf_dvd_of_pow_eq_one (core_powers hp _)
  rw [←hv]
  exact Subgroup.index_dvd_of_le V.normalCore_le

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem bit_surj {φ : G →* Bit} (hφ : φ≠1) : Function.Surjective φ := by
  obtain ⟨x,hx⟩ : ∃ g, φ g≠1 := by
    by_contra! h
    exact hφ (MonoidHom.ext h)
  intro b
  by_cases hb : b=1
  · exact ⟨1,(map_one φ).trans hb.symm⟩
  exact ⟨x,(bit_eq hx).trans (bit_eq hb).symm⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem bit_index {φ : G →* Bit} (hφ : φ≠1) : φ.ker.index=2 := by
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (bit_surj hφ),Subgroup.card_top]
  change Nat.card (Multiplicative (ZMod 2))=2
  rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.TestAt.core_index
#print axioms G5.AstraOnePlace.bit_index

