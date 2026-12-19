import ReciprocalSums.LocalFields.OneFormula
import ReciprocalSums.RayClassGroups.Move

/-! Every finite abelian dyadic quotient of the rational absolute
Galois group unramified away from two is generated at a single
fixed prime over two. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical Topology

def inertiaOnly (Q : Ideal ZI) : Set GI := OddInertia ⊤ ∪ {g | InQ Q g}

theorem inertia_test (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] :
    TestAt (inertiaOnly Q) 1 := by
  intro χ hc hu _
  apply MonoidHom.ext
  apply G5.RootChar.unramified_trivial χ hc
  intro p hp g hg
  by_cases h : p∣2
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    obtain ⟨u,hu'⟩ := move_inertia (Q:=Q) hg
    exact (character_conj χ u g).symm.trans (hu _ (Or.inr hu'))
  exact hu _ (Or.inl ⟨Subgroup.mem_top _,p,hp,h,hg⟩)

theorem inertia_image (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [Finite B] [DiscreteTopology B]
    (φ : GI →* B) (hc : Continuous φ)
    (ht : ∀ g ∈ OddInertia ⊤, φ g=1)
    (n : ℕ) (hp : ∀ g, φ g^(2^n:ℕ)=1) (x : GI) :
    ∃ g : GI, InQ Q g ∧ φ g=φ x := by
  let M := ((φ.comp (⊤:Subgroup GI).subtype).comp
    (localInertia Q (⊤:Subgroup GI)).subtype).range
  let f := (QuotientGroup.mk' M).comp φ
  have hk (g : GI) : g∈f.ker ↔ φ g∈M := QuotientGroup.eq_one_iff _
  have ho : IsOpen (f.ker:Set GI) := by
    rw [show (f.ker:Set GI)=φ ⁻¹' (M:Set B) from Set.ext hk]
    exact (isOpen_discrete _).preimage hc
  have hi : inertiaOnly Q ⊆ f.ker := by
    intro g hg
    apply (hk g).mpr
    rcases hg with h|h
    · rw [ht g h]
      exact M.one_mem
    exact ⟨⟨⟨g,Subgroup.mem_top _⟩,h⟩,rfl⟩
  have : Finite (GI ⧸ f.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  have hpow (z : GI ⧸ f.ker) : z^(2^n:ℕ)=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ z
    rw [←map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [hk,map_pow,hp]
    exact M.one_mem
  have he := (inertia_test Q).generator ho hi (power_group hpow) (x : GI ⧸ f.ker)
  rw [show ((1:GI) : GI ⧸ f.ker)=1 from rfl,Subgroup.zpowers_one_eq_bot,
    Subgroup.mem_bot] at he
  obtain ⟨g,hg⟩ := (hk x).mp ((QuotientGroup.eq_one_iff _).mp he)
  exact ⟨g.val.val,g.property,hg⟩

end ReciprocalSums.OnePlace
