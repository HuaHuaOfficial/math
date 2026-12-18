import AstraOneIndex
import AstraTateLimit

/-! Compatibility of the cyclic quotients is forced by their
normalization at the distinguished generator. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Subgroup Filter AstraTate
open scoped Classical Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : G} {I : Set G} {n : ℕ}

theorem TestAt.digit_zero (hs : TestAt I s) (φ : G →* Digit n)
    (hc : Continuous φ) (hi : ∀ i ∈ I, φ i=1) (he : φ s=1) : φ=1 := by
  have ho : IsOpen (φ.ker : Set G) :=
    (isOpen_discrete ({1} : Set (Digit n))).preimage hc
  have hp (x : G ⧸ φ.ker) : x^(2^n:ℕ)=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [←map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [MonoidHom.mem_ker,map_pow]
    have hcard : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : (φ g)^Nat.card (Digit n) = 1 := pow_card_eq_one'
    rwa [hcard] at hh
  have hg := hs.generator ho (fun {i} h => hi i h) (power_group hp)
  have h : (s : G ⧸ φ.ker)=1 := (QuotientGroup.eq_one_iff _).mpr he
  apply MonoidHom.ext
  intro g
  have hm := hg (g : G ⧸ φ.ker)
  rw [h,zpowers_one_eq_bot,Subgroup.mem_bot] at hm
  exact (QuotientGroup.eq_one_iff _).mp hm

def lower (n : ℕ) : ZMod (2^(n+1)) →+* ZMod (2^n) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _

theorem TestAt.compat (hs : TestAt I s)
    (φ : G →* Digit (n+1)) (ψ : G →* Digit n)
    (hc : Continuous φ) (hd : Continuous ψ)
    (hi : ∀ i ∈ I, φ i=1) (hj : ∀ i ∈ I, ψ i=1)
    (hf : φ s=Multiplicative.ofAdd 1) (hg : ψ s=Multiplicative.ofAdd 1)
    (x : G) : lower n (φ x).toAdd = (ψ x).toAdd := by
  let π : Digit (n+1) →* Digit n := (lower n).toAddMonoidHom.toMultiplicative
  have hπ : Continuous π := continuous_of_discreteTopology
  have h₀ : π (Multiplicative.ofAdd 1)=Multiplicative.ofAdd 1 :=
    congrArg Multiplicative.ofAdd (map_one (lower n))
  have he : π.comp φ / ψ=1 := by
    apply hs.digit_zero
    · exact (hπ.comp hc).div' hd
    · intro i h
      rw [MonoidHom.div_apply,MonoidHom.comp_apply,hi i h,hj i h,map_one,div_one]
    rw [MonoidHom.div_apply,MonoidHom.comp_apply,hf,hg,h₀,div_self']
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (div_eq_one.mp he) x)

theorem padic_value (F : (n : ℕ) → ZMod (2^n))
    (h : ∀ n, lower n (F (n+1)) = F n) :
    ∃ a : ℤ_[2], ∀ n, digits n a=F n := by
  choose t ht using fun n => ZMod.intCast_surjective (F n)
  have hd (n : ℕ) : (2:ℤ)^n ∣ t (n+1)-t n := by
    have he := h n
    rw [←ht,←ht n,map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    rw [dvd_sub_comm]
    simpa using he
  obtain ⟨a,ha⟩ := integral_lift t hd
  exact ⟨a,fun n => (ha n).trans (ht n)⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.TestAt.compat
#print axioms G5.AstraOnePlace.padic_value

