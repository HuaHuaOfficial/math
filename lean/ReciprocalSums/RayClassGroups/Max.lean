import ReciprocalSums.RayClassGroups.Order
import ReciprocalSums.RayClassGroups.Unique

/-!
# The maximal tame two-primary anticyclotomic quotient

We show exactness of the congruence condition on r, uniqueness under
normalization, and independence of the kernel of any normalization.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open scoped Classical Pointwise

variable {H : Subgroup GI} {s : H} {n r : ℕ} {φ χ : H →* Digit n}

theorem Signed.same_kernel (hχ : Signed r s χ) (ht : TestAt (relations H r) s)
    (hc : Continuous φ) (hu : ∀ x ∈ relations H r, φ x=1)
    (hs : Function.Surjective φ) : φ.ker=χ.ker := by
  obtain ⟨a,ha⟩ := hχ.all_powers ht hc hu
  let π : Digit n →* Digit n := powMonoidHom a
  have hi : Function.Injective π := by
    apply Finite.injective_iff_surjective.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨χ x,(ha x).symm⟩
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,ha]
  exact (show π (χ x)=1 ↔ χ x=1 by rw [←map_one π,hi.eq_iff,map_one])

theorem divides_tame [H.Normal] (ht : TestAt (relations H r) s)
    (ho : IsOpen (H:Set GI)) (hc : Continuous φ)
    (hu : ∀ x ∈ relations H r, φ x=1) (hs : Function.Surjective φ)
    (hp : r.Prime) (h2 : ¬r∣2) (hf : ∀ g : GI, AbsoluteFrob r g → g∈H)
    (hi : AtInertia r s.val) : 2^n∣r-1 := by
  let π : Digit n →* Digit n := powMonoidHom (r-1)
  have hπ : Continuous π := continuous_of_discreteTopology
  have he : π.comp φ=1 :=
    ht.digit_zero _ (hπ.comp hc) (fun x hx => by rw [MonoidHom.comp_apply,hu x hx,map_one])
      (inertia_power ho hc hu hp h2 hf hi)
  obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
  have hv : (φ x)^(r-1)=1 := DFunLike.congr_fun he x
  apply (ZMod.natCast_eq_zero_iff (r-1) (2^n)).mp
  rw [←digit_power hx,map_pow,hv]
  rfl

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

theorem prime_at_split (hδ : δ^2= -(d:𝓞 K))
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (g : GI) (hg : AbsoluteFrob r g) : g∈K.fixingSubgroup := by
  have h2 : ¬r∣2 := by
    have := hr.out.one_lt
    have := h.mod8
    intro hh
    have := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have hn : f δ≠0 := fun he => h.ramified (by rw [he]; exact IsSquare.zero)
  have he : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by
    rw [←map_pow,hδ,map_neg,map_natCast]
  rw [hb]
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hg.field
  apply (residue_square ρ hρ h2 _ _ (pow_ne_zero 2 hn)).mpr (IsSquare.sq _)
  · rw [he,smul_neg,i_nat]
  rw [←map_pow f,hδ,map_neg,map_natCast,map_neg,map_natCast,←map_pow,he,map_neg,map_natCast]

end ReciprocalSums.RayClassGroups
