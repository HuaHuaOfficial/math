import AstraDyadicShells
import AstraPrimeNorm
import AstraBoxCard

/-! Combining actual finite ideal rows and dyadic bilinear bounds.
No additional logarithmic cost occurs for small ideals. -/
open Finset AstraBuchstab AstraBilinear
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def ShellEstimate (N M Z : ℕ) (W : Ideal R → ℂ) (C : ℝ) : Prop :=
  ∀ j : ℕ, Z ≤ j → j^2 ≤ M → ∀ U : Finset (Ideal R), (∀ a ∈ U, Shell j a) →
  ∀ α β : Ideal R → ℂ, (∀ a ∈ U, ‖α a‖ ≤ 1) → (∀ b ∈ box R N, ‖β b‖ ≤ 1) →
    ‖∑ a ∈ U, α a * ∑ b ∈ box R N, β b * kernel N W a b‖ ≤ C

variable {N M u z Z : ℕ} {W : Ideal R → ℂ} {C : ℝ}

theorem ShellEstimate.large_rows (h : ShellEstimate N M Z W C) (hC : 0 ≤ C)
    (U : Finset (Ideal R)) (hU : U ⊆ box R M)
    (hl : ∀ a ∈ U, (2*Z)^2 ≤ Ideal.absNorm a) :
    ∑ a ∈ U, ‖rowTotal N W a‖ ≤ ((M.log2:ℝ)+1)*C := by
  rw [rowPhase_sum]
  apply norm_sum_shells hC U hU hl
  intro j hj hm V _ hv
  simpa only [rowTotal,one_mul] using h j hj hm V hv
    (fun a => rowPhase (rowTotal N W a)) (fun _ => 1)
    (fun _ _ => rowPhase_bound _) (fun _ _ => by simp)

theorem ShellEstimate.band_bound (h : ShellEstimate N (u*z) Z W C) (hC : 0 ≤ C)
    (hu : 1 < u) (huz : u ≤ z) (hl : (2*Z)^2 ≤ u) :
    typeII N u z W ≤ (((u*z).log2:ℝ)+1)*C := by
  have hhi : max z (u^2) ≤ u*z := by
    rw [sq]
    exact max_le (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_left u huz)
  have hU : band R u z ⊆ box R (u*z) := by
    intro a ha
    obtain ⟨ha0,haM⟩ := mem_box.mp (mem_filter.mp ha).1
    exact mem_box.mpr ⟨ha0,haM.trans hhi⟩
  have hL : ∀ a ∈ band R u z, (2*Z)^2 ≤ Ideal.absNorm a :=
    fun _ ha => hl.trans (mem_filter.mp ha).2.1
  unfold typeII cap
  refine csSup_le ?_ ?_
  · exact ⟨_,(fun _ => 0),(fun _ => 0),(fun _ => by simp),(fun _ => by simp),rfl⟩
  rintro _ ⟨α,β,hα,hβ,rfl⟩
  unfold form
  refine norm_sum_shells hC _ hU hL _ ?_
  intro j hj hm V _ hv
  simpa only [mul_sum,mul_assoc] using
    h j hj hm V hv α β (fun a _ => hα a) (fun b _ => hβ b)

variable {K : Type*} [Field K] [NumberField K]

theorem typeI_decomposition {W : Ideal (𝓞 K) → ℂ} (hK : Module.finrank ℚ K = 2)
    {A : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : ∀ a ∈ box (𝓞 K) ((2*Z)^2), ‖rowTotal N W a‖ ≤ A)
    (hlarge : ShellEstimate N (u*z) Z W C) :
    typeI N u z W ≤ (2*(Z:ℝ))^4 * A + (((u*z).log2:ℝ)+1)*C := by
  let U := box (𝓞 K) (u*z)
  let P := fun a : Ideal (𝓞 K) => Ideal.absNorm a ≤ (2*Z)^2
  have hsub : U.filter P ⊆ box (𝓞 K) ((2*Z)^2) := by
    intro a ha
    exact mem_box.mpr ⟨(mem_box.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have hcard : ((U.filter P).card:ℝ) ≤ (2*(Z:ℝ))^4 := by
    have hh := (card_le_card hsub).trans (box_card hK ((2*Z)^2))
    rw [← pow_mul] at hh
    exact_mod_cast hh
  unfold typeI
  rw [← sum_filter_add_sum_filter_not U P]
  refine add_le_add ?_ (hlarge.large_rows hC _ (filter_subset _ _) ?_)
  · exact (sum_le_sum (fun a ha => hsmall a (hsub ha))).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hA)
  · intro a ha
    exact le_of_not_ge (mem_filter.mp ha).2

def assemblyCost (N u z : ℕ) :=
  (2*((N.log2:ℝ)+2)*((N.log2:ℝ)+1)+3)*(((u*z).log2:ℝ)+1)

theorem shell_assembly {W : Ideal (𝓞 K) → ℂ} (hK : Module.finrank ℚ K = 2)
    (hu : 1 < u) (huz : u ≤ z) (hz : z ≤ N) (hl : (2*Z)^2 ≤ u)
    (hW : onSupport N z W) {A : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : ∀ a ∈ box (𝓞 K) ((2*Z)^2), ‖rowTotal N W a‖ ≤ A)
    (hlarge : ShellEstimate N (u*z) Z W C) :
    ‖target N z W‖ ≤ 2*(2*(Z:ℝ))^4*A + assemblyCost N u z*C := by
  refine (quadratic_ideal_sieve hK N u z hu huz hz W hW).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (typeI_decomposition hK hA hC hsmall hlarge) (by norm_num))
    (mul_le_mul_of_nonneg_left (hlarge.band_bound hC hu huz hl) (by positivity))).trans ?_
  unfold assemblyCost
  exact le_of_eq (by ring)

end AstraMean.Lattice
#check AstraMean.Lattice.shell_assembly
#print axioms AstraMean.Lattice.ShellEstimate.large_rows
#print axioms AstraMean.Lattice.ShellEstimate.band_bound
#print axioms AstraMean.Lattice.typeI_decomposition
#print axioms AstraMean.Lattice.shell_assembly
