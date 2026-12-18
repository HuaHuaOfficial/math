import AstraShellAssembly
import AstraResponses

/-! Actual ideal prime-plus-semiprime sums. All Type I and Type II
operator bounds have been discharged. The remaining quantities are two
ordinary integer moments of the distinguished one-dimensional weight. -/
open Finset AstraBuchstab Filter
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    {S : Finset R} {F : R → ℂ} {c : Ideal R} {N z : ℕ}

theorem Cutoff.support_range (h : Cutoff S F c N) (hz : 1 < z)
    (hr : ∀ x ∈ S, F x ≠ 0 →
      Ideal.absNorm c * z ≤ Ideal.absNorm (gen x) ∧
      Ideal.absNorm (gen x) < Ideal.absNorm c * z^3) :
    onSupport N z (targetWeight S F c) := by
  intro n _ hn
  obtain ⟨x,hx,hf⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h1,h2⟩ := hr x (mem_filter.mp hx).1 hf
  rw [(mem_filter.mp hx).2,map_mul] at h1 h2
  have hl := Nat.le_of_mul_le_mul_left h1 (norm_pos h.1)
  exact ⟨hz.trans_le hl,hl,Nat.lt_of_mul_lt_mul_left h2⟩

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

def sieveResponse (D X N u z b m s k : ℕ) (f : ℤ → ℂ) :=
  2*(2*(parameter m X:ℝ))^4 *
    ((2*(X:ℝ)+1)^2 * typeIResponse D X b s f) +
  assemblyCost N u z * (volumeConstant e D * (X:ℝ)^2 *
    typeIIResponse D X b m k (directionSlack e D) f)

theorem integer_sieve (hK : Module.finrank ℚ K = 2) (D : ℕ)
    {m s q k : ℕ} (hm : 2 ≤ m) (hs' : 2 ≤ s) (hq : 0 < q) (hk : 4*q ≤ 2^k) :
    ∀ᶠ X : ℕ in atTop, ∀ (N u z : ℕ), 1 < u → u ≤ z → z ≤ N →
      (2*parameter m X)^2 ≤ u → (u*z)^q*X ≤ X^q →
    ∀ (S : Finset (𝓞 K)) (c : Ideal (𝓞 K)),
      Ideal.absNorm c * (2*parameter m X)^2 ≤ parameter s X →
    ∀ (p : Plane) (B : List Plane) (_hp : p ≠ 0)
      (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
      (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, OneBound (w r))
      (f : ℤ → ℂ) (_hf : OneBound f)
      (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
      (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
      (_h : Cutoff S (formWeight e p B w f) c N)
      (_hr : ∀ x ∈ S, formWeight e p B w f x ≠ 0 →
        Ideal.absNorm c * z ≤ Ideal.absNorm (gen x) ∧
        Ideal.absNorm (gen x) < Ideal.absNorm c * z^3),
    ‖target N z (targetWeight S (formWeight e p B w f) c)‖ ≤
      sieveResponse e D X N u z B.length m s k f := by
  filter_upwards [uniform_typeI e D hs',uniform_typeII e hK D hm hq hk,
    eventually_ge_atTop 1] with X hI hII hX
  intro N u z hu huz hz hu' hgap S c hcut p B hp hb hD w hw f hf hS hs h hr
  have hv := volumeConstant_pos e D
  unfold sieveResponse
  refine shell_assembly hK hu huz hz hu'
    (h.support_range (hu.trans_le huz) hr)
    (mul_nonneg (by positivity) (rootBound_nonneg ..))
    (mul_nonneg (by positivity) (rootBound_nonneg ..)) ?_ ?_
  · intro a ha
    obtain ⟨ha0,ha1⟩ := mem_box.mp ha
    have hca : Ideal.absNorm (c*a) ≤ parameter s X := by
      rw [map_mul]
      exact (Nat.mul_le_mul_left _ ha1).trans hcut
    exact norm_of_power (by positivity) (by positivity)
      (hI p B hp hb hD w hw f hf hS hs h ha0 hca)
  · intro j hj hj' U hU α β hα hβ
    have hlow : (Real.log X)^m ≤ j :=
      (parameter_lower m X).trans (by exact_mod_cast hj)
    have hg := (Nat.mul_le_mul_right X (Nat.pow_le_pow_left hj' q)).trans hgap
    simp only [h.kernel_eq]
    exact norm_of_power (by positivity) (by positivity)
      (hII j hlow hg U (box (𝓞 K) N) hU α β hα hβ S hS p B hp hb hD w hw f hf hs h.1)

end AstraMean.Lattice
#check AstraMean.Lattice.integer_sieve
#print AstraMean.Lattice.sieveResponse
#print axioms AstraMean.Lattice.Cutoff.support_range
#print axioms AstraMean.Lattice.integer_sieve
