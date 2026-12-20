import ReciprocalSums.Quantitative.Normalization
import ReciprocalSums.SimultaneousPrimes.CrossSector
import ReciprocalSums.NumberFields.Point

/-! The same hot sample gives the κ quotient primes and the true norm
prime, or else its quadratic prime ideal is a common scalar. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime
noncomputable section
namespace ReciprocalSums.CrossKai.NormPlane
variable {κ : ℕ}
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)} {D : Frame κ}
variable (N : NormPlane D.forms e)
variable {x y : ℤ} {L M z X B : ℕ} {c I : Ideal (𝓞 E)}

theorem quotient_norm (hc : Ideal.absNorm c = N.charge * G D none)
    (hi : gen (N.point x y) = c*I) :
    (V D.forms x y none).natAbs = G D none * Ideal.absNorm I := by
  have he := N.ideal_norm x y
  rw [hi,map_mul,hc,mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_left N.pos he.symm

theorem scalar_coordinates {p : ℕ} (hp : p.Prime) (hl : N.index < p)
    (hi : gen (N.point x y) = c * Ideal.span ({(p:𝓞 E)} : Set (𝓞 E))) :
    (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  have hle : gen (N.point x y) ≤ Ideal.span ({(p:𝓞 E)} : Set (𝓞 E)) :=
    hi.le.trans Ideal.mul_le_right
  have hm : N.point x y - N.point 0 0 ∈ gen (p:𝓞 E) := by
    rw [show N.point 0 0 = 0 by simp [point],sub_zero]
    exact (Ideal.span_singleton_le_iff_mem _).mp hle
  have hcp : p.Coprime N.index := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hl) (Nat.le_of_dvd N.index_pos h))
  simpa only [sub_zero] using N.congr_of_point hm hcp

theorem norm_prime_or_scalar (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    (hl : N.index ≤ L) (hc : Ideal.absNorm c = N.charge * G D none)
    (hi : gen (N.point x y) = c*I) (hp : Prime I)
    (hlarge : (G D none:ℤ) * (L:ℤ)^2 < V D.forms x y none) :
    (∃ p : ℕ, p.Prime ∧ L < p ∧ V D.forms x y none = (G D none:ℤ)*p) ∨
      ∃ p : ℕ, p.Prime ∧ L < p ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  have h₀ : 0 ≤ V D.forms x y none := le_trans (by positivity) hlarge.le
  have he : V D.forms x y none = (G D none:ℤ)*Ideal.absNorm I := by
    rw [← Nat.cast_mul,← N.quotient_norm hc hi,Int.natAbs_of_nonneg h₀]
  have hg : (0:ℤ) < G D none := by exact_mod_cast h.G_pos none
  have hsq : L^2 < Ideal.absNorm I := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hg).mp (hlarge.trans_eq he)
  rcases prime_norm_or_scalar hE I hp with hh|⟨p,hp',hi',hpp⟩
  · exact Or.inl ⟨_,hh,(Nat.le_self_pow (by decide : 2≠0) L).trans_lt hsq,he⟩
  · rw [hpp] at hsq
    have hlt : L < p := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp hsq
    rw [hi'] at hi
    exact Or.inr ⟨p,hp',hlt,N.scalar_coordinates hp' (hl.trans_lt hlt) hi⟩

/-- A genuine comparison at unbounded scales, on the same integral
support, supplies the exact input consumed by narrow_of_single. -/
theorem sample_of_support (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    (hs : ∀ L : ℕ, ∃ (B M z X : ℕ) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
      (g : Fin κ → ℤ → Prop), L ≤ B ∧ Ideal.absNorm c = N.charge * G D none ∧
      (∀ α ∈ S, ∃ x y : ℤ, α = N.point x y ∧ InClass D x y ∧ openSite D B x y) ∧
      semiMass M z (targetWeight S (rowProduct e N.rows (primeWeight (N.rowFactors D) g X)) c) <
        (weightedTotal M z S c (rowProduct e N.rows (primeWeight (N.rowFactors D) g X))).re) : SingleSample D := by
  intro L
  let L' := max N.index L
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (h.real_bill L')
  obtain ⟨B,M,z,X,c,S,g,hB,hc,hr,hm⟩ := hs (B₀+L+1)
  obtain ⟨I,_,hp,α,hα,hgen,hhot⟩ := ReciprocalSums.PrimesInNumberFields.extract_prime hm
  obtain ⟨x,y,rfl,hx,hw⟩ := hr α hα
  obtain ⟨hl,hq⟩ := hB₀ B (by omega) x y hw.1.1.le hw.1.2.le hw.2.1.le hw.2.2.le
  refine ⟨B,x,y,by omega,hx,
    ⟨by exact_mod_cast hw.1.1,by exact_mod_cast hw.1.2⟩,
    ⟨by exact_mod_cast hw.2.1,by exact_mod_cast hw.2.2⟩,?_,?_⟩
  · intro i
    obtain ⟨p,hp,hlt,he⟩ := N.prime_rows h hx hl hhot i
    exact ⟨p,hp,(le_max_right _ L).trans_lt hlt,he⟩
  · rcases N.norm_prime_or_scalar hE h (le_max_left _ L) hc hgen hp hq with
        ⟨p,hpr,hlp,he⟩ | ⟨p,hpr,hlp,he⟩
    · exact Or.inl ⟨p,hpr,(le_max_right _ L).trans_lt hlp,he⟩
    · exact Or.inr ⟨p,hpr,(le_max_right _ L).trans_lt hlp,he⟩

end ReciprocalSums.CrossKai.NormPlane
