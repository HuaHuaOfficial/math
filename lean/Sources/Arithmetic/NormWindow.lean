import AstraUpperCut
import AstraIntegerSieve
import AstraSieveParameters

/-! Automatic norm window supplied by the coordinate height and the lower
support separation. One threshold works for every admissible weight. -/
open Filter
open scoped NumberField
noncomputable section
namespace AstraMean.Lattice

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

def normCut (X : ℕ) := normConstant e * X^2

omit [NumberField K] in
theorem normCut_lower {X : ℕ} : X ≤ normCut e X :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (normConstant_pos e))

omit [NumberField K] in
theorem normCut_upper {X : ℕ} (hx : normConstant e ≤ X) : normCut e X ≤ X^3 := by
  rw [show (3:ℕ) = 2+1 from rfl,pow_succ']
  exact Nat.mul_le_mul_right _ hx

theorem normCut_mem {X : ℕ} {x : 𝓞 K} (hx : height (coord e x) ≤ X) :
    Ideal.absNorm (gen x) ≤ normCut e X := by
  rw [gen,Ideal.absNorm_span_singleton]
  exact (norm_size e x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))

theorem height_cutoff {X : ℕ} (hx : 0 < X) {c : Ideal (𝓞 K)} (hc : c ≠ 0)
    {S : Finset (𝓞 K)} {F : 𝓞 K → ℂ} (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (hl : ∀ x ∈ S, F x ≠ 0 → Ideal.absNorm c * X ≤ Ideal.absNorm (gen x)) :
    Cutoff S F c (normCut e X) := by
  refine ⟨hc,?_⟩
  intro x hxs hf
  refine ⟨?_,(normCut_mem e (hS x hxs)).trans (Nat.le_mul_of_pos_left _ (norm_pos hc))⟩
  have hn := (Nat.mul_pos (norm_pos hc) hx).trans_le (hl x hxs hf)
  intro he
  simp [he,gen] at hn

omit [NumberField K] in
theorem eventual_window {q : ℕ} (hq : 7 ≤ q) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < lowerCut m X ∧ lowerCut m X ≤ z ∧
      z ≤ X ∧ (lowerCut m X * z)^q * X ≤ X^q ∧ X^(q-2) < z^q ∧ normCut e X < z^3 := by
  filter_upwards [lowerCut_small m q,eventually_ge_atTop 1,
    eventually_ge_atTop ((normConstant e)^q)] with X hu hx hC
  obtain ⟨z,h1,h2,h3,h4⟩ := upperCut_exists (by omega : 3 ≤ q) hu.1 hu.2
  exact ⟨z,hu.1,h1,h2,h3,h4,cube_support hq hx hC h4⟩

end AstraMean.Lattice
#check AstraMean.Lattice.height_cutoff
#check AstraMean.Lattice.eventual_window
#print axioms AstraMean.Lattice.height_cutoff
#print axioms AstraMean.Lattice.eventual_window
