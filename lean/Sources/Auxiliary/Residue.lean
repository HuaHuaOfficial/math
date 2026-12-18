import Mathlib

namespace G5.CP19
open Finset
open scoped Classical

variable {q N : ℕ} [NeZero q]

/-- The normalizing factor in the character projection cancels the number of characters. -/
theorem residue_bound (f : ℕ → ℂ) {E : ℝ}
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Ioc (0 : ℕ) N, χ ((n : ℕ) : ZMod q) * f n‖ ≤ E)
    (a : ZMod q) (ha : IsUnit a) :
    ‖∑ n ∈ Ioc (0 : ℕ) N with ((n : ℕ) : ZMod q) = a, f n‖ ≤ E := by
  have hp : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hproj :
      (q.totient : ℂ) * (∑ n ∈ Ioc (0 : ℕ) N with ((n : ℕ) : ZMod q) = a, f n) =
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ∑ n ∈ Ioc (0 : ℕ) N, χ ((n : ℕ) : ZMod q) * f n := by
    simp_rw [sum_filter, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    by_cases h : ((n : ℕ) : ZMod q) = a
    · simp [h]
    · simp [h, Ne.symm h]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← Complex.norm_natCast, ← norm_mul, hproj]
  refine (norm_sum_le _ _).trans ?_
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hχ χ)
    _ = _ := by simp [hc]

/-- A bounded periodic test, with the contribution at nonunits accounted for separately. -/
theorem periodic_bound (f : ℕ → ℂ) (g : ZMod q → ℂ) {E R : ℝ}
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Ioc (0 : ℕ) N, χ ((n : ℕ) : ZMod q) * f n‖ ≤ E)
    (hg : ∀ a, ‖g a‖ ≤ 1)
    (hR : (∑ n ∈ (Ioc (0 : ℕ) N).filter (fun n : ℕ => ¬ IsUnit ((n : ℕ) : ZMod q)), ‖f n‖) ≤ R) :
    ‖∑ n ∈ Ioc (0 : ℕ) N, g ((n : ℕ) : ZMod q) * f n‖ ≤ (q : ℝ) * E + R := by
  let t := (univ : Finset (ZMod q)).filter IsUnit
  have hE := (norm_nonneg _).trans (hχ 1)
  let F (n : ℕ) := g ((n : ℕ) : ZMod q) * f n
  have hsum :
      (∑ a ∈ t, ∑ n ∈ Ioc (0 : ℕ) N with ((n : ℕ) : ZMod q) = a, F n)
        = ∑ n ∈ Ioc (0 : ℕ) N with IsUnit ((n : ℕ) : ZMod q), F n := by
    simpa [t] using sum_fiberwise_eq_sum_filter (Ioc (0 : ℕ) N) t (fun n : ℕ => ((n : ℕ) : ZMod q)) F
  change ‖∑ n ∈ Ioc (0 : ℕ) N, F n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (Ioc (0 : ℕ) N) (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)) F, ← hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ t, E := by
        refine sum_le_sum fun a ha => ?_
        have he : (∑ n ∈ Ioc (0 : ℕ) N with ((n : ℕ) : ZMod q) = a, F n) =
            g a * ∑ n ∈ Ioc (0 : ℕ) N with ((n : ℕ) : ZMod q) = a, f n := by
          rw [mul_sum]
          exact sum_congr rfl fun n hn => by simp only [F, (mem_filter.mp hn).2]
        rw [he, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hg a)).trans
          (residue_bound f hχ a (mem_filter.mp ha).2)
      _ ≤ (q : ℝ) * E := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hE
        exact_mod_cast (show t.card ≤ q by
          simpa [ZMod.card] using card_filter_le (univ : Finset (ZMod q)) IsUnit)
  · refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) hR)
    intro n _
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg _)

end G5.CP19

#print axioms G5.CP19.residue_bound
#print axioms G5.CP19.periodic_bound



-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
