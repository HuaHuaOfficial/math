import AstraCubeAdjust

/-! The complete local main product stays bounded independently of the cutoff.
Small primes use a telescoping product. Large primes use the pair-density
estimate of DotsCramerCutoff. -/
open Finset AstraMean.Cube DotsCramerCutoff
open scoped Classical
noncomputable section
namespace AstraCramer

variable {r Q p T : ℕ} {P : Finset ℕ}

def envelope (T : ℕ) :=
  ((2*T:ℕ):ℝ)^T * Real.exp (4*(T:ℝ)^2/((2*T:ℕ):ℝ))

theorem factor_nonneg (V : Finset (Vertex r)) (hp : p.Prime) :
    0 ≤ cubeFactor V p := by
  rw [factor_eq V hp.pos]
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  exact div_nonneg (sub_nonneg.mpr (density_le_one V hp.pos)) (pow_nonneg he.le _)

theorem product_bound (V : ℕ → Finset (Vertex r)) (hT : 0 < T)
    (hp : ∀ p ∈ P, p.Prime) (hP : ∀ p ∈ P, p ≤ Q)
    (hV : ∀ p ∈ P, (V p).card ≤ T) :
    |∏ p ∈ P, cubeFactor (V p) p| ≤ envelope T := by
  let lo := P.filter (fun p => p ≤ 2*T)
  let hi := P.filter (fun p => ¬ p ≤ 2*T)
  have hlo : lo ⊆ P := filter_subset .. 
  have hhi : hi ⊆ P := filter_subset ..
  have hpr (p) (h : p ∈ lo) := hp p (hlo h)
  have ha : ∏ p ∈ lo, cubeFactor (V p) p ≤ ((2*T:ℕ):ℝ)^T := by
    rw [adjustment_eq hpr]
    refine (mul_le_of_le_one_right (adjustment_nonneg hpr V) ?_).trans
      (adjustment_bound (Q:=2*T) (by positivity) hpr (fun _ h => (mem_filter.mp h).2)
        V (fun p h => hV p (hlo h)))
    calc
      _ ≤ ∏ _p ∈ lo, (1:ℝ) := prod_le_prod₀
        (fun p h => sub_nonneg.mpr (density_le_one (V p) (hpr p h).pos))
        (fun p _ => sub_le_self _ (density_nonneg ..))
      _ = 1 := prod_const_one
  have he := actual_cutoff_tail hi V (w:=2*T) (L:=Q) (by positivity) le_rfl
    (fun p h => ⟨lt_of_not_ge (mem_filter.mp h).2,
      (hP p (hhi h)).trans (Nat.le_add_left _ _)⟩)
    (fun p h => hV p (hhi h))
  have hb : ∏ p ∈ hi, cubeFactor (V p) p ≤ Real.exp (4*(T:ℝ)^2/((2*T:ℕ):ℝ)) :=
    (sub_le_sub_iff_right (1:ℝ)).mp (abs_le.mp he).2
  rw [abs_of_nonneg (prod_nonneg fun p h => factor_nonneg (V p) (hp p h)),
    ← prod_filter_mul_prod_filter_not P (fun p => p ≤ 2*T)]
  exact mul_le_mul ha hb (prod_nonneg fun p h => factor_nonneg (V p) (hp _ (hhi h)))
    (by positivity)

end AstraCramer
#check AstraCramer.product_bound
#print axioms AstraCramer.factor_nonneg
#print axioms AstraCramer.product_bound
