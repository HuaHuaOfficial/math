import ReciprocalSums.Arithmetic.PrimeIntersections
import ReciprocalSums.Arithmetic.Euler

/-! The empirical moment for the actual Cramér model, with a possibly
different set of surviving vertices at every prime. -/
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.CramerCutoff
open ReciprocalSums.Arithmetic.Local (normalizer)
open scoped Classical
noncomputable section
namespace ReciprocalSums.CramerModel

variable {r p H Q : ℕ} {P : Finset ℕ}

def oneFactor (p : ℕ) (x : ℤ) := if (p:ℤ) ∣ x then 0 else normalizer p

def cramer (P : Finset ℕ) (x : ℤ) := ∏ p ∈ P, oneFactor p x

def adjustment (P : Finset ℕ) (V : ℕ → Finset (Vertex r)) :=
  ∏ p ∈ P, normalizer p ^ (V p).card

def joint (H : ℕ) (P : Finset ℕ) (V : ℕ → Finset (Vertex r)) :=
  ∑ x ∈ valid r H, ∏ p ∈ P, ∏ v ∈ V p, oneFactor p (eval v x)

theorem normalizer_eq (hp : 0 < p) : normalizer p = (1 - 1/(p:ℝ))⁻¹ := by
  unfold normalizer
  rw [one_sub_div (by positivity : (p:ℝ) ≠ 0), inv_div]

theorem normalizer_one (hp : 2 ≤ p) : 1 ≤ normalizer p := by
  have he : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold normalizer
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem adjustment_nonneg (hp : ∀ p ∈ P, p.Prime) (V : ℕ → Finset (Vertex r)) :
    0 ≤ adjustment P V := by
  exact prod_nonneg fun p h => pow_nonneg (zero_le_one.trans (normalizer_one (hp p h).two_le)) _

theorem joint_eq (P : Finset ℕ) (V : ℕ → Finset (Vertex r)) (H : ℕ) :
    joint H P V = adjustment P V * avoid (valid r H) (rawEvent (P:=P) V) := by
  unfold joint avoid
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  split_ifs with ha
  · rw [mul_one]
    refine prod_congr rfl ?_
    intro p hp
    rw [← prod_const]
    refine prod_congr rfl ?_
    intro v hv
    exact ite_eq_right fun hd => ha ⟨p,hp⟩ ⟨v,hv,hd⟩
  · rw [mul_zero]
    obtain ⟨p,hp⟩ := not_forall.mp ha
    obtain ⟨v,hv,hd⟩ := not_not.mp hp
    exact prod_eq_zero p.property (prod_eq_zero hv (ite_eq_left hd))

theorem adjustment_eq (hp : ∀ p ∈ P, p.Prime) (V : ℕ → Finset (Vertex r)) :
    ∏ p ∈ P, cubeFactor (V p) p =
      adjustment P V * ∏ p ∈ P, (1 - localDensity (V p) p) := by
  unfold adjustment
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p h
  rw [factor_eq _ (hp _ h).pos,normalizer_eq (hp _ h).pos,inv_pow,div_eq_mul_inv,mul_comm]

theorem joint_bound (V : ℕ → Finset (Vertex r)) (m : ℕ) (hQ : 0 < Q)
    (hp : ∀ p ∈ P, p.Prime) (hP : ∀ p ∈ P, p ≤ Q) (hH : (r+2)*Q^(2*m+1) ≤ H) :
    |joint H P V - ((valid r H).card:ℝ) * ∏ p ∈ P, cubeFactor (V p) p| ≤
      adjustment P V * transferCost P.card m (valid r H).card
        (∑ p ∈ P, localDensity (V p) p) (residueError r H (Q^(2*m+1))) := by
  rw [joint_eq,adjustment_eq hp,mul_left_comm ((valid r H).card:ℝ),← mul_sub,abs_mul,
    abs_of_nonneg (adjustment_nonneg hp V)]
  exact mul_le_mul_of_nonneg_left (actual_avoid V m hQ hp hP hH) (adjustment_nonneg hp V)

end ReciprocalSums.CramerModel
