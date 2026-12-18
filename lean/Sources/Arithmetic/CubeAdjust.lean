import AstraCubeJoint

/-! Uniform estimates for the finite Cramér model. A telescoping product
over all integers suffices. No asymptotic distribution of primes is used. -/
open Finset AstraMean.Cube DotsCramerCutoff
open AstraLocal (normalizer)
open scoped Classical
noncomputable section
namespace AstraCramer

variable {r Q p T H : ℕ} {P : Finset ℕ}

theorem exp_density (V : Finset (Vertex r)) (hp : p.Prime) :
    Real.exp (localDensity V p) ≤ normalizer p ^ V.card := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he : Real.exp (1/(p:ℝ)) ≤ normalizer p := by
    rw [normalizer_eq hp.pos,← one_div (1-1/(p:ℝ))]
    exact Real.exp_bound_div_one_sub_of_interval (by positivity)
      ((div_lt_one (by linarith)).mpr h)
  refine (Real.exp_le_exp.mpr (density_le V hp.pos)).trans ?_
  rw [← mul_one_div,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem exp_density_sum (hp : ∀ p ∈ P, p.Prime) (V : ℕ → Finset (Vertex r)) :
    Real.exp (2*∑ p ∈ P, localDensity (V p) p) ≤ adjustment P V ^ 2 := by
  rw [two_mul,Real.exp_add,← sq,Real.exp_sum]
  apply pow_le_pow_left₀
  · exact prod_nonneg fun p _ => (Real.exp_pos _).le
  · exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun p h => exp_density (V p) (hp p h))

theorem telescoping (Q : ℕ) (hQ : 1 ≤ Q) :
    ∏ p ∈ Icc 2 Q, normalizer p = (Q:ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    simp only [normalizer,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp

theorem adjustment_bound (hQ : 0 < Q) (hp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, p ≤ Q) (V : ℕ → Finset (Vertex r))
    (hV : ∀ p ∈ P, (V p).card ≤ T) : adjustment P V ≤ (Q:ℝ)^T := by
  have hn (p) (h : p ∈ P) := normalizer_one (hp p h).two_le
  have hle : ∏ p ∈ P, normalizer p ≤ (Q:ℝ) := by
    rw [← telescoping Q hQ]
    exact prod_le_prod_of_subset_of_one_le₀
      (fun p h => mem_Icc.mpr ⟨(hp p h).two_le,hP p h⟩)
      (fun p h => zero_le_one.trans (hn p h))
      (fun p h _ => normalizer_one (mem_Icc.mp h).1)
  refine le_trans ?_ (pow_le_pow_left₀
    (prod_nonneg fun p h => zero_le_one.trans (hn p h)) hle T)
  rw [← prod_pow]
  exact prod_le_prod₀ (fun p h => pow_nonneg (zero_le_one.trans (hn p h)) _)
    (fun p h => pow_le_pow_right₀ (hn p h) (hV p h))

def jointCost (r H Q T m : ℕ) :=
  (Q:ℝ)^T * (truncCost Q (2*m+1) * residueError r H (Q^(2*m+1)) +
    ((valid r H).card:ℝ) * (((Q:ℝ)^T)^2 / (2:ℝ)^(2*m+1)))

theorem joint_uniform (V : ℕ → Finset (Vertex r)) (m : ℕ) (hQ : 0 < Q)
    (hp : ∀ p ∈ P, p.Prime) (hP : ∀ p ∈ P, p ≤ Q)
    (hV : ∀ p ∈ P, (V p).card ≤ T) (hH : (r+2)*Q^(2*m+1) ≤ H) :
    |joint H P V - ((valid r H).card:ℝ) * ∏ p ∈ P, cubeFactor (V p) p| ≤
      jointCost r H Q T m := by
  have ha := adjustment_bound hQ hp hP V hV
  have he := (exp_density_sum hp V).trans
    (pow_le_pow_left₀ (adjustment_nonneg hp V) ha 2)
  have hn : P.card ≤ Q := by
    have hs : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hP p h⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs
  refine (joint_bound V m hQ hp hP hH).trans ?_
  unfold jointCost transferCost truncCost residueError
  gcongr

end AstraCramer
#check AstraCramer.joint_uniform
#print axioms AstraCramer.exp_density_sum
#print axioms AstraCramer.adjustment_bound
#print axioms AstraCramer.joint_uniform
