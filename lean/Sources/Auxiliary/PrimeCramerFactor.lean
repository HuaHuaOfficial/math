import Mathlib

noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsCramerCutoff

theorem bernoulli_quadratic_error (a : ℕ) {u : ℝ} (h0 : 0≤u) (h1 : u≤1) :
    let E := (1-u)^a-(1-(a:ℝ)*u)
    0≤E ∧ E≤(a:ℝ)^2*u^2 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    let E := (1-u)^a-(1-(a:ℝ)*u)
    have hE : 0≤E ∧ E≤(a:ℝ)^2*u^2 := ih
    have he : (1-u)^(a+1)-(1-((a+1:ℕ):ℝ)*u) =
        (1-u)*E+(a:ℝ)*u^2 := by
      dsimp [E]
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hE.1)
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · calc
        _ ≤ E+(a:ℝ)*u^2 := by
          gcongr
          exact mul_le_of_le_one_left hE.1 (by linarith)
        _ ≤ (a:ℝ)^2*u^2+(a:ℝ)*u^2 := add_le_add hE.2 le_rfl
        _ ≤ _ := by
          rw [Nat.cast_add,Nat.cast_one]
          have hh : (a:ℝ)^2+(a:ℝ) ≤ ((a:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) a]
          nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

/-- The inverse-density normalization leaves a second-order local
factor, once the two-vertex Bonferroni estimate is supplied. -/
theorem local_factor_error (a : ℕ) {u g : ℝ}
    (h0 : 0≤u) (h1 : u≤1) (hu : (a:ℝ)*u≤1/2)
    (hg : |g-(a:ℝ)*u|≤(a:ℝ)^2*u^2) :
    |(1-g)/(1-u)^a-1| ≤ 4*(a:ℝ)^2*u^2 := by
  let d := (1-u)^a
  let E := d-(1-(a:ℝ)*u)
  have hE : 0≤E ∧ E≤(a:ℝ)^2*u^2 := bernoulli_quadratic_error a h0 h1
  have hd : (1/2:ℝ)≤d := by dsimp [E] at hE; linarith
  have hd' : 0<d := lt_of_lt_of_le (by norm_num) hd
  have hdiff : |(1-g)-d| ≤ 2*(a:ℝ)^2*u^2 := by
    have he : (1-g)-d = ((a:ℝ)*u-g) + -E := by dsimp [E]; ring
    rw [he]
    calc
      _ ≤ |(a:ℝ)*u-g|+|-E| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm,abs_neg,abs_of_nonneg hE.1]; linarith [hE.2]
  change |(1-g)/d-1|≤_
  have hdiv : (1-g)/d-1=((1-g)-d)/d := by field_simp [ne_of_gt hd']
  rw [hdiv,abs_div,abs_of_pos hd']
  apply (div_le_iff₀ hd').2
  exact hdiff.trans (by nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0≤4*(a:ℝ)^2*u^2)])

theorem prod_error_le_exp {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f δ : ι→ℝ) (hδ : ∀ i∈s, |f i-1|≤δ i) :
    |(∏ i∈s,f i)-1| ≤ Real.exp (∑ i∈s,δ i)-1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0≤δ a := (abs_nonneg _).trans (hδ a (mem_insert_self _ _))
    have hs := ih (fun i hi => hδ i (mem_insert_of_mem hi))
    let p := ∏ i∈s,f i
    let t := ∑ i∈s,δ i
    have hP : |p| ≤ Real.exp t := by
      have hc : |p| = |(p-1)+1| := by ring_nf
      rw [hc]
      calc
        _ ≤ |p-1|+|(1:ℝ)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_one]; change |p-1| ≤ Real.exp t-1 at hs; linarith
    rw [prod_insert ha,sum_insert ha,Real.exp_add]
    have he : f a*p-1=(f a-1)*p+(p-1) := by ring
    change |f a*p-1| ≤ Real.exp (δ a) * Real.exp t - 1
    rw [he]
    calc
      _ ≤ |(f a-1)*p|+|p-1| := abs_add_le _ _
      _ ≤ δ a * Real.exp t + (Real.exp t-1) := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul (hδ a (mem_insert_self _ _)) hP (abs_nonneg _) ha0) hs
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ a)) (Real.exp_pos t).le
        nlinarith

theorem inverse_square_tail (w L : ℕ) (hw : 0<w) :
    (∑ j∈range L, 1/((w:ℝ)+j+1)^2) ≤ 1/(w:ℝ) - 1/((w:ℝ)+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h0 : 0<(w:ℝ)+L := by positivity
    have h1 : 0<(w:ℝ)+L+1 := by positivity
    have ha : 1/((w:ℝ)+L+1)^2 ≤ 1/((w:ℝ)+L)-1/((w:ℝ)+L+1) := by
      field_simp
      nlinarith
    rw [← add_assoc]
    linarith

#print axioms bernoulli_quadratic_error
#print axioms local_factor_error
#print axioms prod_error_le_exp
#print axioms inverse_square_tail
end DotsCramerCutoff
