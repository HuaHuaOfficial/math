import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Univariate elimination over ℚ by a sign in the norm.
No number field, separability or irreducibility assumption is needed. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Diophantine.Trace
open Polynomial

def orient (f : ℚ[X]) : ℚ := f.eval 0 * f.leadingCoeff

lemma orient_mul (f g : ℚ[X]) : orient (f*g)=orient f*orient g := by
  simp only [orient,eval_mul,leadingCoeff_mul]
  ring

lemma neg_ne_zero {f : ℚ[X]} (hf : orient f < 0) : f ≠ 0 := by
  rintro rfl
  simp [orient] at hf

lemma neg_at_zero {f : ℚ[X]} (hf : orient f < 0) : f.eval 0 ≠ 0 := by
  intro h
  simp [orient,h] at hf

lemma degree_positive {f : ℚ[X]} (hf : orient f < 0) : 0 < f.natDegree := by
  by_contra! h
  have hz : f.natDegree=0 := Nat.eq_zero_of_le_zero h
  unfold orient leadingCoeff at hf
  rw [hz,coeff_zero_eq_eval_zero] at hf
  exact (mul_self_nonneg _).not_gt hf

lemma cubic_lc {p : ℚ[X]} (hp : 0 < p.leadingCoeff) (b : ℚ[X]) :
    0 < (X*p+b^2).leadingCoeff := by
  have hc : 0 < (X*p).leadingCoeff := by simpa using hp
  have hb : 0 ≤ (b^2).leadingCoeff := by rw [leadingCoeff_pow];positivity
  rcases lt_trichotomy (X*p).degree (b^2).degree with h|h|h
  · rw [leadingCoeff_add_of_degree_lt h]
    have h₁ : b^2 ≠ 0 := by
      intro he
      rw [he,degree_zero] at h
      exact (not_lt_of_ge bot_le) h
    exact lt_of_le_of_ne hb (leadingCoeff_ne_zero.mpr h₁).symm
  · have he := add_pos_of_pos_of_nonneg hc hb
    rw [leadingCoeff_add_of_degree_eq h he.ne']
    exact he
  · rw [leadingCoeff_add_of_degree_lt' h]
    exact hc

lemma mod_preserves {p f b : ℚ[X]} (hd : f ∣ X*p+b^2) :
    f ∣ X*p+(b % f)^2 := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨g - b/f*(b + b%f),?_⟩
  have h : b%f + f*(b/f)=b := EuclideanDomain.mod_add_div b f
  calc
    X*p+(b % f)^2 = X*p+b^2-(f*(b/f))*(b+b%f) := by
      rw [show f*(b/f)=b-b%f by exact eq_sub_of_add_eq' h]
      ring
    _ = f*(g - b/f*(b + b%f)) := by rw [hg]; ring

/-- Drop the root at zero if it is present. The surviving divisor
retains its sign orientation because p(0)>0. -/
lemma normalize {p f b : ℚ[X]} (h₀ : 0 < p.eval 0) (hl : 0 < p.leadingCoeff)
    (hf : orient f < 0) (hd : f ∣ X*p+b^2) :
    ∃ g : ℚ[X], orient g < 0 ∧ g ∣ X*p+b^2 ∧
      f.natDegree+g.natDegree ≤ (X*p+b^2).natDegree := by
  obtain ⟨r,hr⟩ := hd
  have hp := cubic_lc hl b
  have hn : r ≠ 0 := by
    rintro he
    simp [hr,he] at hp
  have hD : (X*p+b^2).natDegree=f.natDegree+r.natDegree := by
    rw [hr,natDegree_mul (neg_ne_zero hf) hn]
  have hsign (g : ℚ[X]) (h : 0<orient (f*g)) : orient g<0 := by
    rw [orient_mul] at h
    by_contra! he
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hf.le he)
  rcases eq_or_ne (b.eval 0) 0 with hb | hb
  · have he : (f*r).eval 0=0 := by simp [←hr,hb]
    rw [eval_mul] at he
    have he' := (mul_eq_zero.mp he).resolve_left (neg_at_zero hf)
    obtain ⟨g,rfl⟩ := ((X_dvd_iff (f:=r)).mpr (by rw [coeff_zero_eq_eval_zero];exact he'))
    obtain ⟨u,rfl⟩ := ((X_dvd_iff (f:=b)).mpr (by rw [coeff_zero_eq_eval_zero];exact hb))
    have hx : p+X*u^2=f*g := by
      apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
      linear_combination hr
    have hg : orient g<0 := by
      apply hsign
      have hl' : 0 < (f*g).leadingCoeff := by simpa [hr] using hp
      exact mul_pos (by simpa [←hx] using h₀) hl'
    refine ⟨g,hg,⟨f*X,by rw [hr];ring⟩,?_⟩
    rw [hD,natDegree_mul X_ne_zero (neg_ne_zero hg)]
    omega
  · refine ⟨r,hsign r ?_,⟨f,hr.trans (mul_comm _ _)⟩,hD.ge⟩
    rw [←hr]
    exact mul_pos (by simpa using sq_pos_of_ne_zero hb) hp

end ReciprocalSums.Diophantine.Trace
