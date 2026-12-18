import DotsTraceCut
import Mathlib.Tactic.FieldSimp

/-! Descent of a negative norm. The argument is Euclidean division
in one polynomial ring and terminates independently of the original degree. -/
set_option autoImplicit false
noncomputable section
namespace DotsTrace
open Polynomial

lemma get_positive {f : ℚ[X]} (hf : orient f<0) (hd : f.natDegree=1) :
    ∃ u : ℚ, 0<u ∧ f.eval u=0 := by
  have hl := leadingCoeff_ne_zero.mpr (neg_ne_zero hf)
  have he : f = C f.leadingCoeff * X + C (f.eval 0) := by
    rw [leadingCoeff,hd,← coeff_zero_eq_eval_zero]
    exact eq_X_add_C_of_natDegree_le_one hd.le
  refine ⟨-orient f/f.leadingCoeff^2,div_pos (neg_pos.mpr hf) (sq_pos_of_ne_zero hl),?_⟩
  conv_lhs => rhs;rw [he]
  simp only [orient,eval_add,eval_mul,eval_C,eval_X]
  field_simp
  ring

theorem descend {p : ℚ[X]} (h₀ : 0<p.eval 0) (hl : 0<p.leadingCoeff)
    (hd : p.natDegree≤2) {f b : ℚ[X]} (hs : orient f<0) (hv : f ∣ X*p+b^2) :
    ∃ u y : ℚ, 0<u ∧ u*p.eval u+y^2=0 := by
  generalize hn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f b with
  | ind n ih =>
    have hn₀ := degree_positive hs
    by_cases hn₁ : f.natDegree=1
    · obtain ⟨u,hu,he⟩ := get_positive hs hn₁
      obtain ⟨g,hg⟩ := hv
      exact ⟨u,b.eval u,hu,by
        simpa [he] using congrArg (Polynomial.eval u) hg⟩
    have h₂ : 2≤n := by omega
    obtain ⟨g,hg,hg',hD⟩ := normalize h₀ hl hs (mod_preserves hv)
    have hsmall : (b%f).natDegree < f.natDegree := natDegree_mod_lt b (by omega)
    have hdeg : (X*p+(b%f)^2).natDegree < 2*n := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_pow,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mp hl.ne'),natDegree_X]
      omega
    exact ih g.natDegree (by omega) hg hg' rfl

/-- The left side is a polynomial divisibility and orientation certificate;
the right side is an actual rational point in the positive u-chart. -/
theorem certificate_iff {p : ℚ[X]} (h₀ : 0<p.eval 0) (hl : 0<p.leadingCoeff)
    (hd : p.natDegree≤2) :
    (∃ f b : ℚ[X], orient f<0 ∧ f ∣ X*p+b^2) ↔
    ∃ u y : ℚ, 0<u ∧ u*p.eval u+y^2=0 := by
  constructor
  · rintro ⟨_,_,hs,hv⟩
    exact descend h₀ hl hd hs hv
  rintro ⟨u,y,hu,he⟩
  refine ⟨X-C u,C y,?_,dvd_iff_isRoot.mpr ?_⟩
  · simpa [orient] using hu
  · simpa [IsRoot] using he

end DotsTrace
#check DotsTrace.descend
#print axioms DotsTrace.descend
#print axioms DotsTrace.certificate_iff
