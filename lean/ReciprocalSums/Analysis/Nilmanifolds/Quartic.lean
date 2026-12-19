import Mathlib
open Polynomial
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The modulus need not be irreducible, squarefree, or monic. -/
theorem quartic_descent (F : ℚ[X]) (hd : F.natDegree ≤ 4) (hn : F.eval 0 < 0)
    (ht : F.coeff 4 < 0)
    (g w : ℚ[X]) (ho : Odd g.natDegree) (hg : g ∣ F - w^2) :
    ∃ x y : ℚ, y^2 = F.eval x := by
  suffices H : ∀ n : ℕ, ∀ g w : ℚ[X], g.natDegree = n → Odd n → g ∣ F - w^2 →
      ∃ x y : ℚ, y^2 = F.eval x from H _ g w rfl ho hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p b hp hodd hdiv
    by_cases h1 : n = 1
    · obtain ⟨x,hx⟩ := p.exists_root_of_natDegree_eq_one (hp.trans h1)
      have h := hx.dvd hdiv
      rw [IsRoot.def,eval_sub,eval_pow] at h
      exact ⟨x,b.eval x,(sub_eq_zero.mp h).symm⟩
    have hn3 : 3 ≤ n := by obtain ⟨k,hk⟩ := hodd; omega
    let r := b % p
    have hr : r.natDegree < n := (natDegree_mod_lt b (by omega : p.natDegree ≠ 0)).trans_eq hp
    have he : p ∣ F - r^2 := by
      obtain ⟨a,ha⟩ := hdiv
      refine ⟨a + (b / p) * (b + r),?_⟩
      have hmod : r = b - p*(b/p) := EuclideanDomain.mod_eq_sub_mul_div _ _
      rw [hmod]
      linear_combination ha
    obtain ⟨q,hq⟩ := he
    have hne : F - r^2 ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      rw [eval_sub,eval_pow,eval_zero] at h0
      nlinarith [sq_nonneg (r.eval 0)]
    have hdeg : (F-r^2).natDegree = n + q.natDegree := by
      have hmul : p * q ≠ 0 := hq ▸ hne
      obtain ⟨hp0,hq0⟩ := mul_ne_zero_iff.mp hmul
      rw [hq,natDegree_mul hp0 hq0,hp]
    by_cases hlo : r.natDegree ≤ 2
    · have h4 : (F-r^2).natDegree = 4 := by
        refine le_antisymm ((natDegree_sub_le _ _).trans (max_le hd (by rw [natDegree_pow]; omega))) ?_
        apply le_natDegree_of_ne_zero
        rw [coeff_sub,show (r^2).coeff 4 = (r.coeff 2)^2 from coeff_pow_of_natDegree_le hlo]
        exact (sub_neg_of_lt (ht.trans_le (sq_nonneg _))).ne
      obtain ⟨k,hk⟩ := hodd
      exact ih q.natDegree (by omega) q r rfl (by rw [show q.natDegree = 1 by omega]; decide)
        ⟨p,hq.trans (mul_comm p q)⟩
    · have hdeg' : (F-r^2).natDegree = 2*r.natDegree := by
        have hlt : F.natDegree < (r^2).natDegree := by
          rw [natDegree_pow]
          exact lt_of_le_of_lt hd (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hlo) (by decide : 0 < 2))
        rw [natDegree_sub_eq_right_of_natDegree_lt hlt,natDegree_pow]
      obtain ⟨k,hk⟩ := hodd
      exact ih q.natDegree (by omega) q r rfl ⟨r.natDegree-k-1,by omega⟩ ⟨p,hq.trans (mul_comm p q)⟩
end ReciprocalSums.Analysis.Nilmanifolds
