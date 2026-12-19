import ReciprocalSums.Analysis.Nilmanifolds.Field
import ReciprocalSums.Diophantine.SourceLanding
open Polynomial Module ReciprocalSums.Diophantine.Cover ReciprocalSums.EllipticCurves
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 1500000

def quartic (m b : ℚ) : ℚ[X] :=
  C (b^3)*X^4 + C (2*(1+m)*b^2)*X^2 + C (b*(1-m)^2)

theorem bounds {m b : ℚ} (hm : m ≠ 1) (hb : b < 0) :
    (quartic m b).natDegree ≤ 4 ∧ (quartic m b).eval 0 < 0 ∧ (quartic m b).coeff 4 < 0 := by
  unfold quartic
  refine ⟨by compute_degree!,?_,?_⟩
  · simpa using mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.symm))
  · have h : b^3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb.ne) hb
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    norm_num
    exact h

theorem rational_B {m b x y : ℚ} (hm : m ≠ 1) (hb : b < 0)
    (hy : y^2 = (quartic m b).eval x) : B m b := by
  have hx : x ≠ 0 := by
    intro he
    subst x
    exact (not_lt_of_ge (sq_nonneg y)) (hy.trans_lt (bounds hm hb).2.1)
  refine Or.inr ⟨x,x*y,hx,?_⟩
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hy
  rw [mul_pow,hy]
  ring

/-- Odd-degree descent for the concrete negative square class.
Neither normality nor any archimedean sign at an extension place is needed. -/
theorem odd_cover {m b : ℚ} (hm : m ≠ 1) (hb : b < 0)
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hd : Odd (finrank ℚ E))
    (hc : Cover (algebraMap ℚ E m) 1 (algebraMap ℚ E b)) :
    Cover m 1 b := by
  have hi := (algebraMap ℚ E).injective
  have hm' : algebraMap ℚ E m ≠ 1 := by rw [←map_one (algebraMap ℚ E)]; exact hi.ne hm
  have hb' : algebraMap ℚ E b ≠ 0 := by rw [←map_zero (algebraMap ℚ E)]; exact hi.ne hb.ne
  apply B_to_cover_one hb.ne
  rcases cover_one_to_B hb' hm' hc with h | ⟨x,y,hx,hy⟩
  · exact Or.inl (odd_square hd b h)
  have hs : IsSquare (aeval x (quartic m b)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨y/x,?_⟩
    rw [div_pow,hy]
    simp only [quartic,map_add,map_mul,map_pow,aeval_C,aeval_X,map_one,map_sub,map_ofNat]
    field_simp

  obtain ⟨h1,h2,h3⟩ := bounds hm hb
  obtain ⟨a,c,he⟩ := odd_point hd _ h1 h2 h3 x hs
  exact rational_B hm hb he

theorem sample_rank {K : ℕ} {ε m b : ℚ} (s : Sample K ε m)
    (hb : b < 0)
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hd : Odd (finrank ℚ E))
    (hc : Cover (algebraMap ℚ E m) 1 (algebraMap ℚ E b)) :
    finrank ℤ (Points m) = 1 := by
  obtain ⟨_,hl,_,_,_,_,_,_,_,_,_,_,hn,_⟩ := s.gates
  exact hn.mp (negative_of_cover hb hl.ne (odd_cover hl.ne hb hd hc))

end ReciprocalSums.Analysis.Nilmanifolds
