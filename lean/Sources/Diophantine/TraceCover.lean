import DotsTracePoint
import DotsExactHeight

/-! A single extension-valued point on a signed two-covering.
The norm sign is on the second covering coordinate; the degree need
not be odd unless this coordinate is prescribed over the base. -/
set_option autoImplicit false
namespace DotsTrace
open DotsExact DotsCurve DotsCover

theorem cover_certificate {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {m : ℚ} (hm : m≠1) {c : E} (hn : Algebra.norm ℚ c<0)
    (h : Cover (algebraMap ℚ E m) 1 c) : Certificate m := by
  have hc : c≠0 := by
    rintro rfl
    simp at hn
  have hm' : algebraMap ℚ E m≠1 := by
    rw [←map_one (algebraMap ℚ E)]
    exact (algebraMap ℚ E).injective.ne hm
  rcases cover_one_to_B hc hm' h with ha | ⟨q,y,hq,hy⟩
  · obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq c).mp ha
    rw [hv,map_pow] at hn
    exact False.elim (hn.not_ge (sq_nonneg _))
  apply norm_certificate _ hy
  rw [map_mul,map_pow]
  exact mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero (Algebra.norm_ne_zero_iff.mpr hq))

theorem odd_cover_certificate {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {m c : ℚ} (hm : m≠1) (hc : c<0) (ho : Odd (Module.finrank ℚ E))
    (h : Cover (algebraMap ℚ E m) 1 (algebraMap ℚ E c)) : Certificate m := by
  apply cover_certificate hm _ h
  rw [Algebra.norm_algebraMap]
  exact ho.pow_neg hc

def SignedCover (m : ℚ) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E)
    (_ : FiniteDimensional ℚ E) (c : E), Algebra.norm ℚ c<0 ∧ Cover (algebraMap ℚ E m) 1 c

theorem signed_iff {m : ℚ} (hm : m≠1) : SignedCover m ↔ Certificate m := by
  constructor
  · rintro ⟨E,d,a,f,c,hn,h⟩
    exact cover_certificate hm hn h
  intro hc
  obtain ⟨x,y,hx,he⟩ := (certificate_point hm).mp hc
  refine ⟨ℚ,inferInstance,inferInstance,inferInstance,x,?_,?_⟩
  · simpa using hx
  · change Cover m 1 x
    exact B_to_cover_one hx.ne (Or.inr ⟨1,y,one_ne_zero,by simpa using he⟩)

theorem sample_iff {K : ℕ} {ε m : ℚ} (s : Sample K ε m) :
    SignedCover m ↔ RankHere m := by
  obtain ⟨-,hm,-,-,-,-,-,-,-,-,-,hu,he,-⟩ := s.gates
  rw [signed_iff hm.ne,certificate_point hm.ne]
  constructor
  · intro h
    unfold RankHere
    rw [he.mp h]
    exact Nat.zero_lt_one
  exact fun h => he.mpr (le_antisymm hu h)

theorem broad_iff (B : ℕ) :
    BroadJoint SignedCover ↔ BroadJoint (RealTestAt B) := by
  rw [broad_compare]
  constructor
  · intro h N hn
    obtain ⟨z,hz,m⟩ := h N hn
    exact ⟨z,hz,(sample_iff ((chosen N hn).ribbon_sample hz)).mp m⟩
  intro h N hn
  obtain ⟨z,hz,m⟩ := h N hn
  exact ⟨z,hz,(sample_iff ((chosen N hn).ribbon_sample hz)).mpr m⟩

theorem full_of_cover (h : BroadJoint SignedCover) : Full :=
  full_of_broad_test ((broad_iff 0).mp h)

end DotsTrace
#check DotsTrace.cover_certificate
#check DotsTrace.odd_cover_certificate
#print axioms DotsTrace.cover_certificate
#print axioms DotsTrace.odd_cover_certificate
#print axioms DotsTrace.signed_iff
#print axioms DotsTrace.sample_iff
#print axioms DotsTrace.broad_iff
#print axioms DotsTrace.full_of_cover
