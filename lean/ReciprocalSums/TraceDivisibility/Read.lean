import ReciprocalSums.TraceDivisibility.Code

/-! Read the relative obstruction by one trace, one rational square
root per tag, two valuations and one sign. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation ReciprocalSums.Diophantine.Parity
open scoped Classical
variable {m ε : ℚ} {p r K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

def Read (p r : ℕ) (χ : Quad ℚ) (x y : cutField χ) : Prop :=
  (tag χ y < 0 ↔ Even (padicValRat p (tag χ y))) ↔ Even (padicValRat r (tag χ x))

theorem read_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hm : ¬E r m)
    {x y : cutField χ} (hx : x≠0) (hy : y≠0) (hc : Cover (fieldParam χ m) x y) :
    Read p r χ x y ↔ ¬Branch (fieldParam χ m) x y := by
  obtain ⟨hs,ht⟩ := absolute_square s h hd hx hy hc
  obtain ⟨hA,hX⟩ := tag_valid hd hx hs
  obtain ⟨hB,hY⟩ := tag_valid hd hy ht
  exact (bits s h hd hr hm hx hy hc hA hB hX hY).symm

variable {L : Type*} [Field L] [Algebra (cutField χ) L] [FiniteDimensional (cutField χ) L]

theorem read_norm_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hm : ¬E r m)
    {x y : L} (hx : x≠0) (hu : x≠1)
    (hy : y^2=x*(x-1)*(x-algebraMap (cutField χ) L (fieldParam χ m))) :
    Read p r χ (Algebra.norm (cutField χ) x) (Algebra.norm (cutField χ) (x-1)) ↔
    ¬Branch (fieldParam χ m) (Algebra.norm (cutField χ) x) (Algebra.norm (cutField χ) (x-1)) := by
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  exact read_iff s h hd hr hm (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu))
    (ReciprocalSums.Diophantine.Trace.Pair.norm_x hn hl hx hu hy)

theorem one_read (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hm : ¬E r m)
    {x y : L} (hx : x≠0) (hu : x≠1)
    (hy : y^2=x*(x-1)*(x-algebraMap (cutField χ) L (fieldParam χ m)))
    (hs : Read p r χ (Algebra.norm (cutField χ) x) (Algebra.norm (cutField χ) (x-1))) :
    RankHere m :=
  relative_to_rank L s h hd ⟨x,y,hx,hu,hy,(read_norm_iff s h hd hr hm hx hu hy).mp hs⟩

theorem odd_read (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hm : ¬E r m)
    (ho : Odd (Module.finrank (cutField χ) L)) :
    (∃ x y : L,x≠0 ∧ x≠1 ∧ y^2=x*(x-1)*(x-algebraMap (cutField χ) L (fieldParam χ m)) ∧
      Read p r χ (Algebra.norm (cutField χ) x) (Algebra.norm (cutField χ) (x-1))) ↔ RankHere m := by
  constructor
  · rintro ⟨x,y,hx,hu,hy,hs⟩
    exact one_read s h hd hr hm hx hu hy hs
  intro hR
  obtain ⟨x,y,hx,hu,hy,hb⟩ := (relative_iff L s h hd ho).mpr hR
  exact ⟨x,y,hx,hu,hy,(read_norm_iff s h hd hr hm hx hu hy).mpr hb⟩

end ReciprocalSums.TraceDivisibility
