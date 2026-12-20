import ReciprocalSums.TraceDivisibility.Relative

/-! A rational point witnessed by the sign/valuation criterion gives
a non-branch class in *each* of the admissible quadratic companions. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

def PointTest (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ (x y : cutField χ), x≠0 ∧ x≠1 ∧ y^2=x*(x-1)*(x-fieldParam χ m) ∧
    ¬ Branch (fieldParam χ m) x (x-1)

lemma point_cover {k : Type*} [Field k] [CharZero k] {m x y : k}
    (hn : m≠0) (hl : m≠1) (hx : x≠0) (hu : x≠1)
    (hy : y^2=x*(x-1)*(x-m)) : Cover m x (x-1) :=
  (cover_iff_kummer hx (sub_ne_zero.mpr hu) hn hl).mpr
    (.inr (.inr (.inr ⟨x,y,hx,hu,hy,by rw [div_self hx];exact IsSquare.one,
      by rw [div_self (sub_ne_zero.mpr hu)];exact IsSquare.one⟩)))

theorem point_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : PointTest m χ ↔ RankHere m := by
  obtain ⟨hn,hl,hs,-⟩ := geom_values s hd hP.out
  constructor
  · rintro ⟨x,y,hx,hx',hy,hb⟩
    exact relative_rank s h hd hx (sub_ne_zero.mpr hx') (point_cover hn hl hx hx' hy) hb
  intro hr
  obtain ⟨x,y,hx,hx',hy,ht⟩ := ReciprocalSums.Diophantine.Trace.sample_rational s hr
  have hb := sub_ne_zero.mpr hx'.ne
  have hb' := sub_neg.mpr hx'
  let j := algebraMap ℚ (cutField χ)
  have hj : j x ≠ 0 := (map_ne_zero_iff _ j.injective).mpr hx
  have hj' : j x ≠ 1 := by rw [←map_one j]; exact j.injective.ne hx'.ne
  have hu := s.gates.2.1
  have hg := Every.of_cover (point_cover s.gates.1.ne' hu.ne hx hx'.ne hy)
  have he := (even_every s h hx hb hg).2
  have h₁ : ReciprocalSums.Diophantine.Parity.E p (1-m) := ReciprocalSums.Diophantine.Parity.Sq.even (a:=1-m) (p:=p) h.2.2.2.2.1
  have h₂ := sub_ne_zero.mpr hu.ne'
  have h₃ := (ReciprocalSums.Diophantine.Parity.E.div_iff hP.out h₂ hb).mpr (iff_of_true h₁ he)
  have h₄ : ¬IsSquare (fieldParam χ m / j x) := by
    intro hh
    apply hs
    simpa only [div_mul_cancel₀ _ hj] using hh.mul (ht.map j)
  refine ⟨j x,j y,hj,hj',?_,?_⟩
  · simpa only [map_pow,map_mul,map_sub,map_one] using congrArg j hy
  rintro (⟨-,hh⟩|⟨hh,-⟩|⟨-,hh⟩|⟨hh,-⟩)
  · rw [←map_one j,←map_sub] at hh
    exact hb'.not_ge ((cut_square_even hd hP.out hb he).mp hh).nonneg
  · exact h₄ hh
  · change IsSquare ((1-j m)/(j x-1)) at hh
    rw [←map_one j,←map_sub,←map_sub,←map_div₀] at hh
    exact (div_neg_of_pos_of_neg (sub_pos.mpr hu) hb').not_ge
      ((cut_square_even hd hP.out (div_ne_zero h₂ hb) h₃).mp hh).nonneg
  exact h₄ hh

end ReciprocalSums.TraceDivisibility
