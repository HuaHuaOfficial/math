import ReciprocalSums.TraceDivisibility.Gate

/-! The rational obstruction is exactly one sign and one valuation.
Here it is recognized on every everywhere soluble pair, not merely
on the pairs that happened to be obtained from a point. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation ReciprocalSums.Diophantine.Parity
open scoped Classical
variable {a b m ε : ℚ} {r K : ℕ}

lemma rational_sign (s : Sample K ε m) (hr : r.Prime) (hm : ¬E r m)
    (ha : a≠0) (hb : b≠0) (hc : Every m a b) :
    ¬Branch m a b ↔ (b<0 ↔ E r a) := by
  obtain ⟨h₀,h₁,-⟩ := s.gates
  rcases (ReciprocalSums.Diophantine.Trace.sample_small s).1 a ha (hc.project ha hb h₀.ne') with hu|hu
  · have he := E.square hr hu
    have hnm : ¬IsSquare (m/a) := fun hq =>
      hm (((E.div_iff hr h₀.ne' ha).mp (E.square hr hq)).mpr he)
    have hB := hc.square ha hb h₁.ne hu
    constructor
    · intro hn
      refine iff_of_true ?_ he
      by_contra! hh
      rcases ReciprocalSums.Arithmetic.Twisted.B_positive s (lt_of_le_of_ne hh hb.symm) hB with hv|hv
      · exact hn (.inl ⟨hu,hv⟩)
      exact hn (.inr (.inr (.inl ⟨hu,by simpa using hv.inv⟩)))
    intro h
    have hh := h.mpr he
    rintro (⟨-,ht⟩|⟨ht,-⟩|⟨-,ht⟩|⟨ht,-⟩)
    · exact hh.not_ge ht.nonneg
    · exact hnm ht
    · exact (div_neg_of_pos_of_neg (sub_pos.mpr h₁) hh).not_ge ht.nonneg
    exact hnm ht
  have he : ¬E r a := fun hh => hm (((E.div_iff hr ha h₀.ne').mp (E.square hr hu)).mp hh)
  have hnm : ¬IsSquare a := fun hh => he (E.square hr hh)
  have ht : IsSquare (m/a) := by simpa using hu.inv
  have hB := hc.other ha hb h₁.ne h₀.ne' hu
  constructor
  · intro hn
    refine iff_of_false ?_ he
    intro hh
    rcases ReciprocalSums.Arithmetic.Twisted.B_positive s (neg_pos.mpr hh) hB with hv|hv
    · exact hn (.inr (.inl ⟨ht,by simpa [neg_div,one_div] using hv.inv⟩))
    exact hn (.inr (.inr (.inr ⟨ht,by
      rw [show (m-1)/b=((-b)/(1-m))⁻¹ by rw [inv_div];ring]
      exact hv.inv⟩)))
  intro h
  have hh := lt_of_le_of_ne (not_lt.mp (mt h.mp he)) hb.symm
  rintro (⟨hx,-⟩|⟨-,hx⟩|⟨hx,-⟩|⟨-,hx⟩)
  · exact hnm hx
  · exact (div_neg_of_neg_of_pos (by norm_num : (-1:ℚ)<0) hh).not_ge hx.nonneg
  · exact hnm hx
  exact (div_neg_of_neg_of_pos (sub_neg.mpr h₁) hh).not_ge hx.nonneg

end ReciprocalSums.TraceDivisibility
