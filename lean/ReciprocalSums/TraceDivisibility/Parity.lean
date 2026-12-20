import ReciprocalSums.TraceDivisibility.Reflect

/-! Two rational valuation parities detect the obstruction in any
representatives of the conjugation-fixed square classes. No choice
of a square root changes the outcome. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation ReciprocalSums.Diophantine.Parity
open scoped Classical
variable {a b m ε A B : ℚ} {p r K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

omit hP in
lemma change_tag (hd : Cuts (-(p:ℚ)) χ)
    {x : cutField χ} (ha : a≠0) (hA : A≠0) (hx : x≠0)
    (hu : IsSquare (fieldParam χ a/x)) (hU : IsSquare (fieldParam χ A/x)) :
    IsSquare (a/A) ∨ IsSquare (a/A/(-(p:ℚ))) := by
  apply cut_square_cases hd (div_ne_zero ha hA)
  unfold fieldParam
  rw [map_div₀]
  exact (sq_congr hx ((map_ne_zero_iff _ (algebraMap ℚ (cutField χ)).injective).mpr hA) hU _).mp hu

lemma first_bit (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hn : r≠p)
    {x : cutField χ} (ha : a≠0) (hA : A≠0) (hx : x≠0)
    (hu : IsSquare (fieldParam χ a/x)) (hU : IsSquare (fieldParam χ A/x)) :
    E r a ↔ E r A := by
  apply (E.div_iff hr ha hA).mp
  rcases change_tag hd ha hA hx hu hU with h|h
  · exact E.square hr h
  exact (E.of_ratio hr (div_ne_zero ha hA) hd.ne h).mpr
    ((E.neg r p).mpr ((E.prime hr hP.out).mpr hn))

lemma second_bit (hd : Cuts (-(p:ℚ)) χ)
    {y : cutField χ} (hb : b≠0) (hB : B≠0) (hy : y≠0)
    (hu : IsSquare (fieldParam χ b/y)) (hU : IsSquare (fieldParam χ B/y)) (he : E p b) :
    b<0 ↔ (B<0 ↔ E p B) := by
  rcases change_tag hd hb hB hy hu hU with hh|hh
  · have hs := (E.of_ratio hP.out hb hB hh).mp he
    rw [iff_true_intro hs,iff_true]
    have hq : 0 < b/B := lt_of_le_of_ne hh.nonneg (div_ne_zero hb hB).symm
    rcases div_pos_iff.mp hq with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact iff_of_false h₀.not_gt h₁.not_gt
    exact iff_of_true h₀ h₁
  have hs : ¬E p B := by
    intro hu'
    apply (E.prime hP.out hP.out).mp _ rfl
    apply (E.neg p p).mp
    exact (E.of_ratio hP.out (div_ne_zero hb hB) hd.ne hh).mp
      ((E.div_iff hP.out hb hB).mpr (iff_of_true he hu'))
  rw [iff_false_intro hs,iff_false,not_lt]
  have hq : 0 < b/B/(-(p:ℚ)) := lt_of_le_of_ne hh.nonneg
    (div_ne_zero (div_ne_zero hb hB) hd.ne).symm
  have hp : (0:ℚ)<p := by exact_mod_cast hP.out.pos
  have hn := ((div_pos_iff.mp hq).resolve_left
    (fun hh => (neg_neg_of_pos hp).not_gt hh.2)).1
  rcases div_neg_iff.mp hn with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact iff_of_false h₀.not_gt h₁.not_ge
  exact iff_of_true h₀ h₁.le

theorem bits (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hr : r.Prime) (hm : ¬E r m)
    {x y : cutField χ} (hx : x≠0) (hy : y≠0)
    (hc : Cover (fieldParam χ m) x y)
    (hA : A≠0) (hB : B≠0)
    (hX : IsSquare (fieldParam χ A/x)) (hY : IsSquare (fieldParam χ B/y)) :
    ¬ Branch (fieldParam χ m) x y ↔ ((B<0 ↔ E p B) ↔ E r A) := by
  have hn : r≠p := by
    rintro rfl
    exact hm (Sq.even (a:=m) h.2.2.2.1)
  obtain ⟨a,b,ha,hb,hc',hu,hv⟩ := over_classes s h hd hx hy hc
  have hl := Every.of_cover hc'
  rw [branch_exact s h hd ha hb hl hx hy hu hv,rational_sign s hr hm ha hb hl,
    first_bit hd hr hn ha hA hx hu hX,
    second_bit hd hb hB hy hv hY (even_every s h ha hb hl).2]

end ReciprocalSums.TraceDivisibility
