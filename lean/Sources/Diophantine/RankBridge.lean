import DotsRank

/-! Exact rank/cover equivalences on the selected split curve.
An upper bound of eight is sufficient for the forward implication;
the converse uses a full eight locally soluble classes. -/
namespace DotsCurve
open DotsCover DotsSelected DotsProbe
variable {m c : ℚ}

def HasNegativeX (m : ℚ) : Prop :=
  ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)

def SplitHasse (m : ℚ) : Prop :=
  ∀ a b : ℚ, a≠0 → b≠0 → Every m a b → Cover m a b

theorem split_of_rank (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (hu : Nat.card (Classes m)≤8) (hr : 0 < Module.finrank ℤ (Points m)) :
    SplitHasse m :=
  fun _ _ ha hb h => transfer hm hl (hu.trans ((rank_or_card hm hl).mpr hr)) ha hb h

theorem all_iff_surjective (hm : m≠0) (hl : m≠1) :
    SplitHasse m ↔ Function.Surjective (descent hm hl) := by
  constructor
  · intro h x
    refine Quotient.inductionOn x ?_
    intro v
    exact (in_range_iff hm hl v).mpr (h _ _ v.property.1 v.property.2.1 v.property.2.2)
  intro h a b ha hb he
  let v : PairRep m := ⟨(a,b),ha,hb,he⟩
  exact (in_range_iff hm hl v).mp (h _)

theorem split_iff_rank (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (h8 : Nat.card (Classes m)=8) :
    SplitHasse m ↔ 0 < Module.finrank ℤ (Points m) := by
  refine ⟨fun h => (rank_or_card hm hl).mp ?_,split_of_rank hm hl h8.le⟩
  have he := Nat.card_eq_of_bijective _
    ⟨descent_injective hm hl,(all_iff_surjective hm hl).mp h⟩
  exact (he.trans h8).symm.le

theorem negative_of_rank (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (hu : Nat.card (Classes m)≤8) (hc : c<0) (he : Every m 1 c)
    (hr : 0 < Module.finrank ℤ (Points m)) : HasNegativeX m :=
  negative_of_cover hc hl (split_of_rank hm hl hu hr 1 c one_ne_zero hc.ne he)

theorem negative_iff_rank (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    [Finite (Classes m)] (h8 : Nat.card (Classes m)=8)
    (hc : c<0) (he : Every m 1 c) :
    HasNegativeX m ↔ 0 < Module.finrank ℤ (Points m) := by
  have hb := (every_one_iff hc.ne hl.ne).mp he
  exact (all_iff_negative hm hl hms hls ⟨inferInstance,h8.le⟩ hc hb).symm.trans
    (split_iff_rank hm hl.ne h8)

theorem cover_iff_rank (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    [Finite (Classes m)] (h8 : Nat.card (Classes m)=8)
    (hc : c<0) (he : Every m 1 c) :
    Cover m 1 c ↔ 0 < Module.finrank ℤ (Points m) :=
  ⟨fun h => (negative_iff_rank hm hl hms hls h8 hc he).mp (negative_of_cover hc hl.ne h),
    fun hr => split_of_rank hm hl.ne h8.le hr 1 c one_ne_zero hc.ne he⟩

theorem selected_equivalences {d X Y Q W U V R K M k : ℕ} {G : ℕ → Prop}
    (h : Input d X Y Q W U V R K M k m) (probes : Probes d Q G) :
    ∃ c : ℚ, c<0 ∧ Every m 1 c ∧ Finite (Classes m) ∧ Nat.card (Classes m)=8 ∧
      AddGroup.FG (Points m) ∧ Module.finrank ℤ (Points m)≤1 ∧
      (Cover m 1 c ↔ HasNegativeX m) ∧
      (HasNegativeX m ↔ Module.finrank ℤ (Points m)=1) ∧
      (Module.finrank ℤ (Points m)=1 ↔ ∃ P : Points m, ¬IsOfFinAddOrder P) ∧
      (Module.finrank ℤ (Points m)=1 ↔ SplitHasse m) := by
  obtain ⟨c,hc,ha⟩ := h.table.negative
  obtain ⟨hf,h8⟩ := h.table.eight probes
  have hm := h.f.positive.1.ne'
  have hl := h.f.positive.2
  obtain ⟨hms,hls⟩ := h.f.nonsquare
  have he := (every_one_iff hc.ne hl.ne).mpr ha
  have hu := rank_at_most_one hm hl.ne h8.le
  have hr : 0 < Module.finrank ℤ (Points m) ↔ Module.finrank ℤ (Points m)=1 := by omega
  have hn := negative_iff_rank hm hl hms hls h8 hc he
  exact ⟨c,hc,he,hf,h8,mordell_weil hm hl.ne,hu,
    (cover_iff_rank hm hl hms hls h8 hc he).trans hn.symm,
    hn.trans hr,hr.symm.trans (rank_positive_iff hm hl.ne),
    hr.symm.trans (split_iff_rank hm hl.ne h8).symm⟩

end DotsCurve
#print axioms DotsCurve.split_iff_rank
#print axioms DotsCurve.negative_of_rank
#print axioms DotsCurve.negative_iff_rank
#print axioms DotsCurve.cover_iff_rank
#print axioms DotsCurve.selected_equivalences
