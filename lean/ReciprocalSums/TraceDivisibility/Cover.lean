import ReciprocalSums.TraceDivisibility.Iso

/-! At the same companion field, *all* soluble covers are the pullbacks
of rational ones, up to square factors. On rational everywhere-soluble
data no correction by the discriminant is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover
open scoped Classical
variable {a b m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

theorem over_cover (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : cutField χ} (hx : x≠0) (hy : y≠0) :
    Cover (fieldParam χ m) x y ↔ ∃ T : Points m, Represents (extend χ m T) x y := by
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  rw [cover_point hn hl hx hy]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨T,V,hV⟩ := dyadic_onto s h hd 1 P
    have he : (extend χ m T : ModTwo (fieldParam χ m))=(P : ModTwo (fieldParam χ m)) := by
      apply QuotientAddGroup.eq.mpr
      refine ⟨V,?_⟩
      rw [hV,neg_add_cancel_left,pow_one]
      rfl
    exact ⟨T,represents_of_mod hn hl he.symm hP⟩
  rintro ⟨T,hT⟩
  exact ⟨_,hT⟩

theorem cover_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (ha : a≠0) (hb : b≠0) (hc : Every m a b) :
    Cover (fieldParam χ m) (fieldParam χ a) (fieldParam χ b) ↔ Cover m a b := by
  have inj := (algebraMap ℚ (cutField χ)).injective
  rw [over_cover s h hd ((map_ne_zero_iff _ inj).mpr ha) ((map_ne_zero_iff _ inj).mpr hb),
    cover_point s.gates.1.ne' s.gates.2.1.ne ha hb]
  exact exists_congr (reflect_at s h hd ha hb hc)

theorem over_classes (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : cutField χ} (hx : x≠0) (hy : y≠0)
    (hc : Cover (fieldParam χ m) x y) :
    ∃ a b : ℚ,a≠0 ∧ b≠0 ∧ Cover m a b ∧
      IsSquare (fieldParam χ a / x) ∧ IsSquare (fieldParam χ b / y) := by
  obtain ⟨T,hT⟩ := (over_cover s h hd hx hy).mp hc
  obtain ⟨h₀,h₁,-⟩ := s.gates
  obtain ⟨ha,hb⟩ := pair_ne h₀.ne' h₁.ne T
  refine ⟨_,_,ha,hb,(cover_point h₀.ne' h₁.ne ha hb).mpr
    ⟨T,represents_self h₀.ne' h₁.ne T⟩,?_⟩
  unfold Represents at hT
  rw [pair_extend] at hT
  exact hT

end ReciprocalSums.TraceDivisibility
