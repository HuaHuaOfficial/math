import ReciprocalSums.TraceDivisibility.Branch

/-! The square classes of every locally soluble rational cover have
even valuation at the selected companion prime. They are therefore
faithfully distinguished over its ramified imaginary quadratic field. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover
open scoped Classical
variable {a b m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

lemma even_b (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) (hb : b≠0)
    (hc : AllB m b) : ReciprocalSums.Diophantine.Parity.E p b := by
  obtain ⟨h₂,hm,hl,-⟩ := h
  rw [Rat.cast_sub,Rat.cast_one] at hl
  rcases hc.2 p with hs|hs
  · exact ReciprocalSums.Diophantine.Parity.Sq.even (a:=b) (p:=p) hs
  have he := (FiveTermLocal.BRep_good_iff h₂ (by ring : 1-(m:ℚ_[p])+m=1)
    hl hm (Rat.cast_ne_zero.mpr hb)).mp hs
  rwa [Padic.valuation_ratCast] at he

lemma even_every (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (ha : a≠0) (hb : b≠0) (hc : Every m a b) :
    ReciprocalSums.Diophantine.Parity.E p a ∧ ReciprocalSums.Diophantine.Parity.E p b := by
  have h₀ := s.gates.1.ne'
  have h₁ := s.gates.2.1.ne
  rcases (ReciprocalSums.Diophantine.Trace.sample_small s).1 a ha (hc.project ha hb h₀) with hA|hA
  · exact ⟨ReciprocalSums.Diophantine.Parity.E.square hP.out hA,even_b h hb (hc.square ha hb h₁ hA)⟩
  · have hme : ReciprocalSums.Diophantine.Parity.E p m :=
      ReciprocalSums.Diophantine.Parity.Sq.even (a:=m) (p:=p) h.2.2.2.1
    exact ⟨(ReciprocalSums.Diophantine.Parity.E.of_ratio hP.out ha h₀ hA).mpr hme,
      (ReciprocalSums.Diophantine.Parity.E.neg p b).mp (even_b h (neg_ne_zero.mpr hb) (hc.other ha hb h₁ h₀ hA))⟩

lemma reflect_ratio {a' b' : ℚ}
    (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) (hd : Cuts (-(p:ℚ)) χ)
    (ha : a≠0) (hb : b≠0) (hc : Every m a b)
    (ha' : a'≠0) (hb' : b'≠0) (hc' : Every m a' b') :
    (IsSquare (fieldParam χ a / fieldParam χ a') ↔ IsSquare (a/a')) ∧
    (IsSquare (fieldParam χ b / fieldParam χ b') ↔ IsSquare (b/b')) := by
  obtain ⟨ea,eb⟩ := even_every s h ha hb hc
  obtain ⟨ea',eb'⟩ := even_every s h ha' hb' hc'
  unfold fieldParam
  rw [←map_div₀,←map_div₀]
  exact ⟨cut_square_even hd hP.out (div_ne_zero ha ha')
        ((ReciprocalSums.Diophantine.Parity.E.div_iff hP.out ha ha').mpr (iff_of_true ea ea')),
    cut_square_even hd hP.out (div_ne_zero hb hb')
        ((ReciprocalSums.Diophantine.Parity.E.div_iff hP.out hb hb').mpr (iff_of_true eb eb'))⟩

abbrev extend (χ : Quad ℚ) (m : ℚ) : Points m →+ Points (fieldParam χ m) :=
  pointHom (algebraMap ℚ (cutField χ)) rfl

lemma pair_extend (χ : Quad ℚ) (P : Points m) :
    pair (extend χ m P) = (fieldParam χ (pair P).1,fieldParam χ (pair P).2) := by
  cases P with
  | zero =>
    change ((1:cutField χ),1)=(fieldParam χ 1,fieldParam χ 1)
    simp [fieldParam]
  | some x y hx =>
    change (adjusted (fieldParam χ m) (fieldParam χ x),
      adjusted (1-fieldParam χ m) (fieldParam χ x-1)) = _
    simp only [pair_some,fieldParam,adjusted,apply_ite (algebraMap ℚ (cutField χ)),
      map_eq_zero,sub_eq_zero,map_one,map_sub]
    simp only [show algebraMap ℚ (cutField χ) x = 1 ↔ x=1 by
      rw [←map_one (algebraMap ℚ (cutField χ)),(algebraMap ℚ (cutField χ)).injective.eq_iff]]

lemma reflect_at (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (ha : a≠0) (hb : b≠0) (hc : Every m a b)
    (P : Points m) : Represents (extend χ m P) (fieldParam χ a) (fieldParam χ b)
      ↔ Represents P a b := by
  have h₀ := s.gates.1.ne'
  have h₁ := s.gates.2.1.ne
  obtain ⟨ha',hb'⟩ := pair_ne h₀ h₁ P
  obtain ⟨hae,hbe⟩ := reflect_ratio s h hd ha' hb'
    (rationalPair h₀ h₁ P).property.2.2 ha hb hc
  unfold Represents
  rw [pair_extend]
  exact and_congr hae hbe

lemma reflect_doubled (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (P : Points m) :
    extend χ m P ∈ doubled (fieldParam χ m) ↔ P ∈ doubled m := by
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  have he := reflect_at s h hd one_ne_zero one_ne_zero (Every.trivial m) P
  rw [doubled_iff hn hl,doubled_iff s.gates.1.ne' s.gates.2.1.ne]
  simpa only [Represents,fieldParam,map_one,div_one] using he

end ReciprocalSums.TraceDivisibility
