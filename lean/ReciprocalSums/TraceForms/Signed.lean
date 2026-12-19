import ReciprocalSums.TraceForms.Push
import ReciprocalSums.TraceForms.Cover

/-! A single sign and a single valuation at the same closed point
are enough in the actual sample. No local data is silently promoted
to a global point; PointsTest below is an arithmetic input. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.Diophantine.Trace
open ReciprocalSums.Diophantine.Cover ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Selected ReciprocalSums.IntegerRepresentation
variable {K p : ℕ} {ε m a b : ℚ}

lemma sample_small (s : Sample K ε m) : SmallD m ∧ ∃ p:ℕ,p.Prime ∧ ¬E p m := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hm,rfl⟩ := s
  let i := h.input plan hy hm
  exact ⟨(i.arithmetic plan.probes).2.1,U,i.f.up,i.f.places.muOdd i.f.up (.inl rfl)⟩

lemma signed_pair (s : Sample K ε m) (hp : p.Prime) (hm : ¬E p m)
    (ha : a≠0) (hb : b≠0) (h : Cover m a b)
    (ht : b<0 ↔ E p a) : RankHere m := by
  have h₀ := s.gates.1.ne'
  have hv := (sample_small s).1 a ha ((Every.of_cover h).project ha hb h₀)
  have hneg : ∃ c : ℚ,c<0 ∧ Cover m 1 c := by
    rcases hv with h₁|h₂
    · refine ⟨b,ht.mpr (E.square hp h₁),?_⟩
      exact rescale ha hb one_ne_zero hb (by simpa using h₁)
        (by rw [div_self hb]; exact IsSquare.one) h
    have hn : ¬E p a := fun hh => hm (((E.div_iff hp ha h₀).mp (E.square hp h₂)).mp hh)
    have hc : 0 < b := lt_of_le_of_ne (not_lt.mp (mt ht.mp hn)) hb.symm
    have hx : Cover m m b := rescale ha hb h₀ hb h₂ (by rw [div_self hb];exact IsSquare.one) h
    refine ⟨-b,neg_neg_of_pos hc,?_⟩
    exact rescale (mul_ne_zero h₀ h₀) (_root_.neg_ne_zero.mpr hb) one_ne_zero
      (_root_.neg_ne_zero.mpr hb) (by rw [div_one]; exact ⟨_,rfl⟩)
      (by rw [div_self (_root_.neg_ne_zero.mpr hb)]; exact IsSquare.one) (shift_zero h₀ hx)
  obtain ⟨c,hc,hx⟩ := hneg
  apply (sample_iff s).mp
  exact (signed_iff s.gates.2.1.ne).mpr ((certificate_point s.gates.2.1.ne).mpr
    (negative_of_cover hc s.gates.2.1.ne hx))

lemma rank_covers (s : Sample K ε m) (hr : RankHere m) :
    ∀ a b:ℚ, a≠0 → b≠0 → Every m a b → Cover m a b := by
  obtain ⟨hm,hl,-,hu,hv,-,-,hf,h₈,-⟩ := s.gates
  apply all_of_negative hm.ne' hl hu hv ⟨hf,h₈.le⟩
  exact (certificate_point hl.ne).mp ((signed_iff hl.ne).mp ((sample_iff s).mpr hr))

theorem sample_rational (s : Sample K ε m) (hr : RankHere m) :
    ∃ x y : ℚ, x≠0 ∧ x<1 ∧ y^2=x*(x-1)*(x-m) ∧ IsSquare x := by
  obtain ⟨hm,hl,-,hu,-,-,⟨c,hc,hv⟩,-⟩ := s.gates
  have h := rank_covers s hr 1 c one_ne_zero hc.ne hv
  rcases (cover_iff_kummer one_ne_zero hc.ne hm.ne' hl.ne).mp h with
    ⟨-,he⟩|⟨he,-⟩|⟨-,he⟩|⟨x,y,hx,hx',hy,hs,ht⟩
  · exact False.elim (hc.not_ge he.nonneg)
  · exact False.elim (hu (by simpa using he))
  · exact False.elim ((div_neg_of_pos_of_neg (sub_pos.mpr hl) hc).not_ge he.nonneg)
  have hh : x-1≤0 := (div_nonneg_iff.mp ht.nonneg).elim
    (fun h₀ => False.elim (hc.not_ge h₀.2)) (fun h₀ => h₀.1)
  exact ⟨x,y,hx,lt_of_le_of_ne (sub_nonpos.mp hh) hx',hy,by simpa using hs⟩

theorem norm_point {T : Type*} [Field T] [Algebra ℚ T] [FiniteDimensional ℚ T]
    (s : Sample K ε m) (hp : p.Prime) (hm : ¬E p m)
    {x y:T} (hx : x≠0) (hx' : x≠1)
    (hy : y^2=x*(x-1)*(x-algebraMap ℚ T m))
    (ht : Algebra.norm ℚ (x-1)<0 ↔ E p (Algebra.norm ℚ x)) : RankHere m :=
  signed_pair s hp hm (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx'))
    (Pair.norm_x s.gates.1.ne' s.gates.2.1.ne hx hx' hy) ht

def PointsTest (p : ℕ) (m : ℚ) : Prop :=
  ∃ (T : Type) (_ : Field T) (_ : Algebra ℚ T) (_ : FiniteDimensional ℚ T) (x y : T),
    x≠0 ∧ x≠1 ∧ y^2=x*(x-1)*(x-algebraMap ℚ T m) ∧
    (Algebra.norm ℚ (x-1)<0 ↔ Even (padicValRat p (Algebra.norm ℚ x)))

theorem points_iff (s : Sample K ε m) (hp : p.Prime) (hm : ¬E p m) :
    PointsTest p m ↔ RankHere m := by
  constructor
  · rintro ⟨T,d,f,g,x,y,hx,hx',hy,h⟩
    exact norm_point s hp hm hx hx' hy h
  intro h
  obtain ⟨x,y,hx,hx',hy,hs⟩ := sample_rational s h
  refine ⟨ℚ,inferInstance,inferInstance,inferInstance,x,y,hx,hx'.ne,hy,?_⟩
  have hE : Even (padicValRat p x) := E.square hp hs
  simpa using (iff_of_true (sub_neg.mpr hx') hE)

end ReciprocalSums.Diophantine.Trace
