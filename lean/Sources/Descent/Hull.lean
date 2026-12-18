import ReceiverPairs

/-! Distinct old and descending CM pairs are separated by their actual
complex homothety classes.  The proof extracts a fraction from a single
nonzero element and recovers the old ideal by taking the A-span. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors Pointwise
variable {A : Type} [CommRing A] {q p N : ℕ} {f : Form p N}

theorem scale_span (u : A) (L : AddSubgroup A) :
    Ideal.span (scale u L : Set A) = Ideal.span {u} * Ideal.span (L:Set A) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨u,rfl,y,hy,rfl⟩
  rintro ⟨z,rfl,y,hy,rfl⟩
  exact ⟨y,hy,rfl⟩

theorem point_fraction (πN : A →+* ZMod N) (o : Oriented A f)
    {L M : AddSubgroup A} (hn : ∃ x ∈ L, x ≠ 0) (h : point πN o L = point πN o M) :
    ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ scale a L = scale b M := by
  obtain ⟨u,hu,_,he⟩ := Quotient.exact h
  change scale u (L.map o.i.toAddMonoidHom) = M.map o.i.toAddMonoidHom at he
  obtain ⟨b,hb,hb'⟩ := hn
  have hb₀ : o.i b ≠ 0 := fun h' => hb' (o.inj (h'.trans (map_zero _).symm))
  have ha : u * o.i b ∈ M.map o.i.toAddMonoidHom := by
    rw [← he]
    exact ⟨o.i b,⟨b,hb,rfl⟩,rfl⟩
  obtain ⟨a,ha,ha'⟩ := ha
  change o.i a = u * o.i b at ha'
  refine ⟨a,b,fun e => (mul_ne_zero hu hb₀) (by rw [← ha',e,map_zero]),hb',?_⟩
  have hh : (scale a L).map o.i.toAddMonoidHom =
      (scale b M).map o.i.toAddMonoidHom := by
    rw [← scale_image,← scale_image,← he,scale_mul,ha',mul_comm u]
  ext z
  constructor
  · intro hz
    have hm : o.i z ∈ (scale b M).map o.i.toAddMonoidHom := by
      rw [← hh];exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hw'⟩ := hm
    exact o.inj hw' ▸ hw
  intro hz
  have hm : o.i z ∈ (scale a L).map o.i.toAddMonoidHom := by
    rw [hh];exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hm
  exact o.inj hw' ▸ hw

theorem scale_cancel [IsDomain A] {a : A} (ha : a ≠ 0) {L M : AddSubgroup A}
    (e : scale a L = scale a M) : L = M := by
  ext z
  constructor
  · intro hz
    have hm : a*z ∈ scale a M := by rw [← e]; exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hw'⟩ := hm
    exact mul_left_cancel₀ ha (show a*w = a*z from hw') ▸ hw
  intro hz
  have hm : a*z ∈ scale a L := by rw [e]; exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hm
  exact mul_left_cancel₀ ha (show a*w = a*z from hw') ▸ hw

theorem scale_neg (a : A) (L : AddSubgroup A) : scale (-a) L = scale a L := by
  ext z
  constructor <;> rintro ⟨w,hw,rfl⟩ <;> exact ⟨-w,L.neg_mem hw,by
    simp⟩

theorem recover_ideal [IsDedekindDomain A] {L M : AddSubgroup A} {I J : (Ideal A)⁰}
    (h : Ideal.span (L:Set A) = I.val) (h' : Ideal.span (M:Set A) = J.val)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (e : scale a L = scale b M) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨a,b,ha,hb,?_⟩
  rw [← h,← h',← scale_span,← scale_span,e]

theorem recover_line [IsDedekindDomain A] {L M : AddSubgroup A} {I : (Ideal A)⁰}
    (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1)
    (h : Ideal.span (L:Set A) = I.val) (h' : Ideal.span (M:Set A) = I.val)
    {a b : A} (ha : a ≠ 0) (e : scale a L = scale b M) : L = M := by
  have hab : Ideal.span {a} = Ideal.span {b} := by
    apply mul_right_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
    calc
      _ = Ideal.span (scale a L : Set A) := by rw [scale_span,h]
      _ = Ideal.span (scale b M : Set A) := by rw [e]
      _ = _ := by rw [scale_span,h']
  obtain ⟨u,hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp hab
  apply scale_cancel ha
  rw [e,← hu']
  rcases hu u u.isUnit with hu|hu <;> simp [hu,scale_neg]

namespace Split
variable (e : Split A q) [hq : Fact q.Prime] {I : Ideal A}

theorem vertical_span (h : Clean I q) {t : ZMod q} (ht : t ≠ 0) :
    Ideal.span (e.sublat I (some t) : Set A) = I := by
  refine le_antisymm (Ideal.span_le.mpr (fun x hx => ((e.mem_left x t).mp hx).1)) ?_
  intro y hy
  obtain ⟨x,hx,hx'⟩ := e.pair_onto h t 1
  obtain ⟨z,hz,hz'⟩ := e.onto (e.l y/t) (e.r y)
  have hm : (x:A) ∈ e.sublat I (some t) :=
    (e.mem_left _ _).mpr ⟨x.property,by rw [hx,hx',mul_one]⟩
  have hm' : y-z*x ∈ e.sublat I (some t) := by
    refine (e.mem_left _ _).mpr ⟨I.sub_mem hy (I.mul_mem_left _ x.property),?_⟩
    rw [map_sub,map_sub,map_mul,map_mul,hx,hx',hz,hz',mul_one,
      div_mul_cancel₀ _ ht,sub_self,sub_self,mul_zero]
  have h₁ := Ideal.subset_span hm'
  have h₂ : z*(x:A) ∈ Ideal.span (e.sublat I (some t) : Set A) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span hm)
  simpa using (Ideal.span (e.sublat I (some t) : Set A)).add_mem h₁ h₂

end Split
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.point_fraction
#print axioms DotsCurve.Center.Receiver.CM.recover_ideal
#print axioms DotsCurve.Center.Receiver.CM.recover_line
#print axioms DotsCurve.Center.Receiver.CM.Split.vertical_span