import ReceiverHull
import ReceiverHecke

/-! All the conductor-q pairs in the split formula are distinct,
including across the class group. This assertion concerns actual
complex homothety classes, not labels in a formal sum. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable {q p N : ℕ} {f : Form p N}
variable (πN : A →+* ZMod N) (o : Oriented A f) (R : Reps A N q) (e : Split A q)

theorem nonempty_of_hull {L : AddSubgroup A} {I : (Ideal A)⁰}
    (h : Ideal.span (L:Set A) = I.val) : ∃ x ∈ L, x ≠ 0 := by
  by_contra! he
  apply (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
  rw [← h]
  exact bot_unique (Ideal.span_le.mpr he)

theorem old_inj : Function.Injective (base πN o R) := by
  intro c d h
  have h₁ : Ideal.span ((R.rep c).val.toAddSubgroup:Set A) = (R.rep c).val :=
    Ideal.span_eq _
  have h₂ : Ideal.span ((R.rep d).val.toAddSubgroup:Set A) = (R.rep d).val :=
    Ideal.span_eq _
  obtain ⟨a,b,ha,hb,hab⟩ := point_fraction πN o (nonempty_of_hull h₁) h
  simpa [R.at_class] using recover_ideal h₁ h₂ ha hb hab

abbrev DescLabel (A : Type) [CommRing A] [IsDomain A] (q : ℕ) :=
  ClassGroup A × {x : ZMod q // x ≠ 0}

def descPoint (d : DescLabel A q) :=
  point πN o (e.sublat (R.rep d.1).val (some d.2.val))

variable [Fact q.Prime]

theorem desc_inj (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1) :
    Function.Injective (descPoint πN o R e) := by
  rintro ⟨c,⟨x,hx⟩⟩ ⟨d,⟨y,hy⟩⟩ h
  have h₁ := e.vertical_span (R.hq c) hx
  have h₂ := e.vertical_span (R.hq d) hy
  obtain ⟨a,b,ha,hb,hab⟩ := point_fraction πN o (nonempty_of_hull h₁) h
  have he : c = d := by simpa [R.at_class] using recover_ideal h₁ h₂ ha hb hab
  subst d
  have he' := recover_line hu h₁ h₂ ha hab
  obtain ⟨z,hz,hz'⟩ := e.pair_onto (R.hq c) x 1
  have hz0 : (z:A) ∈ e.sublat (R.rep c).val (some x) :=
    (e.mem_left _ _).mpr ⟨z.property,by rw [hz,hz',mul_one]⟩
  rw [he'] at hz0
  have hxy : x = y := by simpa [hz,hz'] using ((e.mem_left _ _).mp hz0).2
  subst y; rfl

theorem old_new_disjoint (d : DescLabel A q) (c : ClassGroup A) :
    descPoint πN o R e d ≠ base πN o R c := by
  intro h
  have h₁ := e.vertical_span (R.hq d.1) d.2.property
  have h₂ : Ideal.span ((R.rep c).val.toAddSubgroup:Set A) = (R.rep c).val :=
    Ideal.span_eq _
  obtain ⟨a,b,ha,hb,hab⟩ := point_fraction πN o (nonempty_of_hull h₁) h
  have he : d.1 = c := by simpa [R.at_class] using recover_ideal h₁ h₂ ha hb hab
  subst c
  obtain ⟨x,hx⟩ := e.strict_order
  apply hx
  apply (e.vertical (R.hq d.1) (Units.mk0 d.2.val d.2.property) x).mp
  intro z hz
  have hz' : a*z ∈ scale b (R.rep d.1).val.toAddSubgroup := by
    rw [← hab];exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hz'
  have hzz : a*(x*z) ∈ scale a (e.sublat (R.rep d.1).val (some d.2.val)) := by
    rw [hab]
    exact ⟨x*w,(R.rep d.1).val.mul_mem_left x hw,by
      change b*(x*w) = a*(x*z)
      rw [mul_left_comm,show b*w=a*z from hw',mul_left_comm]⟩
  obtain ⟨v,hv,hv'⟩ := hzz
  exact mul_left_cancel₀ ha (show a*v = a*(x*z) from hv') ▸ hv

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.old_inj
#print axioms DotsCurve.Center.Receiver.CM.desc_inj
#print axioms DotsCurve.Center.Receiver.CM.old_new_disjoint