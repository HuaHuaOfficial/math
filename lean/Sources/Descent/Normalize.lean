import ReceiverOrbitAction

/-! Returning a tame-ideal translate to the actual representatives;
both lattices are transformed before the normalization. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A] {p N n q : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : (Ideal A)⁰}

namespace Fibre
variable (D : Fibre e o n)

theorem clear (hi : Clean I.val 2) (hj : Clean J.val 2)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ x y : A, IsUnit (D.l x) ∧ IsUnit (D.r x) ∧ D.l y=1 ∧ D.r y=1 ∧
      span {x}*I.val = span {y}*J.val := by
  obtain ⟨a,b,_,hb,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  obtain ⟨y,hy,hy₁,hy₂⟩ := D.axis hi 1
  obtain ⟨w,hw,hw₁,hw₂⟩ := D.axis hj 1
  have hz : a*y ∈ span {b} * J.val := by
    rw [← he];exact mem_span_singleton_mul.mpr ⟨y,((D.mem_left _ _).mp hy).1,rfl⟩
  have ht : b*w ∈ span {a} * I.val := by
    rw [he];exact mem_span_singleton_mul.mpr ⟨w,((D.mem_left _ _).mp hw).1,rfl⟩
  obtain ⟨x,_,hx⟩ := mem_span_singleton_mul.mp hz
  obtain ⟨t,_,ht⟩ := mem_span_singleton_mul.mp ht
  have hxt : x*t = y*w := by
    apply mul_left_cancel₀ hb
    rw [← mul_assoc,hx];linear_combination y*ht
  have hunit (P : A →+* ZMod (2^(n+2))) (hy : P y=1) (hw : P w=1) : IsUnit (P x) := by
    have ht : P x*P t=1 := by rw [← map_mul,hxt,map_mul,hy,hw,one_mul]
    exact ⟨⟨_,P t,ht,(mul_comm _ _).trans ht⟩,rfl⟩
  refine ⟨x,y,hunit _ hy₁ hw₁,hunit _ hy₂ hw₂,hy₁,hy₂,?_⟩
  apply mul_left_cancel₀ (show span {b} ≠ 0 from fun h' => hb (span_singleton_eq_bot.mp h'))
  rw [← mul_assoc,span_singleton_mul_span_singleton,hx,← span_singleton_mul_span_singleton]
  calc
    _ = span {y} * (span {a} * I.val) := by ac_rfl
    _ = _ := by rw [he];ac_rfl

theorem normalize (π : A →+* ZMod N)
    (hi : Clean I.val 2) (hj : Clean J.val 2)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ k : (ZMod (2^(n+2)))ˣ, ∀ u, D.marked π I.val u = D.marked π J.val (k*u) ∧
      ∃ x y : A, y ≠ 0 ∧ scale x (D.orbit I.val u)=scale y (D.orbit J.val (k*u)) := by
  obtain ⟨x,y,hl,hr,hy₁,hy₂,he⟩ := D.clear hi hj h
  have hx : o.i x ≠ 0 := by
    intro h'
    have h₀ := o.inj (h'.trans (map_zero _).symm)
    rw [h₀,map_zero] at hl;exact hl.ne_zero rfl
  have hy : y ≠ 0 := fun h' => (zero_ne_one : (0:ZMod (2^(n+2))) ≠ 1)
    (by rw [h',map_zero] at hy₂;exact hy₂)
  have hy' : o.i y ≠ 0 := fun h' => hy (o.inj (h'.trans (map_zero _).symm))
  have sc (L M : AddSubgroup A) (he' : scale x L = scale y M) :
      scale ((o.i y)⁻¹ * o.i x) (L.map o.i.toAddMonoidHom) = M.map o.i.toAddMonoidHom := by
    rw [← scale_mul,scale_image,he',← scale_image,scale_mul,inv_mul_cancel₀ hy',scale_one]
  refine ⟨hl.unit*hr.unit⁻¹,fun u => ?_⟩
  rw [mul_right_comm hl.unit]
  have hc := D.transport hl hr hy₁ hy₂ he u
  refine ⟨?_,x,y,hy,hc⟩
  apply Quotient.sound
  refine ⟨_,mul_ne_zero (inv_ne_zero hy') hx,sc _ _ ?_,sc _ _ hc⟩
  exact D.transport hl hr hy₁ hy₂ (by rw [← mul_assoc,he,mul_assoc]) u

def genuine (π : A →+* ZMod N) (R : Reps A N q)
    (d : ClassGroup A × (ZMod (2^(n+2)))ˣ) : PairClass :=
  point π o (D.orbit (R.rep d.1).val d.2)

theorem distinct (π : A →+* ZMod N) (R : Reps A N q)
    (hd : 2 ∣ N) (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1) :
    Function.Injective (D.genuine π R) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ h
  have h₁ := D.span_orbit ((R.hN c).smaller hd) x
  have h₂ := D.span_orbit ((R.hN d).smaller hd) y
  obtain ⟨a,b,ha,hb,hab⟩ := point_fraction π o (nonempty_of_hull h₁) h
  have he : c=d := by simpa [R.at_class] using recover_ideal h₁ h₂ ha hb hab
  subst d
  have he' := recover_line hu h₁ h₂ ha hab
  obtain ⟨z,hz,hz₁,hz₂⟩ := D.axis ((R.hN c).smaller hd) x
  rw [he'] at hz
  have hxy : x=y := Units.ext (by simpa [hz₁,hz₂] using ((D.mem_left _ _).mp hz).2)
  rw [hxy]

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.clear
#print axioms DotsCurve.Center.Receiver.CM.Fibre.normalize
#print axioms DotsCurve.Center.Receiver.CM.Fibre.distinct