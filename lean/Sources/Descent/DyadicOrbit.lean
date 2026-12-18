import ReceiverFibre
import ReceiverTame

/-! At every level 2^(n+2) the actual CM sublattices of conductor
2^(n+2) are equipped with a compatible label mod 2^n. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : Ideal A}

structure Fibre (e : A →+* ℤ_[2]) (o : Oriented A f) (n : ℕ) extends Split A (2^(n+2)) where
  left_eq : l=(red (n+2)).comp e
  right_eq : r=(red (n+2)).comp (e.comp o.twin)

theorem fibre_exists (o : Oriented A f) (e : A →+* ℤ_[2]) (hd : 2 ∣ N) (n : ℕ) :
    Nonempty (Fibre e o n) := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd e (n+2)
  exact ⟨⟨P,hl,hr⟩⟩

namespace Fibre
variable (D : Fibre e o n)

abbrev orbit (I : Ideal A) (u : (ZMod (2^(n+2)))ˣ) : AddSubgroup A :=
  D.sublat I (some (u : ZMod (2^(n+2))))

theorem axis (hi : Clean I 2) (u : (ZMod (2^(n+2)))ˣ) :
    ∃ a ∈ D.orbit I u, D.l a = u ∧ D.r a = 1 := by
  have h : Clean I (2^(n+2)) := by
    unfold Clean
    rw [Nat.cast_pow,← span_singleton_pow];exact hi.pow_right
  obtain ⟨x,hx,hx'⟩ := D.pair_onto h u 1
  exact ⟨x,(D.mem_left _ _).mpr ⟨x.property,by rw [hx,hx',mul_one]⟩,hx,hx'⟩

theorem span_orbit (hi : Clean I 2) (u : (ZMod (2^(n+2)))ˣ) :
    span (D.orbit I u : Set A) = I := by
  refine le_antisymm (span_le.mpr (fun x hx => ((D.mem_left _ _).mp hx).1)) ?_
  intro y hy
  obtain ⟨x,hm,hx,hx'⟩ := D.axis hi u
  obtain ⟨z,hz,hz'⟩ := D.onto (D.l y * ↑u⁻¹) (D.r y)
  have hm' : y-z*x ∈ D.orbit I u := by
    refine (D.mem_left _ _).mpr ⟨I.sub_mem hy (I.mul_mem_left _ ((D.mem_left _ _).mp hm).1),?_⟩
    rw [map_sub,map_sub,map_mul,map_mul,hx,hx',hz,hz',mul_one,
      mul_assoc,Units.inv_mul,mul_one,sub_self,sub_self,mul_zero]
  have h₁ := Ideal.subset_span hm'
  have h₂ : z*x ∈ span (D.orbit I u : Set A) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span hm)
  simpa using (span (D.orbit I u : Set A)).add_mem h₁ h₂

theorem rescale {u v : (ZMod (2^(n+2)))ˣ} (hi : Clean I 2) (hj : Clean J 2)
    [IsDedekindDomain A] {a b : A} (hb : b ≠ 0)
    (h : scale a (D.orbit I u) = scale b (D.orbit J v)) :
    ∃ x y : A, span {x} * I = span {y} * J ∧ D.l y=u ∧ D.r y=1 ∧
      D.l x=(v:ZMod (2^(n+2)))*D.r x ∧ IsUnit (D.r x) := by
  obtain ⟨y,hy,hy₁,hy₂⟩ := D.axis hi u
  obtain ⟨x,hx,hxy⟩ : ∃ x ∈ D.orbit J v, b*x=a*y := by
    have ht : a*y ∈ scale b (D.orbit J v) := by rw [← h];exact ⟨y,hy,rfl⟩
    exact ht
  obtain ⟨z,hz,_,hz₂⟩ := D.axis hj v
  obtain ⟨t,_,ht⟩ : ∃ t ∈ D.orbit I u, a*t=b*z := by
    have ht : b*z ∈ scale a (D.orbit I u) := by rw [h];exact ⟨z,hz,rfl⟩
    exact ht
  have hr : D.r x * D.r t = 1 := by
    have hxz : x*t=y*z := by
      apply mul_left_cancel₀ hb
      rw [← mul_assoc,hxy]
      linear_combination y*ht
    rw [← map_mul,hxz,map_mul,hy₂,hz₂,mul_one]
  refine ⟨x,y,?_,hy₁,hy₂,((D.mem_left _ _).mp hx).2,⟨⟨_,D.r t,hr,by rw [mul_comm,hr]⟩,rfl⟩⟩
  have h' := congrArg (fun L : AddSubgroup A => span (L:Set A)) h
  rw [scale_span,scale_span,D.span_orbit hi,D.span_orbit hj] at h'
  apply mul_left_cancel₀ (show span {b} ≠ 0 from fun h' => hb (span_singleton_eq_bot.mp h'))
  rw [← mul_assoc,span_singleton_mul_span_singleton,hxy,← span_singleton_mul_span_singleton]
  calc
    _ = span {y} * (span {a} * I) := by ac_rfl
    _ = _ := by rw [h'];ac_rfl

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.span_orbit
#print axioms DotsCurve.Center.Receiver.CM.Fibre.rescale