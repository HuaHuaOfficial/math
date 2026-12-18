import ReceiverDyadicOrbit

/-! A true CM ring-class coordinate independent of representatives.
Its translation by every tame oriented split ideal and its projection
onto every dyadic finite layer are exact statements. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : Ideal A}
    {u v : (ZMod (2^(n+2)))ˣ} {a b : ℤ_[2]}

namespace Fibre
variable (D : Fibre e o n)

theorem principal_digit {x : A} (hx : D.l x=(u:ZMod (2^(n+2)))*D.r x)
    (hx' : IsUnit (D.r x)) :
    ∃ t, Parameter e o (span {x}) t ∧ red n t = Dyadic.digit n u := by
  have hr : IsUnit (red (n+2) (e (o.twin x))) := by
    rw [D.right_eq] at hx';exact hx'
  have hl : IsUnit (red (n+2) (e x)) := by
    have h : IsUnit (D.l x) := hx.symm ▸ u.isUnit.mul hx'
    rw [D.left_eq] at h
    exact h
  let X := (unit_at_top (by omega) hl).unit
  let Y := (unit_at_top (by omega) hr).unit
  have hu : redU (n+2) X=u*redU (n+2) Y := by
    apply Units.ext
    rw [D.left_eq,D.right_eq] at hx
    exact hx
  refine ⟨_,Parameter.principal (show e x=X from rfl) (show e (o.twin x)=Y from rfl),?_⟩
  rw [map_sub,← digit_red,← digit_red,hu,digit_mul,add_sub_cancel_right]

theorem intrinsic (π : A →+* ZMod N) (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    (hi : Clean I 2) (hj : Clean J 2) (ha : Parameter e o I a)
    (hb : Parameter e o J b)
    (he : point π o (D.orbit I u) = point π o (D.orbit J v)) :
    red n a - Dyadic.digit n u = red n b - Dyadic.digit n v := by
  obtain ⟨w,hw,_,hw'⟩ := D.axis hi u
  have hn : w ≠ 0 := fun h => (zero_ne_one : (0:ZMod (2^(n+2))) ≠ 1) (by rw [h,map_zero] at hw';exact hw')
  obtain ⟨x,y,_,hy,h⟩ := point_fraction π o ⟨w,hw,hn⟩ he
  obtain ⟨k,j,hkj,hj₁,hj₂,hk,hk'⟩ := D.rescale hi hj hy h
  obtain ⟨t,ht,ht'⟩ := D.principal_digit hk hk'
  obtain ⟨s,hs,hs'⟩ := D.principal_digit (u:=u)
    (show D.l j = _ * D.r j by rw [hj₁,hj₂,mul_one]) (hj₂.symm ▸ isUnit_one)
  have hac := ht.mul ha
  rw [hkj] at hac
  have hh := congrArg (red n) (hac.unique (hs.mul hb) units)
  rw [map_add,map_add,ht',hs'] at hh
  linear_combination hh

def Labeled (π : A →+* ZMod N) (P : PairClass) (z : ZMod (2^n)) : Prop :=
  ∃ (I : Ideal A) (u : (ZMod (2^(n+2)))ˣ) (a : ℤ_[2]), Clean I 2 ∧
    Parameter e o I a ∧ P=point π o (D.orbit I u) ∧ z=red n a-Dyadic.digit n u

theorem unique (π : A →+* ZMod N) (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    {P : PairClass} {x y : ZMod (2^n)} (hx : D.Labeled π P x) (hy : D.Labeled π P y) :
    x=y := by
  obtain ⟨I,u,a,hi,ha,hx,rfl⟩ := hx
  obtain ⟨J,v,b,hj,hb,hy,rfl⟩ := hy
  exact D.intrinsic π units hi hj ha hb (hx.symm.trans hy)

theorem labels_onto (π : A →+* ZMod N) (hi : Clean I 2) (ha : Parameter e o I a)
    (z : ZMod (2^n)) : ∃ u, D.Labeled π (point π o (D.orbit I u)) z := by
  obtain ⟨u,hu⟩ := digit_onto n (red n a-z)
  exact ⟨u,I,u,a,hi,ha,rfl,by rw [hu,sub_sub_cancel]⟩

theorem translate (π : A →+* ZMod N)
    (hi : Clean I 2) (hj : Clean J 2) (ha : Parameter e o I a) (hb : Parameter e o J b)
    (u : (ZMod (2^(n+2)))ˣ) :
    D.Labeled π (point π o (D.orbit (I*J) u)) (red n a-Dyadic.digit n u+red n b) :=
  ⟨I*J,u,a+b,hi.mul_left hj,ha.mul hb,rfl,by rw [map_add];abel⟩

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.unique
#print axioms DotsCurve.Center.Receiver.CM.Fibre.labels_onto
#print axioms DotsCurve.Center.Receiver.CM.Fibre.translate