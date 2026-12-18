import ReceiverDescent

/-! Simultaneous transforms of both lattices. For a prime of the
level the multiplier ideal is NOT prime to N; simply intersecting the
new target with the old level kernel would lose the level. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : Ideal A}
    {u v : (ZMod (2^(n+2)))ˣ}

namespace Fibre
variable (D : Fibre e o n)

/-- The right ideal can contain either prime above 2. -/
theorem left_product (hi : Clean I 2) (J : Ideal A) (u v : (ZMod (2^(n+2)))ˣ) :
    latticeMul (D.orbit I u) (D.orbit J v) = D.orbit (I*J) (u*v) := by
  have hs : latticeMul (D.orbit I u) (D.orbit J v) ≤ D.orbit (I*J) (u*v) := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨hx,hx'⟩ := (D.mem_left _ _).mp hx
    obtain ⟨hy,hy'⟩ := (D.mem_left _ _).mp hy
    refine (D.mem_left _ _).mpr ⟨Ideal.mul_mem_mul hx hy,?_⟩
    rw [map_mul,map_mul,hx',hy',Units.val_mul];ring
  refine le_antisymm hs ?_
  intro a ha
  obtain ⟨x,hx,hx₁,hx₂⟩ := D.axis hi u
  obtain ⟨z,hz,hz'⟩ := D.onto ↑u⁻¹ 1
  obtain ⟨ha₁,ha₂⟩ := (D.mem_left _ _).mp ha
  have hc : z*a ∈ D.orbit J v := by
    refine (D.mem_left _ _).mpr ⟨J.mul_mem_left _ (Ideal.mul_le_right ha₁),?_⟩
    rw [map_mul,map_mul,hz,hz',one_mul,ha₂,Units.val_mul,← mul_assoc,← mul_assoc,
      Units.inv_mul,one_mul]
  have hl : D.l (1-z*x)=0 := by rw [map_sub,map_mul,hx₁,hz,Units.inv_mul,map_one,sub_self]
  have hr : D.r (1-z*x)=0 := by rw [map_sub,map_mul,hx₂,hz',one_mul,map_one,sub_self]
  obtain ⟨b,hb⟩ := D.ker _ hl hr
  have hm := D.conductor_product hi ((I*J).mul_mem_left b ha₁) u v
  rw [← mul_assoc,← hb] at hm
  convert (latticeMul (D.orbit I u) (D.orbit J v)).add_mem hm (mem_mul_lattice hx hc) using 1
  ring

def marked (π : A →+* ZMod N) (I : Ideal A) (u : (ZMod (2^(n+2)))ˣ) : PairClass :=
  Quotient.mk CM.orbit ((D.orbit (I*RingHom.ker π) u).map o.i.toAddMonoidHom,
    (D.orbit I u).map o.i.toAddMonoidHom)

theorem clean_eq (π : A →+* ZMod N) (hi : Clean I N) (u : (ZMod (2^(n+2)))ˣ) :
    D.marked π I u = point π o (D.orbit I u) := by
  have he : level π (D.orbit I u) = D.orbit (I*RingHom.ker π) u := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  rw [point,he];rfl

def transform (π : A →+* ZMod N) (J : Ideal A) (H : AddSubgroup A) : PairClass :=
  Quotient.mk CM.orbit
    ((latticeMul (D.orbit J 1) (level π H)).map o.i.toAddMonoidHom,
     (latticeMul (D.orbit J 1) H).map o.i.toAddMonoidHom)

theorem transform_eq (π : A →+* ZMod N) (hi : Clean I N) (hj : Clean J 2)
    (u : (ZMod (2^(n+2)))ˣ) :
    D.transform π J (D.orbit I u) = D.marked π (J*I) u := by
  have he : level π (D.orbit I u) = D.orbit (I*RingHom.ker π) u := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  rw [transform,he,D.left_product hj,D.left_product hj,one_mul,marked,mul_assoc]

theorem transport {x y : A} (hl : IsUnit (D.l x)) (hr : IsUnit (D.r x))
    (hy₁ : D.l y = 1) (hy₂ : D.r y = 1)
    (he : span {x} * I = span {y} * J) (u : (ZMod (2^(n+2)))ˣ) :
    scale x (D.orbit I u) = scale y (D.orbit J (hl.unit*u*hr.unit⁻¹)) := by
  have hc (a b : A) (hab : x*a=y*b) :
      D.l a = (u:ZMod (2^(n+2)))*D.r a ↔
        D.l b = (↑(hl.unit*u*hr.unit⁻¹):ZMod (2^(n+2)))*D.r b := by
    have h₁ := congrArg D.l hab
    have h₂ := congrArg D.r hab
    rw [map_mul,map_mul,hy₁,one_mul] at h₁
    rw [map_mul,map_mul,hy₂,one_mul] at h₂
    rw [← h₁,← h₂,Units.val_mul,Units.val_mul,
      mul_assoc _ (↑hr.unit⁻¹:ZMod (2^(n+2))) _,
      ← mul_assoc (↑hr.unit⁻¹:ZMod (2^(n+2))),
      show (↑hr.unit⁻¹:ZMod (2^(n+2)))*D.r x=1 from Units.inv_mul hr.unit,one_mul,mul_assoc]
    exact (hl.mul_right_inj).symm
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ha,ha'⟩ := (D.mem_left _ _).mp ha
    have hm : x*a ∈ span {y}*J := he ▸ mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hb'⟩ := mem_span_singleton_mul.mp hm
    exact ⟨b,(D.mem_left _ _).mpr ⟨hb,(hc _ _ hb'.symm).mp ha'⟩,hb'⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨hb,hb'⟩ := (D.mem_left _ _).mp hb
  have hm : y*b ∈ span {x}*I := he.symm ▸ mem_span_singleton_mul.mpr ⟨b,hb,rfl⟩
  obtain ⟨a,ha,ha'⟩ := mem_span_singleton_mul.mp hm
  exact ⟨a,(D.mem_left _ _).mpr ⟨ha,(hc _ _ ha').mpr hb'⟩,ha'⟩

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.left_product
#print axioms DotsCurve.Center.Receiver.CM.Fibre.transform_eq
#print axioms DotsCurve.Center.Receiver.CM.Fibre.transport