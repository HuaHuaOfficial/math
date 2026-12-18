import ReceiverLabels

/-! Ideal multiplication on the *actual* conductor sublattices.
In particular the action used in the coordinate formula is by the
contracted ideal and does not merely permute a detached index set. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : Ideal A}
    {u v : (ZMod (2^(n+2)))ˣ}

def latticeMul (H K : AddSubgroup A) :=
  AddSubgroup.closure {z : A | ∃ x ∈ H, ∃ y ∈ K, z=x*y}

theorem mem_mul_lattice {H K : AddSubgroup A} {x y : A} (hx : x ∈ H) (hy : y ∈ K) :
    x*y ∈ latticeMul H K :=
  AddSubgroup.subset_closure ⟨x,hx,y,hy,rfl⟩

theorem clean_odd {q : ℕ} (hq : Odd q) (P : A →+* ZMod q) : Clean (RingHom.ker P) 2 := by
  obtain ⟨k,hk⟩ := hq
  refine Ideal.isCoprime_iff_exists.mpr ⟨(q:A),by simp,-2*k,
    Ideal.mem_span_singleton.mpr ⟨-(k:A),by simp⟩,?_⟩
  rw [hk];push_cast;ring

namespace Fibre
variable (D : Fibre e o n)

theorem conductor_mem {x : A} (hx : x ∈ I) (u : (ZMod (2^(n+2)))ˣ) :
    (↑(2^(n+2):ℕ):A)*x ∈ D.orbit I u := by
  refine (D.mem_left _ _).mpr ⟨I.mul_mem_left _ hx,?_⟩
  rw [map_mul,map_mul,map_natCast,map_natCast,ZMod.natCast_self,zero_mul,zero_mul,mul_zero]

theorem conductor_product (hi : Clean I 2) {w : A} (hw : w ∈ I*J)
    (u v : (ZMod (2^(n+2)))ˣ) :
    (↑(2^(n+2):ℕ):A)*w ∈ latticeMul (D.orbit I u) (D.orbit J v) := by
  obtain ⟨x,hm,hx,hx'⟩ := D.axis hi u
  refine Submodule.mul_induction_on (C:=fun t =>
    (↑(2^(n+2):ℕ):A)*t ∈ latticeMul (D.orbit I u) (D.orbit J v)) hw ?_ ?_
  · intro a ha b hb
    obtain ⟨z,hz,hz'⟩ := D.onto (D.l a * ↑u⁻¹) (D.r a)
    have hm' : a-z*x ∈ D.orbit I u := by
      refine (D.mem_left _ _).mpr ⟨I.sub_mem ha (I.mul_mem_left _ ((D.mem_left _ _).mp hm).1),?_⟩
      rw [map_sub,map_sub,map_mul,map_mul,hx,hx',hz,hz',mul_one,
        mul_assoc,Units.inv_mul,mul_one,sub_self,sub_self,mul_zero]
    have h₁ := mem_mul_lattice hm' (D.conductor_mem hb v)
    have h₂ := mem_mul_lattice hm (D.conductor_mem (J.mul_mem_left z hb) v)
    convert (latticeMul (D.orbit I u) (D.orbit J v)).add_mem h₁ h₂ using 1
    ring
  intro x y hx hy
  rw [mul_add];exact AddSubgroup.add_mem _ hx hy

theorem product (hi : Clean I 2) (hj : Clean J 2) (u v : (ZMod (2^(n+2)))ˣ) :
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
  obtain ⟨y,hy,hy₁,hy₂⟩ := D.axis hj v
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (D.r a)
  have hxy := (latticeMul (D.orbit I u) (D.orbit J v)).zsmul_mem (mem_mul_lattice hx hy) z
  have ha' := (D.mem_left _ _).mp
    ((D.orbit (I*J) (u*v)).sub_mem ha (hs hxy))
  have hr : D.r (a-z•(x*y))=0 := by
    rw [zsmul_eq_mul,map_sub,map_mul,map_intCast,map_mul,hx₂,hy₂,hz];ring
  have hl := ha'.2
  rw [hr,mul_zero] at hl
  have h : Clean (I*J) (2^(n+2)) := by
    unfold Clean;rw [Nat.cast_pow,← span_singleton_pow]
    exact (hi.mul_left hj).pow_right
  have he : a-z•(x*y) ∈ Ideal.span {(↑(2^(n+2):ℕ):A)}*(I*J) := by
    rw [Ideal.mul_eq_inf_of_isCoprime h.symm]
    exact ⟨Ideal.mem_span_singleton.mpr (D.ker _ hl hr),ha'.1⟩
  obtain ⟨b,hb,hb'⟩ := Ideal.mem_span_singleton_mul.mp he
  have hb'' := D.conductor_product hi hb u v
  rw [hb'] at hb''
  simpa using (latticeMul (D.orbit I u) (D.orbit J v)).add_mem hb'' hxy

theorem contract (J : Ideal A) (x : A) :
    x ∈ D.orbit J 1 ↔ x ∈ J ∧ Suborder (2^(n+2)) x := by
  rw [← D.reduce_order]
  simp only [orbit,D.mem_left,Units.val_one,one_mul]

theorem action [IsDedekindDomain A] [Fintype (ClassGroup A)] {a b : ℤ_[2]}
    (π : A →+* ZMod N) (hi : Clean I 2) (hj : Clean J 2)
    (ha : Parameter e o I a) (hb : Parameter e o J b)
    (u : (ZMod (2^(n+2)))ˣ) :
    D.Labeled π (point π o (latticeMul (D.orbit I u) (D.orbit J 1)))
      (red n a - Dyadic.digit n u + red n b) := by
  rw [D.product hi hj,mul_one]
  exact D.translate π hi hj ha hb u

end Fibre
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Fibre.product
#print axioms DotsCurve.Center.Receiver.CM.Fibre.contract
#print axioms DotsCurve.Center.Receiver.CM.Fibre.action