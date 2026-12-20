import ReciprocalSums.Descent.Normalize

/-! Exact simultaneous translations of genuine level-N pairs and
their order-class coordinates, without assuming reciprocity. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM
open scoped Classical nonZeroDivisors
open Ideal _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    {p N n q : ℕ} {f : Form p N} {o : Oriented A f}
    {e : A →+* ℤ_[2]} {I J : (Ideal A)⁰}

abbrev Disk (A : Type) [CommRing A] [IsDomain A] (n : ℕ) :=
  ClassGroup A × (ZMod (2^(n+2)))ˣ

namespace Fibre
variable (D : Fibre e o n) (π : A →+* ZMod N) (R : Reps A N q)

def shift (J : (Ideal A)⁰) (k : ClassGroup A → (ZMod (2^(n+2)))ˣ) :
    Disk A n ≃ Disk A n where
  toFun x := (ClassGroup.mk0 J*x.1,k x.1*x.2)
  invFun x := ((ClassGroup.mk0 J)⁻¹*x.1,(k ((ClassGroup.mk0 J)⁻¹*x.1))⁻¹*x.2)
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype (ClassGroup A)] {a b : ℤ_[2]}

theorem label_scale (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    {I J : Ideal A} {u v : (ZMod (2^(n+2)))ˣ}
    (hi : Clean I 2) (hj : Clean J 2) (ha : Parameter e o I a)
    (hb : Parameter e o J b) {x y : A} (hy : y ≠ 0)
    (h : scale x (D.orbit I u)=scale y (D.orbit J v)) :
    red n a - Dyadic.digit n u = red n b - Dyadic.digit n v := by
  obtain ⟨k,j,hkj,hj₁,hj₂,hk,hk'⟩ := D.rescale hi hj hy h
  obtain ⟨t,ht,ht'⟩ := D.principal_digit hk hk'
  obtain ⟨s,hs,hs'⟩ := D.principal_digit (u:=u)
    (show D.l j = _ * D.r j by rw [hj₁,hj₂,mul_one]) (hj₂.symm ▸ isUnit_one)
  have hac := ht.mul ha
  rw [hkj] at hac
  have hh := congrArg (red n) (hac.unique (hs.mul hb) units)
  rw [map_add,map_add,ht',hs'] at hh
  linear_combination hh

def Translates (J : Ideal A) (b : ℤ_[2]) (σ : Disk A n ≃ Disk A n) : Prop :=
  ∀ d : Disk A n,
    D.genuine π R (σ d) = D.transform π J (D.orbit (R.rep d.1).val d.2) ∧
    ∀ z, D.Labeled π (D.genuine π R d) z →
      D.Labeled π (D.genuine π R (σ d)) (z+red n b)

theorem permute (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1) (hd : 2 ∣ N)
    (ho : Odd (Fintype.card (ClassGroup A))) (hj : Clean J.val 2)
    (hb : Parameter e o J.val b) :
    ∃ σ, D.Translates π R J.val b σ ∧
      ∀ d, (σ d).1 = ClassGroup.mk0 J * d.1 := by
  have hh (c : ClassGroup A) :
      ClassGroup.mk0 (J*R.rep c) = ClassGroup.mk0 (R.rep (ClassGroup.mk0 J*c)) := by
    rw [map_mul,R.at_class,R.at_class]
  choose k hk using fun c => D.normalize π
    (I:=J*R.rep c) (J:=R.rep (ClassGroup.mk0 J*c))
    (hj.mul_left ((R.hN c).smaller hd)) ((R.hN _).smaller hd) (hh c)
  refine ⟨shift J k,?_,fun _ => rfl⟩
  rintro ⟨c,u⟩
  let d := ClassGroup.mk0 J*c
  have hi := (R.hN c).smaller hd
  have hi' := (R.hN d).smaller hd
  obtain ⟨he,x,y,hy,hxy⟩ := hk c u
  obtain ⟨a,ha⟩ := Parameter.exists (o:=o) ho (Away.of_clean hi e) (Away.of_clean hi _)
  obtain ⟨a',ha'⟩ := Parameter.exists (o:=o) ho (Away.of_clean hi' e) (Away.of_clean hi' _)
  refine ⟨?_,?_⟩
  · change point π o (D.orbit (R.rep d).val (k c*u)) =
      D.transform π J.val (D.orbit (R.rep c).val u)
    rw [D.transform_eq π (R.hN c) hj,← D.clean_eq π (R.hN d)]
    exact he.symm
  intro z hz
  have hz' : z=red n a-Dyadic.digit n u :=
    D.unique π units hz ⟨_,u,a,hi,ha,rfl,rfl⟩
  refine ⟨_,_,a',hi',ha',rfl,?_⟩
  have hs := D.label_scale units (hj.mul_left hi) hi' (hb.mul ha) ha' hy hxy
  rw [map_add] at hs
  change z+red n b = red n a' - Dyadic.digit n (k c*u)
  rw [← hs,hz'];abel

end Fibre
end ReciprocalSums.EllipticCurves.Center.Receiver.CM
