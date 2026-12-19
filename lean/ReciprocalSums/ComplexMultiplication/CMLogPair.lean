import ReciprocalSums.Descent.Parameter
import ReciprocalSums.Descent.Digit
import ReciprocalSums.IdealSieve.IdealPair

/-! Write the actual CM translation parameter using a single
primitive principal generator and its conjugate. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.EllipticCurves.Center.Receiver.CM
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {d N q h : ℕ} [hq : Fact q.Prime]
  {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
  {f : Form d N} {o : Oriented R f} {e : R →+* ℤ_[2]}
  {x : R} {u v : ℤ_[2]ˣ} {t : ℤ_[2]}

theorem odd_to_unit (hh : Odd h) : IsUnit (h:ℤ_[2]) := by
  obtain ⟨a,ha⟩ := hh
  rw [ha]
  exact odd_unit ⟨a,by push_cast;ring⟩

theorem log_of_same_generator {I : Ideal R} (hh : Odd (Fintype.card (ClassGroup R)))
    (hu : ∀ y : R, IsUnit y → y=1 ∨ y= -1)
    (hI : I^Fintype.card (ClassGroup R)=span {x})
    (he : e x=u.val) (hv : e (o.twin x)=v.val) (ht : Parameter e o I t) :
    (Fintype.card (ClassGroup R):ℤ_[2])*t=log4 (u/v) := by
  have hunit := odd_to_unit hh
  obtain ⟨a,ha⟩ := (hunit.dvd : (Fintype.card (ClassGroup R):ℤ_[2]) ∣ log4 u)
  obtain ⟨b,hb⟩ := (hunit.dvd : (Fintype.card (ClassGroup R):ℤ_[2]) ∣ log4 v)
  have hs : Parameter e o I (a-b) :=
    ⟨a,b,⟨x,hI,u,he,ha.symm⟩,⟨x,hI,v,hv,hb.symm⟩,rfl⟩
  rw [ht.unique hs hu,mul_sub,←ha,←hb,div_eq_mul_inv,log4_mul,log4_inv,sub_eq_add_neg]

theorem log_congruence (hh : Odd h) (ht : (h:ℤ_[2])*t=log4 u) (n : ℕ) :
    red n t=0 ↔ red (n+2) u.val=1 ∨ red (n+2) u.val= -1 := by
  have he : red n t=0 ↔ red n (log4 u)=0 := by
    rw [←ht,map_mul]
    exact ⟨fun hz => by rw [hz,mul_zero],fun hz =>
      ((odd_to_unit hh).map (red n)).mul_left_cancel (hz.trans (mul_zero _).symm)⟩
  rw [he,kernel]
  apply or_congr <;> constructor <;> intro h
  · exact congrArg Units.val h
  · exact Units.ext h
  · exact congrArg Units.val h
  · exact Units.ext h

omit [IsDedekindDomain R] [Fintype (ClassGroup R)] in
theorem twin_delta (o : Oriented R f) :
    o.twin (2*o.root+(f.b:R))= -(2*o.root+(f.b:R)) := by
  rw [map_add,map_mul,map_ofNat,map_natCast,o.twin_root]
  ring

variable [CharZero R] [Algebra.IsQuadraticExtension ℤ R] [Module.Finite ℤ R]

theorem log_pair (P : Split R q) (hd : d.Prime) (hm : d%16=7) (hp : q≠2)
    (hh : Odd (Fintype.card (ClassGroup R)))
    (hu : ∀ y : R, IsUnit y → y=1 ∨ y= -1)
    (ht : Parameter e o (RingHom.ker P.l) t) :
    ∃ (A B : ℤ) (s : ℤ_[2]) (u v : ℤ_[2]ˣ),
      IsCoprime A B ∧ A^2+(d:ℤ)*B^2=(q:ℤ)^Fintype.card (ClassGroup R) ∧
      (¬(q:ℤ)∣A) ∧ (¬(q:ℤ)∣B) ∧ s^2= -(d:ℤ_[2]) ∧
      u.val=(A:ℤ_[2])+B*s ∧ u.val*v.val=(q:ℤ_[2])^Fintype.card (ClassGroup R) ∧
      (Fintype.card (ClassGroup R):ℤ_[2])*t=log4 (u/v) := by
  obtain ⟨a,b,⟨x,hx,u,he,_⟩,_⟩ := id ht
  obtain ⟨hl,hr⟩ := P.distinguish hx
  obtain ⟨A,B,hc,hN,hx',hA,hB,-⟩ := ReciprocalSums.RayClassGroups.ideal_pair hd hm o.discr hp hx hl hr
  let s := e (2*o.root+(f.b:R))
  have hs : s^2= -(d:ℤ_[2]) := by
    rw [show s=e _ from rfl,←map_pow,o.discr,map_neg,map_natCast]
  have h₁ : u.val=(A:ℤ_[2])+B*s := by
    rw [←he,hx',map_add,map_mul,map_intCast,map_intCast]
  have h₂ : e (o.twin x)=(A:ℤ_[2])-B*s := by
    rw [hx',map_add,map_mul,map_intCast,map_intCast,twin_delta,
      map_add,map_mul,map_intCast,map_intCast,map_neg,mul_neg,sub_eq_add_neg]
  have hn : u.val*e (o.twin x)=(q:ℤ_[2])^Fintype.card (ClassGroup R) := by
    have hz := congrArg (fun z : ℤ => (z:ℤ_[2])) hN
    push_cast at hz
    rw [h₁,h₂]
    linear_combination hz - (B:ℤ_[2])^2*hs
  have hv : IsUnit (e (o.twin x)) := isUnit_of_dvd_unit
    (dvd_mul_left _ u.val) (by rw [hn];exact (odd_image (hq.out.odd_of_ne_two hp)).pow _)
  refine ⟨A,B,s,u,hv.unit,hc,hN,hA,hB,hs,h₁,hn,?_⟩
  exact log_of_same_generator hh hu hx he (v:=hv.unit) rfl ht

end ReciprocalSums.CMCharacters
