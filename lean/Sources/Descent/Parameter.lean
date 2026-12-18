import ReceiverIdealLog

/-! Genuine signed parameters for the split prime-ideal translations.
There is no Frobenius assumption in this file. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open Ideal _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {I J : Ideal A} {u v : ℤ_[2]} {e : A →+* ℤ_[2]}
    {p N q : ℕ} {f : Form p N} {o : Oriented A f}

def Parameter (e : A →+* ℤ_[2]) (o : Oriented A f) (I : Ideal A) (t : ℤ_[2]) : Prop :=
  ∃ a b, HasLog e I a ∧ HasLog (e.comp o.twin) I b ∧ t=a-b

theorem Parameter.unique (h : Parameter e o I u) (h' : Parameter e o I v)
    (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1) : u=v := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := h'
  rw [ha.unique hc units,hb.unique hd units]

theorem Parameter.mul (hi : Parameter e o I u) (hj : Parameter e o J v) :
    Parameter e o (I*J) (u+v) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hi
  obtain ⟨c,d,hc,hd,rfl⟩ := hj
  exact ⟨_,_,ha.mul hc,hb.mul hd,by abel⟩

theorem Parameter.principal {x : A} {a b : ℤ_[2]ˣ} (hx : e x=a) (hy : e (o.twin x)=b) :
    Parameter e o (Ideal.span {x}) (log4 a-log4 b) :=
  ⟨_,_,HasLog.span hx,HasLog.span (show (e.comp o.twin) x=b from hy),rfl⟩

theorem Parameter.exists (ho : Odd (Fintype.card (ClassGroup A)))
    (ha : Away e I) (hb : Away (e.comp o.twin) I) : ∃ u, Parameter e o I u := by
  obtain ⟨x,hx⟩ := HasLog.exists ho ha
  obtain ⟨y,hy⟩ := HasLog.exists ho hb
  exact ⟨_,x,y,hx,hy,rfl⟩

variable [hq : Fact q.Prime] (P : Split A q)

theorem Split.distinguish {x : A} (hx : RingHom.ker P.l ^ Fintype.card (ClassGroup A) =
    Ideal.span {x}) : P.l x = 0 ∧ P.r x ≠ 0 := by
  let h := Fintype.card (ClassGroup A)
  have hm : x ∈ RingHom.ker P.l ^ h := by rw [hx];exact Ideal.mem_span_singleton_self _
  constructor
  · exact (Ideal.pow_le_self (show h ≠ 0 from Fintype.card_ne_zero)) hm
  obtain ⟨w,hw,hw'⟩ := P.onto 0 1
  have hx' : w^h ∈ Ideal.span {x} := by
    rw [← hx]
    exact Ideal.pow_mem_pow (show w ∈ RingHom.ker P.l from hw) h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hx'
  intro he
  have hu := congrArg P.r hb
  rw [map_pow,hw',one_pow,map_mul,he,zero_mul] at hu
  exact one_ne_zero hu

theorem Parameter.ne_zero (he : Function.Injective e)
    (ht : Parameter e o (RingHom.ker P.l) u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨a,b,⟨x,hx,l,hl,h₁⟩,⟨y,hy,r,hr,h₂⟩,hab⟩ := ht
  have h : log4 l = log4 r := by rw [← h₁,← h₂,sub_eq_zero.mp hab.symm]
  rw [log4_eq_iff,← hl,← hr,RingHom.comp_apply,← map_pow,← map_pow] at h
  have hc := congrArg P.l (he h)
  have ht' : P.l (o.twin y)=P.r y := DFunLike.congr_fun (o.interchange P).1 y
  rw [map_pow,map_pow,(P.distinguish hx).1,zero_pow (by decide : (12:ℕ) ≠ 0),ht'] at hc
  exact pow_ne_zero _ (P.distinguish hy).2 hc.symm

theorem odd_image (h : Odd q) : IsUnit (q:ℤ_[2]) := by
  obtain ⟨n,rfl⟩ := h
  exact odd_unit ⟨n,by push_cast;ring⟩

theorem Parameter.pair (e : A →+* ℤ_[2]) (o : Oriented A f) (he : Function.Injective e)
    (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    (ho : Odd (Fintype.card (ClassGroup A))) (h₂ : q ≠ 2) :
    ∃ u, Parameter e o (RingHom.ker P.l) u ∧ Parameter e o (RingHom.ker P.r) (-u) ∧
      u ≠ 0 := by
  have hv := odd_image (hq.out.odd_of_ne_two h₂)
  have ha (e' : A →+* ℤ_[2]) (P' : A →+* ZMod q) : Away e' (RingHom.ker P') :=
    ⟨q,by simp,by rw [map_natCast];exact hv⟩
  obtain ⟨u,hu⟩ := Parameter.exists (o:=o) ho (ha e P.l) (ha _ _)
  obtain ⟨v,hv'⟩ := Parameter.exists (o:=o) ho (ha e P.r) (ha _ _)
  have hz := hu.mul hv'
  rw [P.horizontal_mul] at hz
  have hx : Parameter e o (Ideal.span {(q:A)}) (log4 hv.unit-log4 hv.unit) :=
    Parameter.principal (by rw [map_natCast];rfl) (by rw [map_natCast,map_natCast];rfl)
  have heq := hz.unique hx units
  exact ⟨u,hu,by rw [show -u=v by linear_combination -heq];exact hv',
    Parameter.ne_zero P he hu⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Parameter.pair
#print axioms DotsCurve.Center.Receiver.CM.Parameter.ne_zero
#print axioms DotsCurve.Center.Receiver.CM.Parameter.mul