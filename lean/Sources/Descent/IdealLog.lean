import ReceiverTwin

/-! One-sided additive ideal parameter away from its dyadic place.
This is defined by actual principalization, without invoking
reciprocity. Its character on the CM tower is constructed later. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open AstraQuadraticOrder Ideal
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {I J : Ideal A} {u v : ℤ_[2]} {e : A →+* ℤ_[2]}

def Away (e : A →+* ℤ_[2]) (I : Ideal A) : Prop := ∃ x ∈ I, IsUnit (e x)

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem Away.mul (hi : Away e I) (hj : Away e J) : Away e (I*J) := by
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := hj
  exact ⟨x*y,Ideal.mul_mem_mul hx hy,by rw [map_mul];exact hx'.mul hy'⟩

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem Away.of_clean (hi : Clean I 2) (e : A →+* ℤ_[2]) : Away e I := by
  obtain ⟨x,hx,he⟩ := hi.residue ((PadicInt.toZModPow 1).comp e)
  exact ⟨x,hx,odd_unit ((even_iff _).mpr (by
    rw [map_sub,map_one,sub_eq_zero];exact he))⟩

def HasLog (e : A →+* ℤ_[2]) (I : Ideal A) (v : ℤ_[2]) : Prop :=
  ∃ a : A, I^Fintype.card (ClassGroup A)=span {a} ∧ ∃ x : ℤ_[2]ˣ, e a=x ∧
    (Fintype.card (ClassGroup A):ℤ_[2])*v=log4 x

theorem HasLog.exists (he : Odd (Fintype.card (ClassGroup A)))
    (hi : Away e I) : ∃ u, HasLog e I u := by
  obtain ⟨x,hx,hu⟩ := hi
  have hn : I ≠ 0 := by
    intro h
    rw [h] at hx
    have hx0 : x=0 := hx
    exact hu.ne_zero (by simp [hx0])
  obtain ⟨a,ha⟩ := power_generator hn
  let h := Fintype.card (ClassGroup A)
  have hm : x^h ∈ span {a} := ha ▸ Ideal.pow_mem_pow hx h
  have hu' : IsUnit (e a) := isUnit_of_dvd_unit
    (map_dvd e (mem_span_singleton.mp hm)) (by rw [map_pow];exact hu.pow _)
  have hh : IsUnit (h:ℤ_[2]) := by
    obtain ⟨n,hn'⟩ := he
    apply odd_unit
    exact ⟨n,by unfold h;rw [hn'];push_cast;ring⟩
  obtain ⟨v,hv⟩ := (hh.dvd : (h:ℤ_[2]) ∣ log4 hu'.unit)
  exact ⟨v,a,ha,hu'.unit,rfl,hv.symm⟩

theorem HasLog.unique (h : HasLog e I u) (h' : HasLog e I v)
    (units : ∀ x : A, IsUnit x → x=1 ∨ x= -1) : u=v := by
  obtain ⟨a,ha,x,hx,h₁⟩ := h
  obtain ⟨b,hb,y,hy,h₂⟩ := h'
  obtain ⟨z,hz⟩ := span_singleton_eq_span_singleton.mp (ha.symm.trans hb)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (ClassGroup A):ℤ_[2]) ≠ 0)
  rw [h₁,h₂,log4_eq_iff,← hx,← hy,← hz,map_mul]
  rcases units _ z.isUnit with h|h <;> rw [h] <;> simp only [map_one,map_neg] <;> ring

theorem HasLog.mul (hi : HasLog e I u) (hj : HasLog e J v) :
    HasLog e (I*J) (u+v) := by
  obtain ⟨a,ha,x,hx,h₁⟩ := hi
  obtain ⟨b,hb,y,hy,h₂⟩ := hj
  exact ⟨a*b,by rw [mul_pow,ha,hb,span_singleton_mul_span_singleton],
    x*y,by rw [map_mul,hx,hy,Units.val_mul],by rw [mul_add,h₁,h₂,log4_mul]⟩

theorem HasLog.span {a : A} {x : ℤ_[2]ˣ} (hx : e a=x) :
    HasLog e (Ideal.span {a}) (log4 x) := by
  have hp (n : ℕ) : log4 (x^n) = n*log4 x := by
    induction n with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul]
      exact (log4_spec _).trivial_iff.mpr (by simp)
    | succ n ih => rw [pow_succ,log4_mul,ih,Nat.cast_succ,add_mul,one_mul]
  exact ⟨a^Fintype.card (ClassGroup A),by rw [span_singleton_pow],x^Fintype.card (ClassGroup A),by rw [map_pow,Units.val_pow_eq_pow_val,hx],(hp _).symm⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.HasLog.exists
#print axioms DotsCurve.Center.Receiver.CM.HasLog.unique
#print axioms DotsCurve.Center.Receiver.CM.HasLog.mul
#print axioms DotsCurve.Center.Receiver.CM.HasLog.span