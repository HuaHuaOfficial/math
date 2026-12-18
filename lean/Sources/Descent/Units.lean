import ReceiverLimit

/-! The arithmetic ring class coordinate is the continuous dyadic log
divided by four on local units. Its finite layers and normalization are
controlled integrally, not by a chosen characteristic-zero branch. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

theorem even_iff (a : ℤ_[2]) : (2:ℤ_[2]) ∣ a ↔ PadicInt.toZModPow 1 a = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
      Nat.cast_ofNat,pow_one]

theorem unit_odd {x : ℤ_[2]} (h : IsUnit x) : (2:ℤ_[2]) ∣ x-1 := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  have he := congrArg (PadicInt.toZModPow 1 (p:=2)) hv
  rw [map_mul,map_one] at he
  rw [even_iff,map_sub,map_one,sub_eq_zero]
  exact (by decide : ∀ a b : ZMod 2, a*b=1 → a=1) _ _ he

theorem exists_log {x : ℤ_[2]} (h : IsUnit x) : ∃ L, Log48 (x^12) L := by
  obtain ⟨k,hk⟩ := unit_odd h
  have ht : (2:ℤ_[2]) ∣ k^2+k := by
    rw [even_iff,map_add,map_pow]
    exact (by decide : ∀ a : ZMod 2, a^2+a=0) _
  obtain ⟨t,ht⟩ := ht
  have hs : x^2=1+8*t := by
    rw [show x=1+2*k by linear_combination hk]
    linear_combination 4*ht
  let r := t+4*t^2
  have hr : x^4=1+16*r := by rw [show x^4=(x^2)^2 by ring,hs];unfold r;ring
  have hu3 : IsUnit (3:ℤ_[2]) := odd_unit ⟨1,by ring⟩
  obtain ⟨a,ha⟩ := (hu3.dvd : (3:ℤ_[2]) ∣ 3*r+48*r^2+256*r^3)
  have he : x^12=1+48*a := by
    rw [show x^12=(x^4)^3 by ring,hr]
    linear_combination 16*ha
  rw [he]
  obtain ⟨L,hL,_⟩ := construct a
  exact ⟨L,hL⟩

def log4 (x : ℤ_[2]ˣ) : ℤ_[2] := (exists_log x.isUnit).choose

theorem log4_spec (x : ℤ_[2]ˣ) : Log48 ((x:ℤ_[2])^12) (log4 x) :=
  (exists_log x.isUnit).choose_spec

theorem log4_mul (x y : ℤ_[2]ˣ) : log4 (x*y) = log4 x+log4 y := by
  apply (log4_spec _).unique
  rw [Units.val_mul,mul_pow]
  exact (log4_spec x).mul (log4_spec y)

theorem log4_inv (x : ℤ_[2]ˣ) : log4 x⁻¹ = -log4 x := by
  apply (log4_spec _).unique
  apply (log4_spec x).invert
  rw [← mul_pow,Units.mul_inv,one_pow]

theorem log4_eq_iff (x y : ℤ_[2]ˣ) :
    log4 x = log4 y ↔ (x:ℤ_[2])^12=(y:ℤ_[2])^12 := by
  refine ⟨fun h => ?_,fun h => (log4_spec x).unique (h.symm ▸ log4_spec y)⟩
  have he : log4 (x*y⁻¹)=0 := by rw [log4_mul,log4_inv,h,add_neg_cancel]
  have ha := (log4_spec _).trivial_iff.mp he
  rw [Units.val_mul,mul_pow] at ha
  calc
    (x:ℤ_[2])^12 = (x:ℤ_[2])^12*((↑y⁻¹:ℤ_[2])^12*(y:ℤ_[2])^12) := by
      rw [← mul_pow,Units.inv_mul,one_pow,mul_one]
    _ = (y:ℤ_[2])^12 := by rw [← mul_assoc,ha,one_mul]

theorem log4_neg (x : ℤ_[2]ˣ) : log4 (-x) = log4 x :=
  (log4_eq_iff _ _).mpr (by rw [Units.val_neg];ring)

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.exists_log
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.log4_eq_iff