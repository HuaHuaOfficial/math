import ReceiverLog

/-! Detect the normalized logarithm of a unit using the *actual*
local square-class from the quadratic generator. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open AstraHilbert

theorem odd_unit {u : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ u - 1) : IsUnit u := by
  by_contra hn
  have hd : (2 : ℤ_[2]) ∣ u := by
    simpa using (PadicInt.norm_lt_one_iff_dvd u).mp (PadicInt.not_isUnit_iff.mp hn)
  have h1 := dvd_sub hd h
  rw [sub_sub_cancel] at h1
  obtain ⟨k,hk⟩ := h1
  have he := congrArg (PadicInt.toZModPow 1 (p:=2)) hk
  rw [map_one,map_mul,map_ofNat] at he
  exact (by decide : ∀ x : ZMod 2, (1:ZMod 2) ≠ 2*x) _ he

theorem unit_log48 {u : ℤ_[2]} (hu : ‖(u:ℚ_[2])‖=1)
    (ho : omg (u:ℚ_[2])=1) :
    ∃ L, Log48 (u^12) L ∧ IsUnit L := by
  have he : part (u:ℚ_[2])=u := PadicInt.ext (part_unit hu)
  rw [omg,digit8,he] at ho
  have hn : IsUnit u := PadicInt.isUnit_iff.mpr hu
  obtain ⟨v,hv⟩ := hn.exists_right_inv
  have hv₈ := congrArg (PadicInt.toZModPow 3 (p:=2)) hv
  rw [map_mul,map_one] at hv₈
  have h8 := (by decide : ∀ x y : ZMod 8, x*y=1 → e₈ x = 1 → x=3 ∨ x=5) _ _ hv₈ ho
  have h2 : ∃ k : ℤ_[2], u^2=9+16*k := by
    rcases h8 with h|h
    · have hd : (2:ℤ_[2])^3 ∣ (u-3) := by
        rw [← show ((2:ℕ):ℤ_[2])=(2:ℤ_[2]) by norm_num,
            ← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
            map_sub,map_ofNat,h,sub_self]
      obtain ⟨k,hk⟩ := hd
      rw [show u=3+8*k by linear_combination hk]
      exact ⟨3*k+4*k^2,by ring⟩
    have hd : (2:ℤ_[2])^3 ∣ (u-5) := by
      rw [← show ((2:ℕ):ℤ_[2])=(2:ℤ_[2]) by norm_num,
          ← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
          map_sub,map_ofNat,h,sub_self]
    obtain ⟨k,hk⟩ := hd
    rw [show u=5+8*k by linear_combination hk]
    exact ⟨1+5*k+4*k^2,by ring⟩
  obtain ⟨j,hj⟩ := h2
  obtain ⟨k,hk⟩ : ∃ k : ℤ_[2], u^4=17+32*k :=
    ⟨2+9*j+8*j^2,by rw [show u^4=(u^2)^2 by ring,hj];ring⟩
  obtain ⟨l,hl⟩ : ∃ l : ℤ_[2], u^12=17+32*l :=
    ⟨153+867*k+1632*k^2+1024*k^3,by rw [show u^12=(u^4)^3 by ring,hk];ring⟩
  have hu3 : IsUnit (3:ℤ_[2]) := odd_unit ⟨1,by ring⟩
  obtain ⟨a,ha⟩ := (hu3.dvd : (3:ℤ_[2]) ∣ 1+2*l)
  have h : u^12=1+48*a := by linear_combination hl + 16*ha
  rw [h]
  obtain ⟨L,hL,b,hb⟩ := construct a
  exact ⟨L,hL,odd_unit ⟨l-a-b,by linear_combination -ha - hb⟩⟩

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.odd_unit
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.unit_log48