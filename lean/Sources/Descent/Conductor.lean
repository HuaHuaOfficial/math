import ReceiverUnits

/-! Exact conductor of the normalized logarithm at finite level. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

theorem unit_factor {x y u : ℤ_[2]} (hu : IsUnit u) : x ∣ y*u ↔ x ∣ y := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  exact ⟨fun h => by simpa only [mul_assoc,hb,mul_one] using (dvd_mul_of_dvd_left h b),
    fun h => dvd_mul_of_dvd_left h _⟩

theorem slope_dvd (a : ℤ_[2]) (n j : ℕ) :
    (2:ℤ_[2])^n ∣ slope a j ↔ (2:ℤ_[2])^n ∣ a := by
  induction j with
  | zero => simp [slope]
  | succ j ih =>
    have hu : IsUnit (1+24*2^j*slope a j) :=
      odd_unit ⟨12*2^j*slope a j,by ring⟩
    rw [show slope a (j+1) = slope a j * (1+24*2^j*slope a j) by rw [slope];ring,
      unit_factor hu,ih]

theorem log_dvd {x L : ℤ_[2]} (h : Log48 x L) (n : ℕ) :
    (2:ℤ_[2])^n ∣ L ↔ (2:ℤ_[2])^(n+4) ∣ x-1 := by
  have he : ∃ a : ℤ_[2], x = 1+48*a := by
    obtain ⟨z,hz⟩ := h 0
    exact ⟨L+z,by simpa using hz⟩
  obtain ⟨a,rfl⟩ := he
  obtain ⟨z,hz⟩ := h n
  rw [slope_pow] at hz
  have ht : slope a n = L+2^n*z :=
    mul_left_cancel₀ (by norm_num : (48:ℤ_[2])*2^n ≠ 0) (add_left_cancel hz)
  have hu : IsUnit (3:ℤ_[2]) := odd_unit ⟨1,by ring⟩
  rw [show (1:ℤ_[2])+48*a-1=2^4*(a*3) by ring,pow_add,mul_comm ((2:ℤ_[2])^n),
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])^4≠0),unit_factor hu,
    ← slope_dvd a n n,ht]
  exact ⟨fun h => dvd_add h (dvd_mul_right _ _),fun h => by
    simpa using dvd_sub h (dvd_mul_right ((2:ℤ_[2])^n) z)⟩

theorem adjacent (a : ℤ_[2]) (n : ℕ) :
    (2:ℤ_[2])^n ∣ a*(a+1) ↔ (2:ℤ_[2])^n ∣ a ∨ (2:ℤ_[2])^n ∣ a+1 := by
  refine ⟨fun h => ?_,fun h => h.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right h _)⟩
  have he : (2:ℤ_[2]) ∣ a ∨ (2:ℤ_[2]) ∣ a-1 := by
    rw [even_iff,even_iff,map_sub,map_one,sub_eq_zero]
    exact (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) _
  rcases he with h₀|h₀
  · exact Or.inl ((unit_factor (odd_unit (show (2:ℤ_[2]) ∣ a+1-1 by simpa using h₀))).mp h)
  rw [mul_comm] at h
  exact Or.inr ((unit_factor (odd_unit h₀)).mp h)

theorem log4_layer (x : ℤ_[2]ˣ) (n : ℕ) :
    (2:ℤ_[2])^n ∣ log4 x ↔ (2:ℤ_[2])^(n+2) ∣ (x:ℤ_[2])-1 ∨
      (2:ℤ_[2])^(n+2) ∣ (x:ℤ_[2])+1 := by
  obtain ⟨a,ha⟩ := unit_odd x.isUnit
  have hx : (x:ℤ_[2])=1+2*a := by linear_combination ha
  have hu : IsUnit ((1+2*(a^2+a))*((x:ℤ_[2])^8+(x:ℤ_[2])^4+1)) := by
    apply odd_unit
    rw [even_iff,hx]
    simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
    generalize PadicInt.toZModPow 1 a = z
    exact (by decide : ∀ z : ZMod 2, (1+2*(z^2+z))*((1+2*z)^8+(1+2*z)^4+1)-1=0) z
  have hp : (x:ℤ_[2])^12-1 =
      2^3*(a*(a+1)*((1+2*(a^2+a))*((x:ℤ_[2])^8+(x:ℤ_[2])^4+1))) := by rw [hx];ring
  rw [log_dvd (log4_spec x),hp,show n+4=3+(n+1) by omega,pow_add,
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])^3≠0),unit_factor hu,adjacent,
    ha,show (x:ℤ_[2])+1=2*(a+1) by linear_combination ha,
    show n+2=1+(n+1) by omega,pow_add (2:ℤ_[2]) 1 (n+1),pow_one,
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])≠0),
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])≠0)]

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.log_dvd
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.log4_layer