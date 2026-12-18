import ReceiverLogUnit

/-! The congruences define a genuine dyadic power limit. The
argument does not merely introduce a formal symbol for log. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open Filter Topology

variable {x L : ℤ_[2]}

theorem Log48.limit (h : Log48 x L) :
    Tendsto (fun n : ℕ => (((x:ℚ_[2])^(2^n)-1)/(48*2^n))) atTop (𝓝 (L:ℚ_[2])) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : ‖(2:ℚ_[2])‖ < 1 := by simpa only [Nat.cast_ofNat] using Padic.norm_p_lt_one (p:=2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hn)
  obtain ⟨z,hz⟩ := h n
  have hz' : (x:ℚ_[2])^(2^n)=1+48*2^n*((L:ℚ_[2])+2^n*z) := by
    have h₂ : ((2:ℤ_[2]):ℚ_[2])=2 := by
      simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p:=2) 2)
    have h₄₈ : ((48:ℤ_[2]):ℚ_[2])=48 := by
      simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p:=2) 48)
    simpa [h₂,h₄₈] using congrArg (fun a : ℤ_[2] => (a:ℚ_[2])) hz
  have hl : (((x:ℚ_[2])^(2^n)-1)/(48*2^n)) - L = 2^n*(z:ℚ_[2]) := by
    rw [hz'];field_simp;ring
  rw [hl,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) z.property

theorem Log48.trivial_iff (h : Log48 x L) : L = 0 ↔ x = 1 := by
  constructor
  · intro he
    rw [he] at h
    have h0 : ∃ a : ℤ_[2], x = 1+48*a := by
      obtain ⟨z,hz⟩ := h 0
      exact ⟨z,by simpa using hz⟩
    obtain ⟨a,rfl⟩ := h0
    have ha (n : ℕ) : (2:ℤ_[2])^n ∣ a := by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨v,hv⟩ := ih
        obtain ⟨z,hz⟩ := h (n+1)
        have hd : slope a (n+1) = 2^(n+1)*z := by
          rw [slope_pow,zero_add] at hz
          exact mul_left_cancel₀ (by norm_num : (48:ℤ_[2])*2^(n+1) ≠ 0)
            (add_left_cancel hz)
        have hs (j : ℕ) : (2:ℤ_[2])^(n+1) ∣ slope a j - a := by
          induction j with
          | zero => simp [slope]
          | succ j hij =>
            obtain ⟨w,hw⟩ := hij
            have hq : slope a j = 2^n*(v+2*w) := by
              rw [pow_succ] at hw
              linear_combination hw+hv
            rw [slope,hq]
            refine ⟨w + 12*2^j*2^n*(v+2*w)^2,?_⟩
            rw [pow_succ]
            linear_combination -hv
        obtain ⟨t,ht⟩ := hs (n+1)
        exact ⟨z-t,by linear_combination hd-ht⟩
    have haz : a=0 := by
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      rw [map_zero,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
        Nat.cast_ofNat]
      exact ha n
    simp [haz]
  rintro rfl
  exact h.unique (by intro n;exact ⟨0,by simp⟩)

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.Log48.limit
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.Log48.trivial_iff