import ReciprocalSums.SimultaneousPrimes.CrossCompass
import ReciprocalSums.SimultaneousPrimes.CrossSpindle
import Mathlib.Analysis.Real.Sqrt

/-! After removing the two ramified parity bits, the *same* two readings
give a class on the untwisted curve, and have positive real signs. -/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace CleanTwist
variable {α β x y : ℚ} {j ℓ : ℕ}

theorem big_unit [hj : Fact j.Prime] (hx : x ≠ 0) (hn : x.num.natAbs < j) (hd : x.den < j) :
    ‖(x:ℚ_[j])‖ = 1 := by
  have hu : ‖(x.num:ℚ_[j])‖ = 1 := by
    apply Padic.norm_intCast_eq_one_iff.mpr
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    exact (hj.out.coprime_iff_not_dvd.mpr
      (fun h => hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) h))).symm
  have hv : ‖(x.den:ℚ_[j])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hj.out.coprime_iff_not_dvd.mpr
      (fun h => hd.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero x.den_nz) h)))
  have he : (x.num:ℚ_[j]) / (x.den:ℚ_[j]) = (x:ℚ_[j]) := by
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z:ℚ_[j])) (Rat.num_div_den x)
  rw [← he,norm_div,hu,hv,div_one]

theorem above [Fact j.Prime] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (hl : twistCutoff α β < j) :
    ‖(α:ℚ_[j])‖ = 1 ∧ ‖(β:ℚ_[j])‖ = 1 ∧ ‖(α:ℚ_[j])-(β:ℚ_[j])‖ = 1 := by
  unfold twistCutoff at hl
  rw [← Rat.cast_sub]
  exact ⟨big_unit ha (by omega) (by omega),big_unit hb (by omega) (by omega),
    big_unit (sub_ne_zero.mpr hab) (by omega) (by omega)⟩

variable [hℓ : Fact ℓ.Prime] (hc : CleanTwist (twistCutoff α β) ℓ)

theorem outer [hj : Fact j.Prime] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (hl : twistCutoff α β < j) (hne : j ≠ ℓ)
    (h : EveryChart (-(ℓ:ℚ)*α) (-(ℓ:ℚ)*β) x y) :
    Even (padicValRat j x) ∧ Even (padicValRat j y) := by
  obtain ⟨h₁,h₂,h₃⟩ := above ha hb hab hl
  have hd : ‖(-(ℓ:ℚ_[j]))‖ = 1 := by
    rw [norm_neg]
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hj.out hℓ.out).mpr hne)
  have hf := h.finite j
  simp only [Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast] at hf
  rw [← Padic.valuation_ratCast,← Padic.valuation_ratCast]
  exact Residue.twist_good h₁ h₂ h₃ hd hf

include hc

theorem index_one (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    padicValRat ℓ (-(ℓ:ℚ)*α) = 1 ∧ padicValRat ℓ (-(ℓ:ℚ)*β) = 1 ∧
    padicValRat ℓ ((-(ℓ:ℚ)*α)-(-(ℓ:ℚ)*β)) = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := above ha hb hab hc.large
  have val {z : ℚ} (hu : ‖(z:ℚ_[ℓ])‖ = 1) : padicValRat ℓ (-(ℓ:ℚ)*z) = 1 := by
    rw [← Padic.valuation_ratCast,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast]
    apply Eq.trans _ (Padic.valuation_p (p:=ℓ))
    apply Ball.val_eq (by exact_mod_cast hℓ.out.ne_zero)
    rw [norm_mul,norm_neg,hu,mul_one]
  rw [← Rat.cast_sub] at h₃
  rw [← mul_sub]
  exact ⟨val h₁,val h₂,val h₃⟩

theorem central (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h : EveryChart (-(ℓ:ℚ)*α) (-(ℓ:ℚ)*β) x y)
    (hx : Even (padicValRat ℓ x)) (hy : Even (padicValRat ℓ y)) :
    IsSquare (x:ℚ_[ℓ]) ∧ IsSquare (y:ℚ_[ℓ]) := by
  obtain ⟨h₁,h₂,_⟩ := above ha hb hab hc.large
  have hf := h.finite ℓ
  have h0 : (-(ℓ:ℚ)*α) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hℓ.out.ne_zero)) ha
  rw [← Padic.valuation_ratCast] at hx hy
  refine Residue.twist_ramified hc.not_two (by exact_mod_cast h0) ?_ ?_ hx hy hf
  · rw [Padic.valuation_ratCast,(hc.index_one ha hb hab).1]
    decide
  · simp only [Rat.cast_mul,norm_mul,h₁,h₂]

theorem recover (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h : EveryChart (-(ℓ:ℚ)*α) (-(ℓ:ℚ)*β) x y)
    (hx : Even (padicValRat ℓ x)) (hy : Even (padicValRat ℓ y)) :
    EveryChart α β x y ∧ 0 < x ∧ 0 < y := by
  have ho (j : ℕ) (hj : j.Prime) (ht : twistCutoff α β < j) :
      Even (padicValRat j x) ∧ Even (padicValRat j y) := by
    by_cases he : j = ℓ
    · subst j; exact ⟨hx,hy⟩
    letI : Fact j.Prime := ⟨hj⟩
    exact outer ha hb hab ht he h
  obtain ⟨hs,ht⟩ := hc.central ha hb hab h hx hy
  have hx' := hc.supported_pos h.nx (fun j hj H => (ho j hj H).1) hs
  have hy' := hc.supported_pos h.ny (fun j hj H => (ho j hj H).2) ht
  refine ⟨⟨h.nx,h.ny,?_,?_⟩,hx',hy'⟩
  · exact Or.inl ⟨Real.isSquare_iff.mpr (by exact_mod_cast hx'.le),
      Real.isSquare_iff.mpr (by exact_mod_cast hy'.le)⟩
  intro j hj
  rcases le_or_gt j (twistCutoff α β) with hj'|hj'
  · obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (hc.small j hj')
    have hv' : v ≠ 0 := by
      intro h0
      rw [h0,zero_pow (by decide : 2 ≠ (0:ℕ))] at hv
      exact (neg_ne_zero.mpr (show (ℓ:ℚ_[j]) ≠ 0 by exact_mod_cast hℓ.out.ne_zero)) hv
    have hf := h.finite j
    simp only [Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,hv] at hf
    exact (SplitChart.stretch_iff hv').mp hf
  obtain ⟨h₁,h₂,h₃⟩ := above ha hb hab hj'
  have hn : j ≠ 2 := by unfold twistCutoff at hj'; omega
  obtain ⟨hu,hv⟩ := ho j hj.out hj'
  rw [← Padic.valuation_ratCast] at hu hv
  exact Residue.good_even hn h₁ h₂ h₃ (by exact_mod_cast h.nx) (by exact_mod_cast h.ny) hu hv

end CleanTwist
end ReciprocalSums.CrossPrime
