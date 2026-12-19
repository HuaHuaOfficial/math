import ReciprocalSums.LocalFields.OneLayer
import ReciprocalSums.QuadraticOrders.OrderGenerator

/-! An explicit nonsquare with controlled support and dyadic residue
in every finite extension of the split quadratic ground field. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.QuadraticOrders
open scoped Classical
variable {L : Type*} [Field L] [NumberField L] {ω : 𝓞 L}

omit [NumberField L] in
theorem clear_square (he : (2:𝓞 L) ∣ ω*(1-ω)) :
    ∀ z ∈ dyadic (1-ω)^2, (4:𝓞 L) ∣ ω^2*z := by
  intro z hz
  have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_dyadic ω) 2) hz
  rw [←mul_pow,dyadic_mul he,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  norm_num at hm
  exact hm

omit [NumberField L] in
theorem residue_one (ω : 𝓞 L) :
    Ideal.Quotient.mk (dyadic (1-ω)) ω = 1 := by
  symm
  rw [←map_one (Ideal.Quotient.mk (dyadic (1-ω)))]
  exact Ideal.Quotient.eq.mpr (mem_dyadic _)

theorem controlled_nonsquare {n : ℕ} (hn : 0 < n) (hd : 2*n ≤ Module.finrank ℚ L)
    (he : (2:𝓞 L) ∣ ω*(1-ω)) (hW : absNorm (dyadic ω)=2^n)
    (hB : absNorm (dyadic (1-ω))=2^n) :
    ∃ (θ c : 𝓞 L) (k : ℕ), ¬IsSquare (θ:L) ∧ θ ∣ (2:𝓞 L)^k ∧
      IsUnit (Ideal.Quotient.mk (dyadic (1-ω)) θ) ∧ (4:𝓞 L) ∣ ω^2*(θ-c^2) := by
  let W := dyadic ω
  let B := dyadic (1-ω)
  let h := Fintype.card (ClassGroup (𝓞 L))
  have hw : W ≠ 0 := by
    intro hw
    have hh := dyadic_two ω
    change (2:𝓞 L) ∈ W at hh
    rw [hw] at hh
    exact (by norm_num : (2:𝓞 L)≠0) hh
  obtain ⟨a,ha⟩ := power_generator hw
  have had : a ∣ (2:𝓞 L)^h := by
    rw [←Ideal.mem_span_singleton,←ha]
    exact Ideal.pow_mem_pow (dyadic_two ω) _
  have ha' : a≠0 := by
    intro hz
    rw [hz,zero_dvd_iff] at had
    exact (pow_ne_zero h (by norm_num : (2:𝓞 L)≠0)) had
  have ha₀ : ¬IsUnit a := by
    intro hu
    have ht : W = ⊤ := by
      have hh : W^h=⊤ := ha.trans (Ideal.span_singleton_eq_top.mpr hu)
      exact top_unique (hh ▸ (Ideal.pow_le_self (I:=W) (Fintype.card_ne_zero : h≠0)))
    rw [show dyadic ω=⊤ from ht,←Ideal.one_eq_top,map_one] at hW
    exact ne_of_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) hn.ne') hW
  have haB : IsUnit (Ideal.Quotient.mk B a) := by
    have hdv : a ∣ ω^h := by
      rw [←Ideal.mem_span_singleton,←ha]
      exact Ideal.pow_mem_pow (mem_dyadic ω) _
    obtain ⟨t,ht⟩ := hdv
    have ht' : IsUnit (Ideal.Quotient.mk B a * Ideal.Quotient.mk B t) := by
      rw [←map_mul,←ht,map_pow,show Ideal.Quotient.mk B ω=1 from residue_one ω,one_pow]
      exact isUnit_one
    exact isUnit_of_mul_isUnit_left ht'
  obtain ⟨θ,c,hθ,hdiv,hθB,hc⟩ := layer_square hd (dyadic_two _) (residue_one ω)
    (clear_square he) hB.le ha₀ ha' haB
  refine ⟨θ,c,h*2,hθ,?_,hθB,clear_square he _ hc⟩
  rw [pow_mul]
  exact hdiv.trans (pow_dvd_pow_of_dvd had _)

end ReciprocalSums.OnePlace
