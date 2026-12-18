import DotsCrossChart
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Use the same square radius ‖2‖² at every prime. The first projection
comes from the affine equations, not a count of the local image.
-/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 370000

namespace SplitChart
variable {k : Type*} [Field k] {z x i j y : k}

theorem drop_square (hz : z ≠ 0) (he : z = x*i^2) (hs : IsSquare z) : IsSquare x := by
  rw [he] at hz hs
  simpa only [mul_div_cancel_right₀ _ (mul_ne_zero_iff.mp hz).2] using hs.div (IsSquare.sq i)

theorem paired_drop (h1 : y*i^2 ≠ 0) (h2 : x*y*j^2 ≠ 0)
    (hs : IsSquare ((x*y*j^2)/(y*i^2))) : IsSquare x := by
  have hy := (mul_ne_zero_iff.mp h1).1
  have hi : i ≠ 0 := fun h0 => h1 (by simp [h0])
  have hj : j ≠ 0 := fun h0 => h2 (by simp [h0])
  have he : x = ((x*y*j^2)/(y*i^2)) * (i^2/j^2) := by field_simp <;> ring
  rw [he]
  exact hs.mul ((IsSquare.sq i).div (IsSquare.sq j))
end SplitChart

namespace Ball
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
variable {x y z α β i j l : ℚ_[p]}

noncomputable def rad (p : ℕ) [Fact p.Prime] : ℝ := ‖(2:ℚ_[p])‖^2

theorem pos (p : ℕ) [Fact p.Prime] : 0 < rad p :=
  pow_pos (norm_pos_iff.mpr (by norm_num : (2:ℚ_[p]) ≠ 0)) _

theorem small (p : ℕ) [Fact p.Prime] : rad p ≤ 1 := by
  have h : ‖(2:ℚ_[p])‖ ≤ 1 := by simpa using (Padic.norm_int_le_one (p:=p) 2)
  unfold rad
  exact pow_le_one₀ (norm_nonneg _) h

theorem odd (hne : p ≠ 2) : rad p = 1 := by
  have hc := (Nat.coprime_primes hp.out Nat.prime_two).mpr hne
  have h : ‖(2:ℚ_[p])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr hc
  rw [rad,h,one_pow]

theorem two : rad 2 = 1/4 := by
  have h : ‖(2:ℚ_[2])‖ = (1/2:ℝ) := by simpa using Padic.norm_p (p:=2)
  rw [rad,h]
  norm_num

theorem hensel (h : ‖x-1‖ < rad p) : IsSquare x := by
  have h1 := h.trans_le (small p)
  have hx : ‖x‖ = 1 := by
    simpa using (Padic.norm_eq_of_norm_sub_lt_right (z1:=x) (z2:=1) (by simpa using h1))
  let b : ℤ_[p] := ⟨x,hx.le⟩
  let f : Polynomial ℤ_[p] := X^2 - C b
  have hf : f.aeval (1:ℤ_[p]) = 1-b := by simp [f]
  have hd : f.derivative.aeval (1:ℤ_[p]) = 2 := by norm_num [f]
  have ht : ‖f.aeval (1:ℤ_[p])‖ < ‖f.derivative.aeval (1:ℤ_[p])‖^2 := by
    rw [hf,hd,norm_sub_rev,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one,
        PadicInt.norm_def]
    have h2 := PadicInt.coe_natCast (p:=p) 2
    norm_num at h2
    rw [h2]
    exact h
  obtain ⟨t,ht',_⟩ := hensels_lemma ht
  have he : t^2 = b := sub_eq_zero.mp (by simpa [f] using ht')
  refine (isSquare_iff_exists_sq _).mpr ⟨(t:ℚ_[p]),?_⟩
  rw [← PadicInt.coe_pow,he]

theorem near (h : ‖x-y‖ < rad p * ‖y‖) :
    x ≠ 0 ∧ y ≠ 0 ∧ IsSquare (x/y) := by
  have h1 := h.trans_le (mul_le_of_le_one_left (norm_nonneg _) (small p))
  have hy := norm_pos_iff.mp ((norm_nonneg _).trans_lt h1)
  have hx : x ≠ 0 := norm_pos_iff.mp (by
    rw [Padic.norm_eq_of_norm_sub_lt_right h1]
    exact norm_pos_iff.mpr hy)
  refine ⟨hx,hy,hensel ?_⟩
  rw [div_sub_one hy,norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hy)).mpr h

theorem odd_near (hp2 : p ≠ 2) (h : ‖x-y‖ < ‖y‖) :
    x ≠ 0 ∧ y ≠ 0 ∧ IsSquare (x/y) :=
  near (by rw [odd hp2,one_mul]; exact h)

theorem val_eq (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) : x.valuation = y.valuation := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact norm_ne_zero_iff.mpr hy)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy,
      zpow_right_inj₀ (by linarith : (0:ℝ) < p) hp'.ne',neg_inj] at h
  exact h

theorem even_sq (h : IsSquare x) : Even x.valuation := by
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp h
  rw [hv,Padic.valuation_pow,Nat.cast_two]
  exact ⟨v.valuation,two_mul _⟩

theorem even_eq (hz : z ≠ 0) (h : ‖x*i^2‖ = ‖z‖) :
    Even x.valuation ↔ Even z.valuation := by
  have h0 : x*i^2 ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact norm_ne_zero_iff.mpr hz)
  obtain ⟨hx,hi⟩ := mul_ne_zero_iff.mp h0
  rw [← val_eq hz h,Padic.valuation_mul hx hi,Padic.valuation_pow,Nat.cast_two,
    Int.even_iff,Int.even_iff]
  omega

theorem first_near (h : SplitChart α β x y) (ha : IsSquare α)
    (hg : ‖α-β‖ < rad p * (rad p * ‖α‖)) : IsSquare x := by
  rcases h with ⟨hs,_⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact hs
  by_cases hc : ‖z-α‖ < rad p * ‖α‖
  · obtain ⟨hz,ha0,hz'⟩ := near hc
    exact SplitChart.drop_square hz hi (by simpa only [div_mul_cancel₀ _ ha0] using hz'.mul ha)
  have hh : ‖(z-β)-(z-α)‖ < rad p * ‖z-α‖ := by
    rw [show (z-β)-(z-α) = α-β by ring]
    exact hg.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hc) (pos p).le)
  obtain ⟨h1,h2,hq⟩ := near hh
  rw [hj] at h2 hq
  rw [hl] at h1 hq
  exact SplitChart.paired_drop h2 h1 hq

theorem sub_max (hx : ‖x‖ ≠ ‖y‖) : ‖x-y‖ = max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg,Padic.add_eq_max_of_ne (show ‖x‖ ≠ ‖-y‖ by simpa using hx),norm_neg]

theorem first_even (h : SplitChart α β x y) (ha : α ≠ 0)
    (hea : Even α.valuation) (he : ‖α‖ = ‖β‖) : Even x.valuation := by
  rcases h with ⟨hs,_⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact even_sq hs
  by_cases hz : ‖z‖ = ‖α‖
  · rw [hi] at hz
    exact (even_eq ha hz).mpr hea
  have hz' : ‖z‖ ≠ ‖β‖ := by rwa [← he]
  have hn : ‖z-α‖ = ‖z-β‖ := by rw [sub_max hz,sub_max hz',he]
  have hn0 : z-α ≠ 0 := sub_ne_zero.mpr (fun eq => hz (congrArg norm eq))
  rw [hj,hl] at hn
  rw [hj] at hn0
  have hl0 : x*y*l^2 ≠ 0 := norm_ne_zero_iff.mp (by rw [← hn]; exact norm_ne_zero_iff.mpr hn0)
  have hv := val_eq hl0 hn
  obtain ⟨hy,hj0⟩ := mul_ne_zero_iff.mp hn0
  obtain ⟨hxy,hl0'⟩ := mul_ne_zero_iff.mp hl0
  obtain ⟨hx,_⟩ := mul_ne_zero_iff.mp hxy
  rw [Padic.valuation_mul hy hj0,Padic.valuation_mul hxy hl0',Padic.valuation_mul hx hy,
    Padic.valuation_pow,Padic.valuation_pow,Nat.cast_two] at hv
  rw [Int.even_iff]
  omega

#print axioms first_near
#print axioms first_even
end Ball
end DotsLift.CrossPrime
