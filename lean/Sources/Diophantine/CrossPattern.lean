import DotsCrossNewton

/-! The two neighbouring odd places and the dyadic place. -/
namespace DotsLift.CrossPrime.MovingData
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 570000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
variable {j : ℕ} [hj : Fact j.Prime]
include d hp

theorem norm_close (hm : j ∈ [u,n]) :
    j ≠ 2 ∧ ‖(xTop l₁ l₂ r s t w:ℚ_[j])‖ = 1 ∧
      ‖(xTop l₁ l₂ r s t w:ℚ_[j])-xLow s t q‖ = ‖(j:ℚ_[j])‖ ∧
      J(xTop l₁ l₂ r s t w | j) = 1 := by
  have hd := d.distinct
  have h2 : j ≠ 2 := by
    have ho := Nat.odd_iff.mp (d.uOdd hp)
    have hn := d.n8
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have hx : j ∉ [r,l₁,l₂,w,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd hm ⊢
    grind
  have he := d.norm_top (j:=j)
  rw [if_neg hx] at he
  have hs : j ≠ s := fun h => hx (by simp [h])
  have ht : j ≠ t := fun h => hx (by simp [h])
  have h₁ := pair_nz (d.primes s (by simp)) hj.out hs.symm
  have h₂ := pair_nz (d.primes t (by simp)) hj.out ht.symm
  refine ⟨h2,he,?_,?_⟩
  · have hb := (d.signs (j:=j) (by
      simp only [List.mem_cons,List.not_mem_nil] at hm ⊢
      grind)).nB
    have hc := Ball.weighted (p:=j) [u,n] (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
      grind) (fun i hi => d.primes i (by
        simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
        grind))
    simp only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,norm_mul,if_pos hm] at hc
    have h1 : ‖(s:ℚ_[j])‖ = 1 := by simpa only [Int.cast_natCast] using Ball.int_norm h₁
    have h2' : ‖(t:ℚ_[j])‖ = 1 := by simpa only [Int.cast_natCast] using Ball.int_norm h₂
    rw [d.gap_norm hp h2, Ball.int_norm hb, h1,h2',one_pow,one_mul,mul_one,mul_one,hc]
  · have h0 : J(xTop l₁ l₂ r s t w | j) ≠ 0 := by
      simp only [xTop,Nat.cast_mul,jacobiSym.mul_left]
      exact mul_ne_zero (mul_ne_zero (d.keyNonzero hj.out
        (fun h => hx (List.mem_append_left [s,t] h))) h₁) h₂
    have hv : (j:ℤ) ∣ 16*(xTop l₁ l₂ r s t w:ℤ)-(b*s*t)^2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h|h
      · rw [h]; exact (d.close_pair hp).1
      · rw [h]; exact (d.close_pair hp).2
    have h := scaled (y:=1) 16 (b*s*t) (sixteen (hj.out.eq_two_or_odd'.resolve_left h2))
      h0 (by simpa only [mul_one] using hv)
    simpa using h

theorem norm_dyadic :
    ‖(xTop l₁ l₂ r s t w:ℚ_[2])-xLow s t q‖ ≤ 1/256 := by
  have hv := (Padic.norm_int_le_pow_iff_dvd (p:=2)
    ((xTop l₁ l₂ r s t w:ℤ)-xLow s t q) 8).mpr (d.gap_two hp)
  push_cast at hv
  exact hv.trans (by norm_num)

theorem at_close (hm : j ∈ [2,u,n]) :
    ClosePlace (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j]) := by
  rcases List.mem_cons.mp hm with h|h
  · subst j
    obtain ⟨hs,ht⟩ := Ball.dyad_square d.topEight
    refine ⟨hs,?_⟩
    rw [Ball.two,ht]
    exact (d.norm_dyadic hp).trans_lt (by norm_num)
  · obtain ⟨h2,ht,hg,hs⟩ := d.norm_close hp h
    refine ⟨by simpa only [Int.cast_natCast] using Ball.int_sq h2 hs,?_⟩
    rw [Ball.odd h2,ht,hg,one_mul,one_mul]
    exact Padic.norm_p_lt_one

theorem natural_pattern (hsplit : ∀ k : ℕ, k.Prime → k ≠ 2 → (k:ℤ) ∣ mB a b →
    J((r:ℤ)*s|k) = -1) :
    LocalPattern (xTop l₁ l₂ r s t w) (xLow s t q) l₁ l₂ r s u n t w q := by
  constructor
  · intro j hj hm
    simpa only [Rat.cast_natCast] using d.at_close hp hm
  · intro j hj hm
    simpa only [Rat.cast_natCast] using d.at_old hp hsplit hm
  · intro j hj hm
    simpa only [Rat.cast_natCast] using d.at_simple hm
  · intro hq
    simpa only [Rat.cast_natCast] using d.at_other
  · intro j hj hm
    simpa only [Rat.cast_natCast] using d.at_pole hp hm

#print axioms norm_close
#print axioms norm_dyadic
#print axioms natural_pattern
end DotsLift.CrossPrime.MovingData