import DotsCrossRoot

/-! Clearing the roots by the same square (a*s*t/4)^2 leaves products
of distinct sample primes. This does not require K to be integral. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 610000

def xKey (l₁ l₂ r w : ℕ) : ℕ := r * (l₁*l₂*w)
def xTop (l₁ l₂ r s t w : ℕ) : ℕ := xKey l₁ l₂ r w * s * t
def xLow (s t q : ℕ) : ℕ := q * s * t

namespace MovingData
open DotsLift.CrossX
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem topEight : xTop l₁ l₂ r s t w % 8 = 1 := by
  have hr : r ≡ 5 [MOD 8] := d.r8
  have hs : s ≡ 5 [MOD 8] := d.s8
  have ht : t ≡ 7 [MOD 8] := d.t8
  have hw : w ≡ 7 [MOD 8] := d.w8
  have hl : l₁ ≡ 5 [MOD 8] := d.l₁8
  have hm : l₂ ≡ 5 [MOD 8] := d.l₂8
  have h := ((hr.mul ((hl.mul hm).mul hw)).mul hs).mul ht
  exact h.trans (by decide : 5*(5*5*7)*5*7 ≡ 1 [MOD 8])

theorem keyNonzero {j : ℕ} (hj : j.Prime) (h : j ∉ [r,l₁,l₂,w]) :
    J(xKey l₁ l₂ r w | j) ≠ 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp only [xKey,Nat.cast_mul,jacobiSym.mul_left]
  exact mul_ne_zero (pair_nz (d.primes r (by simp)) hj (Ne.symm h.1))
    (mul_ne_zero (mul_ne_zero (pair_nz (d.primes l₁ (by simp)) hj (Ne.symm h.2.1))
      (pair_nz (d.primes l₂ (by simp)) hj (Ne.symm h.2.2.1)))
      (pair_nz (d.primes w (by simp)) hj (Ne.symm h.2.2.2)))

include hp

theorem natural_roots :
    ∃ v : ℚ, v ≠ 0 ∧
      v^2 * alpha ((A:ℚ)/D) a b r s = (xTop l₁ l₂ r s t w:ℚ) ∧
      v^2 * beta ((A:ℚ)/D) a b r s = (xLow s t q:ℚ) := by
  have hv := values hp.Dpos d
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast hp.apos.ne'
  have hs : (s:ℚ) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  have ht : (t:ℚ) ≠ 0 := by exact_mod_cast (d.primes t (by simp)).ne_zero
  refine ⟨(a:ℚ)*s*t/4,by positivity,?_,?_⟩
  · unfold alpha xTop xKey
    rw [hv.Pval,hv.Tval]
    push_cast
    field_simp; ring
  · unfold beta xLow
    rw [hv.Qval,hv.Tval]
    push_cast
    field_simp; ring

theorem gap_eq :
    16*((xTop l₁ l₂ r s t w:ℤ)-xLow s t q) =
      mB a b^2 * (2:ℤ)^e * u * n * s * t := by
  unfold xTop xLow xKey
  push_cast
  have he := d.q_raw hp
  rw [d.ueq] at he
  linear_combination -((s:ℤ)*t) * he

theorem gap_two :
    (256:ℤ) ∣ (xTop l₁ l₂ r s t w:ℤ)-xLow s t q := by
  refine ⟨mB a b^2 * (2:ℤ)^(e-12) * u * n * s * t,?_⟩
  apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by decide)
  rw [d.gap_eq hp,show (2:ℤ)^e = 2^(e-12)*2^12 by
    rw [← pow_add,Nat.sub_add_cancel d.elarge]]
  ring

theorem close_eq :
    16*(xTop l₁ l₂ r s t w:ℤ) - (b*s*t)^2 =
      -(n:ℤ)*s*t*((t:ℤ)+mB a b*mC a b*r) := by
  unfold xTop xKey
  push_cast
  have he := d.w_raw hp
  rw [← d.neq,mN] at he ⊢
  linear_combination ((r:ℤ)*s*t)*he

theorem close_pair :
    (u:ℤ) ∣ 16*(xTop l₁ l₂ r s t w:ℤ)-(b*s*t)^2 ∧
    (n:ℤ) ∣ 16*(xTop l₁ l₂ r s t w:ℤ)-(b*s*t)^2 := by
  obtain ⟨v,hv⟩ := d.t_add hp
  have he : (t:ℤ)+mB a b*mC a b*r =
      u*(A*D*mB a b*v^2-mC a b*b^2*2^e) := by
    rw [← d.neq,mN] at hv
    unfold mB at hv ⊢
    linear_combination hv - (mC a b*b^2)*d.ueq
  rw [d.close_eq hp,he]
  exact ⟨⟨-(n:ℤ)*s*t*(A*D*mB a b*v^2-mC a b*b^2*2^e),by ring⟩,
    ⟨-(s:ℤ)*t*(u*(A*D*mB a b*v^2-mC a b*b^2*2^e)),by ring⟩⟩

theorem oldTopSign {j : ℕ} (hj : j.Prime) (h2 : j ≠ 2)
    (hout : j ∉ [r,l₁,l₂,w,s,t]) (hB : (j:ℤ) ∣ mB a b)
    (hns : J((r:ℤ)*s | j) = -1) :
    J(xTop l₁ l₂ r s t w | j) = -1 := by
  have ho := hj.eq_two_or_odd'.resolve_left h2
  have h1 : j ∉ [r,l₁,l₂,w] := by
    intro hv
    exact hout (List.mem_append_left [s,t] hv)
  have hs : j ≠ s := fun e => hout (by simp [e])
  have ht : j ≠ t := fun e => hout (by simp [e])
  have hx : J(xTop l₁ l₂ r s t w | j) ≠ 0 := by
    simp only [xTop,Nat.cast_mul,jacobiSym.mul_left]
    exact mul_ne_zero (mul_ne_zero (d.keyNonzero hj h1)
      (pair_nz (d.primes s (by simp)) hj hs.symm)) (pair_nz (d.primes t (by simp)) hj ht.symm)
  rw [← hns]
  apply scaled 16 (a*t) (sixteen ho) hx
  refine dvd_trans hB ⟨-(r:ℤ)*s*t*mC a b*n,?_⟩
  unfold xTop xKey
  push_cast
  linear_combination ((r:ℤ)*s*t)*(d.w_raw hp)

#print axioms natural_roots
#print axioms gap_eq
#print axioms close_pair
#print axioms oldTopSign
end MovingData
end DotsLift.CrossPrime
