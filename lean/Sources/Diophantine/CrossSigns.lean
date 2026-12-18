import DotsCrossPoles

/-! The actual unit characters for the specified pair, with its denominators
and even powers removed. Neither a square root of K nor a square d₁ is assumed. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 390000

def wordX (r s : ℕ) : ℤ := (r:ℤ)*s
def wordY (r s u n : ℕ) : ℤ := wordX r s * (-2*(u:ℤ)*n)

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem word_first {j : ℕ} (h : j ∈ [u,n,t]) : J(wordX r s | j) = 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · rw [h, ← jacobiSym.one_left u]
    apply scaled 1 s (jacobiSym.one_left _) (by
      rw [wordX,jacobiSym.mul_left]
      exact mul_ne_zero (d.apart 2 4 (by decide)) (d.apart 3 4 (by decide)))
    refine ⟨-(2:ℤ)^e*s,?_⟩
    unfold wordX
    linear_combination -(s:ℤ)*d.ueq
  · rw [h, ← jacobiSym.one_left n]
    apply scaled (a^2) (b*s)
    · rw [jacobiSym.pow_left]; exact jsq (d.signs (j:=n) (by simp)).na
    · rw [wordX,jacobiSym.mul_left]
      exact mul_ne_zero (d.apart 2 5 (by decide)) (d.apart 3 5 (by decide))
    · exact ⟨-(s:ℤ),by rw [← d.neq,mN,wordX]; ring⟩
  · rw [h]; exact d.htRS

theorem st_at_r : J((s:ℤ)*t | r) = -1 := by
  rw [← d.rJ]
  apply scaled (D^2) s
  · rw [jacobiSym.pow_left]; exact jsq (d.signs (j:=r) (by simp)).nD
  · rw [jacobiSym.mul_left]
    exact mul_ne_zero (d.apart 3 2 (by decide)) (d.apart 6 2 (by decide))
  · refine ⟨-(s:ℤ)*D*mI A D a b,?_⟩
    have h := d.teq
    unfold mT at h
    linear_combination -(D*s)*h

theorem rt_at_s : J((r:ℤ)*t | s) = -1 := by
  have hs := d.s8
  have hI : J((-1)*(mI A D a b*D) | s) = -1 := by
    rw [jacobiSym.mul_left,neg1 (by omega : s%4 = 1),one_mul,d.sI]
  rw [← hI]
  apply scaled (D^2) r
  · rw [jacobiSym.pow_left]; exact jsq (d.signs (j:=s) (by simp)).nD
  · rw [jacobiSym.mul_left]
    exact mul_ne_zero (d.apart 2 3 (by decide)) (d.apart 6 3 (by decide))
  · refine ⟨(r:ℤ)*D*mJ A D a b,?_⟩
    have h := d.teq
    unfold mT at h
    linear_combination -(D*r)*h

theorem at_s_pair : J((r:ℤ)*t*q | s) = 1 ∧ J(2*((r:ℤ)*t) | s) = 1 := by
  have hs := d.s8
  have hq : J(q | s) = -1 := by
    have he := d.oppositeS
    rwa [jacobiSym.mul_left,d.keyAtS,one_mul] at he
  rw [jacobiSym.mul_left,jacobiSym.mul_left 2,d.rt_at_s,hq,two5 hs]
  norm_num

include hp

theorem at_r_pair : J(2*(u:ℤ)*n*xLow s t q | r) = 1 := by
  have hr := d.r8
  have hq := d.q8
  have hqr : J(q | r) = 1 := by
    rw [← one_flip (show r%4=1 by omega) (Nat.odd_iff.mpr (show q%2=1 by omega))]
    exact d.rq hp
  have he : J(xLow s t q | r) = -1 := by
    rw [xLow,Nat.cast_mul,Nat.cast_mul,mul_assoc,jacobiSym.mul_left,hqr,one_mul,d.st_at_r]
  have hu : J(s | r)^2 = 1 := jsq (d.apart 3 2 (by decide))
  rw [jacobiSym.mul_left,he,jacobiSym.mul_left,jacobiSym.mul_left,two5 hr,
      d.r_un.1,d.r_un.2]
  linear_combination hu

theorem at_k_pair {j : ℕ} (hm : j ∈ [l₁,l₂,w]) :
    J(-2*(u:ℤ)*n | j) = 1 := by
  have h1 := d.l₁8
  have h2 := d.l₂8
  have h3 := d.w8
  have h : J(-2 | j) = -1 := by
    rw [show (-2:ℤ) = (-1)*2 by decide,jacobiSym.mul_left]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with he|he|he
    · rw [he,neg1 (by omega : l₁%4=1),two5 h1,one_mul]
    · rw [he,neg1 (by omega : l₂%4=1),two5 h2,one_mul]
    · rw [he,neg3 (by omega : w%4=3),two17 (Or.inr h3),mul_one]
  rw [jacobiSym.mul_left,jacobiSym.mul_left,h]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with he|he|he
  · rw [he,d.lu₁,d.ln₁ hp]; norm_num
  · rw [he,d.lu₂,d.ln₂ hp]; norm_num
  · rw [he,d.n_at_w hp]
    linear_combination jsq (show J(u | w) ≠ 0 from d.apart 4 7 (by decide))

theorem word_second {j : ℕ} (hm : j ∈ [q,t]) :
    J(wordY r s u n | j) = 1 := by
  have he : J(-2*(r:ℤ)*s*((s:ℤ)-r)*n | j) = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h|h
    · rw [h]; exact d.hq hp
    · rw [h]; exact d.htSecond hp
  have ho : Odd j := by
    have hq := d.q8
    have ht := d.t8
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    exact Nat.odd_iff.mpr (by omega)
  simp only [jacobiSym.mul_left,d.stamp ho] at he
  simp only [wordY,wordX,jacobiSym.mul_left]
  convert he using 1
  ring

#print axioms word_first
#print axioms word_second
#print axioms at_s_pair
#print axioms at_r_pair
#print axioms at_k_pair
end MovingData
end DotsLift.CrossPrime