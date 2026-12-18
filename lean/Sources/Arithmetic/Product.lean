import AstraSymbol

/-!
# The product formula as an identity of eventually constant finite sums

Odd primes are summed below an arbitrary sufficiently large integer.
The two remaining terms are the dyadic symbol and the real sign.
-/
noncomputable section
namespace AstraHilbert
open Finset

def atOdd (p : ℕ) (a b : ℚ) : ZMod 2 :=
  if h : p.Prime ∧ p≠2 then
    let _ : Fact p.Prime := ⟨h.1⟩
    H (a:ℚ_[p]) (b:ℚ_[p])
  else 0

def realBit (a b : ℚ) : ZMod 2 := if a<0 ∧ b<0 then 1 else 0

def Law (a b : ℚ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N≤n →
    ∑ p ∈ range n, atOdd p a b = H (a:ℚ_[2]) (b:ℚ_[2]) + realBit a b

variable {a b c : ℚ} {p : ℕ}

theorem atOdd_prime [hp : Fact p.Prime] (h : p≠2) (a b : ℚ) :
    atOdd p a b=H (a:ℚ_[p]) (b:ℚ_[p]) := by
  simp [atOdd,h,hp.out]

theorem atOdd_else (h : ¬(p.Prime ∧ p≠2)) (a b : ℚ) : atOdd p a b=0 := by
  unfold atOdd
  split
  · contradiction
  rfl

theorem atOdd_symm (p : ℕ) (a b : ℚ) : atOdd p a b=atOdd p b a := by
  by_cases h : p.Prime ∧ p≠2
  · have hp : Fact p.Prime := ⟨h.1⟩
    rw [atOdd_prime h.2,atOdd_prime h.2,symm]
  rw [atOdd_else h,atOdd_else h]

theorem atOdd_mul (p : ℕ) (ha : a≠0) (hb : b≠0) (c : ℚ) :
    atOdd p (a*b) c=atOdd p a c+atOdd p b c := by
  by_cases h : p.Prime ∧ p≠2
  · have hp : Fact p.Prime := ⟨h.1⟩
    rw [atOdd_prime h.2,atOdd_prime h.2,atOdd_prime h.2,Rat.cast_mul,
      mul_left (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)]
  rw [atOdd_else h,atOdd_else h,atOdd_else h,zero_add]

theorem atOdd_inv (p : ℕ) (ha : a≠0) (b : ℚ) : atOdd p a⁻¹ b=atOdd p a b := by
  by_cases h : p.Prime ∧ p≠2
  · have hp : Fact p.Prime := ⟨h.1⟩
    rw [atOdd_prime h.2,atOdd_prime h.2,Rat.cast_inv,inv_left (Rat.cast_ne_zero.mpr ha)]
  rw [atOdd_else h,atOdd_else h]

theorem real_mul (ha : a≠0) (hb : b≠0) (c : ℚ) :
    realBit (a*b) c=realBit a c+realBit b c := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k <;>
    by_cases hc : c<0 <;> simp [realBit,h,k,hc,mul_neg_iff,not_lt.mpr (le_of_lt h),
      not_lt.mpr (le_of_lt k)]
  decide

theorem Law.swap (h : Law a b) : Law b a := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn => ?_⟩
  have he : ∑ p ∈ range n, atOdd p b a = ∑ p ∈ range n, atOdd p a b :=
    sum_congr rfl (fun p _ => atOdd_symm p b a)
  rw [he,hN n hn,AstraHilbert.symm]
  simp [realBit,and_comm]

theorem Law.mul (ha : a≠0) (hb : b≠0) (h : Law a c) (g : Law b c) :
    Law (a*b) c := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨max N M,fun n hn => ?_⟩
  simp_rw [fun p => atOdd_mul p ha hb c]
  rw [sum_add_distrib,hN n (le_trans (le_max_left _ _) hn),
    hM n (le_trans (le_max_right _ _) hn),Rat.cast_mul,
    mul_left (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb),real_mul ha hb]
  ring

theorem Law.inv (ha : a≠0) (h : Law a b) : Law a⁻¹ b := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn => ?_⟩
  simp_rw [fun p => atOdd_inv p ha b]
  rw [hN n hn,Rat.cast_inv,inv_left (Rat.cast_ne_zero.mpr ha)]
  simp [realBit]

theorem Law.diagonal (h : Law a (-1)) : Law a a := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn => ?_⟩
  have he (p : ℕ) : atOdd p a a=atOdd p a (-1) := by
    by_cases hp : p.Prime ∧ p≠2
    · have hpp : Fact p.Prime := ⟨hp.1⟩
      rw [atOdd_prime hp.2,atOdd_prime hp.2,Rat.cast_neg,Rat.cast_one,self]
    rw [atOdd_else hp,atOdd_else hp]
  simp_rw [he]
  rw [hN n hn,Rat.cast_neg,Rat.cast_one,self]
  simp [realBit]

theorem one_law (b : ℚ) : Law 1 b := by
  have h (p : ℕ) : atOdd p 1 b=0 := by
    by_cases hp : p.Prime ∧ p≠2
    · have hpp : Fact p.Prime := ⟨hp.1⟩
      rw [atOdd_prime hp.2,Rat.cast_one,square_left one_ne_zero IsSquare.one]
    exact atOdd_else hp _ _
  exact ⟨0,fun n _ => by simp [h,realBit,square_left one_ne_zero IsSquare.one]⟩

theorem nat_law (h : ∀ q : ℕ, q.Prime → Law q b) (n : ℕ) (hn : n≠0) : Law n b := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => simpa using one_law b
  | prime p hp => exact h p hp
  | mul i j hi hj =>
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    rw [Nat.cast_mul]
    exact Law.mul (Nat.cast_ne_zero.mpr h₁) (Nat.cast_ne_zero.mpr h₂) (hi h₁) (hj h₂)

theorem int_law (h0 : Law (-1) b) (h : ∀ q : ℕ, q.Prime → Law q b)
    (z : ℤ) (hz : z≠0) : Law z b := by
  have hn : z.natAbs≠0 := Int.natAbs_ne_zero.mpr hz
  have ht := nat_law h _ hn
  have he : (z.natAbs:ℚ)=(|z|:ℤ) := by rw [←Int.cast_natCast,Int.natCast_natAbs]
  rcases lt_or_gt_of_ne hz with hneg|hpos
  · rw [abs_of_neg hneg,Int.cast_neg] at he
    have hc := Law.mul (neg_ne_zero.mpr one_ne_zero) (Nat.cast_ne_zero.mpr hn) h0 ht
    rwa [he,neg_one_mul,neg_neg] at hc
  rw [abs_of_pos hpos] at he
  rwa [he] at ht

theorem rational_law (h0 : Law (-1) b) (h : ∀ q : ℕ, q.Prime → Law q b)
    (a : ℚ) (ha : a≠0) : Law a b := by
  have hn := Rat.num_ne_zero.mpr ha
  have hd := a.den_ne_zero
  have hd' : (a.den:ℚ)≠0 := Nat.cast_ne_zero.mpr hd
  have h₁ := int_law h0 h _ hn
  have h₂ := (nat_law h _ hd).inv hd'
  have hc := Law.mul (Int.cast_ne_zero.mpr hn) (inv_ne_zero hd') h₁ h₂
  rwa [←div_eq_mul_inv,Rat.num_div_den] at hc

end AstraHilbert
#print axioms AstraHilbert.Law.mul
#print axioms AstraHilbert.rational_law
