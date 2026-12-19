import ReciprocalSums.SimultaneousPrimes.CrossSigns
import ReciprocalSums.SimultaneousPrimes.CrossPattern
import ReciprocalSums.SimultaneousPrimes.CrossMicro
import ReciprocalSums.SimultaneousPrimes.CrossGood

/-! Integral readings at the ordinary, nonsplit and near branches. -/
namespace ReciprocalSums.CrossPrime.MovingData
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
variable {j : ℕ} [hj : Fact j.Prime]
include d

theorem weightX : ‖(wordX r s:ℚ_[j])‖ = if j ∈ [r,s] then ‖(j:ℚ_[j])‖ else 1 := by
  have hd := d.distinct
  have dn : ([r,s] : List ℕ).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have h := Ball.weighted (p:=j) [r,s] dn (fun i hi => d.primes i (by
    simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
    grind))
  simpa only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,wordX,
    Int.cast_mul,Int.cast_natCast] using h

theorem words_pos : 0 < wordX r s ∧ wordY r s u n < 0 := by
  have hr := (d.primes r (by simp)).pos
  have hs := (d.primes s (by simp)).pos
  have hu := (d.primes u (by simp)).pos
  have hn := (d.primes n (by simp)).pos
  have hx : 0 < wordX r s := by unfold wordX; positivity
  exact ⟨hx,mul_neg_of_pos_of_neg hx (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hu)) (by exact_mod_cast hn))⟩

include hp

theorem weightY : ‖(wordY r s u n:ℚ_[j])‖ =
    if j ∈ [2,r,s,u,n] then ‖(j:ℚ_[j])‖ else 1 := by
  have hd := d.distinct
  have hr := d.r8
  have hs := d.s8
  have hu := Nat.odd_iff.mp (d.uOdd hp)
  have hn := d.n8
  have dn : ([2,r,s,u,n] : List ℕ).Nodup := by
    have h2 : 2 ∉ [r,s,u,n] := by
      intro hm
      rcases List.mem_cons.mp hm with h|hm
      · rw [← h] at hr; norm_num at hr
      rcases List.mem_cons.mp hm with h|hm
      · rw [← h] at hs; norm_num at hs
      rcases List.mem_cons.mp hm with h|hm
      · rw [← h] at hu; norm_num at hu
      have h := List.mem_singleton.mp hm
      rw [← h] at hn; norm_num at hn
    refine List.nodup_cons.mpr ⟨h2,?_⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have h := Ball.weighted (p:=j) [2,r,s,u,n] dn (by
    intro i hi
    rcases List.mem_cons.mp hi with he|he
    · rw [he]; exact Nat.prime_two
    · apply d.primes
      simp only [List.mem_cons,List.not_mem_nil] at he ⊢
      grind)
  have he : wordY r s u n = -(([2,r,s,u,n].prod:ℕ):ℤ) := by
    simp only [wordY,wordX,List.prod_cons,List.prod_nil]
    push_cast
    ring
  rw [he,Int.cast_neg,Int.cast_natCast,norm_neg]
  exact h

theorem words_close (hm : j ∈ [2,u,n]) :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j])
      (wordX r s:ℚ_[j]) (wordY r s u n:ℚ_[j]) := by
  have h₁ : (wordX r s:ℚ_[j]) ≠ 0 := by exact_mod_cast d.words_pos.1.ne'
  have h₂ : (wordY r s u n:ℚ_[j]) ≠ 0 := by exact_mod_cast d.words_pos.2.ne
  have hy := d.weightY hp (j:=j)
  have hys : j ∈ [2,r,s,u,n] := by
    simp only [List.mem_cons,List.not_mem_nil] at hm ⊢
    grind
  rw [ite_eq_left hys] at hy
  have hv : ‖(wordY r s u n:ℚ_[j])‖ < 1 := hy.trans_lt Padic.norm_p_lt_one
  have hc := d.at_close hp hm
  refine Residue.micro h₁ h₂ ?_ hc.square ?_ hv ?_
  · rcases List.mem_cons.mp hm with he|he
    · subst j
      have hr : r ≡ 5 [MOD 8] := d.r8
      have hs : s ≡ 5 [MOD 8] := d.s8
      have ht : (r*s)%8 = 1 := (hr.mul hs).trans (by decide : 5*5 ≡ 1 [MOD 8])
      simpa only [wordX,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
        using (Ball.dyad_square ht).1
    · obtain ⟨h2,_⟩ := d.norm_close hp he
      apply Ball.int_sq h2
      apply d.word_first
      exact List.mem_append_left [t] he
  · rcases List.mem_cons.mp hm with he|he
    · subst j
      exact (Ball.dyad_square d.topEight).2
    · exact (d.norm_close hp he).2.1
  · rw [hy]
    rcases List.mem_cons.mp hm with he|he
    · subst j
      apply (d.norm_dyadic hp).trans
      have h : ‖(2:ℚ_[2])‖ = (1/2:ℝ) := by simpa using Padic.norm_p (p:=2)
      norm_num [h]
    · obtain ⟨h2,_,hg,_⟩ := d.norm_close hp he
      have hu : ‖(2:ℚ_[j])‖ = 1 := by
        simpa using (Padic.norm_natCast_eq_one_iff (p:=j) (n:=2)).mpr
          ((Nat.coprime_primes hj.out Nat.prime_two).mpr h2)
      rw [hg,hu,one_pow,mul_one]

theorem words_old (hsplit : ∀ k : ℕ, k.Prime → k ≠ 2 → (k:ℤ) ∣ mB a b →
    J((r:ℤ)*s|k) = -1) (hout : j ∉ [2,l₁,l₂,r,s,u,n,t,w,q]) :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j])
      (wordX r s:ℚ_[j]) (wordY r s u n:ℚ_[j]) := by
  have h2 : j ≠ 2 := fun h => hout (by simp [h])
  have huv : ∀ k ∈ [l₁,l₂,r,s,u,n,t,w,q], ‖(k:ℚ_[j])‖ = 1 := by
    intro k hk
    apply Padic.norm_natCast_eq_one_iff.mpr
    apply (Nat.coprime_primes hj.out (d.primes k hk)).mpr
    exact fun h => hout (List.mem_cons_of_mem _ (h.symm ▸ hk))
  have ht := d.norm_top (j:=j)
  have hl := d.norm_low (j:=j)
  have hx := d.weightX (j:=j)
  have hy := d.weightY hp (j:=j)
  have hn : j ∉ [r,l₁,l₂,w,s,t] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  rw [ite_eq_right hn] at ht
  have hn1 : j ∉ [q,s,t] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  have hn2 : j ∉ [r,s] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  have hn3 : j ∉ [2,r,s,u,n] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  rw [ite_eq_right hn1] at hl
  rw [ite_eq_right hn2] at hx
  rw [ite_eq_right hn3] at hy
  have hg := d.gap_norm hp h2
  rw [huv u (by simp),huv n (by simp),huv s (by simp),huv t (by simp),
    mul_one,mul_one,mul_one,mul_one] at hg
  by_cases hB : (j:ℤ) ∣ mB a b
  · have hβ : (mB a b:ℚ_[j]) ≠ 0 := by
      have h : 0 < mB a b := by
        unfold mB
        nlinarith [hp.apos,hp.alt,mul_pos (sub_pos.mpr hp.alt) (show 0 < b+a by
          linarith [hp.apos,hp.alt])]
      exact_mod_cast h.ne'
    have hn' := Ball.int_nsq (d.oldTopSign hp hj.out h2 hn hB (hsplit j hj.out h2 hB))
    rw [Int.cast_natCast] at hn'
    apply Residue.nonsplit h2 ht hl _ hn' hx hy hβ hg
    rw [hg]
    exact pow_lt_one₀ (norm_nonneg _) (Ball.int_dvd hB) (by decide)
  · rw [Ball.int_norm (Symbol.prime_nz hj.out hB),one_pow] at hg
    exact Residue.good h2 ht hl hg hx hy

end ReciprocalSums.CrossPrime.MovingData
