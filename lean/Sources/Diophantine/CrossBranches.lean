import DotsCrossWords

/-! The actual pair at each ramified place, including the second pole. -/
namespace DotsLift.CrossPrime.MovingData
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
variable {j : ℕ} [hj : Fact j.Prime]
include d hp

theorem natural_order : 0 < xLow s t q ∧ xLow s t q < xTop l₁ l₂ r s t w := by
  obtain ⟨h₁,h₂,_⟩ := d.real_order hp
  obtain ⟨v,hv,ha,hb⟩ := d.natural_roots hp
  have h0 := sq_pos_of_ne_zero hv
  have h3 := mul_pos h0 h₁
  have h4 := mul_lt_mul_of_pos_left h₂ h0
  rw [hb] at h3
  rw [ha,hb] at h4
  exact ⟨by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem words_k (hm : j ∈ [l₁,l₂,w]) :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j])
      (wordX r s:ℚ_[j]) (wordY r s u n:ℚ_[j]) := by
  have hd := d.distinct
  have h2 : j ≠ 2 := by
    have h₁ := d.l₁8
    have h₂ := d.l₂8
    have hw := d.w8
    intro h
    rcases List.mem_cons.mp hm with hm|hm
    · have he : l₁ = 2 := hm.symm.trans h
      rw [he] at h₁
      norm_num at h₁
    rcases List.mem_cons.mp hm with hm|hm
    · have he : l₂ = 2 := hm.symm.trans h
      rw [he] at h₂
      norm_num at h₂
    have he : w = 2 := (List.mem_singleton.mp hm).symm.trans h
    rw [he] at hw
    norm_num at hw
  have hn : j ∉ [q,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd hm ⊢
    grind
  have ho : j ∉ [r,s] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd hm ⊢
    grind
  have hs := d.norm_low (j:=j)
  have hx := d.weightX (j:=j)
  rw [ite_eq_right hn] at hs
  rw [ite_eq_right ho] at hx
  have hlt := (d.at_simple (List.mem_cons_of_mem r hm)).smaller.trans_eq hs
  have hsq := Ball.int_sq h2 (d.at_k_pair hp hm)
  have hu := (d.primes u (by simp)).pos
  have hN := (d.primes n (by simp)).pos
  have hg : ((-2*(u:ℤ)*n:ℤ):ℚ_[j]) ≠ 0 := by
    exact_mod_cast (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (show (-2:ℤ) < 0 by norm_num) (show 0 < (u:ℤ) by omega))
      (show 0 < (n:ℤ) by omega)).ne
  have hf := (Residue.stripe h2 hlt hs hx).scale one_ne_zero hg IsSquare.one hsq
  simpa only [wordY,Int.cast_mul,mul_one] using hf

theorem words_q [Fact q.Prime] :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[q]) (xLow s t q:ℚ_[q])
      (wordX r s:ℚ_[q]) (wordY r s u n:ℚ_[q]) := by
  have hd := d.distinct
  have h2 : q ≠ 2 := by have h := d.q8; omega
  have hn : q ∉ [r,l₁,l₂,w,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have ho : q ∉ [r,s] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have ht := d.norm_top (j:=q)
  have hx := d.weightX (j:=q)
  rw [ite_eq_right hn] at ht
  rw [ite_eq_right ho] at hx
  exact Residue.stripe_other h2 ht (d.at_other.smaller.trans_eq ht) hx
    (by exact_mod_cast d.words_pos.2.ne) (Ball.int_sq h2 (d.word_second hp (by simp)))

theorem words_t [Fact t.Prime] :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[t]) (xLow s t q:ℚ_[t])
      (wordX r s:ℚ_[t]) (wordY r s u n:ℚ_[t]) := by
  have h2 : t ≠ 2 := by have h := d.t8; omega
  exact Or.inl ⟨Ball.int_sq h2 (d.word_first (by simp)),
    Ball.int_sq h2 (d.word_second hp (by simp))⟩

theorem words_r [Fact r.Prime] :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[r]) (xLow s t q:ℚ_[r])
      (wordX r s:ℚ_[r]) (wordY r s u n:ℚ_[r]) := by
  have hd := d.distinct
  have h2 : r ≠ 2 := by have h := d.r8; omega
  have hn : r ∉ [q,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have hs := d.norm_low (j:=r)
  have ht := d.norm_top (j:=r)
  have hx := d.weightX (j:=r)
  rw [ite_eq_right hn] at hs
  rw [ite_eq_left (by simp : r ∈ [r,s])] at hx
  rw [ite_eq_left (by simp : r ∈ [r,l₁,l₂,w,s,t])] at ht
  have h0 := d.natural_order hp
  have hb : (xLow s t q:ℚ_[r]) ≠ 0 := by exact_mod_cast h0.1.ne'
  have ha : (xTop l₁ l₂ r s t w:ℚ_[r]) ≠ 0 := by exact_mod_cast (h0.1.trans h0.2).ne'
  refine Residue.at_ramified h2 (ht.trans_lt Padic.norm_p_lt_one) hs ha
    (hx.trans ht.symm) (by exact_mod_cast d.words_pos.2.ne) ?_
  have he := Ball.int_sq h2 (d.at_r_pair hp)
  convert he.mul (IsSquare.sq ((wordX r s:ℚ_[r])/xLow s t q)) using 1
  unfold wordY
  push_cast
  field_simp
  <;> ring

theorem words_s [Fact s.Prime] :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[s]) (xLow s t q:ℚ_[s])
      (wordX r s:ℚ_[s]) (wordY r s u n:ℚ_[s]) := by
  have h2 : s ≠ 2 := by have h := d.s8; omega
  have h0 := d.natural_order hp
  have hb : (xLow s t q:ℚ_[s]) ≠ 0 := by exact_mod_cast h0.1.ne'
  have ha : (xTop l₁ l₂ r s t w:ℚ_[s]) ≠ 0 := by exact_mod_cast (h0.1.trans h0.2).ne'
  have hab : (xTop l₁ l₂ r s t w:ℚ_[s]) ≠ xLow s t q := by exact_mod_cast h0.2.ne'
  have hx : (wordX r s:ℚ_[s]) ≠ 0 := by exact_mod_cast d.words_pos.1.ne'
  have hy : (wordY r s u n:ℚ_[s]) ≠ 0 := by exact_mod_cast d.words_pos.2.ne
  have ht : (t:ℚ_[s]) ≠ 0 := by exact_mod_cast (d.primes t (by simp)).ne_zero
  have hq : (q:ℚ_[s]) ≠ 0 := by exact_mod_cast (d.primes q (by simp)).ne_zero
  have hS : (s:ℚ_[s]) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  have hdu := neg_ne_zero.mpr (sub_ne_zero.mpr hab)
  refine (SplitChart.torsionB ha hb hab).retag hb hdu hx hy ?_ ?_
  · have h := Ball.int_sq h2 d.at_s_pair.1
    convert h.mul (IsSquare.sq (1/((q:ℚ_[s])*t))) using 1
    unfold wordX xLow
    push_cast
    field_simp
    <;> ring
  · have h := Ball.int_sq h2 d.at_s_pair.2
    obtain ⟨z,hz⟩ := d.eeven
    have hB : (mB a b:ℚ_[s]) ≠ 0 := by
      have hpos : 0 < mB a b := by
        unfold mB
        nlinarith [hp.apos,hp.alt,mul_pos (sub_pos.mpr hp.alt) (show 0 < b+a by
          linarith [hp.apos,hp.alt])]
      exact_mod_cast hpos.ne'
    have hg : 16*((xTop l₁ l₂ r s t w:ℚ_[s])-xLow s t q) =
        (mB a b:ℚ_[s])^2 * (2:ℚ_[s])^e * u * n * s * t := by
      exact_mod_cast d.gap_eq hp
    rw [hz,pow_add] at hg
    convert h.mul (IsSquare.sq (4/((mB a b:ℚ_[s])*2^z*t))) using 1
    have hz' : ((mB a b:ℚ_[s])*2^z*t)^2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hB (pow_ne_zero z (by norm_num))) ht)
    rw [div_pow,←mul_div_assoc,div_eq_div_iff hdu hz']
    unfold wordY wordX
    push_cast
    linear_combination 2*(r:ℚ_[s])*t * hg

theorem words_all (hsplit : ∀ k : ℕ, k.Prime → k ≠ 2 → (k:ℤ) ∣ mB a b →
    J((r:ℤ)*s|k) = -1) (j : ℕ) [Fact j.Prime] :
    SplitChart (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j])
      (wordX r s:ℚ_[j]) (wordY r s u n:ℚ_[j]) := by
  by_cases hout : j ∈ [2,l₁,l₂,r,s,u,n,t,w,q]
  · by_cases hc : j ∈ [2,u,n]
    · exact d.words_close hp hc
    by_cases hk : j ∈ [l₁,l₂,w]
    · exact d.words_k hp hk
    have h : j = r ∨ j = s ∨ j = t ∨ j = q := by
      simp only [List.mem_cons,List.not_mem_nil] at hout hc hk
      grind
    rcases h with he | he | he | he <;> subst j
    · exact d.words_r hp
    · exact d.words_s hp
    · exact d.words_t hp
    · exact d.words_q hp
  exact d.words_old hp hsplit hout

#print axioms natural_order
#print axioms words_all
end DotsLift.CrossPrime.MovingData
