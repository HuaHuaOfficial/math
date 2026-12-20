import ReciprocalSums.SimultaneousPrimes.CrossPoles
import ReciprocalSums.SimultaneousPrimes.CrossWeights
import ReciprocalSums.SimultaneousPrimes.CrossLocal

/-! The valuations and the two nonsplit poles of the actual integral model. -/
namespace ReciprocalSums.CrossPrime.MovingData
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
variable {j : ℕ} [hj : Fact j.Prime]
include d

theorem norm_top :
    ‖(xTop l₁ l₂ r s t w:ℚ_[j])‖ =
      if j ∈ [r,l₁,l₂,w,s,t] then ‖(j:ℚ_[j])‖ else 1 := by
  have hd := d.distinct
  have dn : ([r,l₁,l₂,w,s,t] : List ℕ).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have he : xTop l₁ l₂ r s t w = [r,l₁,l₂,w,s,t].prod := by
    simp only [xTop,xKey,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  rw [he]
  apply Ball.weighted _ dn
  intro i hi
  apply d.primes
  simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
  grind

theorem norm_low :
    ‖(xLow s t q:ℚ_[j])‖ =
      if j ∈ [q,s,t] then ‖(j:ℚ_[j])‖ else 1 := by
  have hd := d.distinct
  have dn : ([q,s,t] : List ℕ).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  have he : xLow s t q = [q,s,t].prod := by
    simp only [xLow,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  rw [he]
  apply Ball.weighted _ dn
  intro i hi
  apply d.primes
  simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
  grind

theorem at_simple (hm : j ∈ [r,l₁,l₂,w]) :
    SimplePlace (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j]) := by
  have hd := d.distinct
  have ht := d.norm_top (j:=j)
  have hl := d.norm_low (j:=j)
  rw [ite_eq_left (show j ∈ [r,l₁,l₂,w,s,t] from List.mem_append_left [s,t] hm)] at ht
  have hn : j ∉ [q,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd hm ⊢
    grind
  rw [ite_eq_right hn] at hl
  exact ⟨Ball.val1 ht,Ball.val0 hl,by rw [ht,hl]; exact Padic.norm_p_lt_one⟩

theorem at_other [Fact q.Prime] :
    SimplePlace (xLow s t q:ℚ_[q]) (xTop l₁ l₂ r s t w:ℚ_[q]) := by
  have hd := d.distinct
  have ht := d.norm_top (j:=q)
  have hl := d.norm_low (j:=q)
  rw [ite_eq_left (by simp : q ∈ [q,s,t])] at hl
  have hn : q ∉ [r,l₁,l₂,w,s,t] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd ⊢
    grind
  rw [ite_eq_right hn] at ht
  exact ⟨Ball.val1 hl,Ball.val0 ht,by rw [ht,hl]; exact Padic.norm_p_lt_one⟩

include hp

theorem at_pole (hm : j ∈ [s,t]) :
    PolePlace (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j]) := by
  have ht := d.norm_top (j:=j)
  have hl := d.norm_low (j:=j)
  rw [ite_eq_left (show j ∈ [r,l₁,l₂,w,s,t] from List.mem_append_right [r,l₁,l₂,w] hm)] at ht
  rw [ite_eq_left (List.mem_cons_of_mem q hm)] at hl
  refine ⟨Ball.val1 ht,ht.trans hl.symm,?_⟩
  have hn : J((xKey l₁ l₂ r w:ℤ)*q | j) = -1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h
    · rw [h]; exact d.oppositeS
    · rw [h]; exact d.oppositeT hp
  have hs : (s:ℚ_[j]) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  have ht' : (t:ℚ_[j]) ≠ 0 := by exact_mod_cast (d.primes t (by simp)).ne_zero
  intro h
  apply Ball.int_nsq hn
  have hv : (xTop l₁ l₂ r s t w:ℚ_[j]) * (xLow s t q:ℚ_[j]) =
      (((xKey l₁ l₂ r w:ℤ)*q : ℤ):ℚ_[j]) * ((s:ℚ_[j])*t)^2 := by
    unfold xTop xLow
    push_cast
    ring
  rw [hv] at h
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 (mul_ne_zero hs ht'))]
    using h.div (IsSquare.sq ((s:ℚ_[j])*t))

theorem gap_norm (h2 : j ≠ 2) :
    ‖(xTop l₁ l₂ r s t w:ℚ_[j])-xLow s t q‖ =
      ‖(mB a b:ℚ_[j])‖^2 * ‖(u:ℚ_[j])‖ * ‖(n:ℚ_[j])‖ * ‖(s:ℚ_[j])‖ * ‖(t:ℚ_[j])‖ := by
  have h1 : ‖(2:ℚ_[j])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=j) (n:=2)).mpr
      ((Nat.coprime_primes hj.out Nat.prime_two).mpr h2)
  have h16 : ‖(16:ℚ_[j])‖ = 1 := by
    rw [show (16:ℚ_[j]) = 2^4 by norm_num,norm_pow,h1,one_pow]
  have he := congrArg (fun v : ℤ => ‖(v:ℚ_[j])‖) (d.gap_eq hp)
  push_cast at he
  simpa only [norm_mul,norm_pow,h16,h1,one_pow,one_mul,mul_one] using he

theorem at_old (hsplit : ∀ k : ℕ, k.Prime → k ≠ 2 → (k:ℤ) ∣ mB a b →
    J((r:ℤ)*s|k) = -1) (hout : j ∉ [2,l₁,l₂,r,s,u,n,t,w,q]) :
    OrdinaryPlace (xTop l₁ l₂ r s t w:ℚ_[j]) (xLow s t q:ℚ_[j]) := by
  have h2 : j ≠ 2 := fun h => hout (by simp [h])
  have hn : j ∉ [r,l₁,l₂,w,s,t] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  have hm : j ∉ [q,s,t] := by
    simp only [List.mem_cons,List.not_mem_nil] at hout ⊢
    grind
  have ht := d.norm_top (j:=j)
  have hl := d.norm_low (j:=j)
  rw [ite_eq_right hn] at ht
  rw [ite_eq_right hm] at hl
  refine ⟨Ball.val0 ht,ht.trans hl.symm,?_⟩
  by_cases hB : (j:ℤ) ∣ mB a b
  · right
    have hns := d.oldTopSign hp hj.out h2 hn hB (hsplit j hj.out h2 hB)
    simpa using Ball.int_nsq hns
  left
  have hu : ∀ k ∈ [l₁,l₂,r,s,u,n,t,w,q], ‖(k:ℚ_[j])‖ = 1 := by
    intro k hk
    apply Padic.norm_natCast_eq_one_iff.mpr
    apply (Nat.coprime_primes hj.out (d.primes k hk)).mpr
    exact fun h => hout (List.mem_cons_of_mem _ (h.symm ▸ hk))
  rw [ht,d.gap_norm hp h2,Ball.int_norm (Symbol.prime_nz hj.out hB),
      hu u (by simp),hu n (by simp),hu s (by simp),hu t (by simp)]
  simp

end ReciprocalSums.CrossPrime.MovingData
