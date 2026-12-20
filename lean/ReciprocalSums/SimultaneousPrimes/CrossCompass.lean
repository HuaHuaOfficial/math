import ReciprocalSums.SimultaneousPrimes.CrossFaces
import ReciprocalSums.SimultaneousPrimes.CrossWeights
import Mathlib.Data.Nat.Factors

/-! A uniform sign recovery at an auxiliary prime. Only the old local
splitting hypotheses are assumed; the reciprocal tests are proved. -/
namespace ReciprocalSums.CrossPrime.CleanTwist
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 380000

variable {T ℓ : ℕ} (hc : CleanTwist T ℓ)
include hc

theorem mono {t : ℕ} (h : t ≤ T) : CleanTwist t ℓ :=
  ⟨h.trans_lt hc.large,hc.residue,fun j _ hj => hc.small j (hj.trans h)⟩

theorem not_two : ℓ ≠ 2 := by have h := hc.residue; omega

theorem mod4 : ℓ % 4 = 3 := by have h := hc.residue; omega

variable [hℓ : Fact ℓ.Prime]

theorem old_symbol {j : ℕ} (hj : j.Prime) (h : j ≤ T) : J(j | ℓ) = 1 := by
  rcases hj.eq_two_or_odd' with h2|ho
  · rw [h2,Nat.cast_two]
    exact two17 (Or.inr (by have h' := hc.residue; omega))
  rw [flip3 ho hc.mod4]
  have nz : J(-(ℓ:ℤ) | j) ≠ 0 := by
    rw [← flip3 ho hc.mod4]
    exact pair_nz hj hℓ.out (h.trans_lt hc.large).ne
  have hv : AtSquare j (-(ℓ:ℚ)) := by
    intro hj'
    letI : Fact j.Prime := ⟨hj'⟩
    simpa only [Rat.cast_neg,Rat.cast_natCast] using hc.small j h
  exact hv.symbol (z:=1) hj (neg_ne_zero.mpr (by exact_mod_cast hℓ.out.ne_zero))
    (by simp) nz

theorem old_square {j : ℕ} (hj : j.Prime) (h : j ≤ T) : IsSquare (j:ℚ_[ℓ]) := by
  simpa only [Int.cast_natCast] using Ball.int_sq hc.not_two (hc.old_symbol hj h)

theorem minus_nonsquare : ¬ IsSquare (-1:ℚ_[ℓ]) := by
  simpa only [Int.cast_neg,Int.cast_one] using Ball.int_nsq (neg3 hc.mod4)

theorem nat_square {n : ℕ} (hn : n ≤ T) : IsSquare (n:ℚ_[ℓ]) := by
  by_cases h0 : n = 0
  · rw [h0,Nat.cast_zero]; exact IsSquare.zero
  have h : ∀ L : List ℕ, (∀ j ∈ L, j.Prime ∧ j ≤ T) → IsSquare (L.prod:ℚ_[ℓ]) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons j L ih =>
      intro hL
      obtain ⟨hj,ht⟩ := hL j (by simp)
      rw [List.prod_cons,Nat.cast_mul]
      exact (hc.old_square hj ht).mul (ih (fun i hi => hL i (List.mem_cons_of_mem _ hi)))
  rw [← Nat.prod_primeFactorsList h0]
  apply h
  intro j hj
  obtain ⟨hj',hd⟩ := (Nat.mem_primeFactorsList h0).mp hj
  exact ⟨hj',(Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans hn⟩

theorem rat_square {x : ℚ} (hx : 0 < x) (hn : x.num.natAbs ≤ T) (hd : x.den ≤ T) :
    IsSquare (x:ℚ_[ℓ]) := by
  have h0 : 0 < (x.den:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero x.den_nz
  have he : (x.num:ℚ) = x*x.den := (div_eq_iff h0.ne').mp (Rat.num_div_den x)
  have hs : (0:ℤ) ≤ x.num := by
    have hm : 0 < (x.num:ℚ) := he.trans_gt (mul_pos hx h0)
    exact_mod_cast hm.le
  have hu : IsSquare (x.num:ℚ_[ℓ]) := by
    have hn' : (x.num.natAbs:ℤ) = x.num := by rw [Int.natCast_natAbs,abs_of_nonneg hs]
    rw [← hn',Int.cast_natCast]
    exact hc.nat_square hn
  have h := hu.div (hc.nat_square hd)
  have hv : ((x.num:ℚ_[ℓ]) / (x.den:ℚ_[ℓ])) = (x:ℚ_[ℓ]) := by
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z:ℚ_[ℓ])) (Rat.num_div_den x)
  rwa [hv] at h

theorem supported_square {x : ℚ} (hx : 0 < x)
    (he : ∀ j : ℕ, j.Prime → T < j → Even (padicValRat j x)) :
    IsSquare (x:ℚ_[ℓ]) := by
  have lift (L : List ℕ) (hL : ∀ j ∈ L, j.Prime ∧ j ≤ T)
      {y : ℚ} (hy : 0 < y) (h : EvenAway L y) : IsSquare (y:ℚ_[ℓ]) := by
    induction L generalizing y with
    | nil =>
      obtain ⟨z,hz⟩ := h.finish hy
      rw [hz,Rat.cast_pow]
      exact IsSquare.sq _
    | cons i L ih =>
      obtain ⟨hi,ht⟩ := hL i (by simp)
      obtain ⟨k,z,hz,hz',hv⟩ := h.strip hi hy
      rw [hv,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
      exact (ih (fun j hj => hL j (List.mem_cons_of_mem _ hj)) hz hz').mul
        ((hc.old_square hi ht).pow k)
  refine lift ((List.range (T+1)).filter (fun j => decide j.Prime)) ?_ hx ?_
  · intro j hj
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hj
    exact ⟨hj.2,Nat.le_of_lt_succ hj.1⟩
  · intro j hj hn
    apply he j hj
    by_contra! hh
    apply hn
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le hh,hj⟩

theorem supported_pos {x : ℚ} (hx : x ≠ 0)
    (he : ∀ j : ℕ, j.Prime → T < j → Even (padicValRat j x))
    (hs : IsSquare (x:ℚ_[ℓ])) : 0 < x := by
  by_contra! h
  have hneg := lt_of_le_of_ne h hx
  have h0 : (x:ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hx
  have h1 := hc.supported_square (neg_pos.mpr hneg) (fun j hj ht => by
    rw [padicValRat.neg]; exact he j hj ht)
  apply hc.minus_nonsquare
  simpa only [Rat.cast_neg,neg_div,div_self h0] using h1.div hs

end ReciprocalSums.CrossPrime.CleanTwist
