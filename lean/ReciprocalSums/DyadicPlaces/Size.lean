import ReciprocalSums.Threshold
import Mathlib.NumberTheory.Padics.PadicNorm

/-! Shared non-unit dyadic size creates a point escaping the coefficient
bound. All statements are over the rationals. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2

lemma dpos {x : ℚ} (hx : x ≠ 0) : 0 < d₂ x :=
  lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero hx).symm

lemma dpow (x : ℚ) (n : ℕ) : d₂ (x^n) = d₂ x ^ n :=
  IsAbsoluteValue.abv_pow _ _ _

lemma dtwo : d₂ 2 = 1/2 := by
  simpa using (padicNorm.padicNorm_p_of_prime (p:=2))

lemma dfour : d₂ 4 = 1/4 := by
  rw [show (4:ℚ)=2*2 by norm_num, padicNorm.mul,dtwo]; norm_num

lemma dlead {x y : ℚ} (h : d₂ y < d₂ x) : d₂ (x+y) = d₂ x :=
  (padicNorm.add_eq_max_of_ne h.ne').trans (max_eq_left h.le)

lemma dsub {x y : ℚ} (h : d₂ y < d₂ x) : d₂ (x-y) = d₂ x := by
  rw [sub_eq_add_neg]; exact dlead (by rwa [padicNorm.neg])

lemma dsum {x y z : ℚ} (h : d₂ x < z) (k : d₂ y < z) : d₂ (x+y) < z :=
  lt_of_le_of_lt padicNorm.nonarchimedean (max_lt h k)

lemma same {x y : ℚ} (h : d₂ (x-y) < d₂ y) : d₂ x = d₂ y := by
  simpa only [add_sub_cancel] using dlead h

lemma unit_plus {x : ℚ} (h : d₂ x = 1) : d₂ (x+1) ≤ 1/2 := by
  have hz : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he : d₂ (x.num:ℚ) = d₂ (x.den:ℚ) := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul,h,one_mul]
  have ho : ¬ 2 ∣ x.den := by
    intro hd
    have hn : (2:ℤ) ∣ x.num := by
      apply (padicNorm.int_lt_one_iff (p:=2) _).mp
      rw [he]
      exact (padicNorm.nat_lt_one_iff _).mpr hd
    have ht := Nat.dvd_gcd (show 2 ∣ x.num.natAbs from Int.natAbs_dvd_natAbs.mpr hn) hd
    rw [x.reduced.gcd_eq_one] at ht
    omega
  have hone : d₂ (x.den:ℚ) = 1 := (padicNorm.nat_eq_one_iff _).mpr ho
  have hn := (padicNorm.int_eq_one_iff (p:=2) x.num).mp (he.trans hone)
  have h2 : ((2:ℕ)^1:ℤ) ∣ x.num+x.den := by norm_num at hn ⊢; omega
  have hle := (padicNorm.dvd_iff_norm_le (p:=2) (n:=1) (z:=x.num+x.den)).mp (by simpa using h2)
  rw [show x+1=((x.num+x.den:ℤ):ℚ)/x.den by
      push_cast;rw [add_div, Rat.num_div_den,div_self hz],
      padicNorm.div,hone,div_one]
  simpa using hle

theorem dyadic_half_add {x y : ℚ} (hy : y ≠ 0) (h : d₂ x = d₂ y) :
    d₂ (x+y) ≤ d₂ y/2 := by
  have hu : d₂ (x/y)=1 := by rw [padicNorm.div,h, div_self (padicNorm.ne_zero hy)]
  have ht := unit_plus hu
  rw [show x/y+1 = (x+y)/y by rw [add_div,div_self hy],padicNorm.div, div_le_iff₀ (dpos hy)] at ht
  linarith

def modulus (p q : ℚ) : ℚ := (1+(p+q))*(1+(1/p+1/q))
def ca (k : ℚ) : ℚ := k^2-6*k-3
def cb (k : ℚ) : ℚ := 16*k
def doubleX (p q : ℚ) : ℚ := 4*((p*q-1)/(p-q))^2

theorem escapes {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (he : d₂ p = d₂ q) (hu : d₂ p ≠ 1) :
    1 < d₂ (doubleX p q) ∧ d₂ (ca (modulus p q)) < d₂ (doubleX p q) ∧
      d₂ (cb (modulus p q)) < d₂ (doubleX p q) := by
  let r := d₂ p
  let n := max (r*r) 1 / r
  have hr : 0 < r := dpos hp
  have hnr : r ≤ n := (le_div_iff₀ hr).mpr (le_max_left _ _)
  have hni : 1/r ≤ n := div_le_div_of_nonneg_right (le_max_right _ _) hr.le
  have hn : 1 < n := by
    by_contra! h
    have h1 := (div_le_iff₀ hr).mp (hni.trans h)
    exact hu (le_antisymm (hnr.trans h) (by linarith))
  have hXa : d₂ (p*q-1)=n*r := by
    have hh : r*r ≠ 1 := by intro e; apply hu; change r=1; nlinarith
    rw [sub_eq_add_neg,padicNorm.add_eq_max_of_ne, padicNorm.mul, ←he,padicNorm.neg,padicNorm.one]
    · exact (div_mul_cancel₀ _ hr.ne').symm
    · rwa [padicNorm.mul,←he,padicNorm.neg,padicNorm.one]
  have hm : d₂ (p-q) ≤ r/2 := by
    rw [sub_eq_add_neg]
    simpa only [padicNorm.neg, ← he] using dyadic_half_add (neg_ne_zero.mpr hq)
      (show d₂ p = d₂ (-q) by rwa [padicNorm.neg])
  have hl : n^2 ≤ d₂ (doubleX p q) := by
    rw [doubleX,padicNorm.mul,dfour,dpow,padicNorm.div,hXa]
    have hd := dpos (sub_ne_zero.mpr hne)
    have hn' : 2*n ≤ n*r/d₂ (p-q) := by
      rw [le_div_iff₀ hd]
      linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ n by linarith)]
    nlinarith [sq_le_sq' (show -(n*r/d₂ (p-q)) ≤ 2*n by linarith) hn']
  have h1 : d₂ (p+q) ≤ r/2 := by
    simpa only [r,he] using dyadic_half_add hq he
  have h2 : d₂ (1/p+1/q) ≤ (1/r)/2 := by
    apply le_trans (dyadic_half_add (one_div_ne_zero hq) (x:=1/p)
      (by rw [padicNorm.div,padicNorm.div,he]))
    rw [padicNorm.div,padicNorm.one,←he]
  have hk : d₂ (modulus p q) < n := by
    rw [modulus,show ∀ a b : ℚ, (1+a)*(1+b)=1+a+(b+a*b) by intros;ring]
    apply dsum (dsum (by rw [padicNorm.one];exact hn) (by linarith))
    apply dsum (by linarith)
    rw [padicNorm.mul]
    have hm' := mul_le_mul h1 h2 (padicNorm.nonneg _) (by positivity)
    rw [show r/2*(1/r/2)=1/4 by field_simp;norm_num] at hm'
    linarith
  have hh : n < n^2 := by nlinarith
  have hx := lt_of_lt_of_le hh hl
  refine ⟨hn.trans hx,?_,?_⟩
  · simp only [ca, sub_eq_add_neg]
    refine dsum (dsum ?_ ?_) ?_
    · rw [dpow];exact lt_of_lt_of_le (by nlinarith [padicNorm.nonneg (p:=2) (modulus p q)]) hl
    · rw [padicNorm.neg,padicNorm.mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (by
        exact_mod_cast (padicNorm.of_nat (p:=2) 6))) (hk.trans hx)
    · rw [padicNorm.neg]
      exact lt_of_le_of_lt (by exact_mod_cast (padicNorm.of_nat (p:=2) 3)) (hn.trans hx)
  · rw [cb,padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (by
      exact_mod_cast (padicNorm.of_nat (p:=2) 16))) (hk.trans hx)

end ReciprocalSums.Diophantine.Dyadic
