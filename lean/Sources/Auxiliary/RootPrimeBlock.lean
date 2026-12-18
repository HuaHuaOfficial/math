import Mathlib

set_option autoImplicit false
open scoped BigOperators
open Finset

namespace G5.RootPrimeBlock

def window (u z : ℕ) : Finset ℕ := z.primesBelow.filter (fun p => u ≤ p)

lemma mem_window {u z p : ℕ} : p ∈ window u z ↔ p.Prime ∧ u ≤ p ∧ p < z := by
  simp only [window, mem_filter, Nat.mem_primesBelow]
  tauto

noncomputable def recip (u z : ℕ) : ℝ := ∑ p ∈ window u z, (1 : ℝ) / p

theorem recip_zero {u z : ℕ} (h : z ≤ u) : recip u z = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨_,hl,hr⟩ := mem_window.mp hp
  omega

theorem recip_split {u v z : ℕ} (hu : u ≤ v) (hv : v ≤ z) :
    recip u z = recip u v + recip v z := by
  have he : window u z = window u v ∪ window v z := by
    ext p
    rw [mem_union, mem_window, mem_window, mem_window]
    constructor
    · rintro ⟨hp,hl,hr⟩
      rcases lt_or_ge p v with h | h
      · exact Or.inl ⟨hp,hl,h⟩
      · exact Or.inr ⟨hp,h,hr⟩
    · rintro (⟨hp,hl,hr⟩ | ⟨hp,hl,hr⟩)
      · exact ⟨hp,hl,hr.trans_le hv⟩
      · exact ⟨hp,hu.trans hl,hr⟩
  have hd : Disjoint (window u v) (window v z) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_window.mp hp).2.2.not_ge (mem_window.mp hp').2.1
  unfold recip
  rw [he, sum_union hd]

theorem recip_mono (u : ℕ) {z t : ℕ} (h : z ≤ t) : recip u z ≤ recip u t := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp',hl,hr⟩ := mem_window.mp hp
    exact mem_window.mpr ⟨hp',hl,hr.trans_le h⟩
  · intros
    positivity

theorem theta_window (u z : ℕ) :
    (∑ p ∈ window u z, Real.log p) ≤ Real.log 4 * z := by
  have he : (∑ p ∈ window u z, Real.log p) ≤ Chebyshev.theta z := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp',_,hpz⟩ := mem_window.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpz.le,hp'⟩
    · intro p hp hn
      exact Real.log_natCast_nonneg p
  exact he.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))

theorem recip_double (u : ℕ) (hu : 1 < u) :
    recip u (u * 2) ≤ 2 * Real.log 4 / Real.log u := by
  have hur : (1 : ℝ) < u := by exact_mod_cast hu
  have hp : (0 : ℝ) < u := by linarith
  apply (le_div_iff₀ (Real.log_pos hur)).mpr
  unfold recip
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ window u (u * 2), Real.log p / u := by
      apply sum_le_sum
      intro p hq
      have hn : (u : ℝ) ≤ p := by exact_mod_cast (mem_window.mp hq).2.1
      rw [one_div, inv_mul_eq_div]
      exact div_le_div₀ (Real.log_natCast_nonneg _) (Real.log_le_log hp hn) hp hn
    _ = (∑ p ∈ window u (u * 2), Real.log p) / u := by rw [sum_div]
    _ ≤ (Real.log 4 * ((u * 2 : ℕ) : ℝ)) / u :=
      div_le_div_of_nonneg_right (theta_window _ _) hp.le
    _ = _ := by push_cast; field_simp

theorem recip_dyadic (u : ℕ) (hu : 1 < u) (k : ℕ) :
    recip u (u * 2 ^ k) ≤ (k : ℝ) * (2 * Real.log 4 / Real.log u) := by
  induction k with
  | zero => simp [recip_zero]
  | succ k ih =>
    have hle : u ≤ u * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    have hlo : (1 : ℝ) < u := by exact_mod_cast hu
    have hl : Real.log (u : ℝ) ≤ Real.log ((u * 2 ^ k : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hle)
    rw [pow_succ, ← mul_assoc, recip_split hle
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)), Nat.cast_succ, add_mul, one_mul]
    refine add_le_add ih ((recip_double _ (hu.trans_le hle)).trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos hlo) hl

theorem reciprocal (u z : ℕ) (hu : 1 < u) (huz : u ≤ z) :
    recip u z ≤ 4 * (Real.log 2 + Real.log z - Real.log u) / Real.log u := by
  let k := (z / u).log2 + 1
  have hu0 : 0 < u := by omega
  have hu1 : (1 : ℝ) < u := by exact_mod_cast hu
  have huR : (0 : ℝ) < u := by linarith
  have hhi : z < u * 2 ^ k := by
    have h : z / u < 2 ^ k := Nat.lt_log2_self
    exact (Nat.lt_mul_div_succ z hu0).trans_le (Nat.mul_le_mul_left _ h)
  have hlo : u * 2 ^ (z / u).log2 ≤ z := by
    have h : 0 < z / u := Nat.div_pos huz hu0
    exact (Nat.mul_le_mul_left u ((Nat.le_log2 h.ne').mp le_rfl)).trans (Nat.mul_div_le z u)
  have hl : (u : ℝ) * 2 ^ (z / u).log2 ≤ (z : ℝ) := by exact_mod_cast hlo
  have hk : (k : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log z - Real.log u := by
    have he := Real.log_le_log (by positivity) hl
    rw [Real.log_mul huR.ne' (by positivity), Real.log_pow] at he
    unfold k
    push_cast
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_pos hu1
  refine (recip_mono u hhi.le).trans ((recip_dyadic u hu k).trans ?_)
  rw [h4]
  field_simp
  linarith

theorem reciprocal_square (u z : ℕ) (hu : 1 < u) (hz : z ≤ 2 * u ^ 2) :
    recip u z ≤ 12 := by
  by_cases huz : u ≤ z
  · have huR : (1 : ℝ) < u := by exact_mod_cast hu
    have h2u : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hlog := Real.log_pos huR
    have hl2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) h2u
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hzR : (z : ℝ) ≤ 2 * (u : ℝ) ^ 2 := by exact_mod_cast hz
    have hlz := Real.log_le_log hzpos hzR
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow] at hlz
    refine (reciprocal u z hu huz).trans ?_
    apply (div_le_iff₀ hlog).mpr
    norm_num at hlz
    linarith
  · rw [recip_zero (by omega)]
    norm_num

theorem real_prime_block (S : Finset ℕ) (y : ℝ) (hy : 2 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ 2) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ 12 := by
  let u : ℕ := Nat.ceil y
  have hyu : y ≤ (u : ℝ) := Nat.le_ceil y
  have hu : 1 < u := by
    have : (2 : ℝ) ≤ u := hy.trans hyu
    exact_mod_cast this
  have huR : (1 : ℝ) < u := by exact_mod_cast hu
  have hsub : S ⊆ window u (2 * u ^ 2) := by
    intro p hp
    obtain ⟨hp',hl,hr⟩ := hS p hp
    have hup : u ≤ p := Nat.ceil_le.mpr hl.le
    have hpu : (p : ℝ) ≤ (u : ℝ) ^ 2 :=
      hr.trans (pow_le_pow_left₀ (by linarith) hyu 2)
    have hp2 : (p : ℝ) < 2 * (u : ℝ) ^ 2 := by nlinarith
    exact mem_window.mpr ⟨hp',hup,by exact_mod_cast hp2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    (reciprocal_square u _ hu le_rfl)

theorem density_block (S : Finset ℕ) (g : ℕ → ℝ) (y : ℝ) (hy : 2 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ 2)
    (hg : ∀ p ∈ S, g p ≤ 6 / (p : ℝ)) : (∑ p ∈ S, g p) ≤ 72 := by
  have h := real_prime_block S y hy hS
  calc
    (∑ p ∈ S, g p) ≤ ∑ p ∈ S, 6 * ((1 : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      simpa [div_eq_mul_inv] using hg p hp
    _ = 6 * (∑ p ∈ S, (1 : ℝ) / p) := (mul_sum _ _ _).symm
    _ ≤ 72 := by linarith

end G5.RootPrimeBlock

#print axioms G5.RootPrimeBlock.recip_dyadic
#print axioms G5.RootPrimeBlock.reciprocal_square
#print axioms G5.RootPrimeBlock.density_block
