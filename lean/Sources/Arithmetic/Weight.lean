import AstraFirstCross
import AstraBilinear

/-! Exact weighted reindexing over nonzero integral ideals with a norm cutoff. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraBuchstab

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def box (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (B : ℕ) : Finset (Ideal R) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S:=R) B).toFinset.erase 0

theorem mem_box {B : ℕ} {x : Ideal R} :
    x ∈ box R B ↔ x ≠ 0 ∧ Ideal.absNorm x ≤ B := by
  simp only [box,mem_erase,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

theorem mem_box_of_dvd {B : ℕ} {x d : Ideal R} (hx : x ∈ box R B) (hd : d ∣ x) :
    d ∈ box R B := by
  obtain ⟨hx0,hxB⟩ := mem_box.mp hx
  have hn : Ideal.absNorm x ≠ 0 := fun h => hx0 (Ideal.absNorm_eq_zero_iff.mp h)
  exact mem_box.mpr ⟨fun he => hx0 (zero_dvd_iff.mp (he ▸ hd)),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (map_dvd Ideal.absNorm hd)).trans hxB⟩

omit [Ring.HasFiniteQuotients R] in
theorem rest_mul {d : Ideal R} (hd : d ≠ 0) (m : Ideal R) :
    rest d (d*m) = m := by
  exact mul_left_cancel₀ hd (rest_spec (dvd_mul_right d m)).symm

def kernel (B : ℕ) (W : Ideal R → ℂ) (d m : Ideal R) : ℂ :=
  if d*m ∈ box R B then W (d*m) else 0

theorem sum_divisors (B : ℕ) (W : Ideal R → ℂ) {d : Ideal R} (hd : d ≠ 0)
    (f : Ideal R → Ideal R → ℂ) :
    (∑ x ∈ box R B, if d ∣ x then W x * f x (rest d x) else 0) =
      ∑ m ∈ box R B, kernel B W d m * f (d*m) m := by
  have he : (∑ m ∈ box R B, kernel B W d m * f (d*m) m) =
      ∑ m ∈ (box R B).filter (fun m => d*m ∈ box R B), W (d*m) * f (d*m) m := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    unfold kernel
    split <;> simp
  rw [he,← sum_filter]
  symm
  apply sum_bij (fun m _ => d*m)
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hd h
  · intro x hx
    obtain ⟨hxb,m,rfl⟩ := mem_filter.mp hx
    exact ⟨m,mem_filter.mpr ⟨mem_box_of_dvd hxb (dvd_mul_left _ _),hxb⟩,rfl⟩
  · intro m _
    rw [rest_mul hd]

theorem sum_labeled {ι : Type*} (B : ℕ) (W : Ideal R → ℂ)
    (s : Finset ι) (d : ι → Ideal R) (hd : ∀ i ∈ s, d i ≠ 0)
    (f : ι → Ideal R → Ideal R → ℂ) :
    (∑ x ∈ box R B, W x * (∑ i ∈ s, if d i ∣ x then f i x (rest (d i) x) else 0)) =
      ∑ i ∈ s, ∑ m ∈ box R B, kernel B W (d i) m * f i (d i * m) m := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_divisors B W (hd i hi) (f i)]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem kernel_mul (B : ℕ) (W : Ideal R → ℂ) (d e m : Ideal R) :
    kernel B (kernel B W d) e m = kernel B W (d*e) m := by
  by_cases h : e*m ∈ box R B
  · simp [kernel,h,mul_assoc]
  · have hh : d*(e*m) ∉ box R B :=
      fun hh => h (mem_box_of_dvd hh (dvd_mul_left _ _))
    simp [kernel,h,hh,mul_assoc]

def middles (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) : Finset ℕ := range (window R u z).card

def middle (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) : ℕ → Ideal R := atIndex (window R u z)

def smallSets (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u : ℕ) := (range (window R 0 u).card).powerset

def num (u z : ℕ) (x : Ideal R) : ℂ := (indices u z x).card

def sift (u : ℕ) (x : Ideal R) : ℂ := if rough u x then 1 else 0

def corrSum (u z : ℕ) (x : Ideal R) : ℂ :=
  ∑ i ∈ indices u z x, correction (window R u z).card i
    (indices u z (rest (middle R u z i) x))

def mainWeight (z : ℕ) (x : Ideal R) : ℂ :=
  if Prime x ∨ semi z x then 1 else 0

def rowTotal (B : ℕ) (W : Ideal R → ℂ) (d : Ideal R) : ℂ :=
  ∑ m ∈ box R B, kernel B W d m

theorem sum_num (B u z : ℕ) (W : Ideal R → ℂ) :
    (∑ x ∈ box R B, W x * num u z x) =
      ∑ i ∈ middles R u z, rowTotal B W (middle R u z i) := by
  have hd (i : ℕ) (hi : i ∈ middles R u z) : middle R u z i ≠ 0 :=
    (index_prime (mem_range.mp hi)).ne_zero
  have h := sum_labeled B W _ _ hd (fun _ _ _ => 1)
  have hc (x : Ideal R) :
      (∑ i ∈ middles R u z, if middle R u z i ∣ x then (1:ℂ) else 0) = num u z x := by
    rw [← sum_filter (fun i => middle R u z i ∣ x) (fun _ => (1:ℂ)),sum_const,nsmul_eq_mul,mul_one]
    rfl
  simpa only [hc,rowTotal,mul_one] using h

theorem sum_correction (B u z : ℕ) (W : Ideal R → ℂ) :
    (∑ x ∈ box R B, W x * (sift u x * corrSum u z x)) =
      ∑ i ∈ middles R u z, ∑ m ∈ box R B,
        kernel B W (middle R u z i) m * (sift u m *
          correction (window R u z).card i (indices u z m)) := by
  have hd (i : ℕ) (hi : i ∈ middles R u z) : middle R u z i ≠ 0 :=
    (index_prime (mem_range.mp hi)).ne_zero
  have h := sum_labeled B W _ _ hd (fun i x m =>
    sift u x * correction (window R u z).card i (indices u z m))
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    unfold corrSum
    rw [mul_sum]
    change W x * (∑ i ∈ (middles R u z).filter (fun i => middle R u z i ∣ x),
        sift u x * correction (window R u z).card i (indices u z (rest (middle R u z i) x))) = _
    rw [sum_filter]
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro m _
    simp only [sift,middle,rough_medium_mul (mem_range.mp hi)]

theorem sum_small_gate (B u z : ℕ) (hu : 1 < u) (W : Ideal R → ℂ) :
    (∑ x ∈ box R B, W x * (sift u x * (1 - num u z x))) =
      ∑ a ∈ smallSets R u, ∑ m ∈ box R B,
        kernel B W (packet R 0 u a) m * (gate u a m * (1 - num u z m)) := by
  have hd (a) (ha : a ∈ smallSets R u) : packet R 0 u a ≠ 0 :=
    packet_ne_zero (mem_powerset.mp ha)
  have h := sum_labeled B W _ _ hd (fun a x m => gate u a m * (1 - num u z x))
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    unfold sift
    rw [exact_small_sieve u hu x,sum_mul]
    apply congrArg (fun t => W x * t)
    apply sum_congr rfl
    intro a _
    split <;> simp
  · apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro m _
    simp only [num,indices_short_mul (mem_powerset.mp ha)]

def shortRows (B u : ℕ) (W : Ideal R → ℂ) : ℂ :=
  ∑ a ∈ smallSets R u, short (primeSize R 0 u) u a * rowTotal B W (packet R 0 u a)

def mixedRows (B u z : ℕ) (W : Ideal R → ℂ) : ℂ :=
  ∑ a ∈ smallSets R u, ∑ i ∈ middles R u z,
    short (primeSize R 0 u) u a * rowTotal B W (packet R 0 u a * middle R u z i)

def crossingRows (B u z : ℕ) (W : Ideal R → ℂ) : ℂ :=
  let b := (window R 0 u).card
  ∑ a ∈ smallSets R u, ∑ m ∈ box R B, if first b a ≤ first b (indices 0 u m)
    then crossing (primeSize R 0 u) u b a * (1 - num u z m) * kernel B W (packet R 0 u a) m
    else 0

def mediumRows (B u z : ℕ) (W : Ideal R → ℂ) : ℂ :=
  ∑ i ∈ middles R u z, ∑ m ∈ box R B,
    kernel B W (middle R u z i) m * (sift u m *
      correction (window R u z).card i (indices u z m))

theorem expand_row (B u z : ℕ) (W : Ideal R → ℂ) (d : Ideal R) :
    (∑ m ∈ box R B, kernel B W d m * (1 - num u z m)) =
      rowTotal B W d - ∑ i ∈ middles R u z, rowTotal B W (d * middle R u z i) := by
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib,sum_num]
  simp only [rowTotal,kernel_mul]

theorem expand_small (B u z : ℕ) (hu : 1 < u) (W : Ideal R → ℂ) :
    (∑ x ∈ box R B, W x * (sift u x * (1 - num u z x))) =
      shortRows B u W - mixedRows B u z W + crossingRows B u z W := by
  rw [sum_small_gate B u z hu]
  unfold shortRows mixedRows crossingRows
  dsimp only
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,← mul_sub,← expand_row,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  unfold gate
  dsimp only
  split <;> ring

def onSupport (B z : ℕ) (W : Ideal R → ℂ) : Prop :=
  ∀ x ∈ box R B, W x ≠ 0 →
    1 < Ideal.absNorm x ∧ z ≤ Ideal.absNorm x ∧ Ideal.absNorm x < z^3

def target (B z : ℕ) (W : Ideal R → ℂ) : ℂ :=
  ∑ x ∈ box R B, W x * mainWeight z x

/-- Exact weighted identity for the prime plus semiprime sum.
    There is no tail, and the repeated-factor diagonal is retained. -/
theorem weighted_identity (B u z : ℕ) (hu : 1 < u) (huz : u ≤ z)
    (W : Ideal R → ℂ) (hW : onSupport B z W) :
    target B z W = shortRows B u W - mixedRows B u z W +
      crossingRows B u z W + mediumRows B u z W := by
  rw [← expand_small B u z hu]
  unfold target mediumRows
  rw [← sum_correction,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hn : W x = 0
  · simp [hn]
  obtain ⟨h1,hz,h3⟩ := hW x hx hn
  unfold mainWeight
  rw [prime_semiprime_identity huz x h1 hz h3]
  simp only [num,corrSum,middle,sift,mul_add]

end AstraBuchstab

#check AstraBuchstab.weighted_identity
#check AstraBuchstab.sum_labeled
#print axioms AstraBuchstab.sum_divisors
#print axioms AstraBuchstab.sum_labeled
#print axioms AstraBuchstab.sum_correction
#print axioms AstraBuchstab.sum_small_gate
#print axioms AstraBuchstab.expand_small
#print axioms AstraBuchstab.weighted_identity
