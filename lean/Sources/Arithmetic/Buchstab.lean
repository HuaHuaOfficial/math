import Mathlib

/-!
A double Buchstab decomposition by the first distinct prime factor.
Repeated prime factors are retained. The correction on the diagonal is exact.
-/

open Finset
open scoped Classical
noncomputable section
namespace AstraBuchstab

/-- The end marker b need only exceed the indices being tested. -/
def first (b : ℕ) (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.min' h else b

theorem first_mem {b : ℕ} {s : Finset ℕ} (h : s.Nonempty) : first b s ∈ s := by
  rw [first,dite_eq_left h]
  exact min'_mem _ _

theorem first_le {b i : ℕ} {s : Finset ℕ} (hi : i ∈ s) : first b s ≤ i := by
  have h : s.Nonempty := ⟨_,hi⟩
  rw [first,dite_eq_left h]
  exact min'_le _ _ hi

theorem le_first_iff {b i : ℕ} (hi : i ≤ b) (s : Finset ℕ) :
    i ≤ first b s ↔ ∀ j ∈ s, i ≤ j := by
  constructor
  · exact fun h j hj => h.trans (first_le hj)
  · intro h
    by_cases he : s.Nonempty
    · exact h _ (first_mem he)
    · simpa [first,he] using hi

theorem first_insert_iff {b i : ℕ} (hi : i < b) (s : Finset ℕ) :
    i = first b (insert i s) ↔ i ≤ first b s := by
  rw [le_first_iff hi.le s]
  constructor
  · intro h j hj
    exact h.le.trans (first_le (mem_insert_of_mem hj))
  · intro h
    refine le_antisymm ((le_first_iff hi.le _).mpr ?_) (first_le (mem_insert_self _ _))
    intro j hj
    rcases mem_insert.mp hj with hji|hj
    · exact hji.ge
    · exact h j hj

/-- The second summand removes the repeated factor when it is the first one. -/
def correction (b i : ℕ) (s : Finset ℕ) : ℂ :=
  (if i ≤ first b s then (s.card:ℂ) else 0) -
  (if i = first b s then (1:ℂ) else 0)

theorem correction_first {b i : ℕ} (hi : i < b) (s : Finset ℕ) :
    correction b i s =
      if i = first b (insert i s) then ((insert i s).card:ℂ) - 1 else 0 := by
  unfold correction
  rw [if_congr (first_insert_iff hi s) rfl rfl]
  by_cases h : i ≤ first b s
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases he : i = first b s
    · have hne : s.Nonempty := by
        by_contra hn
        simp [first,hn] at he
        omega
      have hm : i ∈ s := he.symm ▸ first_mem hne
      rw [ite_eq_left he,insert_eq_of_mem hm]
    · have hm : i ∉ s := fun hm => he (le_antisymm h (first_le hm))
      rw [ite_eq_right he,card_insert_of_notMem hm,Nat.cast_add,Nat.cast_one]
      ring
  · have he : i ≠ first b s := fun he => h he.le
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right he,sub_zero]

theorem first_count (b : ℕ) (s : Finset ℕ) :
    (if s = ∅ then (1:ℂ) else 0) =
      1 - (s.card:ℂ) + ∑ i ∈ s, if i = first b s then (s.card:ℂ) - 1 else 0 := by
  by_cases he : s = ∅
  · simp [he]
  have hm : first b s ∈ s := first_mem (nonempty_iff_ne_empty.mpr he)
  rw [ite_eq_right he,sum_eq_single_of_mem (first b s) hm (by
    intro i _ hi
    simp only [ite_eq_right hi]),ite_eq_left rfl]
  ring

section Products

variable {M : Type*} [CommMonoidWithZero M]

def factors (b : ℕ) (p : ℕ → M) (x : M) : Finset ℕ :=
  (range b).filter fun i => p i ∣ x

theorem mem_factors {b i : ℕ} {p : ℕ → M} {x : M} :
    i ∈ factors b p x ↔ i < b ∧ p i ∣ x := by
  simp only [factors,mem_filter,mem_range]

def rest (q x : M) : M :=
  if h : q ∣ x then Classical.choose h else 1

theorem rest_spec {q x : M} (h : q ∣ x) : x = q * rest q x := by
  rw [rest,dite_eq_left h]
  exact Classical.choose_spec h

theorem factors_mul {b : ℕ} {p : ℕ → M}
    (hp : ∀ i < b, Prime (p i))
    (hd : ∀ i < b, ∀ j < b, p i ∣ p j → i = j)
    {i : ℕ} (hi : i < b) (m : M) :
    factors b p (p i * m) = insert i (factors b p m) := by
  ext j
  rw [mem_factors,mem_insert,mem_factors]
  constructor
  · rintro ⟨hj,h⟩
    rcases (hp j hj).dvd_or_dvd h with h|h
    · exact Or.inl (hd j hj i hi h)
    · exact Or.inr ⟨hj,h⟩
  · rintro (rfl|⟨hj,h⟩)
    · exact ⟨hi,dvd_mul_right _ _⟩
    · exact ⟨hj,dvd_mul_of_dvd_right h _⟩

theorem double_buchstab {b : ℕ} {p : ℕ → M}
    (hp : ∀ i < b, Prime (p i))
    (hd : ∀ i < b, ∀ j < b, p i ∣ p j → i = j)
    (x : M) :
    (if factors b p x = ∅ then (1:ℂ) else 0) =
      1 - ((factors b p x).card:ℂ) +
        ∑ i ∈ factors b p x, correction b i (factors b p (rest (p i) x)) := by
  rw [first_count b (factors b p x)]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨hib,hid⟩ := mem_factors.mp hi
  have he : factors b p x = insert i (factors b p (rest (p i) x)) :=
    (congrArg (factors b p) (rest_spec hid)).trans (factors_mul hp hd hib _)
  rw [correction_first hib,← he]

end Products

section Ideals

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

/-- Actual prime ideals in the half-open norm window, with no choice of prime generators. -/
def window (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) : Finset (Ideal R) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S:=R) z).toFinset).filter fun q =>
    Prime q ∧ u ≤ Ideal.absNorm q ∧ Ideal.absNorm q < z

theorem mem_window {u z : ℕ} {q : Ideal R} :
    q ∈ window R u z ↔ Prime q ∧ u ≤ Ideal.absNorm q ∧ Ideal.absNorm q < z := by
  simp only [window,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact and_iff_right_of_imp fun h => h.2.2.le

/-- Number every prime ideal once, in an arbitrary but fixed order. -/
def atIndex (s : Finset (Ideal R)) (i : ℕ) : Ideal R :=
  if h : i < s.card then (s.equivFin.symm ⟨i,h⟩).val else 1

omit [Ring.HasFiniteQuotients R] [IsDedekindDomain R] in
theorem atIndex_mem {s : Finset (Ideal R)} {i : ℕ} (hi : i < s.card) :
    atIndex s i ∈ s := by
  rw [atIndex,dite_eq_left hi]
  exact (s.equivFin.symm ⟨i,hi⟩).property

omit [Ring.HasFiniteQuotients R] [IsDedekindDomain R] in
theorem atIndex_inj {s : Finset (Ideal R)} {i j : ℕ}
    (hi : i < s.card) (hj : j < s.card) (h : atIndex s i = atIndex s j) :
    i = j := by
  rw [atIndex,dite_eq_left hi,atIndex,dite_eq_left hj] at h
  exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext h))

omit [Ring.HasFiniteQuotients R] [IsDedekindDomain R] in
theorem atIndex_surj {s : Finset (Ideal R)} {q : Ideal R} (hq : q ∈ s) :
    ∃ i < s.card, atIndex s i = q := by
  let j := s.equivFin ⟨q,hq⟩
  refine ⟨j.val,j.isLt,?_⟩
  rw [atIndex,dite_eq_left j.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨q,hq⟩)

def indices (u z : ℕ) (x : Ideal R) : Finset ℕ :=
  factors (window R u z).card (atIndex (window R u z)) x

def rough (z : ℕ) (x : Ideal R) : Prop :=
  ∀ q : Ideal R, Prime q → q ∣ x → z ≤ Ideal.absNorm q

theorem rough_split {u z : ℕ} (huz : u ≤ z) (x : Ideal R) :
    rough z x ↔ rough u x ∧ indices u z x = ∅ := by
  constructor
  · intro h
    refine ⟨fun q hq hd => huz.trans (h q hq hd),?_⟩
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hib,hid⟩ := mem_factors.mp hi
    obtain ⟨hp,_,hl⟩ := mem_window.mp (atIndex_mem hib)
    exact hl.not_ge (h _ hp hid)
  · rintro ⟨hu,he⟩ q hq hd
    by_contra! hl
    have hmem : q ∈ window R u z := mem_window.mpr ⟨hq,hu q hq hd,hl⟩
    obtain ⟨i,hi,rfl⟩ := atIndex_surj hmem
    have h : i ∈ indices u z x := mem_factors.mpr ⟨hi,hd⟩
    rw [he] at h
    exact notMem_empty _ h

theorem index_prime {u z i : ℕ} (hi : i < (window R u z).card) :
    Prime (atIndex (window R u z) i) := (mem_window.mp (atIndex_mem hi)).1

theorem index_distinct {u z i j : ℕ} (hi : i < (window R u z).card)
    (hj : j < (window R u z).card)
    (hd : atIndex (window R u z) i ∣ atIndex (window R u z) j) : i = j :=
  atIndex_inj hi hj (associated_iff_eq.mp ((index_prime hi).associated_of_dvd (index_prime hj) hd))

theorem ideal_double_buchstab {u z : ℕ} (huz : u ≤ z) (x : Ideal R) :
    (if rough z x then (1:ℂ) else 0) =
      (if rough u x then (1:ℂ) else 0) *
      (1 - ((indices u z x).card:ℂ) +
        ∑ i ∈ indices u z x, correction (window R u z).card i
          (indices u z (rest (atIndex (window R u z) i) x))) := by
  rw [rough_split huz]
  by_cases hu : rough u x
  · simp only [hu,true_and,ite_true,one_mul]
    exact double_buchstab (p:=atIndex (window R u z)) (b:=(window R u z).card)
      (fun _ hi => index_prime hi) (fun _ hi _ hj hd => index_distinct hi hj hd) x
  · simp [hu]

omit [Ring.HasFiniteQuotients R] in
theorem exists_prime_factor {x : Ideal R} (hx : x ≠ 0) (hu : x ≠ 1) :
    ∃ p : Ideal R, Prime p ∧ p ∣ x := by
  have ht : x ≠ ⊤ := by rw [← Ideal.one_eq_top]; exact hu
  obtain ⟨p,hp,hxp⟩ := Ideal.exists_le_maximal x ht
  have hp0 : p ≠ ⊥ := by
    intro h
    rw [h] at hxp
    exact hx (le_bot_iff.mp hxp)
  exact ⟨p,(Ideal.prime_iff_isPrime hp0).mpr hp.isPrime,Ideal.dvd_iff_le.mpr hxp⟩

def semi (z : ℕ) (x : Ideal R) : Prop :=
  ∃ p q : Ideal R, Prime p ∧ Prime q ∧ z ≤ Ideal.absNorm p ∧ z ≤ Ideal.absNorm q ∧ x = p*q

omit [Ring.HasFiniteQuotients R] in
/-- The norm support excludes triples. A square of a prime is a single semiprime ideal. -/
theorem rough_iff_prime_or_semi {z : ℕ} {x : Ideal R}
    (h1 : 1 < Ideal.absNorm x) (hz : z ≤ Ideal.absNorm x) (h3 : Ideal.absNorm x < z^3) :
    rough z x ↔ Prime x ∨ semi z x := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro he
      rw [he,map_zero] at h1
      omega
    have hx1 : x ≠ 1 := by
      intro he
      rw [he,map_one] at h1
      omega
    obtain ⟨p,hp,m,hpm⟩ := exists_prime_factor hx hx1
    have hpz := h p hp ⟨m,hpm⟩
    by_cases hm1 : m = 1
    · left
      rwa [hpm,hm1,mul_one]
    have hm : m ≠ 0 := by
      intro he
      exact hx (by rw [hpm,he,mul_zero])
    obtain ⟨q,hq,n,hqn⟩ := exists_prime_factor hm hm1
    have hqz := h q hq ((show q ∣ m from ⟨n,hqn⟩).trans ⟨p,by rw [hpm,mul_comm]⟩)
    by_cases hn1 : n = 1
    · exact Or.inr ⟨p,q,hp,hq,hpz,hqz,by rw [hpm,hqn,hn1,mul_one]⟩
    have hn : n ≠ 0 := by
      intro he
      exact hm (by rw [hqn,he,mul_zero])
    obtain ⟨r,hr,k,hrk⟩ := exists_prime_factor hn hn1
    have hd : p*q*r ∣ x := ⟨k,by rw [hpm,hqn,hrk]; ac_rfl⟩
    have hrz := h r hr ((dvd_mul_left _ _).trans hd)
    have hnorm : Ideal.absNorm (p*q*r) ≤ Ideal.absNorm x :=
      Nat.le_of_dvd (by omega) (map_dvd Ideal.absNorm hd)
    rw [map_mul,map_mul] at hnorm
    have hlo := (Nat.mul_le_mul (Nat.mul_le_mul hpz hqz) hrz).trans hnorm
    rw [show z^3 = z*z*z by ring] at h3
    exact False.elim (h3.not_ge hlo)
  · rintro (hx|⟨p,q,hp,hq,hpz,hqz,rfl⟩) r hr hd
    · rwa [associated_iff_eq.mp (hr.associated_of_dvd hx hd)]
    · rcases hr.dvd_or_dvd hd with hd|hd
      · rwa [associated_iff_eq.mp (hr.associated_of_dvd hp hd)]
      · rwa [associated_iff_eq.mp (hr.associated_of_dvd hq hd)]

/-- Pointwise identity for the actual prime and semiprime indicator. -/
theorem prime_semiprime_identity {u z : ℕ} (huz : u ≤ z) (x : Ideal R)
    (h1 : 1 < Ideal.absNorm x) (hz : z ≤ Ideal.absNorm x) (h3 : Ideal.absNorm x < z^3) :
    (if Prime x ∨ semi z x then (1:ℂ) else 0) =
      (if rough u x then (1:ℂ) else 0) *
      (1 - ((indices u z x).card:ℂ) +
        ∑ i ∈ indices u z x, correction (window R u z).card i
          (indices u z (rest (atIndex (window R u z) i) x))) := by
  simpa only [rough_iff_prime_or_semi h1 hz h3] using ideal_double_buchstab huz x

end Ideals
end AstraBuchstab

#check AstraBuchstab.prime_semiprime_identity
#check AstraBuchstab.ideal_double_buchstab
#print axioms AstraBuchstab.correction_first
#print axioms AstraBuchstab.double_buchstab
#print axioms AstraBuchstab.ideal_double_buchstab
#print axioms AstraBuchstab.rough_iff_prime_or_semi
#print axioms AstraBuchstab.prime_semiprime_identity
