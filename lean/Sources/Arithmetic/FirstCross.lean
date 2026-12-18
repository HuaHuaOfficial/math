import AstraBuchstab

/-!
Finite stopping rule for small-prime inclusion and exclusion.

Pair subsets by toggling the smallest prime index of the input. The unpaired
small-product subsets give exactly the first crossing of the norm threshold.
This yields a bounded bilinear range without a Rankin remainder.
-/
open Finset
open scoped Classical
noncomputable section
namespace AstraBuchstab

def size (w : ℕ → ℕ) (s : Finset ℕ) := ∏ i ∈ s, w i

def short (w : ℕ → ℕ) (u : ℕ) (a : Finset ℕ) : ℂ :=
  if size w a < u then (-1:ℂ)^a.card else 0

def crossing (w : ℕ → ℕ) (u b : ℕ) (a : Finset ℕ) : ℂ :=
  if u ≤ size w a ∧ size w (a.erase (first b a)) < u then (-1:ℂ)^a.card else 0

def stopped (w : ℕ → ℕ) (u b i : ℕ) (a : Finset ℕ) : ℂ :=
  short w u a + (if first b a = i then crossing w u b a else 0)

theorem first_ne_of_not_mem {b i : ℕ} {a : Finset ℕ} (hi : i < b) (ha : i ∉ a) :
    first b a ≠ i := by
  by_cases he : a.Nonempty
  · intro h
    exact ha (h ▸ first_mem he)
  · simpa [first,he] using hi.ne'

theorem pair_cancel (w : ℕ → ℕ) (u b i : ℕ) (a : Finset ℕ)
    (hi : i < b) (hw : 1 ≤ w i) (ha : i ∉ a) (hle : ∀ j ∈ a, i ≤ j) :
    stopped w u b i a + stopped w u b i (insert i a) = 0 := by
  have hf : first b (insert i a) = i :=
    ((first_insert_iff hi a).mpr ((le_first_iff hi.le a).mpr hle)).symm
  have hs : size w (insert i a) = w i * size w a := prod_insert ha
  have hm : size w a ≤ size w (insert i a) := by
    rw [hs]
    exact Nat.le_mul_of_pos_left _ hw
  unfold stopped
  rw [ite_eq_right (first_ne_of_not_mem hi ha),ite_eq_left hf,add_zero]
  unfold crossing short
  rw [hf,erase_insert ha,card_insert_of_notMem ha,pow_succ]
  by_cases h : size w a < u
  · by_cases h' : size w (insert i a) < u
    · simp [h,h',h'.not_ge]
    · simp [h,h',le_of_not_gt h']
  · have h' : ¬ size w (insert i a) < u := not_lt.mpr ((le_of_not_gt h).trans hm)
    simp [h,h']

theorem stopped_identity (w : ℕ → ℕ) (u b : ℕ) (s : Finset ℕ)
    (hu : 1 < u) (hs : s ⊆ range b) (hw : ∀ i ∈ s, 1 ≤ w i) :
    (if s = ∅ then (1:ℂ) else 0) =
      ∑ a ∈ s.powerset, stopped w u b (first b s) a := by
  by_cases he : s = ∅
  · simp [he,stopped,short,crossing,size,hu,hu.not_ge]
  let i := first b s
  have hi : i ∈ s := first_mem (nonempty_iff_ne_empty.mpr he)
  have hlt : i < b := mem_range.mp (hs hi)
  have hp : (∑ a ∈ s.powerset, stopped w u b i a) =
      ∑ a ∈ (s.erase i).powerset, (stopped w u b i a + stopped w u b i (insert i a)) := by
    rw [sum_add_distrib,← sum_powerset_insert (notMem_erase i s),insert_erase hi]
  rw [ite_eq_right he,hp]
  symm
  apply sum_eq_zero
  intro a ha
  have has := mem_powerset.mp ha
  exact pair_cancel w u b i a hlt (hw i hi) (fun h => notMem_erase _ _ (has h))
    (fun j hj => first_le (mem_erase.mp (has hj)).2)

theorem crossing_range {w : ℕ → ℕ} {u b : ℕ} {a : Finset ℕ}
    (hu : 1 < u) (hw : ∀ i ∈ a, w i < u) (h : crossing w u b a ≠ 0) :
    u ≤ size w a ∧ size w a < u^2 := by
  unfold crossing at h
  split at h
  next hc =>
    have hne : a.Nonempty := by
      by_contra he
      have h0 := not_nonempty_iff_eq_empty.mp he
      have := hc.1
      simp [h0,size,hu.not_ge] at this
    have hm : first b a ∈ a := first_mem hne
    have he : size w a = size w (a.erase (first b a)) * w (first b a) :=
      (prod_erase_mul a w hm).symm
    refine ⟨hc.1,?_⟩
    rw [he,pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt hc.2 (hw _ hm)
  next => exact False.elim (h rfl)

section Ideals

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def packet (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) (a : Finset ℕ) : Ideal R :=
  ∏ i ∈ a, atIndex (window R u z) i

def primeSize (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) (i : ℕ) := Ideal.absNorm (atIndex (window R u z) i)

theorem absNorm_packet (u z : ℕ) (a : Finset ℕ) :
    Ideal.absNorm (packet R u z a) = size (primeSize R u z) a := by
  rw [packet,map_prod]
  rfl

theorem primeSize_bounds {u z i : ℕ} (hi : i < (window R u z).card) :
    2 ≤ primeSize R u z i ∧ u ≤ primeSize R u z i ∧ primeSize R u z i < z := by
  obtain ⟨hp,hl,hr⟩ := mem_window.mp (atIndex_mem hi)
  have h0 : Ideal.absNorm (atIndex (window R u z) i) ≠ 0 :=
    fun he => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp he)
  have h1 : Ideal.absNorm (atIndex (window R u z) i) ≠ 1 := by
    intro he
    apply hp.not_isUnit
    rw [Ideal.absNorm_eq_one_iff.mp he,← Ideal.one_eq_top]
    exact isUnit_one
  exact ⟨by unfold primeSize; omega,hl,hr⟩

theorem indices_sub (u z : ℕ) (x : Ideal R) :
    indices u z x ⊆ range (window R u z).card :=
  fun _ hi => mem_range.mpr (mem_factors.mp hi).1

theorem packet_dvd_iff {u z : ℕ} {a : Finset ℕ}
    (ha : a ⊆ range (window R u z).card) (x : Ideal R) :
    packet R u z a ∣ x ↔ a ⊆ indices u z x := by
  let p := atIndex (window R u z)
  have hlt (i : ℕ) (hi : i ∈ a) := mem_range.mp (ha hi)
  constructor
  · intro hd i hi
    exact mem_factors.mpr ⟨hlt i hi,(dvd_prod_of_mem p hi).trans hd⟩
  · intro hs
    have hinj : Set.InjOn p ↑a := by
      intro i hi j hj h
      exact atIndex_inj (hlt i hi) (hlt j hj) h
    have he : packet R u z a = ∏ q ∈ a.image p, q := by
      rw [prod_image hinj]
      rfl
    rw [he]
    apply prod_primes_dvd
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact index_prime (hlt i hi)
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (mem_factors.mp (hs hi)).2

theorem indices_packet_mul {u z : ℕ} {a : Finset ℕ}
    (ha : a ⊆ range (window R u z).card) (m : Ideal R) :
    indices u z (packet R u z a * m) = a ∪ indices u z m := by
  induction a using Finset.induction_on generalizing m with
  | empty => simp [packet]
  | @insert i a hi ih =>
    have hib := mem_range.mp (ha (mem_insert_self i a))
    have has : a ⊆ range (window R u z).card :=
      fun j hj => ha (mem_insert_of_mem hj)
    have he : packet R u z (insert i a) = atIndex (window R u z) i * packet R u z a :=
      prod_insert hi
    rw [he,mul_assoc]
    have hf : indices u z (atIndex (window R u z) i * (packet R u z a * m)) =
        insert i (indices u z (packet R u z a * m)) :=
      factors_mul (fun _ hj => index_prime hj)
        (fun _ hj _ hk hd => index_distinct hj hk hd) hib _
    rw [hf,ih has,insert_union]

theorem packet_inj {u z : ℕ} {a c : Finset ℕ}
    (ha : a ⊆ range (window R u z).card) (hc : c ⊆ range (window R u z).card)
    (he : packet R u z a = packet R u z c) : a = c := by
  have h1 : indices u z (1 : Ideal R) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hib,hd⟩ := mem_factors.mp hi
    exact (index_prime hib).not_isUnit (isUnit_of_dvd_one hd)
  have hx := indices_packet_mul ha (1 : Ideal R)
  rw [he,indices_packet_mul hc,h1,union_empty,union_empty] at hx
  exact hx.symm

theorem first_bound {b : ℕ} {a : Finset ℕ} (ha : a ⊆ range b) :
    first b a ≤ b := by
  by_cases hn : a.Nonempty
  · exact (mem_range.mp (ha (first_mem hn))).le
  · simp [first,hn]

theorem first_union_iff {b : ℕ} {a s : Finset ℕ} (ha : a ⊆ range b) (hs : s ⊆ range b) :
    first b a = first b (a ∪ s) ↔ first b a ≤ first b s := by
  have hba : first b a ≤ b := by
    by_cases hn : a.Nonempty
    · exact (mem_range.mp (ha (first_mem hn))).le
    · simp [first,hn]
  rw [le_first_iff hba s]
  constructor
  · intro he i hi
    exact he.le.trans (first_le (mem_union_right _ hi))
  · intro h
    apply le_antisymm
    · apply (le_first_iff hba _).mpr
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact first_le hi
      · exact h i hi
    · by_cases hn : a.Nonempty
      · exact first_le (mem_union_left _ (first_mem hn))
      · rw [not_nonempty_iff_eq_empty.mp hn,empty_union]
        simpa [first] using first_bound hs

theorem packet_ne_zero {u z : ℕ} {a : Finset ℕ} (ha : a ⊆ range (window R u z).card) :
    packet R u z a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hi => (index_prime (mem_range.mp (ha hi))).ne_zero

theorem indices_card_le_log {u z : ℕ} (x : Ideal R) (hx : x ≠ 0) :
    (indices u z x).card ≤ (Ideal.absNorm x).log2 := by
  have h0 : Ideal.absNorm x ≠ 0 := fun h => hx (Ideal.absNorm_eq_zero_iff.mp h)
  have hdiv := (packet_dvd_iff (indices_sub u z x) x).mpr (Subset.refl _)
  have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (map_dvd Ideal.absNorm hdiv)
  rw [absNorm_packet] at hh
  refine (Nat.le_log2 h0).mpr (le_trans ?_ hh)
  unfold size
  rw [← prod_const]
  exact prod_le_prod (fun _ hi => (primeSize_bounds (mem_factors.mp hi).1).1)

theorem prime_packet_crossing {u : ℕ} {a : Finset ℕ} (hu : 1 < u)
    (ha : a ⊆ range (window R 0 u).card)
    (h : crossing (primeSize R 0 u) u (window R 0 u).card a ≠ 0) :
    u ≤ Ideal.absNorm (packet R 0 u a) ∧ Ideal.absNorm (packet R 0 u a) < u^2 := by
  rw [absNorm_packet]
  exact crossing_range hu (fun i hi => (primeSize_bounds (mem_range.mp (ha hi))).2.2) h

def gate (u : ℕ) (a : Finset ℕ) (m : Ideal R) : ℂ :=
  let b := (window R 0 u).card
  short (primeSize R 0 u) u a +
    (if first b a ≤ first b (indices 0 u m) then crossing (primeSize R 0 u) u b a else 0)

theorem gate_of_dvd {u : ℕ} {a : Finset ℕ} (ha : a ⊆ range (window R 0 u).card)
    {x : Ideal R} (h : packet R 0 u a ∣ x) :
    stopped (primeSize R 0 u) u (window R 0 u).card
        (first (window R 0 u).card (indices 0 u x)) a =
      gate u a (rest (packet R 0 u a) x) := by
  have he := (congrArg (indices 0 u) (rest_spec h)).trans
    (indices_packet_mul ha (rest (packet R 0 u a) x))
  unfold stopped gate
  simp only [he,first_union_iff ha (indices_sub 0 u _)]

theorem packet_powerset (u : ℕ) (x : Ideal R) :
    (indices 0 u x).powerset =
      ((range (window R 0 u).card).powerset).filter (fun a => packet R 0 u a ∣ x) := by
  ext a
  rw [mem_powerset,mem_filter,mem_powerset]
  constructor
  · intro ha
    have hs := ha.trans (indices_sub 0 u x)
    exact ⟨hs,(packet_dvd_iff hs x).mpr ha⟩
  · exact fun h => (packet_dvd_iff h.1 x).mp h.2

/-- Every term is a genuine ideal divisor with a separated comparison.
    The part without a gate has norm below u. Every nonzero gated term
    has norm at least u and strictly below its square. -/
theorem exact_small_sieve (u : ℕ) (hu : 1 < u) (x : Ideal R) :
    (if rough u x then (1:ℂ) else 0) =
      ∑ a ∈ (range (window R 0 u).card).powerset,
        if packet R 0 u a ∣ x then gate u a (rest (packet R 0 u a) x) else 0 := by
  have h0 : rough 0 x := fun _ _ _ => Nat.zero_le _
  have he : rough u x ↔ indices 0 u x = ∅ := by
    rw [rough_split (Nat.zero_le u),and_iff_right h0]
  have hp := stopped_identity (primeSize R 0 u) u (window R 0 u).card
    (indices 0 u x) hu (indices_sub 0 u x) (fun i hi =>
      le_trans (by decide : 1 ≤ 2) (primeSize_bounds (mem_factors.mp hi).1).1)
  simp only [he]
  rw [hp,packet_powerset,sum_filter]
  apply sum_congr rfl
  intro a ha
  split
  next h => exact gate_of_dvd (mem_powerset.mp ha) h
  next => rfl

theorem indices_short_mul {u z : ℕ} {a : Finset ℕ}
    (ha : a ⊆ range (window R 0 u).card) (m : Ideal R) :
    indices u z (packet R 0 u a * m) = indices u z m := by
  ext j
  rw [indices,indices,mem_factors,mem_factors]
  constructor
  · rintro ⟨hj,h⟩
    rcases (index_prime hj).dvd_or_dvd h with h|h
    · unfold packet at h
      obtain ⟨i,hi,hd⟩ := (index_prime hj).exists_mem_finset_dvd h
      have hib := mem_range.mp (ha hi)
      have he := associated_iff_eq.mp ((index_prime hj).associated_of_dvd (index_prime hib) hd)
      have hlo := (mem_window.mp (atIndex_mem hj)).2.1
      have hhi := (mem_window.mp (atIndex_mem hib)).2.2
      rw [he] at hlo
      exact False.elim (hhi.not_ge hlo)
    · exact ⟨hj,h⟩
  · exact fun h => ⟨h.1,dvd_mul_of_dvd_right h.2 _⟩

theorem rough_medium_mul {u z i : ℕ} (hi : i < (window R u z).card) (m : Ideal R) :
    rough u (atIndex (window R u z) i * m) ↔ rough u m := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
  · intro h q hq hd
    rcases hq.dvd_or_dvd hd with hd|hd
    · rw [associated_iff_eq.mp (hq.associated_of_dvd (index_prime hi) hd)]
      exact (mem_window.mp (atIndex_mem hi)).2.1
    · exact h q hq hd

theorem medium_singleton {u z i : ℕ} (hi : i < (window R u z).card) :
    indices u z (atIndex (window R u z) i) = {i} := by
  ext j
  rw [indices,mem_factors,mem_singleton]
  constructor
  · exact fun h => index_distinct h.1 hi h.2
  · rintro rfl
    exact ⟨hi,dvd_refl _⟩

theorem short_medium_inj {u z i j : ℕ} {a c : Finset ℕ}
    (ha : a ⊆ range (window R 0 u).card) (hc : c ⊆ range (window R 0 u).card)
    (hi : i < (window R u z).card) (hj : j < (window R u z).card)
    (he : packet R 0 u a * atIndex (window R u z) i =
        packet R 0 u c * atIndex (window R u z) j) : a = c ∧ i = j := by
  have h := congrArg (indices u z) he
  rw [indices_short_mul ha,indices_short_mul hc,medium_singleton hi,medium_singleton hj,
    singleton_inj] at h
  subst j
  exact ⟨packet_inj ha hc (mul_right_cancel₀ (index_prime hi).ne_zero he),rfl⟩

end Ideals
end AstraBuchstab

#check AstraBuchstab.exact_small_sieve
#check AstraBuchstab.prime_packet_crossing
#check AstraBuchstab.indices_card_le_log
#print axioms AstraBuchstab.stopped_identity
#print axioms AstraBuchstab.packet_dvd_iff
#print axioms AstraBuchstab.packet_inj
#print axioms AstraBuchstab.indices_packet_mul
#print axioms AstraBuchstab.indices_card_le_log
#print axioms AstraBuchstab.prime_packet_crossing
#print axioms AstraBuchstab.exact_small_sieve
#print axioms AstraBuchstab.indices_short_mul
#print axioms AstraBuchstab.rough_medium_mul
#print axioms AstraBuchstab.short_medium_inj
