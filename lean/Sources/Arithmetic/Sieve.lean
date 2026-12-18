import AstraWeight
import AstraOperator

/-!
A finite ideal sieve with an explicit Type I and Type II bound.
There is no analytic estimate assumed, and the two operator norms
on the right refer to the original weight.
-/
open Finset AstraBilinear
open scoped Classical
noncomputable section
namespace AstraBuchstab
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def band (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) : Finset (Ideal R) :=
  (box R (max z (u^2))).filter fun d =>
    u ≤ Ideal.absNorm d ∧ Ideal.absNorm d < max z (u^2)

def typeI (B u z : ℕ) (W : Ideal R → ℂ) : ℝ :=
  ∑ d ∈ box R (u*z), ‖rowTotal B W d‖

def typeII (B u z : ℕ) (W : Ideal R → ℂ) : ℝ :=
  cap (band R u z) (box R B) (kernel B W)

def logCost (n : ℕ) : ℝ := ((n+1).log2:ℝ) + 1

def totalCost (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (B u z : ℕ) : ℝ :=
  (logCost (window R 0 u).card + logCost (window R u z).card) * ((B.log2:ℝ)+1) + 1

theorem middle_mem_band {u z i : ℕ} (hi : i ∈ middles R u z) :
    middle R u z i ∈ band R u z := by
  have hx := mem_range.mp hi
  obtain ⟨hp,hl,hr⟩ := mem_window.mp (atIndex_mem hx)
  have hh := hr.trans_le (le_max_left z (u^2))
  exact mem_filter.mpr ⟨mem_box.mpr ⟨hp.ne_zero,hh.le⟩,hl,hh⟩

theorem packet_mem_band {u z : ℕ} (hu : 1 < u) {a : Finset ℕ} (ha : a ∈ smallSets R u)
    (h : crossing (primeSize R 0 u) u (window R 0 u).card a ≠ 0) :
    packet R 0 u a ∈ band R u z := by
  have hs := mem_powerset.mp ha
  obtain ⟨hl,hr⟩ := prime_packet_crossing hu hs h
  have hh := hr.trans_le (le_max_right z (u^2))
  exact mem_filter.mpr ⟨mem_box.mpr ⟨packet_ne_zero hs,hh.le⟩,hl,hh⟩

theorem short_size {u : ℕ} {a : Finset ℕ} (h : short (primeSize R 0 u) u a ≠ 0) :
    Ideal.absNorm (packet R 0 u a) < u := by
  rw [absNorm_packet]
  by_contra hn
  exact h (ite_eq_right hn)

theorem short_norm (w : ℕ → ℕ) (u : ℕ) (a : Finset ℕ) : ‖short w u a‖ ≤ 1 := by
  unfold short
  split <;> simp

theorem crossing_norm (w : ℕ → ℕ) (u b : ℕ) (a : Finset ℕ) :
    ‖crossing w u b a‖ ≤ 1 := by
  unfold crossing
  split <;> simp

theorem short_bound (B u z : ℕ) (hz : 1 ≤ z) (W : Ideal R → ℂ) :
    ‖shortRows B u W‖ ≤ typeI B u z W := by
  refine linear_bound (smallSets R u) (box R (u*z)) (rowTotal B W)
    (packet R 0 u) ?_ (short (primeSize R 0 u) u) ?_ ?_
  · intro a ha c hc he
    exact packet_inj (mem_powerset.mp ha) (mem_powerset.mp hc) he
  · intro a ha h
    exact mem_box.mpr ⟨packet_ne_zero (mem_powerset.mp ha),
      (short_size h).le.trans (Nat.le_mul_of_pos_right _ hz)⟩
  · exact fun _ _ => short_norm _ _ _

theorem mixed_bound (B u z : ℕ) (W : Ideal R → ℂ) :
    ‖mixedRows B u z W‖ ≤ typeI B u z W := by
  let I := smallSets R u ×ˢ middles R u z
  let d := fun t : Finset ℕ × ℕ => packet R 0 u t.1 * middle R u z t.2
  let r := fun t : Finset ℕ × ℕ => short (primeSize R 0 u) u t.1
  have he : mixedRows B u z W = ∑ t ∈ I, r t * rowTotal B W (d t) := by
    rw [sum_product]
    rfl
  rw [he]
  refine linear_bound I (box R (u*z)) (rowTotal B W) d ?_ r ?_ ?_
  · intro p hp q hq hh
    obtain ⟨ha,hi⟩ := mem_product.mp hp
    obtain ⟨hc,hj⟩ := mem_product.mp hq
    obtain ⟨hac,hij⟩ := short_medium_inj (mem_powerset.mp ha) (mem_powerset.mp hc)
      (mem_range.mp hi) (mem_range.mp hj) hh
    exact Prod.ext hac hij
  · intro t ht h
    obtain ⟨ha,hi⟩ := mem_product.mp ht
    have hs : Ideal.absNorm (packet R 0 u t.1) < u := short_size h
    obtain ⟨hp,_,hl⟩ := mem_window.mp (atIndex_mem (mem_range.mp hi))
    refine mem_box.mpr ⟨mul_ne_zero (packet_ne_zero (mem_powerset.mp ha)) hp.ne_zero,?_⟩
    dsimp [d,middle]
    rw [map_mul]
    exact Nat.mul_le_mul hs.le hl.le
  · exact fun _ _ => short_norm _ _ _

theorem num_le {B u z : ℕ} {m : Ideal R} (hm : m ∈ box R B) :
    ‖num u z m‖ ≤ (B.log2:ℝ) := by
  obtain ⟨hm0,hmB⟩ := mem_box.mp hm
  have hB : B ≠ 0 := by
    intro h
    have hn : Ideal.absNorm m = 0 := by omega
    exact hm0 (Ideal.absNorm_eq_zero_iff.mp hn)
  have hh : (indices u z m).card ≤ B.log2 :=
    (Nat.le_log2 hB).mpr (le_trans
      ((Nat.le_log2 (show Ideal.absNorm m ≠ 0 from
        fun he => hm0 (Ideal.absNorm_eq_zero_iff.mp he))).mp (indices_card_le_log m hm0)) hmB)
  rw [num,Complex.norm_natCast]
  exact_mod_cast hh

omit [Ring.HasFiniteQuotients R] in
theorem sift_le (u : ℕ) (m : Ideal R) : ‖sift u m‖ ≤ 1 := by
  unfold sift
  split <;> simp

theorem crossing_bound (B u z : ℕ) (hu : 1 < u) (W : Ideal R → ℂ) :
    ‖crossingRows B u z W‖ ≤
      logCost (window R 0 u).card * (((B.log2:ℝ)+1) * typeII B u z W) := by
  let b := (window R 0 u).card
  have hi : Set.InjOn (packet R 0 u) ↑(smallSets R u) :=
    fun _ ha _ hc he => packet_inj (mem_powerset.mp ha) (mem_powerset.mp hc) he
  refine bounded_le_comparison (smallSets R u) (band R u z) (box R B) (kernel B W)
    (packet R 0 u) hi (crossing (primeSize R 0 u) u b) (fun m => 1 - num u z m)
    ((B.log2:ℝ)+1) (by positivity) (fun _ ha h => packet_mem_band hu ha h)
    (fun _ _ => crossing_norm _ _ _ _) ?_
    (first b) (fun m => first b (indices 0 u m)) b
    (fun _ ha => first_bound (mem_powerset.mp ha))
    (fun _ _ => first_bound (indices_sub _ _ _))
  intro m hm
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,add_comm]
  exact add_le_add_left (num_le hm) _

theorem medium_bound (B u z : ℕ) (W : Ideal R → ℂ) :
    ‖mediumRows B u z W‖ ≤
      logCost (window R u z).card * (((B.log2:ℝ)+1) * typeII B u z W) + typeII B u z W := by
  let b := (window R u z).card
  let I := middles R u z
  let J := box R B
  let D := band R u z
  let d := middle R u z
  let t := fun m : Ideal R => first b (indices u z m)
  let F := fun i m => (1:ℂ) * (sift u m * num u z m) * kernel B W (d i) m
  let G := fun i m => (1:ℂ) * sift u m * kernel B W (d i) m
  have he : mediumRows B u z W = leSum I J F id t - eqSum I J G id t := by
    unfold mediumRows leSum eqSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    dsimp [F,G,d,t,num,correction,b]
    split_ifs <;> ring
  have hinj : Set.InjOn d ↑I := fun _ hi _ hj h =>
    atIndex_inj (mem_range.mp hi) (mem_range.mp hj) h
  have hd (i) (hi : i ∈ I) : d i ∈ D := middle_mem_band hi
  have hu (i) (hi : i ∈ I) : id i ≤ b := (mem_range.mp hi).le
  have hv (m) (_ : m ∈ J) : t m ≤ b := first_bound (indices_sub u z m)
  have hs (m) (hm : m ∈ J) : ‖sift u m * num u z m‖ ≤ (B.log2:ℝ)+1 := by
    rw [norm_mul]
    have hh : ‖num u z m‖ ≤ (B.log2:ℝ) := num_le hm
    exact (mul_le_of_le_one_left (norm_nonneg _) (sift_le _ _)).trans (hh.trans (by linarith))
  have hF : ‖leSum I J F id t‖ ≤ logCost b * (((B.log2:ℝ)+1) * typeII B u z W) :=
    bounded_le_comparison I D J (kernel B W) d hinj (fun _ => 1)
      (fun m => sift u m * num u z m) _ (by positivity) (fun i hi _ => hd i hi)
      (by intros; simp) hs id t b hu hv
  have hG : ‖eqSum I J G id t‖ ≤ typeII B u z W := by
    have h := bounded_eq_comparison I D J (kernel B W) d hinj hd (fun _ => 1) (sift u)
      1 zero_lt_one (by intros; simp) (fun _ _ => sift_le _ _) id t b hu hv
    rw [one_mul] at h
    exact h
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hF hG)

/-- Compare the prime plus semiprime sum with the two actual finite operator norms.
  The Type I rows have norm at most u z. Type II uses the half-open interval
  [u, max(z,u²)). The only condition on W is its support, besides its domain. -/
theorem finite_ideal_sieve (B u z : ℕ) (hu : 1 < u) (huz : u ≤ z)
    (W : Ideal R → ℂ) (hW : onSupport B z W) :
    ‖target B z W‖ ≤ 2 * typeI B u z W + totalCost R B u z * typeII B u z W := by
  rw [weighted_identity B u z hu huz W hW]
  have hshort := short_bound B u z (hu.le.trans huz) W
  have hmix := mixed_bound B u z W
  have hi : ‖shortRows B u W - mixedRows B u z W‖ ≤ typeI B u z W + typeI B u z W :=
    (norm_sub_le _ _).trans (add_le_add hshort hmix)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hi (crossing_bound B u z hu W)))
    (medium_bound B u z W)).trans ?_)
  unfold totalCost
  exact le_of_eq (by ring)

end AstraBuchstab

#print AstraBuchstab.onSupport
#print AstraBuchstab.typeI
#print AstraBuchstab.typeII
#print AstraBuchstab.totalCost
#check AstraBuchstab.finite_ideal_sieve
#print axioms AstraBuchstab.short_bound
#print axioms AstraBuchstab.mixed_bound
#print axioms AstraBuchstab.crossing_bound
#print axioms AstraBuchstab.medium_bound
#print axioms AstraBuchstab.finite_ideal_sieve
