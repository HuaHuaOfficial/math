import AstraPrimeNorm

/-! Degree-one prime ideal restriction and the exact smaller-prime fibers of the semiprime term. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraBuchstab

variable {K : Type*} [Field K] [NumberField K]

/-- In degree two the prime ideals that fail the rational primality test are
    exactly scalar prime ideals, each of norm p squared. -/
theorem prime_norm_or_scalar (hK : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : Prime q) :
    (Ideal.absNorm q).Prime ∨
    ∃ p : ℕ, p.Prime ∧ q = Ideal.span ({(p:𝓞 K)} : Set (𝓞 K)) ∧ Ideal.absNorm q = p^2 := by
  let _ : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  obtain ⟨p,f,hf,hpq,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
  have hr : Module.finrank ℤ (𝓞 K) = 2 := (NumberField.RingOfIntegers.rank K).trans hK
  have hle := norm_le_pow_of_mem hp hpq
  rw [hr,hn] at hle
  have hf2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  by_cases h : f = 1
  · left
    rwa [hn,h,pow_one]
  have h2 : f = 2 := by omega
  rw [h2] at hn
  have hd : q ∣ Ideal.span ({(p:𝓞 K)} : Set (𝓞 K)) :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpq)
  obtain ⟨d,hd⟩ := hd
  have he := congrArg Ideal.absNorm hd
  rw [Ideal.absNorm_span_natCast,hr,map_mul,hn] at he
  have h1 : Ideal.absNorm d = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [mul_one,← he]
  rw [Ideal.absNorm_eq_one_iff.mp h1,← Ideal.one_eq_top,mul_one] at hd
  exact Or.inr ⟨p,hp,hd.symm,hn⟩

def highDegree (K : Type*) [Field K] [NumberField K] (B : ℕ) :=
  (box (𝓞 K) B).filter fun q => Prime q ∧ ¬ (Ideal.absNorm q).Prime

theorem highDegree_card (hK : Module.finrank ℚ K = 2) (B : ℕ) :
    (highDegree K B).card ≤ B.sqrt := by
  let d := fun p : ℕ => Ideal.span ({(p:𝓞 K)} : Set (𝓞 K))
  have hs : highDegree K B ⊆ (Icc 1 B.sqrt).image d := by
    intro q hq
    obtain ⟨hb,hp,hn⟩ := mem_filter.mp hq
    obtain ⟨p,hp',he,hm⟩ := (prime_norm_or_scalar hK q hp).resolve_left hn
    have hle := (mem_box.mp hb).2
    rw [hm,pow_two] at hle
    exact mem_image.mpr ⟨p,mem_Icc.mpr ⟨hp'.one_le,Nat.le_sqrt.mpr hle⟩,he.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

def peak {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (insert 0 (s.image f)).max' (insert_nonempty _ _)

theorem le_peak {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ peak s f :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f ha))

theorem peak_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ peak s f :=
  le_max' _ _ (mem_insert_self _ _)

theorem peak_le {α : Type*} {s : Finset α} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ s, f a ≤ C) : peak s f ≤ C := by
  have hm : peak s f ∈ insert 0 (s.image f) := max'_mem _ _
  rcases mem_insert.mp hm with he|hs
  · exact he.le.trans hC
  · obtain ⟨a,ha,he⟩ := mem_image.mp hs
    exact he.ge.trans (h a ha)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

def mass (B : ℕ) (W : Ideal R → ℂ) : ℝ := peak (box R B) (fun x => ‖W x‖)

def degreeOne (B : ℕ) (W : Ideal R → ℂ) : ℂ :=
  ∑ x ∈ box R B, if Prime x ∧ (Ideal.absNorm x).Prime then W x else 0

def semiMass (B z : ℕ) (W : Ideal R → ℂ) : ℝ :=
  ∑ x ∈ box R B, if semi z x then ‖W x‖ else 0

theorem highDegree_sum (hK : Module.finrank ℚ K = 2) (B : ℕ)
    (W : Ideal (𝓞 K) → ℂ) :
    (∑ q ∈ highDegree K B, ‖W q‖) ≤ (B.sqrt:ℝ) * mass B W := by
  have hh : ((highDegree K B).card:ℝ) ≤ B.sqrt := by exact_mod_cast highDegree_card hK B
  calc
    _ ≤ ∑ _q ∈ highDegree K B, mass B W :=
      sum_le_sum fun _ hq => le_peak (fun x => ‖W x‖) (mem_filter.mp hq).1
    _ = ((highDegree K B).card:ℝ) * mass B W := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (peak_nonneg _ _)

theorem degreeOne_error (hK : Module.finrank ℚ K = 2) (B z : ℕ)
    (W : Ideal (𝓞 K) → ℂ) :
    ‖degreeOne B W - target B z W‖ ≤ (B.sqrt:ℝ) * mass B W + semiMass B z W := by
  refine le_trans ?_ (add_le_add (highDegree_sum hK B W) (le_refl _))
  unfold degreeOne target semiMass highDegree
  rw [← sum_sub_distrib,sum_filter,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  unfold mainWeight
  by_cases hp : Prime x <;> by_cases hn : (Ideal.absNorm x).Prime <;>
    by_cases hs : semi z x <;> simp [hp,hn,hs]

def hasPrimeCofactor (p x : Ideal R) : Prop :=
  ∃ q : Ideal R, Prime q ∧ Ideal.absNorm p ≤ Ideal.absNorm q ∧ x = p*q

def fibre (B : ℕ) (W : Ideal R → ℂ) (p : Ideal R) : ℝ :=
  ∑ x ∈ box R B, if hasPrimeCofactor p x then ‖W x‖ else 0

def smaller (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (B z : ℕ) := window R z (B.sqrt+1)

def semiPeak (B z : ℕ) (W : Ideal R → ℂ) : ℝ :=
  peak (smaller R B z) fun p => (Ideal.absNorm p:ℝ) * fibre B W p

theorem fibre_eq_products (B : ℕ) (W : Ideal R → ℂ) (p : Ideal R) (hp : Prime p) :
    fibre B W p = ∑ q ∈ box R B, if Prime q ∧ Ideal.absNorm p ≤ Ideal.absNorm q
      then ‖kernel B W p q‖ else 0 := by
  let S := (box R B).filter fun q => Prime q ∧
      Ideal.absNorm p ≤ Ideal.absNorm q ∧ p*q ∈ box R B
  have he : (∑ q ∈ box R B, if Prime q ∧ Ideal.absNorm p ≤ Ideal.absNorm q
      then ‖kernel B W p q‖ else 0) = ∑ q ∈ S, ‖W (p*q)‖ := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : Prime q <;> by_cases h : Ideal.absNorm p ≤ Ideal.absNorm q <;>
      by_cases hm : p*q ∈ box R B <;> simp [hq,h,hm,kernel]
  rw [fibre,he,← sum_filter]
  symm
  apply sum_bij (fun q _ => p*q)
  · intro q hq
    obtain ⟨_,hq',hle,hm⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm,q,hq',hle,rfl⟩
  · intro q _ q' _ h
    exact mul_left_cancel₀ hp.ne_zero h
  · intro x hx
    obtain ⟨hb,q,hq,hle,rfl⟩ := mem_filter.mp hx
    exact ⟨q,mem_filter.mpr ⟨mem_box_of_dvd hb (dvd_mul_left _ _),hq,hle,hb⟩,rfl⟩
  · intros
    rfl

theorem semi_has_smaller {B z : ℕ} {x : Ideal R} (hx : x ∈ box R B) (hs : semi z x) :
    ∃ p ∈ smaller R B z, hasPrimeCofactor p x := by
  have aux (p q : Ideal R) (hp : Prime p) (hq : Prime q) (hl : z ≤ Ideal.absNorm p)
      (h : Ideal.absNorm p ≤ Ideal.absNorm q) (he : x = p*q) :
      ∃ p ∈ smaller R B z, hasPrimeCofactor p x := by
    have hb := (mem_box.mp hx).2
    rw [he,map_mul] at hb
    have hle := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ h).trans hb)
    exact ⟨p,mem_window.mpr ⟨hp,hl,Nat.lt_succ_iff.mpr hle⟩,q,hq,h,he⟩
  obtain ⟨p,q,hp,hq,hpz,hqz,he⟩ := hs
  rcases le_total (Ideal.absNorm p) (Ideal.absNorm q) with h|h
  · exact aux p q hp hq hpz h he
  · exact aux q p hq hp hqz h (he.trans (mul_comm _ _))

theorem semiMass_le_fibres (B z : ℕ) (W : Ideal R → ℂ) :
    semiMass B z W ≤ ∑ p ∈ smaller R B z, fibre B W p := by
  unfold semiMass fibre
  rw [sum_comm (s:=smaller R B z)]
  apply sum_le_sum
  intro x hx
  have hn (p : Ideal R) (_ : p ∈ smaller R B z) :
      (0:ℝ) ≤ if hasPrimeCofactor p x then ‖W x‖ else 0 := by split <;> simp
  by_cases h : semi z x
  · obtain ⟨p,hp,hx'⟩ := semi_has_smaller hx h
    rw [ite_eq_left h]
    exact le_trans (ite_eq_left hx').ge (single_le_sum hn hp)
  · rw [ite_eq_right h]
    exact sum_nonneg hn

theorem semiMass_le_peak (B z : ℕ) (W : Ideal R → ℂ) :
    semiMass B z W ≤ recip R z (B.sqrt+1) * semiPeak B z W := by
  refine (semiMass_le_fibres B z W).trans ?_
  unfold recip
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_window.mp hp).1
  have h0 : Ideal.absNorm p ≠ 0 := fun he => hp'.ne_zero (Ideal.absNorm_eq_zero_iff.mp he)
  have hpos : (0:ℝ) < Ideal.absNorm p := by exact_mod_cast Nat.pos_of_ne_zero h0
  have h := le_peak (fun q : Ideal R => (Ideal.absNorm q:ℝ) * fibre B W q) hp
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hpos,mul_comm]
  exact h

theorem quadratic_semiMass (hK : Module.finrank ℚ K = 2)
    (B z : ℕ) (W : Ideal (𝓞 K) → ℂ) (T C ε : ℝ)
    (hT : 1 < T) (hC : 1 ≤ C) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/16)
    (hz : T ^ ((1:ℝ)/2 - 2*ε) ≤ z) (hB : ((B.sqrt+1:ℕ):ℝ) ≤ C * T ^ ((1:ℝ)/2)) :
    semiMass B z W ≤ (128/3 * (2*ε + (Real.log 2 + Real.log C)/Real.log T)) *
      semiPeak B z W :=
  (semiMass_le_peak B z W).trans (mul_le_mul_of_nonneg_right
    (quadratic_semiprime_window hK z _ T C ε hT hC hε0 hε hz hB) (peak_nonneg _ _))

/-- The genuine degree-one prime ideal sum, with no analytic smallness assumed for W.
    All four right-hand terms are finite expressions in W. -/
theorem degreeOne_bound (hK : Module.finrank ℚ K = 2)
    (B u z : ℕ) (hu : 1 < u) (huz : u ≤ z) (hzB : z ≤ B)
    (W : Ideal (𝓞 K) → ℂ) (hW : onSupport B z W)
    (T C ε : ℝ) (hT : 1 < T) (hC : 1 ≤ C) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/16)
    (hz : T ^ ((1:ℝ)/2 - 2*ε) ≤ z) (hB : ((B.sqrt+1:ℕ):ℝ) ≤ C * T ^ ((1:ℝ)/2)) :
    ‖degreeOne B W‖ ≤
      (B.sqrt:ℝ) * mass B W +
        (128/3 * (2*ε + (Real.log 2 + Real.log C)/Real.log T)) * semiPeak B z W +
      (2 * typeI B u z W + (2*((B.log2:ℝ)+2)*((B.log2:ℝ)+1)+1) * typeII B u z W) := by
  have h1 := degreeOne_error hK B z W
  have h2 := quadratic_semiMass hK B z W T C ε hT hC hε0 hε hz hB
  have h3 := quadratic_ideal_sieve hK B u z hu huz hzB W hW
  calc
    _ = ‖degreeOne B W - target B z W + target B z W‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1.trans (add_le_add le_rfl h2)) h3)

end AstraBuchstab

#check AstraBuchstab.prime_norm_or_scalar
#check AstraBuchstab.fibre_eq_products
#print AstraBuchstab.semiPeak
#check AstraBuchstab.degreeOne_bound
#print axioms AstraBuchstab.prime_norm_or_scalar
#print axioms AstraBuchstab.highDegree_card
#print axioms AstraBuchstab.degreeOne_error
#print axioms AstraBuchstab.fibre_eq_products
#print axioms AstraBuchstab.semiMass_le_peak
#print axioms AstraBuchstab.quadratic_semiMass
#print axioms AstraBuchstab.degreeOne_bound
