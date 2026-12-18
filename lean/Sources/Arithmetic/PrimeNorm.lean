import AstraSieve

/-!
Counting prime ideals and estimating their logarithmic mass, using the
rational Chebyshev bound. This applies to every ring of integers.
-/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraBuchstab

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R]

/-- The rational prime p and the norm lower bound p ≤ Nq are kept together. -/
def overSet (s : Finset (Ideal R)) (p : ℕ) :=
  s.filter fun q => (p:R) ∈ q ∧ p ≤ Ideal.absNorm q

omit [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem mem_overSet {s : Finset (Ideal R)} {q : Ideal R} {p : ℕ} :
    q ∈ overSet s p ↔ q ∈ s ∧ (p:R) ∈ q ∧ p ≤ Ideal.absNorm q := mem_filter

omit [Ring.HasFiniteQuotients R] in
theorem overSet_card (s : Finset (Ideal R)) (hs : ∀ q ∈ s, Prime q) {p : ℕ} (hp : p.Prime) :
    (overSet s p).card ≤ Module.finrank ℤ R := by
  let T := overSet s p
  have hd : (∏ q ∈ T, q) ∣ Ideal.span ({(p:R)}:Set R) := by
    apply prod_primes_dvd
    · exact fun q hq => hs q (mem_overSet.mp hq).1
    · exact fun q hq => Ideal.dvd_iff_le.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr (mem_overSet.mp hq).2.1)
  have hv := map_dvd Ideal.absNorm hd
  rw [Ideal.absNorm_span_natCast,map_prod] at hv
  have hu := Nat.le_of_dvd (pow_pos hp.pos _) hv
  have hl : p ^ T.card ≤ ∏ q ∈ T, Ideal.absNorm q := by
    rw [← prod_const]
    exact prod_le_prod (fun _ hq => (mem_overSet.mp hq).2.2)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hl.trans hu)

omit [Ring.HasFiniteQuotients R] in
theorem norm_le_pow_of_mem {q : Ideal R} {p : ℕ} (hp : p.Prime) (hq : (p:R) ∈ q) :
    Ideal.absNorm q ≤ p ^ Module.finrank ℤ R := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem q).mpr hq)
  rw [Ideal.absNorm_span_natCast] at hd
  exact Nat.le_of_dvd (pow_pos hp.pos _) hd

theorem window_over {u z : ℕ} {q : Ideal R} (hq : q ∈ window R u z) :
    ∃ p ∈ z.primesBelow, q ∈ overSet (window R u z) p := by
  obtain ⟨hp,_,hl⟩ := mem_window.mp hq
  let _ : q.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨p,f,hf,hpq,hpr,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
  have hle : p ≤ Ideal.absNorm q := by
    rw [hn]
    exact Nat.le_self_pow (by omega : f ≠ 0) _
  exact ⟨p,Nat.mem_primesBelow.mpr ⟨hle.trans_lt hl,hpr⟩,mem_overSet.mpr ⟨hq,hpq,hle⟩⟩

theorem window_card (u z : ℕ) :
    (window R u z).card ≤ Module.finrank ℤ R * z := by
  let s := window R u z
  have hh : s ⊆ z.primesBelow.biUnion (overSet s) := by
    intro q hq
    exact mem_biUnion.mpr (window_over hq)
  have hp : z.primesBelow ⊆ range z :=
    fun _ h => mem_range.mpr (Nat.mem_primesBelow.mp h).1
  calc
    _ ≤ _ := (card_le_card hh).trans card_biUnion_le
    _ ≤ ∑ _p ∈ z.primesBelow, Module.finrank ℤ R :=
      sum_le_sum fun _ h => overSet_card s (fun _ hq => (mem_window.mp hq).1)
        (Nat.mem_primesBelow.mp h).2
    _ = Module.finrank ℤ R * z.primesBelow.card := by
      rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card hp).trans (card_range z).le)

theorem logCost_le_log2 (B M : ℕ) (h : M ≤ 2*B) :
    logCost M ≤ (B.log2:ℝ) + 2 := by
  have hs : M+1 < 2^((B.log2+1)+1) := by
    rw [pow_succ]
    have hB : B < 2^(B.log2+1) := Nat.lt_log2_self
    omega
  have hl : (M+1).log2 ≤ B.log2+1 := Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hs)
  have hr : ((M+1).log2:ℝ) ≤ (B.log2:ℝ)+1 := by exact_mod_cast hl
  unfold logCost
  linarith

theorem quadratic_cost {B u z : ℕ} (huz : u ≤ z) (hz : z ≤ B)
    (hr : Module.finrank ℤ R = 2) :
    totalCost R B u z ≤ 2*((B.log2:ℝ)+2)*((B.log2:ℝ)+1)+1 := by
  have ha := window_card (R:=R) 0 u
  have hb := window_card (R:=R) u z
  rw [hr] at ha hb
  have h1 := logCost_le_log2 B _ (ha.trans (Nat.mul_le_mul_left _ (huz.trans hz)))
  have h2 := logCost_le_log2 B _ (hb.trans (Nat.mul_le_mul_left _ hz))
  unfold totalCost
  have h' := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity : 0 ≤ (B.log2:ℝ)+1)
  linarith

theorem quadratic_ideal_sieve {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (B u z : ℕ) (hu : 1 < u) (huz : u ≤ z)
    (hz : z ≤ B) (W : Ideal (𝓞 K) → ℂ) (hW : onSupport B z W) :
    ‖target B z W‖ ≤ 2 * typeI B u z W +
      (2*((B.log2:ℝ)+2)*((B.log2:ℝ)+1)+1) * typeII B u z W := by
  have hr : Module.finrank ℤ (𝓞 K) = 2 := (NumberField.RingOfIntegers.rank K).trans hK
  have hnon : 0 ≤ typeII B u z W := AstraBilinear.cap_nonneg _ _ _
  exact (finite_ideal_sieve B u z hu huz W hW).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (quadratic_cost huz hz hr) hnon))

/-- Rational Chebyshev implies a uniform bound for the prime ideal log mass. -/
theorem ideal_theta_le (u z : ℕ) :
    (∑ q ∈ window R u z, Real.log (Ideal.absNorm q)) ≤
      (Module.finrank ℤ R:ℝ)^2 * (Real.log 4 * z) := by
  let s := window R u z
  let N := (Module.finrank ℤ R:ℝ)
  let F : Ideal R → ℕ → ℝ := fun q p =>
    if q ∈ overSet s p then N * Real.log p else 0
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hpos (q p) (_ : p ∈ z.primesLE) : 0 ≤ F q p := by
    unfold F
    split
    · exact mul_nonneg hN (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hq (q : Ideal R) (hq : q ∈ s) :
      Real.log (Ideal.absNorm q) ≤ ∑ p ∈ z.primesLE, F q p := by
    obtain ⟨p,hp,ho⟩ := window_over hq
    obtain ⟨hpz,hpr⟩ := Nat.mem_primesBelow.mp hp
    have hle := norm_le_pow_of_mem hpr (mem_overSet.mp ho).2.1
    have hlo : 0 < Ideal.absNorm q := hpr.pos.trans_le (mem_overSet.mp ho).2.2
    have hl : (Ideal.absNorm q:ℝ) ≤ (p:ℝ)^Module.finrank ℤ R := by exact_mod_cast hle
    have hlg := Real.log_le_log (by exact_mod_cast hlo) hl
    rw [Real.log_pow] at hlg
    refine le_trans ?_ (single_le_sum (hpos q) (Nat.mem_primesLE.mpr ⟨hpz.le,hpr⟩))
    have hm : q ∈ overSet s p := ho
    simp only [F,ite_eq_left hm]
    exact hlg
  have hp (p : ℕ) (hp : p ∈ z.primesLE) :
      (∑ q ∈ s, F q p) ≤ N^2 * Real.log p := by
    have hc := overSet_card s (fun _ h => (mem_window.mp h).1) (Nat.mem_primesLE.mp hp).2
    have hcr : ((overSet s p).card:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hc
    have he : s.filter (fun q => q ∈ overSet s p) = overSet s p := by
      ext q
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => (mem_overSet.mp h).1
    unfold F
    rw [← sum_filter (fun q => q ∈ overSet s p) (fun _ => N * Real.log p),
      he,sum_const,nsmul_eq_mul,pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_right hcr (mul_nonneg hN (Real.log_natCast_nonneg _))
  calc
    _ ≤ ∑ q ∈ s, ∑ p ∈ z.primesLE, F q p := sum_le_sum hq
    _ = ∑ p ∈ z.primesLE, ∑ q ∈ s, F q p := sum_comm
    _ ≤ ∑ p ∈ z.primesLE, N^2 * Real.log p := sum_le_sum hp
    _ = N^2 * Chebyshev.theta z := by rw [← mul_sum,Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) (sq_nonneg N)

def recip (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (u z : ℕ) : ℝ :=
  ∑ q ∈ window R u z, (1:ℝ) / Ideal.absNorm q

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem recip_zero {u z : ℕ} (h : z ≤ u) : recip R u z = 0 := by
  unfold recip
  apply sum_eq_zero
  intro q hq
  obtain ⟨_,hl,hr⟩ := mem_window.mp hq
  omega

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem recip_split {u v z : ℕ} (hu : u ≤ v) (hv : v ≤ z) :
    recip R u z = recip R u v + recip R v z := by
  have he : window R u z = window R u v ∪ window R v z := by
    ext q
    rw [mem_union,mem_window,mem_window,mem_window]
    constructor
    · rintro ⟨hp,hl,hr⟩
      rcases lt_or_ge (Ideal.absNorm q) v with h|h
      · exact Or.inl ⟨hp,hl,h⟩
      · exact Or.inr ⟨hp,h,hr⟩
    · rintro (⟨hp,hl,hr⟩|⟨hp,hl,hr⟩)
      · exact ⟨hp,hl,hr.trans_le hv⟩
      · exact ⟨hp,hu.trans hl,hr⟩
  have hd : Disjoint (window R u v) (window R v z) := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact (mem_window.mp hq).2.2.not_ge (mem_window.mp hq').2.1
  unfold recip
  rw [he,sum_union hd]

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem recip_mono (u : ℕ) {z t : ℕ} (h : z ≤ t) : recip R u z ≤ recip R u t := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hp,hl,hr⟩ := mem_window.mp hq
    exact mem_window.mpr ⟨hp,hl,hr.trans_le h⟩
  · intros
    positivity

theorem recip_double (u : ℕ) (hu : 1 < u) :
    recip R u (u*2) ≤ 2*(Module.finrank ℤ R:ℝ)^2 * Real.log 4 / Real.log u := by
  have hur : (1:ℝ) < u := by exact_mod_cast hu
  have hp : (0:ℝ) < u := by linarith
  apply (le_div_iff₀ (Real.log_pos hur)).mpr
  unfold recip
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ window R u (u*2), Real.log (Ideal.absNorm q) / u := by
      apply sum_le_sum
      intro q hq
      have hn : (u:ℝ) ≤ Ideal.absNorm q := by exact_mod_cast (mem_window.mp hq).2.1
      rw [one_div,inv_mul_eq_div]
      exact div_le_div₀ (Real.log_natCast_nonneg _) (Real.log_le_log hp hn) hp hn
    _ = (∑ q ∈ window R u (u*2), Real.log (Ideal.absNorm q)) / u := by rw [sum_div]
    _ ≤ (Module.finrank ℤ R:ℝ)^2 * (Real.log 4 * ((u*2:ℕ):ℝ)) / u :=
      div_le_div_of_nonneg_right (ideal_theta_le _ _) hp.le
    _ = _ := by
      push_cast
      field_simp

theorem recip_dyadic (u : ℕ) (hu : 1 < u) (k : ℕ) :
    recip R u (u*2^k) ≤ (k:ℝ) * (2*(Module.finrank ℤ R:ℝ)^2 * Real.log 4 / Real.log u) := by
  induction k with
  | zero => simp [recip_zero]
  | succ k ih =>
    have hle : u ≤ u*2^k := Nat.le_mul_of_pos_right _ (by positivity)
    have hlo : (1:ℝ) < u := by exact_mod_cast hu
    have hl : Real.log (u:ℝ) ≤ Real.log ((u*2^k:ℕ):ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hle)
    rw [pow_succ,← mul_assoc,recip_split hle (Nat.le_mul_of_pos_right _ (by decide : 0<2)),
      Nat.cast_succ,add_mul,one_mul]
    refine add_le_add ih ((recip_double _ (hu.trans_le hle)).trans ?_)
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (Real.log_pos hlo) hl

theorem quadratic_reciprocal {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (u z : ℕ) (hu : 1 < u) (huz : u ≤ z) :
    recip (𝓞 K) u z ≤ 16 * (Real.log 2 + Real.log z - Real.log u) / Real.log u := by
  let k := (z/u).log2 + 1
  have hr : Module.finrank ℤ (𝓞 K) = 2 := (NumberField.RingOfIntegers.rank K).trans hK
  have hu0 : 0 < u := by omega
  have hu1 : (1:ℝ) < u := by exact_mod_cast hu
  have huR : (0:ℝ) < u := by linarith
  have hhi : z < u * 2 ^ k := by
    have h : z/u < 2 ^ k := Nat.lt_log2_self
    exact (Nat.lt_mul_div_succ z hu0).trans_le (Nat.mul_le_mul_left _ h)
  have hlo : u * 2 ^ (z/u).log2 ≤ z := by
    have h : 0 < z/u := (Nat.div_pos huz hu0)
    exact (Nat.mul_le_mul_left u ((Nat.le_log2 h.ne').mp le_rfl)).trans (Nat.mul_div_le z u)
  have hl : (u:ℝ) * 2 ^ (z/u).log2 ≤ (z:ℝ) := by exact_mod_cast hlo
  have hk : (k:ℝ) * Real.log 2 ≤ Real.log 2 + Real.log z - Real.log u := by
    have he := Real.log_le_log (by positivity) hl
    rw [Real.log_mul huR.ne' (by positivity),Real.log_pow] at he
    unfold k
    push_cast
    linarith
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_pos hu1
  refine (recip_mono u hhi.le).trans ((recip_dyadic u hu k).trans ?_)
  rw [hr,h4]
  norm_num
  field_simp
  linarith

/-- Normalized reciprocal mass of the smaller prime ideal. The constant is independent
    of epsilon and of any logarithmic Cramér cutoff. -/
theorem quadratic_semiprime_window {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (u z : ℕ) (T C ε : ℝ)
    (hT : 1 < T) (hC : 1 ≤ C) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/16)
    (hu : T ^ ((1:ℝ)/2 - 2*ε) ≤ u) (hz : (z:ℝ) ≤ C * T ^ ((1:ℝ)/2)) :
    recip (𝓞 K) u z ≤ 128/3 * (2*ε + (Real.log 2 + Real.log C)/Real.log T) := by
  have hT0 : 0 < T := by linarith
  have hC0 : 0 < C := by linarith
  have ht := Real.log_pos hT
  have hc := Real.log_nonneg hC
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu1 : (1:ℝ) < u :=
    lt_of_lt_of_le (Real.one_lt_rpow hT (by linarith)) hu
  have huN : 1 < u := by exact_mod_cast hu1
  by_cases h : u ≤ z
  · have hL := Real.log_le_log (by positivity) hu
    rw [Real.log_rpow hT0] at hL
    have hZ : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hU := Real.log_le_log hZ hz
    rw [Real.log_mul hC0.ne' (by positivity),Real.log_rpow hT0] at hU
    have hlo : 3/8 * Real.log T ≤ Real.log u := by
      nlinarith [mul_nonneg (show 0 ≤ 1/16 - ε by linarith) ht.le]
    refine (quadratic_reciprocal hK u z huN h).trans ?_
    calc
      _ ≤ 16 * (Real.log 2 + Real.log C + 2*ε*Real.log T) / (3/8 * Real.log T) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hlo
        linarith
      _ = _ := by field_simp; ring
  · rw [recip_zero (le_of_not_ge h)]
    positivity

end AstraBuchstab

#check AstraBuchstab.quadratic_ideal_sieve
#check AstraBuchstab.ideal_theta_le
#check AstraBuchstab.quadratic_reciprocal
#check AstraBuchstab.quadratic_semiprime_window
#print axioms AstraBuchstab.overSet_card
#print axioms AstraBuchstab.window_card
#print axioms AstraBuchstab.quadratic_ideal_sieve
#print axioms AstraBuchstab.ideal_theta_le
#print axioms AstraBuchstab.recip_double
#print axioms AstraBuchstab.recip_dyadic
#print axioms AstraBuchstab.quadratic_reciprocal
#print axioms AstraBuchstab.quadratic_semiprime_window
