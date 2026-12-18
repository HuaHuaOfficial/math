import RootIdealGeneralSieve
import RootDeleteNormalization

/-! A fixed sieve set, uniformly for every genuine prime ideal, including inert primes. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootAllPrimeIdealSieve
open AstraMean AstraMean.Lattice AstraBuchstab
open G5.RootCompleteSieve G5.RootNormEuler G5.RootIdealTransport G5.RootPrimeIdealSieve
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem avoids_power {j r f : ℕ} {a : Ideal R} (h : Shell j a)
    (hr : r.Prime) (hN : Ideal.absNorm a=r^f) (K : ℤ) (O : Finset ℕ) (Z : ℕ) :
    ∀ p∈primes e K O Z r,¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a) := by
  intro p hp hd
  obtain ⟨hp',hpr⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpg,hpo⟩ := Finset.mem_sdiff.mp hp'
  have hprime := (mem_goodPrimes.mp hpg).2.1
  have hlarge : normConstant e<p := by
    by_contra! hh
    exact hpo (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  rcases hprime.dvd_mul.mp hd with hd|hd
  · rw [hN] at hd
    have hdiv := hprime.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime hr).mp hdiv with he|he
    · exact hprime.ne_one he
    · exact hpr (Finset.mem_singleton.mpr he)
  · have hn := norm_pos (companion_ne e h.ne)
    have hb := (mem_box.mp (companion_mem e h.ne)).2
    exact (not_le_of_gt hlarge) ((Nat.le_of_dvd hn hd).trans hb)

theorem count_mono (K : ℤ) {P Q : Finset ℕ} (hPQ : Q⊆P)
    (s : ℕ → Finset (Fin 4)) (F : G5.RootTransportMoment.LocalPerm)
    (a : Ideal R) (S : Finset R) :
    actualCount e K P s F a S≤actualCount e K Q s F a S := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hxa,hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hxa,fun p hq ↦ hp p (hPQ hq)⟩

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      Shell j a → Prime a → Ideal.absNorm a≤normConstant e*X →
      Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ F : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e (4*(n+5)) (goodPrimes (4*(n+5):ℤ) Z\old e O) s F a S:ℝ)*
        normalizing (goodPrimes (4*(n+5):ℤ) Z\old e O) s k ≤
      C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := G5.RootIdealGeneralSieve.original_upper e n hn (old e O) 1
  refine ⟨16*C,Z₀,by positivity,hZ₀,?_⟩
  intro j X Z a h ha hsmall hZ hscale k hk s hs F S hS
  let _ : a.IsMaximal := (Ideal.isPrime_of_prime ha).isMaximal ha.ne_zero
  obtain ⟨r,f,hf,hra,hr,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow a
  let P := goodPrimes (4*(n+5):ℤ) Z\old e O
  have hP : ∀ p∈P,2≤p := by
    intro p hp
    have hh := (mem_goodPrimes.mp (Finset.mem_sdiff.mp hp).1).2.1.two_le
    exact hh
  have hb := hbound j X Z a h hsmall hZ hscale {r} (by simp)
    (avoids_power e h hr hN _ O Z) k hk s hs F S hS
  have hW : normalizing P s k≤16*normalizing (P\{r}) s k := by
    simpa only [Finset.card_singleton,pow_one] using
      G5.RootDeleteNormalization.restore_bound P {r} hP s k
  have hW0 : 0≤normalizing (P\{r}) s k :=
    Finset.prod_nonneg (fun p hp ↦
      (G5.RootDeleteNormalization.factor_bound (hP p (Finset.mem_sdiff.mp hp).1) (s p) k).1)
  have hm : (actualCount e (4*(n+5)) P s F a S:ℝ)≤
      (actualCount e (4*(n+5)) (P\{r}) s F a S:ℝ) := by
    exact_mod_cast count_mono e (4*(n+5)) Finset.sdiff_subset s F a S
  calc
    _ ≤ (actualCount e (4*(n+5)) P s F a S:ℝ)*
        (16*normalizing (P\{r}) s k) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ (actualCount e (4*(n+5)) (P\{r}) s F a S:ℝ)*
        (16*normalizing (P\{r}) s k) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) hW0)
    _ = 16*((actualCount e (4*(n+5)) (P\{r}) s F a S:ℝ)*
        normalizing (P\{r}) s k) := by ring
    _ ≤ 16*(C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1))) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end G5.RootAllPrimeIdealSieve
#print axioms G5.RootAllPrimeIdealSieve.avoids_power
#print axioms G5.RootAllPrimeIdealSieve.count_mono
#print axioms G5.RootAllPrimeIdealSieve.original_upper
