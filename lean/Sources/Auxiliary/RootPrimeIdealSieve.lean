import RootIdealTransport

/-! A uniform upper sieve on a varying prime-norm ideal, with its norm in the denominator. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootPrimeIdealSieve
open AstraMean AstraMean.Lattice AstraBuchstab
open G5.RootIdealTransport G5.RootNormEuler G5.RootCompleteSieve
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R]
    (e : ZBasis R)

def old (O : Finset ℕ) : Finset ℕ := O∪Finset.range (normConstant e+1)
def primes (K : ℤ) (O : Finset ℕ) (Z r : ℕ) := (goodPrimes K Z\old e O)\{r}

theorem avoids {j : ℕ} {a : Ideal R} (h : Shell j a) (ha : (Ideal.absNorm a).Prime)
    (K : ℤ) (O : Finset ℕ) (Z : ℕ) :
    ∀ p∈primes e K O Z (Ideal.absNorm a),
      ¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a) := by
  intro p hp hd
  obtain ⟨hp',hr⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpg,hpo⟩ := Finset.mem_sdiff.mp hp'
  have hprime := (mem_goodPrimes.mp hpg).2.1
  have hlarge : normConstant e<p := by
    by_contra! hh
    exact hpo (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  rcases hprime.dvd_mul.mp hd with hd|hd
  · rcases (Nat.dvd_prime ha).mp hd with he|he
    · exact hprime.ne_one he
    · exact hr (Finset.mem_singleton.mpr he)
  · have hn := norm_pos (companion_ne e h.ne)
    have hb := (mem_box.mp (companion_mem e h.ne)).2
    exact (not_le_of_gt hlarge) ((Nat.le_of_dvd hn hd).trans hb)

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      ∀ h : Shell j a,(Ideal.absNorm a).Prime → Z₀≤Z →
      (Z:ℝ)^(4*sieveExponent)≤boxWidth e j X →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ F : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e (4*(n+5)) (primes e (4*(n+5)) O Z (Ideal.absNorm a)) s F a S:ℝ)*
        normalizing (primes e (4*(n+5)) O Z (Ideal.absNorm a)) s k ≤
      C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hcount⟩ := G5.RootTransportSieve.original_upper n hn (old e O) 1
  refine ⟨4*(widthConstant e:ℝ)^2*C+1,Z₀,by positivity,hZ₀,?_⟩
  intro j X Z a h ha hZ hscale k hk s hs F S hS
  let P := primes e (4*(n+5)) O Z (Ideal.absNorm a)
  have hgood : ∀ p∈P,AstraLocal.good (4*(n+5)) p := by
    intro p hp
    exact (mem_goodPrimes.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2
  obtain ⟨E,hE⟩ := lift_count e h (4*(n+5)) P s F S hS (avoids e h ha _ O Z)
  have hw : 0≤normalizing P s k := by
    apply Finset.prod_nonneg
    intro p hp
    apply pow_nonneg
    exact (show (0:ℝ)≤1 by norm_num).trans
      (G5.RootNormalization.normalizer_one (by have := (hgood p hp).2.1;omega))
  have hb := hcount (boxWidth e j X) Z hZ hscale {Ideal.absNorm a}
    (by simp) k hk s hs E
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hl : 0≤(Real.log Z)^(k+1) := pow_nonneg (Real.log_pos hz).le _
  have hv := width_volume e h (X:=X)
  have hE' : (actualCount e (4*(n+5)) P s F a S:ℝ)≤
      (G5.RootTransportSieve.count (4*(n+5)) P s E (boxWidth e j X):ℝ) := by exact_mod_cast hE
  calc
    _ ≤ (G5.RootTransportSieve.count (4*(n+5)) P s E (boxWidth e j X):ℝ)*normalizing P s k :=
      mul_le_mul_of_nonneg_right hE' hw
    _ ≤ C*(boxWidth e j X:ℝ)^2/(Real.log Z)^(k+1) := hb
    _ ≤ C*(4*(widthConstant e:ℝ)^2*(X:ℝ)^2/(Ideal.absNorm a:ℝ))/(Real.log Z)^(k+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC.le) hl
    _ = (4*(widthConstant e:ℝ)^2*C)*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by gcongr;linarith

end G5.RootPrimeIdealSieve
#print axioms G5.RootPrimeIdealSieve.avoids
#print axioms G5.RootPrimeIdealSieve.original_upper
