import DotsCrossBounds
import RootSemiPeak

/-! Transport of the fixed six-line problem along ideal divisibility.
Deleting only the prime below the given ideal gives one constant for all
prime ideals and all of their actual element supports. -/
noncomputable section
open scoped BigOperators Classical
namespace DotsLift.CrossPeak
open AstraMean AstraMean.Lattice AstraBuchstab
open DotsLift.CrossPrime DotsLift.CrossSieve
open G5.RootTransportMoment (LocalPerm)
open G5.RootIdealTransport (width_volume)
open G5.RootPrimeIdealSieve (old)
open G5.RootIdealScale (width_square)
set_option autoImplicit false
set_option maxHeartbeats 650000

local instance crossLiftPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R]
    (e : ZBasis R)

def actualCount (F : Forms 6) (P : Finset ℕ) (ρ : LocalPerm)
    (a : Ideal R) (S : Finset R) : ℕ :=
  (S.filter (fun x ↦ x∈a ∧ ∀ p∈P,¬bad F ρ p (coord e x))).card

theorem lift_count {j X : ℕ} {a : Ideal R} (h : Shell j a)
    (F : Forms 6) (P : Finset ℕ) (ρ : LocalPerm)
    (S : Finset R) (hS : ∀ x∈S,height (coord e x)≤X)
    (havoid : ∀ p∈P,¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a)) :
    ∃ E : LocalPerm, actualCount e F P ρ a S ≤
      count F P E (boxWidth e j X) := by
  let E : LocalPerm := fun p ↦ if hp : p.val∈P then
      (Classical.choose (exists_liftIdeal_equiv e p.val h.ne (havoid p.val hp))).trans (ρ p)
    else ρ p
  have hE (p : Nat.Primes) (hp : p.val∈P) (x : R) (hx : x∈a) :
      E p (G5.RootSignedBox.red p.val (liftIdeal e a x)) = ρ p (G5.RootSignedBox.red p.val (coord e x)) := by
    simp only [E,dite_eq_left hp,Equiv.trans_apply]
    exact congrArg (ρ p) (Classical.choose_spec (exists_liftIdeal_equiv e p.val h.ne (havoid p.val hp)) x hx)
  refine ⟨E,?_⟩
  unfold actualCount count
  apply Finset.card_le_card_of_injOn (fun x ↦ liftIdeal e a x)
  · intro x hx
    dsimp only
    obtain ⟨hxS,hxa,hbad⟩ := Finset.mem_filter.mp hx
    have hv : height (liftIdeal e a x)≤boxWidth e j X := by
      simpa only [coord_elem] using h.vheight e (hS x hxS) (liftIdeal_spec e h.ne hxa).1
    obtain ⟨hv1,hv2⟩ := max_le_iff.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · intro p hp hb
      obtain ⟨hpp,hbp⟩ := hb
      apply hbad p hp
      refine ⟨hpp,?_⟩
      let pp : Nat.Primes := ⟨p,hpp⟩
      change ∃ j : Slot 6, V F (ρ pp (G5.RootSignedBox.red pp.val (coord e x))).1
        (ρ pp (G5.RootSignedBox.red pp.val (coord e x))).2 j = 0
      rw [← hE pp hp x hxa]
      exact hbp
  · intro x hx y hy he
    exact liftIdeal_inj e h.ne (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 he

theorem sieve_scale {j X Z : ℕ} {a : Ideal R} (h : Shell j a)
    (hsmall : Ideal.absNorm a≤normConstant e*X) (hZ : Z^(8*sieveExponent)≤X) :
    Z^(4*sieveExponent)≤boxWidth e j X := by
  have hh : (Z^(4*sieveExponent)*j)^2≤(widthConstant e*X)^2 := by
    calc
      _ = Z^(8*sieveExponent)*j^2 := by rw [mul_pow,← pow_mul]; congr 1; ring
      _ ≤ X*(normConstant e*X) := Nat.mul_le_mul hZ (h.lo.trans hsmall)
      _ ≤ X*((widthConstant e)^2*X) :=
        Nat.mul_le_mul_left X (Nat.mul_le_mul_right X (width_square e))
      _ = _ := by ring
  exact (Nat.le_div_iff_mul_le h.pos).mpr
    ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hh)

def primeSet (F : Forms 6) (O : Finset ℕ) (Z : ℕ) :=
  goodPrimes F Z \ old e O

theorem mem_primeSet {e : ZBasis R} {F : Forms 6} {O : Finset ℕ} {Z p : ℕ} (hp : p∈primeSet e F O Z) :
    p.Prime ∧ p≤Z ∧ p∉O := by
  obtain ⟨hp',ho⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hle,hg⟩ := mem_goodPrimes.mp hp'
  exact ⟨hg.1,hle,fun h ↦ ho (Finset.mem_union_left _ h)⟩

theorem avoids_power {j r f : ℕ} {a : Ideal R} (h : Shell j a)
    (hr : r.Prime) (hN : Ideal.absNorm a=r^f) (F : Forms 6) (O : Finset ℕ) (Z : ℕ) :
    ∀ p∈primeSet e F O Z \ {r},¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a) := by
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

theorem count_mono (F : Forms 6) {P Q : Finset ℕ} (hPQ : Q⊆P)
    (ρ : LocalPerm)
    (a : Ideal R) (S : Finset R) :
    actualCount e F P ρ a S ≤ actualCount e F Q ρ a S := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hxa,hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hxa,fun p hq ↦ hp p (hPQ hq)⟩

theorem actual_upper (F : Forms 6) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      Shell j a → Prime a → Ideal.absNorm a≤normConstant e*X →
      Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ ρ : LocalPerm, ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e F (primeSet e F O Z) ρ a S:ℝ) ≤
        C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^7) := by
  obtain ⟨C,Z₀,hC,hZ₀,hcount⟩ := count_upper hf (old e O)
  refine ⟨4*(widthConstant e:ℝ)^2*C+1,Z₀,by positivity,hZ₀,?_⟩
  intro j X Z a h ha hsmall hZ hscale ρ S hS
  let _ : a.IsMaximal := (Ideal.isPrime_of_prime ha).isMaximal ha.ne_zero
  obtain ⟨r,f,hf',hra,hr,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow a
  let P := primeSet e F O Z
  obtain ⟨E,hE⟩ := lift_count e h F (P\{r}) ρ S hS (avoids_power e h hr hN F O Z)
  have hscale' : (Z:ℝ)^(4*sieveExponent) ≤ boxWidth e j X := by
    exact_mod_cast sieve_scale e h hsmall hscale
  have hb := hcount (boxWidth e j X) Z hZ hscale' r E
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hl : 0≤(Real.log Z)^7 := pow_nonneg (Real.log_pos hz).le _
  have hv := width_volume e h (X:=X)
  have hm : actualCount e F P ρ a S ≤ actualCount e F (P\{r}) ρ a S :=
    count_mono e F Finset.sdiff_subset ρ a S
  calc
    _ ≤ (count F (P\{r}) E (boxWidth e j X):ℝ) := by exact_mod_cast hm.trans hE
    _ ≤ C*(boxWidth e j X:ℝ)^2/(Real.log Z)^7 := hb
    _ ≤ C*(4*(widthConstant e:ℝ)^2*(X:ℝ)^2/(Ideal.absNorm a:ℝ))/(Real.log Z)^7 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC.le) hl
    _ = (4*(widthConstant e:ℝ)^2*C)*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^7) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by gcongr;linarith

end DotsLift.CrossPeak
#print axioms DotsLift.CrossPeak.mem_primeSet
#print axioms DotsLift.CrossPeak.lift_count
#print axioms DotsLift.CrossPeak.actual_upper
