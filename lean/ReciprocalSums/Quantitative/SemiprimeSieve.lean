import ReciprocalSums.Quantitative.EulerProducts
import ReciprocalSums.Quantitative.SieveDepth
import ReciprocalSums.Sieve.RootErrorAbsorb
import ReciprocalSums.Sieve.RootSemiPeak

/- Adapted from CrossBounds.lean, with arbitrary arity. -/

/-! The upper sieve is on the image of the same ideal support. No average
over coordinate maps is needed; each prime can have its own permutation. -/
noncomputable section
open scoped BigOperators Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Sieve
open G5.RootSubsetMoment G5.RootAggregateError
open G5.RootTransportMoment (LocalPerm)
set_option autoImplicit false
set_option maxHeartbeats 550000

def count (F : Forms κ) (S : Finset ℕ) (E : LocalPerm) (Y : ℕ) : ℕ :=
  ((G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p∈S,¬bad F E p z)).card

def tail (κ Y Z : ℕ) : ℝ :=
  4*((Y:ℝ)*(⌊(Z:ℝ)^(sieveExponent κ)⌋₊:ℝ)^2+(⌊(Z:ℝ)^(sieveExponent κ)⌋₊:ℝ)^3)

variable {F : Forms κ}

theorem finite_upper (hf : Nondegenerate F) (Y Z : ℕ) (hZ : 2≤Z) (S : Finset ℕ)
    (hS : ∀ p∈S,good F p ∧ p≤Z) (E : LocalPerm) :
    (count F S E Y:ℝ) ≤ 2*(2*(Y:ℝ))^2*productAt F S + tail κ Y Z := by
  let R : ℕ → ℝ := fun d ↦ 4*((Y:ℝ)*d+(d:ℝ)^2)
  have hg : ∀ p∈S,0≤density F p ∧ density F p≤1/2 ∧ density F p≤((κ:ℝ)+3)/(p:ℝ) := by
    intro p hp
    let _ : Fact p.Prime := ⟨(hS p hp).1.1⟩
    exact density_bound F hf (hS p hp).1.2
  have hb := sieve_bounds κ (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) S
    (density F) (Z:ℝ) ((2*(Y:ℝ))^2) R
    (by exact_mod_cast hZ)
    (fun p hp ↦ ⟨(hS p hp).1.1,(cut_low F).trans (hS p hp).1.2.le,by exact_mod_cast (hS p hp).2⟩)
    hg (sq_nonneg _) (by intros;norm_num) (by intros;dsimp [R];positivity)
    (by
      intro T hT _
      simpa only [R,Nat.cast_prod] using subset_moment F E Y T
        (fun p hp ↦ (hS p (hT hp)).1.1))
  have he : (∑ d∈Finset.Icc 1 ⌊(Z:ℝ)^(sieveExponent κ)⌋₊,R d) ≤ tail κ Y Z :=
    polynomial_sum_bound ⌊(Z:ℝ)^(sieveExponent κ)⌋₊ 4 (Y:ℝ) (by norm_num) (by positivity)
  have hc : sifted (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) S=(count F S E Y:ℝ) := by
    simp only [sifted,count,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (hc.symm.trans_le hb.2).trans (add_le_add le_rfl he)

theorem tail_bound (Y Z : ℕ) (hZ : 2≤Z) (hscale : (Z:ℝ)^(4*(sieveExponent κ)) ≤ Y) :
    tail κ Y Z ≤ 8*(Y:ℝ)^2/(Real.log Z)^(κ+1) := by
  have hZ1 : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  have hZ0 : (0:ℝ)≤Z := by positivity
  have hlpos : 0<Real.log Z := Real.log_pos hZ1
  have hlZ : Real.log Z≤(Z:ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<Z)).trans (by linarith)
  let C := sieveExponent κ
  let d : ℝ := (⌊(Z:ℝ)^C⌋₊:ℝ)
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd : d ≤ (Z:ℝ)^C := Nat.floor_le (pow_nonneg hZ0 _)
  have hdH := hd.trans ((pow_le_pow_right₀ hZ1.le (by omega : C ≤ 4*C)).trans hscale)
  have hd3 : d^3 ≤ (Y:ℝ)*d^2 := by
    rw [show d^3 = d*d^2 by ring]
    exact mul_le_mul_of_nonneg_right hdH (sq_nonneg _)
  have hbase : tail κ Y Z ≤ 8*(Y:ℝ)*(Z:ℝ)^(2*C) := by
    calc
      _ ≤ 4*((Y:ℝ)*d^2 + (Y:ℝ)*d^2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hd3) (by norm_num)
      _ = 8*(Y:ℝ)*d^2 := by ring
      _ ≤ 8*(Y:ℝ)*((Z:ℝ)^C)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd0 hd 2) (by positivity)
      _ = _ := by rw [← pow_mul, Nat.mul_comm C 2]
  have hsum : 2*C + (κ+1) ≤ 4*C := by unfold C sieveExponent; omega
  apply (le_div_iff₀ (pow_pos hlpos _)).mpr
  calc
    _ ≤ 8*(Y:ℝ)*(Z:ℝ)^(2*C)*(Z:ℝ)^(κ+1) :=
      mul_le_mul hbase (pow_le_pow_left₀ hlpos.le hlZ _) (by positivity) (by positivity)
    _ = 8*(Y:ℝ)*(Z:ℝ)^(2*C+(κ+1)) := by rw [pow_add _ (2*C), mul_assoc]
    _ ≤ 8*(Y:ℝ)*Y := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hZ1.le hsum).trans hscale) (by positivity)
    _ = 8*(Y:ℝ)^2 := by ring

theorem count_upper (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Y Z : ℕ,Z₀≤Z →
      (Z:ℝ)^(4*(sieveExponent κ))≤Y → ∀ r : ℕ, ∀ E : LocalPerm,
      (count F ((goodPrimes F Z\O)\{r}) E Y:ℝ) ≤
        C*(Y:ℝ)^2/(Real.log Z)^(κ+1) := by
  obtain ⟨C,Z₀,hC,hZ₀,hEuler⟩ := uniform_removed hf O
  refine ⟨8*C+8,max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro Y Z hZ hscale r E
  have hZ2 : 2≤Z := by exact_mod_cast (le_max_left 2 Z₀).trans hZ
  have hS : ∀ p∈((goodPrimes F Z\O)\{r}), good F p ∧ p≤Z := by
    intro p hp
    obtain ⟨hpZ,hgood⟩ := mem_goodPrimes.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact ⟨hgood,hpZ⟩
  have he := hEuler Z ((le_max_right _ _).trans hZ) r
  calc
    _ ≤ 2*(2*(Y:ℝ))^2*productAt F ((goodPrimes F Z\O)\{r}) + tail κ Y Z :=
      finite_upper hf Y Z hZ2 _ hS E
    _ ≤ 2*(2*(Y:ℝ))^2*(C/(Real.log Z)^(κ+1))+8*(Y:ℝ)^2/(Real.log Z)^(κ+1) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (tail_bound (κ:=κ) Y Z hZ2 hscale)
    _ = _ := by ring

end ReciprocalSums.Quantitative.Upper
end

/- Adapted from CrossLift.lean, with arbitrary arity. -/

/-! Transport of the fixed linear forms along ideal divisibility.
Deleting only the prime below the given ideal gives one constant for all
prime ideals and all of their actual element supports. -/
noncomputable section
open scoped BigOperators Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Sieve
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

def actualCount (F : Forms κ) (P : Finset ℕ) (ρ : LocalPerm)
    (a : Ideal R) (S : Finset R) : ℕ :=
  (S.filter (fun x ↦ x∈a ∧ ∀ p∈P,¬bad F ρ p (coord e x))).card

theorem lift_count {j X : ℕ} {a : Ideal R} (h : Shell j a)
    (F : Forms κ) (P : Finset ℕ) (ρ : LocalPerm)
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
      change ∃ j : Slot κ, V F (ρ pp (G5.RootSignedBox.red pp.val (coord e x))).1
        (ρ pp (G5.RootSignedBox.red pp.val (coord e x))).2 j = 0
      rw [← hE pp hp x hxa]
      exact hbp
  · intro x hx y hy he
    exact liftIdeal_inj e h.ne (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 he

theorem sieve_scale {j X Z : ℕ} {a : Ideal R} (h : Shell j a)
    (hsmall : Ideal.absNorm a≤normConstant e*X) (hZ : Z^(8*(sieveExponent κ))≤X) :
    Z^(4*(sieveExponent κ))≤boxWidth e j X := by
  have hh : (Z^(4*(sieveExponent κ))*j)^2≤(widthConstant e*X)^2 := by
    calc
      _ = Z^(8*(sieveExponent κ))*j^2 := by rw [mul_pow,← pow_mul]; congr 1; ring
      _ ≤ X*(normConstant e*X) := Nat.mul_le_mul hZ (h.lo.trans hsmall)
      _ ≤ X*((widthConstant e)^2*X) :=
        Nat.mul_le_mul_left X (Nat.mul_le_mul_right X (width_square e))
      _ = _ := by ring
  exact (Nat.le_div_iff_mul_le h.pos).mpr
    ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hh)

def primeSet (F : Forms κ) (O : Finset ℕ) (Z : ℕ) :=
  goodPrimes F Z \ old e O

omit [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem mem_primeSet {e : ZBasis R} {F : Forms κ} {O : Finset ℕ} {Z p : ℕ} (hp : p∈primeSet e F O Z) :
    p.Prime ∧ p≤Z ∧ p∉O := by
  obtain ⟨hp',ho⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hle,hg⟩ := mem_goodPrimes.mp hp'
  exact ⟨hg.1,hle,fun h ↦ ho (Finset.mem_union_left _ h)⟩

theorem avoids_power {j r f : ℕ} {a : Ideal R} (h : Shell j a)
    (hr : r.Prime) (hN : Ideal.absNorm a=r^f) (F : Forms κ) (O : Finset ℕ) (Z : ℕ) :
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

omit [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem count_mono (F : Forms κ) {P Q : Finset ℕ} (hPQ : Q⊆P)
    (ρ : LocalPerm)
    (a : Ideal R) (S : Finset R) :
    actualCount e F P ρ a S ≤ actualCount e F Q ρ a S := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hxa,hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hxa,fun p hq ↦ hp p (hPQ hq)⟩

theorem actual_upper (F : Forms κ) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      Shell j a → Prime a → Ideal.absNorm a≤normConstant e*X →
      Z₀≤Z → Z^(8*(sieveExponent κ))≤X →
      ∀ ρ : LocalPerm, ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e F (primeSet e F O Z) ρ a S:ℝ) ≤
        C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(κ+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hcount⟩ := count_upper hf (old e O)
  refine ⟨4*(widthConstant e:ℝ)^2*C+1,Z₀,by positivity,hZ₀,?_⟩
  intro j X Z a h ha hsmall hZ hscale ρ S hS
  let _ : a.IsMaximal := (Ideal.isPrime_of_prime ha).isMaximal ha.ne_zero
  obtain ⟨r,f,hf',hra,hr,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow a
  let P := primeSet e F O Z
  obtain ⟨E,hE⟩ := lift_count e h F (P\{r}) ρ S hS (avoids_power e h hr hN F O Z)
  have hscale' : (Z:ℝ)^(4*(sieveExponent κ)) ≤ boxWidth e j X := by
    exact_mod_cast sieve_scale (κ:=κ) e h hsmall hscale
  have hb := hcount (boxWidth e j X) Z hZ hscale' r E
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hl : 0≤(Real.log Z)^(κ+1) := pow_nonneg (Real.log_pos hz).le _
  have hv := width_volume e h (X:=X)
  have hm : actualCount e F P ρ a S ≤ actualCount e F (P\{r}) ρ a S :=
    count_mono e F Finset.sdiff_subset ρ a S
  calc
    _ ≤ (count F (P\{r}) E (boxWidth e j X):ℝ) := by exact_mod_cast hm.trans hE
    _ ≤ C*(boxWidth e j X:ℝ)^2/(Real.log Z)^(κ+1) := hb
    _ ≤ C*(4*(widthConstant e:ℝ)^2*(X:ℝ)^2/(Ideal.absNorm a:ℝ))/(Real.log Z)^(κ+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC.le) hl
    _ = (4*(widthConstant e:ℝ)^2*C)*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(κ+1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by gcongr;linarith

end ReciprocalSums.Quantitative.Upper
end

/- Adapted from CrossPeak.lean, with arbitrary arity. -/

/-! Inverse-norm bound on a single prime-ideal fibre and the simultaneous
smaller-prime bound for the original, unmodified element weight. -/
noncomputable section
open scoped BigOperators Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Sieve
open G5.RootTransportMoment (LocalPerm)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem fibre_upper (F : Forms κ) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B : ℕ,Z₀≤Z → Z^(8*(sieveExponent κ))≤X →
      ∀ a : Ideal R,Prime a → Ideal.absNorm a≤normConstant e*X →
      ∀ ρ : LocalPerm, ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ W : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖W x‖≤H) →
      (∀ x∈S,W x≠0 → G5.RootActualFibre.eligible c a x → ∀ p∈primeSet e F O Z,
        ¬bad F ρ p (coord e x)) →
      fibre B (targetWeight S W c) a ≤
        C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(κ+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := actual_upper e F hf O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B hZ hscale a ha hsmall ρ S hS c hc W H hH hW hsupport
  let P := primeSet e F O Z
  have hshell := shell_of_label ha.ne_zero (rfl : label a=label a)
  have hb := hbound _ X Z a hshell ha hsmall hZ hscale ρ S hS
  have hcount := G5.RootActualFibre.fibre_le_restricted_count B S W c a hc
    (fun x ↦ ∀ p∈P,¬bad F ρ p (coord e x)) H hH hW hsupport
  calc
    _ ≤ (actualCount e F P ρ a S:ℝ)*H := by
      convert hcount using 2
      congr 2
      unfold actualCount
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]
    _ ≤ C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(κ+1))*H :=
      mul_le_mul_of_nonneg_right hb hH
    _ = _ := by ring

theorem original_upper (F : Forms κ) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B z : ℕ,
      B≤normConstant e*X^2 → Z₀≤Z → Z^(8*(sieveExponent κ))≤X →
      ∀ ρ : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ W : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖W x‖≤H) →
      (∀ a∈smaller R B z,∀ x∈S,W x≠0 → G5.RootActualFibre.eligible c a x →
        ∀ p∈primeSet e F O Z,
        ¬bad F ρ p (coord e x)) →
      semiPeak B z (targetWeight S W c) ≤ C*H*(X:ℝ)^2/(Real.log Z)^(κ+1) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := fibre_upper e F hf O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B z hB hZ hscale ρ S hS c hc W H hH hF hsupport
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hlog : 0<(Real.log Z)^(κ+1) := pow_pos (Real.log_pos hz) _
  apply peak_le (by positivity)
  intro a ha
  have hap := (mem_window.mp ha).1
  have hnorm : (0:ℝ)<Ideal.absNorm a := by exact_mod_cast norm_pos hap.ne_zero
  have hb := hbound X Z B hZ hscale a hap (G5.RootSemiPeak.smaller_norm_le e hB ha)
    ρ S hS c hc W H hH hF (hsupport a ha)
  calc
    _ ≤ (Ideal.absNorm a:ℝ)*(C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(κ+1))) :=
      mul_le_mul_of_nonneg_left hb hnorm.le
    _ = _ := by field_simp [ne_of_gt hnorm,ne_of_gt hlog]

end ReciprocalSums.Quantitative.Upper
end
