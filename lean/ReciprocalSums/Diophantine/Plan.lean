import ReciprocalSums.Diophantine.Residue
import ReciprocalSums.PrimeEstimates.PrimeFresh
import ReciprocalSums.PrimeEstimates.PrimeLift

/-! Construct the whole old support and a finite separating family.
    No hypothesis about a supply of new primes or about a sign matrix. -/
namespace ReciprocalSums.Diophantine.Plan
open ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Choice ReciprocalSums.Diophantine.Probe ReciprocalSums.Diophantine.FiveTerm ReciprocalSums.Diophantine.Residue
open scoped NumberTheorySymbols
variable {K R M k d Q q p N E : ℕ}

def old (K : ℕ) : ℕ := 3*5*(K*(K-1)*uniformDelta K)

def good (K M r : ℕ) : Prop :=
  ¬r∣K*(K-1)*uniformDelta K ∧ hasGoodProbeRoot K (2*M) r

def base (d q Q : ℕ) := 2*d*q*Q

structure Plan (K R M k d p q Q : ℕ) : Prop where
  low : 32≤K
  four : 4∣K
  M0 : M≠0
  mK : M∣K
  weight : K=2*M*k
  k2 : 2∣k
  kpow : ∃ n : ℕ, k=2^n
  dOdd : ¬2∣d
  mdiv : M∣d
  hdiv : R*(K-1)∣d
  qprime : q.Prime
  q7 : 7≤q
  qd : ¬q∣d
  qDelta : q∣uniformDelta K
  shift : Shift K R q p
  oldSupport : ∀ r : ℕ, r.Prime → r∣old K → r∣2*d*q
  probes : Probes d Q (good K M)

theorem weights (hk : K≠0) (h4 : 4∣K) :
    ∃ M k : ℕ, monoB K = 2*M ∧ M≠0 ∧ M∣K ∧ ¬2∣M ∧
      K=2*M*k ∧ 2∣k ∧ (∃ n : ℕ, k=2^n) := by
  let n := K.factorization 2
  have h2 : 2≤n := (Nat.prime_two.pow_dvd_iff_le_factorization hk).mp h4
  have hn : 2^n∣K := (Nat.prime_two.pow_dvd_iff_le_factorization hk).mpr le_rfl
  let M := K/2^n
  have he : M*2^n=K := Nat.div_mul_cancel hn
  have hm : M≠0 := fun hz => hk (by rw [← he,hz,zero_mul])
  have hmo : ¬2∣M := by
    intro h
    have hpos := Nat.prime_two.factorization_pos_of_dvd hm h
    unfold M at hpos
    rw [Nat.factorization_div hn,Finsupp.tsub_apply,Nat.factorization_pow_self Nat.prime_two] at hpos
    exact (by change 0<n-n at hpos;omega)
  refine ⟨M,2^(n-1),rfl,hm,⟨_,he.symm⟩,hmo,?_,dvd_pow_self _ (by omega),⟨_,rfl⟩⟩
  calc
    K = M*2^n := he.symm
    _ = M*(2^(n-1)*2^1) := by rw [pow_sub_mul_pow _ (by omega : 1≤n)]
    _ = _ := by ring

/-- The old support may include an arbitrary extra positive product E;
    all common exponents can be increased together before choosing Q. -/
theorem old_modulus (hq : q.Prime) (hk : 32≤K) (s : Shift K R q p)
    (hm : ¬2∣M) (hmq : ¬q∣M) (hE : E≠0) (n : ℕ) (hn : 0<n) :
    ∃ d : ℕ, ¬2∣d ∧ ¬q∣d ∧ M∣d ∧ R*(K-1)∣d ∧
       ∀ r : ℕ, r.Prime → r∣old K*E → r∣2*d*q := by
  let T := (old K*E).primeFactors.filter (fun r => r≠2 ∧ r≠q)
  let w := ∏ r ∈ T, r
  let v := M*(R*(K-1))*w
  have ho : ¬2∣R*(K-1) := by have := s.h8;omega
  have hcop (l : ℕ) (hl : l.Prime) (he : l=2 ∨ l=q) : ¬l∣w := by
    apply hl.coprime_iff_not_dvd.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hrf,h₂,hq'⟩ := Finset.mem_filter.mp hr
    exact (Nat.coprime_primes hl (Nat.mem_primeFactors.mp hrf).1).mpr
      (fun h => he.elim (fun h' => h₂ (h.symm.trans h')) (fun h' => hq' (h.symm.trans h')))
  have hv2 : ¬2∣v := by
    unfold v
    rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨hm,ho⟩,hcop 2 Nat.prime_two (.inl rfl)⟩
  have hvq : ¬q∣v := by
    unfold v
    rw [hq.dvd_mul,hq.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨hmq,s.hq⟩,hcop q hq (.inr rfl)⟩
  have hv := dvd_pow_self v hn.ne'
  refine ⟨v^n,fun h => hv2 (Nat.prime_two.dvd_of_dvd_pow h),
      fun h => hvq (hq.dvd_of_dvd_pow h),
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hv,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hv,?_⟩
  intro r hr hd
  by_cases h₂ : r=2
  · exact h₂.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  by_cases hrq : r=q
  · exact hrq.symm ▸ dvd_mul_left _ _
  have hh : old K*E≠0 := by
    unfold old uniformDelta
    have h9 : 0<K-9 := by omega
    have h25 : 0<K-25 := by omega
    have h1 : 0<K-1 := by omega
    positivity
  have hrt : r ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hh⟩,h₂,hrq⟩
  have hrw : r∣w := Finset.dvd_prod_of_mem (fun a : ℕ => a) hrt
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_trans (dvd_mul_of_dvd_right hrw _) hv) _) _

theorem exists_plan (hk : 32≤K) (h4 : 4∣K) (hE : E≠0) (n : ℕ) (hn : 0<n) :
    ∃ R M k d p q Q : ℕ, Plan K R M k d p q Q ∧
      ∀ r : ℕ, r.Prime → r∣E → r∣2*d*q := by
  obtain ⟨q,hq,hq7,hqOdd,hqk,hfresh⟩ := probes_for_every_uniform_K K hk h4
  obtain ⟨R,p,s⟩ := exists_shift hk h4 hq hq7 hqk
  obtain ⟨M,k,hB,hm0,hmK,hmo,hw,hk2,hkp⟩ := weights (by omega : K≠0) h4
  have hmq : ¬q∣M := fun h => hqk (dvd_mul_of_dvd_left (dvd_trans h hmK) _)
  obtain ⟨d,hdo,hdq,hmd,hhd,hbase⟩ := old_modulus hq hk s hmo hmq hE n hn
  have hdodd : Odd d := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr hdo)
  have hqD : q∣uniformDelta K := by
    by_contra hnq
    rw [Nat.factorization_eq_zero_of_not_dvd hnq,Nat.odd_iff] at hqOdd
    contradiction
  have hf : Fresh d (good K M) := by
    intro u hu _ hud huN m hm
    rw [hB] at hfresh
    exact hfresh d hdodd hdq u hu hud huN m hm
  obtain ⟨Q,probes⟩ := exists_probes (Nat.pos_of_ne_zero (show d≠0 from fun he => hdo (he ▸ dvd_zero _))) hf
  exact ⟨R,M,k,d,p,q,Q,
    ⟨hk,h4,hm0,hmK,hw,hk2,hkp,hdo,hmd,hhd,hq,hq7,hdq,hqD,s,
      fun r hr h => hbase r hr (dvd_mul_of_dvd_left h _),probes⟩,
    fun r hr h => hbase r hr (dvd_mul_of_dvd_right h _)⟩


namespace Plan
variable (h : Plan K R M k d p q Q)
include h

theorem qfree : ¬q∣Q := by
  intro hq
  exact (h.probes.good _ h.qprime hq).1 (dvd_mul_of_dvd_right h.qDelta _)

theorem baseNZ : base d q Q ≠ 0 := by
  have hd : d≠0 := fun he => h.dOdd (he ▸ dvd_zero _)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hd) h.qprime.ne_zero)
    h.probes.free.ne_zero

theorem pfree : p≠q ∧ ¬p∣Q :=
  ⟨fun he => h.shift.hq (he ▸ h.shift.pd),
    coprime_free h.shift.pp h.probes.cop (dvd_trans h.shift.pd h.hdiv)⟩

theorem y : ∃ y₀ : ℕ, ∀ Y : ℕ, Y ≡ y₀ [MOD (base d q Q)^3] → YData K R M d (base d q Q) Y p :=
  y_class h.shift h.baseNZ
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) h.M0 h.mK h.mdiv h.hdiv
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) h.dOdd

theorem k_not {r : ℕ} (hr : r.Prime) (hr₂ : r≠2) : ¬r∣k := by
  obtain ⟨n,he⟩ := h.kpow
  rw [he]
  exact fun hd => hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))

theorem lifted {r : ℕ} [fp : Fact r.Prime] (hr : r∣Q) :
    ∃ z : ℕ, (z:ZMod r)^2-((K:ZMod r)-15)*z+K=0 ∧ IsSquare (-(2:ZMod r)*M*z) ∧
      (r:ℤ)∣integralProbeF K z ∧ ¬(r:ℤ)^2∣integralProbeF K z := by
  obtain ⟨hd,θ,hθ,hs⟩ := h.probes.good _ fp.out hr
  have hδ : ¬r∣uniformDelta K := fun v => hd (dvd_mul_of_dvd_right v _)
  obtain ⟨z,hz,hd1,hd2⟩ := probe_lift_exactly_one K r h.low hδ θ hθ
  refine ⟨z,by rw [hz];exact hθ,?_,hd1,hd2⟩
  rw [hz,neg_mul]
  push_cast at hs
  exact hs

end Plan
end ReciprocalSums.Diophantine.Plan
