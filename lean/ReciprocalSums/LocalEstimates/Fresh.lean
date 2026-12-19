import ReciprocalSums.DescentCohomology.CTOverflow

/-! On the same two analytic rows before and after deletion, the
index of the flipped fresh row may be used twice. The opposite
Euler ledger is recovered by honest cancellation, not postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Ink.Settle
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open IsLocalRing Filter
open scoped Classical Matrix
local notation "O" => ℤ_[2]
local notation "S" => Sheet O

variable {n d j:ℕ}
variable (h₂:(2:O)∈maximalIdeal O)

def rev {a:ℕ} (P:I a→Tape) : I a→Tape:=fun i=>turn (P (-i))

theorem rev_rev {a:ℕ} (P:I a→Tape) : rev (rev P)=P:=by
  funext i
  simp only [rev,neg_neg,turn_turn]

theorem back {U V:S}
    (hv:testMap (test PowerSeries.X n) U ∣ testMap (test PowerSeries.X n) V) :
    live h₂ n U ∣ live h₂ n V:=by
  have hz:live h₂ n (test PowerSeries.X n)=0:=by
    change bounded _ (PowerSeries.map (specialize h₂ n)
        (swapVars O (test PowerSeries.X n)))=0
    rw [swap_test,PowerSeries.map_C,(specialize_kernel h₂ n _).mpr (dvd_refl _),
      map_zero,map_zero]
  have hu:IsUnit (live h₂ n 2):=by
    change IsUnit (bounded _ (tame (specialize h₂ n) 2))
    rw [map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨k,a,b,hb⟩:=clear_test hv
  apply (hu.pow k).dvd_mul_left.mp
  rw [←map_pow,←map_mul,hb,map_add,map_mul,hz,zero_mul,zero_add,map_mul]
  exact dvd_mul_right _ _

theorem reverse_link {P R:I (n+1)→Tape} {D:S}
    (hp:live h₂ n (stamp (rev P)) ∣ live h₂ n (D * stamp (rev R))) :
    live h₂ n (stamp P) ∣ live h₂ n (skew D * stamp R) := by
  have h:=skew_divides (n:=n) (A:=stamp (rev P)) (B:=D*stamp (rev R))
    (test_of_tame _ (specialize_surj h₂ n) (specialize_kernel h₂ n) hp)
  rw [map_mul skew,map_mul,skew_stamp,skew_stamp] at h
  change testMap (test PowerSeries.X n) (stamp (rev (rev P))) ∣
    testMap (test PowerSeries.X n) (skew D) *
    testMap (test PowerSeries.X n) (stamp (rev (rev R))) at h
  rw [rev_rev,rev_rev,←map_mul] at h
  exact back h₂ h

theorem charged_price {P R:I (n+1)→Tape} {E₁ E₂:ArithmeticFiber n} {B:S}
    (hx:live h₂ n (stamp P)≠0)
    (hp:Associated (E₁*live h₂ n (stamp R)) (live h₂ n (stamp P)))
    (hm:Associated (E₂*live h₂ n (stamp (rev R))) (live h₂ n (stamp (rev P))))
    (h:live h₂ n B ∣ (live h₂ n (stamp (rev R)))^2 * (E₁*E₂)) :
    Price h₂ n B (stamp (rev P)) := by
  obtain ⟨hd,_,_⟩:=fiber_arithmetic two_adic_irreducible n
  obtain ⟨D,hD⟩:=representative_up_to_unit h₂ E₂
  have hR:live h₂ n (stamp R)≠0:=right_ne_zero_of_mul (hp.ne_zero_iff.mpr hx)
  have hcut:live h₂ n (stamp (rev P)) ∣ live h₂ n (D * stamp (rev R)):=by
    rw [map_mul]
    exact hm.symm.dvd.trans (mul_dvd_mul hD.symm.dvd (dvd_refl _))
  have hv: E₁ ∣ live h₂ n (skew D):=by
    have htr:=hp.dvd.trans (reverse_link h₂ hcut)
    rw [map_mul] at htr
    obtain ⟨q,hq⟩:=htr
    exact ⟨q,mul_right_cancel₀ hR (hq.trans (mul_right_comm _ _ _))⟩
  refine ⟨D,stamp (rev R),?_,?_⟩
  · change live h₂ n B ∣ live h₂ n (D*skew D*stamp (rev R)^2)
    rw [map_mul,map_mul,map_pow,mul_comm]
    rw [mul_comm E₁] at h
    exact h.trans (mul_dvd_mul (dvd_refl _) (mul_dvd_mul hD.symm.dvd hv))
  · change live h₂ n (D*stamp (rev R)) ∣ live h₂ n (stamp (rev P))
    rw [map_mul]
    exact (mul_dvd_mul hD.dvd (dvd_refl _)).trans hm.dvd

theorem missing {L:Mat d} {F:S}
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    (he:↑j≤edgeOrder (edge L.det)) (hw:edgeOrder (edge F)=↑j)
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff L.det))≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    ∀ᶠ n in (atTop:Filter ℕ), ∀P R:I (n+1)→Tape, ∀E₁ E₂:ArithmeticFiber n,
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (stamp P)*sampleAt h₂ n (stamp (rev P))) →
      Associated (E₁*live h₂ n (stamp R)) (live h₂ n (stamp P)) →
      Associated (E₂*live h₂ n (stamp (rev R))) (live h₂ n (stamp (rev P))) →
      ¬live h₂ n L.det ∣ (live h₂ n (stamp (rev R)))^2 * (E₁*E₂) := by
  filter_upwards [Watch.failed_test h₂ hl he hw hne] with n ht
  intro P R E₁ E₂ hA hp hm hx
  have hn:=hA.ne_zero_iff.mp ht.1
  have hX:live h₂ n (stamp P)≠0:=left_ne_zero_of_mul hn
  refine ht.2 (rev P) ?_ (charged_price h₂ hX hp hm hx)
  change Associated (sampleAt h₂ n F)
    (sampleAt h₂ n (stamp (rev P))*sampleAt h₂ n (stamp (rev (rev P))))
  rw [rev_rev,mul_comm]
  exact hA

theorem select {L:Mat d} {F:S}
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L.det)≠0)
    (he:↑j≤edgeOrder (edge L.det)) (hw:edgeOrder (edge F)=↑j)
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff L.det))≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    ∀ᶠ n in (atTop:Filter ℕ), ∀P R:I (n+1)→Tape, ∀E₁ E₂:ArithmeticFiber n,
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (stamp P)*sampleAt h₂ n (stamp (rev P))) →
      Associated (E₁*live h₂ n (stamp R)) (live h₂ n (stamp P)) →
      Associated (E₂*live h₂ n (stamp (rev R))) (live h₂ n (stamp (rev P))) →
      let Z:=live h₂ n (stamp (rev R))
      Z^2≠0 ∧ E₁*E₂≠0 ∧ ∃p:ArithmeticFiber n, Prime p ∧ (Ideal.span {p}).height=1 ∧
        multiplicity p (Z^2) + multiplicity p (E₁*E₂) < multiplicity p (sampleAt h₂ n L.det):=by
  filter_upwards [missing h₂ hl he hw hne] with n ht
  intro P R E₁ E₂ hA hp hm Z
  have hbad:¬live h₂ n L.det ∣ Z^2*(E₁*E₂):=ht P R E₁ E₂ hA hp hm
  have ha:live h₂ n L.det≠0:=sample_ne two_adic_irreducible n hl
  obtain ⟨hd,hf,hu⟩:=fiber_arithmetic two_adic_irreducible n
  have hx:Z^2*(E₁*E₂)≠0:=fun h=>hbad (by rw [h];exact dvd_zero _)
  have h:=mul_ne_zero_iff.mp hx
  refine ⟨h.1,h.2,?_⟩
  by_contra hn
  apply hbad
  apply (UniqueFactorizationMonoid.dvd_iff_multiplicity_le ha hx).mpr
  intro p hp
  rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hx)]
  exact le_of_not_gt fun hlt=>hn ⟨p,hp,
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit,hlt⟩

end ReciprocalSums.DescentCohomology.Ink.Settle
end
