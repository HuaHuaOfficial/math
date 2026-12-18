import AstraDegrees
import AstraTarget

/-! Every term of the genuine ideal fibre comes from one actual element, counted once. -/
noncomputable section
open Finset AstraBuchstab AstraMean.Lattice
open scoped Classical
namespace G5.RootActualFibre

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

theorem element_sum (B : ℕ) (a c : Ideal R) (hc : c≠0) (x : R) (v : ℝ) (hv : 0≤v) :
    (∑ n∈box R B,if hasPrimeCofactor a n ∧ gen x=c*n then v else 0) ≤
      if x∈a then v else 0 := by
  by_cases hex : ∃ n∈box R B,hasPrimeCofactor a n ∧ gen x=c*n
  · obtain ⟨n,hn,ha,hg⟩ := hex
    have hx : x∈a := by
      obtain ⟨q,hq,hle,he⟩ := ha
      have hd : a∣gen x := ⟨c*q,by rw [hg,he];ac_rfl⟩
      exact (Ideal.span_singleton_le_iff_mem a).mp (Ideal.dvd_iff_le.mp hd)
    rw [ite_eq_left hx]
    have hs : (∑ u∈box R B,if hasPrimeCofactor a u ∧ gen x=c*u then v else 0)=v := by
      rw [sum_eq_single_of_mem n hn,ite_eq_left ⟨ha,hg⟩]
      intro u hu hun
      apply ite_eq_right
      intro hh
      exact hun (mul_left_cancel₀ hc (hh.2.symm.trans hg))
    exact hs.le
  · have hz : (∑ n∈box R B,if hasPrimeCofactor a n ∧ gen x=c*n then v else 0)=0 := by
      apply sum_eq_zero
      intro n hn
      exact ite_eq_right (fun hh ↦ hex ⟨n,hn,hh⟩)
    rw [hz]
    split <;> positivity

theorem fibre_le_divisible (B : ℕ) (S : Finset R) (F : R → ℂ)
    (c a : Ideal R) (hc : c≠0) :
    fibre B (targetWeight S F c) a ≤ ∑ x∈S,if x∈a then ‖F x‖ else 0 := by
  unfold fibre
  calc
    _ ≤ ∑ n∈box R B,∑ x∈S,if hasPrimeCofactor a n ∧ gen x=c*n then ‖F x‖ else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases h : hasPrimeCofactor a n
      · have hh := norm_sum_le (S.filter (fun x ↦ gen x=c*n)) F
        simp only [sum_filter] at hh
        simpa only [h,ite_true,true_and,targetWeight,sum_filter] using hh
      · simp [h]
    _ = ∑ x∈S,∑ n∈box R B,if hasPrimeCofactor a n ∧ gen x=c*n then ‖F x‖ else 0 := sum_comm
    _ ≤ _ := sum_le_sum (fun x hx ↦ element_sum B a c hc x ‖F x‖ (norm_nonneg _))

theorem fibre_le_event_count (B : ℕ) (S : Finset R) (F : R → ℂ)
    (c a : Ideal R) (hc : c≠0) (E : R → Prop) (H : ℝ) (hH : 0≤H)
    (hbound : ∀ x∈S,‖F x‖≤H) (hsupport : ∀ x∈S,F x≠0 → E x) :
    fibre B (targetWeight S F c) a ≤ ((S.filter (fun x ↦ x∈a ∧ E x)).card:ℝ)*H := by
  refine (fibre_le_divisible B S F c a hc).trans ?_
  calc
    _ ≤ ∑ x∈S,if x∈a ∧ E x then H else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases hxa : x∈a
      · by_cases hf : F x=0
        · simp only [hf,norm_zero,ite_self]
          split <;> positivity
        · simpa only [hxa,hsupport x hx hf,true_and,ite_true] using hbound x hx
      · simp [hxa]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

def eligible (c a : Ideal R) (x : R) : Prop :=
  ∃ b : Ideal R,Prime b ∧ Ideal.absNorm a≤Ideal.absNorm b ∧ gen x=c*(a*b)

def restrictEligible (c a : Ideal R) (F : R → ℂ) (x : R) :=
  if eligible c a x then F x else 0

theorem fibre_restrict (B : ℕ) (S : Finset R) (F : R → ℂ) (c a : Ideal R) :
    fibre B (targetWeight S F c) a =
      fibre B (targetWeight S (restrictEligible c a F) c) a := by
  unfold fibre
  apply sum_congr rfl
  intro n hn
  by_cases hh : hasPrimeCofactor a n
  · rw [ite_eq_left hh,ite_eq_left hh]
    apply congrArg norm
    apply sum_congr rfl
    intro x hx
    obtain ⟨b,hb,hle,he⟩ := hh
    have hg := (mem_filter.mp hx).2
    have hel : eligible c a x := ⟨b,hb,hle,by rw [← he];exact hg⟩
    simp only [restrictEligible,hel,ite_true]
  · simp only [hh,ite_false]

theorem fibre_le_restricted_count (B : ℕ) (S : Finset R) (F : R → ℂ)
    (c a : Ideal R) (hc : c≠0) (E : R → Prop) (H : ℝ) (hH : 0≤H)
    (hbound : ∀ x∈S,‖F x‖≤H)
    (hsupport : ∀ x∈S,F x≠0 → eligible c a x → E x) :
    fibre B (targetWeight S F c) a ≤ ((S.filter (fun x ↦ x∈a ∧ E x)).card:ℝ)*H := by
  rw [fibre_restrict B S F c a]
  apply fibre_le_event_count B S (restrictEligible c a F) c a hc E H hH
  · intro x hx
    by_cases hel : eligible c a x
    · simpa only [restrictEligible,hel,ite_true] using hbound x hx
    · simpa only [restrictEligible,hel,ite_false,norm_zero] using hH
  · intro x hx hf
    by_cases hel : eligible c a x
    · exact hsupport x hx (by simpa only [restrictEligible,hel,ite_true] using hf) hel
    · simp only [restrictEligible,hel,ite_false,ne_eq,not_true_eq_false] at hf

end G5.RootActualFibre
#print axioms G5.RootActualFibre.element_sum
#print axioms G5.RootActualFibre.fibre_le_divisible
#print axioms G5.RootActualFibre.fibre_le_event_count
#print axioms G5.RootActualFibre.fibre_restrict
#print axioms G5.RootActualFibre.fibre_le_restricted_count
