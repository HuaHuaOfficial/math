import ReciprocalSums.TraceMatrices.Lift

/-! The three roots are ruled out on the very same companion field. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.IntegerRepresentation ReciprocalSums.TraceDivisibility
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

lemma nonbranch_sample (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Nonbranch (fieldParam χ m) := by
  obtain ⟨-,-,hn,hm⟩ := geom_values s hd hP.out
  refine ⟨hn,hm,?_⟩
  have he : ReciprocalSums.Diophantine.Parity.E p m := ReciprocalSums.Diophantine.Parity.Sq.even (a:=m) (p:=p) h.2.2.2.1
  have hn₁ : ReciprocalSums.Diophantine.Parity.E p (1-m) := ReciprocalSums.Diophantine.Parity.Sq.even (a:=1-m) (p:=p) h.2.2.2.2.1
  have he₁ : ReciprocalSums.Diophantine.Parity.E p (m-1) := by
    simpa only [neg_sub] using (ReciprocalSums.Diophantine.Parity.E.neg p (1-m)).mpr hn₁
  have h₀ : m≠0 := s.gates.1.ne'
  have h₁ : m-1≠0 := sub_ne_zero.mpr s.gates.2.1.ne
  have hc : ReciprocalSums.Diophantine.Parity.E p (m*(m-1)) :=
    (ReciprocalSums.Diophantine.Parity.E.mul_iff hP.out h₀ h₁).mpr (iff_of_true he he₁)
  intro hs
  have ht := (cut_square_even hd hP.out (mul_ne_zero h₀ h₁) hc).mp
    (by simpa [fieldParam] using hs)
  exact (mul_neg_of_pos_of_neg s.gates.1 (sub_neg.mpr s.gates.2.1)).not_ge ht.nonneg

theorem same_rank (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Detect (fieldParam χ m) ↔ RankHere m :=
  (detect_iff (nonbranch_sample s h hd)).trans
    ((ordinate_iff s χ).trans (alive_iff s h hd))

theorem receiver (s : Sample K ε m) {b : ℕ} (hc : CompanionData b m p χ) :
    Detect (fieldParam χ m) ↔ ReciprocalSums.EllipticCurves.Center.Receiver.Test m χ :=
  (same_rank s hc.2.2.1 hc.2.2.2.2.1).trans (test_for_exact_companion s hc).symm

theorem exact_absolute (s : Sample K ε m) {b : ℕ} (hc : CompanionData b m p χ) :
    Detect (fieldParam χ m) ↔ Absolute m χ :=
  (same_rank s hc.2.2.1 hc.2.2.2.2.1).trans (absolute_iff s hc).symm

end ReciprocalSums.TraceMatrices
