import ReciprocalSums.Analysis.Recurrence.Fiber
open ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Terminal
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Source ReciprocalSums.Analysis.Nilmanifolds
open scoped Classical
noncomputable section
namespace ReciprocalSums.RecurrenceGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K R M k d p q Q a b N E x y X Y U V W : ℕ} {ε m : ℚ}
variable {z : ℕ}
open Module

/-- It suffices to bound failures in one auxiliary congruence class per K. -/
def PatchGap : Prop :=
  ∀ K : ℕ, 32 ≤ K → 4 ∣ K →
    ∃ R M k d p q Q E z : ℕ, Plan K R M k d p q Q ∧ E ≠ 0 ∧
      (base d q Q).Coprime E ∧ GoodChart K E z ∧
      ∃ δ : ℚ, 0 < δ ∧ ∀ m ∈ bad K, Fibre K E z m → δ ≤ m

theorem patch_of_gap (h : ReciprocalSums.Analysis.Nilmanifolds.Gap) : PatchGap := by
  intro K hk h4
  obtain ⟨R,M,k,d,p,q,Q,hp,-⟩ := exists_plan hk h4 (by decide : (1:ℕ)≠0) 1 (by decide)
  obtain ⟨δ,hδ,hb⟩ := h K hk h4
  exact ⟨R,M,k,d,p,q,Q,1,0,hp,one_ne_zero,Nat.coprime_one_right _,
    fun r hr hd => (hr.not_dvd_one hd).elim,δ,hδ,fun m hm _ => hb m hm⟩

theorem failure_patch {n : ℕ} (h : Plan (4*(n+5)) R M k d p q Q)
    (hs : PrimeSelectionScaled (4*(n+5))) (hn : ¬ Reciprocal.Solves 5 n)
    (he : 0 < ε) (hE : E ≠ 0) (hcop : (base d q Q).Coprime E)
    (hz : GoodChart (4*(n+5)) E z) :
    ∃ m : ℚ, 0 < m ∧ m < ε ∧ m ∈ bad (4*(n+5)) ∧ Fibre (4*(n+5)) E z m ∧
      finrank ℤ (Points m) = 0 ∧ Nat.card (ReciprocalSums.Selmer.ShaTwo m) = 2 := by
  obtain ⟨m,s,hf⟩ := fibre_selection h hs he hE hcop hz
  have hm : m ∈ bad (4*(n+5)) :=
    ⟨⟨ε,s⟩,fun h => hn (at_sample (N:=n) s ((lift_iff s.gates.2.1.ne).mp h) 5 le_rfl)⟩
  exact ⟨m,s.gates.1,s.gates.2.2.1,hm,hf,bad_rank hm,bad_sha hm⟩

theorem full_patch (geo : PatchGap) (an : ReciprocalSums.PrimesInNumberFields.HighTail) : ReciprocalSums.IntegerRepresentation.Full := by
  apply finish
  intro n hn
  have hk : 32 ≤ 4*(n+5) := by omega
  have h4 : 4 ∣ 4*(n+5) := dvd_mul_right 4 _
  obtain ⟨R,M,k,d,p,q,Q,E,z,h,hE,hcop,hz,ε,he,hb⟩ := geo _ hk h4
  by_contra hn'
  obtain ⟨m,_,hm,hbad,hf,_⟩ := failure_patch h (ReciprocalSums.PrimesInNumberFields.sunSelections an _ hk h4)
    hn' he hE hcop hz
  exact not_le_of_gt hm (hb m hbad hf)

theorem full (geo : PatchGap) (an : StrictInput) : ReciprocalSums.IntegerRepresentation.Full := full_patch geo (high_strict an)
end ReciprocalSums.RecurrenceGap
