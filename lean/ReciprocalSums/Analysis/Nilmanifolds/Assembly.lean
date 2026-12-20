import ReciprocalSums.Analysis.Nilmanifolds.Finish
import ReciprocalSums.Analysis.Nilmanifolds.StrictJoin
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Source Module
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false

theorem bad_sha {K : ℕ} {m : ℚ} (h : m ∈ bad K) :
    Nat.card (ReciprocalSums.Selmer.ShaTwo m) = 2 := by
  obtain ⟨ε,s⟩ := h.1
  obtain ⟨hp,hl,_,_,_,_,_,_,h8,_⟩ := s.gates
  exact (ReciprocalSums.Selmer.actual_rank_zero_iff hp.ne' hl.ne h8).mp (bad_rank h)

def Gap : Prop :=
  ∀ K : ℕ, 32 ≤ K → 4 ∣ K → ∃ δ : ℚ, 0 < δ ∧ ∀ m ∈ bad K, δ ≤ m

theorem gap_of_finite (h : FiniteFailures) : Gap := by
  intro K hk h4
  have hf := h K hk h4
  by_cases hn : (bad K).Nonempty
  · obtain ⟨m,hm,hmin⟩ := hf.toFinset.exists_min_image id
      (by obtain ⟨x,hx⟩ := hn; exact ⟨x,hf.mem_toFinset.mpr hx⟩)
    obtain ⟨ε,s⟩ := (show m ∈ bad K from hf.mem_toFinset.mp hm).1
    exact ⟨m,s.gates.1,fun x hx => hmin x (hf.mem_toFinset.mpr hx)⟩
  · exact ⟨1,one_pos,fun m hm => (hn ⟨m,hm⟩).elim⟩

theorem failure {N : ℕ} (hN : 3 ≤ N) (an : ReciprocalSums.PrimesInNumberFields.HighTail)
    (hn : ¬ Reciprocal.Solves 5 N) (δ : ℚ) (hd : 0 < δ) :
    ∃ m : ℚ, 0 < m ∧ m < δ ∧ m ∈ bad (4*(N+5)) ∧
      finrank ℤ (Points m) = 0 ∧ Nat.card (ReciprocalSums.Selmer.ShaTwo m) = 2 := by
  let K := 4*(N+5)
  have hk : 32 ≤ K := by unfold K; omega
  have h4 : 4 ∣ K := dvd_mul_right _ _
  obtain ⟨m,s⟩ := sample_of_selection hk h4 (ReciprocalSums.PrimesInNumberFields.sunSelections an K hk h4) hd
  have h : m ∈ bad K := ⟨⟨δ,s⟩, fun h =>
    hn (at_sample (N:=N) s ((lift_iff s.gates.2.1.ne).mp h) 5 le_rfl)⟩
  exact ⟨m,s.gates.1,s.gates.2.2.1,h,bad_rank h,bad_sha h⟩

theorem full_gap (geo : Gap) (an : ReciprocalSums.PrimesInNumberFields.HighTail) : ReciprocalSums.IntegerRepresentation.Full := by
  apply finish
  intro N hN
  let K := 4*(N+5)
  have hk : 32 ≤ K := by unfold K; omega
  have h4 : 4 ∣ K := dvd_mul_right _ _
  obtain ⟨δ,hd,hl⟩ := geo K hk h4
  by_contra hn
  obtain ⟨m,_,hm,hb,_⟩ := failure hN an hn δ hd
  exact (not_le_of_gt hm) (hl m hb)

theorem full (geo : Gap) (an : StrictInput) : ReciprocalSums.IntegerRepresentation.Full := full_gap geo (high_strict an)
end ReciprocalSums.Analysis.Nilmanifolds
